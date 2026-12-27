import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s28057 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3547567) (lf 57349) (lf 57349)) (node (lf 4362346521) (lf 756690504405811228) (lf 4362346521) (lf 4362346521)) (node (lf 680003) (lf 14966489108) (lf 680003) (lf 680003)) (node (lf 7181262891) (lf 990873288056635412) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3539327) (lf 2885787659) (lf 2885787659)) (node (lf 1400875) (lf 131952670539816) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 12617244732) (lf 59928820162573) (lf 59928820162573)) (node (lf 1990835) (lf 103366038880306) (lf 1990835) (lf 1990835))) (node (node (lf 10134659219) (lf 1116999922186387510) (lf 10134659219) (lf 10134659219)) (node (lf 12013838485) (lf 7822284280641524072506) (lf 12013838485) (lf 12013838485)) (node (lf 5839151175) (lf 1004418179181199434) (lf 5839151175) (lf 5839151175)) (node (lf 70926889492541) (lf 1062957271447371844) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10537361555) (lf 8855139800492854706200) (lf 10537361555) (lf 10537361555)) (node (lf 9150449853405433495704) (lf 136354072559706) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 1925349) (lf 90169349013516) (lf 1925349) (lf 1925349)) (lf 3178761))) (node (node (node (lf 1204363) (lf 3490127) (lf 1204363) (lf 1204363)) (node (lf 1400995) (lf 9150422815860589019164) (lf 1400995) (lf 1400995)) (node (lf 47834057990151) (lf 1004423673115541524) (lf 47834057990151) (lf 47834057990151)) (node (lf 110016824881924623630630988) (lf 115459727441956) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 42333143965709) (lf 756694357796782104) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 105558217064492) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 15839256684) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2040037) (lf 108864268189756) (lf 2040037) (lf 2040037))) (node (node (lf 117108257235091) (lf 1335372) (lf 117108257235091) (lf 117108257235091)) (node (lf 31339772796951) (lf 954868679756578880) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398278219) (lf 1062972122370768988) (lf 51133398278219) (lf 51133398278219)) (lf 16980484285)) (node (node (lf 85837127663781805736280084) (lf 864774695634173976) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 35738222026797) (lf 122606552645640) (lf 35738222026797) (lf 35738222026797)) (node (lf 7315693605) (lf 107761535320076) (lf 7315693605) (lf 7315693605)) (lf 3293461))) (node (node (node (lf 4630814725) (lf 3211625) (lf 4630814725) (lf 4630814725)) (node (lf 96218610196615) (lf 136349911810076) (lf 96218610196615) (lf 96218610196615)) (node (lf 1900740) (lf 1004413778584485924) (lf 1900740) (lf 1900740)) (node (lf 7584210991) (lf 6567806593440074252326) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301739535) (lf 927831143905607708) (lf 5301739535) (lf 5301739535)) (node (lf 11142328850567594852390) (lf 16107044908) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 133605361361107) (lf 1004411580903374904) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577781975) (lf 13556645962) (lf 16577781975) (lf 16577781975))) (node (node (lf 3691192343) (lf 7822104113566684741648) (lf 3691192343) (lf 3691192343)) (node (lf 9076653869361651925142) (lf 954876376337989708) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398294557) (lf 846766893925957640) (lf 51133398294557) (lf 51133398294557)) (lf 2105535)) (node (node (lf 6936696433977169445004) (lf 837753098675372056) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12685107357) (lf 666609717040283660) (lf 12685107357) (lf 12685107357)) (node (lf 16040927463) (lf 8707745985290935238668) (lf 16040927463) (lf 16040927463)) (lf 3309863))) (node (node (node (lf 11208417415) (lf 3408249) (lf 11208417415) (lf 11208417415)) (node (lf 57728185999399) (lf 9150404808059149271080) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 1062972118746890278) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 13577380161132323209296) (lf 97867943788586) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 1187857) (lf 105564055535660) (lf 1187857) (lf 1187857)) (node (lf 11289920813158002606098) (lf 864791189114060854) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 6241820741) (lf 909834883244310596) (lf 6241820741) (lf 6241820741)) (node (lf 8389615675) (lf 8707709980683172020280) (lf 8389615675) (lf 8389615675))) (node (node (lf 31338296188937) (lf 963849490866470928) (lf 31338296188937) (lf 31338296188937)) (node (lf 12416639145) (lf 117661569302606) (lf 12416639145) (lf 12416639145)) (node (lf 138553297895580) (lf 15838576648) (lf 138553297895580) (lf 138553297895580)) (lf 8658034753)) (node (node (lf 1826977) (lf 7896161310237346398232) (lf 1826977) (lf 1826977)) (node (lf 1564847) (lf 909832137485139980) (lf 1564847) (lf 1564847)) (node (lf 16712016103) (lf 97866467393556) (lf 16712016103) (lf 16712016103)) (lf 3473719)))) (node (node (node (node (lf 155655) (lf 3260741) (lf 155655) (lf 155655)) (node (lf 12953329821) (lf 927827290380140572) (lf 12953329821) (lf 12953329821)) (node (lf 1728707) (lf 1004403881905946644) (lf 1728707) (lf 1728707)) (node (lf 15906726059) (lf 91270471270436) (lf 15906726059) (lf 15906726059))) (node (node (lf 80396297311661228071944203) (lf 734172510832263184) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 90068884478223274941366282) (lf 837769590141796396) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 59929625468941) (lf 14966898758) (lf 59929625468941) (lf 59929625468941)) (node (lf 16846315699) (lf 120958225186866) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013756563) (lf 12483584058) (lf 12013756563) (lf 12013756563)) (node (lf 12685090965) (lf 9298023806540972556346) (lf 12685090965) (lf 12685090965)) (node (lf 135804116066455) (lf 1062960575552520266) (lf 135804116066455) (lf 135804116066455)) (node (lf 14020102025499227422780) (lf 1044946171204337738) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 12550627475) (lf 6715371531134182948888) (lf 12550627475) (lf 12550627475)) (node (lf 67623924949035) (lf 138555109113976) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990887) (lf 8560027917512914272268) (lf 1990887) (lf 1990887)) (lf 3326217))) (node (node (node (lf 1597587) (lf 3342673) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 7822284264148849655836) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 15503843527) (lf 1004393987374891044) (lf 15503843527) (lf 15503843527)) (node (lf 139104396091627) (lf 6936804524210208047140) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 81000834017446539126980612) (lf 837759151089598488) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403964941) (lf 1116998268757737516) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843418129) (lf 1004406082942500914) (lf 62127843418129) (lf 62127843418129)) (node (lf 2072789) (lf 120958896275516) (lf 2072789) (lf 2072789))) (node (node (lf 86321931657349) (lf 13826023502) (lf 86321931657349) (lf 86321931657349)) (node (lf 65424633159703) (lf 7822347334334842257472) (lf 65424633159703) (lf 65424633159703)) (node (lf 121510733439179) (lf 846753699786227720) (lf 121510733439179) (lf 121510733439179)) (lf 1056891)) (node (node (lf 86322065875085) (lf 1134990677302935576) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570860077) (lf 122607492284424) (lf 68723570860077) (lf 68723570860077)) (node (lf 15638241477) (lf 120955675049996) (lf 15638241477) (lf 15638241477)) (lf 3473693))) (node (node (node (lf 11074183301) (lf 3178861) (lf 11074183301) (lf 11074183301)) (node (lf 100617059360903) (lf 819747494782402600) (lf 100617059360903) (lf 100617059360903)) (node (lf 58829979639883) (lf 1004423674189283364) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 103365233573926) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301723143) (lf 92369915838504) (lf 5301723143) (lf 5301723143)) (node (lf 131403384971431) (lf 7600923345159537033262) (lf 131403384971431) (lf 131403384971431)) (node (lf 8929206034056162730178) (lf 1004418177973239864) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2039929) (lf 14093533264) (lf 2039929) (lf 2039929))) (node (node (lf 12282175639) (lf 9297843639466133225488) (lf 12282175639) (lf 12282175639)) (node (lf 35737953558569) (lf 14227767372) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725718556749) (lf 1062940778772611080) (lf 68725718556749) (lf 68725718556749)) (lf 2056383)) (node (node (lf 8117414155484147122316) (lf 864774696439644184) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 16980123837) (lf 860280996711710732) (lf 16980123837) (lf 16980123837)) (node (lf 16040911047) (lf 990868890010124300) (lf 16040911047) (lf 16040911047)) (lf 3375405))) (node (node (node (lf 13745036271623) (lf 3187075) (lf 13745036271623) (lf 13745036271623)) (node (lf 57727112224777) (lf 105564391079976) (lf 57727112224777) (lf 57727112224777)) (node (lf 44535388921869) (lf 1004400584847409194) (lf 44535388921869) (lf 44535388921869)) (node (lf 1153054011731837160) (lf 108863060230186) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10035389081661512728584) (lf 119857706909740) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 16308953267) (lf 9150449851752004452406) (lf 16308953267) (lf 16308953267)) (node (lf 121510330785989) (lf 990899676537126980) (lf 121510330785989) (lf 121510330785989)) (node (lf 16980599019) (lf 8117477220718175928376) (lf 16980599019) (lf 16980599019))) (node (node (lf 87971199107220) (lf 116557896908816) (lf 87971199107220) (lf 87971199107220)) (node (lf 136902151184567) (lf 138552290541646) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 1062950674377408520) (lf 778319) (lf 778319)) (lf 17249050817)) (node (node (lf 1826971) (lf 9298113859841822457880) (lf 1826971) (lf 1826971)) (node (lf 11806492703664705601592) (lf 1004418175020449804) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 132506789388457) (lf 111060607123476) (lf 132506789388457) (lf 132506789388457)) (lf 3359035)))) (node (node (node (node (lf 1138821) (lf 3211591) (lf 1138821) (lf 1138821)) (node (lf 864779649611399312) (lf 7084369465202851627036) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 11953940561512599404548) (lf 1004410478975811604) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16846250155) (lf 765702101975515172) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624254603) (lf 837759150552727568) (lf 13624254603) (lf 13624254603)) (node (lf 129204361715851) (lf 12214255660) (lf 129204361715851) (lf 129204361715851)) (node (lf 131405532717255) (lf 1564752) (lf 131405532717255) (lf 131405532717255)) (node (lf 2040051) (lf 108863999754296) (lf 2040051) (lf 2040051))) (node (node (lf 1220629) (lf 927847087293972544) (lf 1220629) (lf 1220629)) (node (lf 1515669) (lf 113262180548666) (lf 1515669) (lf 1515669)) (node (lf 1108007568553853078) (lf 122610311200848) (lf 1108007568553853078) (lf 1108007568553853078)) (lf 16980599021)) (node (node (lf 14698373275) (lf 7822176175558769311768) (lf 14698373275) (lf 14698373275)) (node (lf 138001394393267) (lf 107764958093380) (lf 138001394393267) (lf 138001394393267)) (node (lf 1925315) (lf 6567806579146423091212) (lf 1925315) (lf 1925315)) (lf 3375377))) (node (node (node (lf 1409359877) (lf 3391835) (lf 1409359877) (lf 1409359877)) (node (lf 15369314469) (lf 9298023790048298139676) (lf 15369314469) (lf 15369314469)) (node (lf 127008023109831) (lf 1004400584444756004) (lf 127008023109831) (lf 127008023109831)) (node (lf 131957302051044) (lf 8707709969688055742500) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 702640716170477700) (lf 10201096216) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 59927477723149) (lf 119852807847980) (lf 59927477723149) (lf 59927477723149)) (node (lf 1728595) (lf 1004418177570586674) (lf 1728595) (lf 1728595)) (node (lf 8121147479) (lf 13153992772) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108257235077) (lf 14362894422) (lf 117108257235077) (lf 117108257235077)) (node (lf 135802102669491) (lf 9298113881832055013440) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956933029675210) (lf 9932275720) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 1007711)) (node (node (lf 88521223348365) (lf 95667712540696) (lf 88521223348365) (lf 88521223348365)) (node (lf 68723839311901) (lf 122608834625544) (lf 68723839311901) (lf 68723839311901)) (node (lf 15906676901) (lf 7231952416195958210572) (lf 15906676901) (lf 15906676901)) (lf 3490079))) (node (node (node (lf 1105927) (lf 3375473) (lf 1105927) (lf 1105927)) (node (lf 8486285992611741450374) (lf 927833887449907240) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 99740291233316286277107722) (lf 12819152934) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911055) (lf 11140726822) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 963862690173468712) (lf 11745239183) (lf 11745239183)) (node (lf 1071961176664260774) (lf 113261375242286) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 882810542942093372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712130745) (lf 120960372670546) (lf 16712130745) (lf 16712130745))) (node (node (lf 12282159239) (lf 756683905188560912) (lf 12282159239) (lf 12282159239)) (node (lf 66524279136297) (lf 14362001484) (lf 66524279136297) (lf 66524279136297)) (node (lf 139103053766869) (lf 12348489736) (lf 139103053766869) (lf 139103053766869)) (lf 1958111)) (node (node (lf 778273) (lf 9150449835259330035736) (lf 778273) (lf 778273)) (node (lf 1564735) (lf 860288693293219852) (lf 1564735) (lf 1564735)) (node (lf 15503777959) (lf 8560280119092047478796) (lf 15503777959) (lf 15503777959)) (lf 3408175))) (node (node (node (lf 22541666230281) (lf 3416479) (lf 22541666230281) (lf 22541666230281)) (node (lf 128105521160359) (lf 11274911784) (lf 128105521160359) (lf 128105521160359)) (node (lf 59929625469003) (lf 909832139498405930) (lf 59929625469003) (lf 59929625469003)) (node (lf 140753663525096) (lf 120957688315946) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 87970662170764) (lf 136350381572140) (lf 87970662170764) (lf 87970662170764)) (node (lf 8929061901273685835922) (lf 9150539923744552026166) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 117112149942421) (lf 1062957271447494724) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846315707) (lf 8707908139066776682552) (lf 16846315707) (lf 16846315707))) (node (node (lf 101165808427156) (lf 131951059927056) (lf 101165808427156) (lf 101165808427156)) (node (lf 12953526425) (lf 136353669906516) (lf 12953526425) (lf 12953526425)) (node (lf 843877) (lf 129749620490248) (lf 843877) (lf 843877)) (lf 1157563659344281792)) (node (node (lf 1564815) (lf 131951596797976) (lf 1564815) (lf 1564815)) (node (lf 869299194305118368) (lf 1044912086343999500) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 16712081641) (lf 129752305074196) (lf 16712081641) (lf 16712081641)) (lf 3277117)))) (node (node (node (node (lf 1138823) (lf 3162443) (lf 1138823) (lf 1138823)) (node (lf 352291) (lf 7600896313666168111132) (lf 352291) (lf 352291)) (node (lf 14295801989) (lf 122605479264276) (lf 14295801989) (lf 14295801989)) (node (lf 68727060930637) (lf 107763145932836) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7453250302387237781643) (lf 10939924496) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1053937981793255562) (lf 927843783054671916) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1071978770998051014) (lf 14765514844) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16980582629) (lf 120958627840056) (lf 16980582629) (lf 16980582629))) (node (node (lf 10182981044251920580612) (lf 1135012670153392192) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1351829) (lf 9150548933142830039098) (lf 1351829) (lf 1351829)) (node (lf 8120885273) (lf 1062964968028889170) (lf 8120885273) (lf 8120885273)) (lf 17249050845)) (node (node (lf 51129237020685) (lf 9297915701458217795608) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150620029082) (lf 76972189384712) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 8707628891700623392780) (lf 7315726437) (lf 7315726437)) (lf 3522833))) (node (node (node (lf 2483134469) (lf 3162467) (lf 2483134469) (lf 2483134469)) (node (lf 30239724199943) (lf 9298113862040845713436) (lf 30239724199943) (lf 30239724199943)) (node (lf 1622212) (lf 1004410480049553444) (lf 1622212) (lf 1622212)) (node (lf 1957999) (lf 990882084149657636) (lf 1957999) (lf 1957999))) (node (node (lf 85771370446980) (lf 819744752848519196) (lf 85771370446980) (lf 85771370446980)) (node (lf 1433647) (lf 13825065004) (lf 1433647) (lf 1433647)) (node (lf 102158438020455122562727954) (lf 1062972119552196658) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16712130775) (lf 13288210502) (lf 16712130775) (lf 16712130775))) (node (node (lf 14295474325) (lf 16107462768) (lf 14295474325) (lf 14295474325)) (node (lf 135801968418983) (lf 136352327729216) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956382669815962) (lf 1062930883167813640) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 2105595)) (node (node (lf 103914386137229) (lf 100065759117336) (lf 103914386137229) (lf 103914386137229)) (node (lf 11658900734477227884572) (lf 122609640030216) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1892455) (lf 846753701128798220) (lf 1892455) (lf 1892455)) (lf 3260709))) (node (node (node (lf 4764803079) (lf 3506545) (lf 4764803079) (lf 4764803079)) (node (lf 31338833174565) (lf 95668786282536) (lf 31338833174565) (lf 31338833174565)) (node (lf 1053962173398212802) (lf 1004413778718703654) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1974385) (lf 8707709970787567370278) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 1080956277062393896) (lf 11745222791) (lf 11745222791)) (node (lf 1466419) (lf 7084387493895012302902) (lf 1466419) (lf 1466419)) (node (lf 5704933397) (lf 1004418178241675324) (lf 5704933397) (lf 5704933397)) (node (lf 141303956185273) (lf 129757942218856) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 1253401) (lf 1116971880478507024) (lf 1253401) (lf 1253401)) (node (lf 66524816023577) (lf 16643981388) (lf 66524816023577) (lf 66524816023577)) (node (lf 138553297944788) (lf 13556596744) (lf 138553297944788) (lf 138553297944788)) (lf 8658067577)) (node (node (lf 1319067) (lf 10201169944) (lf 1319067) (lf 1319067)) (node (lf 516143) (lf 882810539720867852) (lf 516143) (lf 516143)) (node (lf 13282196222757368004648) (lf 7231862348601457147924) (lf 13282196222757368004648) (lf 13282196222757368004648)) (lf 3227955))) (node (node (node (lf 9740061028098481635332) (lf 3539325) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 127554691580068) (lf 8855364989270316662824) (lf 127554691580068) (lf 127554691580068)) (node (lf 59928820162629) (lf 1062972119015325738) (lf 59928820162629) (lf 59928820162629)) (node (lf 7718199347) (lf 6936804527508742930474) (lf 7718199347) (lf 7718199347))) (node (node (lf 3422724115) (lf 837769597188259894) (lf 3422724115) (lf 3422724115)) (node (lf 1515699) (lf 138550679928886) (lf 1515699) (lf 1515699)) (node (lf 14832803989) (lf 1004418178912763974) (lf 14832803989) (lf 14832803989)) (node (lf 9298289549712696230074) (lf 8707908141265799938108) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3959644179) (lf 6715317487938654404632) (lf 3959644179) (lf 3959644179)) (node (lf 16711622809) (lf 131955757547606) (lf 16711622809) (lf 16711622809)) (node (lf 942183) (lf 7231790286609372577804) (lf 942183) (lf 942183)) (lf 3219847)) (node (node (lf 2214830105) (lf 9298239960631389061144) (lf 2214830105) (lf 2214830105)) (node (lf 1153027620231119008) (lf 1004392886789505044) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 9150666052579048063144) (lf 846758099175309332) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3440961))))) (node (node (node (node (node (lf 90117) (lf 3178821) (lf 90117) (lf 90117)) (node (lf 4362346513) (lf 92369446043676) (lf 4362346513) (lf 4362346513)) (node (lf 1614019) (lf 860285395295158292) (lf 1614019) (lf 1614019)) (node (lf 16040960235) (lf 8117513229723985657876) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 89619861889040) (lf 5033271307) (lf 5033271307)) (node (lf 32438747504683) (lf 136350717116456) (lf 32438747504683) (lf 32438747504683)) (node (lf 59929625468997) (lf 13154902084) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880275) (lf 107764085456946) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 864793393975787578) (lf 10403094675) (lf 10403094675)) (node (lf 1466533) (lf 105565599039546) (lf 1466533) (lf 1466533)) (node (lf 7986667603) (lf 990902975072010314) (lf 7986667603) (lf 7986667603)) (node (lf 68726792364093) (lf 8117513256112264724548) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10537361547) (lf 9150287705672744402968) (lf 10537361547) (lf 10537361547)) (node (lf 1531963) (lf 138553095848026) (lf 1531963) (lf 1531963)) (node (lf 1990885) (lf 6789140486433576091660) (lf 1990885) (lf 1990885)) (lf 3211529))) (node (node (node (lf 1335435) (lf 3211601) (lf 1335435) (lf 1335435)) (node (lf 1466531) (lf 9297996768450533867548) (lf 1466531) (lf 1466531)) (node (lf 12027736546106338197510) (lf 1044916484390510612) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 110016824881924623630630956) (lf 120957285662756) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 42334217707533) (lf 89620398571544) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964965) (lf 927847081589604396) (lf 59926403964965) (lf 59926403964965)) (node (lf 62127843434573) (lf 15838576735) (lf 62127843434573) (lf 62127843434573)) (node (lf 2040021) (lf 111063291478076) (lf 2040021) (lf 2040021))) (node (node (lf 10537312403) (lf 138549404860492) (lf 10537312403) (lf 10537312403)) (node (lf 31339772698647) (lf 12885524544) (lf 31339772698647) (lf 31339772698647)) (node (lf 67626206978131) (lf 738667307118723080) (lf 67626206978131) (lf 67626206978131)) (lf 16980353213)) (node (node (lf 85837127663781805736280076) (lf 83567984345112) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 35738222026781) (lf 122606686879752) (lf 35738222026781) (lf 35738222026781)) (node (lf 6778560549) (lf 111060070252556) (lf 6778560549) (lf 6778560549)) (lf 3326229))) (node (node (node (lf 10000375941) (lf 3260777) (lf 10000375941) (lf 10000375941)) (node (lf 127005338443943) (lf 138548935098396) (lf 127005338443943) (lf 127005338443943)) (node (lf 1663051) (lf 122606553006116) (lf 1663051) (lf 1663051)) (node (lf 7449731119) (lf 6789167522324991524902) (lf 7449731119) (lf 7449731119))) (node (node (lf 3154239499) (lf 10940022812) (lf 3154239499) (lf 3154239499)) (node (lf 11142328850567594852366) (lf 16643981356) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 120410819158163) (lf 909832140437930040) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577781943) (lf 120959835799626) (lf 16577781943) (lf 16577781943))) (node (node (lf 5838675991) (lf 83572547584016) (lf 5838675991) (lf 5838675991)) (node (lf 9076653869361651826838) (lf 13825065036) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605901) (lf 90165322481672) (lf 68725718605901) (lf 68725718605901)) (lf 2056439)) (node (node (lf 8117288054694580748428) (lf 102264782405656) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 16980091067) (lf 860277698176778252) (lf 16980091067) (lf 16980091067)) (node (lf 16577798375) (lf 909804095912099852) (lf 16577798375) (lf 16577798375)) (lf 3162411))) (node (node (node (lf 13355901063) (lf 3424633) (lf 13355901063) (lf 13355901063)) (node (lf 57727112241161) (lf 7084387486198430908456) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535388921925) (lf 12819185706) (lf 44535388921925) (lf 44535388921925)) (node (lf 132507192107241) (lf 101166478721066) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 44531361882121) (lf 10939367468) (lf 44531361882121) (lf 44531361882121)) (node (lf 11289920815357025861650) (lf 7822284278442500816950) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 6241820693) (lf 1004413780731969604) (lf 6241820693) (lf 6241820693)) (node (lf 8255332411) (lf 882806687403638840) (lf 8255332411) (lf 8255332411))) (node (node (lf 3825410057) (lf 9664299024) (lf 3825410057) (lf 3825410057)) (node (lf 12416639129) (lf 119860592590926) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 846777889042399240) (lf 1826911) (lf 1826911)) (lf 8657969217)) (node (node (lf 1269911) (lf 116558433779736) (lf 1269911) (lf 1269911)) (node (lf 1581121) (lf 76972189941772) (lf 1581121) (lf 1581121)) (node (lf 136904835915945) (lf 101165002326036) (lf 136904835915945) (lf 136904835915945)) (lf 3522871)))) (node (node (node (node (lf 155659) (lf 3293509) (lf 155659) (lf 155659)) (node (lf 10805780625) (lf 10469343260) (lf 10805780625) (lf 10805780625)) (node (lf 1613893) (lf 1004406080929234964) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 8707610890496253411364) (lf 16040943819) (lf 16040943819))) (node (node (lf 9597722763) (lf 756694357259911184) (lf 9597722763) (lf 9597722763)) (node (lf 90068884532266470469812234) (lf 864791188308672556) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1695823) (lf 13557555274) (lf 1695823) (lf 1695823)) (node (lf 16309182643) (lf 129754318340146) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161240211) (lf 1135009371618508858) (lf 14161240211) (lf 14161240211)) (node (lf 1548473) (lf 954865381221695546) (lf 1548473) (lf 1548473)) (node (lf 1108007568553951430) (lf 1062960569982378058) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792889672121417788) (lf 1062960569982255178) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14698111123) (lf 6862945483724127797272) (lf 14698111123) (lf 14698111123)) (node (lf 94905178124558541550665754) (lf 105012756471820) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1892547) (lf 6272640659568023879692) (lf 1892547) (lf 1892547)) (lf 3522827))) (node (node (node (lf 7158066364012550996100) (lf 3162451) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10773348921001831055364) (lf 105563585773596) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893165191) (lf 1004396186398179364) (lf 13893165191) (lf 13893165191)) (node (lf 139104396091621) (lf 8707691955289546227748) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000834017453136196747268) (lf 878307490654584856) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538124849165) (lf 113254932774956) (lf 33538124849165) (lf 33538124849165)) (node (lf 1513271052884099148) (lf 1004410480989077554) (lf 1513271052884099148) (lf 1513271052884099148)) (node (lf 1876181) (lf 127555966140476) (lf 1876181) (lf 1876181))) (node (node (lf 10537345173) (lf 1135020366734786638) (lf 10537345173) (lf 10537345173)) (node (lf 93696104730989123407855638) (lf 113262583201856) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139083) (lf 1044912086343319560) (lf 138003542139083) (lf 138003542139083)) (lf 1056879)) (node (node (lf 121506572230805) (lf 6862972505321892069400) (lf 121506572230805) (lf 121506572230805)) (node (lf 68723570860061) (lf 105015708942344) (lf 68723570860061) (lf 68723570860061)) (node (lf 15638241445) (lf 127552744914956) (lf 15638241445) (lf 15638241445)) (lf 3490077))) (node (node (node (lf 13221666949) (lf 3244397) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 837761893560320040) (lf 127005875364007) (lf 127005875364007)) (node (lf 50033081278475) (lf 1044925280483532836) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194287) (lf 107763280150566) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 819747502097350696) (lf 5301985295) (lf 5301985295)) (node (lf 131403384971407) (lf 9298023799943902789678) (lf 131403384971407) (lf 131403384971407)) (node (lf 8043744303020015894674) (lf 990896933730746424) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8121032761) (lf 14764703824) (lf 8121032761) (lf 8121032761))) (node (node (lf 14429659287) (lf 6198808649475800924176) (lf 14429659287) (lf 14429659287)) (node (lf 35737953558553) (lf 1080980466318344268) (lf 35737953558553) (lf 35737953558553)) (node (lf 51132995575837) (lf 11408850952) (lf 51132995575837) (lf 51132995575837)) (lf 2023663)) (node (node (lf 8117414157133615890572) (lf 7896071238244798824472) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 139101174472861) (lf 765688908842614796) (lf 139101174472861) (lf 139101174472861)) (node (lf 16040911015) (lf 1044912086343876620) (lf 16040911015) (lf 16040911015)) (lf 3391789))) (node (node (node (lf 22541129293831) (lf 3219847) (lf 22541129293831) (lf 22541129293831)) (node (lf 57728185999369) (lf 9150449844055423057960) (lf 57728185999369) (lf 57728185999369)) (node (lf 51132458688581) (lf 828755796300333098) (lf 51132458688581) (lf 51132458688581)) (node (lf 132507124990184) (lf 111062083518506) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 87970662170764) (lf 1335340) (lf 87970662170764) (lf 87970662170764)) (node (lf 12550824083) (lf 9298023804341949300790) (lf 12550824083) (lf 12550824083)) (node (lf 14832804051) (lf 1004423676336767044) (lf 14832804051) (lf 14832804051)) (node (lf 16980599003) (lf 990893079265935416) (lf 16980599003) (lf 16980599003))) (node (node (lf 828750302635278484) (lf 9150539902853831098384) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 136901614297257) (lf 117661971955796) (lf 136901614297257) (lf 136901614297257)) (node (lf 1827035) (lf 1044938474622779400) (lf 1827035) (lf 1827035)) (lf 17249018097)) (node (node (lf 1237135) (lf 117657945423896) (lf 1237135) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 990896930777956364) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16712016101) (lf 9932767252) (lf 16712016101) (lf 16712016101)) (lf 3391803)))) (node (node (node (node (lf 1204357) (lf 3227975) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 9150404801462079504412) (lf 1335331) (lf 1335331)) (node (lf 11953940565910645915652) (lf 1004411578487455764) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15772246187) (lf 97867541135396) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476787339) (lf 864780748316999696) (lf 11476787339) (lf 11476787339)) (node (lf 129205167022219) (lf 1116992771199516716) (lf 129205167022219) (lf 129205167022219)) (node (lf 113813078204559) (lf 778320) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980533461) (lf 111063023042616) (lf 16980533461) (lf 16980533461))) (node (node (lf 46731190542357) (lf 981890282822516800) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684927125) (lf 8043735281518988918842) (lf 12684927125) (lf 12684927125)) (node (lf 9076798001593970114710) (lf 129757338239056) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16980599005)) (node (node (lf 1286173) (lf 7895963151853741735960) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 120959097626716) (lf 103916399583387) (lf 103916399583387)) (node (lf 1925283) (lf 6789167508031340363788) (lf 1925283) (lf 1925283)) (lf 3408145))) (node (node (node (lf 2483101701) (lf 3539291) (lf 2483101701) (lf 2483101701)) (node (lf 1026913085091496068) (lf 10469605404) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8486466157489704943750) (lf 860288694903832612) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 138554573168874) (lf 7453367401470543560740) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 702640716170477700) (lf 1116999920173121560) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11068316684945203691532) (lf 622636) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 63228026216531) (lf 990896933328093234) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 115461874925636) (lf 8121147447) (lf 8121147447))) (node (node (lf 14295441557) (lf 14631067738) (lf 14295441557) (lf 14295441557)) (node (lf 101717107859607) (lf 117660629778496) (lf 101717107859607) (lf 101717107859607)) (node (lf 8191345281055680184474) (lf 846758097832804360) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 974943)) (node (node (lf 121506840682645) (lf 6863008534118911098904) (lf 121506840682645) (lf 121506840682645)) (node (lf 68723570745373) (lf 111063492804616) (lf 68723570745373) (lf 68723570745373)) (node (lf 1876165) (lf 828739302619283468) (lf 1876165) (lf 1876165)) (lf 3178789))) (node (node (node (lf 1006706695) (lf 3408241) (lf 1006706695) (lf 1006706695)) (node (lf 8486322021408760414342) (lf 11274649640) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 129207314800843) (lf 14966636582) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040911023) (lf 127554489745446) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 981877088682983464) (lf 13892722831) (lf 13892722831)) (node (lf 1071961176664260750) (lf 9150512897748741242926) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 882808887433527356) (lf 1744981) (lf 1744981)) (node (lf 136905775456441) (lf 129756465823826) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14429642887) (lf 756683907336044560) (lf 14429642887) (lf 14429642887)) (node (lf 66524279136281) (lf 1117010363385823308) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733455517) (lf 12616957960) (lf 121510733455517) (lf 121510733455517)) (lf 1958079)) (node (node (lf 221199) (lf 9298023787849274884120) (lf 221199) (lf 221199)) (node (lf 532543) (lf 1004403881369075724) (lf 532543) (lf 532543)) (node (lf 1908841) (lf 8707854071681992327180) (lf 1908841) (lf 1908841)) (lf 3457327))) (node (node (node (lf 79790579942186610048679940) (lf 3441021) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 128105521160357) (lf 1080956277062467624) (lf 128105521160357) (lf 128105521160357)) (node (lf 51132458688525) (lf 1004413778987139114) (lf 51132458688525) (lf 51132458688525)) (node (lf 1990771) (lf 127554758180906) (lf 1990771) (lf 1990771))) (node (node (lf 10738606222) (lf 136352529055788) (lf 10738606222) (lf 10738606222)) (node (lf 12685090995) (lf 117659958689846) (lf 12685090995) (lf 12685090995)) (node (lf 14295916693) (lf 1062972120760156228) (lf 14295916693) (lf 14295916693)) (node (lf 16846250203) (lf 8707746011679214305340) (lf 16846250203) (lf 16846250203))) (node (node (lf 1269787) (lf 136349106503696) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 138552693194836) (lf 16711688377) (lf 16711688377)) (node (lf 942181) (lf 1062977062656868360) (lf 942181) (lf 942181)) (lf 3162371)) (node (node (lf 1826959) (lf 136349643374616) (lf 1826959) (lf 1826959)) (node (lf 1153027620231151800) (lf 1062954524816015372) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 136905372803241) (lf 6936804515414115024916) (lf 136905372803241) (lf 136905372803241)) (lf 3350935)))) (node (node (node (node (lf 1204359) (lf 3195211) (lf 1204359) (lf 1204359)) (node (lf 417827) (lf 7822257242551085383708) (lf 417827) (lf 417827)) (node (lf 15369543813) (lf 1004418175557320724) (lf 15369543813) (lf 15369543813)) (node (lf 68727060930605) (lf 108862657576996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1155085) (lf 1116982327450206224) (lf 1155085) (lf 1155085)) (node (lf 1053944578863022218) (lf 954865381221548076) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 999912930287337614) (lf 14967079004) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16980582613) (lf 127555697705016) (lf 16980582613) (lf 16980582613))) (node (node (lf 10182981046450943836164) (lf 113260637044812) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 846777896962130068) (lf 136351925076026) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 8120868889) (lf 1062972121699680338) (lf 8120868889) (lf 8120868889)) (lf 17249050813)) (node (node (lf 51131384569877) (lf 783709901133545496) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224227824150619963546) (lf 122604941836296) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7047258181) (lf 97865930522636) (lf 7047258181) (lf 7047258181)) (lf 3178773))) (node (node (node (lf 4630618117) (lf 3309923) (lf 4630618117) (lf 4630618117)) (node (lf 56628540203047) (lf 117658213859356) (lf 56628540203047) (lf 56628540203047)) (node (lf 15570878660) (lf 1004411579561197604) (lf 15570878660) (lf 15570878660)) (node (lf 7584211051) (lf 1062939679261327396) (lf 7584211051) (lf 7584211051))) (node (node (lf 85771571798148) (lf 837759151358033948) (lf 85771571798148) (lf 85771571798148)) (node (lf 25841409253391) (lf 14227767340) (lf 25841409253391) (lf 25841409253391)) (node (lf 120410953392339) (lf 1004406083345154104) (lf 120410953392339) (lf 120410953392339)) (node (lf 16712130743) (lf 120959567364166) (lf 16712130743) (lf 16712130743))) (node (node (lf 14295408773) (lf 16644333688) (lf 14295408773) (lf 14295408773)) (node (lf 135801968320663) (lf 138551351017536) (lf 135801968320663) (lf 135801968320663)) (node (lf 1810525) (lf 765702099425329160) (lf 1810525) (lf 1810525)) (lf 2105591)) (node (node (lf 121506572181645) (lf 8855256894083166552088) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953559227) (lf 129749620613128) (lf 12953559227) (lf 12953559227)) (node (lf 7047274567) (lf 7453367388276404027404) (lf 7047274567) (lf 7047274567)) (lf 3309861))) (node (node (node (lf 4765048839) (lf 3539313) (lf 4765048839) (lf 4765048839)) (node (lf 22542605918217) (lf 8855220874082240544808) (lf 22542605918217) (lf 22542605918217)) (node (lf 981897982089117834) (lf 1004418176765280294) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129722695761) (lf 7453367402570055188518) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 1134999476013858856) (lf 13892706439) (lf 13892706439)) (node (lf 32439284424723) (lf 837769591349788726) (lf 32439284424723) (lf 32439284424723)) (node (lf 51132995625029) (lf 990895278490615868) (lf 51132995625029) (lf 51132995625029)) (node (lf 1153058410315186360) (lf 7453331383668640809016) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 31337759285257) (lf 7822284257551779889168) (lf 31337759285257) (lf 31337759285257)) (node (lf 66524279021593) (lf 16912449612) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510666338460) (lf 655368) (lf 121510666338460) (lf 121510666338460)) (lf 8658067569)) (node (node (lf 1319063) (lf 1116976278525280280) (lf 1319063) (lf 1319063)) (node (lf 1581247) (lf 882782499154460684) (lf 1581247) (lf 1581247)) (node (lf 136905372803303) (lf 738671708118220820) (lf 136905372803303) (lf 136905372803303)) (lf 3277107))) (node (node (node (lf 9740061028098951421958) (lf 3359103) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 1044936279962468516) (lf 116559507521576) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 44535388872717) (lf 12819251250) (lf 44535388872717) (lf 44535388872717)) (node (lf 2023667) (lf 8707691958588081111082) (lf 2023667) (lf 2023667))) (node (node (lf 5570207763) (lf 864791194952532022) (lf 5570207763) (lf 5570207763)) (node (lf 12685041829) (lf 9150666024534118629430) (lf 12685041829) (lf 12685041829)) (node (lf 14295802005) (lf 1004423676470984774) (lf 14295802005) (lf 14295802005)) (node (lf 2072701) (lf 909834882237677636) (lf 2072701) (lf 2072701))) (node (node (lf 3959644171) (lf 6862891440528599253016) (lf 3959644171) (lf 3959644171)) (node (lf 106115288604825) (lf 136353804124246) (lf 106115288604825) (lf 106115288604825)) (node (lf 942187) (lf 666609716033650700) (lf 942187) (lf 942187)) (lf 3285391)) (node (node (lf 2214830097) (lf 9298275989428408090648) (lf 2214830097) (lf 2214830097)) (node (lf 565315) (lf 1004393986301149204) (lf 565315) (lf 565315)) (node (lf 1925227) (lf 7748515297854340235284) (lf 1925227) (lf 1925227)) (lf 3473729))))) (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 10805813401) (lf 9297915703657241051164) (lf 10805813401) (lf 10805813401)) (node (lf 1630403) (lf 860288693830090772) (lf 1630403) (lf 1630403)) (node (lf 16846266603) (lf 8707809040083765051412) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885902347) (lf 92369916026920) (lf 2885902347) (lf 2885902347)) (node (lf 32438613270539) (lf 138549740404776) (lf 32438613270539) (lf 32438613270539)) (node (lf 51132458639373) (lf 14966882372) (lf 51132458639373) (lf 51132458639373)) (node (lf 16577880243) (lf 11946033202) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 102265520750650) (lf 14161191059) (lf 14161191059)) (node (lf 1466517) (lf 8855301948771138011194) (lf 1466517) (lf 1466517)) (node (lf 135804116164807) (lf 1004423676739420234) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025499227553884) (lf 8707809066472044118084) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12550643867) (lf 9297861658262689251352) (lf 12550643867) (lf 12550643867)) (node (lf 33539064487979) (lf 136355548954736) (lf 33539064487979) (lf 33539064487979)) (node (lf 1876131) (lf 7231862344203410636812) (lf 1876131) (lf 1876131)) (lf 3260681))) (node (node (node (lf 1597579) (lf 3244369) (lf 1597579) (lf 1597579)) (node (lf 1351717) (lf 864776895462899740) (lf 1351717) (lf 1351717)) (node (lf 12027736550504384708614) (lf 1062930883168428052) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 110016382146554406048989228) (lf 127554355527716) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 24740957888517) (lf 107212584615960) (lf 24740957888517) (lf 24740957888517)) (node (lf 33538124898317) (lf 12885426220) (lf 33538124898317) (lf 33538124898317)) (node (lf 44535523155985) (lf 15839518828) (lf 44535523155985) (lf 44535523155985)) (node (lf 16980418773) (lf 12617121852) (lf 16980418773) (lf 16980418773))) (node (node (lf 117108525670547) (lf 981897979403911246) (lf 117108525670547) (lf 117108525670547)) (node (lf 30239992635415) (lf 1116998268757835840) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133398212635) (lf 765688905285599240) (lf 51133398212635) (lf 51133398212635)) (lf 139104127525053)) (node (node (lf 85837127663780156267462668) (lf 10200907800) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 68723839311931) (lf 1564680) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906709733) (lf 9395896332) (lf 15906709733) (lf 15906709733)) (lf 3277083))) (node (node (node (lf 11074117765) (lf 3309929) (lf 11074117765) (lf 11074117765)) (node (lf 100616656707719) (lf 9298275991627431346204) (lf 100616656707719) (lf 100616656707719)) (node (lf 50033081294923) (lf 1004418176631062564) (lf 50033081294923) (lf 50033081294923)) (node (lf 16175194347) (lf 8707628905994274553894) (lf 16175194347) (lf 16175194347))) (node (node (lf 5301723147) (lf 1080953531236483100) (lf 5301723147) (lf 5301723147)) (node (lf 11142328850567594819598) (lf 16912449580) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 133605361377491) (lf 1004413779926663224) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577650871) (lf 127556905664586) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268893331) (lf 8855121781696298680336) (lf 10268893331) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 963886874261880908) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398229021) (lf 1062939679260966920) (lf 51133398229021) (lf 51133398229021)) (lf 2056431)) (node (node (lf 8117414157133615939732) (lf 9150422813661565763608) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 139100906021021) (lf 738667311078342668) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638257863) (lf 8117477196528920117260) (lf 15638257863) (lf 15638257863)) (lf 3244331))) (node (node (node (lf 13356032135) (lf 3449251) (lf 13356032135) (lf 13356032135)) (node (lf 31338833158153) (lf 102265856147496) (lf 31338833158153) (lf 31338833158153)) (node (lf 51132727140427) (lf 14966669354) (lf 51132727140427) (lf 51132727140427)) (node (lf 141303419347177) (lf 103365502009386) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 10035172900632860393480) (lf 113260637044780) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 12550856883) (lf 105565330604086) (lf 12550856883) (lf 12550856883)) (node (lf 5704818709) (lf 945863686705791044) (lf 5704818709) (lf 5704818709)) (node (lf 8255135803) (lf 8117450199120411656248) (lf 8255135803) (lf 8255135803))) (node (node (lf 101715094462613) (lf 1116971880478769168) (lf 101715094462613) (lf 101715094462613)) (node (lf 16711622839) (lf 131955220676686) (lf 16711622839) (lf 16711622839)) (node (lf 778331) (lf 101160438923272) (lf 778331) (lf 778331)) (lf 17249050873)) (node (node (lf 1269903) (lf 8855392002071987912728) (lf 1269903) (lf 1269903)) (node (lf 35738222010401) (lf 122604942393356) (lf 35738222010401) (lf 35738222010401)) (node (lf 15638257833) (lf 103364025614356) (lf 15638257833) (lf 15638257833)) (lf 3178809)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12953329817) (lf 1080949679992438812) (lf 12953329817) (lf 12953329817)) (node (lf 55531042086981) (lf 882810540257738772) (lf 55531042086981) (lf 55531042086981)) (node (lf 16040943787) (lf 93469494558756) (lf 16040943787) (lf 16040943787))) (node (node (lf 10403029131) (lf 89619861700624) (lf 10403029131) (lf 10403029131)) (node (lf 102816082649227) (lf 100060658843692) (lf 102816082649227) (lf 102816082649227)) (node (lf 44535523139655) (lf 14966931530) (lf 44535523139655) (lf 44535523139655)) (node (lf 16980582643) (lf 103366441533496) (lf 16980582643) (lf 16980582643))) (node (node (lf 14161436819) (lf 105564055633984) (lf 14161436819) (lf 14161436819)) (node (lf 12416491669) (lf 12482871354) (lf 12416491669) (lf 12416491669)) (node (lf 999917328870719638) (lf 1062972121162809418) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 14020088513050138345532) (lf 8707854105766852788298) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 12550627467) (lf 7084306412609045069848) (lf 12550627467) (lf 12550627467)) (node (lf 94905178124558541550600218) (lf 105013293342740) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892515) (lf 91268860657676) (lf 1892515) (lf 1892515)) (lf 3293453))) (node (node (node (lf 1089541) (lf 3277139) (lf 1089541) (lf 1089541)) (node (lf 10773348923200854310916) (lf 8855301932278463594524) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 15503909063) (lf 12819136548) (lf 15503909063) (lf 15503909063)) (node (lf 1135039063399416036) (lf 846766895268331556) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720907) (lf 10200834072) (lf 86321394720907) (lf 86321394720907)) (node (lf 59927477723173) (lf 116553870311468) (lf 59927477723173) (lf 59927477723173)) (node (lf 12396716465226540220432) (lf 909832140035276850) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1135043461781422292) (lf 129754989428796) (lf 1135043461781422292) (lf 1135043461781422292))) (node (node (lf 117108525703317) (lf 14228414548) (lf 117108525703317) (lf 117108525703317)) (node (lf 93696104730989123407757334) (lf 116561118134336) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 138003407855819) (lf 1062926485121237000) (lf 138003407855819) (lf 138003407855819)) (lf 1056863)) (node (node (lf 103914386186381) (lf 7084333434206809341976) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221912093) (lf 122607894986760) (lf 35738221912093) (lf 35738221912093)) (node (lf 1941733) (lf 129751768203276) (lf 1941733) (lf 1941733)) (lf 3522845))) (node (node (node (lf 13221798021) (lf 3342701) (lf 13221798021) (lf 13221798021)) (node (lf 6715398561535624495238) (lf 864783491727196200) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 99740291233317385855918146) (lf 1062972118612672548) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943823) (lf 108862791794726) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 837761900606865448) (lf 9731956875) (lf 9731956875)) (node (lf 131403384938639) (lf 954858784151928878) (lf 131403384938639) (lf 131403384938639)) (node (lf 8929188018558074372242) (lf 1062954527768805432) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 13872528070710259417144) (lf 15570108496) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 12282159251) (lf 85771570872336) (lf 12282159251) (lf 12282159251)) (node (lf 66524816023607) (lf 1117009263874179148) (lf 66524816023607) (lf 66524816023607)) (node (lf 68725718556701) (lf 1062942977795899400) (lf 68725718556701) (lf 68725718556701)) (lf 2023647)) (node (node (lf 270363) (lf 105563317338136) (lf 270363) (lf 270363)) (node (lf 16980091037) (lf 12818939916) (lf 16980091037) (lf 16980091037)) (node (lf 16577781959) (lf 1062926485121794060) (lf 16577781959) (lf 16577781959)) (lf 3457325))) (node (node (node (lf 13745036271621) (lf 3375485) (lf 13745036271621) (lf 13745036271621)) (node (lf 101716168335525) (lf 9298023796645367906344) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928551710789) (lf 882810541734133802) (lf 59928551710789) (lf 59928551710789)) (node (lf 140753663541484) (lf 11409162282) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 87970662170764) (lf 1597484) (lf 87970662170764) (lf 87970662170764)) (node (lf 16308986035) (lf 1116992771199696950) (lf 16308986035) (lf 16308986035)) (node (lf 121510330785941) (lf 1044942872669577284) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980598971) (lf 1062950674377605176) (lf 16980598971) (lf 16980598971))) (node (node (lf 101165338640532) (lf 117657408552976) (lf 101165338640532) (lf 101165338640532)) (node (lf 136901614297241) (lf 119860995244116) (lf 136901614297241) (lf 136901614297241)) (node (lf 1827031) (lf 1062952873400696840) (lf 1827031) (lf 1827031)) (lf 17249018049)) (node (node (lf 1564823) (lf 9150548914451132366872) (lf 1564823) (lf 1564823)) (node (lf 11806492703664705601568) (lf 990868890211549196) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 136904835899561) (lf 115458653700116) (lf 136904835899561) (lf 136904835899561)) (lf 3506491)))) (node (node (node (node (lf 1335429) (lf 3260743) (lf 1335429) (lf 1335429)) (node (lf 303139) (lf 7084387479601361141788) (lf 303139) (lf 303139)) (node (lf 97926681115943859833552900) (lf 909832138022010900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9224444023324234301610) (lf 101166076067876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476885643) (lf 963859940119330832) (lf 11476885643) (lf 11476885643)) (node (lf 837765199679471754) (lf 864793387331960876) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717199) (lf 1826896) (lf 131405532717199) (lf 131405532717199)) (node (lf 2072819) (lf 12348686392) (lf 2072819) (lf 2072819))) (node (node (lf 10182728842672787832836) (lf 12886237248) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1548453) (lf 9298113878533520130106) (lf 1548453) (lf 1548453)) (node (lf 8120885333) (lf 990907373118521426) (lf 8120885333) (lf 8120885333)) (lf 139105067180221)) (node (node (lf 33537319477269) (lf 92369177608216) (lf 33537319477269) (lf 33537319477269)) (node (lf 7010609527555859234970) (lf 129755190755423) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990819) (lf 7453250294686092181516) (lf 1990819) (lf 1990819)) (lf 3457297))) (node (node (node (lf 4630585349) (lf 3318163) (lf 4630585349) (lf 4630585349)) (node (lf 1368103) (lf 113260167282716) (lf 1368103) (lf 1368103)) (node (lf 15637995717) (lf 1004403882979688484) (lf 15637995717) (lf 15637995717)) (node (lf 138554371817700) (lf 909817290051633188) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 79174300680324) (lf 756694358065217564) (lf 79174300680324) (lf 79174300680324)) (node (lf 11068532865973856059404) (lf 136347495530540) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 50033618214931) (lf 1004423675128807474) (lf 50033618214931) (lf 50033618214931)) (node (lf 16712130803) (lf 120959433146436) (lf 16712130803) (lf 16712130803))) (node (node (lf 10537312389) (lf 14631329882) (lf 10537312389) (lf 10537312389)) (node (lf 135802102669479) (lf 119859653066816) (lf 135802102669479) (lf 135802102669479)) (node (lf 9224371956933029675162) (lf 81369229328392) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 909407)) (node (node (lf 103914654638221) (lf 7084369463003828371480) (lf 103914654638221) (lf 103914654638221)) (node (lf 11658630518499585654812) (lf 122609103093768) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 1876133) (lf 8117396131735627300876) (lf 1876133) (lf 1876133)) (lf 3195173))) (node (node (node (lf 1543577607) (lf 3457393) (lf 1543577607) (lf 1543577607)) (node (lf 8486322024707295297670) (lf 1116985074618040360) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206509461643) (lf 1004403883113906214) (lf 129206509461643) (lf 129206509461643)) (node (lf 16040714415) (lf 129753513033766) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 11275624488) (lf 11745222795) (lf 11745222795)) (node (lf 1071961176664227982) (lf 117659421818926) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6241820755) (lf 1004410481660166204) (lf 6241820755) (lf 6241820755)) (node (lf 17249018089) (lf 127558113624156) (lf 17249018089) (lf 17249018089))) (node (node (lf 14429905047) (lf 92368640737296) (lf 14429905047) (lf 14429905047)) (node (lf 35737953443865) (lf 14630469708) (lf 35737953443865) (lf 35737953443865)) (node (lf 139103053766813) (lf 13153894408) (lf 139103053766813) (lf 139103053766813)) (lf 9445859000902036996286)) (node (node (lf 778267) (lf 954846689524023320) (lf 778267) (lf 778267)) (node (lf 516155) (lf 860290892316508172) (lf 516155) (lf 516155)) (node (lf 66528037642281) (lf 90169885884436) (lf 66528037642281) (lf 66528037642281)) (lf 3506479))) (node (node (node (lf 9739988966106397196292) (lf 3473789) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 101166412513444) (lf 1116985074618302504) (lf 101166412513444) (lf 101166412513444)) (node (lf 59928551710733) (lf 1004418177033715754) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986896947) (lf 129753781469226) (lf 7986896947) (lf 7986896947))) (node (node (lf 10738606220) (lf 138549404860460) (lf 10738606220) (lf 10738606220)) (node (lf 12416606373) (lf 131953610063926) (lf 12416606373) (lf 12416606373)) (node (lf 14832804037) (lf 909835989198389318) (lf 14832804037) (lf 14832804037)) (node (lf 16846250171) (lf 990895278289190972) (lf 16846250171) (lf 16846250171))) (node (node (lf 3959660571) (lf 138548129792016) (lf 3959660571) (lf 3959660571)) (node (lf 12416524441) (lf 9150666041026793046100) (lf 12416524441) (lf 12416524441)) (node (lf 827427) (lf 6051198665889813790732) (lf 827427) (lf 827427)) (lf 3187075)) (node (node (lf 8191210140627507527822) (lf 138548666662936) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 9445602264933595545760) (lf 1062926485121916940) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175145129) (lf 828743700665794580) (lf 16175145129) (lf 16175145129)) (lf 3375425)))) (node (node (node (node (lf 1335431) (lf 3260747) (lf 1335431) (lf 1335431)) (node (lf 1351843) (lf 102265050841116) (lf 1351843) (lf 1351843)) (node (lf 1026937276495052932) (lf 990896931314827284) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 62129722466349) (lf 111061680865316) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 15944059559947) (lf 1134996725959720976) (lf 15944059559947) (lf 15944059559947)) (node (lf 8633913991695749628042) (lf 12482723884) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 1071978770998050958) (lf 15570821224) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 2072825) (lf 129754720993336) (lf 2072825) (lf 2072825))) (node (node (lf 10182981046451145187332) (lf 116553870311459) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (node (lf 1549304248285167640) (lf 1044956066809110620) (lf 1549304248285167640) (lf 1549304248285167640)) (lf 141304224653501)) (node (node (lf 51131384569869) (lf 819738698689380376) (lf 51131384569869) (lf 51131384569869)) (node (lf 9224227823600260169882) (lf 122605478772744) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258149) (lf 101164465455116) (lf 7047258149) (lf 7047258149)) (lf 3195157))) (node (node (node (lf 2483200005) (lf 3342691) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120682653817520134) (lf 119857237147676) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15570878660) (lf 909832139095752740) (lf 15570878660) (lf 15570878660)) (node (lf 7584211047) (lf 8707908128071660404772) (lf 7584211047) (lf 7584211047))) (node (node (lf 1171471) (lf 864780749122306076) (lf 1171471) (lf 1171471)) (node (lf 61026049810471) (lf 14362001452) (lf 61026049810471) (lf 61026049810471)) (node (lf 133605092925651) (lf 882810542673657912) (lf 133605092925651) (lf 133605092925651)) (node (lf 16577880279) (lf 127556637229126) (lf 16577880279) (lf 16577880279))) (node (node (lf 7822122132367603810436) (lf 16912769148) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7010591510958326464662) (lf 9150666030031676768320) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294605) (lf 11006148616) (lf 51133398294605) (lf 51133398294605)) (lf 2105583)) (node (node (lf 121508719730837) (lf 9150404799263056248856) (lf 121508719730837) (lf 121508719730837)) (node (lf 106115557187741) (lf 129757338238984) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047274535) (lf 882782498147827724) (lf 7047274535) (lf 7047274535)) (lf 3326245))) (node (node (node (lf 11208351879) (lf 3252619) (lf 11208351879) (lf 11208351879)) (node (lf 57727112241189) (lf 7084369471799921393704) (lf 57727112241189) (lf 57727112241189)) (node (lf 1053955576127045770) (lf 1004423674323501094) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 13577380161132323242088) (lf 1062940778772955174) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 13892968591) (lf 100066497314860) (lf 13892968591) (lf 13892968591)) (node (lf 63225878470707) (lf 7822257256844736544822) (lf 63225878470707) (lf 63225878470707)) (node (lf 51132995624981) (lf 1004423675799896124) (lf 51132995624981) (lf 51132995624981)) (node (lf 2056315) (lf 846777890384609336) (lf 2056315) (lf 2056315))) (node (node (lf 1677893641) (lf 105562780467216) (lf 1677893641) (lf 1677893641)) (node (lf 11511308765289750265880) (lf 116562057658446) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1135028616763703452) (lf 14764703752) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067521)) (node (node (lf 1319055) (lf 7822347312344609701912) (lf 1319055) (lf 1319055)) (node (lf 1564859) (lf 891817738975625228) (lf 1564859) (lf 1564859)) (node (lf 16175145191) (lf 91269397528596) (lf 16175145191) (lf 16175145191)) (lf 3309875))) (node (node (node (lf 9740061028098951421956) (lf 3383707) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 127555698237606) (lf 117659019165736) (lf 127555698237606) (lf 127555698237606)) (node (lf 59929625501773) (lf 12819300408) (lf 59929625501773) (lf 59929625501773)) (node (lf 2056435) (lf 846770193803214890) (lf 2056435) (lf 2056435))) (node (node (lf 3422773267) (lf 878307492667850806) (lf 3422773267) (lf 3422773267)) (node (lf 12685041813) (lf 864793388137316410) (lf 12685041813) (lf 12685041813)) (node (lf 990909030104334484) (lf 1062972120894373958) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 68727732019261) (lf 8117477227315245695044) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 6107389979) (lf 7084252369413516525592) (lf 6107389979) (lf 6107389979)) (node (lf 136902151184553) (lf 138552827412566) (lf 136902151184553) (lf 136902151184553)) (node (lf 106994141370981130044981282) (lf 8559955859918876213260) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3293443)) (node (node (lf 4362346525) (lf 756690502258327580) (lf 4362346525) (lf 4362346525)) (node (lf 581699) (lf 1004396185324437524) (lf 581699) (lf 581699)) (node (lf 7315742795) (lf 8117450179329202356244) (lf 7315742795) (lf 7315742795)) (lf 3506497))))) (node (node (node (node (node (lf 90119) (lf 3227973) (lf 90119) (lf 90119)) (node (lf 10805813393) (lf 85767007600668) (lf 10805813393) (lf 10805813393)) (node (lf 1663171) (lf 828743701672427540) (lf 1663171) (lf 1663171)) (node (lf 15906726091) (lf 6272640672762163413028) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 734170311808974864) (lf 5033517067) (lf 5033517067)) (node (lf 90068884532267570048622626) (lf 11677319212) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 59928551661581) (lf 13289119814) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846315731) (lf 115460666966066) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161207443) (lf 927843788759089210) (lf 14161207443) (lf 14161207443)) (node (lf 12685090981) (lf 9150449853951027707962) (lf 12685090981) (lf 12685090981)) (node (lf 118211661586583) (lf 1044946171204460618) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020102025499227553852) (lf 8707854102468317904964) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 14698127515) (lf 756688303235072024) (lf 14698127515) (lf 14698127515)) (node (lf 32439015923739) (lf 138554572243056) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925351) (lf 738667310071709708) (lf 1925351) (lf 1925351)) (lf 3293449))) (node (node (node (lf 1335443) (lf 3293521) (lf 1335443) (lf 1335443)) (node (lf 10773096719422698307588) (lf 7600923335263932383260) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 14430101703) (lf 1062972117538930708) (lf 14430101703) (lf 14430101703)) (node (lf 110016824868412175078228012) (lf 129753378816036) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 42334217805837) (lf 878301993096364056) (lf 42334217805837) (lf 42334217805837)) (node (lf 59927477723179) (lf 1080969471201902636) (lf 59927477723179) (lf 59927477723179)) (node (lf 62127843434513) (lf 860288695843356722) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072805) (lf 115461338054716) (lf 2072805) (lf 2072805))) (node (node (lf 14295408787) (lf 13825761358) (lf 14295408787) (lf 14295408787)) (node (lf 65424633258023) (lf 1135012667535753280) (lf 65424633258023) (lf 65424633258023)) (node (lf 104576584825608357357961242) (lf 9395339272) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 9445872513899808129212)) (node (node (lf 85837127663781805736230924) (lf 1116976278525018136) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 33539064438813) (lf 1826824) (lf 33539064438813) (lf 33539064438813)) (node (lf 1908965) (lf 115458116829196) (lf 1908965) (lf 1908965)) (lf 3391773))) (node (node (node (lf 13221601413) (lf 3342697) (lf 13221601413) (lf 13221601413)) (node (lf 127005875314855) (lf 783718697226567720) (lf 127005875314855) (lf 127005875314855)) (node (lf 50032947060747) (lf 990882084351082532) (lf 50032947060747) (lf 50032947060747)) (node (lf 16175194343) (lf 101166210285606) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154239495) (lf 1116982328255512604) (lf 3154239495) (lf 3154239495)) (node (lf 96218744414351) (lf 7822239238048180518958) (lf 96218744414351) (lf 96218744414351)) (node (lf 120410953375891) (lf 122607895183416) (lf 120410953375891) (lf 120410953375891)) (node (lf 9150697582724241866934) (lf 129755928952906) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10268893319) (lf 9150269686876188377104) (lf 10268893319) (lf 10268893319)) (node (lf 1515577) (lf 981901273039798348) (lf 1515577) (lf 1515577)) (node (lf 68725718605853) (lf 11140382728) (lf 68725718605853) (lf 68725718605853)) (lf 2056415)) (node (node (lf 8117414157133615939724) (lf 9297996766251510611992) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559197) (lf 1004393985764278284) (lf 12953559197) (lf 12953559197)) (node (lf 15638257831) (lf 8707773006888699510796) (lf 15638257831) (lf 15638257831)) (lf 3260715))) (node (node (node (lf 891803995751956615) (lf 3539321) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 57728185999397) (lf 864783492532666408) (lf 57728185999397) (lf 57728185999397)) (node (lf 59928820162635) (lf 801734198536060970) (lf 59928820162635) (lf 59928820162635)) (node (lf 1153054011731837160) (lf 107763548586026) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10035389081661512728588) (lf 117658683621420) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 12282388627) (lf 8855301946572114755638) (lf 12282388627) (lf 12282388627)) (node (lf 51132995510293) (lf 1004418178778546244) (lf 51132995510293) (lf 51132995510293)) (node (lf 16980599027) (lf 8707746009480191049784) (lf 16980599027) (lf 16980599027))) (node (node (lf 828750302635278484) (lf 113259361976336) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 106115288719513) (lf 136353267253326) (lf 106115288719513) (lf 106115288719513)) (node (lf 778327) (lf 990893079265738760) (lf 778327) (lf 778327)) (lf 17249050865)) (node (node (lf 1564827) (lf 9150539907251877609496) (lf 1564827) (lf 1564827)) (node (lf 11806208975238779568160) (lf 945860934504169484) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16175145189) (lf 107762072190996) (lf 16175145189) (lf 16175145189)) (lf 3277113)))) (node (node (node (node (lf 1106053) (lf 3162439) (lf 1106053) (lf 1106053)) (node (lf 12953329809) (lf 6863008536317934354460) (lf 12953329809) (lf 12953329809)) (node (lf 11953868503918561476612) (lf 882786897200971796) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16846250187) (lf 6789167521225479897124) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476770955) (lf 819744752043212816) (lf 11476770955) (lf 11476770955)) (node (lf 129205167055019) (lf 954863182198259756) (lf 129205167055019) (lf 129205167055019)) (node (lf 100949364644900102929465358) (lf 655423) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16712098005) (lf 107764488110136) (lf 16712098005) (lf 16712098005))) (node (node (lf 7748434236364146507923) (lf 107215269232704) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515685) (lf 1135009369000869946) (lf 1515685) (lf 1515685)) (node (lf 1108007568553951382) (lf 122609640030288) (lf 1108007568553951382) (lf 1108007568553951382)) (lf 14020102025498287898684)) (node (node (lf 14698111115) (lf 756688305382555672) (lf 14698111115) (lf 14698111115)) (node (lf 103916399648939) (lf 105015709261880) (lf 103916399648939) (lf 103916399648939)) (node (lf 1990891) (lf 93467883945996) (lf 1990891) (lf 1990891)) (lf 3326221))) (node (node (node (lf 872488965) (lf 3211609) (lf 872488965) (lf 872488965)) (node (lf 11342749829) (lf 9150449837458353291292) (lf 11342749829) (lf 11342749829)) (node (lf 14430036103) (lf 14966620196) (lf 14430036103) (lf 14430036103)) (node (lf 1135039063399416036) (lf 8560136017098110894116) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 86321394720901) (lf 10939990040) (lf 86321394720901) (lf 86321394720901)) (node (lf 59926403915789) (lf 117653516156972) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513271052884082704) (lf 1004413779524010034) (lf 1513271052884082704) (lf 1513271052884082704)) (node (lf 2023543) (lf 111063828348996) (lf 2023543) (lf 2023543))) (node (node (lf 10268876933) (lf 14362632278) (lf 10268876933) (lf 10268876933)) (node (lf 101717107957927) (lf 9150539929242110165056) (lf 101717107957927) (lf 101717107957927)) (node (lf 120410684874907) (lf 738671705165299720) (lf 120410684874907) (lf 120410684874907)) (lf 1007727)) (node (node (lf 121506572230797) (lf 7600842268271616311320) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311917) (lf 122608700391432) (lf 68723839311917) (lf 68723839311917)) (node (lf 15906676933) (lf 6936804511016068513804) (lf 15906676933) (lf 15906676933)) (lf 3408159))) (node (node (node (lf 882795696851353733) (lf 3285391) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 8486322024707362447522) (lf 92364077367336) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 99740291179273090748661770) (lf 765703202493775910) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943791) (lf 111061815083046) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 864783498371137576) (lf 9731956871) (lf 9731956871)) (node (lf 855780147877691534) (lf 11677564974) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 1062972119954849848) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712130793) (lf 15838576720) (lf 16712130793) (lf 16712130793))) (node (node (lf 14429642899) (lf 9150287701274697891856) (lf 14429642899) (lf 14429642899)) (node (lf 31339772715033) (lf 1135023662652096588) (lf 31339772715033) (lf 31339772715033)) (node (lf 68725718491165) (lf 11945787400) (lf 68725718491165) (lf 68725718491165)) (lf 2023615)) (node (node (lf 270351) (lf 8855301930079440338968) (lf 270351) (lf 270351)) (node (lf 1135012671898730652) (lf 860285394758287372) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16577781927) (lf 8560235083095773691916) (lf 16577781927) (lf 16577781927)) (lf 3359023))) (node (node (node (lf 22541129293829) (lf 3391869) (lf 22541129293829) (lf 22541129293829)) (node (lf 128104447402149) (lf 963862685006004264) (lf 128104447402149) (lf 128104447402149)) (node (lf 42336231399437) (lf 1004410480452206634) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753663541480) (lf 115460130095146) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 9731948684) (lf 131952334995500) (lf 9731948684) (lf 9731948684)) (node (lf 133603213631667) (lf 113261912113206) (lf 133603213631667) (lf 133603213631667)) (node (lf 14295916741) (lf 1062957277017636932) (lf 14295916741) (lf 14295916741)) (node (lf 16846315739) (lf 8707854095871248138296) (lf 16846315739) (lf 16846315739))) (node (node (lf 101165808427158) (lf 119856431841296) (lf 101165808427158) (lf 101165808427158)) (node (lf 12953526441) (lf 131955623329876) (lf 12953526441) (lf 12953526441)) (node (lf 1827023) (lf 909834881834975240) (lf 1827023) (lf 1827023)) (lf 17248952513)) (node (node (lf 1826967) (lf 119856968712216) (lf 1826967) (lf 1826967)) (node (lf 11806492703664705568800) (lf 1044940126306500620) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241449) (lf 120956211920916) (lf 15638241449) (lf 15638241449)) (lf 3178813)))) (node (node (node (node (lf 1597573) (lf 3342663) (lf 1597573) (lf 1597573)) (node (lf 319523) (lf 837755297698627612) (lf 319523) (lf 319523)) (node (lf 15369674949) (lf 1004413777510744084) (lf 15369674949) (lf 15369674949)) (node (lf 1941613) (lf 103365099356196) (lf 1941613) (lf 1941613))) (node (node (lf 13624500363) (lf 981874338628845584) (lf 13624500363) (lf 13624500363)) (node (lf 1053944579064422562) (lf 102259682132012) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 131405532684431) (lf 14966997074) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990869) (lf 115461069619256) (lf 1990869) (lf 1990869))) (node (node (lf 10182981046451145187346) (lf 1116999922857476160) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 1548437) (lf 117660227125306) (lf 1548437) (lf 1548437)) (node (lf 5839167513) (lf 1004423677276291154) (lf 5839167513) (lf 5839167513)) (lf 17249050861)) (node (node (lf 33537050976269) (lf 9150341748868272947224) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029098) (lf 105012755791880) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8929278100447367282850) (lf 765688907835981836) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3490065))) (node (node (node (lf 1409392645) (lf 3514795) (lf 1409392645) (lf 1409392645)) (node (lf 30239724216359) (lf 116558702215196) (lf 30239724216359) (lf 30239724216359)) (node (lf 15570878660) (lf 1004406082002976804) (lf 15570878660) (lf 15570878660)) (node (lf 138554573168868) (lf 8117477209723059650596) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 85771571798154) (lf 89620667007004) (lf 85771571798154) (lf 85771571798154)) (node (lf 11068532865973856010252) (lf 138546787221548) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 102158438002440724053245970) (lf 1062954527366152242) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16712130791) (lf 129755526299716) (lf 16712130791) (lf 16712130791))) (node (node (lf 117108525670533) (lf 1135026963804553306) (lf 117108525670533) (lf 117108525670533)) (node (lf 135802102669463) (lf 131954281152576) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029609626) (lf 1044916484389896200) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 115457138689183988937637950)) (node (node (lf 121506840682637) (lf 819738700165857304) (lf 121506840682637) (lf 121506840682637)) (node (lf 11658900736126696767532) (lf 14965932040) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 15369543845) (lf 8707691942095406694412) (lf 15369543845) (lf 15369543845)) (lf 3227941))) (node (node (node (lf 2617319431) (lf 3482023) (lf 2617319431) (lf 2617319431)) (node (lf 1384489) (lf 1134999473395957800) (lf 1384489) (lf 1384489)) (node (lf 129207314768011) (lf 1004410480183771174) (lf 129207314768011) (lf 129207314768011)) (node (lf 8855513644349823500462) (lf 8707691956389057855526) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 1080956280485314600) (lf 13892706443) (lf 13892706443)) (node (lf 8781505959233624260750) (lf 136351119769646) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 5704933445) (lf 1004413780195098684) (lf 5704933445) (lf 5704933445)) (node (lf 16712016057) (lf 129757136912476) (lf 16712016057) (lf 16712016057))) (node (node (lf 7896026202252887867526) (lf 9664036880) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 66524816023593) (lf 16107044940) (lf 66524816023593) (lf 66524816023593)) (node (lf 139103053717661) (lf 13288128520) (lf 139103053717661) (lf 139103053717661)) (lf 2105473)) (node (node (lf 86441664369572614215221262) (lf 963853888912982040) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 516151) (lf 846753702135431180) (lf 516151) (lf 516151)) (node (lf 13282160193960349040680) (lf 6789140490831622602772) (lf 13282160193960349040680) (lf 13282160193960349040680)) (lf 3162419))) (node (node (node (lf 9740061023700435124228) (lf 3506557) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1044936279962468516) (lf 113260972589096) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 51132727140421) (lf 1004423674591936554) (lf 51132727140421) (lf 51132727140421)) (node (lf 8255332403) (lf 6789203553321033809962) (lf 8255332403) (lf 8255332403))) (node (node (lf 1204243) (lf 11678277678) (lf 1204243) (lf 1204243)) (node (lf 12416606357) (lf 136351656640566) (lf 12416606357) (lf 12416606357)) (node (lf 121510330671253) (lf 1004413780866187334) (lf 121510330671253) (lf 121510330671253)) (node (lf 16846119099) (lf 1044938474622943292) (lf 16846119099) (lf 16846119099))) (node (node (lf 6107144219) (lf 702645107706527768) (lf 6107144219) (lf 6107144219)) (node (lf 16711622825) (lf 119861129461846) (lf 16711622825) (lf 16711622825)) (node (lf 876647) (lf 81373255860236) (lf 876647) (lf 876647)) (lf 3195139)) (node (node (lf 1318945) (lf 9150666008041444212760) (lf 1318945) (lf 1318945)) (node (lf 1153027620231151776) (lf 1062972117002059788) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 16712016041) (lf 8707691946493453205524) (lf 16712016041) (lf 16712016041)) (lf 3408193)))) (node (node (node (node (lf 1597575) (lf 3359055) (lf 1597575) (lf 1597575)) (node (lf 1368227) (lf 8855274910680699322396) (lf 1368227) (lf 1368227)) (node (lf 1630279) (lf 990873288258060308) (lf 1630279) (lf 1630279)) (node (lf 68726792233005) (lf 11006509092) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 24740957921293) (lf 734172511369134104) (lf 24740957921293) (lf 24740957921293)) (node (lf 33538124898341) (lf 1080966172666970156) (lf 33538124898341) (lf 33538124898341)) (node (lf 1071978770998018190) (lf 15571083368) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16711983317) (lf 107764756545596) (lf 16711983317) (lf 16711983317))) (node (node (lf 10268876947) (lf 119857706909772) (lf 10268876947) (lf 10268876947)) (node (lf 31339772796967) (lf 9298276008120105762874) (lf 31339772796967) (lf 31339772796967)) (node (lf 1794139) (lf 1062970465587028060) (lf 1794139) (lf 1794139)) (lf 16980484317)) (node (node (lf 85835946946058649289785356) (lf 837753097467297816) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1548349) (lf 105014366601224) (lf 1548349) (lf 1548349)) (node (lf 7315693637) (lf 103363488743436) (lf 7315693637) (lf 7315693637)) (lf 3277077))) (node (node (node (lf 4630683653) (lf 3178857) (lf 4630683653) (lf 4630683653)) (node (lf 100617059377319) (lf 131951865233436) (lf 100617059377319) (lf 100617059377319)) (node (lf 1900742) (lf 909817291058266148) (lf 1900742) (lf 1900742)) (node (lf 7584211023) (lf 93469628776486) (lf 7584211023) (lf 7584211023))) (node (node (lf 3154255887) (lf 89620667269148) (lf 3154255887) (lf 3154255887)) (node (lf 11142112669538808283150) (lf 14630469676) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 118211795902611) (lf 1004410481391730744) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880247) (lf 129755660517446) (lf 16577880247) (lf 16577880247))) (node (node (lf 1237015) (lf 684626313297985552) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 9298276011418640646208) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605909) (lf 828752495148040200) (lf 68725718605909) (lf 68725718605909)) (lf 2105567)) (node (node (lf 121508719730829) (lf 7084387477402337886232) (lf 121508719730829) (lf 121508719730829)) (node (lf 139101174472891) (lf 860268902083624972) (lf 139101174472891) (lf 139101174472891)) (node (lf 6912794663) (lf 8117450174931155845132) (lf 6912794663) (lf 6912794663)) (lf 3162407))) (node (node (node (lf 13355835527) (lf 3375481) (lf 13355835527) (lf 13355835527)) (node (lf 31338833174537) (lf 100066832859176) (lf 31338833174537) (lf 31338833174537)) (node (lf 1053962173196812426) (lf 1044926379995160614) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 13577380161132323242064) (lf 8707908129171172032550) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 7600842263877932630150) (lf 102265520603180) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 11289668611578869858322) (lf 9297996782744185028662) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 46734814781461) (lf 1004411581708681284) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615707) (lf 8560136028093227171896) (lf 8389615707) (lf 8389615707))) (node (node (lf 3825410069) (lf 954842291477512208) (lf 3825410069) (lf 3825410069)) (node (lf 12953526455) (lf 9150539936938691559502) (lf 12953526455) (lf 12953526455)) (node (lf 138553297944732) (lf 15570108424) (lf 138553297944732) (lf 138553297944732)) (lf 8658034801)) (node (node (lf 1564833) (lf 113259898847256) (lf 1564833) (lf 1564833)) (node (lf 1564855) (lf 1004411577950584844) (lf 1564855) (lf 1564855)) (node (lf 132506789404841) (lf 93468420816916) (lf 132506789404841) (lf 132506789404841)) (lf 3359031))) (node (node (node (lf 1138699) (lf 3506559) (lf 1138699) (lf 1138699)) (node (lf 127555698237604) (lf 119858042454056) (lf 127555698237604) (lf 127555698237604)) (node (lf 51132727140365) (lf 12819333180) (lf 51132727140365) (lf 51132727140365)) (node (lf 1990867) (lf 101167015591986) (lf 1990867) (lf 1990867))) (node (node (lf 5570453523) (lf 12215148598) (lf 5570453523) (lf 5570453523)) (node (lf 1548467) (lf 7600923351756606799930) (lf 1548467) (lf 1548467)) (node (lf 1761367) (lf 122609103142986) (lf 1761367) (lf 1761367)) (node (lf 70926889492573) (lf 8707773037675025088580) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85232590957988797898440714) (lf 85772107743256) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 136902151184537) (lf 9298276023513268551766) (lf 136902151184537) (lf 136902151184537)) (node (lf 1892581) (lf 6272631652368769122316) (lf 1892581) (lf 1892581)) (lf 3326211)) (node (node (lf 2214797329) (lf 7084306414808068325404) (lf 2214797329) (lf 2214797329)) (node (lf 614467) (lf 12819005460) (lf 614467) (lf 614467)) (node (lf 7315742763) (lf 8707745989688981749780) (lf 7315742763) (lf 7315742763)) (lf 3522881))))))
set_option maxRecDepth 524288 in
private def p28057 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe5e1ee8396872b0f741ca4253843e094a127c21f049d095610f82548537088414d44d188121342265c4090995093610f824c8a2715b428945118ada1442287c56d0a1d0cf61ef833c86830f7c1a042f184460bc214ec221053910ce202843288bb101c22e445f880e117a267c409099d142e2b6850a8a1b15b428643f387b60fca1fac3db07e90fc61ed83f08a7315ac29c45358ad614d2299c56b0a6514de2b58536a00b1014802500386da400a810c5b11f153f8e2048fe29f9308847e44fa784123e9a7a8c56d1ea13d561ef8f548ce3087c33847d980961f6280fc64b0cdd4076079901b80ba094280cc2831c19405e6e682530b8e10f23d7c7af03ad405608d90139f5a104a808c05d03e9403e10580f2a01b03e4530500b84120fda804c5af0839401e314862b0b2d0b363aa82cd03e9401603285d10865036606c80d50055104e1fd8412a0070f7c35d8149068140066f78ea9032e36a2266c40909993ffe1f080d11e8d3ff60a58fe69ff715fc05d4ff9843a171c7c9800f04a53fde0d087ad90021eb27fac20b02cd3fce37683969fe3145453e4fef8a3614544f54fed8c8e19142cb486587be052419e486390ca218a52ecfed14ba26341a6898894bb0d641a98a5c9fdb0d6c1a8835713693fae2e385f89fd3165c2fc8f7d1ed53eae2db8faa94c30fec01f81191f5a104a266c68b0999265e53089969fcf15b4360842d0a21133608684cc93a327444e283a1134d2ba63b38f6b1fc2165a535c4070c26165a1ccc3dd07312986535835506962982535ca6b069e2ba24dec04d0839265e4de8997069227427efcfdf040a078c0e24fe5820a133a7f1c56b0ada13227f0c5cf0b961d52170c21b05c13f7e10281669fbb0ac46c04fdb8dda0e627b5c7671ed53f663b483f49faf10242664fd58b6202ea7e9c5bb00b2176403c8fd1908a1e1e41a87869f9f087c2e3824e9f9b0f6c10683c907e90b1605f82c487370f741cd4fcb87ba1bb41cd4fc98c26025c14d42d587c20b527e3c3db04120fc27e2cd8f1b3e0a9c6d64fbf8b3617626e9c2d11b8b194c3278596881f0fec2074dbf9b8a3efc6df846d1ba53efe6e28fbf08d637027e1c59b08253f0610e826d068209527dfc4711b8b371c6e284831b753ef66f1815d1aa13eee3a187390db53ee60a5850e9e0f11cc2378f069f6700ec7d94fb783b2078c0b44fb58432021c1454fb38b3e1052405c83510153ec60ec81e302dd3ebe7a781188f4320d43d04fad901a1e8e3f987a29f57013405d46f98b0e162437c4dcd8ba237327d4c64107b202fc161485390de21c44294fa787963e963b483f69f47190430d865e9f431d741f54f9f841e0fda7cecf7d0eca1d5236cc4050ade15b421946d38da61b643aa47d790d21f5a07ac0f50c3618745ad40f59566186456240ef81ea07740774f9b84163e6606980ec82e3386412d8e4a82db05b40ed817086570f5c1954f97806a104403a8f958f0620127c9c5ab01753e4601a84109f1f101402f80dd08653e362d58f8b808a02ea7c4c09108b53e1e0c3818308b53e162b68637005606040fa4f838fea1f3e43e87ce9bbb05746ea825b1bb91e9e43887a69f0308347bfc14b02dd3df637486e70b2d3cae1078f0b81a203ca780ce1f1ca2096c6ad42338c16195a05dc21d046502de05b80110175094610f82509df7024422e4dcd843e3caa6e1cecf08da3b026decdc31e0236f477d4dc39b8611bc2368dcc9b873c2c2438dc29ef7183c22e845900461bbc2cb4e3b84b638ea1fcc3db07f13de62d386d70bf13dde37585550e4d36f623a846d1b7912762b780dd09393dd6048845e9ee71bbc26085349ee3169430386309edf083c07941038086040c0154f6d829208341b3816e9ed719143aa41cb8ad60f7437b8754839307240ec81ca845716741154f698b7e016c2124f67841605ba7b2c0771ec71ed43c1c86b0f053d86325866c9ebf08541154f5790961eda3cfc21500723d5a3bdc8090ef61e7c08d4f5d816206a40d881f49eb710443138f59900e212e42e884a9eaf0abc1164f558d8a05541a04f538cca198c3aa4f518d8a05542874f4f8f723d36427879e9e971b3c36a87549e9319243364f478c960b527a2c08f01613d062038f408ce3171c138833300c2094a335c66b0e7a19c27a1c5fd08e2189a7a0c613012e117279fc6f5072d3cf62bb85d68207040c08081f4893b195424e42d387c20b4a79dc56f0caa1282424c56f09391f0e42487c290331cdc330887b10fa2142407c86910311dd63ba880e8fb3100c3ec4f3990d21f0a408c81110353cde2388eb49083052c0fa482d8ef620b23bcc77910811f6e3bd87da90231de4408484990d221223ecc5b309f61072167c3e1059d1efe43487be8f8b1f6442e87c48f2b215c3ca4637829e054c01546338c6e16043194f3582a205340154f338ad6034c067802b098614d4299860f08b93cc60a3814500550fde1ed83f69e5f1bac0c385349e5b19b42d2866e9e57019412943ed87a60fb2794c09f01c93c9e6c782af1ce93c966c08e2705523832791c1db03c6071a790c205029205ba78fc1dd03ca071a114c21504513c763a08739030a0e6278dcead0cb63aaa78ccedf0cb63b8278bc05d00c207d278ac0470839380e26b84e11c053c4e1fd84e5081d3c4615882a71b1d3c3e15382ad1c19) (ReplayFast.packedGroup 6 0x81c78590f90c2e18a487f8fcb16362d6459c8ac315ae2d9c1d082830196399484f87250fa239c43e590589f073e0c16150ff8532024c04780f09f970f147e550fd85060e8415a87c90f9a1f3c3fd82c30e560fb287dc76712e62d64252905b16cd43e62fa866aa1eb43d44b950f7830a3f6a87acb8509522d62879c09f1b0104c60fd875b0142423a090c121026200aa878c4bb0a1d43be02b823ca1d3195487450ed859e07ac1a250eb8dbe1c2a3f1c14303ad1cde0aa85108c731f8c39b41d38c72074a874c0dd05a9439e0c281c4a1cb12747e48fc08f331d6c0fd861b013e1e62871c7390e7a438629b90df83ca212286ec0431e89436e3d68708a1b3079429b50d5847e0b44167874b21a9435e11f82d521ab07ac1a14fc181ba3f02869c78f10194346397870aa19f1de440250cd8e921c9a865c0472011428e1ee90a2a193079407950c78c262122862c42b0935370e6e18eb0a18710ac24f50c1884e10da85fc3ed03461eac3fe50bda0e2104a85dcecf055a387a847c619211d3e7e3b78f9ea17302bc7c250b78302060c01550b5829614427d2c20f1f493f2e0c28fcaa167060409281c4a1631cec3a18726909b1e3c42650af8eba0ebc83c50ad9b5236842358da2891f207c24750ab85063992854c6bd0ea9429e22290a58c86123a851c6f107321a163428754a14308241fbc76f07ed427e32182c2a13b176484dc7790f69426639e82d4a12f00ec0555095a12a12142398eaea12b3ad42378ec2a1271bd41cd5091840a05ba847c0bf0c821e62846c1750746068a845c3b10eba0fb2844c0bf01cd421e3a2839aa10b05d4370838ca107182414b48418ada2102840c75d20f941fe3b7866ea0fb0fb4385907b90721fda83cc203014640da81ec2830719074e05e81d3207941de25d8fb8a0eb17d47995073859e0b54327829aa0e31ef4406506f817e0a0c0738fa920db1f3c3c8506b8dee14e2834c5390a6e12ec2b05067841603aa832c149068140b631f902ca0c702fc81b5061808602ca81bc3ed206e039a82fc0cf01e54176320903b10b6197a3d6c7ad10f1416e2fa8f128dcb05f4372838c81cb096c072505988fe0ad26e9cdd30345415e0ee81eb02d141560a48342a0a710a42cb5051854638fa827c0d301e541362e38250a097061c29b504983ca03b2823cf570c4d4116102812d03853f76370886f0c820a0c428c8510f9e1fa47ee82c2a087064437b8536a083044c0d0503f884e127c3a58510a07b0e3414082d2a07707f481cc76307d940de3cb87fca06b034416942b787da0adc819c7cd0ff540c60688fc2a05f05240b5502d8182123a330c83b0cc140ae04880b8a05311e46d050278e520fb242dc7ff10b5405e1aa83e69fbb074c1c64fc38c960b4a7e0c65505a5149e36f85269f67214c3854fa383d605ba7d0c2631c493e5e10483f88eff1df43bf4f918b8a3dee2d285f89ed708341fc4f5d83ae1ec23ccc0e70cbe1e6442d4f5b8c92127a799c6490ccd3ca621385109e2719243374f078c960b426e9c09b01dd2ba610f8ae894bb033479942cd87c20b324cbc0431eb922067e0825090ff0fec7ad487d843e405a43dc3e11ba521c61fd8f9690df1d6c7d1486b83f63ca2434c4751e0d21762438fb290af00d47e148558dd23daa427c2ad1fb90b161ec82c4907b29744cb43d387a63e8241bc3fb1f2120d63b7866c845708541154821880e3dea16fc21b05bd089e10a822687df0f4c1f742c387b20b0a143c219050d0a2e10c828a85130864144442587fa1092196c3d7065908f610b823c857f0f6415f444f87fe113a160c3d9058108b610a822c85c7086c17143eb87a60faa1f4c3d307d10f9e1e983e688230fec2084801807e3c4a20ac3fb082912de20084b688470ff4211448f8ad2123a044c80101111ffe40087fe8fc720043f1479990021e620ebc83703ad1eae41b87aa8fe720dc4104797906e1e5a006c7f300191ef63f987bc8f1f1fcc3c747898fe61e223bec8350ef9209e41a88268f1b20d43c6483b90ae21523e9c8570fa51f3642b87cc907321c4437483190e220c23f5c8710fd51f2e43887ca8f4b21f43d2481f90fa207a3f4c87d0fd11f7e43e87de82ff213c0bf47f1909e1fc23f3c84f0fcd209642e8824905f21ac417482390d6208a2bec8690af91dce4348772905721a4415473791021cda3d8c87f0e6d1e9643d87368afb20e42be478b907a15f23bfc83b0af9075e3d881d682ff1e940bf40898f160222006c77f00191df63be800c8eef1ddc00647738ee60032812c04b09ee10721c5c3d507150e361ea838c8a4f1594293445187fe1142226c3ff089912e620084b89c0713947015009880640227fcc26f1ff13fce1ee8ff29fb30f6c7ec4f1588063c524dec40313793ee62b68fb894d708845354fdb87ba3f6a7f2c4091fc93f361b88fcc9f6b18047da4f87880e3e1a7c4c4071f113dd62038f748f3f16843cf4efb880e3bea7b4c3fd1ed13dce2b58f729e8f0f847a34f3f87ba3cfa797c5551e5d0b461f082d085af0f8416b44a18ade128214ac22105290a661108298852f088414b5023880e3c52298c56b0a611076201841c88c3101c230445b880e116a22cc40708b1126e2b7849a893315bc24c449f8ade127a19fc3df067d0d0e1ef8342868b0f7c1a244c9881213221cec3dd0739)) (q (ReplayFast.packedGroup 6 0xfec1ef83e107b6066c1d583a317d608ec5f9871f15d62b2c16e8238847711b42fe8626847300b410b83dd07c208ec11c878b0ee617ec03f829c832b0a7c1568bc922ca2fca07ecc2d2346320a042c7f1068e03e401683d1070a17fc0ca82e305be0a1c14587010dfa19d41928237057a0aec04287b114c6075c0fc80fc832b03e401683d1070a17fc143828b05c60edc1dc82df0c460af415d80850cea19dc3b18195064a3d728d1d16d09ca2ffa1dac5ad02ff181c31a40fd870a1fc41da82010eba0fbc3fe87f503ae1e9407e80850dbe05fa531c3dd07b604541d88a6306ea26fa8b6d16d22ef45a4631516d8b46010414f917899df08b42368ce58f76202c20a4cd18ffe219a65ec76107dd31b62c0858f0d5930362bc82e0844f089c1818c2c844f45b401691770b4616845ec8ce519de0be417f8305234632f46688c0d18da096401e91a5053e089c3dd87a122eb13648ba46258bfe18928edc04123b63d7a8eec021002602d2059c013004202ca8edd1db00593d6620a8f590c4945de1828bff23ba320c27291a5005a010412c91771ebd469607b91a4a3bb0be463e407380ae056c03951db84b231f28ecd0bd0455475e17c8276a3ab139420951a387ba0f8430491a2a3a70abc11451d18a4211427abcf570c49472602c91c8a39f196c2eb4f438156151c7a151cd80ee3f442eb51cb8d9617628e4c48d08451f161c287c4a38f2f248cf8be0a38b16ec2eb48119022113a8decf63044d468633f8fd6a33303ec08c4c51a3423d7a016cc5107be0f8401691991f9e09bc8de8c83238a010401a8b9ea38b0f7c1f08fcf04de30b42d183df07c2171c12a80511f9e095c7af87bb0f0e45fc5d251c3837202e28e0c163235946961ee83df234946fe01a84131f2a01da8d3c041234d46f61ef83e11f9e09c463e51bb86a60d645454ffb87be0f84126800f07be0f847fd824ea373161c31a518587ba0f7c1f08297230a0a528dbc787235946d62d686ad0b1e18b28d9c57f0b0e18c28d8c6071df546be2d6871f0d59455602091551ebd46b602c8078a35700f40ad8265228146a633f810509e63f5a8aac7b50ef245528d3d0bd1ebd469634082f0a347023c14e51a18f76202c208519f87ba0f848cec613012e0a72016c5b30059466e3649192805b00b48cccc51231a10fa016c74f18a246340f68511005a077c1ef83e11f9e09c40b785f72327464c5a851978c02113a8cac9db23234644576519396b214644ec519186960d4c5924815905a205284ec59d213a08aa8c7c0330455461e0998168a2bf006405a4cf59ec601e2638c51912d900b6628802d192130f67b1822897bb15a406581d69767057403c4b9781f2457a215c78100f100b68c683dd0ea607c41ef83e1093e10ac4de841d001e0044009802d0096011c126825504ae161c2c485e5053a11741788b9708d2305467a8c71176630f465683fd04320a84040805901f2461c1134b9797de2efc5ee8bcf17c22e5c5e18bc907fa086c07c8059010e08ac8c3c77d0f7510ae215918f230e1d240f384ef09ea14d28c7c4f519321194645518d87be0f848c5c5d100ca09528c4c03d02b6457a8c3c3df07c2116422d91858b0e006412a442b8ea607c41ef83e1093e10a42158254a307181c7ba5181803202ca054c7b30f761edc407878d1096113c05484a70c4945fe0b18078a2fb16a4812517b81061eec3c680aaa2f342f411651778f761e848bac15f023145ce0df83dd07b61c8c1e7516f8b6645ba54ac3ab152945c633f86aca2df13d478a516d87ba0f7c086868b05e145ae303862c967b16a478a47c58006001414587c505c52b9e59e835315cd26b61ee83e107b626fc4d68283134145a61ee83e122c5459e554834b152545961ee83e12105458e0478294a2c300f48afc1191e9e08aa8aec5bb084b0164212515b807a04648accf4f1ebd455e3a0874f0db545562dd8fbea2a719e407f84b6a2a319fc7f243d587aa1b843d2514f8fbe1fd28a6c763206f080c81b514ba0e208a2344c221043e0b42342c6890d091c2e370870a844f00f41135149814207ec0d151478c1218b2852c0cb2149414e424849f08a6414a8a2c14b02d1450e10683f0a28301e47b18f5ea27f015c01a80791f2a103a89ec1910dee14d289bc0cd019e00aa1bec20f06fa44da842c3b30506421289dc2651c4944e62d18412a26f1db41fc51359aa23a6c1348e14a26718fc32e51319e6a00ac1738340a25f18dc2884103811e0884081512d811e02e2895c6b306a61b32894c51916f9448e6b4815d1bed03d689180f51581449e1a981410d660cb2892cd9d055e3852891c0f5170e187c5ab5121814e36b2786c5190a362daa77ecdbf10d23bf42438f0c8217042c08381f4a23f12ec285511d96b2276428d8b48a2370f247d25119801e006405c5117830a0f040e0511592e612945b3507d8eba1b7c2a1907ca2270f740c281f4a187036c32490c2a22306141cd510f8e721bc437a8f2d0b2d43fe0968168a18f0a6432690c6a0b343fc82c8b6709462d6282cd0591709443632a80dd093d442e1508c2ca213385c6cf82a11cc9441e21a8278a20b0e84372c2830dc9440e21a827ea203023c82d50ffa0b243d487dc207209d416e3048298839f19041d08283056a1f243e687cf0ff60b0c0e79038a0b31d9c82d90fb1f4e) (ReplayFast.packedGroup 6 0x13b42654b478b7a16ec5a0cc29200a30ea48ec56b09ea42f45ef482d8ada15bc2de85bb17f64014609481d8ada15bc2de85bb0ef7315c8028cde89b7012c80444498ada15bc2de85bb18ba401467d400d801a1dec3ec84db105a33ac237803b193e166c60a8d1701060ffc2b6856b0ade31645a28b471682247420a84b3096a112440187730afa0144210881c98b3305426b8d16905b136c41684e118b131a62b5854116a931662398b48905b11cc60a856b19ce14845aa44db982a34046828ce3090a136c5a4477b982e308460a8c1b0a4211cc2b58b548af716741e8c039045900360068c0084331484143400d993e134c27d84f307a21dec04082190af6345c6828ceb080218042cd803b08de1054401880d10560c1465a80ff0cf212dc006857d0a02014440ec5b90db233ea2bdcc9f09a613ec27983d10ef6020410c881d1a02338c2cd803b090a1054401880d105620b42bd8c59060a32ba62cc4f31a021004269856d0ade03fc25b800d0a0233dc8028c5900ae2ed2416c82b0802020410c8305195e03fc33c84b7001a15f428080510b721b6467b481d8c0220b46738521103920b630084730b3600ec20a8803101e2e2c64b477b98de31cc63a8c770b3600ec2908fbf100620ac143830518d10f4627984fb09a61dec65483d119ce338c67585210bfa20765c5881d105a0a1c1828caa87a3327c65c83d1063231221e8c3fb10ba0abc1e84cb987f62174403884b101a1e3c401880f090e00ec64f8599191a020c2fe8b8b08a232e41578319188932e60418f429953327c6868d211a3633cc23785210b3600ec20a880310560a1c620c30519711dee27984fb09a6327c3bd8319187231246228c410b3600ec6778521100620ac143830518611dee2d68c9f0ef6134c27d84f31952026c0f081e9038e335c6738ce319d63354290819d1f5d335e01c859d22f10f462ce83d0995300e42ce82ab22b2335466e8cd919ae1484677880310560a1c1828ca8a2b316b43bdc721158d103e3bd840ea19f15ac2b78f8882371e6c08d50bf96e215b47864bdfa2de07840f4856b0fb22f7a85ec7230ab116fe02d85bf084542b62778c14a13f15fc8dc509588ca12345a14c1d8ad63072824c1191e9a20242074fe58e3e15ac27c85589fc716bc8124fbf88de10527d7c56b14790f4683883d09f0715b42b5856f08b61164010858f09a111862b5856f012e184c2304f598e461572064c56b0ade116c22c80110b021072062c0c501921dca684d07b0e0d33be242841499cb0c2c3934ccd82720712665c97f13de151c4fa4cc38196427a65bc0cb0c863e0a659c1bb016d32b62b6896d0ada15bc5b084a516a1198633087fa994f41ec3844c71987a01f260ec71f0ab1132e2b6856b0995305633f8fe297bf07042ad44cb820a132a5e3cbdf200a2f1a602c56b0ade300e303845897e71bdc0c8839a97df0ec41d589be97d7167c7ac4be7a12a42b25f0c20d06fe0fe25eec3c31fb52f563b586da97a3433c2eb4bcf8b361b2c13085d8979307648244bbf98e225ca5c5c08308e6474256ec2a11a992b2e2bd84b88153020c2fe80a8958f182431a4a8f8c1218c2531c60708b91f6e14c858704a11f1e309845e8f6315640c385608f17061c29c474984d2463a380c059084519ce2dd91c8876f3ebc3cf423981fe0b8c1db822c832b00f41c280f905161f1c79c87db0f660b8c2b9822c80172f3c005831717a9002e18881950082168c11687b31e721f5c3dd880b04721c043c58bc9233e08848e3880f0f7e00b43a4874103ce1d3c5e8831f04b2002c170857b0af219cc33c823d17ce001c2048fe50a3e14dc228846d17e616b4304871f235e165c31685db0db5002e110802d0016002407f823d17ce15dc2dc85bd081219fc7f28bef0a3e169c228859708da18245f9478b870a3ed45f084e109ae2fac5f3867f0a523f92380c0410b4606548bc46fd808244e211cc4d309e613e420a8be717d619e407f846b05c60e148e34085985a089c04284d3190601042d186fd0e022f3c5df8bd5032a03e411687b30f761edc3de87d70f42212c08d819b04722fac17184eb0cf22f9a380cc7f09a645b237ecc83010a30b418586fd0b46476a37ec5a30082134c85e4085810a320a1dbc7d70f6502160428c2d044e2f341db84e1076e13948b98c1c8cef07f485f43b7a2ee0edc33b8c03005a1c0418f830b180919de2d18041005a0f741ed86770dfa03e4380831f0616333439083cf032606fc08d8ccb1e9a11ac40484148e030f741ef83e115ba2b1c1418a8e8dfb168c020802d07ba0f6c65b8721079e0c2c0df8ca7196609642358ce51ebd19de2d18041054633ba33ac415101a1ef411643b7876e168c0208cad182a03e433a8d09054645e233ac5a3008200b41ee83db0e420f3c18581930cea330a1dbc3b7076a328233ac11b04b245621dac72107690a1e07f82868c47168c1e8c04104590ede15182dd8b4601048bc42878cf212e2042c08518fd03f65ee87b0810b30b4113802d01fa2f645e78bbf0082168c07c8195045a1ecc3dd87b90f6e1ed43de87d70f42202c3f8884b0ef20c6c14382e30af219cc0428bf305ba1b2436b8bef04ba3efa16ec5ad235e1ab45f586fb03360ee2042c7d71e722e2c04291c708da139420a428781f208e4272811a84730e148e38bc901f2))) (q (q (ReplayFast.packedGroup 6 0x4024561483183fa0ec41e941cd90621fda0d3d14b18e906960d281cd034d402e1e3900aa21f028452750ff846209fa869c06104a542fe04880b4a17b422c5c250ad80ca0942853cf9500f93f360308fcca12b011c05c508d80ae34427acc0d51eb13ebe3b082011f5d422e4f8851b16dd418e3c08076a0bb1cf43a586daa02f05247b35011801e4602804c51915793f760dc80b69f9b0ccc1294fbf811a06b405c4fafa24e453c1f54f83869a26727adc35306b629227acc08f059d3d0e1fc8209016d3cbe0f580ea9a433f4403b4d1b841e0fe268bc1bf016d344601a80771a1f3e5441b4d0d830a0e62682c0d1059d3406164865699ff034467ec20701e533ee04780b499f32adc54b83a5154133de1cd9111031a02e25e8c207038129b65e8841093ff29b41d989fe90ff17f443f4cf385ea0e62677ca5713fa0ec45264ceb812a0a6252ec1e514b908e633c8238876f00e41db40a988ce02a2671c745221d21fe2cf887e8017089c005407384be01ca66fc599239d2e5e01e8b9699bb166c8aa4131895204c266bc76320b933061d48fdc9973080c8314c418b8231025f4cfef17d119d62d18674996b00e48e94cb1807a3d7a5e7c5bd179d08ee2cf823a8197032c8534caf83fe405a63ac5a318e930ee3b783f882a3054461d452189a61482634c54b18d121760fe908a87f70fec42e485787f6215a654c1110191329627991509913034c7ad4c798ed23f3263bc56b1e5d31d6020841098e706141ce4c6f808e40aa632c52908bd317683982948e6f1b1439b4c5b8b82170c3aa4c558aa63152195c6b306553166047808b05a5315625d8c53830e14d2626c20521fd31260f181db0385310630185a50b2d017e02f81f4987709141a14c2f84d644ea5ecc207019e07d2005c00b17b130ae016825b174930867f08253028e404260dc56f01a607d260ac21f080a17447be4bfd8ace2dea5f4c9f30a2e2dea5f0c613012e155422f4bc78c9a165a5a3c745109119d602086749683023c14d482d8eda2f82290c4d9105907ce0fe908c81e30d341a589f2801b2d1c856800d01e2247468b40f1801a13442908b470a0224740f981e11a2203c4656400d89a214845a3856d03c207a42b5853b001a14043ec81c316822d442a28b76968315b451d400d8a7614845a390ad03c207a42e98be9001a04440e181991682343a290cb47215a13442b785d3219e45bc5e385211a0242546874521a15a45bc5e390cf0ada15ac2808bfd19fe14845bb4bfd8ea21cfc2b6856f16a22d84251866f16f12f1e8678d171a0a14042b6856f1a2212345b04bb1905612da5d1c50122a52e2e07d80f919612d1e268841f0ba610da565c52115962e2a5a0c47f14652ac62518a76905b30542728ce6903b15b42b78b408ef715b42b7877a8db3134c2ddc5b31e2915ee134859d231200248d544d1991215bc2b6900518a5112607d9174884311242dd85bd0ae216e42b6856b0af62ac42108c1509de19fc416881d09a203dc00d8a610db205745d84b138f061e723dbc03d023115ee2248b130b7616f42b8830f062215ec416803d01f61edc08c8f4d0f723d7c1348aaa8f6f05745554621900e212c31044498b7616f42698c1508922ac426b881c8893134c2dd85bd0ba6305455884d909aa0034224916f0f6d2c4e2dd85bd0ba62c4c00687b7168e2ac45d184d509ae11248b7881c974716f42dd88170ba62c4c064857b04ce3004365874d0e7e1b6c2b88ba3103a07bc0f084fb217e05bc4f34ba3808247625a3cb1308423002589c1ef03c204440b585bb0b7a205c0af874d0ba61cfc36d86cb13e52ac62b6856f18b6401467c4aab8ada15bc5d890051745205e2b6856f1982401462a47b78ada15bc5e3478f84ba09a45d1477f8b1e160c31a457b8ada15bc5a3455d811e0a62265c789102d12ce02b914088c30c44600442189e6132a064c319180102ae2908b12801b0034602800d08c202ac5fe8c9f0966166421084b5183615ec0648c110076135c2ae84128af711845fe85ff055202042cc84f50af6304225ac4eb1829108625980ab1842122464f87510e7e199c60c865b16ad02ae2598421001a118464f831918561dfc62480ab096a30e2055c03b091217fc15480810b3215ac270887f0822200c406882b0f1e0c140558c310a8e0a1c5b684f318891dfe2308c2b0bfe0aa4040859909ee30e42bdc03b090e21fc37d8c588abb17fc1548081090e00ec2ae44b589f60322259cc27189a10860068c9f0f6e108461384b509663e0c68d44b58ada15bc2de85bb187512ce25a859d042a15ac2b784b30bf6116225ac461185e1ecc2bd44b3880215f433c8c408843300462e85ff0102003423087b7185e00e464f859d042a15ac2b78f8308b6116464b80190b0e160436c8c890b7610842448487193640946424421880215b42b5856f15622aac55784b5084212cc3bf44f789ee032262ec00d08c23192617c2af054231e23dbcc05001b00346008c2f1fca00e464f859d191a3294157879f08ea17f404184f90f6d26f62db89bc8b7f12342df4c598ad615642af84d30326105486980aa989b0c646264c2f98020c64617455d8ad62034403878f0ab91ede2b587bb0f6e1e342aec84b0156189c0c986fb0ab9315e2ce8228987733f48028c60837b06f42b584f91eb130a6304829a97bf) (ReplayFast.packedGroup 6 0x339417f926f0682229a262cd050caa193c3a280ef21923bf421c91191df614e46e284c524b1480e1198d0524da2c7e3538b1ea1ef3c3c940508b9c4a39cc1518ed8a0b3119c23c8eae9e23399c1518e189cd3386c1518e6884671a749088233079a1aa410390f7243a43ec39e87450e4e3ddc8b687530ea203bc8649209015e02b40dd916f1f122f648ef9283248a4164942908b1e1e0c3c9028f110c3a0a9c4558e629e233adc74e8ec708c622aa787cf0f1cea0a7c71346578c1a195a6dfce6505523ab22e4c2a51e2239d22c5cdbf248d08ce39e920901de45b490887450e9644642c582330e4e339491a82ff246d08ce39191f924061aa48b792270872172411991df250649fc942cea31bca354c74f8ead08ce057427289d4a5073b3c75282a71cd949fe93f9244a503399475682a31c2d49fe50683ad24a628ca2c5c58b01de22cc81d527d86b2276291ac7450e7a48d293dd073134133963a2873d19c940ee3538695178d19863b18661207549e63e78cc296072c0c1d38aa4a4ef05d433b5219843a08bc01552038e8a1cf41e18bf30e4e1aa42ad4f83a0e63e0c4d3498387860e6a4bcc979130543de901830521ed2a7e59c9219139929161d183ad152d287e1d38afc941b2a7c50683a1143d25e61ac89789167005401180b881e303c452283591371229e45388b2a4eb0c1c13e52738b4a18c2938c76307dd26de59985191399069e2d181a691570d341ac89b6914f229c1ac88aaa4df35447478e151d22168c02c8be9237d197e3b1865ea4230cb433186a924211f4e34a8fec865b180c353863085830cb43e982c0953b2a7450e83a1141548fe3b1865c9be705746f94fef8ec6197442d9038953f0eb41d18a9e953b0eb41d18a9c9e1b3c347f789e2a4173fcc9058fdaa42b059c91f9214a4db1014201843c9dfb101420184389b7f08040fe897e9427284c1d283b11439284e58e83a31485260e509834b13052c7e34a8dc495f743c42af4a4581e22bda480c18b15f522ce48088b2944329141d283b11441291652283a3163d0a760f181eb01323cc204ac7530ea2183414e8095012607d2434cdbf1dfa21a424484851dfd4106197827e922f153482048478f46211a3f0c761122d1f4e3e987e0a4d712945b252698a9e258a4d7c359135d499e798816ea4cb0434267522b85ca48ac1cc4c3d987a01e2702c74b1c0a2f1a3d6c7450e961eb24bcc97d069a25e2931c9bf069a26ca453c8ab069a229a48bc7591675240648b834b120149362d6862c812b025492652618ec20faa2c5c4050b15497e5158b0307562cea91bc341246e09d292ec1050279496e5c289f10a322de292cc5c908652bee57d85388b17101c2c5925781a6126a92ac761166d494e2518a3495f714dc2618560939f033c03349bb93760d344e74ae795f62b9a928c4bf0a1d493e0a89130a49b183414e524b86c248da924c88104f944be8b3912ea413076c9045247939a07e45155245966e2cac2518b22a487153c2a38b548b23167c688458b8b16164291bc7530e8a1d4439e9236a483182c22e523f8ea61d4491ec08d011607d291dc04b09e2107291cc60d053148de7f08254a46b0c543935233825e04ac05c4fdf82560dd47ef41a9835202e2918c375245f403c0f58f66a1930764864522d85ca2f74915c1e3068148a63228634a44f010c05c9225804204f2797c1db1e5d488e09f8344a443146456a521f819a02e290ec60d052d486e32591f4a433146c59648fd878223f290bc2f305f609fa47ec2ed1a1913062a984c0915722ac1a988fc85d308fc1b082e8a1db088410f822321d9485609780b8a427087c10e8274a3cb0d8c8f2521181de483e8658440a41b3e2c0775203830a480a675c39719d60e62905c18d053148260f580f2897b12f428741a18a9a06828efcac323be2aea903c375237548163a987450ea21cf43a591fb068644c47f085918b22195a901c745078244448fc81c0a403109c28551ff8c0618ba8fec18507820b941cc51fb843e088c19f51f98c1a15728fbc5c10bf147d630186309c0b109c8ec4bc78ca22f1a6ffc2ed0731009670284d71bfd005e00b8025017113062608c5285d30ba419f51f3830a2f72679c30719e546ee099816ca2cf1024202850aa0e746ec8b342e985d20b946e2802520e547c611184090d16165a8f7c36f07f147b61b783c907e5229645188a50b2d23ce47888f30b2d23b647588ed0b2d47ae1b19064a3d30ba41a051e79ea20e028f2c2e920c9478e1778398a3c312f428781db01e53416110821f1a09477e28d89a4a3b712f47dc51d9897a142a8e9c14b1899467e288919f0a15474604982988f5b14e40f1851283431c243d681a08f5f42140ba87eb0f5d473e0078019040e02e28e4c23504ed471e1d88a0aa097179c3354ad18aaa412a567cacf094a2b428e2c61f0a9e06943d6870ea37305541a251a5878e42827b5c3711ed5468e7ac907295f70d641a58afaa33f053c267518f85ca2f728c4c1e306890cae0a0832aa30301dc3bbc7830eed45e629b853103163f5a8bbc3d320f643aa8bac5a522e716bc220516d86de346a20ac0410829348602c8d2123894566069900e98e300cc638515586c20952084c10903e945460c88189099d453e0aa8342a29701047af514190c61b320d3c041034d44ee10280b6a013)) (q (ReplayFast.packedGroup 6 0x14343a186c103c618dc2cb84570a714c0e5e38499093e114c0f592d50b2d2d1e0f181eb168e14e25ccc15d17314c060f284930a714bfe286850b03d61d2c24f4f99840e3e6286fc49909361d2c86cc1eb0a251e7e24c849b0e8a4362299c5310a661d1486f40a981521e7a835c19120d5340e67084771a054bf6231846519d11eb63d684988ddf1bbc3798596a5f7192442452f98c32347a97bc96d09522de297ac0d3093d4bce3a584910a254bc600a8027027948960089224a5df170c35e8596a5db11f4240841d008e2fb2412c6070b2d204e4128812a5d711fc5fa44ab8ad2119c22684ab25d3208c40d52e78ed6199a972c42719114b8e2b484790cb612aa970c1bb20c14b7e0458091109111362b485650bfa1132963c569258d4b763b483f2a43b48748ce8848a5b7083c82752d987be1aec3aa47c7812e1f1a96bc015004602d278bcf1704a94b563608510a5a7192c7a392cfa59e0b42968c01901aa094c7a346878d0e1a0c3aa52cf81aa0a6a963cc75258e12aa966c05d2597171c12952c9895e4b1e4128806a58b19f433d8754a58707ec1d9809f03454b0610183af07d94afe091813501b14af65be83a5162d1ade321823705891ad635b86b50b2d4aee3b683731f2d4156346900686db0db482a52b98d724ade2138f2903d6127a95ac5f117a94ace213843ea2231ae4288407d8ede19240698f2d0cda05fc424407b80fa000403d5009878244426e0cdc12012099c1308e08a56317343aa52af843e0b5a956c20320714aae10183ec9e9f00f47af81159e9e0452954c67f09914a9e7588ecb09ce37aa6e0ce9b1b823852952c7450e7219b22f4ccc3214a1fcc3ea45df8bbe17a47be52a3801a327a08ec76b0cdd045e2d184df01f6456a002c11d000a045a950c5a50b0e181436985f8a53f06640ce8de4a4bf0d541a489b89427284c92f51d580624752039c03100e534063068d00a47306ec91c49838dda260a25ec6bd097949563af9254a3db1da48f651e98d7e47a2195c3530655476635e91d8996b168465a51e58d7e4792260c6ef098123f637888fc95a31bac56851db8d7a476a8a7c6c5229d42b62e890aca11f12a484750099ca609647124f278e420c6a6e0c25d1c8d36f680489a49b771aa48ef4b259b7a370423c848108ce36ea196c32d253e3c9c592529f86ae0d6c4e44db3a53e36cc23c84811b6136ce6d984871dc54a7e7768ee708f636da793c35513b53c9623b84651d5d3bfe2858529233d371e7928e3b1e4e0a846d64a45a0a23952503caa1148a281a6e0cdc108d211ec77f4dc19b82118c6e3529d950629f428c899494830e9c520529b8a322d9a94cc7450e96144c94bc1e30a694a562a28b6c9cfb0a8473e4c518b460104628529395022ac65588a709b07360c72e529186ae27ca2e5c5cb049d216e42d9270936f26dc59c528f946a0e8c588528d89d226f232fc65f24e14a2e28b8a7c9a03172c6804e0f9aa23a6c1318e469b07383c1548d829cbf01643a84e5785f20d12705ca4d130e0d6452a4d499a9238ac7058d449a93395c70582591a91395e6b4825b1cad382e132825f1c1539767158db7054239ea71dcf2505463c9a69dced91ac209a471343b781f20eda692cd3b1a4935c672e8e3b1ae134ee15482af1a752a762518b66803f007c72f8e3d04b635ca00fc01f1a8a09746a4401f84d2007a075ca9d01d52f7617c83111f6e2f72942cf2f02d1216e42d923ea50329a450183ad14a540e632f9038a46329a452f834d1505197e42d865ea32f021c8cb521584b601da553ca0d154d005e00b80eea097083c1e48fd894cf16bc8fa432d931e29d41ac8a66803f382c1318e3c802f0cb4940866b0be2007c8258f8b2412446c070874b002e4a149188343107a424490a528986ae0d44545528784ca351a942c017065a4a0433585f1003e482488d874b05f20c441a283812507082c0b45281865a49fc35490caa4ff198c220526f81f6137c53046238c4641c463a51f7806601d47b1822c865b1d1439e832d23ee49bc8b78726a3ef1a9c00f869d23ee110293bd0f723bd49be353832d002e007c7c580e10e960f2434e82ff06160c5c19f816d107a48c200bc01f0b96005c1038b1f81e6034480e4017843e005c88c8b1f24db172c128509d8b7a097484e52658f1201d2672c25b19c9497623c8590a4b30a8c6ef5239808613b492e4fa19f42357c91c8d3c9f4349647d08e08a4b309a412d8e52a48f357c1338d3ca47309a412e8d46a46f358469e92358546352a90ac20b242948c674e8e471aa23854453c25b114d48466a38d3d04b23542902cecf054639b2901c31102d1429e1348750a08f39cc755829f1c493d9604680b88fa71a9c3e94e4d874649da692cd250546348a56ecd2d15ba3512672c0570ea1229e02b88a696070b2491c48a78b421d460198f651ebd1a2e41b8035214d131602c80571c99100e157904685d31a2c93242338b423d7a075cb031455007e00f921121f1007e918801e8053387c1578da4803f1a7411980d11a0a48443a987450ea21cf43a58403040e0f3407587270d4e2c7c0d7801f0052459c0fa82e902ad100e35492030bde08cc9088403137a48d4262855a8807480c2f782331a0a1cf48b6921104ae03843a2874b0d2a37142048407080a100c00b916717923cbc29c855b0e4e) (ReplayFast.packedGroup 6 0x159c5bc8b51095225b406986190df615945bb9257093e114c3a2924d1a3a347c277854f18a628ea5c8c5670ca22d44254896d08524bd2260c6fb13ae02cc2b38b6b125e24c42b28b770c923cb45c88a3b0982061c5c985870c923cb431a85dd1e6530ee32481dd17fb10a424f4b938dde165c22985369723275c2b3856516ee2e445c98bed97da159c5fe8cda97db064c37d8567157a0f3c5a8807d0a9e029c05b8bec981f077461d4bfd8a9e2d425c9c5670aca2ddc0598b6b0df6192434b8f2d13ae24bc498913d208613bc2298b510b2e427c68e49d78166159c5b5856516ee15442a98b7d1476275c5c8c39f07620eac5998b1703221bdc1cc82f907e5275e059856716d615945bb85510aa6275c34b8a3b16a22df427a853b125e1cc40ea81d10e5a1c2443b87ab2292068c4b6847b090211a46448f1319e233842e2882493af159c0598b6b0aca2ddc2a98a3b16a215445be853b0e621cb45bc861909521c144b688770f5607540e8856725b62ccc1d88dd2903713ac683452b8a52341a1f7c48108f633c21c5c81b168d072e28d89d68167072c36483ef09a615942b38b7701660e2c2958a3b10da1ab42d985ad1a3a2d42436c67d0cfe314a295c56716fa134c2b1854d172614ac32492c51e5a1ab2295c56716fa2de45a891b525f10e2e05981cb0d92134c1c5877f235d0e2e1f7856701662df42b28b770a5616cc2d38f3316f22d441c5931a892f064483584cd092d14ae1f7856716a2134c05981cb0d921ab433f867d0a7615942b383ef16ee158c2b0878b0a56408c7cc896d09522de43248667258a10d40f8849e8a5715942b383ef16ee19fc33e878b0cf602cc5be81cb0d92134c5c88c470c922de41c5c619168d02ce2b2856707de2ddc0e586c909a6158c3758bfd10da155438f8b5107164c6c2958849093207c40699301258a3f5c00980b3083a2c92295c567125e24c481d438b8d4e159c1f781cb0d92134c5fe886d16a21c7c1c58bc10fb215942b38b7708a61bac49789310d2a40ec2958596871715942b383ef16ee114c0e586c909a62ff44368b510aaa28ec38f86eb125e24c408989eb0d2a40ec2cb852b20460e2c5bc85dd0ccd14ae2b2856716ee158c5c8852b18b61734333849f16f2034c254896c978330942408479178245bc607486d8aca159c5bb86eb125e24c4269856310da114c5a88c3f1476152c66d8c77227a2c5c1d18b3318f22fa263bccdb0aca159c5bb86eb09a646a4266852f183e0e640898b1713d60e8c63c8b32987f1bac39385ad030e31dc33f91a90b2e2f1c0e281dd03be4ac424f4bfd8aca159c5bb86eb0e461c844368b511a3a16cc8118ad5a5da4bac68f486da2f219fc29944ab8322125e37b839886ff0dfc56a41cb8ace0fbc24b8a3b039627ac5fe869d06f22df42a684ab10da0ec45998ad5841a0fd2436c3ef17fa159c24b8a3b0d3a2df42a684ab09a6158466d44ab8ace1a745be873103aa1cb41cf870910ee21b443c87ab0fd21ffc42e8b3307762af458b92c3210a25b47958ad4892f0fbc2b38bfd0e620744396869d16fa4aec59984ab0e660fae43c87ff07d90e2e2b384a91f3625b20e5c3ef17fa159c24b8a3b125e24c42b28b770e62158c0ea81d10e5a1a8434e869125762df45e38b3309560fac0e58b170e6621b443c87e90ffe0e2c1e982d9068e0d541a58a7d15e64b6419f82470ddd1cce384854916a10fae35d8af316a20d2c2a48ca707d512ae2b38b7d075e2af224bc5670e6207540e8872d0d3a2df448b83b315790fbe25581eb092e0fbc2b28b810d723ca21f7c497095607ac0ee84d30e6615940e8872d0d92109c98f851b1e524bfc4f7867b087e329435685d302d631e41a383ef1669125e25584970a264c7429684990a52114c36086b90d8a07c42b192c519a230fc98fc5b30b4e10da668c4d30e6607443969321002a161449d90db11fe4c7c20e8c79086e24542e9834d07df0fbc66886cca643101c98c9302a63f24ec28d88aea63b125c255851325fe14b63a185052601144e0f881eb0ac61d5421385130a5a126224bc4ab03d61d2c24b8510a63320942d98d1ca1b716142ca86ac9a3b347486d52e392aa12a4540452b8ac634745c887550a56436e67484791a3d2e465c884791729342e4249317263619248ff8d0a922f153486d89169a3b11dc23e8cf0988f158c96286ad0eaa16d42d3852b1a3a33a468f8c47258f196c23c92c6a2cf169c3564ced8ca210c424f44ab8956328c676867f1a0f109c97f4ced8e96134c213919e904b101c2d68824895712ac651c427093d312e962867f0cf607b42874c3f880e19fc4908596968f33c426b84e11a3214a468f44ab895616cc2d3844d092210da40dc4790cb633b2255cb470cfe1d2c8b3864d0ca24c642cb444d8b6616d42d3931b194611346708ced0cb612aa226c81b089a341c61f865b258d206e40788031036208c9718c751895328e2d68ca2a63716b42d993171a17342c2318cf0968f1d2c97f850f09222d1a98cc4d3002a10742138438a62f119c23c8ce0a56f1cf439d92b6a62b16242c6843126054c4e2f8866ea62310d424d530f80961072986c18b00554c2e2b3856916c23ff42f091d913bd4c261bc816ca60f15a42b1816f1ece077c4b3885509522d92982ca770bee2d9a8ecc51b16cd115e25d91d9223e)))) (q (q (q (ReplayFast.packedGroup 6 0x682297d309071704f42b3856901662d842178929124e15945b186a50716076424a840713be04bc8a244078ad2101a289c67b0a1d0e2e1da80b30ad215945b18929124e159c5b0813d085a1bbc29785390a6a199c00886a516ba0fac5a1856114c61c64289838a8a5f199c2b480b30d4a2d741da856516c624a4493856716c204f421683eb146a19fc29783ef1686152c68e92ed1a3d14be35283b50cfe1ab42b480b307d646bc5a184410a27012c02385130a5e277a333c6a5076a1074220438b8ad202cc5a1856516c64904333838b16c91a961da80b30ad215945b18929124e159c5b0813d085a1bbc21784bb088213d420c8535092b063c986413d816615a42b38b61027a19fc33d850a827b02cc2b483eb076a24a4493856716c215945b18439092a04f40a591110d5a1074289c5670ad22d840a58a350096011c5a1816902da08341058b2b12ce2f7418580a1251e2f5a09ec5690aca2d8c2b38b61124e24a424a8b5d13be04f48ec44958832115a09ec5690ace2d8439b8aef13be10dc51a856516c61ae4888911f029e2d74089813d180e1b5c21f413d809604f221bc34706a60d2c21b8b6716561ae43b686da886f0d4c1a79304880f2d9c28d8b5c87d7159c2b480b316c20fac2c4842d086d0fae35283eb0ad202cc2b28b63080e2d0c2aa855316ba0ed449489270dde165c33f878b1df6144c31a84948d4b02cc2b483eb0aca2d8c2038b430aaa2da42a9853b076a1cd4398872d0b1e1ab495d8b2b0882174c2f88b650c321c14429923e886f15a4059856516c6101c2aa83b50aa61ab495d8b2b0ace2d8435c83eb16861cd40e88eff086e42d439b93170ba617c44ef8aef16ca0d2c42d4513890211e45ed43eb876a02cc2b4856516c6101c2a9841d00221f648b78b430aaa2da449489270ace2d8428985330dde277c297861714c61e2c33f86ad0b2e4aec35c8b2b0d4a18245f983eb16211a9618592b50c6514be2978bc08a67052c10281688a5f14bc2408b988a5f05745dd45138ad22d742b38b61085a4c2c21f4407880e0ed42b480b31252249c2b38b610aca2d8c2898047083a315422b842d0ddd144e20387d90ad202cc5a1856516c60ed449489270ace2d8462485131fce1bbc62a8ad48a2721b40c38929124e0fbc2c38512880f02cc2b4856516c621b40c383b51252249c2b38b61080e2d0c68e83ef0b0e144c18b8f231fcd144e0e484c18e4218d21f5c73103a21cb41d283eb0e0d101e05985690aca2d8c4368187080d11361818398880f0ed42b480b31252249c2b28b631686347497e83ef0b0e3bec68143ef8dde209429b43b5889a169c2d685b50b66160405985691df60ed45a185ad0b660fba1dacbf517e22f149638bda816702cc95b83b4834306841cc8a12876b14cc2b3892f1262130420380b30e7a2d441da851316f212a44b680d320a5144e3b587670d590ed62b38b510a6624bc49884c1080e02cc28990e308a6165c5c88b790ece02cc2b38b510a2614cc203892f1262130487184530b2e2e445bc87390a5e30ec0c38c53027213bc0e283b51a3914be29984070166159c5a88513125e24c426090e308a6165c5c88b790a5e44f427786351a39144e2998567125e24c4260840701661cf439c84f509d6144c229859701661cf42b38429093e10dc06985dd25ed14ce3558567016616b42d984c116a2347438c8b7d26362dac5a3861f157914be059876f1426159c51d8bed16f910261d884088a5b3d541748f508a57083c1f844c1816615942b392b716ed1026384907b24c1101e204856501661cec39e867f0ace101c5bb44098cfe02cc39c873b0ace102429a8c5303c61a5c260850f16d628ec2a58d1509b2135c60f87d919d1130605987390cfe102429a81e30e76159c2878b5088131a5c05987190e721cc40e8872d0ace10242b084c116fa2dac3b5876f16f62ccc47e92bd0e6621e43ff926106b20d344f591e515e5144e24c9301109113062b38b7916fa2dac33f85830b1e2d443d8862d0c3214e424acb471a321f6426c8c24881302cc33f873d0e76101e2138405a1b2127a059c4c1016619fc202842721bd02ce26080b30b66169c86044058a26125429584c08167130428984050166158c296892d0976341a202c409080e10143d6452d978e4c5498186ef0b2e114c42481f10a5a1d52289c495098202cc2b2881b16d9125626084270982125433f92fe892b159424a8935126613040598b6d263e2f1c24f81eb0a264bfc96a84ef104a34745aa45138aca12544998935098214bc28990df093219fc5e3452f8aca4c6c5aa4513884e130224ac4c1092a109c3cf4495898202cc2b1852f03ca07c424a8493258a144c3a186c10a6a12ec4969321169114be260852f0e8a328a297c4c119da101c05985630a66109c24f9299097614bc4968b4926322e4a299c67f0a6a078c0f392f32589130605985650ace2ddc498892f16d6275c2608b7d0d261bac3528bc721c2114c2cb8bfd0ace24c449780b316d613045be86a50d2615945bb89d70dd62f1c87084530b2e158c0f281f1092614d462d84ef086d13062b384c116f21bec4eb80b316d615945bb8b51095225b40698b950a6613bc6854b958166159c5b589d7098230fc5bc8b510c322e4437d892f126215945bb856308a612449268d1d172a16cc9628596987f) (ReplayFast.packedGroup 6 0x8841e18ff28e1b1c3c394870c90a30a0c32088510cb9341e3a1873b0776341c1cc50019dfa2f2405790b69fe3168c6724fe987320e54308855c8c4315dc3104fe79fe229ea653c75d194e0fa27eccfd91e4a3b0c2318eb49fb33b04765846b1d6110de21b90009bf336e477a81991bf13f4611182210dee0e727dac1fd03f6224a316c5a50c593eb634e85589f371fec1f34f998bee09f266ece1f19ba3ac27c1c09f1a4b0a0c6c7485590aa214a56ecd2515b93dae864918e9a1f00d46874f579dae23f47614f3b802e19b207ec56901f92da600b8b68877b0ef47194f379cc638541518e9c9e53398c70a82a11b391f0e06887c29e271dbc7cb4f038782439a07ec64301f937f67018dfd09b23c0a4eac63f13a937ee26a8dfa9e0b04cc1b8831a8e131b7c3ae87089dff09945c64e3b8b46452a19fc6bb067d38ce0c283949bff005c81a4dd38eda0fca486c2e5067e0cf43a1890c9a3f168c1144d0f9a1e01e268ec3150632072268cc09b1a2b185c71d4d0b866a094a683c1d907e9340e1e492dc841308241e58fd885370a6c1694cf183c6076c0e24ced82961432674c6490931338606e8f3a99b7081409581c499a7060409181c499a308241e381c495f737348744367841a1dbc1b383f88ac32bec2b04ca38ede3daa63bc687099d31261728344988f1d9c84f4c3f86ce2192385c3a50e1530ee30186050ea92e663258b98984b43948024c239b8a165c30482d2983f181c2d688250d2618d2603c6030c1240d25fec9951506146c53d4bf588f2119c7194bf1968a04347a84bed89ca2e3234cc67f099d115606b84548d1b1a3434c859697bb43a47a04bdb85320a54308839897af11ec01d8410978b1dac0e849019202157a5c7c609171d2cae2528b2a9787129453b4bc1878e3f1a5ddc0d3019a11725ccc7670cdd2e5662c80b897231cec3a5866e971f30a414b809305a9115622a8848971b168c8d34b7ba15a37347e08f55200900167d6800496db1ae436d4b6981a20b525b2c0d325f52d8e3048b4096a71dac2f8901e969b05248694b47a02600122e4c39f0b923f12427c84f1c4e0aac6d64b458d8a46e2589c30f06063d52588c05704be45fa56ac4eb15a917667e885d8961f16d405d4af384a63f3c02e82d295df46dc3dd4ad58cfe2ade29484ce8f8708fc16a436d8d760db21bdc37b2285189e15386270f863ed21bfc76d06fd28ee14a80d7243928d60e2916f0381276e2948ca493af15b485449d5894e40e24c1c5ad0c6124d627a89318b661072497ce631cfe0e14746492d840e0712494cae713ed245e4f889d90946277a487c1df03da05a2486c1e3073119de3ae81770a8e19da47ec46d1e6d21e63b783f290db1bc46ff48618ede346a42fc36f07e1216e2e58fcf0cdd215612c825b1aa1214e9438e4681531684054481b921e243401545e38bc617b42cb400b80162f0a3ffc5930b0a18d23efc7df156e0e9454b47df875e0e8458747b18aca49ea3d6c2211b8e238a3cfc5a50f1618b2054c039055e02a20e5c79f03962d4c28b89da839714540e5479f93aa2d1428c8b4c8f17161c2c085f88e6716342c285f88e632a8455a835913451cb611092ae8d4b1cdc856914e82130f7c0a681090d3f1aec1a0468f85ce0cf2333d0b70381194e2d08f571969175e2de85d68acb0f8c7c14025804a139426c8f048ac7080410189428aa30d2411b8e468a5f17fc3134437a53e35dc0cd8d9e881301247c94407962601e21f5c50122b90ed602191c287171ae4285432b8d3e1a3c2cb41d587c2194c3aa41d19fda19ba0d0c317061605aa0c7c2ff1ea904f633f84ef0d5902ce05985690aca159c5b18b61124e24a41da83eb146a04f4217842d034210d40c781d113be075424a812f1f6d07562b480b3076a0fac2b38b61027a10b40d08435146a10bc0c781d113be052c0ea850f0cf61ae43568c791656249c4948b5d0aca2d8c37785390a6a20945358b4713061c8c5a1847916220e8c66941d58ace15a40598b61076a0fac09e842d034210d451a842f031e07444ef814b1252249c2b1867f0a0a165c0ea86ad16864c1c188837502d2077c7f441d58ace15a40598b61076a0fac09e842d034210d451a842f031e07444ef814b0be21b5c5b28f6712ce12a45a141d18ad22d7451a873103aa074439684070cce1a745b4418f8ad215945b18929124e1bbc2b38b610e620744396818f13be1a5c195418f897624a4493814b1f721ae45b3818f0a6a14ec27c855102d205b45b4820d068e1024595418f831e04847db432b8ad2249c49485970ace2d842b28b6309763d4457785d30dde1cc4396843707162d9c895885f10c21f7c41c832b05b214bc0c8849516221aa409d8b6909fa0eac29d87088a5f24a449386ef0a7214d4535853b0aa20e745b48b1107561c221c5c4bb0ac61ae436b90f1171e078c7a5860b0a7106861c586a307161a442b480b316ba159c5b0838b0d7204f421683eb146a0ed449489270e62158c0ea81d10e5a165c0d089df022614bc5c68c230cce2da47ce88550c062d9432d8c248ccf245c1d98ab88a5f277c5ae8a350d3a0c445b486db122e1db41d88b2a834315a40598b5d0ace2d841c583b50aca2d8c4948927027a10b4377842f07d628d439881d503a21cb429781110882012c24a869d06f20c1418b8b691f02)) (q (ReplayFast.packedGroup 6 0x2eca5e2cefd1789308e77e8c228d1b3bf434645e39dfa178a195cefd06550fbe77e83ee97273bf45c946ef9dfa1bba22bcefd08ad415677e92ee892b3bf424a46679dfa199a0e8cefd03a1414e77e90b8a08b3bf485b45df9dfa177a821cefd20a91ad677e86b4a0273bf495f50079dfa499a3e9cefd0fa50a7677e829c9fdb3bf490c4e059dfa38127e8cefd249d2f1e77e8bc698833bf46204faf9dfa44da7d2cefd2261048677e812082073bf40814dc59dfa3712671cefd19c53e7677e90069f0b3bf47f64ae99dfa2ba243dcefd10f53df677e8f9c9e6b3bf47c24f339dfa3df2798cefd1e69363e77e8f3094bb3bf452e46379dfa18da015cefd0055165e77e85969b07087410f88f11b81347e1e488f4914b1dac79943658b2a16142c9858d11ba2194452433f8446087c1b2833e90cb088c10f836310c9329e10e82211b05324e1c0883d1e51320635c8bd498f31d1433747fb87661fea62fc75b211d1c261d887088e171d743854677876219da3d6c21d0f59312e2b68c4a987f010468f4c2b985630b25f1c76f1ec11a3e0a6868e88ab193422a4b478166324a4bcc0b317c5036677e82b9064e036235ec6bd23c11fee05391c48f9b0f8c4bc4195853e0652396c54b25290ef61a58fae858323ac160821d04423f4447582c104ae0c9c111822101361ffc490893d0c3e2d1c3e687fb0e5a24541de8e7505062422396c2bd073e1d743964b47857a0e7c19382b505060f0448448f390aa382470a825f1a7923c618582bc91a3481470f48b9878e23821b9c4e5168d0b061e682bd864e088416082bd215623aa15ec22304420af47f989088583088c11082bd1fe623ac16083a112110b0648a83730581227e10e82211c19217606988488287088c10f81410286232c5a288d085832174160891490bb21741d088ea90bb088c11082bd1fe6224410e88df120a4b5c05186af9b1e0a7c6c042c1857a3e9c160437f920605d445e42c191d60b041118221057a3fcc193828311760874011801506fe0eb414f82a51206446c0588d8086ff22cc80942c1857a008c00a82c106fe3e9444680b1116e08846c783e98142238a1bfc2c10446088415e8ff306fe2382160c22304420af47f982c10d5e0fa448146af8446088415e8ff3004600541b980b11e0e363a160c22105820e9c73243739f4a0af2160c6af057a0c9c42e88c50c8223c41d088bd18f20dcc825836f06be227c4638347116a22e411b81410d660b02478c2211cc921761118221057a3fcc7cf837f11791abe01180150162230c1d3901287d3088c11082bd1fe60dfe8218e64857b0af410e82210ffe43da194c8c30a8e24ca162c7f50f9e1ff41ec80bf04060b1419481d686d31d74955885d11110af61b4822304420dfc47a82bd187e0ec41ca8185116d0af61f488f506fe0af42ca85850b261634357837511491abe1b088dd06ee23c41a3875d043a087c10083d30ff2218c13c85d322550fa690982bc86ff0da4470436d8bea09e215ec36911c20c9c464837f06d21654111821d0b0a164c10f858d044223d446f8c3f0eba39246408e171cca08dc15e825911ba0fa45a287fd0fea239c35783d504021ac4452836d11e530fe82988e091ef061c2a990448d5f0c9c1ec8223043e08847248e651d0208dc15e82bb070e23741ea81d70d5e488a42fc205025a0712396c223043e0fb41f48201068e235439688ae8f8b1294491437f927a088c1108395030a22dc1b4837f0762238211cc6790f8a08e21bfc37f214223721bfc22304420e540c283970dba06441b4837e8c7307f4840437f91c2232447488b70692151c65343698446088447b8f9f10be43641b4907b11ea1d6c31c83970dba0dfa31cd0d911ee41ec47a875b06d2217c7cf88df0dc20dfe19388c9046e19041ec821f06e60dfc39988f111461754359912718be18e21b4c5850b2623dc7cf862f20d6088c10f8b45187e41ec45188e706d2146447843698446087c1b4507b8b0a164c47b8f9f0c5e41ea86cc5850b2623dc7cf862f043a088487b88eea143088c10f8221072e0e543a1918890bf23dc107885ea0f7087411090f6a0d7087411090f711b93d760ed83f486d30da419f4c3f8446087c61f4f079176027c4484adda5ae1ffc56e48f7927a23dc475822304420ecc1d48909077a230a47bc8f711d53c1612d8d5291ef24f447b89390046005485080b1202523de2c285930cb2186c3178eac8e5b0d2443288fe86e74aec1b9437f8446087463c8f0521b50dce111821d06e60dfc18d86a325e11a263178dc687af0d8419e43899d0a0e14736432791ee1cb4493907b11aa3c1c49c863f0ad2088c10f82211a0a1a24167889920d61d2c39e8745017a07940ee90ed073a23fc484832723de2452193c3d70446087c110876304063a147368e51070e0e2419283271eb93c1e10f82211e0d41ee47b821f04423c1c83d50c1879a336a854c75d258142164848191126541ee47b8d05043a087c49c8f0120d7226447b872d094e249a639c223044231ca829c3a511bd410e82188b70746237a821c3a1075a22ea56ec21d04422b7281dc09f076619da4eac20313a91cb606e86550e5940d62c985850c62087411092d71b8d2e5e0ae8b969cfb39f46dc5013843a08848844f338be23cca384c5470e113f463ff8dc6832306447e8470f8446) (ReplayFast.packedGroup 6 0xcf444a813f0ace075a00ec0cb064e02fc036801d057a0e7c011801502f60f2438783cd01620b141df83d5116e22ec14183d725561fd43e78fa9118a1d9c45f80a321fa185c83a43d7857a0f343b0869d118d0f561ea85950b0a164c2c688ec87ab05ec3878909013e0af40bd83cd004600540588327044234921dfc2c5064e02fc1ec8223043e08840a1837f117a240c04f828302f22f2c6c88d8b03ae0c9409f83d711f50b1610181fb117905ee065893c82f30c9c14182bd073e1f543f682c30e5e40f20a1c2bd1a3e2382098c8b90579032e44c92d702f2032c37d87ff057a0e7c193822111d60efc48a861f1b32080c83e82832109032e37d87ff003a032c3b78f4881970af419380cb026212a41e3814282f31bec3ff92d70f59050e15e814307760c9c45b8cc11175050e81a88e111c60b1445b406d82f2050c03688da82f3232419382bd0446087c1108865119605e445a83c1119a0a0c71f8e61063e0c2c731417990ca232c0a188db1192222c15e83270446008c10f8221002a064c04f80b107aa0eec1b888cd050636446c5831f1b25050e464888b064e0af40118221002a1c3c1e688cd01623e0c45a406d911622840ff814311920c9c05f8885057a0e7c1ec821d042608841f688b5078e0f0446788cd168e42a414187fd0fee352c7368e0d03ae1f2c071806900da05ec0bc82b50efa1eec11943ed911607fc0a188c9064e02fc1ec82bd004600540c9809f016225e41ea83bb0f5e23321eac1930df60af446783cf0cee064446943cb89123ada1dfc8eb01462482162c763057a0e7c19384a9014232e2073c8a300e22322065d03511dd00761628327113202fc06582bd004600541df870f079a02c400e88c11222241c47281fb013e0a0c87e80230b26088422e891b08ce365200ec023002a22640658027003a129447189051036226410182bd073e0c9c07382830e52330c3e887eb207a05d446143bf858a226406582bd077e0f041e589271132032c013801d00460054252881b120a238c101875d01cd0efe44c80cb077e230425288be877f226406583bf07971f1449543bf858a226406582bd004e00740118015077e129440d83cf0322247c81d88e2877f226415e83cf03222394460892b122240ec49242c591320af40118015078e0eec05882c5057a0f2401183c7002a02c444c80cb094a0ca63ff87ac858b110c48340e7857a0e7c1938283196e0fb2065c0cb058a0ca407383bf11ca23d4470847311c50efe32c903481970ca416280cb057a0f1c32c821d0b0a008c2c98221002a02c434488b68653032c15e83290796230a194c32701ce02fc1628641057a0e7c10e822106522444956914d1a322392194c32701ce02fc16280cb0c820af41cf8329117a1d8c956914d25561ff43f9902d08ea22fa194c6fb064e02fc1628641057a0e7c10e822107aa1d8c956914d2556185c04d87fd1b8e1fcc816847511c5039e1628659206a2232065c89901960b140fd80e70652027c42c432981ce0b1419388f50262238a073c2c501960ca40fd8327017e0efc07387910f9e3ea422288e10506240a222c3c905790efe04f83e886530c9c05f82bd073e1d8c8a6903707d1032e19382c50652111405f81930c820af41cf8023002a02c406588f5077e2384956914d0c2e02843d640cb858a0ca422281fb064e064404f90890f22207c387892b126e032c491444583260af41cf8327043a008c1108015113a0efc058888d1126345466b432983220b141948327058a190405f81310f32238a194c75b057a0e7c1938897111a1b7c2a3861b1f6621ba162c8990a4a0b1415e839f124e23ac4848915032224cc2228920858b226429282c5057a0c9c47589091186027c0c883bf03f64224499893d0f2605dc19487a7258515a646f819111d1149644c82c5064e249c47588c3050607ec04f8cc320da4222221c327044223047c188e4858b0af41e3893911320af419382c507aa24f449383c5121223ac14185e91986110c3e88ad10fd6441449943d5857a0e7c193891112320f1448188e1050617a466184430fa22b443f586e512250b16162821d043e3c0410f88ff043a23542fa836104f50b1615e839f064e0f6448a89270eba15a43218cb925561ff43fa87f70fe61f3c41c90a519861adc46a83d5121231cc0c888eb0dba24cc15487a521d6149416243d5843a087c1ea86b3127617cc13c4473864e0af41cf875d19724aac3fe87f70fe620e406590a511d211d423981910e16237a42cc327211241bc3cb890b10b221ba85bcd8f02d142ae55d89a50a2e2af25b8cf0d17d22dc202fc06300bd41e62f585e10b2d40de04f90368e570eec7cf448f812e184c14c44458182080c0519079088a039c395848f0f21428631f861d2071423e19a86c6a0f7036c015501b86c640ba66dc3cd030e155466d4ff7840a04ac0b4485f873a07d4163901a9067154c0c3885e90631d7430f83af22ed149e8a88fda839b05dc1d88527039a20cc0af8ff6839b05dc29381cd10613e1e25389548de73bec2c090231f121bcc048804718de02d47c38553125a13c4629506b8122011c05a90fb18dd00060008009023133d6020826519ea38ea25cc0fb097106a62c685c70b8a019c015408d811a06a27ebc67f09de3f5a77ec5c7043e169c36a8f4b258a18442cb4bb38062))) (q (q (ReplayFast.packedGroup 6 0xda435189ec86d31cfc2b681e106ae0da44e543bf89a6327c07d8a610b3e07840f7813f193613e40b5873f0e9a1a8c354831506060fd41a0883d04de17d43198c60831f04fc64d84f509f2134c60884490f361e74415878316221dec5d183031955032609f8c9b096a0c3c00680c919520efc1eb84f5197e0cfc5d78ce702be1124130818f080d0f5e18780c919520efc09f8c9b07ae247465f43d7861e32a406483bf07ae04fc64d84b5082a26f46734415801a098c064815b031e00c403c840f8f0a3d3422443d7861e032465483bf078304fc1e08c9a877f003409f8c9b096a0efc207859b0ba6098c1eb43bf801a04fc64d84b509a6103c0c7885704c60efa207c03f175a2ee45e7884708910fb67f583448427132c10943e9855e121c0d343e79ec60f521ebcc9f031e10840f7856d03c230040b48bb31e1a17621eac03300ae096c03c43c780ae01d40718c42878324745d743bf9f2a2eca1c3c13f123a326a1bfcc450a0220721b4c31507e90d96407882b15950cfe19f803f006a2e7219fcc1100622eba194c2a30a5d0c96622919917f10c8e0af8321807e412216dc15f14c10b162e2843285871404109881522a508e61c28238847b00fc20742138a023da20fece3b0b4641c420a41a182ba057c5d64143846a1e3c1318ba0827f050c0fe813f03de15b40f086a316b206848cd41fd827e14ec0f081e90d5233340fe413f8a7607a409f823d2182084a141c13919a108f60a1856b16aa2d6c29f8b488427050c2b6869d232507f60a1856b16b62d542a38a3282f7163c2c186308287050c0bd8c8c833f1e1c5d94143980a050a0c8c5af0c61063e02b805909a105ee2328c9482f3003c8af41438ad615bc7c4814317ee11fc689414388fa12245f2413f8ad604fc51b8a330a7a28f209fc56b18d21cb45a441318ca21934063412197de25ec1d2897c81d30c2c0c740e786be341c91583410e723d72072d01d239e0942065c3150899031e35086910b2d02ce1a38861107902c68568736814b2d844ef85f1253501b606b80db0241008e07d84df096d007627884da802b02cc00e80a5057a0874011821f0442005406580e500da0eec1e388a9117602c4783837121e6363412c8f2880db032c052806d018e026c0518328818f039406580b3003a0af410e8023043e088400a80c7078202c46c08d8d04b20c2c79440c7864e087c48188a910ca031c47c40e581960074052806d00e22b72065c0b300da0af41cf88f511be15a41e083bb116e23841b487f710721c22059c01d064e02940368257057a0874011821f044200541c180b303260f3c0588f83019601c4073836506e208dc42a8e0881970c9c00e821f019608dc6a340cb84420c9c00e80a50166008c00a819301623e0c15e806d07060f3c10e821f11ba0d7c90840b3803a0c9c0528221019602cc07282831a95039609888b68167007405280b301970c9c10e822100e2032c11b825b20320d92065c21d043e382447888528167087c0598d46818f23c42a840b3843a34f400e8327014a080c15e839f0446088412c83e70ffa352c6a78283070e02ca061c6411fdd0296052806d113a0af41cf8327043a008c1108015111a0a0c448819107820eec44b88890162224c36f85471a2a18e2052c01d043a087c11080c280db01b400e82bd064e087410f82210e1e0f3445b80c7117501b600e82bd073e0874011821f002a064c1e4870f01623ed4036817506fe224446f8f07014a43cc6c6879504b23e6a036c01d064e087410f82210e1e01b44468891018f0a0c061ce3f1c1a096c6a5406d8df60af41e4870f00da1e5c0118193002a02c400e8327043a087c11080bf014a3e0c1f480c281670c9c05f879707b2088c10f823704b60d9446e80e9168a02cc3f188e6818736040728d8c814b0c9c05f802303260054058801d043a087c46f8f0721e621ac12d8d8c80db008c0c980150162007415e839f064e087410f87fd00da02fc05290f3013e05e46c6890304b20f9a052c2bd073e050c65783e706920d92036c7fd0fda0af41cf8327111a224c0528890803b0af41cf83270196007444e83c90e1e0f344498891111222340fe817500da1fb43fe80a5a04e40f2036c01d0196227438788910446087c3d580a500da0b6c4478b4510ca0cfc44a88870a32226a052c01d0196227444683270e1e2244141822304423982036c213003a032c44e82bd111a0f344448221043a088c1cf88830046005405883c9112607f4193870f11220a0c0ba806d018e030c478813f014a1df43ee87c10ee61ecc10f817b033e3d7c2b982e1047a397418f8e44847b007415e80cb0e4222720cfc01d0196227444683270e1e2244141889e82f7087410f82210c2e0abc7038ca7063e303411e413f9afe36440cf8111007a03e479387731b321ecc119406d803a0af4065889d079222341e688890e1e22440ba83270506224c0fe806d073e0f640bc813f068e0dd41b083e7110e223c3fa81410f9e075c39a82c2827f007415e80cb113a0f34444870f112205d41e4888d02f20c9c141889303fa0f64111821f044204fc447817b1c82319c73b832303ad05ee19383d9043e08840bd81d7064a0c84721417b843e0884627831f18d504fe00e82bd019622741e688890e1e22440ba83c9111a05e444981fd064e0f64111821f168a) (ReplayFast.packedGroup 6 0x1d1e05a8cff01711cfe1388fea8207023c08190608e6b05744008f9500f51ca64ff83ad075e2812387c81309591c2e26f8b8c8207023c19281b100c2040a384c20510811b962d786348dbb011c05a4651857a1942369c3f50b2d1ade13c8a728d0b1a1421f46898b3629b2343c00f19f51a161b0918a8cef015c2de91cc8cc3118c628465199c60e6a321c76b20ba19ba320c66f0c8e191482186348c7307d412a4627881e02d22f9c63f0cc117a6277850c805300a476745d99c3e36941558ea48a631bbc298458d8e761d2c336444981f611242808bb10f3515de57389bb125115d67348ebe8adf388c73882a31dad15b68928e9c8ad7415428543659b4a387c1508e6c833317fc313411b81f6066401b8365023515a60878fae8acf062401545518b4a45aa2a3c34b06b22bb229fc3c1223114be6d08eb108d23aba292c2310c6914866e190591d8e118c75b414d829a043a27bc55314b9134608f812f01b1132e10580d102d512e61b1909081cf0b941dd80e6896f0a340c6908705a512d62d78c228967480c0b7447380c201740b5446d84d22e32230c05904d6056c0188078889f168c806444d89462ae21b5d0ad23160dac7aa444b8ed64c4a223c3611fa1111622e845b0c1e14d2221c44302c605746eb44439a7e057c697400d801a217a02fc00d00bd10860068efc882b003461d4413801a31da0eac00d03a904260068108881f003491e4407801a1a1a1fac00d25890f9e0068f1687af003495043c7801a30821e0c00d17b10efe0068c5a870f0034342437f801a444a081c00d0205042e006810a867f003485142cd801a0b32192c00d132d0c8e0068ae883eb00347f041ef801a1b4a0f4c00d1ef907860068f4a831f00347a9417d801a1d520b5c00d03e9050e6179246827f02448358a62819326549458a7a818b127486340898aee113a03acbc312a9008e88a8b58801b01d41e08023008201d4006808904b22aac09f8c9b096a2ee426b91391006203441587a3174611245d483051739022603a8023027e326c0628b9b070e2ebc5f683e901122e72062c075027e326c8678bb5018a45bc5d740c580ea008c09f8c9b17da31445ce846d01133f945de4075827e326c25a800d004609940198089018a134c27a8b8d00e90316006834703de07840b7813f193615b42b580c880eb339c03a840f18210226006834703de07840b7813f193615b42b5808880eb2c448e0877a804700341a38023027e326c0f7856d03c215ac0b7807517f2022627c80c880eb04fc64d84b500462e84006816300ea148461c80310222311419280fb24de05ac3cd857306fe2ec203ac023174200c40068163068e07bc0f0816f027e326c2b683d7188a1364224879d0f062c441bf84f513c100365d38075001a03142698088818b04fc64d81ef0ada07842b58b71031e05a2044c07501120c4400683bf004604fc64d87470ada07a406289ed02ba2fe4354830b05f213d45bf8c0b073230441fa8b18818b00341df8023018a050c5fc815d13e5050e3a381e90286057460886a906160be416e8b8918160e641d48b1a828704fc64d87470ada07a425a86a906160be44fd83e70732050c19189c4818b04fc27a8c9a811304fc64d84f500ea0034203851906220efc456856b13de15bc4ef88b10d62008c09f8c9b0e8e07a419f841317f230e425a86a906160be45c5837f064a27d461b83991862298402b879b0f3a1d644e183850b361dcc062878302fa1b3422583c70112219a209c13f19361d1c2b681e9096a1aa418582f913ea0f9c1cc814313860c8e94e83a904b60b741914407877e008c2b689eb02ba0c4409f8c9b0e8e15b40f48bf90d520c2c17c84f516fa302c1cc8c11162e0fd61d482dc87cf335466c8c0b0b4649ba1dfc1ef03c2461a191cce70a021dea0d0c4390b8a17e20a1c56d17d2095c5c68c848153160c2fc400d88c202a41bb837902ba1b5c0118c9f001a1a8c0a189908153008c09f8c9b015212d41888c4509b23002054c3111802057436b832280eb02a45d68023186a068401983bf197e01d43c28f4d07ae332407d84d902310f5e09f84b5193501d6019813f19360f5440b8059235a01d413480e1193e16a466380e317a63c5465684e90a0233221dfc13f1936168c93784b5199102a60548c0886d300cc12d84b28647327c95181bd87ce1d22054c13f19362f7c6648023186a0c8c0de8cbb015232fc26b813f19360b741568c1d199d02a609f8c9b09ee3f8c8b78cc5199e2f4c0548cc6864704fc27c8c9a831f04ac2ad4023804604fc64d830f03de15b40f0856b02de03267d68b70804704fc64d84b5061e15ac2b784d309f213d40118bad173a2ebc5dc80fb05b60c8c2cf8bbd18062ed42318bb6804704fc64d84f509f20cfc26984b5061e15ac2b780c9199232fc6048401034203ec08c8a610f363d342ba85730b3e20ac40480230972333c40085011806205c6628057088e1dca064c13f193612d464b813f193613d427c833f09a6063c064816b84be15ac2b78163162244fc3c287891e9a203422484130b3e309c60c8c0308c6305a064c30f027e326c27c84f5067e03240c784d30ada15bc0b1816b077e1e043c48bfb0eea20348028413182615c4280842482d707840f7813f193613e40b5818f0ada15bc0b183bf17f6401460991c10a02)) (q (ReplayFast.packedGroup 6 0xbdc21a92090b1a144443882ad01de3ffc32c80e10442023c24788a713d63a84751870f1c9127ae0239095036a06e44f548a7914e3942438c2f707ce10d40778fff1f1a1964070887093d742dc8c948719a8e48dc6ad8d57091e1c3c6ac42f787ce03bc7c68a2305ee27fc51883e701de3e344f582f714460384704893d00ae497412f8f370b3e21c487b83091bb9297607783e71f1a48da518c0ef07ce3e3417b923693ff11e449e49eb85ee288c1f380ef1f1a03844f5923505ef288c7ff83e701de3e342478a3117ea28c451180ef07ce3e344ff82f71c3120de53483ad14050bde0778fff23f220d41f38f8d0b3e20dc4068789006a0f9c070858d2412382402b8b1124ba21c470a81591bba0e0417b834493ff0f9c4ff470f8b7e12343874a3194463ffc24780e1146211e42338d6f114e396a518c0ef14ba0ab47ff91f9106a458c1f380e10b1a482445380330b42392c7248a31106d29760778fff23f220d48b183e71f1a3554499858d2412010463a8a31871e20341a287bd046621541c083092505288e1f380ef1f1a23441f380ef1f1a387c7ff848f0a4203846ad8e5104b6015c2c88eb0902338242ba88111c3928567c688d0940b083c80e49ff9f1a34f24f7c46313db1804408c087091a20442df491b85e6246a4f5c2a31c7e24f402b825b24b924ce69e8d61055a354a292c9330a4a28541d48a3093c318440be49d7a52227324e5c30b068127267468e15055a3a724e2cbcd19420abc61649bb9cb235b41318ef885530aa415882a51cf50aa677082a91cf1265e14b82950b02004405d49919cc63a741538e8c92f70bec183834092f3367474e82b11d1917262e48dbf1f8924f67888eb6924f385c7558d5304d2249a49dce171d5609a46a949399c4e39546728d609253170c363491b907a0e0479b452587420ebc51143e781de246c87c85b101be432490480450a4a3e7c10e89290a7e17d45c888a30c6a427c60386090ca2110420e80eb015a081c09c802b088e24b41f384e904fa0bd40874937824226123efc7df15fa0ea45934933875a0ecc1d38b089257318c1538ca09253149463f891b057a17d487c80ef219248242d88045114610fc49484412196427c31a853f0b1e10cc0e8873b09de143a494d04f16ca081c81549279c2e3aac6a98ea10b3a00cc69049259c2e39246a98ff11d3d232e8648235005a081c67f88ca924721b4535492198c60a7c616491f9c2a0a7c731491d9c3e0a7c73646afa2121abc15582a51c1924468b28910910f18a43158f33110d213e4278e171b3e0abc75649078e2a181431a452581de241c818891b043a01142fa8fbf01be4824335853f0b620c1c90b88a30a4a427c2c788ab0e76074248dc0ef120e40c42fa827f04f24324904866b114608d4016853f213e455248cc7671e7524563b3862b03a1244e96a82549223318c8858bcc921714bc23d84631b4524262cd85991d6d241e87c80ef22023ffc483827110cd241e07790f9220218242fa827f17321492482c03f1ba923fe1a088ff0e761d2c79648aba49209fa2a3d1950a8e22ac4e445478a8e4642481c15f02c634c247fc853068123ee2d2863491f31dbc7a148f5919609d2441c883079d23be94e8bfd11d312fc28648e7a41205a2472c6f50de241e2471c3bf1ef123864d8922115ad237e53286e1150923760b688db8266227a469c04302d9233e7d7900e919b024425048cb8b8e0f9a463c4150c610236021808c822f056c08b48c590ca448a461c1b9244d23062ae88d0917f1b1422345e38de21bd42f148bd8b8a4b5245dc74f03da144245cc61520a9049e093802a916f1bc41ce48b18e8622c245ac0ad20a522c630a88528cd31d9c33448ad881e02e2195c6450655205600c881491530e741e748a38ece005c33748a18e7231e244fcfe715052276239824c913346140ee889891370d8413f4899a3a2161c1f34897a4ea09e244ac59d1e9d224e32582b9064e0f8431487670c561c54443c85302f90e463a1839106810036172800c85a30f8416882d300ba221a448c05d04a5223e7d5844086e700fc1b9488d879e0e3c8f542f386860bcc1a2488b85720c9c1f080d1040e3ffc0b5847304a63cc40578f2e91130b1c1a2488783ea094a442c10f0055220e179839c90df275c360859690d721ac59647a78f4e2cfa435c9cd0a2e2cca400cae510022ce2433c755088121960b1815f1a71217e148859690b3011467d45478a8e0d4c57048578b622a3a429c6c30d7e165a423cbbf1285207e307817c903b011c896481b971e0b4240bc6090b2d205601081569027101c2cb471d8e2a1c740be48098b6218d22efc5df0e4d20061a989cc8fe70ecc4e9479582c61e5206fc1df03e203ca049c09301bd1fae51683a716091f8e10281c08fbb00d42cd8d208dcf18d4373859687e70fc41f981dd21311f560ae8d688fa33ebc07947cba19224b23e2cbc917a11f067a08b248f5f023c7f482948f5b1b1c20a47a795d60d4c4e947a58b62451a3d1c5cf1a151e6615e87670fa619a23cbc6a3137908f6273823c8f2b057c69947939be6358a1c3c235005a0e1c19c8791882a165a3c7c35924891e1611884470b2e1d0c3a586148efb0114896477b83ca07740e24755808e192c62c87468e9b06dc0d7816a867f0af40688c230c9640c4864833f16c5) (ReplayFast.packedGroup 6 0x38744f78e089167399c2318e6a8a6b0144449866501be169407780b31f3e43242ee833f2202194405285250c6a181c90483c1015e0af4056802b040e413c3ef83e708e217c421a84331fb22fc40dd85330a69029602880ef0166224c2d286650bba0cfc88085f101be48241f3865901c2385c6a98e651d4a22cc6448ea123623a8c052846308ca039474f8ea91c92432c27b84e904b6143494e48b3886a42b449248a9907a0e0448f489381de02cc02883e711424324449860922022d047ff8755073210ec1728dcc9127037c90490c9114203bc0598f9f057a01441f3865901c240c4823839b1126149410380ad015e0f0484f904f005610fc5c88433088216bc928841c9127385c6a989270b3a00cc85682631c91046e26e811a8fff0af480081c48f130e841d68a16873b16b4356418f9b5e38a41508e788017002c04240b380a20e740c780b30efe1ffc2d68bc4879f0f3c17291ea816702cc6518051031e1e248b989068f13063c0598051073a03bc449809b03ce0f740f691650f120f3c0428c4d2195224e02892091117110427bd0cb008e13da2a0cb5516921504519482394fe15145014143828644d2059c0b3031e208c1ef80ef1722432490487550a7e0bcc02883e724da0394623866e9047063c22044b9803210ca1c8c3cf0722208a0e8c01920b502ce0c780b300a212e43b7877f0ffe45cc0e845cb8a9e280a059c3e7070202cc0c7865901c2354474d8e150b3a00cc17b82631d22373472344b98792063c1f383810ece0f9c059865901c2354474d8e150b3a00cc1318b990cde172c72344ad807e35d20a7c14f11d10f1653a898f0a3229ba1cec8a3031f17c402888a9078a03bc02885a5095a482406f839d0372241c31a909f0a66063c2c784b90d8d12b61e280ef00a216941f3839d015a02bc10381ad037e18d43ff909f158e222c30380e520be00ac256830b0d1d1c566ae84651ab105c60b88d54895b0f9c07080b30702224c6a88e151d2a3a6472384351e4a12b20a6c2e7029914d61f380e1049e02cc1c08d511c2a3a3c7f88e46873b0f1402883cf0b4a43244838ac705fe0e721e2c3c9079a0f12256c4ad1d1d0f1607783c52062014439290c90e2a18a433186650b4a0f9c4599119209a482406f83bf02fa221c7ce90550d0614d48c18b650866224c10588ad008e10e2449c3e7070202cc7318e991d2a391c7498e9108ca27b21e2c05107ce2d8c88083c511263ffc88c92ca91531994453c30b1a350146028866a913f0c2c82e478983721e22438c063029610ca147c28f1a9920a62ce8ce490470b941ce4811a0a2382217bc59d05ed201623380a485ef00cc17b46779e62363c1c0426384c619da3c4c2fd11511d1e6c982a71b5d1c3e2bf85890d590bde1348d2080a317c402842ef91a6401a147c29f1ad901461f380ef1f1a0a3c713805107ce10d414785e70bba0bdc10f90ad1b9a40c495290c924121c3c7e4861314d60bbc1cc830b11fd1c3e75b8ecf0cb2038429092c918e90bde7ff8747091e03bc1f38f8d05ee192441a83e70b1a482487b915912350bde3878051086a0bda3a3c051086a1c3c5b282f68e1f03841478051086a3adc6b08e55095b168c12d908c814b123425692e9232d0146644828f0bce17741f380ef1f1a3b3c650858d1c4e3afc02882f7008e10746b092090a2213dc052929d091a096c7638e5508e231ba27bc20b189a22b217bc28f07ce03bc7c68e270bba038475b85210b463d0481880e5127101461478ebf07ce03bc7c68e270b1a3b3c64485dd0cb203840288d61241200cc02c851105ee39542388c6f1d8e123425680a51052056493242f79ac21c3c12d8ec7113e27ac94e4051851e0f9c0778f8d1c4e3b3c32c80e11d6e31d44028823095a123476382f700a23d048184051851e0f9c0778f8d1c4e168c95285dd01c24134502848f1ac24324238805121ee204468842f7851e3b3c070865907ce03bc7c68e2718ea201441184ad091a3b1c406878900823ffc72a848f00b6485452e428f8bce17741f382f7043e13dc8568dcd1e5640c47b08cff254a43243b38747073e14941cc828f05de165a3a3c2f707ce13dc85692092192163495290311b9a179c2ee87471f9229ac17789cb07311d1e17b83e709ee42b47b0876701a2403c90490c90b1a4a9467f80ef0c9631640328dcd0bba3e345b284330e8e1584834804301d224cc7548de502ba332a27bc2f70bba0f9c07784f720620392408c2651e6e246444144f785ee10e4077808f01de011c2ee83e7017211c667f80e485ef179c1f380ef1f1a0bdc0238435191221c4408841d08e231bc0488efb08b6081c2c984f701e511c6238846708fa45bc71b44719c6a11c48b78e38902323bc07785e705ee0f9c21a8871114e3e34706858d241217fc2888811204631bc626919291df03bc17b83e7086a21c450a88a79ffe0f9c7c6865901c2123c70e8e1f1c12386c233870e90e30f9c17b80ef008e3e341518871114e234487b847d08ce39c473581bf2055229e07782f7008e179c438841d07ce10d47ff8f8d0442023c24780b90b1a482489789cf189a00ac45388ef08ce393c12d929c91df3c0447748a79ab2119c6ad487190e20a8c17b83e7086a03bc7c6865901c216349048511114e234471f857504b61c3c44f929d1cd627ae6268c6e914f))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb0c764492398c6321c4f68c8a92371a743194919886e28ca485ca811f0e29da483cbc7093d23fe6e282d48c47387c3118eb091e3385c6288e9e91df175474d48ed85ca0e643a18c48918f16b438b88c682373a5c6ce8e931d32046c6f143d787ae49ca465c93f12ca14644b048c9951e1aba459c1db0381040e8c28102896b22ac25a489989464282418c543106121ee4558c228ccf0af4333432b8c8e0caa378c2c711310ca62d08328896f22ac43d44b1896231f211bc6f1046d035606a84b69157341400a45838a5213a42c0845f0042160c267462b8c5618a402880150b2d07d611a81f48ca70abc32943d78c060f5a453d1fb1f49228e15e87d29003129488a880113bd0f061e08e148a5f242c2978ec108de3692125cf55049647c2437c13309ed217e43791e510bd225e70c8eb7055e3682445cdd51be20abc6bb435786ae382a443c38110e3076c1fb45db964a2aca265c5db099521be1b18fa490cf386c70e8e091c3e27b470648618d02229a359c4831d951a163598684900314645b0472b8e5636b48148da48e571cac75884871d9d1cae240847b1d6d16562ca8e948bb7176c23b847d1dcd1af600c82508d67275c1aa835b16711a165348a8306b226522edceed1dc6120c77545959d3a11e474740f181e22002265ceef1dca11e477544b1805a097c5d244138bb6031a207cca1090e2f321f1ce951d1e11ec6ce43d99b6a11a4774437fa1920e6a122c2eb072908de1768396824b1d7468483d28217248c8ce40e58c6e143a06fc5951f7102ce2af84fc80fb042c209405180a2037c02888a300a201f40688d050cd61dfc84f84b5088102364d28ac306b22a9203ec07d00a3023402885f514a501f611b8b91016608d4016821f06fe01f443080e5048e0914904827f01de22ac02282e7088e0d0c20781f70249039633580b301de427c0724237816619ac11a802d241203bc864909f0a7e0952059c07d04fa02ca0fcc86f02f901f603e80b304e203bc433807d028309c434240dfa412037c077888b0cd501f603e8375016503f61ef8767110e19b203ec0fd02823ffc2fa807c839b22cc4d0407d811a014452385f100f9050607e88a3011a0144904814103ee083c1038a5306ee04965c88051134a014409291df21e2143c2588aa515662b145058abf0a9e07320a0cfff01de037c90490c901e6103c067814104f2225c17a8fed061a043c07790c9008a02e4496928d0881050633580ef011a014452388c900fa1dac33786470656483a07ec361016501f60468051070203f488d807d14a103f6028808d130e29240a083d914aa0e04359872b223646945258a5713fa1b843ac81f902ea03f2059c05114a6023612b80b304160f8c43886bd04b208dc2e388cb205e11c40468bc888e32d3410584730996094211bc87104ae02cc1f186bd10c208dc0288855202e11c242ac8551c29232e10f83e30166095c965800f0036233a454ce171e0a3922438c3e30166082c12b88711f1a0c34942487198564824059820b01de103c43848a78cfe043a438c20b10e1227e4548aa490e348cc0b446bd9f1a3e4c79780491fe916563a1886e858311cc12840b381660b043b383df002e19bc33686bd0bba165444346bd8ece0144337866d1e5a177431488ec8c87179c2cb4343815a02bc01542c187c60d0c05982c1086a1cdc09243438c861af41a1485b9f92478c53546bda0620144160812525ca3d042908ab28687190c2c683e30bba482407780b307be432429f825704a2395c1a1464385820f8c2f380b307be199431a84150d8a04921f1c2570cd603bc8108fa1087e11043aa90ac869321c44d042c18be219ac059876b0be219bc32386bb07be105432188f1018d02ce059876f114e3e7a059c0b300a22a9211bc5f10ed619ac33786450c8e16b46c1868d0c6902ce160825707c6227c1c080b30ece014409291df046e17743b38d0501a23d8435e8f9c846f095c1f183810692216c11b40b38ece095c5cc885b0165227e16085f111450f063118e8e877b434c2c6851085830dfc160805111520ef21bfc76b0be219bc2f883c1113e0af2160c25705820dfc12b83e3070201441a48fff00a208de7238a91046e2a1a059c2570cd602cc6e0437f840e417c12688cb0cd6427c103903101a23ffc96890d306fe30a2160c2c1073e0af41e046438be2190a1a4c35506922672160c2c1077b01444d28ac315220ef411a82371ffe2a1a160c2c107831dac2f883c10cdd23a62148b9291a71bac0be48b98e8a1c9a459c9a9074a267a454d1c71589224e0918135005521c64d483b112ed194632888711c5e09946b5487184ce09ac6a046519dbe38a41348d628a6b1d0c45c44f795762b0c28a8abc87cf04bc08f802a84b300b41f3825f04b22e7a238d28915520d2454943e7805a2eac12d8c3286af0d5c5548355134d0d5e1ab835b13410f063228647018d07d601681f4816302c45a2433f887e21c40b4412580a236f2052c9a3155e146455a405180a20f9c05280b38b624832052c051014a1d9c05982bd01be04940a6c6630bba0fd47ce412591460296028889301be482486486650b4a03bc0598f9f057a0f9c2f885dd067e440432880a5123a149410380ad015e11c41e086350fbe00ac30385351166432c27b812511521ffc274814c916722cc14f8e191c36) (ReplayFast.packedGroup 6 0x543678413082a07dc02444f3803a1a8c27980c997aa1ae40a180c889e70074028801518fa1dac3678413082a07dc79b44cf875e0e844e344439ac234f41578d2686ab16d47c5434f8e3205f2190c0f906410aa6856843e851f169c2fc42098c3627ea0fbc60d0c2207820d2c44f05fe39fa063c737049d012615487471b6d00960f282d6803b007401280c7009207dc3428355051e08244f889f30baa0d444dc80e71386340c0d289f507520c5477c420986b6058c0af834f118a2e1457b861b01ce2e2458d83c904122904699428f851e27c44f985d506a226e407389c3088606946b982651c79110e1e4844286ab1a1418c84f3051f0d6c0b1834f170a2bdc0738b1b06aa2e2430d8d7304ce35120fbc049018e009400e81f713e227cc2ea813b1de107de7de8319051d01260638025003a0124342888f099e07dc4f983511372039c4e186330e42110e1048651074e25fa0fbc16302be07dc22144cf899e13ce4f983511372039c4e18317060a19447aa83a716e204e44bf44cf86b60d3c57b80e7163618cc1aac3c9041229043284049818e007402489f1004a23bc4f94049851e01247ea428f818e050c00e40c7804a031c7d585ab034104ee30e89d8818f031c012801d0b4e3fac6a4813b034a0a3c1ad8b850c362e22147c01d004a169c54941a593e2186c4fa413b804a169c2fc85c50b86031c054801d09621aa45b8919f0dd60efc3b4871b0d0a2722084d1291711031e5028025818e1a7408489f513e2186c35189e30d22007448d813b1f562c3c18c8303062a003c00980252342133c7aa84ab10fa270c1d489ba8277007406381428213031c34e86a3003a04240d2813b0c361ae436d876d166e0d540a183191f7907de1338d36834b031c00e891b02860c644624109818e1a74351801d01ea2dcc28b8b7d16da1db459d83550c663bc46b4912304d20c6471540c792360a3c35189e309e61a744fa89f10c3600740d289d70bc217ac4fa875b0c3622bc2e984b11f5610d46a480c72576273492f83af0ad6270c37088511362092488689df0c7e27547f7894303ee0344084834301d9031e4fa875b0c3622bc2e9897f07661534298876d0d9e1a44063870d0e3a21d42b3883b2266277a0d2c9f10c3604440d281351f26153a2b5c8e523f906962e9897f034a27622a7cd6104ca389a298c9cd0b1627ac7f741a587661d6c30d80a70a9e06943d487ab107621dc868865c89e71a7414789f513e2186c3198e9c851f1a8c34e801d09621784279816302be0d3c319828f1a620c641828f55049e2be42e78af4851f058c1aa813b10d6219495d922506320c5c6a28d49051e2c0c21044f39f7a246c18c8317139104ee4bb861b16e6145c5be401d803a2ff494e8a83132a04ec29886cb06a6058c0af84f31a6d14c600e8bfd0d522a0400e8a830ebe26545fe8a850c3629c43198d6902ba1fec6fb8139140504ee4ca801d17fa4a74354878b15022354541879f150a186c09d835310ca13ce2798a5e8277134c6b4815d1bee04ec7c98e2b171a3b9c2d4843509e215aa00ec01d132a058c34e8a8114e218743198d60803b0074351869d01921ae436d876d1502265453d8a8514d2186c1009271075e1fdc41c870d0a9229c200ec01d01c229c49718e94803b2a0446a89950bc217ac4aa8a710c3a2a9c21a8531156235940ae801c8a6304c497a401d94e223547768df51ee2136c7f1801d027214c44118eea954f2a0421c8aa70d460322553c4270d3a2ac43198eec824f04ec09346a58d4a3f3a549cfeb10a92a4644c8b66950f1a046e24a75978e21722e7c61b1a9111ce239904c89e713cc7a8424f9b9a434c888404980923ef2126cf511b9a142c28685cf21a5054e352824d215a093c0a992d4949703448e84567978e1262146c39707320a342b343ab94962c1c1d58b3e94db380c6fe84e31bf5249e536892716620eac5804a6f895249aa536c92707620e8c58a4a3796562572400c801108d18b620a862c8e5b1cb451b4a5d89462d7252bcb4916a2145c4ec4a4b944228ba523c7c7093922ce0f188b29023204472a41b58b4e3faa0d6c1b5035a05aa51cc61d24b522c63a588b093df27bc8c94a319eb60d3c5494a29807e4052506c0510c651fae50687eb154d288e1ef883d18f9286e5c68e14942f1bb41df462f8b5a1054388862e92ef25dc5b744598e3a116250acc650b1e2ada1e5ca151b420f2c75a4a15942a120c2428dac942b3b5c2438da891a7139426b8dec8c17182c30781ef0f15208674784e51bc5207e3b488d28e3b182c40f42cda48220820eac1d51f9a0b320f4c1e90e3a0af204ac49b093244340ee81eb012928163c59272935326a46f349ff918e18ca23ac475140a27fc6d64a058902119c6d144759b4a3b0423a8ece93ff11a476349ef908e12a492d49ed88d238724b2c04112c927ae397908093af3adc2728df0939f3bd46e481971c01272e8cf8b70904320840be49a989b23aca4d2cafb2219268631989830e3e2f9a4c1c6071305267e7e08fc919c1267617d85c893331a8c855498b9d3a3a5432d8e9a930f21ac92f80c892ef27c428b8b78895b00ec2564965807200f46bc496192c62d0c2538b56927f3ebc0a7cdbd029e477a054c589015124e61d28a649267262c1d28998924f286c51c83a5145124967288eb91d0a)) (q (ReplayFast.packedGroup 6 0x294c5408a0314d220dc2f98a7682a717c406f40fd83be07b40b740df836a28140da80df02a600340b6840900ca3ec40288663002a093c0a48f21050a294c35783910bba03f2127c00d02da019446d805102a6037c006816d081201947bf8205016e294c9188f28836b06d406f800d02da1024032824f059b371c529424f801a093c142cf210091093e028815301be003432c816d0812019446d8f7f049e08146e389fd14aa29345248951069a3a7470a8d9d1cc602842ff8652849f0034028913b1efd083611080c902da419c7b38043011e363a06fc0df036b00340da8ffd051d037e06f81b4837b0884021808f22d2363c19241b580ca237400640df80a200340b680c900ca3dfc0ef820521ba06d42f385dd0442182433286630b2e101c06f41b5829640fc2c68511086a1f045384153801a05b40328f8111b503260ee8fa280cb054c006806502da03241829002819312c40de80650bd6087c7e780c908420c8a064c6911b8901960de81b5019200340de806502da083421c813309b50836064800d037a171c5a6816f040a3ec425884712022019400c800f043e05b420481f70b1a44bc43741f7862e213a064c00d037a171c5a6816f03ba087c0b692cb209a032480185eb150e1aec2e3821f05a604bc42f40c9837a171c14781bd209a4b2c00685c7169a05bc0ee821f02da179c32582d303ee0324025858d10bd07de32585c7043e199443d83870d7e4192064c00d1f6212c40de85c708e22d340b781dd02da413432582d30206179c9658205043e032410692a503ee216c2ed420d801a3ec425881bd0b8e11c45a6816f03ba05b4826864b05a6040c9658205043e1024064884f03ef163407e888c837b00340b6840911e503260a9800d041a05bc0a38f6d02da102496588f2801b03240068a5302a7223c0a140c9819206f4028891b1409032600a80c902a6246c0de4153940a06f2064c1bd001a17c42ee8dbd23be294c25880c911e63eac8108c1f0a5e2aca064c5a502a6032412641bd837a00347c68fab0e562aca0dec1bd03ee00344cc424b893e086e06d904c8423387c6ad82651d2907de0de85e1001a084406381f6842306f42f585e10422087c8c68153049e09347aa824b0c9e1a8c17486ef03c1084600681f791e6294a0dec00d1b7a477c0de878b0e6607dc7d58f8d1f2616ac00885f920aa171488f8ab308be2c920fbc1bd001a294c0da88f2837b00345298dbd0bba06f47d5843511e61cdc1de41bd887200342f385dd14a612c48ef8dbd084e16340de8f8d1f2600445598db3164a0d5c3b782cc837b00340de90ad049a2f8c1ab83c109d6132a0ded14f10aa28c41a889a6834b0efc2cb40e98b523faa073c0a70146252a00ec6550039012602880b6803b037416b400d801a223c006804902864a745fe801d049a13bc220406f92063ef200ec00d0286012400e8bfd253a014400a914f00de02dc33580e7082e1aa43bf86351f0a182483f8c9281cf003422040c5971a34f2037cbc1027220f47238d511c2a3ef40de8e9a80d70f64775400d809200740068fab1f1a01bc03585dd16e2014400a83150d2e1724412852f232501ae037800d1f26003c2048f8d0b563eac024801d00d63fec2e38ff9209a09347aa80c9133901ae8a7831500d621e441e882080df00347c980110b563eac024801d00de039c2ee8b710d2e29ac06240e7803a0124006806f17d23e4c00884091f1a3eac18a830300d6243419e81eb18b901be0378b131ff101be2048f8d1f56453c037882100d501be8a78413107a265c1dd887880d70c541818879107a3a3c73f8fbd1bc60f8c190400d8092007402880150b4e0b4411a85c7005a01ac0378b71001a1a5c07385970c1208442b6406f846a00b42d385c7049a1a94064856d109e03a41aa406b85a208d401685a70092171c00e8051002a069494e8b71108e2fa434b8f850b2e07dc191831d00d6199419c84390dba1d5435e406b9e6e43dc91b831705fe058c132806f00d62dec6ea8e131c1a386c10d80f907fa04643cd87d70ee60a1416f43238b8e2bca0fbc0510b8e023c53586dd018b10e480290ad1f1e03120d2c235005a171c2d3824d0d4a192c06481a521ee0b4c07492cc834b169c02880150b8e093433f8597046a00b435280c914d618441638103034a45c419186c50d0e4b2a0d2c4d303ee13bc0d285210659069670a89c91f7a378c0d28e8e85a3169c024801d00a20054479929d17fa17748a786a90d2e165c19d835b1b8e3ca464986651f2e0fe40ec82d086b718242b6884f062e240c4ca433b809223cc94e914f003a2ff40fb833b107a023c48f8e8d062e3ef44ca433ba29e014426981f70dba20f442a8a1b1d1d0ce680290ad25be037424e871d06720cec05b8325035a0c6a1a8c35b06a226e2064c64b00a2005433280c910250846304861317c611d419640e79f820d92006c5dd0bce014400a8fcf04a2006403090c323d2165c1b2905b052a184442791fd01ce0e4c108800c86cb01441b284f39002464a209d14f1e8e303c41e435597c620f2168cdc70c0e18141b290690abe29c438a8163132907de02888f88193192c33286050c12105436282d08093007402486a301920c540fb8bd50d721aec43c898681931a8c00e80c903ef17c400e4049803a31f42798fab062a0d54220876b00a2) (ReplayFast.packedGroup 6 0xdde4908c7e83eb08fc8744171802a02c418785ad08a61a5431f88250d520ddc1ba8b7102e2109c2b34171802a02c40b8830f0b5a114c38b87110d2a07d4301863f104a1c7c18582f908be118c2ed82d488c73f6431041f58c9e165c0fa827888a705c4319435f971220c45c04171816217d422040c5818a3552058c0b10dae1102058c45324fe02c4059c7670d2a19bc2ee862a8163005422085dd0cca1c6c18582f906220c3c2d6877f0d5a209421c835f0efe088425b86351e7e0054059836301624a744548f0102e20ba46de8463058237746ac40b38c0a0e0448790571f6e105438e870901650d7e3bf82210c6a00541ed900b06be105405b842f0a0a013c24a84fc8e3716b411a871b005a1b4a38ec3f50d8e1e421afc8fb0efe0f6c1af87ac8e3708d40168609082a0cd419144b383be12ca38ac02d12463242386c4e51bd51bc636d82c684cf3b3470f82671d291ad63a582d2892b12542af88b30d6a1bc2382c7590e09136e4de84db06351bc68228884821304244fa45cb8b962a12375c4cf021d1b860ae8d528db712e45198a430a8628f2360c96f12c6150c4ba453d92d212945ae42c78a7a3b2a049c2c701251afe0ae83d4885310a448346bd89ea46ba35ac48701311a964ee89e5094e250229fcb5f12d6129c5ba429f8a7e05e211cc29f04711a4645588fe81b7036c86245458d82151216bc55305ad1a361ed881e8d1324444e2468783ca1bc2165c60d0595088611088168cc3005402888d68cbb08743c245358e9614d2224c2070ffd0e1e26c84488447088c1c342db89ca0b6a1f7c5ad07dd18f648a866a851b0bb4146463b8c7618f42be46518a1e2dc2327c5a50bca165a31fc5e50876174413c46378f620c86190832c8c47255c2538ab88c43188c75285d922022472209c1e303d6104a16ac2d5103607947ed460f9c3e314475845f3959226bc56941c7a08a071a0cdc19b139d0eae1d58a068bbf1824905908282d714240b545db84e211022ead1dd016e3f2c178401d948e00722b5c56b1565153e48e8ea48a9b15342a78e7c8b9f2f7424742cb8596474215ad033056915ae4ab84a91581153e155829f1b2d15366c38e11054a38b206cc0d91b8a0b4a1c4c3891d490f3e39d83ce8343068422044b9a48612e22a2c42d0a1502660c180988a2b14545a84489893a42b4244454181ae2f1c424419b833637e229ecd5d01c636a229cc06d093d0b0e7508e491d4e0b0c74042cf896e0b3c0f288b68a63035c24f452f9baa379c3308de88a2f37ac76484df1d61125624a83bc89a3375433a8de682df05bc49344cf89d645c225ccb5b0a8a2e0a0cec4b905a9066e0cd819d1af5132e388871711c5130e424845e896707b425944b989a2415a251cfc10f8e3382204c49d08bd0f661ec84088913126c24c80db24d9117e22f8960890f07940ee81c088e3387c76682691ab511ae06c82d2849b0934847445f94de259c2518970836725d42548b8681af035c83d41ab82d206cc0d5816a88a711047c884388827026431b4411877e3dea0b7c1210a3605ba1f6c85307d910263968540880f2d3c59083a5161507e639d81f887c72a1449c8a6887b3150429e854b1479009615e8237072a371401241f98e861d2c0fc40b3a0d2141405943cf8e861d2c3a781f88783183c77d41b1816e04d40d88626877b1bbc29c43bb863205b21d5c789143e28921c9c393113d0ea64b1809f14650e4e1c98b3b076628aa1c9c3af075a290a1c8c4530ab50d963b388a30cd90d563b38354867b0d9419e897c86cb0eb43f9435b84fa00321abc45509710d5602880150bbd0d2e578834b165d0d4e1a9835915c50d46550834b15190d365628b3b07422c7219ec3af1309039e0738a01013e254a19dc08b11990ce68b489e116810cb63e68a1112fa0d4c51743258c924b7a190c3b3075a1e9a14ec29d064212142438eee864336dc2418db485df2c8c93e8b5885d31f7c67c42d78986314a168c4110c421a2203ac07514e10b3600685f504f90b0626789d3075226fa14ecee71dca12246d8428587ea459a0dec96912da14544b941b5946e2c8a090c121126e274c1d189c682df28841d541538e3e18ca0a3c31512f1037e2358ec6812f07d41604065939221644c8400d81be019404b800d02da136c22040dfa3760032032c00d02da0c5c032800d02da037c5298129863243da06fc00d057a01940b680df14a60c6442740df819205b40de808f04160bba04bc00d0252456400680df02a6025c09480fd00ca05b40a38015050a102452983170d5d051e00a85a5016e081417791f525bd04a604b815301be00340b680fd019201940a3882d20ce005414281b5040a04a40b78f71053906d648585d303690a162d28609228e1ad43b2862f077e1a320a3c00d0192403c04b800d02da03f40648fb1016e0814384812d02de432c0a3824f858a10e2106c12b016d025e006809702da102403282cd001a0324807800d012e05b42048065016e06e487b8a52812f037c006816d01920194110820d037a093c102812d0252401c04b85eb083a0a12127c0df0bd600340b680c9041a06f406f882d02a608842048065049e0b44247861321d21ad42e3868d14a6213c1e789a485a300340b6806502a6083406481bd049e4c44142cb2514e1093e7a0890b081200a423a8a4e836b))) (q (q (ReplayFast.packedGroup 6 0x1f646be84d91a5600f425682250f4e08ca256c0fb0f761e8425642398b4208e226dc62100a21292256c15d0f6d0d561aa84671d99102e132915a86ab3c242338ec4836308340d840e5802603921a4c24d06a90916187800c8313102c25640938312091202ec05d01250c6e67d80c380a2030a16ac40b0a410b46117865c853f16641684255840e22d206cc8ab01b1071e15e81c684470cf41a441f18cde0934336417b8c8a0144372817081cf039c505910f12a1035e52e8b6e818718249399173151d02c60688690804b1c840f880b10bee093493985930b4a47d45478f7104ae174c30b92dd02f63cfc26d80d704de009412a80c281af4b7418d88f1075604d409180d708be183a0bdc0b1049a07c438b871f25ba16948fa8a8f236605ec2e9861706060c1416780b70baa3f2c86a8223018602c42fb824d0b4a2a3c9398255060609d212ac71f04ae3cfc26d825507563f7c88e425591e23a7c754831909ce3792061cb2116962ab4566895f05aa080c06141f1816216941268a8f1ee2095c070904b03e209bc4de82551aa2391c7498e631d1e085c02b83ff010e00d403b878106320c0c3b98de301f239fa12ac26f023e17dc2a3914f039507c60588275023e412c2fb824d24e6301c3ff859302f6169430291b32412432407790cb053e095446386c5049d07863c78b58816300340f083d703e2077c2d28a8f1ee203cc05884350e29205e0bd8f71188221720bfc5af02fd204e019803d1a69022687485d1221900be041802f01c6022483147f384d61b2c0b18fd2835301142d581a901751f360b182650f991f8e0f7800c8ca7167432d84811e7a194a3efc24d08810b3e0e482ce825b04b40b6419b8336282a3d6cf550446453a211c1c914150226407877500b2123404484228e8307ac1a088908583462c48940df8906037a118c57f046209420e6c2c1039912ce07287430e9618541e7420d863212cc3a7820d0e820c448ab82848e9f0c4463e4741841a0f7c182802d0e821b5c12c80fd18fa31ec5d2831f02c626223a0c20d06220f6c07e8a22841b1eb42fb83170fbe1eb43a0811f04191d0615e81ed0ea61d040f3874f16e2312c28788bd22ce329491c83ef0e391f7e12b84d309f6320c5c68c2c8f5b0c448e4802c8f4b388c6d482af1dad15e62bc857304d6472a3c2c4e509c237ba369cfb70fc519961028fb70389150e02390be894b2acc4ab84a51571126e542854314e10b2e24c82cb093505ae0b5817c8cc701bc48b4367823e014448b924506b20d9a302c0510f090d9e9228b5915222e120c8c60703210cde3538852866307ac0d89056849b17d40f0c1e1001905363d2814c83c30c2c3d286650cc61eb436986050c52093427781e0849b1eb400684350be2093439b850d19da221a126c6d30c1201443d6800d0cca1e9420a85dd0be2163c36383311e7e0cdc12684350c0e33a431487df09ee134c028892509e60b0c1b38c4d14251f7e7d586af0a9e432c05b8c4d09e51b4e02885dd0f4a199433185a5002a1b4a0fcc1f90a151eb602887ac8dcf181437347a58bea01443d288bb086a1eb60b8800c8f4b17c42fa83df07b60144006817107023eac4878c2b11b501a600480691e9d16c62d4930e822f099408b452d82e20a32235c05724b90dce0ae83728477020c11d884d212d0fd62968b70860f415c42440d781ae212204ac45f084e025201fceb10a423b3c6f58ec1007e21fa17ac7190e261a741df85f8834b1c6438983f5034906a613987f2830307940c081a885ab2c2c1d08b20807300e48bd87de859f1abc21b8a0a851b09fc006414d8ece05320b2c165116500962d880252436206a012c5b1004a0c1c17d83c3059a1e9416740258b6222ac14682cd060600948a386951b8a0b52146c5b105ea1eb401242418b6222ac8108045102611ac5b18609011e1bb41e1824116d202d2120c24104860a342cb4813808a16c44098c590c66014405a48138c9647fa235c0450b6237fc8ee921b08d5093e1278440826304c424f428587b60f7c41e41e183c20a12256c9650959200646080288fff0f7c2a38c7c8ff71cf445c46b59ea2143c35a918a8fe709bc16647df807208a23e6c03318791f062cb8a1716811eb63d688571f5601440b847ad8b622a3c13682730c123d1c96981e5114233ca315c1e50c551ea686581708f4f360469382691b551e4608f8dbc85330a6414a86111a1918e63088298866b05f419a86388f13148430747858c62181c53a476d811e431a3b4c3ad24891cce4788ea51d3e11dc7544683823e014431092b31b79018e03181568b9b1ccc2e68a190742289a2e6c3a7075a2bfa282c3fd00b24602105c5050b9a1a0c363411fa45e082c15e80ef0ed2010c08f88ce8417082c18488e68ed3082c47344038b42100c65a46578bc2195c0f74765a16a13da3afca9d17091d6647a827e8e8f0ac46a04733954628241d18a988e5b494c51f42379e7e08da38ec74121991c6e70b8e9f11522e32386cde51c2e3a7c2278e808c5f1d0c39c862e847317fc11c4237846e165a310cab3089b113456045638ac618840ff895c8e133adc5c68e268c9f2a0431fca710c322a12315c1eb021e035a310c5631399180e23b8eb68bb72fac71344b78e1a3ac2072c021097e039224acecd19ba3ae2231c0b7036e189a229c5f70881) (ReplayFast.packedGroup 6 0x387408b82350d0e09c40b3838f0101059e70a809b1fd21a7c1a08f55073e1cec16282b307f2386c3e4848d0f9e0afc2f9411780a203440698a4b019a18e4090829503ca045c13a816186163fa2090c00b0b02161c2fc86570019045e17c8274810303440f28039019a2f6c03bc29505ca1a1a01dc0391496161c068848f019e03340ee81e50136020401d8e1f1c4e3874712865b08ce01dc5ed8117163e4104343411780a21ada03bc0cd01a2033c040828101a601441cf8121056609e43e48a5b24f229e201dc077019a034406780390102123c070803b1ac2357c6ad8d590cb6119c0908d470bae211441384ae80ef16842ce8ed8807700e4525858703ba01dc0b0803b00ae045c72a403b807601da0b0c0e102c204846728e5082c300cc070865b04c6033406880cf0102123c028812104f21b9472741219496161c0ee8117963e226c3434077819a034406780390102292c2c3829501a6077476c82ad1d560e3c03b805900ae3af47298433163e1a1c1b08f548103095c3ed8fa080ef03843a8403b81c2429a01cc0d301a2077407088d1246e00e401d908b01022c7c85685870aea016408b803304d20bdc03b865b0f021dd43398efb1d8d045e01c80d1010242b42ba81dd163e161c468803b2116034c06680e11c4e383432d880508ba3872040d23711a200ec845803921ee01440708fa11022085c2de80570102389c706925d0cb6166466f85ff127a23643308263107e011c2be8faf0062375417e81051c2619e4710408181c220a201dc00b007248dc46880d301a203340ee81e500a20384239881100ae00ec21a85750102045c019825b00ee1e043ba85bf1cd60a8c76341179c4e387423388668077002c91b893d007203440ee81e508e6034c066805101c20204290800d007617147bc403b91a21314433803b04b62912040c00b08ba182c0064039a46e234487b80d3019a038412b83b5024200e449e80810a4211e423b845b1c4e37c42b785a30a523b4c26f8117237e3cdc02b82711ca9020612b803b00ae1cd40408dd48073048487b80cd076a48dc46880d303d6047c02884350bee00e439d89170a22057492d91930c3a37c2090d0f701fb0c2c13f408184ae168c34581631e6e09c4522403ba4ba34442d18e26807343dc91b88d101a60774185811f00a2245c78783f91e6e05841b3402d8b420da2005c02d18fa0c3c01c8bff005a31f400581ed07ba077c0f383db061631fc51a8ba502d2057409086a90076432c8b7871c80771a245e680390016077c0f38a3508dd00e63a7802d868e00b41ee83df07b600e401d825901022e9407e81631312263434e831f126631ec17f8c7e810300ec1a3802d046a09d201dc039068e00b411a83df060612c45d280fd18f6058c18f8f99131100e61a3802d07ba0f7c1ed803906062e9407e8c7b02c60c7c4da89b3062a15941d08c7e80730d1c016823504ea03f4142400b805a0f740ef81e707be0f6c0408c7d0072089c5e6800b18f608348b4831f18c60c5463f838515b22a2449583ad075e283c56f871f038900e601d8319010231f401d830318f600e4641859b17fe021607c82da8077320c01d809b007200b40408c7d04c230b43448c570f6a1de45e74081990600e4016830f185a0204020825d04562f343dd880b10463242040c09b103d00e60d38c7f007200b411a83dd0ea602045c7847b044e00b40f683dd03be0f7c6318bcd18f608341c2808517fe0c3c63e8167174a0c7c0ad89b281030f741f08081013608348b18227010a24ac01683dd07be0c3c63183e918f5020601c840f190500e604081a7190600b41ee81df03ce0f7c1f08c7f18c64674645908322d20a5c14a8ca1179a17ec2c780210b3e0ac41788c7b05760c7c63e848505620f741ed830d185630b401c840307622a5215dc2b107ba0f7c1ed8a8915160e8c1d2823a8103069c189808106ee31fc5ff830f18fa07b40ef8ba502ce056c4d683e50aa2268c01682bb18fe0f7415290fd138115461ee83e113360e844d5437781020a040d381df03ce02141bb855081030a040d38c8307b6083433a8c2b06ee30b45e68c3f01021eec3c6909703261ffa33ac1a70602083401683dd07be31fc5e68c7b061e0a941f4c38518fa0c7c544431386260c64189820d1856320c1f48c2c8627185c14081a703be079c189808521ee154604d8485838211be505874717fd0c4e18781a718fa0c4c1818c7a862731fc01683dd07be0e1418f8ada834f069c237831308f7320c23d8c9088df069c189809b17fe320c18a8c2d0d12204c33a4313862a02120d3cc9d041a2f3441b8ca1049a069c641848508de326464587250aa1069e1068c83062630b46158689034d20de6418313185a30ac10683e987d22f32416c15b063e0e144d948238b362f5a005c00b103f083404240e39b5a038c767423d88ee08f240dc1971b4906760ce83809027139464147ff87ba0eac63f411d849a04723a3c19718fd1c5612691b30bf112ae3e384ab1f9106661c281988dcb119c53946c59bca0a9c6ef43338666227232ec8131bb600c46a146219a461d1c6a2460f8b124794129402f80b200ba302c5971e66105439345d586aa120476644ad809a24d21aac3551b12013449a8dd108fa372a1aac3551b9611f46e884ad1b9e160e2c184e9083a00440098a14895b)) (q (ReplayFast.packedGroup 6 0x4342cb860d08be39b47528ecf054e477a01fc073002a043401f4199a3ba1a62086c6950d4e2f1a01fc73d0e9601cc00a86fb021a00fc18a85b51eee1a5435483031e2a0acc6e291f903ce3b347678e6d1d8214847528e851212066201fc10d007e45bc14f403f85a209dc086873d0e9601cc37d83cd0f321fec7bb8d0103760acc87b803e821b0b4413f86a91a3a26f408642d1853e0b5c39e874b00e615542ab82b3021a24d43ec80130d320b42086c07303ce15543a5873d05661c8c37d819302190b4639182d1137a213c23a8ab285a32c945a4879905a10b5e39e874b00e60a7c2aa85570e460c448b791dd05661a643cc82d10a422d22168c45f0a2d0a7e1e687fa847708ec4828e188477010401e8de683570f340d58fde83730c547ef41ab825606e439182051166121c0d541b980e632cc1ba816c832b043c76786031dad043e0878eb108fa3ad2087c4790d6500fe22f803e821b2c947608ea51d623b3c6d282b10475041632d8035053d03de12682f0819f07ac16840878bee0a32039c0ef00e60bac67e80cf03ca02bc02883b521f60ee47d780ad126a1f642d9893109de112434d84450e4200e4259879080e70bac7e58cfd03ca02bc02883b521f60ee47d780ad1d6204140398ec108b60f04531855505ae00e476792a71d96120c5564073876a02b487d8cfd015e01441dc8faf03ca0bac7e581051cda3ac407b81eb03261804043810f021a3a140ca8e1f062a01cc38f892c832b37ac75881930b4606545148ea5037e4a9a087cdeb01ee3b2408784df0606387c2d18a28820b06e418281bb020a0c641c484451fb2153c54b42eb99fa03440578051076a0ee47d7916305d647ca1dfc279061e09f21dcc5930b0a08744558631100223aa1dac207209e081c07780af09b603cc01c83cd057a3ebc38f8cd2874b061c14143a3a472047c97043a18146282a1c5c1f9071631b21c7c45708390dde82b849e83ab1e8c0ea4019801e006485b4115807a04541164369887e42b40b342358bee08d21b3cf1508790d4e01c80f2869f2e34747434b8eca477a125c24304950cd63a4803315dd0cce1e58be11649002e00583328663002c302416b801605aa189c00b0661069600581a485eb002c17a41f9801607e2186c00b0f810bde005833485e3002c1eb41ab801606aa173c00b0eb10b4600584628597002c20842c98016132a162c00b11c50b06005874c812f002c04b42bf801618b212ac00b04a90aee005862e835b002c0d641e9801607a2159c00b08b10a8e00589fe80fb002c03e405f8016017a14bc00b08290a560058c1a8517002c420428580160f1a131c00b077d0986005888083df002c0f7425b80163cd20bec00b02f9061687884bb252d032e0c280ca84b3002c164842084974b3c348423580161f8a0e9c7e903a508c61ac9260844f1a543538596842f1064027420da03e09347b041ed909e10dc211408994d6022424741e78cd6117a0efc10f0a6e4aa20e2c00b0c4d069e102866682cf3e840d3816704d6097c72941a79f42351c6af826102cf0c3c7074003870a168438185ff07721fbc3f88f390f720a2c001822c82c3135c5c64121a3163d448024117a21a123c16540cd8c92443412540bd8ca6426c65a40bb85461892040c26f1fd501ce005831503ba08740228faf00e607ac45681e5146a033c0698081098e093a040c00b062a077410e80451f5e01cc18781eb115a334c27581e501a204340668bdb161e21842da80cf01a63e249548b13058209f429a88bd0bee165c35686e9002e0d3a039c21d008a3ebc091921e8077035c5a4403980720c5401c8073012608740228faf019e034c06880cd01c2045c01d8ead1d4a354c7328f1b0102462c750843b100a1bcc751409384de3e32040ceab1e360c3c746826b008a087411882e7114e3d5445886c308661bcc75087dd1d3d00ee01c8073061e034410e80451f5e045c06780d3019a07ac11880bb04de00ec12391e9117e0b4421986f3087500ee0398039008a034406781dd061e0fc410e8faf022e08c405d826f012607948c5831900761a742928a35087500ee01c83190076034410e80451f5e01cc08b81dd061e0fc405e8093023e02046b08e751be23a2c0ad838524c6274205ec0bd1d39045e0f287af05ce1a1a039c03901a203340f2803b062a2f6c1878073132102f61538e6280e7077401c8045062a0c3c1f8821d1f5e1a3c587825701a2079401d80cd17b60c6407b80d3023e01440708f990aee02f47568e491aa601cc30e80571d4616443798e9e817b077401c8045062a0c3c1f8821d1f5e1a3c06881e5007603345ed83950632047c0408d611d1639546f8882d1ce901ce1ff8e491aa63794732821700ae00c403980870eed020608f80510aee18742a3407780ee0d4c4f140778696279a01dc3030073034c06880cd00a200e452586390076048403b827505f2014401d80391496034406980cd0c72048403b8275052a07940b040778102014406880d30072292c06686390076048412b80cf01c21a1c13880771eaa0b1408b8d5b1d9e02f475c411780a200ec01c8a4b01a2034c0668639024209c403b81e5052a3fa408f83b50cc502f62d08e5e80ef034401c80cd00ed020602880d101a600e452580cd0c7200ec090848f052a0a0406781eb03ba079405e811f1c3e) (ReplayFast.packedGroup 6 0x3ae48c5814b1ca200c474280f902b6134c08c879d0f06118475c882f0ef21e6c3eb86cb0af2147417184ff070630920aacecd1d0a03e414f8eb082973a1407c8257063e356c018815b00ae0acc21541498e2209a2036c11f002a01b497d4145941a1f640b841018a82036409040a181420e8207fc11f01e10356199845e80c31294192856a805700ac33881748057040412b867101fe00ac6f180d51c2a01bc01e806081ab040412b867101fe00ac06a41018ce2003207fc26f0019035670a8821069d01866a884351d22482474a91ad0f021e0c3ba87b51ebe15c4380848b08bd00ae338800d04de03540308671043e17dc2f785f504ae04040ed81e301fe05541738145009610d4015923b03f2163c14880d8828b0584283843881ff48244f78e9481ab19c42e38b4d04de078c0ed814905ce17d412b81450296018410f9207234205b4182812b07ce0c5c03f837b01aa0cec21a899f1aa2385474b8e7f1d1a3a4474a8215006603fc3f585cd094e141219dc5c7169a052c0a291a104de095c33881619c2a3a5c0b08e8e85a701cc1694263873e3332109c6f904c501e601e91bd00f1016e02d821317650ce62408354866706445338498866311f42328ec6862706d418984a4864f126c53f4313856e0c361d7834c85ef29c4178ca850a9229ea175c71705ed0b5e001863285a31ca467742bf87563aa2159c7bf0fae303487742a39d6e379c7418e19076e36820bac5f5001901960ba80650fda0e3214fc59b05b5067e8ad87bb0012067a14ec71f0daa1b3c15f41b1836218ca149c24d130509a638b817c817b09a405e418d9426063443685970526424a123d14f048e1eb2145c051002a1a5c3558f84838f404c43d4137840e42cc15e8343039204dc0e342859ee60a142f585e117250a16220843f082e23a213bc5e31f75092e324811d1149090e75b88fd1d5d090635e871f0efd08e65a4851516b107d602881b083cf1e142718de683af3ee48f341d59a5a348c1568d28838b1aa43bf41bb8a720dda0dcc15f0fa906c600180b68357066426841a58d82314c4a6926912e9001600283fa829b385c74f8de50e163a9a086c72d146502ae7ba885c81333c7c04c81c9057a224a04bc051002a3e1203bc93100264682039c2b9064e371201fd0e51475000e03b803f00e6005434e86a90156000c865852d00fb1c4438b814d0595000e01f810d007e00341e6807d19e242c401f800301561aa4353869d0d2a01cc00a8fa705f20e041a280970e4e0cc460a85c706cd025e17c83cd00fa33c4858803f0d3a000c7d38381068a47cc05586a90d4e01dc03987671e2a477c87b8fc9012d06666ea8df1055a379204bc48908be069203ec03f000602ac354869d00e63e9c38c8713036e06bc0bc807d05f20e0404b8b4516e1025e0ea809680fb00fc0064003825605b405586a900e61ea409583cd00061c64332400385f247cc66d812b040a056405586a9079a01dc0c981990ff642c43bd807d067243dc0d581b11c423a9c7698e87000639ba0d8d0f7037606c46ea8e171c1a06e470941bb9be23ab47458e75037313741c28a9a836316840d88de11bca000c6ef41b181f604520d5ce231da23b5c7388ea904723a220ccc0ab00e60d8c01f820500ee0f3434e86a905f247cc0d78713050a0c4c14591a322c605ae87b84f681570f34055812982561b4a055c3cd007e02ac38f81c9021b0c4400640ab8d3a0f3403b884f1b7501de122803f80e63e9c01f871f0e221c8408683190392011412081b90d3a1aa4065830f060642fc56883f50e3e1c848659101033229b403b8e99125e3a4c0558e96821b06ac086869d1b75043601f87210e3e04340e486af060a00fc2d687210e221c5c039801523e6177c094817d0d2a3712094c6090b5a1d2c33d824b0441043601f85ad0e4201cc00a810d035604a402190bf02d605e48ee81b103d6055c0e285090e960f3c2508629037505ae094803f00e6043402190bf0b5a1c8400a81b102d60716388871705461f4c0be416b83d600543a588530c5205aa0ddc45f0a9d04a6086803f0b5a1c8438f80730ef604a48fa898302d7130c2a74129807e1c5c0398015049a1f4c337410d807e16b438b8073002a44045b1860923e61a04110830d0486475a01fc6a9007d03765a3881880cb2d1c0eb403f81ba00fc0328669079a0d22032c1ab0d3a477c0b5810d01ba0f34858869d007e06ac0398fa7034a019417c830f062247cc87b877b1f92130a032c0dd079a42c434e803f03563e9c032830321ee272407890d7245a458a032c0dd216200fc0d580731f4e47cc03280f121ae0d048b1812919e1069675290bb06320c3c1818cf1254e3a541a0807682d704343538f14821b03741e690b10d4e1a740d58fa71a3a0724791884f06220c1409a83410f62107414e8ab281bb06ac2ab872301ba1a74086884f23bd04360d585570e46037434e89bd23be447419985c881bb01cc3918713036e06bc0d5803f0aaa1c648ee810d01ba05ac353869d02f205f42ab801524ee01147f681c5217e0cec28488b1102905ae42c81a481bb06bc0db80dd094607d4160816b00c506968b187af23fa0be4173410d80e645bc01f85551f121104353916f0e26095c00a81a50c2a21642fa845f0f1100fe0d58073002a00fc2d385c1079a1a5434e86a90fa6)))) (q (q (q (ReplayFast.packedGroup 6 0x1ce420284311e5a1bba00ed10d1b9a0072050c0a112b2029c4a7411186a603ba083c6a9223903f602a817080c301843ec816c80c3018418c806f13b101863ec816d04fe050c03040dd81ba17dc00640dd800e1a8c02a905d0d421f649738f1502da03bc82e845f2572295a05fc07324d9022e5e392f480c301bc4c7405580c203f43ec824101160154319408b80061c8448c405581ba038407e8241049a1f640308055002a16bc0bf877f1f0a0e7483f84ef023605b4177406180aa03740708015000e16bc30b809b027e02dc02386dd0636000c0458633213e018497d8fc31e261b9c56781b5017e080c87e90091619015607e80dd01c21f641208055061606c4036c437039228ca02ac24d01ba0384003806d00aa02dc02386dd063605e4001808b213e3f0c187805b017705041b6405581ba0384003806d094a03f412087d9058e02ec11c8055223a14cc27183a91aed02ee126843f01ba01b44508b9101c203f412080150832041c0c28c0301761a4c31e405b84a2016a05dc0dd0222038400389d903fe12945c88347002a16bc30b877f017605ec5ad841320fe43c40da8b55075e1b7c09241119722038400a90771f72474c8ed84e90c7a1bc2083d0052326059c1ba8a7080db0374070824d01fa00542d786490cde1d9c95b863502fe115497d81dd0472464c20c806d216d03f606e80e1002a16bc07e876b049a190207ec7d90b5e03f478a89bd0c66054c5478721059d03f634d863281bb03744b180e98b5e18cc07786a91e2903760288962819b075431082af055635b205dd09f04410276117800c8107183430881ee80ff07ac44440798bba190a01bc9651b0a00dc6ec40698026003c1ba836102ad019630384c080b7059c03a40558a7a2d22029c00314650106187884e807b4bfc70284bf0a6100b674686cb1d5500ae22f800680533b743658ef6800f00ac122803d00523b3403f80411bd6387c2ce8007005a134c2778ec901f60be4133915a807b01046f5815d1ab500b60148ecd1ab601046f5815d08e2001c70f859d00fe16cc17f8f151d4a17646d2807918e2065c03440079c3e00ac0148ecd00fe16cc0208deb191e3a1407c802d1ca2087c02d8d5b08e200f40ae8749112a136419a87b30f763b2475c8f390fae1e1c78a867f0ba242b46e68bb300f636942cb82b9063a001c02a805303f6027c0cb85fb05120b7c17086e300c9016e269803d9c3e00a476680411bd6356c2388b96805b01046f580291d9a00f412e822b0f761e1c35f8d5a805700a40168279005626f403f402d808237ac016826d00b500b6015825700523b3403f85b3008237ac70f803d0b3a356c016815d1d4a08ac3dd8787176601ec0348f15103500b601480fc805700a40208deb1ab6057403f84ef1d9203ec26982571d9a00ac18791611c3d00ae01480411bd63a54016827e8053356c0158257008237ac0148e9502be01fc2d9816d0222020c70f809d1d9213bc26682ff1d4a02ec8b8800323da10d454f8eb90e6e016419683ad00f102ee2fb802a813b00ac01480831d2a010470f8deb0062057c03f84d901f6102c2b983870295020e0208deb005600a402dce95005b0c0c088402b801a00a603f80411bd60d1c18786d71c3e356c32e821502ba016c21a8eb907fa016401680e900560be4028824d019a3a1476780f90b4200a4116811523ee1ecc3dd87730f4202743db8da509c645bc765402980fe42ec46880291d4a017402381ad1e8900b66ad805b008237ac0ae830f1c3e394401680f71d9d016e0208deb00fe356c0ae830f1c3e1b5c12b82710bea39441ea802d0f023b3c3ba8f710576441c75c8f6900b613fc764867f09de3f5c35e84cd0992062c08381de80ff01fc04183031d09020e03f811905b201fc0208deb0222091203fc0411bd6356c0ae84b71d62387c2278e8505f23bfc74a404186321f640208eb11c3e020c2388b8c8083387c05d8eb109c2135c7658ec900fe02ec75884d71d9246a433f84e11d96387c020808309a63b342d6871f060a46bc18b83110d921ae415e909d04ce1254728850706d617440e385608177134c02589308107020c76480bb09ae135406e8eb08177387c1888e950176076c75840bb81763b2c27c85a706223a5470f8fe31e2a10d476780291d72356c2d0816081bb45f476540bb81063b2470f87d91d62169c0fc86d70dfa2e3416e80bb04ae3a9438a90ba8177200c41584010ba60be4742867922a60a1c281851f0a4602ec10c8e6d0f8e3b0205dc8071096200c75885a30a7608546478211028a3b3c0ca80bb065218ec37f80dc84231bec3908ecf032a0ca20fcce1f0fb23ac474a81db9dfe356a0b0c0590f99020e188808302ab13c42d8408381063b2c70f8eb109c208445c640839c3e020c3ec807f1d61020e33f84ed235e093414e407f93b63b0476785fd05aa329428f8c751006203c228807f01060e8c6d24119861e3a52088ce8501f2044412b8d5b02b6046470f81551d62168c25b915a82ab0d1c08c8e1f1ab600c412b816102aa32c20b0c119068e09fc08885f51c3e16847678f270c6505563dd87872382052e8818eb88233356c0ad814b1ca23a1407c825704de3b3408c86cb06ba1f943f387d7108615e417041198296394413781551d9a356c0ad80311d0a03e418e89bd09a604643ce878308c2) (ReplayFast.packedGroup 6 0x2d42d780550d521d9c20e800f06da07c4106924a816b001c061806b061e06442d7801500aa117c31991b314ce1b9c19980db093a10d4175827880eb117c213833280b707240cd4055800e03dc02a80b500b6030c2d7806b00ea19245c88003023a41fc0a2817f0c6a0c1c97d848908aa0e040f281dd03d61b7417981c080ab01541b440b585ae016e185806b018602dc02a85af061e037c05a86490c8e136c02d81d10d5d02d603580c3061e16bc05b80df016a41fc33781670ece039c1688d9e81bf23242b540b58552015605a80c317321d540bf849d00a903563578fc303ca07740e1888280ab01ac061817f0b5e0c3c26d80fd00ea2b1c3d3805513d902d603580c30322102202ac0c305420c3c35785af000e015403284691cd5025e7388da9054a3aa2041c78503ce3ad203fc5a102ba067c119407980f23d5a03ec535116224a203cc0df048500de01b86590d4a129c29f8359165100de4b5894106b2256a017c30f049a00dc02880150be200bc21a800700f2106426d86490a6206ec0a74079805e17c421a830f049a00dc03e402f80a201e405b85d3005d01f62c6834a80f301e4187824d006e17c400384db1e924adc6de4079861e093401b8ff702ca01440f5812b001602d404892fb00bb136c003403785f243dc42780371682157432580510cda3c7405b4037a1ee213c2fa80510c8a184c0fa82f9006e19c4003866d09121dbc02e8103033202dc67d81b503263c741608047061a3a0474f8ea901f208f201bc84f21ee023c0288037053202da01bcf4703ba0fdc32290f7010617d42c6807f033900be017803706160d9201bc02f0b4e1b5c188830f061607b4267884f0e5600dc34b8aad11a626a201bd2a50b1a1cac2d386d706220c3c2fa830b03da133c01b884f05f2014400a8659012e459c0be84d30ede01e40eb85fb1b7a056415182dd0bb500be06185ad005e1c7c31982410ed618d43688296805f00bc03e800700aa11fc2328dab027e3b1203ec007086a01ac12680d4805f3b546ae8007086a3aec035824d002a0a4c319807d1d86000c01780b71b5100be234802e80fb1b5c12b807d049a1e7a061c06b02e103063ca879280d701ac02880e9088101ae035830b141a01ac18882f9061e030c02880e10e2e000c38f82c90d523fcc8b6825704e203ac1678e171aa639248658ce511e21c6c2068e9e817f136c3b4810c80d7283400b85a500d6178411a874303d101ae506871f209602fc06085c30d521c840018695057a209407f802500d6432c7ec406b904a2f2403583ef07b103065068017029102fe50680170b4a047c02887170d521c44165824716e102ae05580ee813b27dc10489a6803b02fc00182f1017e007429d83a5064d00765428153002a02fc29d8327013a00743b585f1065619ba00ec53b017e054c00a8a85064e29a44aa809d01ca04940608a77003a045453e401d8a7602fc00e810b132904964aa90af14a5039629d80bf02a62a14193809d00ea11f4125801d132a29a43ae80e502d229a200ec13900390276540864f25c62554092809d02ad05a61d78a52824b04e453489551502193c971875d0406081447b88331e06026c1cf88df14ca317c8a692ab207229640e987f4813b1b245348203132a1a1432f872f013a44f41f1812482af1a8c5414153950a0c9c17b80bf0a76061c141805115021d6c08f89950c9e23540c38a6902a60804072828514ee226452940e5950603943fb8839013a44f446f870682a7081c13140bf817e172a085c519150502fe501854b0d5229ea04ec4bb0a3229f2027c58706ad007e3c583ec803b199400cc30b02d9002e0b6800b06161992005c53302da08140b48069013a4c247db90570022006480d801d222e085c02781c108360f34085801f0016094c30780bf0b0e0a6a00fd05718ba007a085d05702a609340bf909f25f60cfa00fcdc709ed00760b68533040a05a4034809d2612415c00880192036047c0df804702e221f400e80030ab2007c62e816a803f2fcc2e78496803b081480d853302da05a40348019008e21f408f8171003a0dc41a3809d2612154c2ab801f0406055c0858ac306be2d620abcabd16a22ddc4188b7c8217080c65e87f910c61d8435886cd0ba6110200fc53b154a2ce45348b2316662cec59a87e10d62187c36f8705003e21cc2e99140803b00740b64019823e005400c401d8256081408f801500320de4095811f003a14cc0de401d82ae0dd41b1830f0256081408f853320ae258c00e81530216445c6e38fc908e9042e2a981bf21ee1f1c04786dd10fa093c87491f91091007608f812b02ae14cc7db90570aa60dd41b1830f002a05e420c821702e206fc355824f02324bec00e810b21ed05e61bc811f025614cc1ba8fb720ae31341b88205002a19dc0bc809125f606fc51a824e82f304ac18581a682af047c4ab412d81f20c7c15940498352110402481a900a2026c112830f0cd641fc450866f0c2e055c36e80b7219640243ab876725be04b42b18313000d012632281a90092000c404866a82c30aac1e8400b83c6002a0a0c1e3028104662bf8118813b0c3c04e4037831200da03bc4ef00ed02062d5808081cb08041184027804e03920abc0470635052e35a850c82870af419b41418306060208dc2bd046d04662c48428822b192425d8c550e86)) (q (ReplayFast.packedGroup 6 0x84126843e80430084126800f004e00a41268b910042014400a800f001a45d413f844104fa18d402680df2316013c223402981660084126800f0c92009e802835a8043014400a842d004218a4113402180421dfc007824d19020e72010c021027216b4213802100ca10b40998051016e10bc007824d19022b1c18c8051002a049c43c8015031a009c26d818f060a01f2013cdb90a9a00a40508ab28043022c3bf824d22ea00cc01087df0092009c20c80d8809301940078427001a45d43bf87df180610bc1268c81027a1af404c8121009209ea010c06522ea00cc213808b0abe1b6c02880b7012e0082045c42d001e014400a84bb22ea00cc31a8607077a078c0f2814b05990196032800f0019009e5c8802680cb09340288015001e11048ba8065011610b42178095172209fc02489bd009a0714019802705f6104c06c8260812b003c126835a811745d4126800f06b60194007900525f612740f5918b172225ec13f40758c6616bc0078191011601d422f91f51092032434d89ee8117003c22f89bd066610d4146407d81e23d5427940798caa1f0a036cd6102ba37c2034c5c702ea17e2033d0c91e160b9a02dc01104e90156434806c80671aa4563402fa2e2144c356402b8bd210e200fc1e10f1e1d7a008c01f0b4e1b5c05d801106ea0bd405486ad09ea134c2fc837106220be4185830f023e003c01580b7001620cc0d78771042633ec1ca402b82b21c34094884f0546282c16e8dd5032e360200fc311061e004408f800f061607b433280b68023007c35480108043136c02d4011803e00840078011051620d2010c01106de007c34b8311061e0be4033830b057a1b5c00785a70e7e0a3c3c585c5004210642778545253a00ac019802f0c560462019c20f01162eec02a402b80220dbc36b828f003e00842778545253a10642e285a70e7e019c34b8311061e0be418582bd001e159c015802fa4b6117c6b88619021100ae10780b480431b5c008836f0b4e068200fc0110dae0dbc185800f00d21e2c3228834802300bc34a8021005e007c36b830b001e0d940088b710a1e4804904802a80231b5c017800f0616007c1b2831100420c3c008873b0e86170c162825706c200cc3638079084e02fc003407988724bfc2868b3d217a48244278623000d008601786d70b4e007c17c830b057a003c33f852716e20d9439f8b45004242c41058439167a160c077807d012a001a010c6d7001e0c2c00f802f0cfe2dc42d382f906ca1cfc5a28381057a008428881eb2412241c06a40218cfe1b5c007801f16e2019c00884350042131c2908ab70329008634c855b0026008405c83ca805f0c2c01785a70dae007c356867b0cfa0c448b8870f05f20c3c1858011001e17e412b803302de0e640f18650806737947538e171d5a354c26c803300fd007e00f8079014a169c138869701620be4864830b0f5e03ba00fc6d705f20e0418582bd0b4e02ec00f8078814b0c3c185802f00f202942f2830b0b4e1b5c39f82f909a60044354811b14261c6c21a84ef058502962d386d705f20c2c15e8381003f482400f407980ce0c2c008800f061e0c4405b807909ea07b203cc00f002202dc3954071a17e01e2034c2bd0b4e2dc41e78071044e1a5403440718b4e1ab48b880a910e2143a034c5c50b821a344e540678dae447403385c513b20c2c00886d7001e01a4061828f078a014418788cb00e2029405b80cc8187019c269843513b20c2c12b8273001e0c44062815d035501a60348067084e02ec015406980ce1aa421a85c5002228cc18586d70b4e01442fc825704e60dbc5ad8b23076223c2033c6d7020e0c2c15e86d70b4e019c8b8838b0395019e36b85a700ce04f421c406780ce0be40088a3306160af436b800f0b4e0c4427e841923261514285850d071e1d0c0f184b9073201a42c6828e80d30dbc15f406789ea10e2031d2591ba9017e445815d08850046188830f0616003c008805f0bea1f14427856b000d017e18583110022072436b80bb0b4e02a417a81a109ea1ab2008c0c304e217d412b82f9061e0c2c007805f002202bc023806301aa001c874856b0e660a6478740638186017c0238439015e004413882f9061e0c2c36b800f01aa109c874806905320b0487b84930a42029202fc0c300060dbc1b082710bea095c18582bd06220be418786d7001e169c033843901b606bc0db84cf00be018c12780cf24121bac1a140cf819e42fc0db81af00060af412d8f591fd21484174814c80c706dc15e84270c56413c16091dd00c5036e0018257057a1dec3e590bf0056036c42490450e8a2f1c1cc86970e660654041840681ab17d4015406784e217d418582bd0622169c21a8b3d22de1a5c678877b120e019c09b802a81870c4417c830b0dae169c05d85f90342011c8b78141057a33c4668801f070102ee185802e816b03cc90490c90ad1015677d80ec801f02d402a830f0176030c06a80b5001e000c02885af002a427c3bf81c7096a07940ee87550482070a06fc5af158e3f0206acb530169003e02a836f061e02d402a836d00aa0d8405a80550186003c0a285f5114205fc1878051016e16bc00a8ac70efe037c0728007087e462c24e80d509b5039620c890109d2040421f40df801e030c2d78635016a037c2258c6c81bf030c00780b50b5e48a2007c0c3061e) (ReplayFast.packedGroup 6 0x1a426d400b825e002a03cc07916b500860108a8e804b009401c408d8a76023204bc15b0815003e00786a9004d013e027800680fb01f40b640258006009a007c007009e008431980030072268400380210c66013c0078025088100be33e86f5005d01ce03982d306461aec3a04069805200442f38021114a17d403482cc80e300840ba866a807b000c01c4015802a00f200bc01700e100de00b8036812b005c7ee4091802e150a046c0170349022e00a81308113005c6594087802e15aa03cc0170365008e00b802280eb005c86e406b802e117a033c01710b1019600b90be80bb005c67d405b802a42da028c0171a2d011e00b90f48073005c05b4033802e2512017c0150b2d00ae00b8948803b005c4a34015802a005e00b8207005d005e015803325b600cc2698017003a095c077800f00a20c3c18586ab0d521a5c15e8a75072603d46378e31171a3bca019c017003a0d849048017002203bc21f8033200a462c22080470b6612f40398b948067005c00e8011077d00ae00b801101de16ec220401d803a00ac1b48011002d00ae00b801100b6005c08f802b00660e0402e832f007243241ca830f003a24ec02d802b000e0144255849d017d00e600b811f005600cc1c0805d0492016c187801d01de019401c80eb1275019600b802b00b60c3c00e8a13002224ea02ec0d12192482402d8017023e00ac019838101de23b48d1405b8616005a01cc0510f1641345a08dfe806703bc00b80110d461a8478a8440805f005c0078033000d00ae1078017001e044496d805c803b00ac00e8a70805700bc01c802b00a22a04077809b14d2280c54287631c9a0f0c532402f800e0144949848b00b6083c017405b94a601445408017001e29c430e92811d5900ae37d802b0b9629c2015c02b0073001c02880388057047c2c5802b05021bec0288a8101de026c00b834705a21bec5348a530c7e0ad41e9402b800e0144015803981523dba017c017001e48248648111052a2942015c6fb01de026c00b8347023e162c5348a0307620f4c3fe87ab03e6068c532817302ee29fc37b888317e5007e32d8338802f005c0778065008a016c3be8315003e02e496f874519ee3f0408f80390b1600bc21382250056026c0288dbd136e496c470861d0ec6073c0458a1c803f016c0288017007200ac00380a724aa047c48b92450402007c26d80ef00ca011418a82250172043405f80910116119c76d402f81de01940228315005601ac01c8007005e081c3be80b90122495c26d801f13210196077806700b6019492b8c6f0871019e032802b023e109c5b8800d04fe134c0328427005601ac00b8039001a095c08f8051086a019c03a8a390e11019e0358595002d019600b802b00d600e4003811f00a2245c053801f0a36035c032828d086a1652032c051007200ac003801f023e245c077806b002e029421c405b840e00be0358017000e0144088904f089900ae00685f704fe00343cb8452802f00e4017811f13b2005c18a802b001a0144077921304fe016c11f806501a61db440b80670e62058c91b4067802e4824017811f13b200ac34f82fd1205019601c800d0bee007a01cc007041e412c0138033a4124324088829509b500be00b8315001a00bc1078066805f047c00b8315005600340438546802f00ac08f852b002e081c001802f13b2009c0888350805f047c00b8003001a14ac15e89d9005e1f1405780ad088e1d0c8fe82e9018100be103813502461f4200bc02f007200cc916800d02a21a7400b852b057a00ac08f801f13b20eac6a9815b01de379496f8064806700bc00b806b0072050c85886a900660e4442e4033805e00e429580331ed603aa01cc02f0a5600ac08f869d0a8d00be0178d530056047c0b189d8806700ac00680330bee14ac00f4033801a14ac015827f003e482408f869f06020262017c52b000e014405f800d0a56284c015811f005e00e4019874b10ba18dc03c82e5091e0e5a01cc52b14261d1437a86f7015500be006852b14260af413b800d005e17b487f402f8a56284c046802f00722174044837e811b163c43682ed03b23c2c6754039857a1d14248864d0caa1a8467582ed14e900be21c852b1426001c02880bf24ae4bd408b8c6f0e8a2f241cd402b81620874046811f00d603bc04a9193005600e421f402ba2de01ac2db8315086a4824288802b216200ba04ac0dd011900e604b842f084e00e412a80b1062a023404a800700a202fc78c8b568163023406e800d04fe02342d480ef000e013c9099209023e10d48c985110e6e1d0c3a583cf00ce081c637881d0c2902560068007023e083c295837d062a03bc909827f01e6013c0238435007224fa046c06b001a0254058826f1d1e003412b8e471d3a02346a840b19d1e003412b8c511c290256006827f062a262c0288ac1001a14ac0038257012a044474683b3075e081c51640a981a64a4a053c75f16b1029600384fb22de378c0ae81b908fa359a050c61d169100f6213803c813303044ec404f80d6013a029c11300a5025e3418006812b3a3c74d8e9d1aa21654082408d800e0384235401f800e047c028801f122d022e1d680a7056d01f618c828c80eb047c04640659126049c913404f804201d2026c5a306e5012618b888a80670e7c509822324560c848394029804219aa013c6330043))) (q (q (ReplayFast.packedGroup 5 0x340c1e480408047001c0078003007200c402589d90046213c6e383c3007d008e00180390096001c1878d0316461c8c00180390d3a25e41ac80228097004c395403ba1ee20744274035800600d4003401b8276006a014c02916dd00de014809c806b00a403c40338052245a018c02900d5007e0148032803b00a44c0401b805227e2009c013009e0002009c01d09ea26f43ec916f006a004c6ea8d771a6202f40034013803e007449a801322de185c00d8da715aa11d200fc029003a13d4018916f09b22dbc00f8006806b1754018c01d0c2e45f4003848122de349c6bb84750b06369c07d84d9095a36042d080970022367200ec01d000e11f423380911d85007600d8da908fa001a00dc481000d005e3708de4802b00a401b8b6e8003358400e801500020c441464015802a005c00085a9204a001c76b847f066202446d6401580e2005475b801b09a60074713826503f9007618c80008037001c00a84390052005475b80011692135c76991a9084e01aa00ac0010b52409476b8435000216a40aa8029000e3afc000804b1da61354280801b00d600545a8401b80522dac97f803a8003006c00080111db100066f880011d6e00747138d6109ca11b200ec30f0035000600d830f00da389c00e8d3b1db237c46b0803104561eec3d08787176601ec00084e31dae45bc071401d8022006e0b68df11ac23a740ad803500363afc0b68df11ac23a740ad84351db209ac00e89bd04fe265200ec029000e3a7476c86cb02da37c46b0815b09a615ec0308e27009a007425489f6809b00a403080070d3a3eec25684ef1dae023425489f0803737c46b08e9d02b600c402c801b1c4e46ac1328cf50ae615c45d98eb7070e1e047698775084a13fc03b401b82da37c46b08e9d02b6006c01ac01713b1006e01480351db2107c0b68df11ac23a740ad80070036095c12f8e550102245c886821b0115006e01480351db2358402c841f02da37c474e815b17661e043ba801b084a3da42dc8e5504de020406389928037358402c8df117661e0401a8ed909fe140476980290b563a746b08df10cfe13bc7eb84cd00363a2c0968e5504de171c826808104b201ca01acdf11ac23a740ad80310fe609ac8d689090f021dd48ae83eb09fe01dc76940179d6e019471385a3002e37c48ea880d0f7a00d40268069224100d671385a3006a08a469d826500e3004474e4069809a064c01c4017802e3adc0328e270b4636b459283cb00d21bf440687bd062e0584756406989ae276c76940659d6e1cac16a804500c9005e0218089002d017e008800c808f0c2402f4029805200440384023808e01a40114087810e) (ReplayFast.packedGroup 4 0x7600183471ba63f1c01b877d0d9639ca006c347000200140228245012616ac12b816d0bca01bc0018303001a007c7e383f31eca00747f483a70766271a00fc1cd067a00bc065400d9bca39246a98e8100ae04b43c08bb2800b0034002884f0d5e16b4010400586160c5c006816d0009003618783bb000a003400183191aee009c00082b1062a3792002c00300090036001800d000b009c002400d801a057c007830f028d00360068003001e000400f80a313b100764c2861b003900360068005061e008c6ce815f0027004c4ec4023801a00046d08005061e36742cf8303010a366a002c005109d00360018026800b008c0008003112e0c2c2b6800d1b0200a418b888b02be001404f801f8056186c00f4029804600a444b400d8616008c44b800d00531394024400d801a095c44b804b03f9008e011830f0026011c4ec4023802627643ec806e802b27a430d802880071aa401189bd0046003c001803b000600e4185869d07860f24018802300261aa40078dc7111615b4003803f0066014c00a40318d52003c001922703ed008e3548023001e000401e8031109e1e9444b804109ce0122018c319061e003c011803d009a00c47e4831500a900c600780310046000c1e186ed21621a7421b897924560cb2026c3150b91010605080288063)) (q (ReplayFast.packedGroup 3 0x3c004893c8033031411d800700021484297800900fe3862007c00d00c5002e005801d0031002e006800f109e00e400e800d001e213c87b808f040a002c02d401d801a04ac00e801f004200943574021825601d4002401f801a213c03a90f6803b0254002400d863200341878315001e25e40338990801b003c18a800c8013167c530800901f2343c6a7400d801a0d1c0008005060601f4001801d1bca00b47558e8102be00dc2cc80f90d460b6c00a8e9f09c645bc754401d868e0034002800100fa0a9c00f8fc7003a1df4010401f800a0d1c000800d00fa007c033802182be1b1200fc0030606073419e80671c65) (q (ReplayFast.packedGroup 2 0xd400f400f8002002c0018009001a06640078d3d02ba006a007c0090002002c00182ad002e006a004c00f000a1b64004400f8016001400484d3118601440414009801a0024185828c8013002c18b801100de004c00580030002001418b801100de005434b85a700be0bfc12b85e5001a00640288a6b021e) (ReplayFast.packedGroup 1 0x1c043800b0006009c004800d000a43dc02e80430332002c000800f0c3e276400b815d055a34f2007c00f0012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28057 : (runProg 6 (evenMask 217) (s28057,get4 s28057 0) p28057).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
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
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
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
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3370 := (m.bitC 4 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4107 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  intro h24 h44 h48 h68 h86 h88 h90 h100 h102 h104 h108 h112 h122
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u58 := (R u122 Z2965 122)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28057 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3620,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u15 Z764 15),(R Z5064 u102 102),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z6116 u24 24) u88 88),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2719 49),(R Z7154 u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3886,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1023,(R (R Z5307 u48 48) u112 112),Z1023,Z1023⟩,⟨Z1940,(R (R Z6359 u24 24) u88 88),Z1940,Z1940⟩,⟨(R u122 (R u113 Z2947 113) 122),(R (R Z7490 u24 24) u88 88),(R u122 (R u113 Z2947 113) 122),(R u122 (R u113 Z2947 113) 122)⟩⟩,⟨⟨(R u65 Z434 65),Z4464,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1322 90),Z5656,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2191 44),Z6608,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3192,(R Z7752 u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z645 79),Z4918,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1445,(R (R Z5864 u48 48) u112 112),Z1445,Z1445⟩,⟨(R u113 Z2526 113),(R (R Z6903 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3686,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5136,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1783,Z6156,Z1783,Z1783⟩,⟨Z2774,(R (R Z7209 u24 24) u88 88),Z2774,Z2774⟩⟩,⟨⟨Z262,Z4054,Z262,Z262⟩,⟨Z1082,(R (R Z5364 u86 86) u102 102),Z1082,Z1082⟩,⟨Z2029,(R (R Z6394 u24 24) u88 88),Z2029,Z2029⟩,⟨(R u122 (R u90 Z3006 90) 122),(R (R Z7513 u24 24) u88 88),(R u122 (R u90 Z3006 90) 122),(R u122 (R u90 Z3006 90) 122)⟩⟩,⟨⟨Z489,(R (R (R Z4606 u48 48) u102 102) u112 112),Z489,Z489⟩,⟨Z1344,(R Z5718 u102 102),Z1344,Z1344⟩,⟨Z2300,Z6696,Z2300,Z2300⟩,(R u122 Z3221 122)⟩,⟨⟨Z694,(R Z4941 u86 86),Z694,Z694⟩,⟨Z1502,(R Z5964 u68 68),Z1502,Z1502⟩,⟨(R u49 Z2548 49),(R (R Z6949 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z949,(R (R Z5188 u48 48) u112 112),Z949,Z949⟩,⟨(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108),Z6204,(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1870 u68 68) 100) u104 104) u108 108)⟩,⟨(R u63 Z2815 63),Z7294,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4158,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1151 u24 24),(R (R (R Z5412 u48 48) u86 86) u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2115,Z6460,Z2115,Z2115⟩,⟨(R u127 Z3061 127),(R (R (R Z7539 u24 24) u88 88) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4744,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1390,(R Z5789 u102 102),Z1390,Z1390⟩,⟨Z2355,(R Z6753 u68 68),Z2355,Z2355⟩,(R u127 Z3252 127)⟩,⟨⟨Z718,(R Z4993 u102 102),Z718,Z718⟩,⟨(R u90 Z1532 90),Z6031,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2621 113),Z6999,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3859,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z979,Z5245,Z979,Z979⟩,⟨Z1923,Z6288,Z1923,Z1923⟩,⟨(R Z2884 u24 24),(R (R Z7398 u24 24) u88 88),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨Z353,(R Z4270 u86 86),Z353,Z353⟩,⟨(R Z1259 u26 26),(R Z5599 u102 102),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2147 44),Z6539,(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R u63 Z3128 63),Z7641,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z582,(R Z4870 u102 102),Z582,Z582⟩,⟨(R u90 Z1422 90),(R (R Z5824 u48 48) u112 112),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R (R Z6804 u24 24) u68 68) u88 88),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,(R u63 Z3271 63)⟩,⟨⟨(R u79 Z746 79),Z5036,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6070,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u100 Z2681 100),(R (R Z7082 u24 24) u88 88),(R u100 Z2681 100),(R u100 Z2681 100)⟩,Z3577⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3637,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u79 Z787 79),(R Z5080 u86 86),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6124,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2733 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z218,Z3978,Z218,Z218⟩,⟨Z1046,(R Z5340 u86 86),Z1046,Z1046⟩,⟨Z1944,(R (R Z6368 u24 24) u88 88),Z1944,Z1944⟩,⟨(R u113 Z2956 113),(R (R Z7497 u24 24) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4498 u48 48) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u90 Z1326 90),Z5662,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2235,Z6622,Z2235,Z2235⟩,⟨(R Z3200 u58 58),(R Z7800 u104 104),(R Z3200 u58 58),(R Z3200 u58 58)⟩⟩,⟨⟨(R u79 Z656 79),Z4924,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1465,(R (R Z5871 u48 48) u112 112),Z1465,Z1465⟩,⟨(R u113 Z2531 113),Z6914,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z887,Z5141,Z887,Z887⟩,⟨(R u100 Z1797 100),Z6172,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2781,Z7227,Z2781,Z2781⟩⟩,⟨⟨Z270,Z4074,Z270,Z270⟩,⟨Z1086,(R Z5371 u86 86),Z1086,Z1086⟩,⟨Z2046,Z6408,Z2046,Z2046⟩,⟨(R u122 (R u90 Z3010 90) 122),(R (R Z7518 u24 24) u88 88),(R u122 (R u90 Z3010 90) 122),(R u122 (R u90 Z3010 90) 122)⟩⟩,⟨⟨Z496,(R (R Z4636 u48 48) u112 112),Z496,Z496⟩,⟨Z1361,Z5725,Z1361,Z1361⟩,⟨Z2326,(R Z6720 u68 68),Z2326,Z2326⟩,(R u63 Z3232 63)⟩,⟨⟨Z702,(R Z4951 u86 86),Z702,Z702⟩,⟨Z1509,(R Z5980 u68 68),Z1509,Z1509⟩,⟨(R u113 Z2570 113),(R (R Z6955 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3810,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z960,(R Z5195 u86 86),Z960,Z960⟩,⟨Z1885,Z6220,Z1885,Z1885⟩,⟨(R u127 Z2840 127),(R (R Z7309 u24 24) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4190 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1168,Z5456,Z1168,Z1168⟩,⟨Z2130,Z6472,Z2130,Z2130⟩,⟨Z3071,(R (R (R Z7546 u24 24) u88 88) u104 104),Z3071,Z3071⟩⟩,⟨⟨(R u79 Z544 79),Z4750,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1399,(R (R (R Z5798 u48 48) u102 102) u112 112),Z1399,Z1399⟩,⟨Z2365,(R Z6777 u68 68),Z2365,Z2365⟩,(R u127 Z3256 127)⟩,⟨⟨Z722,(R Z5003 u102 102),Z722,Z722⟩,⟨(R u90 Z1539 90),Z6042,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2632 113),(R Z7018 u104 104),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3527⟩⟩,⟨⟨⟨Z146,Z3866,Z146,Z146⟩,⟨Z986,(R (R Z5264 u48 48) u112 112),Z986,Z986⟩,⟨Z1928,Z6300,Z1928,Z1928⟩,⟨(R Z2907 u88 88),(R (R Z7402 u24 24) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4294 u86 86),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨(R u90 Z1265 90),Z5606,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2167,Z6555,Z2167,Z2167⟩,⟨(R u127 Z3152 127),Z7663,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),(R (R Z4885 u48 48) u112 112),(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨Z1427,(R (R Z5834 u48 48) u112 112),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6827 u68 68),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,(R u127 Z3294 127)⟩,⟨⟨(R u79 Z750 79),Z5041,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1628 u24 24),Z6080,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2686,(R (R Z7087 u24 24) u88 88),Z2686,Z2686⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3644,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z810 u112 112),Z5116,(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R Z1735 u36 36),Z6132,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2744 113),(R Z7195 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4002,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1065,(R (R (R Z5348 u48 48) u86 86) u112 112),Z1065,Z1065⟩,⟨Z2015,(R (R (R Z6374 u24 24) u88 88) u104 104),Z2015,Z2015⟩,⟨(R u122 (R u90 Z2995 90) 122),(R (R Z7503 u24 24) u88 88),(R u122 (R u90 Z2995 90) 122),(R u122 (R u90 Z2995 90) 122)⟩⟩,⟨⟨Z459,Z4522,Z459,Z459⟩,⟨(R u122 (R u90 Z1330 90) 122),(R (R Z5683 u48 48) u112 112),(R u122 (R u90 Z1330 90) 122),(R u122 (R u90 Z1330 90) 122)⟩,⟨(R Z2240 u108 108),(R Z6640 u104 104),(R Z2240 u108 108),(R Z2240 u108 108)⟩,(R u122 Z3208 122)⟩,⟨⟨(R u79 Z660 79),Z4930,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1480,Z5915,Z1480,Z1480⟩,⟨(R u113 Z2535 113),Z6933,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3735,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u90 Z905 90),Z5147,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1808,Z6184,Z1808,Z1808⟩,⟨(R (R Z2802 u86 86) u102 102),Z7246,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4107 u48 48) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨Z1096,(R (R Z5385 u86 86) u102 102),Z1096,Z1096⟩,⟨Z2083,Z6428,Z2083,Z2083⟩,⟨(R u63 Z3024 63),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z500,(R (R Z4680 u48 48) u112 112),Z500,Z500⟩,⟨Z1371,Z5737,Z1371,Z1371⟩,⟨Z2342,(R (R (R Z6734 u24 24) u68 68) u88 88),Z2342,Z2342⟩,(R u63 Z3239 63)⟩,⟨⟨Z708,(R (R Z4962 u48 48) u112 112),Z708,Z708⟩,⟨Z1516,(R Z5996 u68 68),Z1516,Z1516⟩,⟨(R u113 Z2574 113),Z6972,(R u113 Z2574 113),(R u113 Z2574 113)⟩,Z3465⟩⟩,⟨⟨⟨Z88,Z3826,Z88,Z88⟩,⟨Z966,(R Z5200 u86 86),Z966,Z966⟩,⟨Z1896,(R (R Z6238 u24 24) u88 88),Z1896,Z1896⟩,⟨(R u127 Z2849 127),(R (R (R Z7313 u24 24) u88 88) u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4230,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1177 u88 88),(R (R Z5484 u48 48) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z6494,Z2135,Z2135⟩,⟨(R u122 Z3101 122),(R (R Z7553 u24 24) u88 88),(R u122 Z3101 122),(R u122 Z3101 122)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4768 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1403,(R (R (R Z5803 u48 48) u102 102) u112 112),Z1403,Z1403⟩,⟨Z2380,(R (R (R Z6794 u24 24) u68 68) u88 88),Z2380,Z2380⟩,(R u127 Z3260 127)⟩,⟨⟨(R u15 Z730 15),Z5010,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1553,Z6054,Z1553,Z1553⟩,⟨(R u113 Z2636 113),Z7031,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3538⟩⟩,⟨⟨⟨Z158,Z3875,Z158,Z158⟩,⟨Z1005,(R (R (R Z5281 u48 48) u102 102) u112 112),Z1005,Z1005⟩,⟨Z1932,Z6318,Z1932,Z1932⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z7407 u24 24) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4306 u86 86),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨Z1287,Z5636,Z1287,Z1287⟩,⟨Z2171,Z6563,Z2171,Z2171⟩,⟨(R u127 Z3163 127),Z7685,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z617 u68 68) u108 108),(R (R Z4898 u48 48) u112 112),(R (R Z617 u68 68) u108 108),(R (R Z617 u68 68) u108 108)⟩,⟨(R u90 Z1432 90),(R (R Z5848 u48 48) u112 112),(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R u49 Z2509 49),(R (R Z6867 u68 68) u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,(R Z3316 u112 112)⟩,⟨⟨(R u79 Z754 79),(R (R Z5051 u48 48) u112 112),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1653 u88 88),Z6091,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u100 Z2690 100),(R (R Z7093 u24 24) u88 88),(R u100 Z2690 100),(R u100 Z2690 100)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3661,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z5130,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u100 Z1753 100),(R Z6144 u104 104),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2767,(R (R Z7205 u24 24) u88 88),Z2767,Z2767⟩⟩,⟨⟨Z244,(R (R Z4034 u48 48) u112 112),Z244,Z244⟩,⟨(R Z1072 u86 86),(R Z5355 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2024 u104 104),(R (R Z6386 u24 24) u88 88),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u122 Z3002 122),(R (R Z7508 u24 24) u88 88),(R u122 Z3002 122),(R u122 Z3002 122)⟩⟩,⟨⟨(R Z483 u26 26),Z4550,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u122 (R u90 Z1334 90) 122),Z5696,(R u122 (R u90 Z1334 90) 122),(R u122 (R u90 Z1334 90) 122)⟩,⟨(R u44 Z2252 44),Z6667,(R u44 Z2252 44),(R u44 Z2252 44)⟩,(R u122 Z3215 122)⟩,⟨⟨Z689,Z4936,Z689,Z689⟩,⟨Z1496,(R Z5955 u68 68),Z1496,Z1496⟩,⟨(R u49 Z2542 49),Z6944,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z934,Z5177,Z934,Z934⟩,⟨(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108),Z6196,(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1866 u68 68) 100) u104 104) u108 108)⟩,⟨Z2806,(R Z7274 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4138,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1129,(R (R (R Z5393 u48 48) u86 86) u112 112),Z1129,Z1129⟩,⟨Z2108,Z6444,Z2108,Z2108⟩,⟨(R u127 Z3050 127),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4710 u48 48) u112 112),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1382,(R (R Z5748 u48 48) u112 112),Z1382,Z1382⟩,⟨Z2347,(R Z6746 u68 68),Z2347,Z2347⟩,(R u127 Z3248 127)⟩,⟨⟨Z714,(R (R Z4987 u48 48) u112 112),Z714,Z714⟩,⟨(R Z1525 u26 26),(R Z6008 u68 68),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨Z2594,(R Z6985 u104 104),Z2594,Z2594⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z972,(R (R Z5218 u48 48) u112 112),Z972,Z972⟩,⟨(R Z1918 u102 102),Z6264,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2859,Z7351,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z4243,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1235,Z5587,Z1235,Z1235⟩,⟨(R u44 Z2140 44),Z6512,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3115,(R (R Z7564 u24 24) u88 88),Z3115,Z3115⟩⟩,⟨⟨Z565,(R Z4797 u86 86),Z565,Z565⟩,⟨Z1413,(R (R (R Z5812 u48 48) u102 102) u112 112),Z1413,Z1413⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R (R Z6798 u24 24) u68 68) u88 88),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,(R u63 Z3265 63)⟩,⟨⟨(R u79 Z742 79),(R (R (R Z5025 u48 48) u102 102) u112 112),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6062,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2671 u36 36),Z7043,(R Z2671 u36 36),(R Z2671 u36 36)⟩,Z3557⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3879,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R (R Z1019 u68 68) u88 88),Z5289,(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨Z1936,Z6344,Z1936,Z1936⟩,⟨(R u49 Z2932 49),Z7423,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z414 1),Z4422,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u122 (R u90 Z1318 90) 122),(R (R Z5649 u48 48) u112 112),(R u122 (R u90 Z1318 90) 122),(R u122 (R u90 Z1318 90) 122)⟩,⟨(R u122 Z2181 122),Z6580,(R u122 Z2181 122),(R u122 Z2181 122)⟩,⟨Z3175,Z7730,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z630 15),Z4908,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u90 Z1436 90),(R (R Z5857 u48 48) u112 112),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R u49 Z2515 49),Z6891,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3320⟩,⟨⟨(R u15 Z759 15),Z5055,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1657 u88 88),Z6104,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z2695,(R Z7121 u104 104),Z2695,Z2695⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3632,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u15 Z766 15),(R (R Z5069 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6118,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2727 113),Z7159,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3895,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1025,(R (R Z5308 u48 48) u112 112),Z1025,Z1025⟩,⟨Z1941,(R (R Z6362 u24 24) u88 88),Z1941,Z1941⟩,⟨(R u113 Z2952 113),(R (R Z7491 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),Z4470,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u122 (R u90 Z1323 90) 122),(R (R Z5659 u48 48) u112 112),(R u122 (R u90 Z1323 90) 122),(R u122 (R u90 Z1323 90) 122)⟩,⟨(R u44 Z2192 44),Z6615,(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3197,Z7755,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z646 79),Z4919,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1447,(R (R Z5865 u48 48) u112 112),Z1447,Z1447⟩,⟨(R u113 Z2527 113),Z6905,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3690,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5137,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1788 u36 36),Z6159,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2775,(R (R Z7211 u24 24) u88 88),Z2775,Z2775⟩⟩,⟨⟨Z263,(R Z4058 u86 86),Z263,Z263⟩,⟨Z1083,(R Z5365 u86 86),Z1083,Z1083⟩,⟨Z2033,(R (R Z6395 u24 24) u88 88),Z2033,Z2033⟩,⟨(R u122 (R u90 Z3007 90) 122),(R (R Z7514 u24 24) u88 88),(R u122 (R u90 Z3007 90) 122),(R u122 (R u90 Z3007 90) 122)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4618 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1349,(R (R (R Z5721 u48 48) u102 102) u112 112),Z1349,Z1349⟩,⟨Z2301,(R Z6714 u68 68),Z2301,Z2301⟩,(R u122 Z3222 122)⟩,⟨⟨Z695,(R (R Z4943 u86 86) u102 102),Z695,Z695⟩,⟨Z1503,(R Z5968 u68 68),Z1503,Z1503⟩,⟨(R u49 Z2551 49),(R (R Z6951 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3797,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z950,(R (R Z5189 u48 48) u112 112),Z950,Z950⟩,⟨Z1871,(R Z6208 u104 104),Z1871,Z1871⟩,⟨(R u63 Z2826 63),Z7295,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4174 u48 48) u112 112),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1153 u24 24),(R (R (R Z5413 u48 48) u86 86) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2116,Z6462,Z2116,Z2116⟩,⟨(R u127 Z3062 127),(R (R Z7542 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4747 u48 48) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1392,(R (R (R Z5792 u48 48) u102 102) u112 112),Z1392,Z1392⟩,⟨Z2356,(R (R Z6757 u68 68) u104 104),Z2356,Z2356⟩,(R u127 Z3253 127)⟩,⟨⟨Z719,(R (R Z4998 u48 48) u112 112),Z719,Z719⟩,⟨(R u90 Z1533 90),Z6034,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2622 113),(R Z7009 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3860,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z980,Z5247,Z980,Z980⟩,⟨Z1925,(R (R Z6294 u24 24) u88 88),Z1925,Z1925⟩,⟨Z2886,(R (R Z7399 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z366,(R (R Z4278 u86 86) u102 102),Z366,Z366⟩,⟨(R Z1260 u26 26),Z5601,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u44 Z2149 44),Z6540,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3137 63),(R Z7645 u104 104),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u44 Z585 44),(R (R (R Z4872 u48 48) u102 102) u112 112),(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R u90 Z1423 90),(R (R Z5828 u48 48) u112 112),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2401,(R Z6818 u68 68),Z2401,Z2401⟩,(R u63 Z3273 63)⟩,⟨⟨(R u79 Z747 79),(R (R Z5038 u48 48) u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1606,(R Z6075 u104 104),Z1606,Z1606⟩,⟨Z2682,(R (R Z7083 u24 24) u88 88),Z2682,Z2682⟩,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3639,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u79 Z789 79),(R (R (R Z5084 u48 48) u86 86) u112 112),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1712,Z6128,Z1712,Z1712⟩,⟨(R u113 Z2738 113),Z7186,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3982,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1048,(R Z5341 u86 86),Z1048,Z1048⟩,⟨Z1977,(R (R Z6370 u24 24) u88 88),Z1977,Z1977⟩,⟨(R u113 Z2958 113),(R (R Z7499 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z450 65),Z4510,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u122 (R u90 Z1327 90) 122),(R Z5673 u102 102),(R u122 (R u90 Z1327 90) 122),(R u122 (R u90 Z1327 90) 122)⟩,⟨(R Z2236 u108 108),Z6623,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3201,(R Z7801 u104 104),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z657 79),Z4925,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1470,Z5879,Z1470,Z1470⟩,⟨(R u113 Z2532 113),Z6917,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3370⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3697,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z888 u26 26),(R (R Z5144 u48 48) u112 112),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u100 Z1798 100),Z6176,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2790,Z7236,Z2790,Z2790⟩⟩,⟨⟨Z272,Z4080,Z272,Z272⟩,⟨Z1093,(R (R Z5382 u86 86) u102 102),Z1093,Z1093⟩,⟨(R (R Z2051 u36 36) u48 48),Z6412,(R (R Z2051 u36 36) u48 48),(R (R Z2051 u36 36) u48 48)⟩,⟨(R u122 (R u90 Z3011 90) 122),(R (R Z7519 u24 24) u88 88),(R u122 (R u90 Z3011 90) 122),(R u122 (R u90 Z3011 90) 122)⟩⟩,⟨⟨(R u90 Z497 90),Z4646,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1364,(R (R Z5728 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2329,(R Z6728 u68 68),Z2329,Z2329⟩,(R u63 Z3234 63)⟩,⟨⟨Z704,Z4954,Z704,Z704⟩,⟨Z1510,(R Z5982 u68 68),Z1510,Z1510⟩,⟨(R u113 Z2571 113),(R (R Z6956 u24 24) u88 88),(R u113 Z2571 113),(R u113 Z2571 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,(R Z5196 u86 86),Z961,Z961⟩,⟨Z1886,Z6223,Z1886,Z1886⟩,⟨(R u127 Z2841 127),(R (R Z7310 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4202,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1171,Z5463,Z1171,Z1171⟩,⟨Z2131,Z6478,Z2131,Z2131⟩,⟨(R u44 Z3091 44),(R (R (R Z7548 u24 24) u88 88) u104 104),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u79 Z545 79),Z4751,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1400,(R Z5799 u102 102),Z1400,Z1400⟩,⟨Z2366,(R (R (R Z6779 u24 24) u68 68) u88 88),Z2366,Z2366⟩,(R u127 Z3257 127)⟩,⟨⟨Z723,Z5006,Z723,Z723⟩,⟨Z1542,Z6043,Z1542,Z1542⟩,⟨(R u113 Z2633 113),(R Z7019 u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3528⟩⟩,⟨⟨⟨Z147,Z3868,Z147,Z147⟩,⟨Z990,Z5266,Z990,Z990⟩,⟨Z1929,Z6303,Z1929,Z1929⟩,⟨(R (R Z2908 u88 88) u104 104),(R (R Z7403 u24 24) u88 88),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R (R Z4298 u48 48) u86 86) u112 112),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1267 90),Z5607,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u122 Z2168 122),Z6556,(R u122 Z2168 122),(R u122 Z2168 122)⟩,⟨(R u127 Z3153 127),(R Z7669 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z614 u108 108),Z4887,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1429,(R (R Z5839 u48 48) u112 112),Z1429,Z1429⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6836 u68 68),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,(R u127 Z3295 127)⟩,⟨⟨(R u79 Z751 79),(R (R Z5043 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1629,Z6086,Z1629,Z1629⟩,⟨(R u100 Z2687 100),(R (R (R Z7088 u24 24) u88 88) u104 104),(R u100 Z2687 100),(R u100 Z2687 100)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3645,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z811,Z5125,Z811,Z811⟩,⟨(R Z1736 u36 36),Z6136,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2745 113),(R (R Z7202 u24 24) u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z232 65),Z4006,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1069,(R Z5350 u86 86),Z1069,Z1069⟩,⟨Z2016,(R (R (R Z6375 u24 24) u88 88) u104 104),Z2016,Z2016⟩,⟨(R u122 Z2997 122),(R (R Z7504 u24 24) u88 88),(R u122 Z2997 122),(R u122 Z2997 122)⟩⟩,⟨⟨Z472,Z4534,Z472,Z472⟩,⟨(R u90 Z1331 90),Z5688,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2241,(R Z6648 u104 104),Z2241,Z2241⟩,(R u122 Z3209 122)⟩,⟨⟨Z671,Z4931,Z671,Z671⟩,⟨Z1481,Z5939,Z1481,Z1481⟩,⟨(R u113 Z2536 113),Z6934,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3741,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z913 u86 86),(R (R (R Z5161 u48 48) u102 102) u112 112),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1817,Z6186,Z1817,Z1817⟩,⟨(R (R Z2803 u86 86) u102 102),Z7249,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R Z295 u102 102),Z4116,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1097 u24 24),(R (R (R (R Z5386 u48 48) u86 86) u102 102) u112 112),(R Z1097 u24 24),(R Z1097 u24 24)⟩,⟨Z2095,Z6434,Z2095,Z2095⟩,⟨(R u63 Z3025 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u90 Z501 90),(R (R Z4694 u48 48) u112 112),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1375,(R (R Z5739 u48 48) u112 112),Z1375,Z1375⟩,⟨Z2343,(R Z6737 u68 68),Z2343,Z2343⟩,(R u63 Z3242 63)⟩,⟨⟨Z710,Z4979,Z710,Z710⟩,⟨Z1520,(R Z5998 u68 68),Z1520,Z1520⟩,⟨(R u122 (R u113 Z2575 113) 122),(R Z6975 u104 104),(R u122 (R u113 Z2575 113) 122),(R u122 (R u113 Z2575 113) 122)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3827,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z967,(R (R (R Z5204 u48 48) u86 86) u112 112),Z967,Z967⟩,⟨Z1911,(R (R Z6240 u24 24) u88 88),Z1911,Z1911⟩,⟨(R u127 Z2850 127),(R (R Z7317 u24 24) u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z4234,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1179 u88 88),Z5486,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,Z6495,Z2136,Z2136⟩,⟨Z3106,(R (R Z7555 u24 24) u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z556 79),(R Z4775 u102 102),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1404,(R Z5805 u102 102),Z1404,Z1404⟩,⟨Z2381,(R (R (R Z6795 u24 24) u68 68) u88 88),Z2381,Z2381⟩,(R u127 Z3261 127)⟩,⟨⟨(R u15 Z732 15),Z5011,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6056,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2647,Z7032,Z2647,Z2647⟩,Z3540⟩⟩,⟨⟨⟨Z162,Z3876,Z162,Z162⟩,⟨Z1011,(R Z5282 u102 102),Z1011,Z1011⟩,⟨Z1933,Z6320,Z1933,Z1933⟩,⟨Z2912,(R (R Z7408 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R (R (R Z404 u68 68) u88 88) u104 104),(R Z4308 u86 86),(R (R (R Z404 u68 68) u88 88) u104 104),(R (R (R Z404 u68 68) u88 88) u104 104)⟩,⟨(R u90 Z1315 90),(R (R Z5639 u48 48) u112 112),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u122 Z2172 122),Z6564,(R u122 Z2172 122),(R u122 Z2172 122)⟩,⟨(R u127 Z3164 127),Z7695,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z618,(R (R Z4899 u48 48) u112 112),Z618,Z618⟩,⟨(R u90 Z1433 90),(R (R Z5849 u48 48) u112 112),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u49 Z2511 49),(R Z6881 u68 68),(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3317⟩,⟨⟨(R u79 Z755 79),(R (R Z5052 u48 48) u112 112),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R Z1654 u88 88),Z6094,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2691,Z7107,Z2691,Z2691⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3663,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5131,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u100 Z1754 100),Z6148,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2768,(R (R Z7206 u24 24) u88 88),Z2768,Z2768⟩⟩,⟨⟨Z247,Z4042,Z247,Z247⟩,⟨(R Z1074 u86 86),(R Z5356 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2025 u104 104),(R (R Z6388 u24 24) u88 88),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u122 Z3003 122),(R (R Z7509 u24 24) u88 88),(R u122 Z3003 122),(R u122 Z3003 122)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4590 u102 102),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 Z1335 90),(R (R Z5703 u48 48) u112 112),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u44 Z2258 44),Z6668,(R u44 Z2258 44),(R u44 Z2258 44)⟩,(R u122 Z3216 122)⟩,⟨⟨Z690,(R Z4937 u86 86),Z690,Z690⟩,⟨Z1497,(R Z5956 u68 68),Z1497,Z1497⟩,⟨(R u49 Z2544 49),(R (R Z6946 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z935,(R (R Z5179 u48 48) u112 112),Z935,Z935⟩,⟨(R (R u100 (R Z1867 u68 68) 100) u104 104),Z6200,(R (R u100 (R Z1867 u68 68) 100) u104 104),(R (R u100 (R Z1867 u68 68) 100) u104 104)⟩,⟨(R u63 Z2808 63),(R Z7276 u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4142,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1141,(R (R (R Z5399 u48 48) u86 86) u112 112),Z1141,Z1141⟩,⟨Z2110,Z6452,Z2110,Z2110⟩,⟨(R u127 Z3051 127),(R (R Z7535 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4714 u48 48) u112 112),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1387,(R (R Z5749 u48 48) u112 112),Z1387,Z1387⟩,⟨Z2348,(R Z6749 u68 68),Z2348,Z2348⟩,(R u127 Z3249 127)⟩,⟨⟨Z715,Z4988,Z715,Z715⟩,⟨(R u90 Z1527 90),(R Z6023 u68 68),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2597 49),Z6993,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3832,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z973,Z5219,Z973,Z973⟩,⟨(R Z1919 u102 102),Z6272,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2871,Z7354,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z344 79),Z4250,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1247,(R Z5589 u102 102),Z1247,Z1247⟩,⟨Z2141,Z6519,Z2141,Z2141⟩,⟨(R Z3122 u108 108),Z7635,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z579,Z4852,Z579,Z579⟩,⟨Z1414,(R (R (R Z5813 u48 48) u102 102) u112 112),Z1414,Z1414⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R (R (R Z6799 u24 24) u68 68) u88 88) u104 104),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,(R u63 Z3266 63)⟩,⟨⟨(R u79 Z743 79),(R Z5027 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6063,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2678,(R Z7046 u104 104),Z2678,Z2678⟩,Z3559⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3880,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R Z1020 u68 68),(R (R Z5294 u48 48) u112 112),(R Z1020 u68 68),(R Z1020 u68 68)⟩,⟨Z1937,(R (R Z6350 u24 24) u88 88),Z1937,Z1937⟩,⟨(R u122 (R u113 Z2940 113) 122),Z7432,(R u122 (R u113 Z2940 113) 122),(R u122 (R u113 Z2940 113) 122)⟩⟩,⟨⟨(R u1 Z415 1),Z4426,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1319 90),Z5650,(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u122 Z2182 122),Z6588,(R u122 Z2182 122),(R u122 Z2182 122)⟩,⟨Z3177,(R Z7741 u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z632 15),Z4909,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1437,(R (R Z5858 u48 48) u112 112),Z1437,Z1437⟩,⟨(R u49 Z2518 49),(R Z6894 u104 104),(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3324⟩,⟨⟨(R u15 Z760 15),Z5056,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6108,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2700,Z7131,Z2700,Z2700⟩,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u79 Z785 79),Z5072,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6122,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2731 113),Z7161,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3907,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1031,(R (R Z5309 u48 48) u112 112),Z1031,Z1031⟩,⟨Z1942,(R (R Z6364 u24 24) u88 88),Z1942,Z1942⟩,⟨(R u113 Z2953 113),(R (R (R Z7494 u24 24) u88 88) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4478 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u122 (R u90 Z1324 90) 122),Z5660,(R u122 (R u90 Z1324 90) 122),(R u122 (R u90 Z1324 90) 122)⟩,⟨Z2229,Z6616,Z2229,Z2229⟩,⟨(R Z3198 u58 58),Z7757,(R Z3198 u58 58),(R Z3198 u58 58)⟩⟩,⟨⟨(R u79 Z647 79),Z4920,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1452,(R (R Z5869 u48 48) u112 112),Z1452,Z1452⟩,⟨(R u113 Z2529 113),Z6907,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3691,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z864,(R Z5139 u102 102),Z864,Z864⟩,⟨(R Z1789 u36 36),Z6163,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2776,(R (R Z7212 u24 24) u88 88),Z2776,Z2776⟩⟩,⟨⟨Z264,(R Z4060 u86 86),Z264,Z264⟩,⟨Z1084,(R (R (R Z5369 u48 48) u86 86) u112 112),Z1084,Z1084⟩,⟨Z2034,(R (R Z6396 u24 24) u88 88),Z2034,Z2034⟩,⟨(R u122 Z3008 122),(R (R (R Z7515 u24 24) u88 88) u104 104),(R u122 Z3008 122),(R u122 Z3008 122)⟩⟩,⟨⟨Z492,Z4630,Z492,Z492⟩,⟨Z1355,(R Z5723 u102 102),Z1355,Z1355⟩,⟨Z2304,(R Z6716 u68 68),Z2304,Z2304⟩,Z3223⟩,⟨⟨Z696,(R (R (R Z4948 u48 48) u86 86) u112 112),Z696,Z696⟩,⟨Z1504,(R (R (R Z5974 u24 24) u68 68) u88 88),Z1504,Z1504⟩,⟨(R u113 Z2568 113),(R (R (R Z6952 u24 24) u88 88) u104 104),(R u113 Z2568 113),(R u113 Z2568 113)⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3799,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z951,Z5192,Z951,Z951⟩,⟨Z1873,Z6212,Z1873,Z1873⟩,⟨(R u127 Z2834 127),Z7305,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z315 15),Z4178,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R Z1154 u24 24),(R (R (R Z5414 u48 48) u86 86) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2121,Z6464,Z2121,Z2121⟩,⟨(R u127 Z3063 127),(R (R Z7543 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z539 79),Z4748,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1393,(R Z5796 u102 102),Z1393,Z1393⟩,⟨Z2357,(R Z6762 u68 68),Z2357,Z2357⟩,(R u127 Z3254 127)⟩,⟨⟨Z720,Z5000,Z720,Z720⟩,⟨Z1536,Z6035,Z1536,Z1536⟩,⟨(R u113 Z2623 113),Z7012,(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3861,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z984,(R (R Z5254 u48 48) u112 112),Z984,Z984⟩,⟨Z1926,(R (R Z6296 u24 24) u88 88),Z1926,Z1926⟩,⟨Z2896,(R (R Z7400 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R Z374 u24 24),(R Z4282 u86 86),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u90 Z1262 90),(R (R Z5604 u48 48) u112 112),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u44 Z2151 44),Z6546,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3140 63),Z7648,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z594,(R Z4874 u102 102),Z594,Z594⟩,⟨(R u90 Z1424 90),(R (R Z5832 u48 48) u112 112),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6822 u68 68) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,(R u127 Z3291 127)⟩,⟨⟨(R u79 Z748 79),Z5039,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1618,(R Z6076 u104 104),Z1618,Z1618⟩,⟨(R u100 Z2683 100),(R (R Z7084 u24 24) u88 88),(R u100 Z2683 100),(R u100 Z2683 100)⟩,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u79 Z790 79),(R Z5085 u86 86),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1729,Z6130,Z1729,Z1729⟩,⟨(R u113 Z2739 113),(R (R Z7188 u24 24) u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3986 u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1063,(R (R Z5343 u86 86) u102 102),Z1063,Z1063⟩,⟨Z1978,(R (R Z6372 u24 24) u88 88),Z1978,Z1978⟩,⟨(R u122 Z2992 122),(R (R Z7501 u24 24) u88 88),(R u122 Z2992 122),(R u122 Z2992 122)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4518 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u90 Z1328 90),(R (R (R Z5676 u48 48) u102 102) u112 112),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R Z2237 u108 108),Z6624,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3202 u58 58),Z7813,(R Z3202 u58 58),(R Z3202 u58 58)⟩⟩,⟨⟨(R u79 Z658 79),Z4926,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1471,Z5883,Z1471,Z1471⟩,⟨(R u113 Z2533 113),(R (R Z6918 u24 24) u88 88),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3378⟩⟩,⟨⟨⟨Z35,Z3703,Z35,Z35⟩,⟨(R Z889 u26 26),Z5145,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u100 Z1799 100),(R (R Z6178 u24 24) u88 88),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2800 u102 102),(R Z7241 u104 104),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨Z275,(R (R Z4105 u48 48) u112 112),Z275,Z275⟩,⟨Z1094,(R (R Z5383 u86 86) u102 102),Z1094,Z1094⟩,⟨(R Z2053 u36 36),Z6418,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u122 Z3012 122),(R (R Z7520 u24 24) u88 88),(R u122 Z3012 122),(R u122 Z3012 122)⟩⟩,⟨⟨Z498,(R (R Z4658 u48 48) u112 112),Z498,Z498⟩,⟨Z1366,(R (R Z5734 u48 48) u112 112),Z1366,Z1366⟩,⟨Z2338,(R Z6729 u68 68),Z2338,Z2338⟩,(R u63 Z3235 63)⟩,⟨⟨Z705,Z4955,Z705,Z705⟩,⟨Z1514,(R Z5984 u68 68),Z1514,Z1514⟩,⟨(R u122 (R u113 Z2572 113) 122),(R (R Z6957 u24 24) u88 88),(R u122 (R u113 Z2572 113) 122),(R u122 (R u113 Z2572 113) 122)⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3817,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z964,(R Z5197 u86 86),Z964,Z964⟩,⟨Z1892,Z6228,Z1892,Z1892⟩,⟨(R u127 Z2846 127),(R (R Z7311 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z4206,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1174,(R Z5474 u102 102),Z1174,Z1174⟩,⟨Z2133,Z6486,Z2133,Z2133⟩,⟨(R Z3093 u58 58),(R (R (R Z7549 u24 24) u88 88) u104 104),(R Z3093 u58 58),(R Z3093 u58 58)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4764 u48 48) u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1401,(R Z5800 u102 102),Z1401,Z1401⟩,⟨Z2367,(R Z6791 u68 68),Z2367,Z2367⟩,(R u127 Z3258 127)⟩,⟨⟨(R u15 Z726 15),(R (R Z5008 u48 48) u112 112),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u90 Z1545 90),(R (R Z6046 u24 24) u88 88),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2634 113),(R Z7020 u104 104),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3531⟩⟩,⟨⟨⟨Z152,Z3873,Z152,Z152⟩,⟨Z998,Z5267,Z998,Z998⟩,⟨Z1930,Z6310,Z1930,Z1930⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z7404 u24 24) u88 88) u104 104),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),(R (R (R Z4300 u48 48) u86 86) u112 112),(R (R Z401 u68 68) u104 104),(R (R Z401 u68 68) u104 104)⟩,⟨(R u90 Z1268 90),(R Z5623 u102 102),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2169,Z6559,Z2169,Z2169⟩,⟨(R u127 Z3154 127),(R Z7671 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R (R Z615 u68 68) u108 108),(R (R Z4890 u48 48) u112 112),(R (R Z615 u68 68) u108 108),(R (R Z615 u68 68) u108 108)⟩,⟨Z1430,(R (R Z5843 u48 48) u112 112),Z1430,Z1430⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6837 u68 68),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,(R u127 Z3297 127)⟩,⟨⟨(R u79 Z752 79),Z5045,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1630 u24 24),Z6087,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2688,(R (R Z7089 u24 24) u88 88),Z2688,Z2688⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3647,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z5127,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1737,Z6138,Z1737,Z1737⟩,⟨Z2750,(R (R Z7203 u24 24) u88 88),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z237 65),Z4026,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1070 u86 86),(R Z5352 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2019,(R (R (R Z6376 u24 24) u88 88) u104 104),Z2019,Z2019⟩,⟨(R u122 (R u90 Z2998 90) 122),(R (R (R Z7505 u24 24) u88 88) u104 104),(R u122 (R u90 Z2998 90) 122),(R u122 (R u90 Z2998 90) 122)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4538 u48 48) u112 112),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u122 (R u90 Z1332 90) 122),Z5692,(R u122 (R u90 Z1332 90) 122),(R u122 (R u90 Z1332 90) 122)⟩,⟨(R u44 Z2245 44),Z6659,(R u44 Z2245 44),(R u44 Z2245 44)⟩,Z3212⟩,⟨⟨Z683,(R (R Z4933 u48 48) u112 112),Z683,Z683⟩,⟨Z1494,Z5947,Z1494,Z1494⟩,⟨(R u113 Z2538 113),Z6938,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3756,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z917,(R (R Z5168 u48 48) u112 112),Z917,Z917⟩,⟨(R u100 Z1847 100),Z6188,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7265 u104 104),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4122,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1100 u24 24),(R (R Z5388 u86 86) u102 102),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2096,Z6436,Z2096,Z2096⟩,⟨(R u127 Z3045 127),(R (R Z7527 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4696 u48 48) u112 112),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1376,(R (R Z5743 u48 48) u112 112),Z1376,Z1376⟩,⟨Z2344,(R (R Z6741 u68 68) u104 104),Z2344,Z2344⟩,(R u63 Z3244 63)⟩,⟨⟨Z711,Z4980,Z711,Z711⟩,⟨(R Z1521 u26 26),(R Z6000 u68 68),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u122 (R u113 Z2576 113) 122),Z6978,(R u122 (R u113 Z2576 113) 122),(R u122 (R u113 Z2576 113) 122)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z969,(R Z5206 u86 86),Z969,Z969⟩,⟨Z1913,Z6248,Z1913,Z1913⟩,⟨(R u127 Z2852 127),(R (R Z7318 u24 24) u88 88),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4238 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1180 u88 88),(R (R Z5495 u48 48) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 Z2137 44),Z6496,(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨(R u122 Z3108 122),(R (R Z7561 u24 24) u88 88),(R u122 Z3108 122),(R u122 Z3108 122)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4780 u48 48) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1411,(R (R (R Z5807 u48 48) u102 102) u112 112),Z1411,Z1411⟩,⟨Z2384,(R (R (R Z6796 u24 24) u68 68) u88 88),Z2384,Z2384⟩,(R u127 Z3263 127)⟩,⟨⟨(R u15 Z734 15),(R Z5022 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6058,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2665,(R (R Z7039 u24 24) u88 88),Z2665,Z2665⟩,Z3542⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3877,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z5283 u102 102),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z1934,Z6328,Z1934,Z1934⟩,⟨(R u49 Z2927 49),(R (R Z7409 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R (R (R Z405 u68 68) u88 88) u104 104),(R Z4310 u86 86),(R (R (R Z405 u68 68) u88 88) u104 104),(R (R (R Z405 u68 68) u88 88) u104 104)⟩,⟨(R u90 Z1316 90),(R (R Z5647 u48 48) u112 112),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u122 Z2179 122),Z6570,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨(R u127 Z3165 127),(R Z7714 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4900 u48 48) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u90 Z1434 90),Z5850,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R u49 Z2513 49),Z6884,(R u49 Z2513 49),(R u49 Z2513 49)⟩,Z3318⟩,⟨⟨(R u79 Z757 79),(R (R Z5053 u48 48) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1655,Z6095,Z1655,Z1655⟩,⟨(R u100 Z2692 100),(R Z7111 u104 104),(R u100 Z2692 100),(R u100 Z2692 100)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3666,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z847 65) 113),(R (R Z5134 u48 48) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1763 u102 102),Z6154,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2769,(R (R Z7207 u24 24) u88 88),Z2769,Z2769⟩⟩,⟨⟨Z249,Z4046,Z249,Z249⟩,⟨Z1075,(R (R (R Z5359 u48 48) u86 86) u112 112),Z1075,Z1075⟩,⟨(R Z2027 u104 104),(R (R Z6390 u24 24) u88 88),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u122 (R u90 Z3004 90) 122),(R (R Z7510 u24 24) u88 88),(R u122 (R u90 Z3004 90) 122),(R u122 (R u90 Z3004 90) 122)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4593 u102 102),(R Z485 u26 26),(R Z485 u26 26)⟩,⟨Z1341,(R (R Z5704 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u44 (R Z2266 u36 36) 44),Z6691,(R u44 (R Z2266 u36 36) 44),(R u44 (R Z2266 u36 36) 44)⟩,Z3218⟩,⟨⟨Z691,(R Z4939 u86 86),Z691,Z691⟩,⟨Z1499,(R Z5960 u68 68),Z1499,Z1499⟩,⟨(R u49 Z2545 49),(R (R Z6947 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z941,(R (R Z5183 u48 48) u112 112),Z941,Z941⟩,⟨(R (R u100 (R Z1868 u68 68) 100) u108 108),Z6202,(R (R u100 (R Z1868 u68 68) 100) u108 108),(R (R u100 (R Z1868 u68 68) 100) u108 108)⟩,⟨(R u63 Z2811 63),Z7290,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z300,Z4146,Z300,Z300⟩,⟨Z1142,(R (R (R Z5404 u48 48) u86 86) u112 112),Z1142,Z1142⟩,⟨Z2112,Z6454,Z2112,Z2112⟩,⟨(R u127 Z3056 127),(R (R Z7536 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z507,(R (R Z4718 u48 48) u112 112),Z507,Z507⟩,⟨Z1388,Z5750,Z1388,Z1388⟩,⟨Z2353,(R (R (R Z6750 u24 24) u68 68) u88 88),Z2353,Z2353⟩,(R u127 Z3250 127)⟩,⟨⟨Z716,Z4989,Z716,Z716⟩,⟨Z1529,(R Z6024 u68 68),Z1529,Z1529⟩,⟨(R u49 Z2598 49),(R Z6994 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3496⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3854,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z974,Z5236,Z974,Z974⟩,⟨(R Z1920 u102 102),Z6280,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R Z2881 u24 24),(R Z7381 u104 104),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4262 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1248,Z5591,Z1248,Z1248⟩,⟨Z2143,Z6520,Z2143,Z2143⟩,⟨Z3124,(R Z7636 u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u44 Z580 44),(R (R Z4855 u48 48) u112 112),(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R Z1418 u26 26),(R (R Z5819 u48 48) u112 112),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R Z2397 u112 112),(R (R (R Z6802 u24 24) u68 68) u88 88),(R Z2397 u112 112),(R Z2397 u112 112)⟩,(R u63 Z3268 63)⟩,⟨⟨(R u79 Z744 79),Z5029,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6066,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2679 100),(R (R Z7054 u24 24) u88 88),(R u100 Z2679 100),(R u100 Z2679 100)⟩,Z3560⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3881,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z5299 u48 48) u112 112),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1938,(R (R Z6354 u24 24) u88 88),Z1938,Z1938⟩,⟨(R u122 (R u113 Z2943 113) 122),(R Z7437 u104 104),(R u122 (R u113 Z2943 113) 122),(R u122 (R u113 Z2943 113) 122)⟩⟩,⟨⟨(R u1 Z423 1),Z4428,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1320 90),(R Z5654 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2184 u108 108),Z6596,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3186,Z7744,Z3186,Z3186⟩⟩,⟨⟨(R u15 Z634 15),Z4910,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1438,(R (R Z5859 u48 48) u112 112),Z1438,Z1438⟩,⟨(R u49 Z2524 49),Z6898,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3325⟩,⟨⟨(R u15 Z761 15),(R Z5057 u86 86),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6112,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2706 49),Z7133,(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3635,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u79 Z786 79),(R (R Z5079 u86 86) u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6123,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2732 113),Z7173,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3974,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1045,(R (R (R Z5323 u48 48) u86 86) u112 112),Z1045,Z1045⟩,⟨Z1943,(R (R Z6366 u24 24) u88 88),Z1943,Z1943⟩,⟨(R u113 Z2955 113),(R (R Z7495 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z447 65),Z4482,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u90 Z1325 90),Z5661,(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2230,Z6619,Z2230,Z2230⟩,⟨(R Z3199 u58 58),Z7764,(R Z3199 u58 58),(R Z3199 u58 58)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4921 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1464,(R (R Z5870 u48 48) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2530 113),(R Z6910 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z885 u26 26),Z5140,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u100 Z1796 100),Z6164,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2778,(R (R Z7213 u24 24) u88 88),Z2778,Z2778⟩⟩,⟨⟨Z267,Z4072,Z267,Z267⟩,⟨Z1085,(R Z5370 u86 86),Z1085,Z1085⟩,⟨Z2040,Z6402,Z2040,Z2040⟩,⟨(R u122 (R u90 Z3009 90) 122),(R (R Z7516 u24 24) u88 88),(R u122 (R u90 Z3009 90) 122),(R u122 (R u90 Z3009 90) 122)⟩⟩,⟨⟨(R u90 Z495 90),(R (R Z4634 u48 48) u112 112),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1356,(R Z5724 u102 102),Z1356,Z1356⟩,⟨Z2318,(R (R (R Z6717 u24 24) u68 68) u88 88),Z2318,Z2318⟩,Z3227⟩,⟨⟨Z697,(R Z4950 u86 86),Z697,Z697⟩,⟨Z1508,(R (R (R Z5976 u24 24) u68 68) u88 88),Z1508,Z1508⟩,⟨(R u122 (R u113 Z2569 113) 122),(R (R Z6953 u24 24) u88 88),(R u122 (R u113 Z2569 113) 122),(R u122 (R u113 Z2569 113) 122)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3800,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z952,(R Z5193 u86 86),Z952,Z952⟩,⟨Z1880,Z6219,Z1880,Z1880⟩,⟨(R u127 Z2837 127),(R (R Z7308 u24 24) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z317 15),Z4182,(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1167,Z5436,Z1167,Z1167⟩,⟨Z2122,(R Z6468 u104 104),Z2122,Z2122⟩,⟨Z3068,(R (R Z7544 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z543 79),Z4749,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1394,(R Z5797 u102 102),Z1394,Z1394⟩,⟨Z2358,(R (R (R Z6765 u24 24) u68 68) u88 88),Z2358,Z2358⟩,(R u127 Z3255 127)⟩,⟨⟨Z721,Z5001,Z721,Z721⟩,⟨(R u90 Z1538 90),Z6040,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2624 113),Z7014,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3522⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3864,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z985,(R Z5259 u102 102),Z985,Z985⟩,⟨Z1927,Z6299,Z1927,Z1927⟩,⟨(R Z2906 u104 104),(R (R Z7401 u24 24) u88 88),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4290 u86 86),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨(R u90 Z1264 90),Z5605,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2154,Z6548,Z2154,Z2154⟩,⟨(R u127 Z3151 127),Z7650,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z612 u68 68),(R (R Z4879 u48 48) u112 112),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨Z1426,(R (R Z5833 u48 48) u112 112),Z1426,Z1426⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6825 u68 68),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,(R u127 Z3292 127)⟩,⟨⟨(R u79 Z749 79),Z5040,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),Z6078,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u100 Z2685 100),(R (R Z7085 u24 24) u88 88),(R u100 Z2685 100),(R u100 Z2685 100)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3642,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u79 Z792 79),Z5115,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1734 u36 36),Z6131,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2743 113),Z7190,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3998,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1064,(R Z5345 u86 86),Z1064,Z1064⟩,⟨Z2001,(R (R (R Z6373 u24 24) u88 88) u104 104),Z2001,Z2001⟩,⟨(R u122 Z2994 122),(R (R Z7502 u24 24) u88 88),(R u122 Z2994 122),(R u122 Z2994 122)⟩⟩,⟨⟨Z455,(R Z4520 u102 102),Z455,Z455⟩,⟨(R u122 (R u90 Z1329 90) 122),(R Z5679 u102 102),(R u122 (R u90 Z1329 90) 122),(R u122 (R u90 Z1329 90) 122)⟩,⟨(R Z2238 u108 108),(R Z6632 u104 104),(R Z2238 u108 108),(R Z2238 u108 108)⟩,(R Z3203 u58 58)⟩,⟨⟨(R u79 Z659 79),(R Z4928 u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1478,Z5907,Z1478,Z1478⟩,⟨(R u113 Z2534 113),(R (R Z6932 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3726,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u90 Z904 90),Z5146,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u100 Z1800 100),(R (R Z6180 u24 24) u88 88),(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2801 u86 86),Z7245,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨Z284,(R (R Z4106 u48 48) u112 112),Z284,Z284⟩,⟨Z1095,(R (R Z5384 u86 86) u102 102),Z1095,Z1095⟩,⟨(R (R Z2056 u36 36) u48 48),Z6420,(R (R Z2056 u36 36) u48 48),(R (R Z2056 u36 36) u48 48)⟩,⟨Z3018,(R (R Z7523 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u90 Z499 90),(R (R Z4678 u48 48) u112 112),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1369,Z5736,Z1369,Z1369⟩,⟨Z2339,(R Z6731 u68 68),Z2339,Z2339⟩,(R u63 Z3238 63)⟩,⟨⟨Z706,Z4958,Z706,Z706⟩,⟨Z1515,(R Z5992 u68 68),Z1515,Z1515⟩,⟨(R u113 Z2573 113),Z6971,(R u113 Z2573 113),(R u113 Z2573 113)⟩,Z3462⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3823,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨Z965,(R (R Z5199 u86 86) u102 102),Z965,Z965⟩,⟨Z1894,Z6235,Z1894,Z1894⟩,⟨(R u127 Z2847 127),(R (R Z7312 u24 24) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4210,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1176 u88 88),(R (R (R Z5477 u48 48) u102 102) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,Z6488,Z2134,Z2134⟩,⟨(R u122 Z3099 122),(R (R (R Z7550 u24 24) u88 88) u104 104),(R u122 Z3099 122),(R u122 Z3099 122)⟩⟩,⟨⟨(R u79 Z551 79),Z4766,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1402,(R Z5801 u102 102),Z1402,Z1402⟩,⟨Z2368,(R (R (R Z6793 u24 24) u68 68) u88 88),Z2368,Z2368⟩,(R u127 Z3259 127)⟩,⟨⟨(R u15 Z728 15),Z5009,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1550 u86 86),Z6050,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2635 113),Z7024,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3536⟩⟩,⟨⟨⟨Z153,Z3874,Z153,Z153⟩,⟨Z1000,(R Z5279 u102 102),Z1000,Z1000⟩,⟨Z1931,Z6312,Z1931,Z1931⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R Z7405 u24 24) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R (R (R Z402 u68 68) u88 88) u104 104),(R Z4302 u86 86),(R (R (R Z402 u68 68) u88 88) u104 104),(R (R (R Z402 u68 68) u88 88) u104 104)⟩,⟨Z1274,(R (R Z5628 u48 48) u112 112),Z1274,Z1274⟩,⟨(R u122 Z2170 122),Z6562,(R u122 Z2170 122),(R u122 Z2170 122)⟩,⟨(R u127 Z3162 127),Z7683,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z616 u68 68) u108 108),(R (R Z4894 u48 48) u112 112),(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,⟨(R u90 Z1431 90),(R (R Z5847 u48 48) u112 112),(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6840 u68 68),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,(R u127 Z3299 127)⟩,⟨⟨(R u79 Z753 79),(R (R Z5047 u48 48) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1631 u24 24),Z6090,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u100 Z2689 100),(R (R Z7091 u24 24) u88 88),(R u100 Z2689 100),(R u100 Z2689 100)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3651,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z5129 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u100 Z1752 100),Z6140,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2753,(R (R Z7204 u24 24) u88 88),Z2753,Z2753⟩⟩,⟨⟨(R u65 Z239 65),Z4030,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1071 u86 86),(R (R Z5354 u86 86) u102 102),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2022,(R (R Z6380 u24 24) u88 88),Z2022,Z2022⟩,⟨(R u122 (R u90 Z3001 90) 122),(R (R Z7506 u24 24) u88 88),(R u122 (R u90 Z3001 90) 122),(R u122 (R u90 Z3001 90) 122)⟩⟩,⟨⟨(R Z482 u26 26),Z4548,(R Z482 u26 26),(R Z482 u26 26)⟩,⟨(R u122 (R u90 Z1333 90) 122),(R (R Z5694 u48 48) u112 112),(R u122 (R u90 Z1333 90) 122),(R u122 (R u90 Z1333 90) 122)⟩,⟨(R u44 Z2246 44),Z6660,(R u44 Z2246 44),(R u44 Z2246 44)⟩,(R u122 Z3214 122)⟩,⟨⟨Z688,Z4935,Z688,Z688⟩,⟨Z1495,(R Z5954 u68 68),Z1495,Z1495⟩,⟨(R u113 Z2540 113),(R Z6939 u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3397⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3763,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z922,(R (R Z5174 u48 48) u112 112),Z922,Z922⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6192,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7268,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4126 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R Z1102 u24 24),(R (R Z5389 u86 86) u102 102),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2107,Z6442,Z2107,Z2107⟩,⟨(R u127 Z3049 127),(R (R Z7529 u24 24) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z503,Z4706,Z503,Z503⟩,⟨Z1377,(R (R Z5747 u48 48) u112 112),Z1377,Z1377⟩,⟨Z2345,(R Z6745 u68 68),Z2345,Z2345⟩,(R u63 Z3247 63)⟩,⟨⟨Z712,(R Z4982 u102 102),Z712,Z712⟩,⟨(R Z1522 u26 26),(R (R Z6004 u68 68) u104 104),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u113 Z2577 113),Z6980,(R u113 Z2577 113),(R u113 Z2577 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z970,(R Z5207 u86 86),Z970,Z970⟩,⟨Z1917,Z6256,Z1917,Z1917⟩,⟨Z2855,Z7341,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z4242,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1181,(R (R Z5504 u48 48) u112 112),Z1181,Z1181⟩,⟨(R u44 Z2138 44),Z6504,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R u122 Z3112 122),(R (R Z7562 u24 24) u88 88),(R u122 Z3112 122),(R u122 Z3112 122)⟩⟩,⟨⟨Z562,(R (R (R Z4795 u48 48) u86 86) u112 112),Z562,Z562⟩,⟨Z1412,(R (R (R Z5811 u48 48) u102 102) u112 112),Z1412,Z1412⟩,⟨Z2393,(R (R (R Z6797 u24 24) u68 68) u88 88),Z2393,Z2393⟩,Z3264⟩,⟨⟨(R u15 Z741 15),(R Z5023 u102 102),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6059,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2670 u36 36),Z7041,(R Z2670 u36 36),(R Z2670 u36 36)⟩,Z3553⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3878,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1018 u88 88),(R (R Z5288 u48 48) u112 112),(R Z1018 u88 88),(R Z1018 u88 88)⟩,⟨Z1935,Z6336,Z1935,Z1935⟩,⟨(R u49 Z2930 49),Z7411,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z406,(R (R Z4354 u48 48) u112 112),Z406,Z406⟩,⟨(R u90 Z1317 90),(R (R Z5648 u48 48) u112 112),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2180,Z6572,Z2180,Z2180⟩,⟨(R u127 Z3166 127),(R Z7715 u104 104),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4905 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u90 Z1435 90),(R (R Z5853 u48 48) u112 112),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2514 49),(R (R Z6887 u24 24) u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3319⟩,⟨⟨Z758,Z5054,Z758,Z758⟩,⟨(R Z1656 u88 88),Z6096,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u100 Z2693 100),Z7116,(R u100 Z2693 100),(R u100 Z2693 100)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3680,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z5135,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1765,Z6155,Z1765,Z1765⟩,⟨Z2773,(R (R (R Z7208 u24 24) u88 88) u104 104),Z2773,Z2773⟩⟩,⟨⟨Z261,Z4050,Z261,Z261⟩,⟨Z1081,(R Z5360 u86 86),Z1081,Z1081⟩,⟨(R Z2028 u104 104),(R (R Z6392 u24 24) u88 88),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u122 Z3005 122),(R (R Z7512 u24 24) u88 88),(R u122 Z3005 122),(R u122 Z3005 122)⟩⟩,⟨⟨(R u90 Z488 90),(R Z4602 u102 102),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1343,Z5707,Z1343,Z1343⟩,⟨Z2295,Z6695,Z2295,Z2295⟩,(R u122 Z3220 122)⟩,⟨⟨Z692,(R Z4940 u86 86),Z692,Z692⟩,⟨Z1500,(R Z5962 u68 68),Z1500,Z1500⟩,⟨(R u49 Z2547 49),(R (R Z6948 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z948,(R (R Z5187 u48 48) u112 112),Z948,Z948⟩,⟨(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108),Z6203,(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108),(R (R (R u100 (R Z1869 u68 68) 100) u104 104) u108 108)⟩,⟨(R u63 Z2814 63),(R (R Z7293 u24 24) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4154 u102 102),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1150 u24 24),(R (R (R Z5408 u48 48) u86 86) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2113,Z6456,Z2113,Z2113⟩,⟨(R u127 Z3057 127),(R (R Z7537 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z512,(R Z4742 u102 102),Z512,Z512⟩,⟨Z1389,Z5752,Z1389,Z1389⟩,⟨Z2354,(R Z6752 u68 68),Z2354,Z2354⟩,(R u127 Z3251 127)⟩,⟨⟨Z717,Z4991,Z717,Z717⟩,⟨Z1530,Z6030,Z1530,Z1530⟩,⟨(R u49 Z2610 49),Z6997,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3858,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z978,(R (R Z5243 u48 48) u112 112),Z978,Z978⟩,⟨(R Z1922 u102 102),Z6283,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R Z2883 u24 24),Z7395,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨Z349,(R Z4266 u86 86),Z349,Z349⟩,⟨(R Z1256 u26 26),Z5597,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2145,Z6536,Z2145,Z2145⟩,⟨(R u63 Z3127 63),Z7640,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u44 Z581 44),(R Z4869 u102 102),(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R u90 Z1421 90),Z5821,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R (R Z6803 u24 24) u68 68) u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,(R u63 Z3269 63)⟩,⟨⟨(R u79 Z745 79),(R (R Z5032 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6068,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2680,(R (R Z7068 u24 24) u88 88),Z2680,Z2680⟩,Z3572⟩⟩,⟨⟨⟨Z194,Z3885,Z194,Z194⟩,⟨(R (R Z1022 u68 68) u88 88),(R (R Z5303 u48 48) u112 112),(R (R Z1022 u68 68) u88 88),(R (R Z1022 u68 68) u88 88)⟩,⟨Z1939,(R (R Z6358 u24 24) u88 88),Z1939,Z1939⟩,⟨(R u122 (R u113 Z2946 113) 122),(R (R Z7489 u24 24) u88 88),(R u122 (R u113 Z2946 113) 122),(R u122 (R u113 Z2946 113) 122)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4454 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u122 (R u90 Z1321 90) 122),Z5655,(R u122 (R u90 Z1321 90) 122),(R u122 (R u90 Z1321 90) 122)⟩,⟨Z2189,(R Z6604 u104 104),Z2189,Z2189⟩,⟨Z3191,Z7746,Z3191,Z3191⟩⟩,⟨⟨Z643,(R (R Z4917 u48 48) u112 112),Z643,Z643⟩,⟨Z1439,Z5862,Z1439,Z1439⟩,⟨(R u113 Z2525 113),Z6902,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3327⟩,⟨⟨(R u15 Z763 15),Z5062,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z6114 u24 24) u88 88),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2707 49),Z7135,(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3619⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28057 ok28057)
