import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s36561 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050849) (lf 8707773020082839044132) (lf 57349)) (node (lf 778267) (lf 107214598144054) (lf 778267) (lf 778267)) (node (lf 1646665) (lf 113263120072776) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 8707628889501600137224) (lf 7047258149) (lf 7047258149))) (node (node (lf 13745036271621) (lf 3211569) (lf 8707908131370195288106) (lf 13745036271621)) (node (lf 6862972516324592599178) (lf 7379472327789397770256) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8191291231262545068174) (lf 9150404811357684154414) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15772246187) (lf 765688906493804556) (lf 15772246187) (lf 15772246187))) (node (node (lf 5301723143) (lf 3473761) (lf 111062620389426) (lf 5301723143)) (node (lf 1089973376620322978) (lf 819750793317302296) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 990909030104334484) (lf 9298140914424935563348) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8389566579) (lf 747678905225494548) (lf 8389566579) (lf 8389566579))) (node (node (lf 1677910035) (lf 107214866432024) (lf 9002920942854914785348) (lf 1677910035)) (node (lf 33539064438813) (lf 1008892084881031196) (lf 33539064438813) (lf 33539064438813)) (node (lf 139103322218715) (lf 120952655151152) (lf 139103322218715) (lf 139103322218715)) (node (lf 8255332443) (lf 8707854076080038838292) (lf 8255332443) (lf 8255332443)))) (node (node (node (lf 1597575) (lf 3416479) (lf 8707908128071660404772) (lf 1597575)) (node (lf 2214830097) (lf 113262784528460) (lf 2214830097) (lf 2214830097)) (node (lf 1044949476249747652) (lf 123159127523406) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 15369543845) (lf 9127297032) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885787659) (lf 3227973) (lf 13959135280) (lf 2885787659)) (node (lf 26941055082509) (lf 1116971880478769168) (lf 26941055082509) (lf 26941055082509)) (node (lf 63228026200147) (lf 1008916274136842312) (lf 63228026200147) (lf 63228026200147)) (node (lf 110016824881924623227781164) (lf 828739301277106188) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 26939175837705) (lf 3244397) (lf 9003074055346641010738) (lf 26939175837705)) (node (lf 3825508373) (lf 117653516156952) (lf 3825508373) (lf 3825508373)) (node (lf 9076798001593970114710) (lf 891787499385962504) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1117027414004498644) (lf 1062930883168043028) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 10330428900450345598996) (lf 927848736091652124) (lf 990906280519106630) (lf 10330428900450345598996)) (node (lf 1597507) (lf 9150593952646429409308) (lf 1597507) (lf 1597507)) (node (lf 778331) (lf 945863680263340100) (lf 778331) (lf 778331)) (node (lf 68727329366077) (lf 9002776810074652622884) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 4630683653) (lf 3326229) (lf 9002893904764476096550) (lf 4630683653)) (node (lf 1368227) (lf 1117015865977405536) (lf 1368227) (lf 1368227)) (node (lf 129206509461643) (lf 15033303136) (lf 129206509461643) (lf 129206509461643)) (node (lf 9076870068535266164902) (lf 120955406614536) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 15944059559947) (lf 3293515) (lf 114362765885488) (lf 15944059559947)) (node (lf 1062944631225090188) (lf 85767007469592) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 133605361377491) (lf 1008919572671742028) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040943791) (lf 108861046964236) (lf 16040943791) (lf 16040943791))) (node (node (lf 936836693155233928) (lf 3375481) (lf 129754720993336) (lf 936836693155233928)) (node (lf 101717107859607) (lf 94568469331996) (lf 101717107859607) (lf 101717107859607)) (node (lf 138003407855819) (lf 747678908379611156) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577880279) (lf 9932603412) (lf 16577880279) (lf 16577880279))) (node (node (lf 12550627467) (lf 13087752250) (lf 990907380701823058) (lf 12550627467)) (node (lf 97926681115943859833552900) (lf 136350985551916) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1013431976714698912) (lf 990907373118521426) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 1153060609606975724) (lf 97867541135396) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 4764803079) (lf 3195173) (lf 11408900138) (lf 4764803079)) (node (lf 819750800901554310) (lf 8264843985735028801552) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12249052438445024641036) (lf 954857684640301100) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1925227) (lf 6567779557548658819084) (lf 1925227) (lf 1925227))) (node (node (lf 86321394720901) (lf 3424597) (lf 1062970465587003440) (lf 86321394720901)) (node (lf 1071952929991475342) (lf 15033171992) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 64327672045589) (lf 1135030259721961548) (lf 64327672045589) (lf 64327672045589)) (node (lf 8255348851) (lf 8707854071681992327180) (lf 8255348851) (lf 8255348851))) (node (node (lf 1220629) (lf 3506559) (lf 134154378182716) (lf 1220629)) (node (lf 1531963) (lf 8264916049926136627228) (lf 1531963) (lf 1531963)) (node (lf 51133398229021) (lf 114360215920676) (lf 51133398229021) (lf 51133398229021)) (node (lf 136905775554745) (lf 8117477200926966628372) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 88521223348365) (lf 1335408) (lf 134155988795496) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 116560447045686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876163) (lf 666607514862911496) (lf 1876163) (lf 1876163)) (node (lf 2105591) (lf 1062939679261163556) (lf 2105591) (lf 2105591))))) (node (node (node (node (lf 548869) (lf 2105569) (lf 1044949473765949476) (lf 548869)) (node (lf 778255) (lf 1008913531129298998) (lf 778255) (lf 778255)) (node (lf 57729259970569) (lf 13422690376) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564549) (lf 9127198728) (lf 7852564549) (lf 7852564549))) (node (node (lf 9739988966106397196292) (lf 3359031) (lf 101159096746032) (lf 9739988966106397196292)) (node (lf 1417261) (lf 819734304535265296) (lf 1417261) (lf 1417261)) (node (lf 123709085573321) (lf 1008906378532192310) (lf 123709085573321) (lf 123709085573321)) (node (lf 68726792478797) (lf 801717702841729036) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 11745239183) (lf 3162467) (lf 990906279176929330) (lf 11745239183)) (node (lf 3825623077) (lf 837769590141796376) (lf 3825623077) (lf 3825623077)) (node (lf 1098999269653250196) (lf 9298140915524447191126) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 8389566549) (lf 9002758786880050085908) (lf 8389566549) (lf 8389566549))) (node (node (lf 3691175955) (lf 117658683621400) (lf 1062963874422947908) (lf 3691175955)) (node (lf 8389107757) (lf 7896134290838605381660) (lf 8389107757) (lf 8389107757)) (node (lf 139103053766813) (lf 882806688410271800) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 747687701318516772) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1335443) (lf 3211529) (lf 882796790993518630) (lf 1335443)) (node (lf 6509830161) (lf 123156241842252) (lf 6509830161) (lf 6509830161)) (node (lf 1044949476249747592) (lf 117661971955796) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 7047274567) (lf 7305793433487435923464) (lf 7047274567) (lf 7047274567))) (node (node (lf 5033517067) (lf 3162439) (lf 134148203708464) (lf 5033517067)) (node (lf 59926672416781) (lf 9298113855443775946768) (lf 59926672416781) (lf 59926672416781)) (node (lf 63227757748243) (lf 8043708267617806041160) (lf 63227757748243) (lf 63227757748243)) (node (lf 1135037413930598572) (lf 114358605021196) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 10035244966473436872712) (lf 3285391) (lf 1062950674377441336) (lf 10035244966473436872712)) (node (lf 7852236837) (lf 136347495530520) (lf 7852236837) (lf 7852236837)) (node (lf 51133398212635) (lf 1044909887320743944) (lf 51133398212635) (lf 51133398212635)) (node (lf 8121147507) (lf 936846588960456724) (lf 8121147507) (lf 8121147507))) (node (node (lf 1269787) (lf 1008895937198424092) (lf 127556637229126) (lf 1269787)) (node (lf 680003) (lf 9298275991627431346204) (lf 680003) (lf 680003)) (node (lf 1827035) (lf 1062957271447494724) (lf 1827035) (lf 1827035)) (node (lf 114852675792889672658419772) (lf 882795691481890852) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 11074084997) (lf 3522841) (lf 9002920926362240368678) (lf 11074084997)) (node (lf 10773348923200854310916) (lf 9663873040) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1053955576127045770) (lf 16912449648) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 66528037642341) (lf 9003074032256896827400) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 42333143965709) (lf 3359055) (lf 1703984) (lf 42333143965709)) (node (lf 1433647) (lf 1116978477548142616) (lf 1433647) (lf 1433647)) (node (lf 8043744303020015894674) (lf 1008922871206674508) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1076488969238724782) (lf 8707773006888699510796) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 5570207763) (lf 3473785) (lf 13153894460) (lf 5570207763)) (node (lf 828762948696850582) (lf 109961632350236) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9224371956933029675162) (lf 891794096455729172) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16577650871) (lf 7453367392674450538516) (lf 16577650871) (lf 16577650871))) (node (node (lf 33537050976269) (lf 622627) (lf 16376266868) (lf 33537050976269)) (node (lf 1026937276696404162) (lf 109962840309806) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 843877) (lf 15570108511) (lf 843877) (lf 843877)) (node (lf 1153060609204256988) (lf 828752495416639524) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 11208302727) (lf 3162407) (lf 882798990016872490) (lf 11208302727)) (node (lf 8486322024707295297670) (lf 100065222246416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1695823) (lf 1116987273641558060) (lf 1695823) (lf 1695823)) (node (lf 7315742763) (lf 7305649320498383061004) (lf 7315742763) (lf 7315742763))) (node (node (lf 6346382602072256233604) (lf 3490135) (lf 1099008059235991600) (lf 6346382602072256233604)) (node (lf 62125695672337) (lf 783720896249823256) (lf 62125695672337) (lf 62125695672337)) (node (lf 12544308438262509764628) (lf 8265096221399022469198) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16577896691) (lf 6567779561946705330196) (lf 16577896691) (lf 16577896691))) (node (node (lf 5704458261) (lf 85764256006168) (lf 15838576700) (lf 5704458261)) (node (lf 94905178124558541550600218) (lf 7379535384781250838556) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555767837) (lf 945847187588923430) (lf 53332555767837) (lf 53332555767837)) (node (lf 136905641238713) (lf 13959856148) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 720662262378037388) (lf 16644595832) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 113812943986823) (lf 136351656640566) (lf 113812943986823) (lf 113812943986823)) (node (lf 1892547) (lf 8707529810309797806088) (lf 1892547) (lf 1892547)) (node (lf 2056431) (lf 107763145932836) (lf 2056431) (lf 2056431))))) (node (node (node (node (lf 1106053) (lf 3219847) (lf 9002956954059747770404) (lf 1106053)) (node (lf 1319055) (lf 927848738104918074) (lf 1319055) (lf 1319055)) (node (lf 110514274869385) (lf 14227767372) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443580645) (lf 1098953083654111240) (lf 16443580645) (lf 16443580645))) (node (node (lf 110510650499205) (lf 3359035) (lf 114361557778480) (lf 110510650499205)) (node (lf 59926672416811) (lf 7600959357463881646096) (lf 59926672416811) (lf 59926672416811)) (node (lf 123159329751240) (lf 927843783054819386) (lf 123159329751240) (lf 123159329751240)) (node (lf 62129722466349) (lf 891789696731316236) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11745222791) (lf 3342691) (lf 120958225186866) (lf 11745222791)) (node (lf 4094058517) (lf 102262098051096) (lf 4094058517) (lf 4094058517)) (node (lf 103367511432038389123694614) (lf 9150593986731289870426) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104664576213) (lf 81367887380500) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 14429642899) (lf 136352529055768) (lf 127556503011396) (lf 14429642899)) (node (lf 516151) (lf 954848890426392604) (lf 516151) (lf 516151)) (node (lf 139103053717661) (lf 107758515421244) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846315707) (lf 765702099828031524) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 872488965) (lf 3178765) (lf 801731997163995174) (lf 872488965)) (node (lf 1319057) (lf 1008919577168183374) (lf 1319057) (lf 1319057)) (node (lf 58829979639883) (lf 138552693194836) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577798375) (lf 108860778528776) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624254603) (lf 3293511) (lf 13153894448) (lf 13624254603)) (node (lf 59927477723149) (lf 9298122862643030704144) (lf 59927477723149) (lf 59927477723149)) (node (lf 102158438002440724053245970) (lf 8265123239698251857992) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 138554371768492) (lf 1098955282677465100) (lf 138554371768492) (lf 138554371768492))) (node (node (lf 114908697059465) (lf 3457393) (lf 108863999754296) (lf 114908697059465)) (node (lf 11363716797751540088852) (lf 1135024762163740696) (lf 11363716797751540088852) (lf 11363716797751540088852)) (node (lf 104576584825608357357895706) (lf 747674510333100044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 7986896983) (lf 8560090972305744085012) (lf 7986896983) (lf 7986896983))) (node (node (lf 3959644179) (lf 11543085091) (lf 990906280787542090) (lf 3959644179)) (node (lf 1728707) (lf 109962706092076) (lf 1728707) (lf 1728707)) (node (lf 1585337444088922204) (lf 945866978798223434) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 139105067245805) (lf 11006246948) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 13221601413) (lf 3473693) (lf 9002956955159259398182) (lf 13221601413)) (node (lf 1026915284114751620) (lf 900799095143333904) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 42336231399437) (lf 837764093791649836) (lf 42336231399437) (lf 42336231399437)) (node (lf 13282196226605860028488) (lf 7231790286609372577804) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 81000833945388945089052676) (lf 3539279) (lf 134154378182704) (lf 81000833945388945089052676)) (node (lf 96218744414351) (lf 12214255640) (lf 96218744414351) (lf 96218744414351)) (node (lf 1744981) (lf 981902372551442508) (lf 1744981) (lf 1744981)) (node (lf 70926084186217) (lf 1044949472155336716) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 12013707411) (lf 3375485) (lf 13288128572) (lf 12013707411)) (node (lf 1107986125593821334) (lf 117658213859356) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 53332555817045) (lf 990873288258060308) (lf 53332555817045) (lf 53332555817045)) (node (lf 66528306077753) (lf 8707745989688981749780) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85837127537679366701088780) (lf 13826023502) (lf 1099005866386817128) (lf 85837127537679366701088780)) (node (lf 1026937276495052932) (lf 117659421818926) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 942183) (lf 1062977062656868447) (lf 942183) (lf 942183)) (node (lf 1056863) (lf 9002839860469435924516) (lf 1056863) (lf 1056863)))) (node (node (node (lf 11208417415) (lf 3326247) (lf 1062942977796046890) (lf 11208417415)) (node (lf 90068884478223274941366282) (lf 113259361976336) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 12322920488879339945998) (lf 9150512896649229615148) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040960235) (lf 8117306059743079727116) (lf 16040960235) (lf 16040960235))) (node (node (lf 774704907278172292) (lf 3490139) (lf 990889780730888242) (lf 774704907278172292)) (node (lf 1466419) (lf 927836086473162776) (lf 1466419) (lf 1466419)) (node (lf 134704470319301) (lf 8265105228598277226574) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577880275) (lf 7305649324896429572116) (lf 16577880275) (lf 16577880275))) (node (node (lf 117108525670533) (lf 1335320) (lf 1062977062656868412) (lf 117108525670533)) (node (lf 102816283967642) (lf 8043681221830785957916) (lf 102816283967642) (lf 102816283967642)) (node (lf 68725718556749) (lf 945849386612178986) (lf 68725718556749) (lf 68725718556749)) (node (lf 1153058410315284664) (lf 1098992668220751892) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 990878240020267148) (lf 16913031292) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 127008023109831) (lf 113262180548666) (lf 127008023109831) (lf 127008023109831)) (node (lf 1925283) (lf 738665109706276872) (lf 1925283) (lf 1925283)) (node (lf 2105473) (lf 9002893903664964468772) (lf 2105473) (lf 2105473))))) (node (node (node (node (lf 1597573) (lf 3293443) (lf 134151425392676) (lf 1597573)) (node (lf 1237135) (lf 1116999922454822970) (lf 1237135) (lf 1237135)) (node (lf 128107132035269) (lf 917580) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906676933) (lf 9002812823478508863496) (lf 15906676933) (lf 15906676933))) (node (node (lf 109960357789828) (lf 3350935) (lf 1098979471933243440) (lf 109960357789828)) (node (lf 33538124898317) (lf 954842291477512208) (lf 33538124898317) (lf 33538124898317)) (node (lf 123159329702032) (lf 927851479636213832) (lf 123159329702032) (lf 123159329702032)) (node (lf 110016824881924623630630956) (lf 990868890009862156) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 1187857) (lf 3309929) (lf 8560280139982768406578) (lf 1187857)) (node (lf 7852154901) (lf 109958679560216) (lf 7852154901) (lf 7852154901)) (node (lf 1108007568553951430) (lf 1135043453861691504) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 139104664461525) (lf 114359141793812) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 963870385950048390) (lf 878301993364799516) (lf 8707908145663846449220) (lf 963870385950048390)) (node (lf 2097336) (lf 9298122869240100470812) (lf 2097336) (lf 2097336)) (node (lf 1135030266232520860) (lf 120952655151164) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2072701) (lf 936842191987621924) (lf 2072701) (lf 2072701)))) (node (node (node (lf 1409392645) (lf 3375377) (lf 1062940778772791334) (lf 1409392645)) (node (lf 319523) (lf 1135023667417153620) (lf 319523) (lf 319523)) (node (lf 99740291233316286277107722) (lf 138552827412566) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16040911015) (lf 990906276358357000) (lf 16040911015) (lf 16040911015))) (node (node (lf 13624369291) (lf 3162443) (lf 1098986069003108400) (lf 13624369291)) (node (lf 130303739125901) (lf 10469212184) (lf 130303739125901) (lf 130303739125901)) (node (lf 133605092925651) (lf 9298276015816687157320) (lf 133605092925651) (lf 133605092925651)) (node (lf 7584211023) (lf 8117450174931155845132) (lf 7584211023) (lf 7584211023))) (node (node (lf 114909770817673) (lf 3178869) (lf 1098992670636671032) (lf 114909770817673)) (node (lf 93696104730989123407757334) (lf 123152819290136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 121510733439131) (lf 9396019212) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712130803) (lf 936849887495389204) (lf 16712130803) (lf 16712130803))) (node (node (lf 12550643867) (lf 11678277678) (lf 129755928952906) (lf 12550643867)) (node (lf 97926681115943860034904130) (lf 117659287601196) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1585337444088922144) (lf 115462680338514) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304224719069) (lf 7231925407792333471780) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 7231862348606289805445) (lf 3440927) (lf 93462515286058) (lf 7231862348606289805445)) (node (lf 10847144912192639614982) (lf 1116971880478343184) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 59929625468997) (lf 8043681230626878980140) (lf 59929625468997) (lf 59929625468997)) (node (lf 136355080093924) (lf 8707529812508821061644) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 81000834017453136398098436) (lf 3277139) (lf 14764703792) (lf 81000834017453136398098436)) (node (lf 96218677297294) (lf 13825064984) (lf 96218677297294) (lf 96218677297294)) (node (lf 46734814781461) (lf 119854284357708) (lf 46734814781461) (lf 46734814781461)) (node (lf 13577380161132323242032) (lf 120955675049996) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 12013756563) (lf 3506557) (lf 1062960569982206012) (lf 12013756563)) (node (lf 66524279136281) (lf 136349911810076) (lf 66524279136281) (lf 66524279136281)) (node (lf 51133398294605) (lf 90166329212964) (lf 51133398294605) (lf 51133398294605)) (node (lf 13872496543863466164280) (lf 108861583835156) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 85837127663781805736230924) (lf 14631329882) (lf 127558113624156) (lf 85837127663781805736230924)) (node (lf 56630687948871) (lf 136351119769646) (lf 56630687948871) (lf 56630687948871)) (node (lf 106994141370981130044981282) (lf 936825697433911304) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 974959) (lf 114360215633956) (lf 974959) (lf 974959)))) (node (node (node (lf 1122313) (lf 3309867) (lf 1062963872678117418) (lf 1122313)) (node (lf 96218878664843) (lf 9664593936) (lf 96218878664843) (lf 96218878664843)) (node (lf 114912858300559) (lf 9298122878036193493036) (lf 114912858300559) (lf 114912858300559)) (node (lf 16040943819) (lf 747674507984289804) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973575) (lf 3318163) (lf 107764085456946) (lf 1140973575)) (node (lf 102816619585683) (lf 1008900880973791256) (lf 102816619585683) (lf 102816619585683)) (node (lf 121510330671253) (lf 9298167932724164952142) (lf 121510330671253) (lf 121510330671253)) (node (lf 16309182643) (lf 90169885884436) (lf 16309182643) (lf 16309182643))) (node (node (lf 116558232961156) (lf 94562496643096) (lf 936859786321412164) (lf 116558232961156)) (node (lf 1126002723126591642) (lf 9298059818845317169180) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 105181121531399715726983244) (lf 122608700391472) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 2056315) (lf 127553281785876) (lf 2056315) (lf 2056315))) (node (node (lf 270351) (lf 1008900885470511148) (lf 270351) (lf 270351)) (node (lf 7896134315035445444742) (lf 12483166266) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1876069) (lf 9002749773083725561864) (lf 1876069) (lf 1876069)) (node (lf 8658034801) (lf 936859784173928484) (lf 8658034801) (lf 8658034801)))))) (node (node (node (node (node (lf 90117) (lf 2105597) (lf 9002920925262728740900) (lf 90117)) (node (lf 188431) (lf 927848737836482614) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 116561655005256) (lf 57729259987013) (lf 57729259987013)) (node (lf 7852630117) (lf 828737101985349640) (lf 7852630117) (lf 7852630117))) (node (node (lf 40133315338245) (lf 3244337) (lf 828760191729549360) (lf 40133315338245)) (node (lf 8633859947400709554314) (lf 8264916043329066860560) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8781650092566125297806) (lf 1008901980485681198) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 9224444023324234301610) (lf 936842190377009164) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 5301985295) (lf 3490145) (lf 8560199075189475590194) (lf 5301985295)) (node (lf 1089971177395601554) (lf 900815587817930776) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1098999269653364884) (lf 9298167936022699835476) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 68727597867093) (lf 7231871355800711905300) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1677910023) (lf 10939367448) (lf 13960249412) (lf 1677910023)) (node (lf 68723570860077) (lf 85769423781916) (lf 68723570860077) (lf 68723570860077)) (node (lf 123709890977949) (lf 882803389875388466) (lf 123709890977949) (lf 123709890977949)) (node (lf 8255332411) (lf 9003001981259928535060) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1204363) (lf 3482023) (lf 9003056033251550101540) (lf 1204363)) (node (lf 6509830173) (lf 116561319460940) (lf 6509830173) (lf 6509830173)) (node (lf 936859236700815496) (lf 13825343566) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 9003074085041038983332) (lf 1044909887320457224) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 5033271307) (lf 3260741) (lf 491568) (lf 5033271307)) (node (lf 59926672416805) (lf 1134986279256686608) (lf 59926672416805) (lf 59926672416805)) (node (lf 50033483997203) (lf 109958679593032) (lf 50033483997203) (lf 50033483997203)) (node (lf 139104127639725) (lf 101164465455116) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10035172900632860393480) (lf 3260781) (lf 882806686598266936) (lf 10035172900632860393480)) (node (lf 7852204069) (lf 119852807847960) (lf 7852204069) (lf 7852204069)) (node (lf 1794139) (lf 945830694914506760) (lf 1794139) (lf 1794139)) (node (lf 1135041812513980628) (lf 1098959680723877908) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10330428896601853558792) (lf 963877533110681628) (lf 1044949476047650886) (lf 10330428896601853558792)) (node (lf 565315) (lf 9298167905236374257692) (lf 565315) (lf 565315)) (node (lf 778327) (lf 13154115652) (lf 778327) (lf 778327)) (node (lf 68727329235005) (lf 801730896981262372) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 4630814725) (lf 3375385) (lf 936857585284857894) (lf 4630814725)) (node (lf 1400995) (lf 1135030264486920288) (lf 1400995) (lf 1400995)) (node (lf 129207314768011) (lf 136354475212896) (lf 129207314768011) (lf 129207314768011)) (node (lf 1908841) (lf 127552476479496) (lf 1908841) (lf 1908841))) (node (node (lf 42332338626571) (lf 3342667) (lf 13556596784) (lf 42332338626571)) (node (lf 129753983303820) (lf 981870486713761816) (lf 129753983303820) (lf 129753983303820)) (node (lf 120410953375891) (lf 1135020364117164108) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911055) (lf 936859782563315724) (lf 16040911055) (lf 16040911055))) (node (node (lf 936836693155217544) (lf 3408249) (lf 134152767569976) (lf 936836693155217544)) (node (lf 135802102669479) (lf 95667980976156) (lf 135802102669479) (lf 135802102669479)) (node (lf 120410684874907) (lf 81370236190740) (lf 120410684874907) (lf 120410684874907)) (node (lf 16577880247) (lf 990873288056471572) (lf 16577880247) (lf 16577880247))) (node (node (lf 14698111115) (lf 13422362659) (lf 14765654108) (lf 14698111115)) (node (lf 117111478853765) (lf 138550008840236) (lf 117111478853765) (lf 117111478853765)) (node (lf 1153045214564941984) (lf 1044950569250971730) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1153060609606975708) (lf 8117369123332002562084) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 4765048839) (lf 3227941) (lf 1044928579018031146) (lf 4765048839)) (node (lf 1035927981531652258) (lf 9150287701274697891856) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12249124496039062568972) (lf 981879282807177260) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 7449976939) (lf 6789140486433576091660) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743109) (lf 3359063) (lf 1098999263142838320) (lf 95117487743109)) (node (lf 26941189365777) (lf 917528) (lf 26941189365777) (lf 26941189365777)) (node (lf 64327135043605) (lf 138546787516492) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679251) (lf 8707908114877520871436) (lf 7852679251) (lf 7852679251))) (node (node (lf 1677893651) (lf 10939924496) (lf 14093533244) (lf 1677893651)) (node (lf 33539064487979) (lf 7379481341585722294300) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718605853) (lf 945846088077295652) (lf 68725718605853) (lf 68725718605853)) (node (lf 136905775456441) (lf 8560199058696801173524) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 121506840682645) (lf 917571) (lf 134156257230956) (lf 121506840682645)) (node (lf 98531217821735768159698950) (lf 117659958689846) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1876131) (lf 6567707497755597504520) (lf 1876131) (lf 1876131)) (node (lf 2105583) (lf 1098968476816998436) (lf 2105583) (lf 2105583))))) (node (node (node (node (lf 90119) (lf 3162371) (lf 1062963872275464228) (lf 90119)) (node (lf 86441664369572614215221262) (lf 1116999922186387510) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1477237857281687560) (lf 136352864600136) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 7852564517) (lf 990866690986606600) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740205138888510980100) (lf 3424567) (lf 882806686598234160) (lf 9740205138888510980100)) (node (lf 26941055131685) (lf 9150404794865009737744) (lf 26941055131685) (lf 26941055131685)) (node (lf 114912858284177) (lf 8265123229802647207990) (lf 114912858284177) (lf 114912858284177)) (node (lf 62129722662989) (lf 828739301008605196) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13892722831) (lf 3195235) (lf 1098992670234017842) (lf 13892722831)) (node (lf 3825623061) (lf 963870381587218456) (lf 3825623061) (lf 3825623061)) (node (lf 1761367) (lf 1008923971792142422) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389332) (lf 765693303735009300) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5838659603) (lf 117660831105048) (lf 1098992671441977412) (lf 5838659603)) (node (lf 8389107741) (lf 8265069172313467502620) (lf 8389107741) (lf 8389107741)) (node (lf 139103322218709) (lf 12348547128) (lf 139103322218709) (lf 139103322218709)) (node (lf 16980599003) (lf 747687702123823140) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 1597587) (lf 3227913) (lf 11140464678) (lf 1597587)) (node (lf 10805813393) (lf 123158389325900) (lf 10805813393) (lf 10805813393)) (node (lf 1044949476249731208) (lf 123159530176596) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 7047274535) (lf 936856483759947784) (lf 7047274535) (lf 7047274535))) (node (node (lf 9597722763) (lf 3211591) (lf 891820483057057840) (lf 9597722763)) (node (lf 33538124849165) (lf 8043744265628499492880) (lf 33538124849165) (lf 33538124849165)) (node (lf 63228026183699) (lf 8265069196502723313736) (lf 63228026183699) (lf 63228026183699)) (node (lf 130307833233580) (lf 9395732492) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10035244966473436856328) (lf 3375473) (lf 1098979471933276216) (lf 10035244966473436856328)) (node (lf 7852236821) (lf 138546787221528) (lf 7852236821) (lf 7852236821)) (node (lf 67626072694859) (lf 1062924286098661384) (lf 67626072694859) (lf 67626072694859)) (node (lf 8121147495) (lf 7748434233061047418900) (lf 8121147495) (lf 8121147495))) (node (node (lf 1946378259) (lf 1008913529384468508) (lf 129755660517446) (lf 1946378259)) (node (lf 1614019) (lf 95669054717996) (lf 1614019) (lf 1614019)) (node (lf 1827031) (lf 945864779774967878) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658288700) (lf 891802890870849572) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 13221568645) (lf 3375389) (lf 13960003622) (lf 13221568645)) (node (lf 94569074278532) (lf 774698303697911824) (lf 94569074278532) (lf 94569074278532)) (node (lf 1053962173196812426) (lf 138555109113976) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 66528037642313) (lf 6051198665889813790732) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 42334217707533) (lf 3408207) (lf 120960238452784) (lf 42334217707533)) (node (lf 26941189349415) (lf 1134992876326060056) (lf 26941189349415) (lf 26941189349415)) (node (lf 8929188018558074372242) (lf 116555749425228) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 62129856946281) (lf 945870280353005580) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5570453523) (lf 3506553) (lf 990899676335603772) (lf 5570453523)) (node (lf 1107986675685277862) (lf 10469605404) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9224371956933029609626) (lf 909808494965243924) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2039929) (lf 936856484565254164) (lf 2039929) (lf 2039929))) (node (node (lf 51129237020685) (lf 1335372) (lf 1062970472298020956) (lf 51129237020685)) (node (lf 954873085387358340) (lf 11677564974) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 876645) (lf 15838576735) (lf 876645) (lf 876645)) (node (lf 1056891) (lf 936849888569131044) (lf 1056891) (lf 1056891)))) (node (node (node (lf 13355786375) (lf 3211559) (lf 114360618287146) (lf 13355786375)) (node (lf 1400875) (lf 102264245534736) (lf 1400875) (lf 1400875)) (node (lf 61028197556295) (lf 1135001672419475500) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449960491) (lf 7453223273088327909388) (lf 7449960491) (lf 7449960491))) (node (node (lf 702640716170477700) (lf 3539287) (lf 101167015591986) (lf 702640716170477700)) (node (lf 1369121227842879504) (lf 819749693805658136) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 121510330785989) (lf 954876378217087054) (lf 121510330785989) (lf 121510330785989)) (node (lf 16846332147) (lf 6789140490831622602772) (lf 16846332147) (lf 16846332147))) (node (node (lf 5704491029) (lf 85766403489816) (lf 16375513148) (lf 5704491029)) (node (lf 94905178124557991190806554) (lf 900805692481929244) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 68725987057741) (lf 11140849702) (lf 68725987057741) (lf 68725987057741)) (node (lf 141303956185273) (lf 990906277163663380) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8117288054694580748428) (lf 16912449571) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127008023060679) (lf 138550679928886) (lf 127008023060679) (lf 127008023060679)) (node (lf 1892515) (lf 9002677715489687502856) (lf 1892515) (lf 1892515)) (node (lf 2023663) (lf 8117450188125295378468) (lf 2023663) (lf 2023663))))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 120957285662756) (lf 1138821)) (node (lf 1826977) (lf 954870335869190202) (lf 1826977) (lf 1826977)) (node (lf 128107132035271) (lf 14362001484) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638241477) (lf 801715504489578504) (lf 15638241477) (lf 15638241477))) (node (node (lf 79174032212100) (lf 3440955) (lf 12348489776) (lf 79174032212100)) (node (lf 33538124898341) (lf 7822320286348798918672) (lf 33538124898341) (lf 33538124898341)) (node (lf 114912791167120) (lf 1008908577555447866) (lf 114912791167120) (lf 114912791167120)) (node (lf 68726792429645) (lf 909804095509233676) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 13892706439) (lf 3178857) (lf 127555295051826) (lf 13892706439)) (node (lf 7852236851) (lf 1116994970222805016) (lf 7852236851) (lf 7852236851)) (node (lf 135804116164807) (lf 9298167939321234718810) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028069) (lf 882786895388868628) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 138551552344088) (lf 129755526299716) (lf 12282159239)) (node (lf 516143) (lf 8043744272225569259548) (lf 516143) (lf 516143)) (node (lf 1135030266232520916) (lf 111057050353724) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 16846250203) (lf 765702100633337892) (lf 16846250203) (lf 16846250203)))) (node (node (node (lf 1409359877) (lf 3244301) (lf 101166210285606) (lf 1409359877)) (node (lf 15100813457) (lf 1135020368882270286) (lf 15100813457) (lf 15100813457)) (node (lf 99740291233317385855918146) (lf 123159664394326) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 15638257863) (lf 936859782294880264) (lf 15638257863) (lf 15638257863))) (node (node (lf 11476787339) (lf 3342663) (lf 990899676335603760) (lf 11476787339)) (node (lf 90673421238059478307602444) (lf 8265123208911926280208) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 102158438020455122562727954) (lf 9298167929425630068808) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1957999) (lf 7453367388276404027404) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 3482023) (lf 111063023042616) (lf 88520417976457)) (node (lf 1499191) (lf 1008926169741606936) (lf 1499191) (lf 1499191)) (node (lf 104576584825607806998102042) (lf 765688908842614796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 7986896951) (lf 8707664924895688933396) (lf 7986896951) (lf 7986896951))) (node (node (lf 6107389979) (lf 11544059948) (lf 1062963874825601098) (lf 6107389979)) (node (lf 1613893) (lf 11543347244) (lf 1613893) (lf 1613893)) (node (lf 1585320401457348640) (lf 13556768842) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 139105067245789) (lf 1044925280483147812) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 11074183301) (lf 3490077) (lf 120957419880486) (lf 11074183301)) (node (lf 1368103) (lf 963849490866044944) (lf 1368103) (lf 1368103)) (node (lf 59929625469003) (lf 900814488574951468) (lf 59929625469003) (lf 59929625469003)) (node (lf 136904835915977) (lf 7453151215494289850380) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 81000834017446539126980612) (lf 3162451) (lf 14093533232) (lf 81000834017446539126980612)) (node (lf 131403384971431) (lf 12482723864) (lf 131403384971431) (lf 131403384971431)) (node (lf 51132995625029) (lf 1008923970718318668) (lf 51132995625029) (lf 51132995625029)) (node (lf 62129722695729) (lf 1062963870664851468) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14161191059) (lf 3391869) (lf 1062958370958917692) (lf 14161191059)) (node (lf 1515577) (lf 119857237147676) (lf 1515577) (lf 1515577)) (node (lf 53332555817037) (lf 1062930883168428052) (lf 53332555817037) (lf 53332555817037)) (node (lf 13872528070710259515496) (lf 9002893894868871446548) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 85837127663781805736280084) (lf 14228676692) (lf 1099008065410072684) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 119858445107246) (lf 1630279) (lf 1630279)) (node (lf 942187) (lf 630578717843881992) (lf 942187) (lf 942187)) (node (lf 1007735) (lf 882795691481989156) (lf 1007735) (lf 1007735)))) (node (node (node (lf 13355901063) (lf 3162411) (lf 7453367404769078444074) (lf 13355901063)) (node (lf 90068884532266470469812234) (lf 116557896908816) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 12322920488879339913230) (lf 8043735273822407524396) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846266603) (lf 8560027917512914272268) (lf 16846266603) (lf 16846266603))) (node (node (lf 774704907479523460) (lf 3178845) (lf 1044932977064640562) (lf 774704907479523460)) (node (lf 3959873587) (lf 954857684640038936) (lf 3959873587) (lf 3959873587)) (node (lf 117112149942421) (lf 9298122896727891165262) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880243) (lf 7453223277486374420500) (lf 16577880243) (lf 16577880243))) (node (node (lf 85771907383428) (lf 548888) (lf 1099008059235991612) (lf 85771907383428)) (node (lf 137451504287914) (lf 8265042150715703230492) (lf 137451504287914) (lf 137451504287914)) (node (lf 51132995575837) (lf 11409285162) (lf 51132995575837) (lf 51132995575837)) (node (lf 1121531563521933496) (lf 115458653700116) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 990879889489035404) (lf 837764099630121004) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 118211393151111) (lf 116560715481146) (lf 118211393151111) (lf 118211393151111)) (node (lf 1990851) (lf 936838891573641224) (lf 1990851) (lf 1990851)) (node (lf 8658067577) (lf 936857585150640164) (lf 8658067577) (lf 8658067577))))) (node (node (node (node (lf 1138823) (lf 3318163) (lf 8560280132286187012132) (lf 1138823)) (node (lf 999887088542466190) (lf 1135014320964337722) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 114912455598217) (lf 16643981388) (lf 114912455598217) (lf 114912455598217)) (node (lf 15906676901) (lf 936849886690082824) (lf 15906676901) (lf 15906676901))) (node (node (lf 109960827576454) (lf 3547567) (lf 107756703416368) (lf 109960827576454)) (node (lf 59927477723179) (lf 963849490866470928) (lf 59927477723179) (lf 59927477723179)) (node (lf 1728595) (lf 954873077803089992) (lf 1728595) (lf 1728595)) (node (lf 110016382146554406048989228) (lf 1044912086343614476) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9346855575561) (lf 3342697) (lf 8707854092572713254962) (lf 9346855575561)) (node (lf 4094107685) (lf 1117002666804314136) (lf 4094107685) (lf 4094107685)) (node (lf 999917328870719638) (lf 666607518017028104) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 9298276040563618513108) (lf 9932505108) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 31337759285257) (lf 837759151358033948) (lf 9003056050843736145988) (lf 31337759285257)) (node (lf 17181376672) (lf 8265123215508996046876) (lf 17181376672) (lf 17181376672)) (node (lf 1135028616763703452) (lf 891820484734795844) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 68727732084845) (lf 93469494558756) (lf 68727732084845) (lf 68727732084845)))) (node (node (node (lf 2483134469) (lf 3440913) (lf 936856485773213734) (lf 2483134469)) (node (lf 352291) (lf 1135024766928781398) (lf 352291) (lf 352291)) (node (lf 99740291233317385788735498) (lf 123159932829786) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16577781959) (lf 1044949471886901256) (lf 16577781959) (lf 16577781959))) (node (node (lf 13624500363) (lf 3195211) (lf 945864778902454320) (lf 13624500363)) (node (lf 130303739076749) (lf 783712100156669976) (lf 130303739076749) (lf 130303739076749)) (node (lf 118211795902611) (lf 954876376337989708) (lf 118211795902611) (lf 118211795902611)) (node (lf 7584210991) (lf 8560172032700990390284) (lf 7584210991) (lf 7584210991))) (node (node (lf 720655664502898824) (lf 3277173) (lf 115461069619256) (lf 720655664502898824)) (node (lf 101717107957927) (lf 136347495825432) (lf 101717107957927) (lf 101717107957927)) (node (lf 138003542139083) (lf 990868890211549196) (lf 138003542139083) (lf 138003542139083)) (node (lf 16712130791) (lf 101165002326036) (lf 16712130791) (lf 16712130791))) (node (node (lf 14698127515) (lf 13087653934) (lf 134153975529546) (lf 14698127515)) (node (lf 97926090784102505085681668) (lf 119858310889516) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 141302345474257) (lf 1704031) (lf 141302345474257) (lf 141302345474257)) (node (lf 141304224653533) (lf 7305712384087305895972) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1105927) (lf 3490079) (lf 882798990016774186) (lf 1105927)) (node (lf 100617059360903) (lf 1134986279256260624) (lf 100617059360903) (lf 100617059360903)) (node (lf 51132458639373) (lf 8265042159511796252716) (lf 51132458639373) (lf 51132458639373)) (node (lf 128108541542600) (lf 9002677717688710758412) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 86321394720907) (lf 3293523) (lf 15570108464) (lf 86321394720907)) (node (lf 130853629149350) (lf 14227767320) (lf 130853629149350) (lf 130853629149350)) (node (lf 64327135158293) (lf 1135026961187029068) (lf 64327135158293) (lf 64327135158293)) (node (lf 13577380161132323209264) (lf 127552744914956) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 14161240211) (lf 3539325) (lf 1703996) (lf 14161240211)) (node (lf 8120639513) (lf 138548935098396) (lf 8120639513) (lf 8120639513)) (node (lf 68725718605909) (lf 122606552743972) (lf 68725718605909) (lf 68725718605909)) (node (lf 13872528070710259417144) (lf 8707754996888236507156) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86322065875085) (lf 15033720928) (lf 129757136912476) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 138550143057966) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1892581) (lf 76974940848136) (lf 1892581) (lf 1892581)) (node (lf 909407) (lf 11006345252) (lf 909407) (lf 909407)))) (node (node (node (lf 13745036271623) (lf 3326251) (lf 120957688315946) (lf 13745036271623)) (node (lf 129204361732267) (lf 136349106503696) (lf 129204361732267) (lf 129204361732267)) (node (lf 131405666967751) (lf 1008900882047959084) (lf 131405666967751) (lf 131405666967751)) (node (lf 16040943787) (lf 91268860657676) (lf 16040943787) (lf 16040943787))) (node (node (lf 3154255887) (lf 3375457) (lf 8707746006181656166450) (lf 3154255887)) (node (lf 133603213631667) (lf 94565516541976) (lf 133603213631667) (lf 133603213631667)) (node (lf 134705007206549) (lf 8043744303011894837332) (lf 134705007206549) (lf 134705007206549)) (node (lf 9224480056519836713138) (lf 8560027921910960783380) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954848892909928580) (lf 100059182293016) (lf 111063828348996) (lf 954848892909928580)) (node (lf 4094124077) (lf 927827290380402716) (lf 4094124077) (lf 4094124077)) (node (lf 105180088500219139439820828) (lf 111057050353712) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 8389615731) (lf 129752305074196) (lf 8389615731) (lf 8389615731))) (node (node (lf 778273) (lf 1008913530458210348) (lf 778273) (lf 778273)) (node (lf 8486430125394151096454) (lf 136351925076026) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315726437) (lf 91268592222216) (lf 7315726437) (lf 7315726437)) (node (lf 8658034785) (lf 111061680865316) (lf 8658034785) (lf 8658034785)))))) (node (node (node (node (node (lf 155653) (lf 17249018081) (lf 13959987236) (lf 155653)) (node (lf 778263) (lf 954870335600754742) (lf 778263) (lf 778263)) (node (lf 40136939708425) (lf 117661166649416) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 74770817613832) (lf 7315693637) (lf 7315693637))) (node (node (lf 40133852209157) (lf 3309873) (lf 11945787440) (lf 40133852209157)) (node (lf 8633913990596238000266) (lf 9150359758868735950864) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125265038) (lf 9298167915131978907694) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941613) (lf 93467883945996) (lf 1941613) (lf 1941613))) (node (node (lf 9731956875) (lf 3514795) (lf 9002920932959310135346) (lf 9731956875)) (node (lf 1089973376418857106) (lf 95665028186136) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1098995421161226388) (lf 8265123247394833252438) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 8389599349) (lf 7748380189865518874644) (lf 8389599349) (lf 8389599349))) (node (node (lf 3691192343) (lf 13086851096) (lf 990906280384888900) (lf 3691192343)) (node (lf 68723570860061) (lf 1116978477548535836) (lf 68723570860061) (lf 68723570860061)) (node (lf 139103053766869) (lf 909824987639660594) (lf 139103053766869) (lf 139103053766869)) (node (lf 8255135803) (lf 9003056024455457079316) (lf 8255135803) (lf 8255135803)))) (node (node (node (lf 1335435) (lf 3383707) (lf 9003074047650059616292) (lf 1335435)) (node (lf 2214797329) (lf 117660831105100) (lf 2214797329) (lf 2214797329)) (node (lf 8560226109437932765320) (lf 136353267253326) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 1062924286098374664) (lf 7449944167) (lf 7449944167))) (node (node (lf 2885902347) (lf 3293509) (lf 127550328635440) (lf 2885902347)) (node (lf 33538393350157) (lf 7896134284241535614992) (lf 33538393350157) (lf 33538393350157)) (node (lf 63227623530515) (lf 1135017065582264392) (lf 63227623530515) (lf 63227623530515)) (node (lf 139104127590573) (lf 8707691942095406694412) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 10035244958226898321416) (lf 3309933) (lf 114361557811256) (lf 10035244958226898321416)) (node (lf 7852204053) (lf 123151745384472) (lf 7852204053) (lf 7852204053)) (node (lf 51133398278219) (lf 9127583752) (lf 51133398278219) (lf 51133398278219)) (node (lf 1135043461982748884) (lf 7231925398996240449556) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 10330428900450345598984) (lf 981891931620196380) (lf 1098992671576195142) (lf 10330428900450345598984)) (node (lf 581699) (lf 1116978477548830748) (lf 581699) (lf 581699)) (node (lf 778319) (lf 990899676537126980) (lf 778319) (lf 778319)) (node (lf 68726792364093) (lf 828752495148138532) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 9463472261) (lf 3424537) (lf 108862791794726) (lf 9463472261)) (node (lf 1466531) (lf 1135043458626453624) (lf 1466531) (lf 1466531)) (node (lf 1053962173398212802) (lf 138553498501216) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 66528037642343) (lf 129751499767816) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 15944059559941) (lf 3391821) (lf 990902974870536240) (lf 15944059559941)) (node (lf 1062944631225090188) (lf 1008892084880637976) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 133605092909203) (lf 963886874261880908) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040911023) (lf 111060070252556) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 3424633) (lf 909834881834975292) (lf 1204243)) (node (lf 135802102669463) (lf 100066027552796) (lf 135802102669463) (lf 135802102669463)) (node (lf 9224371956933029675210) (lf 828743701672427540) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16577781975) (lf 1062930883168141332) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698373275) (lf 13422362691) (lf 15570960488) (lf 14698373275)) (node (lf 125907571875973) (lf 100067235512366) (lf 125907571875973) (lf 125907571875973)) (node (lf 9445746397716005126304) (lf 1062964968028889170) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 1153060609606910172) (lf 8560090981101837107236) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 9597689991) (lf 3309861) (lf 1062942977795948586) (lf 9597689991)) (node (lf 1035923583015338118) (lf 94567664025616) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12249124504285601153036) (lf 1008900880974053420) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 8255283307) (lf 738667308729532428) (lf 8255283307) (lf 8255283307))) (node (node (lf 95118293082253) (lf 3408215) (lf 1062977062656868400) (lf 95118293082253)) (node (lf 62125695688749) (lf 16643981336) (lf 62125695688749) (lf 62125695688749)) (node (lf 12544308438262509879316) (lf 1135043453861691468) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852679219) (lf 6272631656766815633428) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946361877) (lf 13087408144) (lf 14764703804) (lf 1946361877)) (node (lf 94905178124558541550665770) (lf 8264961085922410414108) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555767885) (lf 11006631972) (lf 53332555767885) (lf 53332555767885)) (node (lf 141303956283625) (lf 8707773011286746021908) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 121506840682637) (lf 1597552) (lf 121506840682637) (lf 121506840682637)) (node (lf 118211393167559) (lf 123157516910646) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925351) (lf 666607515668217864) (lf 1925351) (lf 1925351)) (node (lf 2105567) (lf 7453367401470543560740) (lf 2105567) (lf 2105567))))) (node (node (node (node (lf 155655) (lf 3187075) (lf 1098992669294493732) (lf 155655)) (node (lf 1319067) (lf 1135014320695902262) (lf 1319067) (lf 1319067)) (node (lf 114912455614661) (lf 138551887888456) (lf 114912455614661) (lf 114912455614661)) (node (lf 6778560549) (lf 1044909887320358920) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740205143286557491204) (lf 3506487) (lf 891813885987192880) (lf 9740205143286557491204)) (node (lf 33538393350187) (lf 7379535378184181071888) (lf 33538393350187) (lf 33538393350187)) (node (lf 123709085573265) (lf 1116992771199991862) (lf 123709085573265) (lf 123709085573265)) (node (lf 68727060930637) (lf 76969840869388) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11745222795) (lf 3228003) (lf 115460666966066) (lf 11745222795)) (node (lf 7852204083) (lf 100063074762776) (lf 7852204083) (lf 7852204083)) (node (lf 12618104422856248672278) (lf 9298167937122211463254) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 139104933028083) (lf 801722100888240148) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838921751) (lf 119859854393368) (lf 115461874925636) (lf 5838921751)) (node (lf 68723570745373) (lf 8043735265026314502172) (lf 68723570745373) (lf 68723570745373)) (node (lf 123709890928797) (lf 12348809272) (lf 123709890928797) (lf 123709890928797)) (node (lf 16980598971) (lf 936839992964333604) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7158066364012550996100) (lf 3293449) (lf 1062940778772693030) (lf 7158066364012550996100)) (node (lf 1319069) (lf 13087146060) (lf 1319069) (lf 1319069)) (node (lf 1663051) (lf 14227996756) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 107761266884616) (lf 6912794663) (lf 6912794663))) (node (node (lf 10403029131) (lf 3227975) (lf 909834881834975280) (lf 10403029131)) (node (lf 59927477723173) (lf 8265105194513416765456) (lf 59927477723173) (lf 59927477723173)) (node (lf 102158438020456222141603906) (lf 8043744296414825070664) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 138554371817644) (lf 1044912086343712780) (lf 138554371817644) (lf 138554371817644))) (node (node (lf 79724190736521) (lf 3408241) (lf 936856486981173304) (lf 79724190736521)) (node (lf 7852040213) (lf 1008919572671741976) (lf 7852040213) (lf 7852040213)) (node (lf 104575551798932480008470554) (lf 666609717040283660) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8121147479) (lf 97866467393556) (lf 8121147479) (lf 8121147479))) (node (node (lf 3959660571) (lf 1116999920441557020) (lf 134153707094086) (lf 3959660571)) (node (lf 1630403) (lf 100067101294636) (lf 1630403) (lf 1630403)) (node (lf 1827023) (lf 13288333382) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672121417788) (lf 909817289648767012) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 10000375941) (lf 3391773) (lf 990906278371622950) (lf 10000375941)) (node (lf 125355869642914) (lf 819734300642705424) (lf 125355869642914) (lf 125355869642914)) (node (lf 51132458688581) (lf 7600878308063751618604) (lf 51132458688581) (lf 51132458688581)) (node (lf 13282160193960349040712) (lf 666609713886167052) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 42334217805837) (lf 3457359) (lf 127557308317744) (lf 42334217805837)) (node (lf 91277957943850287122169870) (lf 11543085080) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8929206032956583854226) (lf 1117009263874179148) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 62129856946225) (lf 13959790604) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10134659219) (lf 3187075) (lf 1044942872669356092) (lf 10134659219)) (node (lf 1107986675685277846) (lf 113260167282716) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 9224371956382669815962) (lf 945837291984273428) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 66528440393833) (lf 107762072190996) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 51131384569869) (lf 622659) (lf 1098999269317050460) (lf 51131384569869)) (node (lf 1026930679425286276) (lf 113261375242286) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 942181) (lf 16375513183) (lf 942181) (lf 942181)) (node (lf 1056887) (lf 101166076067876) (lf 1056887) (lf 1056887)))) (node (node (node (lf 11208351879) (lf 3227943) (lf 11408998442) (lf 11208351879)) (node (lf 32438747504683) (lf 109960827043856) (lf 32438747504683) (lf 32438747504683)) (node (lf 43435743043599) (lf 7822347323339725979692) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255266859) (lf 936838891842076684) (lf 8255266859) (lf 8255266859))) (node (node (lf 774698310208405636) (lf 3359067) (lf 114361155158066) (lf 774698310208405636)) (node (lf 1369155862660497452) (lf 900814488306286616) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 134705007206611) (lf 9150539936938691559502) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443662547) (lf 738671706776043540) (lf 16443662547) (lf 16443662547))) (node (node (lf 83418980732527781374738436) (lf 107212852920344) (lf 1062970465587003452) (lf 83418980732527781374738436)) (node (lf 102816351084699) (lf 7600959364060951412764) (lf 102816351084699) (lf 102816351084699)) (node (lf 53332555702301) (lf 882798991828877354) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153058410315284712) (lf 1044949472692207636) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 990879889489084564) (lf 16912769148) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118210990497927) (lf 109963645616186) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990891) (lf 738665108900970504) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 8560172045895129923620) (lf 1958111) (lf 1958111))))) (node (node (node (node (lf 1204357) (lf 3260675) (lf 127554355527716) (lf 1204357)) (node (lf 1269911) (lf 963877535123947578) (lf 1269911) (lf 1269911)) (node (lf 114912455614601) (lf 14630469708) (lf 114912455614601) (lf 114912455614601)) (node (lf 15638241445) (lf 97865662087176) (lf 15638241445) (lf 15638241445))) (node (node (lf 900799099506311300) (lf 3506491) (lf 1044936275599491120) (lf 900799099506311300)) (node (lf 24741897609229) (lf 8265042144118633463824) (lf 24741897609229) (lf 24741897609229)) (node (lf 123159329751184) (lf 8265069188806141919290) (lf 123159329751184) (lf 123159329751184)) (node (lf 68726792233005) (lf 114358604922892) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892968591) (lf 3211625) (lf 129754318340146) (lf 13892968591)) (node (lf 3422855189) (lf 109956263641112) (lf 3422855189) (lf 3422855189)) (node (lf 118211661586583) (lf 1135030259722092640) (lf 118211661586583) (lf 118211661586583)) (node (lf 139104933028053) (lf 891794094777827348) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 14429642887) (lf 13087506460) (lf 134153572876356) (lf 14429642887)) (node (lf 17248493729) (lf 8265105201110486532124) (lf 17248493729) (lf 17248493729)) (node (lf 1008927827197329564) (lf 13959422012) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 16846250171) (lf 7305676355290286866468) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 2483101701) (lf 3293453) (lf 882796790993616934) (lf 2483101701)) (node (lf 1843361) (lf 963886881576763476) (lf 1843361) (lf 1843361)) (node (lf 99739700883462732043010058) (lf 14362214486) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15638257831) (lf 111059801817096) (lf 15638257831) (lf 15638257831))) (node (node (lf 13624270987) (lf 3457353) (lf 1044942872669356080) (lf 13624270987)) (node (lf 95119232770189) (lf 1008885488885170192) (lf 95119232770189) (lf 95119232770189)) (node (lf 102158438020456222074355730) (lf 1117002666804641864) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7584211051) (lf 936856484028383244) (lf 7584211051) (lf 7584211051))) (node (node (lf 114908697043081) (lf 3506545) (lf 13960151096) (lf 114908697043081)) (node (lf 93694038668630720082395158) (lf 119854284357656) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 121510733439179) (lf 882782499154460684) (lf 121510733439179) (lf 121510733439179)) (node (lf 7986798647) (lf 9002812830075578630164) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537361555) (lf 11543273516) (lf 120959835799626) (lf 10537361555)) (node (lf 46734412161093) (lf 113261241024556) (lf 46734412161093) (lf 46734412161093)) (node (lf 12987084341976450695200) (lf 990902975072010314) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067180253) (lf 1062939679261065252) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 13221666949) (lf 3522845) (lf 129753513033766) (lf 13221666949)) (node (lf 10846928735012479320070) (lf 981863889643962384) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 51132458688525) (lf 7600959372857044434988) (lf 51132458688525) (lf 51132458688525)) (node (lf 136904835899593) (lf 936830095748923404) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 81000834017453136398098442) (lf 3195219) (lf 1062964968028782640) (lf 81000834017453136398098442)) (node (lf 131403384971407) (lf 13422362648) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995624981) (lf 1135024762163740748) (lf 51132995624981) (lf 51132995624981)) (node (lf 13577380161132323242088) (lf 1098992667683880972) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 12013723795) (lf 3416479) (lf 13556596796) (lf 12013723795)) (node (lf 3825655833) (lf 123155772080156) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057755) (lf 1098959680724262932) (lf 68725987057755) (lf 68725987057755)) (node (lf 113643749955258445950943288) (lf 7453376399873705295892) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 85837127663781805736280076) (lf 14362632278) (lf 129756465823826) (lf 85837127663781805736280076)) (node (lf 47834058006599) (lf 123156980039726) (lf 47834058006599) (lf 47834058006599)) (node (lf 942147) (lf 630578718649188360) (lf 942147) (lf 942147)) (node (lf 1007727) (lf 891802890870947876) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13356032135) (lf 3195179) (lf 8707746001783609655338) (lf 13356032135)) (node (lf 90068884532267569981440010) (lf 117657408552976) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 114912858300615) (lf 954857686519414828) (lf 114912858300615) (lf 114912858300615)) (node (lf 15906726091) (lf 8707601870102859120652) (lf 15906726091) (lf 15906726091))) (node (node (lf 1171471) (lf 3244381) (lf 1062947375842558002) (lf 1171471)) (node (lf 7718002739) (lf 963864884028997656) (lf 7718002739) (lf 7718002739)) (node (lf 134704470319253) (lf 8265123242996786741326) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846315731) (lf 936838892378947604) (lf 16846315731) (lf 16846315731))) (node (node (lf 954848892909928580) (lf 1597464) (lf 936857587298123844) (lf 954848892909928580)) (node (lf 137451504287898) (lf 900805694897848348) (lf 137451504287898) (lf 137451504287898)) (node (lf 68725718556701) (lf 6375833648) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153058410315186360) (lf 9002956945263654748180) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 270363) (lf 107213927055404) (lf 270363) (lf 270363)) (node (lf 127007486173319) (lf 117660227125306) (lf 127007486173319) (lf 127007486173319)) (node (lf 1990819) (lf 90169080578056) (lf 1990819) (lf 1990819)) (node (lf 8658067569) (lf 108862657576996) (lf 8658067569) (lf 8658067569))))) (node (node (node (node (lf 1204359) (lf 3326211) (lf 8707854084876131860516) (lf 1204359)) (node (lf 1318945) (lf 954873077803057187) (lf 1318945) (lf 1318945)) (node (lf 128106595131529) (lf 16912449612) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443547845) (lf 101164197019656) (lf 16443547845) (lf 16443547845))) (node (node (lf 109960827576452) (lf 3178821) (lf 108856349261872) (lf 109960827576452)) (node (lf 59926403964941) (lf 981863889644388368) (lf 59926403964941) (lf 59926403964941)) (node (lf 50033618231379) (lf 963880277192048712) (lf 50033618231379) (lf 50033618231379)) (node (lf 110016824881924623630434348) (lf 1062926485121531916) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 26939175854093) (lf 3178861) (lf 9003001997752602951730) (lf 26939175854093)) (node (lf 4094107669) (lf 1135017065582231576) (lf 4094107669) (lf 4094107669)) (node (lf 1108007568553951382) (lf 74773166424072) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1135043461982863588) (lf 990873288056373268) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 84626873552489231146975240) (lf 878304192388087836) (lf 111063962566726) (lf 84626873552489231146975240)) (node (lf 2097312) (lf 9298140883638609985564) (lf 2097312) (lf 2097312)) (node (lf 1135030266232471708) (lf 909834883244310596) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 70926889558125) (lf 8117333094534983532580) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 4630618117) (lf 3457297) (lf 7748515307749944885286) (lf 4630618117)) (node (lf 417827) (lf 1008926176385433690) (lf 417827) (lf 417827)) (node (lf 129207314800843) (lf 14630649946) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577781927) (lf 1062963870396416008) (lf 16577781927) (lf 16577781927))) (node (node (lf 7453250302387237781643) (lf 3244363) (lf 13288128560) (lf 7453250302387237781643)) (node (lf 95119165653132) (lf 819740897712504856) (lf 95119165653132) (lf 95119165653132)) (node (lf 133605361361107) (lf 963883575726948428) (lf 133605361361107) (lf 133605361361107)) (node (lf 7449731119) (lf 8707745985290935238668) (lf 7449731119) (lf 7449731119))) (node (node (lf 7674566190327676371080) (lf 3309941) (lf 120958627840056) (lf 7674566190327676371080)) (node (lf 101717107957911) (lf 138546787516440) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733373595) (lf 1062926485121916940) (lf 121510733373595) (lf 121510733373595)) (node (lf 16712130775) (lf 9002839851673342902292) (lf 16712130775) (lf 16712130775))) (node (node (lf 12550627475) (lf 12215148598) (lf 8707854105766852788298) (lf 12550627475)) (node (lf 97926681079912863791333380) (lf 123156845821996) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709890896033) (lf 129756331606111) (lf 123709890896033) (lf 123709890896033)) (node (lf 139104664527069) (lf 7453286336677250744356) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 1543577607) (lf 3522847) (lf 891806189405732906) (lf 1543577607)) (node (lf 127005875364007) (lf 85771570872336) (lf 127005875364007) (lf 127005875364007)) (node (lf 59928551661581) (lf 900814490990870572) (lf 59928551661581) (lf 59928551661581)) (node (lf 136355080093896) (lf 6272631652368769122316) (lf 136355080093896) (lf 136355080093896))) (node (node (lf 95117487743115) (lf 3342675) (lf 15838576688) (lf 95117487743115)) (node (lf 130853629149326) (lf 14362001432) (lf 130853629149326) (lf 130853629149326)) (node (lf 64327672045637) (lf 123152819290188) (lf 64327672045637) (lf 64327672045637)) (node (lf 13577380161132188991536) (lf 129751768203276) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 14161436819) (lf 3359103) (lf 120960238452796) (lf 14161436819)) (node (lf 16711622839) (lf 7379472334386467536924) (lf 16711622839) (lf 16711622839)) (node (lf 51133398294557) (lf 882795693293994020) (lf 51133398294557) (lf 51133398294557)) (node (lf 13872528070710125199416) (lf 9002902902068126203924) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 121506572230805) (lf 15033983072) (lf 134155183489116) (lf 121506572230805)) (node (lf 98530627489893313900199942) (lf 109963377180726) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1925349) (lf 8707493781512778776584) (lf 1925349) (lf 1925349)) (node (lf 115457138689183988937637950) (lf 990882084149493796) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 40133315338247) (lf 3457325) (lf 129753781469226) (lf 40133315338247)) (node (lf 102815948431499) (lf 138548129792016) (lf 102815948431499) (lf 102815948431499)) (node (lf 114912858267791) (lf 9298167914032467279916) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846250187) (lf 8707610877302113878028) (lf 16846250187) (lf 16846250187))) (node (node (lf 5301739535) (lf 3408225) (lf 9002893911361545863218) (lf 5301739535)) (node (lf 133603213598867) (lf 1116987273641295896) (lf 133603213598867) (lf 133603213598867)) (node (lf 134704470204565) (lf 8265105231896812109908) (lf 134704470204565) (lf 134704470204565)) (node (lf 2007157) (lf 8707601874500905631764) (lf 2007157) (lf 2007157))) (node (node (lf 116558702747780) (lf 100060054863896) (lf 8117477227315245695044) (lf 116558702747780)) (node (lf 4094124061) (lf 954848888547278876) (lf 4094124061) (lf 4094124061)) (node (lf 105181121531399715726983196) (lf 115455096930352) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8389615707) (lf 134150351650836) (lf 8389615707) (lf 8389615707))) (node (node (lf 221207) (lf 94568939651116) (lf 221207) (lf 221207)) (node (lf 8486466154191170060422) (lf 138550948364346) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 7852597349) (lf 765686707470549000) (lf 7852597349) (lf 7852597349)) (node (lf 8657969249) (lf 8117477209723059650596) (lf 8657969249) (lf 8657969249)))))) (node (node (node (node (node (lf 286725) (lf 2105593) (lf 990906278237405220) (lf 286725)) (node (lf 516111) (lf 963877534855512118) (lf 516111) (lf 516111)) (node (lf 57729259986953) (lf 123158724870216) (lf 57729259986953) (lf 57729259986953)) (node (lf 7315693605) (lf 909801896485978120) (lf 7315693605) (lf 7315693605))) (node (node (lf 40133852274697) (lf 3424565) (lf 1098976173398310960) (lf 40133852274697)) (node (lf 8633913991695749628042) (lf 9297933711458680799248) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092016033906830) (lf 954863182198439990) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722712141) (lf 8707628891700623392780) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 9731956871) (lf 3539297) (lf 13960101938) (lf 9731956871)) (node (lf 8929061901273685835922) (lf 1116988373152940056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002017000365523092) (lf 981902374027870294) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131093) (lf 91269397528596) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838675991) (lf 113262784528408) (lf 1044949475913433156) (lf 5838675991)) (node (lf 4094009373) (lf 1134992876326453276) (lf 4094009373) (lf 4094009373)) (node (lf 121510733455517) (lf 11946156082) (lf 121510733455517) (lf 121510733455517)) (node (lf 16980599027) (lf 9003074038853966594068) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1597579) (lf 3178761) (lf 8707628905994274553894) (lf 1597579)) (node (lf 6509830169) (lf 119859854393420) (lf 6509830169) (lf 6509830169)) (node (lf 1044945627757707400) (lf 138552290541646) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 7986815079) (lf 1098953083654209544) (lf 7986815079) (lf 7986815079))) (node (node (lf 5033385995) (lf 3342661) (lf 129749620326448) (lf 5033385995)) (node (lf 59927477755949) (lf 954842293356625936) (lf 59927477755949) (lf 59927477755949)) (node (lf 63228026216531) (lf 7896134315027861192776) (lf 63228026216531) (lf 63228026216531)) (node (lf 138554371817700) (lf 882782497342455820) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 10035244966473436872716) (lf 3342701) (lf 12348522552) (lf 10035244966473436872716)) (node (lf 4093943829) (lf 7516815384) (lf 4093943829) (lf 4093943829)) (node (lf 67626206978123) (lf 990866691188293640) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023543) (lf 7305712375291212873748) (lf 2023543) (lf 2023543))) (node (node (lf 10330428900450345582600) (lf 1008892084880695324) (lf 120959567364166) (lf 10330428900450345582600)) (node (lf 614467) (lf 1134992876326748188) (lf 614467) (lf 614467)) (node (lf 1843423) (lf 1044942872669577284) (lf 1843423) (lf 1843423)) (node (lf 114852675792889672658419804) (lf 90163980402724) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 10000343173) (lf 3490073) (lf 936859784308146214) (lf 10000343173)) (node (lf 1351717) (lf 702640708586242064) (lf 1351717) (lf 1351717)) (node (lf 981897982089117834) (lf 16643981424) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 62129454243913) (lf 134149546344456) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 24740957921293) (lf 3457357) (lf 1062960569982206000) (lf 24740957921293)) (node (lf 129753983254668) (lf 85769423388696) (lf 129753983254668) (lf 129753983254668)) (node (lf 8929206034056162730178) (lf 981901273039798348) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16040714415) (lf 8117477196528920117260) (lf 16040714415) (lf 16040714415))) (node (node (lf 1812111379) (lf 3449251) (lf 114362363183164) (lf 1812111379)) (node (lf 135801968418983) (lf 102265050841116) (lf 135801968418983) (lf 135801968418983)) (node (lf 8191345281055680184474) (lf 882786897200971796) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16577781943) (lf 1098959680723976212) (lf 16577781943) (lf 16577781943))) (node (node (lf 1286173) (lf 13423370312) (lf 15839395948) (lf 1286173)) (node (lf 125908377182341) (lf 102266258800686) (lf 125908377182341) (lf 125908377182341)) (node (lf 1153045214564843680) (lf 14764728412) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1139548161054703836) (lf 8707664933691781955620) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10134560903) (lf 3326245) (lf 101166478721066) (lf 10134560903)) (node (lf 1035927981061849222) (lf 95667175669776) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12249124504285601103884) (lf 94565516804140) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7315742795) (lf 7231862344203410636812) (lf 7315742795) (lf 7315742795))) (node (node (lf 95118293049477) (lf 3424599) (lf 1099005860212703280) (lf 95118293049477)) (node (lf 62125695688721) (lf 16912449560) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544308434414017740820) (lf 7896161339924160348238) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 7718199347) (lf 738671705970737172) (lf 7718199347) (lf 7718199347))) (node (node (lf 46731190542357) (lf 774708755769425936) (lf 15570108476) (lf 46731190542357)) (node (lf 94905178124558541550665754) (lf 819740901605031964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057749) (lf 990882084351082532) (lf 68725987057749) (lf 68725987057749)) (node (lf 141303956283577) (lf 9002920916466635718676) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 121506572181645) (lf 16644333688) (lf 121506572181645) (lf 121506572181645)) (node (lf 127007486189767) (lf 12214730806) (lf 127007486189767) (lf 127007486189767)) (node (lf 1990887) (lf 81372987424776) (lf 1990887) (lf 1990887)) (node (lf 2056439) (lf 936856485638996004) (lf 2056439) (lf 2056439))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195139) (lf 115459727441956) (lf 77978150488493595035746308)) (node (lf 1319063) (lf 107214866579514) (lf 1319063) (lf 1319063)) (node (lf 128106595147973) (lf 13825065036) (lf 128106595147973) (lf 128106595147973)) (node (lf 15906709733) (lf 1062924286098276360) (lf 15906709733) (lf 15906709733))) (node (node (lf 110510650499207) (lf 3522871) (lf 909828284765110320) (lf 110510650499207)) (node (lf 26941055131661) (lf 900799095412162576) (lf 26941055131661) (lf 26941055131661)) (node (lf 123709085524113) (lf 9298059835337991585850) (lf 123709085524113) (lf 123709085524113)) (node (lf 68727060930605) (lf 882782497342357516) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 13892706443) (lf 3309923) (lf 9002956961756329164850) (lf 13892706443)) (node (lf 4094058533) (lf 1135007169977434136) (lf 4094058533) (lf 4094058533)) (node (lf 12618104422856248573974) (lf 1008926170815397978) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905641320661) (lf 828743699055116308) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282159251) (lf 123158389325848) (lf 120959433146436) (lf 12282159251)) (node (lf 516155) (lf 8265096193911231774748) (lf 516155) (lf 516155)) (node (lf 139103322218653) (lf 14966784056) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846315739) (lf 8707610890496253411364) (lf 16846315739) (lf 16846315739)))) (node (node (node (lf 1089541) (lf 3326217) (lf 1098969576328527910) (lf 1089541)) (node (lf 15100813469) (lf 138551552344140) (lf 15100813469) (lf 15100813469)) (node (lf 50033081294923) (lf 136353669906516) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040927463) (lf 936857583271591944) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476770955) (lf 3260743) (lf 114362363183152) (lf 11476770955)) (node (lf 59926403915789) (lf 963849492611383312) (lf 59926403915789) (lf 59926403915789)) (node (lf 102157552558725185994768402) (lf 8265105225299742343240) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135037413930598572) (lf 1062926485121630220) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 114908697059469) (lf 3441009) (lf 107764488110136) (lf 114908697059469)) (node (lf 11363716799950966112276) (lf 117655261069336) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 104576584825608357357961242) (lf 738667311078342668) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8121147447) (lf 8117369114535909539860) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107144219) (lf 1135014318951071772) (lf 13960298570) (lf 6107144219)) (node (lf 1663171) (lf 102266124582956) (lf 1663171) (lf 1663171)) (node (lf 1843297) (lf 1062958370959122502) (lf 1843297) (lf 1843297)) (node (lf 114852675792886373586534460) (lf 114360215535652) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 11074117765) (lf 3440925) (lf 1062963872409681958) (lf 11074117765)) (node (lf 125355399856260) (lf 837748699420622864) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551710789) (lf 819749697698054188) (lf 59928551710789) (lf 59928551710789)) (node (lf 13282196222757368004680) (lf 666609714691473420) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 80999653353768227677749252) (lf 3490127) (lf 129756331606064) (lf 80999653353768227677749252)) (node (lf 91277957943850287122137102) (lf 11677319192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8929206034056095482002) (lf 1135023662652096588) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 62129856913457) (lf 990906276626792460) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 3219847) (lf 1062957271447273532) (lf 10403094675)) (node (lf 1107986675685179542) (lf 116558702215196) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 1810525) (lf 9932890132) (lf 1810525) (lf 1810525)) (node (lf 70926621122665) (lf 8117450179329202356244) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 85835946946058649289785356) (lf 1597516) (lf 1062977069367787624) (lf 85835946946058649289785356)) (node (lf 8412670170696942895236) (lf 116559910174766) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 876647) (lf 1062970465587028060) (lf 876647) (lf 876647)) (node (lf 1056879) (lf 8707691955289546227748) (lf 1056879) (lf 1056879)))) (node (node (node (lf 13355835527) (lf 3309863) (lf 1044928579018129450) (lf 13355835527)) (node (lf 90067113590792198824411146) (lf 9664299024) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12322848423038629232654) (lf 7896134299634698403884) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7181262891) (lf 90169349013516) (lf 7181262891) (lf 7181262891))) (node (node (lf 774704907479523466) (lf 3391835) (lf 11945869362) (lf 774704907479523466)) (node (lf 11216124826914795126800) (lf 94563100622872) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 121510330785941) (lf 8043744299713359953998) (lf 121510330785941) (lf 121510330785941)) (node (lf 16443662515) (lf 7231862348601457147924) (lf 16443662515) (lf 16443662515))) (node (node (lf 117108525670547) (lf 286744) (lf 1098999263142838332) (lf 117108525670547)) (node (lf 138001260109995) (lf 7896107269240841109532) (lf 138001260109995) (lf 138001260109995)) (node (lf 68725987057693) (lf 909820589593149482) (lf 68725987057693) (lf 68725987057693)) (node (lf 9445854497302812360888) (lf 1062963871201722388) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 990879889489084556) (lf 16912449603) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 127007083520135) (lf 12482871354) (lf 127007083520135) (lf 127007083520135)) (node (lf 1925315) (lf 6567779555349635563528) (lf 1925315) (lf 1925315)) (node (lf 1153058960071049438) (lf 8707745998485074772004) (lf 1153058960071049438) (lf 1153058960071049438))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 129753378816036) (lf 1335429)) (node (lf 1269903) (lf 981891933633462330) (lf 1269903) (lf 1269903)) (node (lf 128106595147913) (lf 15033172044) (lf 128106595147913) (lf 128106595147913)) (node (lf 16443613413) (lf 8707664918298619166728) (lf 16443613413) (lf 16443613413))) (node (node (lf 900799099506311300) (lf 3522875) (lf 1062950674377408560) (lf 900799099506311300)) (node (lf 59926403964965) (lf 900799097828081680) (lf 59926403964965) (lf 59926403964965)) (node (lf 1008921229322158224) (lf 9298167921729048674362) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 110016824881924623630630988) (lf 9395634188) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7600842263877932630150) (lf 3228009) (lf 134152364916786) (lf 7600842263877932630150)) (node (lf 7852154917) (lf 927851479636181016) (lf 7852154917) (lf 7852154917)) (node (lf 135804116066455) (lf 9298276029010826690656) (lf 135804116066455) (lf 135804116066455)) (node (lf 136905641205973) (lf 909808493555744788) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 14429905047) (lf 774708756574732316) (lf 8707854102468317904964) (lf 14429905047)) (node (lf 1507488) (lf 963856089681149980) (lf 1507488) (lf 1507488)) (node (lf 9298167940976811344028) (lf 778300) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16846119099) (lf 7453250307880231714852) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 4630585349) (lf 3326221) (lf 11140562982) (lf 4630585349)) (node (lf 303139) (lf 1117009268907638868) (lf 303139) (lf 303139)) (node (lf 99740291179273090748661770) (lf 136353804124246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911047) (lf 13959757832) (lf 16040911047) (lf 16040911047))) (node (node (lf 11476885643) (lf 3490121) (lf 1062957271447273520) (lf 11476885643)) (node (lf 130303739125925) (lf 1116971880479064080) (lf 130303739125925) (lf 130303739125925)) (node (lf 120410953392339) (lf 1135017065582559304) (lf 120410953392339) (lf 120410953392339)) (node (lf 7584211047) (lf 107761535320076) (lf 7584211047) (lf 7584211047))) (node (node (lf 114909770817677) (lf 3539313) (lf 1044949475108126776) (lf 114909770817677)) (node (lf 93696104730989123407855638) (lf 1117012562409111576) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003542139091) (lf 114358605045772) (lf 138003542139091) (lf 138003542139091)) (node (lf 7986667575) (lf 828743699323617300) (lf 7986667575) (lf 7986667575))) (node (node (lf 10537361547) (lf 13087637548) (lf 127556905664586) (lf 10537361547)) (node (lf 46734412128261) (lf 116559775957036) (lf 46734412128261) (lf 46734412128261)) (node (lf 12987084341976450695200) (lf 1062960569982378058) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141304224719085) (lf 1098968476816900132) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 13221798021) (lf 3359007) (lf 134151559610406) (lf 13221798021)) (node (lf 10847144907794593103878) (lf 79172353589264) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 59928551710733) (lf 7822320301741961707564) (lf 59928551710733) (lf 59928551710733)) (node (lf 1117020816129425608) (lf 81373255860236) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 81000834017453136196747268) (lf 3227987) (lf 1098993765584617520) (lf 81000834017453136196747268)) (node (lf 131403384938639) (lf 622616) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158341) (lf 1008926169741606988) (lf 64327135158341) (lf 64327135158341)) (node (lf 13577312605488510992432) (lf 115458116829196) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 14161207443) (lf 3441021) (lf 990902974870536252) (lf 14161207443)) (node (lf 8120639543) (lf 10469900316) (lf 8120639543) (lf 8120639543)) (node (lf 53332555816989) (lf 765702102982148132) (lf 53332555816989) (lf 53332555816989)) (node (lf 13872528070710259515448) (lf 936857584076898324) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 85837127663780156267462668) (lf 14362894422) (lf 134154512400466) (lf 85837127663780156267462668)) (node (lf 56630151028807) (lf 11677859886) (lf 56630151028807) (lf 56630151028807)) (node (lf 942115) (lf 7231754255613330292744) (lf 942115) (lf 942115)) (node (lf 1007711) (lf 909817289648865316) (lf 1007711) (lf 1007711)))) (node (node (node (lf 7305658333200028598407) (lf 3244331) (lf 13960036394) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 123154966773776) (lf 102816082665643) (lf 102816082665643)) (node (lf 131405666967755) (lf 8265105209906579554348) (lf 131405666967755) (lf 131405666967755)) (node (lf 15906726059) (lf 9002749775282748817420) (lf 15906726059) (lf 15906726059))) (node (node (lf 1140973579) (lf 3277149) (lf 1098976173398392882) (lf 1140973579)) (node (lf 63225878437907) (lf 981879282806915096) (lf 63225878437907) (lf 63225878437907)) (node (lf 134705007206597) (lf 9150593980134220103758) (lf 134705007206597) (lf 134705007206597)) (node (lf 16846315699) (lf 7748371182666264117268) (lf 16846315699) (lf 16846315699))) (node (node (lf 116558702747794) (lf 94560953065496) (lf 108864805060676) (lf 116558702747794)) (node (lf 137451504222362) (lf 9150485866255372320796) (lf 137451504222362) (lf 137451504222362)) (node (lf 68725718491165) (lf 107758515421232) (lf 68725718491165) (lf 68725718491165)) (node (lf 1153058410180968632) (lf 120956211920916) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 270359) (lf 981891932693938220) (lf 270359) (lf 270359)) (node (lf 8486466157489772093634) (lf 123157785346106) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 8929278100447367282850) (lf 8707601867903835865096) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658067553) (lf 9002902910864219226148) (lf 8658067553) (lf 8658067553))))) (node (node (node (node (lf 1335431) (lf 3350935) (lf 9003001990056021557284) (lf 1335431)) (node (lf 2214830105) (lf 1008916278633300040) (lf 2214830105) (lf 2214830105)) (node (lf 128107132035209) (lf 119860592590926) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547813) (lf 882780298319200264) (lf 16443547813) (lf 16443547813))) (node (node (lf 1138699) (lf 3195205) (lf 111055640952880) (lf 1138699)) (node (lf 33538393350181) (lf 1008885487811264528) (lf 33538393350181) (lf 33538393350181)) (node (lf 47834460741651) (lf 981894675969966152) (lf 47834460741651) (lf 47834460741651)) (node (lf 110016824868412175078228012) (lf 1098955282677366796) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 26939175854089) (lf 3195245) (lf 9003056040948131495986) (lf 26939175854089)) (node (lf 7852236857) (lf 116553870311448) (lf 7852236857) (lf 7852236857)) (node (lf 1108007568553853078) (lf 882780300131205128) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1135043461982863572) (lf 1044916484390125588) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 10330320810210796666888) (lf 107212853313564) (lf 13960265798) (lf 10330320810210796666888)) (node (lf 17181376672) (lf 1008892085954936860) (lf 17181376672) (lf 17181376672)) (node (lf 794719) (lf 114362363404356) (lf 794719) (lf 794719)) (node (lf 68727329366109) (lf 8707628904894762926116) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 2483200005) (lf 3522833) (lf 107763280150566) (lf 2483200005)) (node (lf 1351843) (lf 119859854573658) (lf 1351843) (lf 1351843)) (node (lf 120410416439435) (lf 138553095848026) (lf 120410416439435) (lf 120410416439435)) (node (lf 15503777959) (lf 1098992667415445512) (lf 15503777959) (lf 15503777959))) (node (node (lf 1155085) (lf 3260747) (lf 1098987168514752560) (lf 1155085)) (node (lf 129753983303844) (lf 900805692213133336) (lf 129753983303844) (lf 129753983303844)) (node (lf 120410819158163) (lf 981897974504865868) (lf 120410819158163) (lf 120410819158163)) (node (lf 16040943823) (lf 936857583540027404) (lf 16040943823) (lf 16040943823))) (node (node (lf 936836693155233932) (lf 3252619) (lf 127555697705016) (lf 936836693155233932)) (node (lf 135802102669491) (lf 1135043453861691416) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139035) (lf 738671709124853780) (lf 138003542139035) (lf 138003542139035)) (node (lf 16712130743) (lf 114359141892116) (lf 16712130743) (lf 16712130743))) (node (node (lf 14698111123) (lf 13087719478) (lf 14094565458) (lf 14698111123)) (node (lf 97926681115941660810297348) (lf 11543642156) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1153045214564942032) (lf 14093639762) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 9445872513900345131228) (lf 936846590034198564) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2617319431) (lf 3178789) (lf 114360618188842) (lf 2617319431)) (node (lf 127005875298439) (lf 7379400270195359711248) (lf 127005875298439) (lf 127005875298439)) (node (lf 59929625468941) (lf 9298059827641410191404) (lf 59929625468941) (lf 59929625468941)) (node (lf 136355080077512) (lf 738667307924226060) (lf 136355080077512) (lf 136355080077512))) (node (node (lf 95118293049483) (lf 3391829) (lf 16375513136) (lf 95118293049483)) (node (lf 130853629116558) (lf 14630469656) (lf 130853629116558) (lf 130853629116558)) (node (lf 51132995510293) (lf 1117015860944044108) (lf 51132995510293) (lf 51132995510293)) (node (lf 1990771) (lf 134149814779916) (lf 1990771) (lf 1990771))) (node (node (lf 7748434236364146507923) (lf 3383707) (lf 129756331606076) (lf 7748434236364146507923)) (node (lf 16644513974) (lf 7822194192156302082076) (lf 16644513974) (lf 16644513974)) (node (lf 68725718605901) (lf 909817291058266148) (lf 68725718605901) (lf 68725718605901)) (node (lf 136905775554793) (lf 111060607123476) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 121506572230797) (lf 917539) (lf 129757942218856) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 12214435894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1990885) (lf 6051198663690790535176) (lf 1990885) (lf 1990885)) (node (lf 2105595) (lf 1044925280483246116) (lf 2105595) (lf 2105595)))) (node (node (node (lf 40133852209159) (lf 3359023) (lf 134151828045866) (lf 40133852209159)) (node (lf 129205167038635) (lf 6862963493724590800912) (lf 129205167038635) (lf 129205167038635)) (node (lf 131405532717255) (lf 1116987273641852972) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250155) (lf 765688905688498188) (lf 16846250155) (lf 16846250155))) (node (node (lf 5301723147) (lf 3440993) (lf 9002902918560800620594) (lf 5301723147)) (node (lf 837769598262853778) (lf 1135001672419213336) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1098999269653364932) (lf 8265123246295321624660) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 68727597867123) (lf 9002749779680795328532) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1237015) (lf 107214597963800) (lf 8707773037675025088580) (lf 1237015)) (node (lf 8389107771) (lf 981870486714155036) (lf 8389107771) (lf 8389107771)) (node (lf 123709890978005) (lf 778288) (lf 123709890978005) (lf 123709890978005)) (node (lf 8389615675) (lf 8560280123490093989908) (lf 8389615675) (lf 8389615675))) (node (node (lf 221199) (lf 878304194132918326) (lf 221199) (lf 221199)) (node (lf 8486466157489704943750) (lf 13422395464) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047258181) (lf 93467615510536) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 8560199067492894195748) (lf 17249050873) (lf 17249050873)))))))
set_option maxRecDepth 524288 in
private def p36561 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20c07e8119006a00cc01780f301d60a2405780b1040e189477a8ee51dfe48c430e8875079a204420688ab20be3bc2312c6e1075600bc004800307023e848069003246221d443c8811103622ac460905f086e3fdc229840d0c4a407a1c0c3ab0701081e01a82552466071c017811901d602bc05886e1023e00cc1038ee68dc319a43338f96840f48cc0e3802f023203ac05880af01e60a2491c83ab04aa489c08f80fb010603f401a8009000e000c103880d10e622a445c827120be3ebc7cb8f95086e114c2068f9d0c4b13e41e542078c4a1e8491981c7005e04640758023244e17ec04189131272208c91981c7005e046407580af01e60a2412a80fb006a001c001820704e23e6a103d2270bf600bc08c9233038e03cc14486250f42247434f80eb0162095404181ff03f200d4018803310ee204c486820712ba209442581d108a63fea312d233038e00bc08c80eb015e008c079828904aa489c08f80fb010607fc0fc8035006200cc0e7884b104a25747c8866924621894313c94d10e51896017800700061894103890d102621dc1388f908c4b24e448985fb0c9e1894313879b1045081e48e89130bf61d3410386990c9a18943cd42078e9a1d3c2fd8209040e002400386cb0c8a1f7437085d8a473095408f92369047208c268817aa46b09bc45d523384aa00c401a811f1cbd09569138255038e047c07d808301fa046407a88d9216a488e3109222a463001c001866904e142d601b802f000e000c857902924620a2415d82b5216e416c334827110ea2044455905f215642d48c0522d88a642ca8c0c23f049d42d631f8075213642dc11f861f04ca42e416e87a10fc61fa423d87c1184d41ce004800700060a6c138887310f2203440d891d11821a7c21b87a12301418e334866720e5236608f866c902f205c46c505f8012000482ec62907bd39ce310802f244921f640889149047193c2e8870a89cf184c27345338a6648ca137c811115509560e3811f01f6020c07e8119006a00bc12a826f104603ac0578f90904700d40188e6e84df071c137862b00120004003825710de206c45883df006e00bc3369231056a416c82f905d10430eac310922c8cdb00c474b466b8cce10da137c037006a00bc137887c856722f449f88d684df00dc017826f01e60ad482d90b520c6139c82f426f806e00d4018802f1ce63a6c74784e71d29095608f80fb0106082410381ff03f200dc0188033000e000c0008255244e18ac12b886910d6203440888f3122621d446a827104de172c2e986690cd619b4337864d0c9e1fe436c892b125a24c44128821104623b44ae884d118a237c48087dd039e0744231872d0e9a0e141595227823e00d40179227246a48cc2999237806e00d47d45235806e00d491986131f5148ce01a8fb2a45f1a7c45c894d1239489e08f8274a44708fc017824e9cd3253c435487d9f663ea430985339f5e139e1d5841907990e0630e84fd07a109d601b802f047e42d41274255823e03ec0418209040e07fc0fc8037006200cc003800104aa39a4315825710d221ac406881111e6244c43a88d5121609d42e585d30cd219ac336866f0c9a193c3fc86d9125624b449888251042208c476895d109a231446f89010fba073c0e884630e5a1d341c682b3a44e16e427385330af109d608f80fb040e07fc0fc8035006200cc0048007000609d41c081cf109621444128823112221f41b382b30f0617ec2ec4e698512071c07d808301fa04640178009000e0004734825710de206c45883df244603cc91752238512047c9114e698512071c08f8119006e00d4018802f0c5a488c0798e68a44700dc0179222a46300bc079522f806e00d4018802f1cd339cc7338e6d1cd20eac916c40d079948ae40d88c0a45321ac4a78874a44742d491252218ff21d5a85ac6150c4242d2739d2211cce184c739479d929a21a217ac93f10ed095608f80fb03fe07e401a80310066001c0018001070e073c428882310fa0acc334879d04aa21ac408887504ea0bd49115225847e0942911c00101f6001c12a886b1022242c01a8031070e047c01981ff03f2073c428882310fa0acc14481c7023200dc0178009000e488c2ec85fb2449489e10481ff0012001425a84b10aba14c2911c1c7006e00d4018802f0c5648923cec03500620e1c08f803303fe07e40e78851104621f415986690512071c07d8119005e001c001800105e609d443a881110d6095c31580f3006e00d4018802f24451e6e10482070f3a1e6c3ee522581e6488e737823f04a2488630a86211d75487e095921d9202486e499883c8d6306440ca802c8d5b1ac42ee86aca433064c0c7802ca42f1e2c0dd8548a42b01d41335213845a0e72908c20703fe1dfc1b487ad241f22444af8950a41b0544181472584f20b7238fc7250bbe1c7a905d2091cfe0abc832520985460a841458e86a40f405c7d882a91cdd4816154828f20e1480e0a886ef06054806107821503dd47fe0db81bb089547ce0dc81b723e547f6108821703dd38c620184091c6147ee11b8248a3f31f7c13e8376a3e347c418f831b1f6d47de3ef81b906e947d62928a26a3e7054401685f3060947c67d28329213147be038821aa3db01441e851eb809a05ea8f4c2b1054e0a6c73f51e785360a9c1568f90a3cb479476e845b23b5479622e84591db1) (ReplayFast.packedGroup 6 0x924901c2ad224d356e30f8fcd0c3a44bc02183a30c2e45042fc90b51ab60ef41ebc40107ad356e30f8fcd0c2e45046ad861d225e010c2fc91ef914a206c43291faa16b113c22e9073a26602c4751492b90ca206c452885f101a22a430f8fcd0c3a44bc02183a30c2244fc2fc85e10bba24ac79d9073077a113c22c845d226644f4751913503ce013407581351c3a1124855c46908ea44c4314806107bd41ce30e912f0c2244fc2f185e10bb6363c2008403081244d48988e1d00d60fec023847d005a020c09c80949257219440d88a510be203445c861f1f9a187489780430746184489f85f90bc2176c8399133089e0ef42008403081244d48988e1d00d60fec234843701463a8c022892aa0e7187489785e10bba42ac839844aa157187c7e6861d225e010c1d18611227e17e42f085db077e10042018409226a44c470e847500d60fea839c4d909be418e89e85352275417e7e69029a2863e7619491269f330c5c8a14ee585e208f42fc85e30bc2176c37285d90c5218ac898903300ea0ffc13387018e92065c1a643d787ae44cc05d80b120ce3a8c3808b03853a0a548a0861b1f991c061eb91331f3a229440d88650bf23b921ebd029074617e42ed809f004e006c581889d1142203440988b9121224847cc913f0c2a183c3088fcd2282450c11b8d5b0cce1a7c21b870108d217641fd83d722613e668148b03113a203445c83a30bb6027c013801b080644c41fd8469086e19bc3339067228202bc30d8ea31f9a3e6482dc2a121253e663379067015e3a8c45088131066027c7cc80d2a05300f401b905a96070e8c2fc85db013e009c00d8b032286185c308861f228244fc7e686670806356c89883fb08d210dc45c880d10be47ea581c3a30bf20f0426885df004e008c46c84dd09ae3cec89e913b099a40a489884051606416e89a8e1d12723a8a814c0270bbe008c26681c30996176c00d80131b1e0fec28a810f0436078c0bd4b038a460e8c04f8403080a44fc70e8b030c2a183c08c8fcd2282356c33380d3116210e27cec3a30bf2177c013802301623a8c01e83c109a23e748988403227e18448a184dd09ae44f47d5d13b1f4314d42664f9d8bb6009c00d83fb1f2311d489a4b63813e188430a861b225e44fc8a083a30cd22d8c75180b122663e741de889d101a22e47c84f9d881244d449c8e1c9f2b22e44a6889c96c7185489f8621225e176c013801b16c6100c89a913107f611d400d80130c2a44fc310912f16c644d42ed8027080644c41fd847d017e0e8c30f914304d6008c8998f950782236405e84d11e7606dc0bd4b638c3645043348621225e0e8c30a913f077a2284409892116c53e6608c801b0026025c7cbce1d0242424a7cac89d101a22e404f866f1f2310dc234849322693b960588ea3007a02ec833823b0bb6009c00d913504923f3430a913f080639ce8988d7988ea0fea6adc297055e419c0578ea298d7133489d4b638d362c5e36990929607006c00980949273006c009892b826a02520bac3a311b23cec011801307720ef426e803d227a3a8c0f3817491b3182402084e3078123063a481970a3922ee1969142916322e44a6883091571d7c3b287ee90eb01441e647c9908e24144a546e18722061439783390eb622244af89408d431e2c2a4417d8c2a09320bbc17d002a05da04ec0af01d1026e04e801101351a762d385c684eb0ebc13a466d8c6a0d0403882668a671a842e5869c85df020c0b942758d0202ec22442558da617ec15387a105de220444188111026247c48b86990b9e1932041c14f029a086a003c035023e001c3368fb1010639cc15d90dc810700dc0178083047e42dc30d8250840f09544344083857642da003c207023e03ec041808101fa046407a80350066236413a8ee704ea14cc91b8035000d00263638482800f00243708faf01be00bc1d58007081a0f341e585e302de00b45818b1700ea1b1c16f4007805e356c7d5886b000e3e22370c02f01d602bc7d782890dc23eac82f88ab102221d49188f9a8dc310345b68b6308f60b72004c02f07021a1407980ed03ce02bc05887c70012401c8068f991fb21f247fc4009805e0e0434287c70dc2103445d892b11622304004492b95e22ba4463c5ad0d8e121a45dc8bb102222ac82f8ff4918322c42298fdd05363e72458cf9705363f5a370cb1515da1a5458e45338dc209d401a802f116214ca435c1db03c2037c10d814d10d522c601a86131f651f263d0829b08a631aa3e3c7c70fbe1f22435c24101d600b40ed81e123dd208e039802c8dc309d491b466b848a480a13ac27524461b82004c009000619aa370c03700663c4c11f8037005e208c14482b51af2416c9188875102221ac45586e120be40a485a90ab03b6078406f83ad00ea086c0a6802c904700bc91285fb006e187c01780f301da079c05780b12166426c831905b104642b2438c5ad0905207e40f8870800f002400380010c5a095c1ef885190de209647c88b09047114c839479b92be24aa3a7c94d11711d3640688a88dc3001c000862b04ad18964548255929a244a103c11f01f603f408c81ff03f200dc01a8031006600bc00480070006071c12a9233040e03cc0758289015e02c47c88fad0cde09c443c881b118210dc21d856103a2119c4288933118d081e91c83ab2466095491381c701f6)) (q (ReplayFast.packedGroup 6 0x17e4452881b10ca1b948a0861b23f63f32372c89d101a24244548873049238742ea912f08120e8c0588ea30176419c581823b013e008c49591430cd241cc89a90eb21563b922eac2491c3a02c475180310176419c581823b0046006c49591430bf217842ed86210c323f348a0866923f6217c431880d10262424490913507ae44f42ea913b07521b8c2ec8629226210346bc45d58bc2177c2758fa087af1e7c22f869e849324ac8a18249225e18847ce42499256450c5b185d5049217e445c913d09ba416c1eb83b9113a2294406881b10e621946358ea3015e419c372861b10d242d2635cb630baa24ac8a188b9227a13742fc824920b60f5c1dc889d101a21cc7398c6b22661b9405d9066917324ac8a18b630dc644ec12480230bc2177c45c913301623eac29a8ea3099e00f428591351256450c371913b0a6a17542e885f90bc21774222846908ea44c420183bf07b6489e3a6889c917324ac8a188b9089e450430d8f9d9f3a3f3245cc2491ce63a8c05790671256450c5b186e3227617542e9809f004617e42f085df07ae05d444e88a5101a206c43988b910ca10e429184cd09de3cec02086e50c3642d685a8fcc8dcb24ac8a18b630dca43ac2eb85d30492027c0119141244e41ce2f185df20e539ce1d9892b22862d8c2ea85d30492190c22883d718d645047398622a0e709cc1b083049ce700f4924924496c709245b191410c3244bc921905b227a39cc83380af017648f282dc45b089a41ca739c5f916c64504434861b1f9a424c82d88651036229430c912f07460924011801b1256450c2f085db248e44cc7d583bf0802100c7399134a48f17e45b1914110d2186c7e6909320b6217c40689092486186489783a3046e092400d801308a219bc75191350bb204d43149131082a02527d5c5e10bbe134426b8faaa4872d8c8a08619225e186c7e68869049224ac8a185f907ae05d4452881b10ca31ac75180af20ce42d6849905b851647ea635c5f91256450c1248619225e0f5c0ba88a51036219430d8fcd10d2416c8fd4b638492027c49591430bf240a47e68621225e0e8c85a83d702ea2274450880d102624246358833226602ec05890671d4608ec334803d053a034c2ec81190c522d8c8988415226905d61d183b909a205d2635d1350cce09248148fcd0c4244bc85a83a3013e006c49591430bf222e4484843708d248fc898862908061764635823b20ce449c3d080af0d3e0ac4751523f8bc2176c20a83fa98d70e8c04f80230bf217842ef891d1242203440988b9114210e41dc852309a2135c6354255923a253448442499256450c1248255247e3f32920c6670d3548fe2f185e1065a0c5c79d90eb008e0544016523d9d462366228913284ab092449591430bc6178430d8049228200b412a8b1705120514310912f0746186c8a085f90bc2177491e8ea3056a449c83387a10cd21a6448e8921101a204c46988a111b2113c22c9133227a112c29185352276135c37184b291b30e8c46c8f3b06260544875523d8512117401e923d1142204c49092430a6548f61d188d907823cec26b81532275363e3d0853284ab178c024824a84930924434914104aa449a434c61b0c323f34021912e84ab17e4495914300b601a4819806b226218a4124825520ce21a47e68621225e00f47519241002248f2434c92b0652450a12ac92b228609541948fcc84ab0924035913100ce0194008892b2286178c2ee8d8f0c42186c8979141080600f40208ea31e760ad414182c904aa03a40ed81e104350926034903300d644c40338065002224ac8a185e30bba363c4348249225e100c8148fcd0c36450491f9067248e3a8c15a8283050a0b24893924b043606e404e825582320954849524b802204cc076524790d201a48198249225e40a47e6861b228201ac89884030c520e9402d85f908ba0ef444e880d11520f7c234924724930aa484952478c36450422e892b228617842ee92450cce112489952458bf2186c8a0923b24871e84893523f80d240cc8148fcd0c36450403591310c52016c49591430bf248fc920c2890cd208e489390930f421b4c165869904ae1e7448e523f90d201a48198249225e40a47e6861b228219a4035913108060e94008892b228617e4893829b0f4248ec22e8ea3247b44d409a80eca4770ef491cc69f246f2284919c93f1241489e1489092a05324ac8144249847217e431086191f9a09248a04d5b8c423f32434c05b00d644c442f880d10d201a481982390c52095c6ad9223a0ce0b2c8494d5b80d644c431480692066217c406886900b608e412b82c910ca206c45288a9074a17e42f185dd0506356c8a08619057244bc751840307be0ef4234845104ea44ca6adc5dd0bc601ac898862900d240cc42f880d10d2016c11c825705920a1c12c833312120e940338065125617e42f08d8f1ab6100489a92230bb2199c899844b038a086c09c809aa44700748a185e30bbe1b9418190ea9ab72184408891500d644c43148b170c9924ae2fc86170c3e18748a08fcd225e0e8c0218d5b2446489c43088651256204440d85cf122a22941de92318d0e1932913c61f1f9a187489780430bf247ec30f8fcd0c2e480c8a052239ab6187c7e6861d225e010c11b8617228217e42f085db0802100c20491352262387403583fb08ea44cc333892b0493) (q (ReplayFast.packedGroup 6 0x1472183c245060d0c061228300860b0914182428784860a1a1ffc3ad07fd0fee1d683fa87ef0eb41fb43f9875a0fe2224c3af0891112e1d7844a899b0ec426645198b56146228dc5ab0a35169e2d385c28a9b16a42a645498b5215222a3c5a90a8d152e2d4854aa3ff0ebc8ff45c18b4e17022dfc5a70b7d17162d385c4a3f30eb48fc52b58c364ad2948c24325214bb630f9256849f08fc12752eb845a49a2460c5ab1181206e122881a89cf0144273466d848219b21c0c05507014ba602392a902e54b9e308871ca5cb05040368264a5c7011404952e184620e7a96fc1a125bb23fc422c94710894b6e0a9817aa5b30b64088810901254b5e2a784fea5ab01041df52d38c221964968c5e70e3923a648288e89117251c4454f09837207a249ec8a512793c0e7818f08a59f18641e852cd83861a8216bc7ef05ae086a8fcc0750c7e0ffa8c6c111021a00b21dfc3a3077d40f60e091f89e0b3c1426d84d71e993c167b984e32319132e1d884ca9e073c0c78284e320793c0e26d84d71e054b2e0d681d2a593070c082821aa58f088c48381d310ab226c42a52c583661e1424e852ea5871e341b945b98b3e16e2960c8ff128b251c4a252bf8b3e088c2b485b4a57b03940f852bb8c6a196295cc069008e024a938c62124e1132e37c84caa0a306dc06f81e8a08316ac3a283eb0a3d3c26784905109b2410286bd0b91e46136486b44cb82ba132a95bc3af0d0217da95ac04f05764892959c04900d2024a43dc89910f54ac602b83d0a55f054c26652ad8032008404952aba54a4a9a954c01d01254a9e0348266a54b18f431c87eea5470a9c1588e5ea5430ec40a984caa53f1e341ba439b90060e6a94ec3b109954a6e48c882d91f220b294cc2410c6a098a94bc0fb059d4a563c68376a52706e40f752918d0202ec142528f8fe61c143d5528d8456039409f51e9845a0e5a128c23f0c3e0942743d28d1d0e3a041488eae9d0f47a41468e86a51b39fc746829b1d3948161529204a51717fc327528985b64a1e36286c10bed0eee1d183ba9dc308ec05082729d8f2a3c5b580c718a53ae675c9191080e45da75cc409080a46a2759ceb31d8e3ae42278ee09d8f3acc763844d1d793b2620485ff077d3b1e2298eb39d923b1c22c8eb2a50b014c0b952838fce1f7c3ba528199b2338c2aa8cdca4ff1fd43d5519788aa11448cb527d807a49da93dc23b015209ca93cc71f0dda140293bc6050781229647c88a4849f188402b824ea4eb187c38e5273809e092a420c899108149c602b92249f4318fc7d0487f82d6074a43bc60f0c6a416a241c5a7091a042c2414829901220a241ec8030f891cce11487fd0b3e1aec1c980fb06c223ec480895f1266215c43f895d107a24c493682cf024e04a436c86db04d618ac02f80a1006219a42fd827310f221dc47c893f10322434436800f0bb209640c4873304161f740d4877906ed49be4048235073949b635d839305ce03ec166492d92a62554496526b821204fa934c8030739499e35d868f0db149962cf87fd0b6d498e118839c90d7039406f886b00da00b2930c6030f421a7a92fd05b0ffe1fba92ec3ad0b5a16ac1ff45c79012171a92dc7630ed61fba92cc0a904e131f663e868f0d22338263ecc650d1a31f292bc23f00a6093a2e3c5a7046a171a92ac10b0279494e92991890c12474a929c6030c0a462a928c5f70e1a1a9a927c15d099d0cde1c88336a49b194444f524b8c2a4892924c0370779491e1d6806f022a0ffa922c33b1f41490e8c1845d1d9948f60279224a42b02c42235203837606dc22350c18b561ac401681b5043542d64af887ea157167c2db81d120e723f4831c95510991e6e36d879b1191416e3c487870bed40a61188109028103ce33c86c881df03bc00980f284cb09041324fab816211227d0c24124293e76867844f21813e46403835d073d356e7c891891ab645e27c8cf9108a2113c7694f91a36611747614ee58cfa112422280250f1e17da71ece2b1c6738f42278e329ce718443b486589af30eb4118814100de042c1ff41438462050a6adc457089e3ad2004c5ad022a0022635c0b108952d8e5b1918908b63b4a5b1c45908be3ad258bcecf239611748c24b038c1e24ae33a86aa9207241448149218462050248ac78503660d9a45cc5a70b1a170a454c5a90f2e1fba439c055079921a6329876c90871c543e14829846a0e7a40dc6f902ba0c0a409c109102308c409d41f38dd217dc39d872083e307c410681f284ab176412a869e901b18b403183e08eef47ec3b9c08b0d2f2184328c94f10511756026817282eb05d489f86150c22417a0bac17520523f32124c7770fc21dca0bac61b228224ac8a182491c3a188489784090baa05d4899844f0cce0e9c2fc83bd113e204448a88a11026248458b85f90ca21c1434b45d5806e00d46ad912e82eb05d42f085dd0baa0e948988f91089117560ba82491c3a17e42f085dd0baa44bc31086191f9a4504224880d240647ea406c85f101a22a489a90ab08ea101c89846e591c6257c42145d59256450c0ba82491c3a10242ea889d101a22a42f085dd089242ac89a45d58bf217842ee83bf09ba135c831844a82eb092470e892b228617e401180b11d4600c42ea912f074610243728175077e416c7d5913c8dcb092470e80b11d4600c405d90671606) (ReplayFast.packedGroup 6 0x23ec2dc539185f200b29c7c90325dd4c76400931ca1830384860538d84d64d560d69354836b06d40db802ca6ab0e149aa538b846249a29c4c1bb03dd232e47788caa70f06d40b781eca70b16e49c1d2dd034d4dce35d80fb11f6240485a921b122249b49b98126a70320dc493537f8d5a429a9bece991d1e1134749537b88a242da9bcc7410fdd4dde21786bd08e14dd63c883750de71bcc3f75373853a1b629b8c05324494dbe43e8860a6db1f8c16f536ba6d6116c22a90aca6d742cc22890c4a6d319fc14353678f2a0dda9b2c0fb0d7624da9b1c2772676085c94a5301a602049a9b0d21b120216ca9afc2b901dd4d762b7935b8fee4bba9acc2770fbe1f8c1bb821726751cce1738732a6af4cec3f48376a6ab1dfc1b448b5916a2402094c08702511b7607a81ff0db94c2698486d8a6a708a404393518b724b740d2534f8ffa4bd493d483b908a20ea9a6c087025648742dc534b8f0a10bc2985349a4320d3a41fc83f024d4d1e3cb854ca633088c17480c724f64c6448081ff2436049a9a2c0e301ba00b21eac3d526871cdc9a0c18d0a1d4c5e35c9316a67f0134075533d82124cee13b82dc92b71eb442ac85512b54ce60d9878506d14cde084928ca66b01a4132533384ca0d42998c63504c94cbe30c83c88b8b061c0d2458f845e163c2e2532d8c360932995c1bb0a954ca635c8470a64f18fc1fe53258efa14c298cc223263148463bf87ad2422254485a82cc8f9f07143cb854a8dbb0da413582dc8daf1b743e786d6a647088c9775321920616e298fc10905b94c762c79306a63701248c05319a4f641cc0ea531781fa11c298ac0b101e14c4e0ea907325dd4c463c5854aa61f08cc2d3530d80924a8a985c2330d394c2698185b8a60f08bc2d35305a5de4c0e4818934a603232441c52ff8d8e0b7297ec109012d4a9e31a92a6a1af3c1486b52fb8c260f2297cc81711454bde97792f58f5a4bce48788fca59349ec962d21d025121ee43d885aa557014c951c61523014a5e40e88faa4fb08b41cf521f8452032c90f92eea4ef0194033821aa4cf206442c52598c6649463078658a493487c93d523b84161f7249bc1270db220fe41f8936a3e7006c049519787ca147a855c0490495417648886d8912f225c4834ee582ba1be41824ec9802200740bd486b809a21aa5b1c61724a12c5e1d1923a92c30904955495f844642aa3bbc0350eed16d63fd85b492bb1fd493343d78c060f5a370c3590dc125565b18b1692a709148f9494f8b524b224a6c5a12589251e22b9196927f117493e493b806e3b22499c2ad254524c61c9929690ef090443b4929874649da482c3a3249123e6337925891e30e9482e489b875e3b92434c73b10d1210e3ff8842859b0e4c1664273847609ca138c23b04e110ee1d3843a87b70e941ed43e1874a0f8219cc3910671096611c825884af08e412b42cf87260b3a21bc3a7086d0cd61c8833486cb0e3c1b243bd87460ef21dcc3a307710f061d183c089630ea425843dd874a0f721efc3a507bd0f8e1d283e2895b0ea425644b5875212d2257c3a9095d14b62d0852c8a63168429844718b4a11c242bc89b10ad225e44d8896911f226c44748499136212241fc89b107d082e482820a90a7241442948cf920a233a45bc90511e1226648288b6908f2414423400f9132003a433c89910cd20de44c8836905f2264417481991f2206241ac8f91069236e47c88da922324cc49848cd9266233245ac933116923864a388e0910f251c44348e7928e239a487c95512a523be4aa88ee91bf255446f48c592aa2312485c95f121520764af881c91db257c47648e392be238a464c95f119122464af88909113257c444490d925224ea47bc92911ed23d649f88f4917b24fc45e4883927e220a419c93f106522064a7888090bb253442e480b929a202a469c94d11a51f764b087dc921725743ee45d9921a1762484c90b0bb1217648485d890b724442ec4859921e1762105c85b0415215e42e820a909b2164105481d90ae082a007c81d001d206640c800e902b2054007480f901e003a405c80b001d16de111859f0b6e23f44aa884d035a074c4a9877f0f5623ec4af889106320d9a978c05509f20f421b5c38f06d50d9e1c7836686d30e3c1b4452f8b4214ba286c5a30a1914462d185108a1f168c287446f8b4a11ba239c5a508e510d61d3843488730e9c21c4433874e10ca259c3a909654bbe2cf85b48b63167c2d845b38b3e16ca967c3ab259d4b362d492cc8d4316a435052a784824a9a8f6c3ab23d94ac61d592b0a56f090c95b52af87624aba922c63f248949ce11f9272a4f708a4932526b8cde49ea927c23124d5480e1d79202a42b0ebc90a523f8df2493a635c3af18d522e611788b8a42f01ac91f4915871e24520bec23f02f93eae1d78faa901b0e944064873875621ca43ac3ab10e948362c49216849708fc125424d847e0932243c5ad090d0a0612182808507090c14143cf87560f3a1e6c3ab079915162d4854487970eac1e543d187560f421e4c3ab0791111e1d78446888b0ebc22245c3848a4832240c5ad090112162d68484898f0ec426342678482099a131c24104c509a61208268850b090c14242ff848a0bfa181c2450605133e1d884ce89930ec42644261848209821fec3ad07f914862d585208a3f16ac28f451d8b56)))) (q (q (ReplayFast.packedGroup 6 0x4cec1839104aa2b5454405551988ae10daa8bc33b0605545664d80c3011523c620388f0aa273de48f0832d2029544622e83bcaa1f02e405d8376a84b1d24a12550d8bba176c23a83fb2a17006c224522f8146199c22b922f086d375e01d80351bad542601180f0aa0f39a44305505808a03c2a81c14b0dce12caa80c7bd0c2e1c8aa7fc44f0cce1a7aa7ec2e704ad522630b9488a9f717742f6871aa9f3207c45354f7857e03b2a7ac4130cad53ce3ce8256a9e3006c07654efa9da0bfaa54c045295153b600a802301d553ae3078656a9d30abc8fd43d78cd20f5aa73c5250871532620394c8a9cb022c94d864ca9c7244c32654e18c52193291ad235086d537e376929ca9bb079c07554db806e0efc926808aa9b30b1c15e8677050d535e2f286aea9ab179435354d3830e46f4a68c7c90341533e33a8faaa99b185c3de871aa997071c2ce54c980c20232a63c6a7298b17b438e54c38dda054c27a929ca983004400e8178a97f218443e9486a97b1a1c42e54bb815e0a1a980c037080e2194452890508ba113c314840700c2217c43288610e9a20b443e88f1011a022c326822501fa1b4c3659300a9731a0405d8286a96f1b4c32653c3a786193aa5ad36f0c9952ce2f28448a963205c45746978d2e47eaa57c4690232124aa56c85f0e9a23c246dc8db10c952ae33a8c6aa9530254a53c01b01d5529623a827487b718a41ed54a38a6a31aaa50c06b07f9527e05180d6a93b187427b91eca937057437c8306a93319d4353549780960f32a4ac0a101ad524e0118178a9230d8c3348ee0a91f20cc431548d8c221c82a45c1e723d5522637687bd0e450f86203862900c20f82a43c4030c524a2aa42c63307f9520e27a948182a605e2a3fc04b083a0f32a3ec04b07a151ee37692aea8f30124a3bc61f23014fbe35d93eea8eb0e3c3bf890a8def090c12082da8de71bdc37947ad8efe1eb279ccf3922720cb47e54725805a463439254738c3a21d2a38c7110e324a1aa37c7e10a3d51b622e8f4ca8d71cb40c3850ea7d708a407e93eb0b71208e10d8157104551a60c387fb28cf089ca32c1a1108a23fc2dc5463838a1e5c2a454618ffe1c543b853e18fee4f82a2fc8050ee1517611380872709516e0828107005951662c69457900a4c1aa2ac1ad0efe0d9aa29c74706a151463fb855525dd513e2a9842f23615136249869ca89708a49cc5449845216e2a23c737031a0ce2a22c2df28871f8c9095441830e1cb4286543f8aee256aa1ec68d15ad50ee97987aea873201c1cf495b870a256aa1ac8ff1202251448894350eb550de44b92eea86b1f6436a488f8b7250ac4478906a8671ac428f5431815e03c2a14d42918fa31eaa17c223035e155c989517d86b245f2a16c6b10a3950ae1ac81850e5e0ce2731d42b1d160a8c731542b855e0aa47d24fcf9d4a0a847e7542998fa345434a8cdc91d31cb48de894b120623a42dc81f70a19481e9039429055e0a8c74b5429a1ba0a8476e54278d1e1ebaa12c1970a41504e3be92f6a37b1cb43ab517d830a504a0adceb3128e45f422e91bc82af056c0ab821aa847061ca095421a3723b742289192973b15ac2b685531739507e20d804b01315066a0c86911679507625b8518a837506c2b5856f1581506e595856d1595506634a868f164d47968f2918ea82f106c9d45415883e1972a09c7fb26a3089c9a85411823203ba93fc77d0ab649faa07c1b9043550360dc8376a8171b1c08a8484927b24f438554099f4e3a3414a9058a7af06349eb5407815e501633b8282a8070a0c05980af027d50060dc929ea6bb1bbc390505d8aee1a343fa822326ba417497b465f84421fd406493588cbb19742ed865ea7ff032411093fda6ba4e5e90e8126a52f1ff41149396909b0114074419d896e147208fc59f030e4a5c2dc411d835a0e3c110811f039e0474090884d108a067208fc84f1096211440e811f03394fee30b871ca7f3017c12c53d98d8e4f629fbc8090b4d4fd640488b8a7e7059410f81d2a7e3088c9ae53ef85ce1b62423c1a5108e22329e5d3cb03a52e165c28ba10aee337a5c2c56f0ad62e129f6c04701294fae23888cd919a240248ac2f312294fa62b3822727c14f9e8548eb10242389a9f2c1970a3d4f8e1748bc0a7c34bbc9efd2f30f5548461369210a5ef1fdc97b425b85be096c1af53dda31a0b7a9edc3b1075e151a9ecc11505bd4f5e39b8336a7ab002494892fea7a700740b953d18e1205ac7c153cf837e086a9e6c85503a94f2e429889492b706b43bf895b03a94f26422884ca69f1a3c17487f724f64d3c82ec9010faa41729e3c05f0c56499a2dbc56f0b6d4f161c78891103a0d9c0bf82f106994f0e43e8908a78312dc46053bf83620d9a97fc11525fd4ef606993bb906e229a9dcc27300be206443c53b790fa227a09ec1f123fa07bc09e8047011e06d29dac051259d4ece3ca827f06ed4ec6023927700594ebe93b8092a75b4bcc97753ab842e05029d4c04b07954e0e111816727064afa9d3c1bb0b0607ba857c15102f13e767ce90aea74b17742f68720a747187c126539184fa4e429d0c8e711fd4c069808470a73f48641af539d82ce07429cdc8ef11f94e6607e8126a72f1ae407e8936a6b31a349b2458f9002163a9abd35904ee0e74106821126ad4e56108839ca72708441cb48e391c6) (ReplayFast.packedGroup 6 0x3d7418a832d22153d767b883171e513c9e7938317062a3d72793cf27065a43fa798cf85223e0cb47984f85862e0c547c251a3881210148d14e2f9c76100c71751578de60c122d6c5ad0216086a4c5c55725dd26264c4898b0bed45168a28459089e455a8a2d14b08a64512acbc5691eed38566fa8e15061e3882acac6bf0bed564e17380fb272e49eaac8c68f0fea1b62ac7c0fd0d7211ca9fbc23527ed563605c853d0895562e0578284ab131f8c3f487beab0f1ffc3b653cf8b524f3aac2c55324f555fe0d7957e929b25349cd85b2ab07088c0e9558184525142abfc22303a955f63fd91bc91c71fec11388e3288155ee20192d4aaf30ae407655778dda133aabac6ef2a2d55ce377871caae32094432556f8f3a209aab6c5ed0bbe1abaab5c0af0505540e2d585ad2a0555a641788b2943b134c2268a1caacf0cec18053b78c3221d2924c22924914a2e9db928aaacb008c0bd5563804605caab0c05f0eed52d6a5a91faaabf1004248555d82a205caaadc03b0c020a848fd52b18c424ac2aacc7e52aaf084c1ce5555808e4aa40bc555388122412aa8c62b00be095aaa7c60123f5553633b82848a531bbc27d95008957202c255885c8a4f14a4293923aaa9701a404c5549892a1092967c055259d551e33b86a8aa8b1bbcaa1c1510609550615b8250aa7b187ca9e553f838e05caa9ec049244954ee3de859887bf018c31683de902b205c40a5539a5821d6aa9bc187044e1fdca9ad2df25dd535e2ed94d6aa671864978553188a20f02a97c41b292d0f5e14e83d6aa5b17b426748218dde0c12080c057104103fe07f8101101554ae30f923caa53010c8f783c084a3014c1285527aa464bbaa92c7fd24f6548e98186daaa430b2c12b551f8c36495a942c151250948fe1d8923eaa33186c98d54fd8c9a53f404553718c364dc2a89c6750889540e03583f8a9cf1fdc3d7537d8f2e07141bb536ba6d64df2993d26f16a948c62b5875725824bba882c075264d3f562cf85670e0616d47b5d2c10ead3d6e9db864c9eab018c12b4def8c6a546a6f1c0a308aa539a6efcde3062e0c646ef4de39bc60cb46f74f338d4e1794339867124b653aa72dc63307f502260448e5a9dd352c42564e5b809601546f34e4f8f16151250ec525198d23c633b86aa90b7179c13344378cea1122044c089065a012c02b8df4878f0a0c1e2c5e504c908f6340844a8113012c723407d80a2012c02b8055005e004c30e8619078a0f1c309807d047a136c7238013005e08f426d8edf002600bc11e84db2032004c017823d0112136c8f14089802600bc11e84db23c217e415791fb10be21943a6882d106a136c2ee885b089211a4a8e843702d205ac044800b019d10de09084372a1a42fa42dd1bb21be0484134443782424342134c0a308ae034a11ecf791bce17742fc8e5704d208f42ee85f91df210dc7af46478b2606ec2ce455b8b261674258c1bb0a9910de22482af23f6217c3a684692a3a3d6423a8f68847b3bf47b2823d0892217c234874d2a3a3d6c23a8f6e84d309a47bd42b3862e3cca134cef908ae199c05182af23f6217c43288630e9e20d49198de50872034c06b869f08d2148c2ad8119038e1e64249859b1ed501f6017801500260044a89826910b601f47258e5b0652393a03ec07d1ef508f68fd82ab1e8901f62ef85dd0bf2176c11e8ef9055e47ec42f874d05663dc403e8f67089211d4234951d1eb901f615791fb10c648cc432883510be1d3c11b83a90146199c22b807d096212ac21c42b3855e47ec430887d10c648cc42f823707521b8c15984b11faa10da258c66708ae217434d8647193510de24d8f5507fa230418142b38dc60abc8fd885f11a61d3422584490a4611a425984ad001a142c1fe88f11eb108f62ee85f90bb608f442f94e91dfe3bd477486e302960acc779844b089211d429184691de2540c314840700c2235413783de8567028c33384571936101c77883fb07fa11a42858437056612c211ec5dd0bb60ea44698a1d1dfe3ba4371823d0296540c25885230a16112c1fe8ef31de2028c030880a943b17e42ee8a1c9fab18a4203885d2462326a6f2c0a30cce546250ec2af23f6219441a82371e5a234c1d4814b2a0601f4291844b1ebd216e6ef8deb06523792134c01500260044134885b065a37d242dd10510b60cb43718149202e0c642ee85db1f7e287446a88d704de22f47ea84571f7a112423a84691f765476314840700c20f7a7eacfbf0bb6326c2038fbb07f654342348fbd0146199c21b4a1d896212cc285852307fa112c7dd951d1f79216e2ed85f9065a1b8c0a485df0bba0ea419583250606547c45988dd123612c4259850b0a460ff42258fd50c52101c03083df0c9a287464d842f10b61a1c800551f8666207c9fc8f8b06763f22770c669053a3b82a8ec457080e326aa8dc33b04cd54563c687c0a7f318ac9fc5105865a0cac732426984d23b7a824c629080e193a713c48d07f509a613491e298af39a4407426984d237e41938e2684d305242fc802f0752406411b82af23f6217c432883500fa09a48e4407d8146115c40580d300fa326a134c02f0bf247ec432882d10be177c2ed8269080e46eca8691ac84d3234c0a48237005e005400883a90936315ca8a805f00c246b41fd83fd08ea11ec23e850b1182412425882690dce)) (q (ReplayFast.packedGroup 6 0x32341ad835716193236646835516753eee1748a729f3f01c41334e5d9cba3e7a778cff71de20c647dd56218afe4fdab0fc0b101d9400677283509ceb3fbc73a84512001587656a81651691582eb0582e905ca299ab0dd00b055239b2b0cc68f0d223292b0bcc092c2b0b945e44cb7996e1a54651561380ea099262fc07118bd5846347869118390b5e3f487ed0fc61fac33682d6ac1f405c1488f9aabcb017c9264f9f9f3e0a3c73a410d821a5792b06c62b2aa2081e103864c9cbb0aa41488e5c9bf3377c6fc4f6b8e0a3dac2dc4e319c8638c4716560b94f20b8c5eb4b0594ae0b8c58256099c523022544ca892c0b089c39781850ff65812b03ca7905c62f5c60486c7092e0fec71456058b7223fcb01c84511162514ad581a106321d5ab00c827011557fe8e286d3238d3db67b786d31ed957f63f187eb0ee957ee3f987050ead57e6009801b013148ee3978185247557de034806706a157d63fd95f3844e16e2af8cacd06b64f8a7e3c3191f8d57be2278904a45348a412b482590de20944064c5f8682099a629cc5f0d1a314aaf6ca6505ce2eaaaf5c08714c957a680b86d320293fd66fa8fe9080a3fd2af3c8b50b7157363fd95ccabcb02bc16c55e382ca5192af0c5b902d24b7a9f1d3e315093f5e0d081fd039d25267eb8948abbf164407755dd843204eaaecd29b0115573e3a891e2876f1f8c3f5876c81b30edc06c95ceab9b54e42dc4b5f82d22d7a711c47704e9036606c861f0c22405206cc7e90fc61f0471195cd2bb1035606c800301a9573615387e317861e84811900d073a484c11880ef2bae39dcae68df8abb3388c7ed524d806e4932aebc41f0135388e3f487e30f82388a926c08b249a2412aead2c10b71574e3b68c7e9c47185471182a9054e49cc75655d197861a345d94e23aba218543f1839d0462092c93980491d5a573471155cf876e405c30a91de925f1fe439786d50eb6251449755bf82120b62ac5c42f177543d64808fd792221b521dbc7e3076e0e627c7cf8f1fca115c7334f8f88ba113c7354df7815e03b25d3c20d042e04ea1dbd0f5076e1b4c2ee87e90fc6485c5df8c190f82572c15382910c3a3f4c7c9844f2b163f5caec8fd8876f43d48058fe10bba17e43f487e3076e572c1468f9f2b7e02bc7c782830c560b245d387c10c3a3fbcaed8df708125544ade879d05d2538aadec0370812017caa8956f01152e9e87a8ba71fc10ede87a900b1fc217743f487e3177e2eccae987c10f8a1c4c38c861d17822edc7f7864b076e56f47c795cf175e5754aec900108a239d405795d71bee576e09a804501d957663f484772a1e1122aebc05f176602bc14182c90d8e55445da827510de4004416842f01162eec08c858901dd57567c78f9f06ee0b2c10b82d91755573e1be95ceab7b3f842ef85dd0fd256fc7cf95bd2b762ebc1b18fc6aba743d4ae88fe0ab9b048453255c9845607a290bd217177d43d687a86d30fd21f8c30f87c12b66485e60c86951891454e23b8faaa1eb1fa43f1861f0f82573487a8ba78fc62e9c3f192132b9143d6ae3861f0c4217e48af914f22e63d148a9804109c60efc44e889f0f3a21f487a90390c56485c172864cab9b1fa43f1861f0f825734ae8c7e317860e2cae7d213168157368af8bbf0c42453c8a985db0c3e45ccae38f45008217e427183bf113a2ec43ce85dd21ea40e490b82c905ce1b242458a64a1eb571c7a2861f22e65734add831921e9454e204840322a63892ae6c5df0bba1fa4adf95bdab7a0ddc19d815906052e9e1c4838724262e9a7adcf5b0779572eae582a7054a39d2ae5ce6505523f8290bd5511f0a38940319153a2a611ec90b55bf8bba176cadf55c985d20e741188a7d071a2972ae3c05304955716115813aab8749bc5de54fd92821d5a417c05f113a229c44f879d105e21f4a7e55c185ce1932adfc2d304ca006c14155bd8fd20dcc1ba82d3016e0a0aaddc5df0bb60ceca8d801d060d21ae120886a8e4b1bdc3925385844e4e1208fc227023d096e088825aa6cb0b9c9b2537385d24dca9a6c22526992c5e3028b16929b15444a64fd58fe63f52a5bc5fb296d4c063029300a8271554a0954278fea509a9f4c7f727d14f462ba93d08b6f0dfc2db55b5ab6a258aaccc62f2b31262e111898aab2708a4ac9557f8aae55faa74c03b29d154c601e9530aaf717fcabd54ff8c0a53faa48c29b29214dde0819376a69706cc9a545b58b3e16d24aec2e512b956e630695b8a91313b4a44547b806a553a6ebc0431bad51561c29454a74f08bc9d3493f874624fa49dc3a3127523e611d88f8a80f0ae4a03520d89ea51ea2d4c5a9241956e602183bcab6f083410b813ea08718a43159042ab6b0b8c4d955538bfe554aad9c6d3177d56c629a844aab5f020c0bd413d845604f29f2c74927c956b631786310fdd51fe309947eab4b161cad255ab8e5e0cdaad4c0af01560b72ad3d2ef119a11caad2c4b72b3d568e3fe868d28764fc2ad0c023002a04dc0f280eaab3f06ec2a445c1845e1702acec07307f1566e10a820f03d55666338860f0bed468e31b83faa23f1fac2d581950a3e43fe037821a88df03f42374e2fa19238dc0908ecc9c5738ac796830f1df138ae19383111f8138a67148e2b2346101c8c34e2b9c5e38aa714d0ff1c5e38a287fd1a322e93e1631582569ebb) (q (ReplayFast.packedGroup 6 0x50ec47d88c911fe23843fd850b177e29c45328bc32b1e159c38183d32ce2223c5d69425093605a427253e38d8202743554b5f96be2bea7ddcbbf1f762b3263fd3e318fd59f63fb967cacf31c143fd967886733d5419c567d8ad616c2b3dc7070e0a30c2b3cc5b12cef23fc47e8945121e1d5c3e9928eaceb117c75b56618a3e598428c562981660a0a9bbc70719c94d2e8e291830806467a465d34b11964ddab12c54d042a1482b07c169169d41c6838960ea75b089c0c2907290ab1eac42a81d28f5b4eb43d6426d84da41fa16ac70505a958160c29604ac0f061cb02c7f726a14b963f9856b044e4f843e99230a4134cd49724ab78ad6089c55b4e5da4123972ae9c58926555526a688756a9cf059458247af8ff60e2434a87050ad61ebaa1dc7fb0b712d760648b5c95f349bc57c52df9112224419a82cb06c941ce96f85b29e4f05941ad87fb2cba519263dc22502ca03245824b91832e0d425b3c16507164fc42b788ff11fa2114831819f03fa560a582c38b20e52ade9d694e681b31fec3828b90813b1f8c931809d156e2bec06c8b050d8e49bc52b8afb0d5a4bac5b38ac6989f2b341728ace8a1b06342864b918ade4fc41c5943a956f1f8c9318ab696bf2d7c5664ab7813a2adc5afc2e914912ade04e8acc956b05940b48b90951305945af409da4de02720a3c2270ffa16e447d88c90b3e29944d889b5175a4fac07e958f072206148be8f27103a3d5403194650102051c0538c56813b076404e95ec83af0d54b02409da88602740eb81d9156a1b1c63d8b67173d075e06c860f0c2e1f8c3f5876d01b207640eb86c7013a313c3f18c8d1512484c55b8ba516cf0e1c06380ef092a3aa2544ca8924261fecb028b67070e5522627c60f0c2e1f8c3f58c4f06aa5814ae9409d8d8e0272aa4c2270b7223f4831816528ca4e140fe942f8242073a963d2c725dd02760eb80d90c1e185c3f187eb013a59d41cf4fbb9f8a3fdc0b48fba813b036430786170fc61fac3b6809c9fef3fdc3fe85b911fe21140d08185030e2f8a0ebc1d92bda036430b860f2c0e0764363948f043a0834116809d0fd21acc5df8a791882311c6118b57070e031c3fd8165285e16e49f58c3d11fa10b42a590630a9e075a04ec22d043a076404e80d90c32183c359962f1f7e1fe47fb8a7102ca0d6c2dc938511fe23ec03c884511920684101847307a65522b03c7e30fd655a61ae876e94e329c41748bb49fef29dc1748bbc9f8b089c1128a769f7f58949f14f318ff6311a778cf311de23f148114f5d9eba403477a83191f7d37e603083e12ad2022a0fac1f51bf10276937809c85ab1ea43e9875682231c143d7409d83b20b5406c86190c36183c2ed95ed01361b1c24b8bbf181229e4b038ff71be6021c00881112c522a2c1509445013a3762b3ac76d06bd0b5693782d4925f192c49742d583b258ccaf686c70136036430c861b0c1e176c24b8e291be60f4cb148a8b07f60b5400894452c5e027410f967505422ef45da8a650ffa16e4466958eaceb376476884091d6959ce0b281a09f8b0c641968fc4ace320947aa566fa5d61ab2b36c7f70ace4bbab35c20d0a9159a614f82a51cdd599e2268eb4accb08ac2d646e58dca0692b29c2272ca5598e98e86acacc30644266565f88e60f4c9f2565d83fa257ab2dc08b0ca3194440756598a9615140df929c9287243c4a14f27844e223a77dc7fd0b713bc67988efa9d733c9c7784e319d7238c26f9cdf31fce1024804565780c25764a70565586da086ab29c7fd21ea16e2b28ce430da63912b27d3e507ca1b229e4d3c90341593690c834d2c97056410d5649830a1ff49a856478fc64b82b22d19f080a460ab21c62d07c5590622789288ee700d4a3d840700c21dca3e4c7fb034a1f243ab563f85da47eab1ec2cb209d220e0cb834e85db218c44182ecac7709d46ad5639a4de1262a79d4f310bd226644c8934a0e30a7c151828b20e11f163f487e30f8937ae0218deaac634204700840920e9487611485b9024748740914f558c5a3d52a47c7e30739509e7bc831522253abe8ef8edb08ba464270cc157099937ae8f795b89bbf00ec06a948f23f50cbe7229193080a46aa0fac2471bbe37ac18a8e1881b303640ecc7e324c5075e0eb81f503b1036606c9631065d07de27688c0834f153c9fb41a3834e07dc0d1432f865e3abc5df432f848e481ca2194272bda1b1c3f18bb507322994b178353065d16de0fe81d2865f03f411086fd0fd21f8c35987eb24de0e745de820d041e1ff45668165065e2f0c3e287130e32153c5e08bb724f6569ca6988ff07a62ee4470852109361392197c38b0b6e4fc45d788ff06ea221c178832ea84f1f8ca138398ac6f03245d9542786a657b436387e90fc61acc3f5926f073a484c3e0821d041e3abc5328bb5177e2ef45668b41178603f43fe81650ade54dcad38bb907a6147a757c29f05460a8475752f38ade4fc49799426a0e715bc9f8907303b158d638281651e8d58ce5d882e914d958c63f1921301dd3eee7dd8bb6ac5f29741748b40abdb582caf68bbeac5b1fdc2db56298bb62a2cb14562ba3f2491c16c56298bba176c364962787f6044416c4a8bac2601d436391a2800300041de4a5994b20d6c1ab8a4c94b32a2c1aa8a58ac4b29ec1748c46ac472b8cb04c35b188d3fde2129608991b) (ReplayFast.packedGroup 6 0x5d36106839ead17089cb45574b80c60962b45d68b29cd5d2604381a2ae8f032472b538d91224e32ba2c20f0b4d5d0e2c587c2ae83160c995573f808a03aab9ec0af057d5cee1be8f40ae731c7c7be5737843e4f2e0b293caae6b19c4353543b845250eab99c56509c95cc63f487e305761f02b97c68d01b15cb635285f6ae57243c3d3572982d21c24272412382464bbaa9cc7fb2a715c9ea7685d4ae4b0f949f2572382ba13323dfc5810f7d590e0319642ae43011404a55a78fee569a9a9c3f300ed3f5e10f81651fad48763fd808726a6080c90e571f8fd21f8c3e046978d2e0232b8ec4cf0a095c6e25b8598ae330afc1ce80af041a5bd2b8bc15309fd5c5600b802501d537fe1f480769bf75c540908dff059637eab8ace7b05963a125b4c37f16d15c4e1ad9682ae230e7c107834eadbb38dcb6e9134ae1f40147b4970d865a4722a53c011294d58963f487eb2c495c2e06e9690a7970bcc9e55119a7161a9a3d6c56f0f59406e30b86a69eff3dfc80d831522315c2613e80bcae0f08cc085848d027d579eaf3840aae0b089c3e457039d5645542289148866b061419a570182ca16dab7fc63707fd5bf62288f50adf71e749fc54138d1a504a25fc4bf0a993f1e34692f69dfb3f1c77e56f98dde0c0ab7bc10b090112fe2a584bf0b395bd63f483752dc55bce8a086d3227d5bc631494b6a22757a4a32831522255bbe0308776a08b018402f9044addb12ec28e56eb82ba1472b74c35b2be15b9e71b919f080e4712a13d427202941ee83d82cb20a55b9611885aca227444c3699114adc719ec14356e18b5a1242b22d6451c6d5b7e71b918308124712b6ec19b1ed15b6e11580e502755b663fe85b6a61f4c3c24856d78c6e0fdaaeec20f2bb95b563f487e30e221f02a19cc7f28655a561079694ad6b1bbcb5a56d3848608fc16051bfa35e460c8df8a1d23855b4616196cf86ea0a1aacac60f2b295b362bb856319ad5b2e302924cad9319e422456c78fda5b1605680ab043558ceb198c08ad874bac07741178022004c08b56c180de0fea9ebc2f327ad5afe2b68c10960b088c58256bda3c60c8c80b56bb860a0d429d5c20d27555ae628085090dda1c72b5bc15302e55ad64fd8504ad67089c1ad95eaad4b0d64b5256b18fe65abe2b592eead23083cb4850738ad241cab56c165043e1fcc3829548abd71c143fd95eaad574b9460c54d18ada4c4a96bc1870e5a0d6c96b475b8e5a061ca68875aad53019c0cc56a7a8861f8c93196a6ad4b1fccb5256a7814e0274126958b01de481ab52c21f02ce1c0caa452058b164fda743d2051d0d3f3e7318fcead4715b44af544d8b0e5132b01c1850e5e580aa9cd43b0e5a54e2283c54f0a0d5a861af839ead3f259417489e4ac5f58bc5ab4fbf9f7e311ab4ecc4905d229f2b4dc04d01e15a66317865a98e7007c1fd4c6d8bce17b43644c6198da31842178c72aa9306143979548ad2f0d341a5819304c954d63fb9534ad071fdc0b29682ad2b08640a05693830e4f22b48c219027d5a3e1be811c897312e428e568d841a0e72b45c12116cd21562ba8854abe31fccaf849498ff21c1434689490ea957c611195f090ff06b41be887ead1305dc7a05535844e05a42b39534ad0f4b74977568588f6147a053c1d9014d5a0e2b785b6ad0319c4354567f848209141a55677a582051aaf1c1972bc557c61c595f0ac9f3b9446045b7843e4bbc47f88fd108a418c2db81a0abe315bc38295ebacee4bbaaf1d0412c9d57863178658a79751541c281ad279556563178656ab1719c435540a7814e57b2ac4c6c32b2951d696e819ea8db006401380f0a8cb3dec3698f78a89b12f4acf53eb8da6464a9f1d141225e117475152d782d21c1caa44ff7830a089c1aa95e29fab147428c819507f531fe1d883ad0a312d7e0cb8351118227ee12283b10df217da4fcc9f913f617da538c0450131223e1959018901f0c647e047cd830e238c8de84db28c9029e3f19263014e1b1c3f187cd046a1004a2647cd814e2d7caf5840101361b1c24b8e368ebb192c5df475987fe109a19cc6ed0e410bee9758176814f1f8c931926f014d058e7bd946d1cad051e3ae87cd0eb1029e63f82fb0fc61fac44781470e1e1db43b8835306ba2d7c5de82270d8e0bec16486b3177e29c453289b1136a2eb43fe80fd072206147ea8bb91fee1cdc08f8efb27d64d440b18033014e23fc03d880f11ce222c73483390a1d3f5635987eb09723eec1e9840f25ae569a0a3c88f177a4f8c0a3488f96be2ef4362809d176e223c32c82270d8e0bec3f18bbf14e2299477d88fb1192563c1e994751772061c7ea8398a8eb1f8c3f585190a3e1bb40bf87711fab0d4c7ea4c7fac66317217dc09d136626dc94341478d8e1acc63f87fb13662efc5388a65136e051c9f594712b121614ac58bb2828f2d7c11386c718fe50ec47d88c90ff6167c36086c50592027435987eb13662efc5388a65136e2f0cac785f707a63eec5dc872d28ea2ebcaf888e30936089ca1d88ff128a1fa435987eb2afa051c37e82fb0df53eee25c8518911f4f8c5af888f25d62a240bb8f7b2b663de2447cb5f177a2edc04e87e30fd6223c3b6877506a60d7439186ed1f7614740bf8fd5844e2efc3fe95e0911f2d7c4478c7f16be089c5df8bb917861cb4af88fd4911f1b1c63f82c9044e))))) (q (q (q (ReplayFast.packedGroup 6 0x3eeca0e851b0fce1d1410a86b10bee110c2a6583b8462086a2dfc8010b7d60e610c8520b06f085c2a65347838a4d1ac1ac78f0f2617dac19c10b09090f3e02a83cea5f3182497c556580265592c18c6310e8217dac17c70319f160b6a5b8d76b057014405880eab053013c8c040038b4a168400158279b9a34e495a98259aca0ca46cb5823b0263592c10c4e11a9d607e33a85f6b03b0cb46b248db91b6602ac0dc03d30223e541de492b925636cac0cc5a50b4202a4337843ab02f1794355581580920262479c43311e615e2c09c32d1a9d363e0358411013110d61588d8e800722b43a688bd113a10d400183bcb02316942d097feb01f13746e3580d80d61082957c4ef255d15e62d0859f0af14be626b83bf25f2602e2d085a30dc612b2c04c1330b59601e058802cb00b02bc01658038b42168c26b86e3300624a22bcc79f0af1600e97c84aca96352c4bfb58018c420f32219c5a50b42199c21943db8b4a168c1ed57ff814610d2bfec04109b20eecbfdd2f92fed5fe60e5857aafef16842d18149095d5fd621a88f38e9e23ca0d8c06107b9029631380a504e606c440557f390060e62bf8c66708714e8630691fa9f7300c4045450f9df64e842874f258f42180c34c487b847621ea777c73f0fdd08f605d823c80eb01d47774a3994720cb418b8f2496bb032c5ae4eef8c7e0fea51cceef06323ee251bca3714721c1c5224a378e121c1451b57ef9f023d442268f648de31bd437887ee999b333c3828cccafdb18641e642ed85420bb4aad57eb8c6a099a9aac7f30efe4d54907d20f0f555fa637586e90fdd5f9e110838d018e0752bf2c61f0e455f8e0b7817123194f7e3fb85670e121dfc9ef85b0afc31cec39c85f6ae5b1a8cb9657dfa276450c26b912ea0031d2480045bf8b1616fabeec73d0ed95f6e13488b11bc95f6640392e0afab194cbea57d78e2a561aa24c7fd289110fe21f8486afab195482d4097882a025a730c7f9289223fc480894512221d4c3ec86da9c97392c18c8e60afa71c34ac357d18e7a147abe7ce0921b6102485857cd8c761fbabe5d5ad0cad5efe4049212acf759ecbdf57c98bb64602be3d0df06264212be2c619079d5f0e31083ceaf831bdc016918d00d20b7abdfcc2f0e12312a170d29105c155de28495770a01250e4a187a8af7b179c32b57bbac8a18cc32b576faede42c2639c5eb18e5438e2f396c0a0fb41f485990e309c63c7204bc06b012d5ee602a83caaf6f19f42224e0b8b221f1a703ce0b08a6381ab27d64f0e015d963fc9764a003065c9f288c124624002a5dd4bb057d5ed63ef87e70ed91a76402869caf67183c2f2867324b61962bd8c0610da617ec314840729c9549e3fe82232a4d5ebe0ff8470af5b191cae4859caf57072c0e68f10aeeb1864353465f85ce197abb6c60d2ee9584e0f3976c89731d0425c4fbb8e823eeaa74c60729d151363c7944caba71e2cae948838e92220a918c63f2c25454e33c91528a4f168429344ab875212aa411c3ad10453cce3f992309517183c799458f808a04d42c746398c722a2abd4c47b2345163e2c780f0af4f463c76c8451236951d61139474af4b005400e8098af130124bc456e3adc60b12317c62f0c26196abd1c135058d5e865de8bad178245f4566579fa306116c766579d802e007c04c579b9d9a46bc2289182af33183c35557979f625e5686f832d1e355e4e30c9496af2301a4bb8578f842a1522bc6c8f511415e2e2b0856d19fd3bde77b9011a0223bfa77bc4d709c63bdabc4c61b244941f683e8f2309ba3c4a83ec4e109be42e214bc29720f94956119848d24a95e1e084813aaf0b18e4131487b8cde21ec47c53058ffa4c1436c578389d64ac2b70c143174e5774b7050f58ffa43d497750738446059c8394297852e3e6c14e8e6ea0fb41f476e8295202d5e0631b847b0d915dfe84a908b0812380abbed2cd086d5dee30c958aaef30b2cade57778c12408abbac6050bfe4082bb9c6010c0e18348cc57718c7209927fcd00b089e3fe2874d0e909c63c82808c4d920215dbe86f84e31e355db602684ef25b5542600a9508aed742f485884051c115c8e317920b8c1e196a89bd695275605042d696c0a25b1ff4a934e1ba25a386c2049136852f0a5c905561b8c0e17ec80a40f388fe03ca8ead19323c6135c8ea51e78df25c8a853d61b05463b4c150961a9d2b3ebc1578e94a0b30a4c82c50659cba029a149d1e720ca0a4c7da5059a0b2429c14b8fa6998f155c663554986b25522984c7fd26115da6769915f053241e2bb3c017004a03c2984c69126115d9677d864b2a455b5e3f586371faa5b5a70cc7ed1c31560e0d785572b0537ae74b90b121863ec422881a58c1a37aa042c0850349287686c90b1218628748695303a6061b5abb1d09321b61d4486f57618ffa4c22acbc1672b2d4e7610f939caebf0eb41d58422aebb09e406e82c0aeb70574282427784ee0afabacc3b100320eac01581730a01225e9f8889726a95d5e0ce8598897f06fc25f57558b321422ba9c6172ae55d4638291c89ed71fec7b555ab8ff65754abe54d18fc61a742d3858122fd51562028eb6a2ff19e423b844486cf56ac0fe83669d6708a4a2a49479dbe115c8dd415b9d66056c4a3845f08b645faa2ac0c929a122560c2968e84170bcc105889528a95d3e121823f0579) (ReplayFast.packedGroup 6 0xd4c20a83d300f22b8c61a991106ba634c6235917972264560ae88c0b227230461a5911844e637ac87c2110fc60b72c86c27505b5642e7f4900f09b23be2c84c4bb2ed95dce120802904e15db60c898ceaddb1bb42664fef8e7a5bb27f6d7732eda3fbc2fd8fecb20f1c3438985f6b1ef47a42ce51ef808647bc1df58d5a02a1d4480c55cfab9e477ab26d64d00d663dc20b8fa131aa63fe4039888b1ab48c4164964d273e105cc7980453206588cc6a564d882a171c1d6809104624b843f087e30fca200c40398ff048248c47d08109249e4c7cad4964d300963fe0488415082e0eb4138802300524d24aff87c980f22b8c6238c4118922f9c113872f030a0d6438287c8a73f4e7cc2a98feb20b1f8428e5903882a105caff5901900e0e62640c355190163fe02498f2a73f01ac024939f012563f69ec8274a73f4e7c20a924f2156498c15a87e3263d63ee0ab9805027d4e7e98d804900d64e7c04958f997a20b9c53a56eb97b20b9c53d564b82ca3db29cfd0ab046201ac2ed925d246209c40118049047e0eb4b7592630fc2201c9cf835f05860d44096964ab1eb1cf43a4835eadd74c6c2ee85db215609c4011841500d60ad4c7a96912b6e498c9278231027e042c3f087df07fe5bacb6858f784e2005404958f584e20054c79c06b0125545640195149daf3b5c26b8edea0ef47a40bb4f858c761cf41ff4271882a412cc7998f70da63e142ff84010c56193448989190c4e1e744528271082a10442009077300a3b3492198f484e30a4413858f7882a471ac7ac03d07796016121806b075a0114c024f85882a10448c14271859619a47c2800b04e163ce20a8417238963c660c8bcb31df0b9c53756d3846204fa768d6d31da15b96c77835f17225b92c77d8cf2dcb5b941ff58ed8a6a1412c75c4bf0b315a0616f809d2d0163a610882deb1cf042c0828448b1cb40cc1659066898b0eb41f581910a3a13142fb58e38dda607ac70d1c530de412ac6fc5c718815cf6b9e82c6b1bb0ad4ab558dbab525f02c6cc7bd2931635e3de901ab1ab3a8c89f82ed1f99634e0c386e528d5634608482de80fb0f2c03e83c8b19f1cf428e55cb8d72594a7dac1750cb244fa499c933053e572a499c9331f6a0aac74e528b976229940438acc97231d245c85087a10e0c547914ff188124a2caa94247848e3fc2c66c53523cd61ce03083a90e9a202c25483e09dd361cc8fc4b5d9dd20f82540cb5d150162d627698b4b1970124aa558c98896630c1e253bd80624ef2c63c67d0a76112ac62c47500e9630e11e92ff088d630605a8479088d62fe2c18176b17b179c2ef8656af6f14ecbdb550d89f25ee2a59d50d08ea0f34008801329660feac5dc47507f562e620c92fab16f11a4a8e58b58dda62ce29a84cca71b4e3487bc315064e43da9c6cf47061e3cd24adc22101924d92088c38b022107562bb895b03aa1a14425938d057d24be1ac892e83ab06b41c281d4b0b71774c2d58b1a3b21b4c8ed5279a4f21c72c57c4fd02ed62b60f6949d03d162ae27b92b0b153028c0e6845501ad629e30786a6afd314d49065379aab25fa22d5c5ab26f162962ef86a6b147185c355436584d60d92c50c5092b621412c4fc4f703f318741e8412ba8020dd43c88722824b04940fc812aa7370e440c2885691bf4bbc27488df11f914c6977939b0a6148b6227922cb13b0e1c98c589b8f1a20f2c4cc3191f6d523e084948f05b9625e9398812b12b201c9315893900e0e72c48c05f311f17fc20494dab11b201c909588b8bb6179c391534f87124d3a981d30324f50d9e1bf8366b0a3201cc28538f8ffa4e3a3f6c7e90fda1f8cad68e72b1130d7439f8774aa470b9c35d87fd2a4651229b9c7fd26e651229bbc5e50bda0c14b4b4ccd86b6306a4c2cccd0e124dda4c1c985130600b2b69d18708ba473a9ddd57107bd43f633a844a81a34eec0684cd98d1e33627a9d8792da531fe63f851d0436054ca2d4247848e28e487e83151ea55dde2ff9776b10f183cc3f86a6b10b17fc30491e0b10744bc89d84d91e7562068e391af08ae3b32c3fc5e50bba1962c3ec5e90bc21962c3dc5eb0bc61962c3cc5f10bc61a9ac3bc5ef0bc21a9ac3ac5e50bba195ac39c8c11f41315e9f292311105095e62b8256b0e3048406940398072072406b586f8c561932c36d72d0f8161ae334869eb003015cc0053bd82425ec2887d3bd12093cae8878f3509ae3caa887c4e309b2443ac34c619293148a602880ea837f06fc0af45c9b0d2172c2e4922904e161a68fd94f310be173c3138270a6df1804a3d936f209153cea7991fa92832b8c0b28b56911317ec369963e86cf0d5c179872f0efe0d9c4a095fa86cf22244488366b0cf48c408a8074b0cb083c1cf48ef8e7a1462472c8ef11c9618e38b870f0bed618636287eeb0bf08ac07281eea627088c989585d8c660fdac1fc5a50b3e30820e1c1c3307d601e0229806b0b717b43915859837608b40f553cdb06a607c2a547aba79a1eaac2bd4cd1b9561561188396b0a7192c6e4585186ba49f2c27d8350bee10f42a5584d8dd61bb4acf584b82ce353ac24c1c50f2e0dd2c23cdc509b236a2a3ec42128fa10a2c22c61d0791607e1d78617303d610eae98176b08301541e8583f837e00b2c1ed8211b8d558e6d184d709ba36fc29a8dc69f77004cab14443896e)) (q (ReplayFast.packedGroup 6 0x1054262803f022e024409e807915c6644462389e107a60eb4118880325c204fcb04835f28b6634cc8b8c34807f04f408b84c5082a104420b840131e6011c024803f2bda0b248e2900505da3b3201fc289238a4014300803e827b4b8c08b841531be045c623811715c61fec2d784bb025a105494680a7098a04f4a0392b5017e045c113938b17ae2d5c60c8c490ad6075483d8bf926fa166225dc0a709734e2c356413d897256fa08bc4c5014e105408b813d2b7e042492784b985be0ae4b53413d822e08c404884150b8e1314053806b00f20f4c1d6985527160e741a987e10fbe12e409e8c43177a311457089db0d924d1406e80e5264e087c25d98d30d6230ca25dc21f31a630cc28e991709762f94b528c2a827b12e408b8231271610541e983ad0fca2f0462589e717b22b9435d8227119a56dcb48813f0b5a03d461295a70a9e15bc09e8b58919b089c05f80e529ce2d623f2c11704620e743ef938b30aa02440538685082a1f946278ae70d92039406c8ab88d930eb4a8c86c905791f9625c811704620e743f287e130aa0d4c9c58091098a029c20a806b00f20f4c1d6822731a645f45e695b72d2204fc0828b5f2f1250144664b5f84620e743f0938b30aa0eb4ba7945b06be2d7c1a881512b912f36118812d0d5a03740729879005a055c5af942d17c52d7ec8b8b512dd230e2466c13f057a04144d98bb9175a645c01646c9848619dca0394032b6e04fc059945b29b20dd417c835e8973045cc2a8353098a029c20a807907a60a241728fef2f12313c5ec822731a640148be8bd1053e0a2c1508bc5322e41b4c028eaa822f12e4b7584150b8e1b241ce83970fca0d4caf684c500d601e41e980930026011402482bd29b24c547e28b5f07ca045c466970b1722065cb2a48cd85ce2f345ea958f119a57d298acacf05ce2922364c6c9097257b426296eb082a029c208806b00f20f4c10e820d041e024c00980450092536498a87e10fbe0e541ba834f2ea6206c28e939f16bd4c561e9839906a62d7c1f284372f3663c25afd8f931a64c541738ace8d9312e4af68415014e104403588030d4663c4049839d0026005c0228049041a084ca6c8b5f0c6e1b2423f979a96bf1e341d693750fde18ecb9644b9898a029c25c880316be5a9c7ae4b5f90064f6403597f30d4a1a8c1ce821105be1fac31b96ff16be0d7a25cc4c527b210542e383d30972312c6228c2714fa563c46488fb2bea2b9a25cc4c527b210542e383d3097229ec6128c430d7203f411495a70ad6306a25cc4c5014e5b9425c991711822e4437c830526ae1ab225cc4150b8e01e425c970b05d22b345de917d17595c2e5348a7722fa292225cc35f09713d76c74839c897301ac20a80a72dca024c0248047002a4d5c17f8f5d0e3e4fec25c820f072d5b9626293d9014e01ac1ff94d58bb65352a5ac60d23dd4cee1d685eb0c760d3cb85934887d70fac3a48b5e898b105499d84c52572029ca8c8fa1296a5b1e715915aa96b200c19d8398a677029c35684c52572029ca8c92311f42105499d8ee923f21454a5a84b926ae3b94380835d27f63d72b26c6ed0e4556a67be94c59df20c5c79654b5a67647e47748fa124624d5c772870106ba1c7c20a84c52572029ca8c8f5ca67701ac2628093002a4ae4053951924621054363811500124cec33a86a72036177c1828f5ca73f401499bc323063645aa98aca4931a629d292ed2870bee19dc16e46e5956a05ac56344c5882a48c4372924f1f4248c4120806b075a4d140c784c48dcb0eb40358415048218fc92e80911f4248c408492450dca08c4970924f0fc64c5498f800931f63ba2922c1b50456086c09f80db243139763ff87748dcb029c918810900d618fc92e8c5f0dca008cb53931f2a9a06f4c1d48898ce219dc98f46e5a46202440358241082a0eb401696a7248906fe7ed82a11d55029e20a806b075a4e7cbb986e51cba222404881bf005a5d740539245ab52493a262c06b0c7e49740118109082a04cc9e78157319209c60048ee8837f008c13886e52c9a1054262863f248a317c99b81bf1dd2630c0045337898a18fc035925d0dca2224084823102ad131613899030dca22240848415098a4cdc4a08f6884e31b9444481092c9a01ac138815302a205340a794b505be18dcb7254b5882a3ba4c04924e84e31b94444810901225934bb9806b075a09c40b9863f18be06d4115925d043517060f385c09e974f64b64990c807f4714a62903b1e9618ac01f94b4a98b010c8fd886110fa63829eac459200d22260358093005e397437282c9273e105420b91c7200a22248e253418bba5312971c06b25c5397614486e52c9a5dcc9cf841500d60eb49a080910212131431f8c5f1cba1b1c9ea887125fe02ec01681bd3012481a72ec2890dca4d0408484c50c7e593462f80912ee64e7c20a806b075a64640168e5d300a493a72ed31f1cba04ccb63591985121b949a08109098a3ba4035863f24ba4e7c0ab8133240d1316372977300d609c49ec82df0fd65bfc360809d09894d0603592e3273e481a372c417082a57fc3724fef85ca171c5ea46e5882a5934571991132322f9c1a983d300f23fbc3728c349fdf59349188415323209c40c88ae32682311cbb68fef02a630b40b48f68a6831d2c1af46e58e6e061c3729340b23359349188271322e) (q (ReplayFast.packedGroup 6 0x8401385ef0bd25114a21931f050a39d4a8d839681d303a408f8995066607d68f49213100e0d7a0e9d2eb30ee0b1a08fc0e91342047c4ba417f8686099a08fc11f25d6265208fc965023e05fc4f889bf0fe60d6c112854f075a0ec4a128995136e275c1c492d72bd6274c2c689dc82ff26544f49851137d047e9ab89c10be600ac9ab83050a9e047c1a689e90be617840159357060a153c4b2811f069a1c7400c9181255a0eb41d8942513e20d6c2a7837f0efe1fcc382928f12ae25140bf91bd134505fe7f193e703ce4e3208fc999141a27fc11697bf24260dfc1cb8a09100e0d4cb3c8a0a81d326844b2854f1f1e0eb41d88221023e03a49ab81f5041627c43d58a0313fe169407e837f02ca0e3c0d6877f03a6212c429881d12b205fc0c3928f140e282c39e85208f5717cc015830504423e3c1d683b1284a0d344f489d11382275c1ad85a501fa0e3c0d681652d25082e0fa80e926ae25947c7802b0be60ccc18381c7041628cc50d85a51349082e4e082210a9e4f2a0fac9651f1e07d407e898683eb03a49ab89650a9e082c4bf92ad130206b44c983850efe08840e385f30056178400c830502e646041a689910e3a1fcc38281f50f5604848438fb684173e3c4c69357041606b44c0498d8b4a261a105d357072208844c98981041617cc2f085ef0bd20eb41d8817f031a146c4c440e9936e25940e38027003203a42f085ef0d52031c4f282e91d3a1a3c4f8411f934249bc08f89dd12ca26dc2a783872632279208fc1c7004e006407589a110060e74106935724de25942a78f8f07560eb41d783b1092a28040648d5b1d523afc69b8eb51d863b2c34287bd0f6a3b542a686e309ae047c1be8a10823f032411080fd085e11ac51f8a3d142e26343fe812321ea06b408f8b5c940308840158021004e00641d683b1145a28845158a0f13061ff42d280fd24f60e3c0d6811f120e28949cd9425140126864d0896493b3201c5eb49a193424bac4ec50d586ce25fa4ecceab1f1e0eb41d890d524264d5c93787f10fc2201c4e889e513e227644e089dd13d2169407e86b92b021df41c781b3045223ec48187dd103a1cb40bf852113ad435675585e10bde1aa41d783b113ca27c44ec89b72d3e1a3c86390d50a4a4382971c35b28d14a7e1169438873708b41cd528d8aaa289a8d8c44f23612686013801901d626828fbc9ff13022864b568a1a9d9f1f7c1ce49a1a0f63e3c1d583af139e61dc8d1926f092a26840648ec32cce3b3a8d1c3af0762393a89cc6b92ec141ee1d583af02b6273a836c5e10bde1aaa4d2c2f3135e00ac00c899302e606140b283552d1e3c324d0c3af1342267c4d5944f13493fbe401968d253d3f860b5870910a93e3e36383ad075e04542434f45842a083c0f64eab83764f6a463c115118d39d68fb9212984b0ca47e04bd786ba0e621a6c35d0e7e0d341078f90910b1a3498242eb9f1e39d2088d139201a0c6c8b0403f807e044403582eb17ae042404d48818f165f5c26642eb85d600fc04d463b9e8a3f84196917285d700fc035811114e2493c01f81111d5618ec7d0807500d64bfc53897070132011c01783d3318a22d4afc8119059201e49c58c25051209ec1758885110220d443097a30d4e17e48fd8fdb1cde3be47fd81c90146033a612d54d240e2ec46128bbc8c7744147d081970c7601d4035950330ce18e453897070132012c755933d249e631409c940f271628e4356815b240e2eca755c06b30292f5e9ec91a305bd2e363dd87b50fdd28e6bab859c916b08c47c84111807e044404d489988ea10da205c6f10999084e3648c40822300fc035807907a6625404c8a712bf2011c0248899116a4e2c5eb840b171a28e43fd95f511fa3aac4878213181a2d242b5868d02213aaeb048941270928e65c6822718962d9c5ac440bab9206e4a6c42139472192c113840b04262b9a5ebcad71832306c5eb8bfe971b2b545718ae5171a2ae245ac4b9007e2264c4a806b01320124538807907a622d49038c25977e2f045668bd7844e28e231dc63b0e92528244ccbd1007e625403c83d3271649bc6228c43180e1fcc60b8c410c961aec346840b11321b525e8d26f17a92f361a787e125c122d645a8c08971b088c51c4b5f83825c2251cc7fd0c96579a466cb492c5a2fb245ad61517611f968c191c909c63da23e4d8e71ab513162a9856d0aca2e3225dc56f04464bda208c13931250bb6afc8448848f304460e93d11695084e45a967c827b15ac2b28c30814f28e4123403f842604f401f80a7082e01ac1d6938b2a321ffcc4495ed01261a943518013002a005c02297e129b20e74be9820d06064a7a109c03f027a1ffc26280a7082e01ac1d693d91f0a561cbe986170f624e2c1ce80930422084c00b986124b904f601f84c5014e105c035880731120bb40498013002a0114024841109760e741068211027a1f9c3f5873905be0c0c1ba94d8827b029c20b84c5007e201c1768411097601ac0498049008a0af433b813c8d9329dc1738bd4897757b4a6b9681248e1cf43b681170c2e1aa2208c03f100e555a176d895007d04f680d876c822f19c433987ee807f1314053841500d601e41e983ad022e04f401f80912b6e5a444f08ae3188e64441768231027e16b4a2d8411322e30d41ff98d306a64ceca6b4411822e10542e387c905db) (ReplayFast.packedGroup 6 0x22dc21797af264921e61c292ca90975cac47e480da71e24d22f9c4910932042c24345e98d7243d22f0d3470b2912d60649592887310e47d844a7a0e2416221cc4391d0a0a84830443985160a5474b43d99dae3ada1d8c73f06950ebe7ca8de4875b182430191928757488c819401992ae00620b6c5a30b4212d2015c00f118610ea010c60d2a510066015840107b2008400c809880570f640b6802b075a0eac1d783b123850ebe75583d90be617842f785e9075e039409a89f70b8e154c4fc43afa55a0f621d5c3ad0056079c0b684390be60eac1d784a7064e21047a68f5f0c1a113c7bd950109a247ba253c3ad07b2456c1d8c13525590eb60b6880d07560ebc0b6852b087217842f786a707560ebc29585250f7a0ca41d583af10964652015c02b075600641d884a7075a129c0b6843907b200ac013801902f6210440680eb026a456a420c329064e3df2253c16d0be60eac1d784a710821494a80852a908317842f98723004e00649c580ea894f05b401383ab00320ec42538501108203ac9c585f30bc2625438e48418bc217bc1d583af0a561ef4353480d87560ebcb81452ba84225d48bd84571d6d1496bd3898122f6115475b44a7805600640b943ad82e614121d0cf9921d505b621c83a107564524adc88a7114248cc420889d0e9a010c1d89163075a45440158021004e17a400c84a702da45ac19184d7065a0c5c8938a2321de546c27f8591206e260c2a7858d145e2034a9b8a2a82db17cc2f08525145e1c8c38e9459145605b4755928d22c905b626886fd038e0ec48b183af22aa153c27d85871e82289c0a4816d0a56089c9f044a78be600ac01085e1004e00644cf84a722d61494391975909f63d040b289828a4b0ec48b183af22aa0eac8a4879929fe45a43de9165234647d2253c02b00320cb40b98f40874310e41d0830f064e06941d5801921f255747a643a188720f64015802100320ebc29283a106520c3c19391bb2202129c7af452587b200ac010801907620ca4187832723ae44347b984a792a605e495684fb0a490e8621c8879046e17cc01583a107560eb41d783b106360ca4187832712fe3d347158f3b1eb21834adc8305060622744529347284a0cec3a68a27144a3c1c253862d07be10c442c497f8a9e17cc0158021004e00641d683b102f2260c2c884fb0b1a28bc88b8a2b060654dca128a2490f33aac8fa83d900420064187832722223ddc4a992ad0a4b617c4fa4439931227d44c485251fb60ec480783af1ff60eac7f4802b0bde006421c8e6f014621e441888370e9e229c1de85cb1bc625fc80948798072035ca9f8ef88873262421c8f9b0a4a3f6c1d78ffb07563fa42f985e105723ec480b86050cce0ef458b88a10f321e8491990190d361c74af4866f8ed26402292c3ab1fd200ac00c803d008239bc77c817303b6079c9ed9013130e289a21cc989075e3fec2f9802b087221e49358361060a3f041b18fda88730ebc7fd866f01520ec480783ab1fd200ac2f788a5245610e4292901312fe0ef41dc803d09a2642ca458e6e92ff18244bf498987620ebc7fd83ab1fd20f6401385ef089a113c2289013202e39bc80295db026a0ae44c48fdb1f363be4c858041131a49ac43c88a5077e0cac4bfc97f203126361d78ffb07563fa4227901708a239bc80283d9004e576c15c8f9b1fb617cc015836106c60c147e04989804e0064a6e497f8c0a17fc80b90150f7a629a4bac44f12fd0f661d683ab12ea0f644e34987875e0ec47fd8525201d2606226845b1d8925fe22e8ec492eb38c41ec85e10bd2196a4b6c31b1c4125962288e9692af178400c918090f71814af7484b9dbe11448dd47ab86a65fca2cbd0b1089e430a2bad85501d5141e8f480ea87b30eb41d584270c865d7cc3e89e5100e03a4909897513761aec283848f271627741ec96528a0f26544e780270032259407582e701923a5a1ecc9cf0d1a27c21b3c62d2e95082e78291951efa13648eb41d98aa6232a0e9c3832421047e114930481d303a408f820b005600641d683b10462074c9ab817324de0e741cb880706a60d9c4d6896d135e26ac0ec8705044e5094ad589a286cf08c41ce87e3263e09ac2f985e1100e1c743f8926f26ae0f641b38a43148258d44c743d987160df450d4367a6ae0d9c50d8a192e2626021b3c2230be6178438e83ab076206b444b8a4513260d9c0b28507258d0d9e51b85f30bc21c749ab83ad07620d9c50d8a1313021fcc0b5835b043e534c8fb942514290d9e2f9802b26ae0c141b383d921aa264a1ecc1ad043e059479a82f3140a28343bf87f31fc10d9e0d6838f0be600ac9ab83051f1e0b242f08019075a0ebc1d8942523023ae41b3835b043e05947b38d5507b228cc51d846d2d250f660b2821f06b606b43bf87f31fc2534c51a43678756029c1d68eb9051217cc2f085ef074217a41d783b11326261c56d89890aea05ac795901107b24d547ba8f670dce183443d41d9933a26bc1b3899883a700ac00c81730f5607641d883af268e008408482df0bd2099c45a85f30bc21c7442581d30b2e51b492745978bc217bc24786a90b2d212e08481d905be0064aa581d28b2f61f41d583ad0762108428281350b2e41ea3d5c231004e17bc142948e84174e2c07441d3a8da204a08fc0e90bc200648c0811f01ca074a08fc22b0212)))) (q (q (ReplayFast.packedGroup 6 0x47fc35f848482bb057437c9516a6770ad4a955333a8a6063c26753278a46133a96ac60925a920be315882ea64b13eca4553238a3a06440bc52f3808e0bba96ec78d0f854b2e39f956898bb08b47844c53996e314c62e4cb7ac3232da964c449088e19f42a452c790ee629a962c21b036a0bba961d7bd0e3501ceaac8072a55b55649d750c1aab2430275fd5591d7d045eaac8116881755642054b8daab22e32755d5591d5531feaac8c7ea54b5564c305157aab2455a946d5592f954a26aac96c48de355643785287aab25eca777d5591ddd49deaac95aea4d75564ad64a8baab22a2a379d5590de5208eaac8822a4bf5564a074157aab2055a517d559145d4976aac927692c355644b0486baab221aa92dd55924b5289eaac8a269157556445542efaab20bba041d55901051fbeaac87ee8437556410d524594861dc291dd55903b60bba5ced55900e60fea5bfcb9d16fd488e09a95d6a43301a499852118bce177c32d51f78c5a21728fac86110fa53828f9c4230c6619628f7c5df0cb1475e2f38720a3770abc22e81a4a34700f41df518d881220bc49d516f8bce4cca8b6c01127a5456602984fb215d455631983fea2a3011c0b951498c6a196a8a2c33b06bd44463258b58a21b240490d8f9aa20330742aa8c14a1ff061ca334b87844e0d6cad54b7f998e2e1c2aa8b7e998f155c2b78cda96fb2df42b48cc696fb2dfc2a88b7ca1f317b42ef86aaa1e3186435550d5988a1c146214efd802253c2286c7370a190ace77e832d0565431600991f2a18301149d7507ba4624f92838c4f3259d1d063a081910a3541b630887692ae5419606393fca0b71aec442505988be42da808c8312929158e0d78562a01f42647d2831721053e6e1148126896b15b425a4f99896e146a786cf231e1a0c5c7734f93a0c65f9a7c7c6110e4501ce03990fe9eeb195432985f69ee71ff49914797838a1e5ca3184cb06e93d9e05d868105053cd6aac92a49e67044c0164f2b937e210a793c0e701be1ac2298c1af044614c2783c22925913c1605795788e8314649f28741060512ce0a484b29daf013476ac14f03b605ca767c78b0f813b2e2bf85a7041e0672442c56b11093b1602a815309e605e2412c82506cd3b0e31a841f0cb53afe31b97cc87c718b403182cb07c63ae64288f548033006492e4eab80324912742c019320d3a0600c972c9c9700649ee4dff8032618a6fcc0192799378e00c98069aab0064c364d378032613a5ebc0193069110e00c844296cf0064c1841c38032070a5b1c0192f812c5e00c97e2956f006486041b5803206d2522c0192fa9290e00c97e0948300649a44a3f80324e4251ec0192b1128ee00c9598946f0064a38472580321c9251ac01928b528ce00c9286945f00649d84a2d80324d12515c019251121ae00c886a90ef006443b4a278032497a512c01916c507ce00c81f29447006482d4a2180324862358c0190d6100b600c802c8bef00642fb48b78abe1ae434687f50efa22dc4ac87a694370dfc48a4a199c9639da50bc0190122636c09f46f58dea14dc2674a1585a60b048324a13b1323e8a1ddc03d07751eb611187ac93ff177c4ff49f18fea27c2508c4513035283e05796f4941b010c9d04a0b8c1a5dda504c7392fa5281e20694b2940b015cbe14a0380320b2437b918c94030e4491d42d58fe60b523e6c2270f99048e11481228f5b1fdc3d649ff8bce5ad24fec3572c0527e61118b6693ef1fdc55b49f5844e3c9a4f9c2271e6527c6173935893db0a24b1949e987165a0a4f2c21f29cd27862038df893bb0e3497949d78ad6568a474c7fb11d1272e2b9978a938f044c6ff49bda5fe58aa4d9c10b10e126b61228241030a061c4de8b9113a917c60658691126d0a2e2f892eb0515265e3fe89ac8697083c1a8428b869626cc12282430be24b0c4cb97670515259e2f889c72716259a4e3c6f705ce27f22b1c56327e5258e9cb92ee8be3258c4e389b313c2178c2f88963138e1aa437b823f04860b9482c499b845a4e224b1c99b24de276c37b823f0486258c4f089ed05ce08a435d89cb2b26275c98249cb8ad6272a4ebc685017e0b124cdc6f7047e178c2f882432b6a1aa482c89b2932f265c4f983871335265e1bd837d132d26e6afa88ff128a55f40c3831928cd1bde4dc824104861bdc16c82a18fc64e52147c7df260d0a2e11f824313ae0a2c732828f1f250a2e14582a11d01275e11f82432811274e8b78fdd062e43c24e8c78b0f850d2e11f8243138e5c5415e434986960d243f09864939f1fd434787a8938f08fc121938b30f20afa1b8c371041a3b3c1b949c18d8e5b224dfc0190e2a1f9cbea95869377079c058933e936f32cc5b98563196126be01b8b1692af15342a3878b0b3917be74990ad08ba431a013c19b1c110066013801881d318241df4027851241b407489570512009c2f78283094d26b6114936493571ff4a33449d8e6e12724d2c6a7057d268e3f487c293431cfc1a7499fa1c248b4862499d8fce1f0a2bad1e90ae926668a29159229e11348b646518ca202324cac37d1d65127624e850c8db30ba436c499382ca560a4c8c4010931263e96e85b4931b200c970498986a60e6a4c3c22b01ca5e1a4c1ceb301920c744af4981870e3d024bfc22926e525d611396b092a750343ef9212919f08a496248b7919e) (q (ReplayFast.packedGroup 6 0x15a4b5f5589987615845aa5587a6f21c6aac1c57716a9560604e90929b1f012c6c746418e8a1902103c62b040e4fe2abcc08302ae1412ab4c5e507fd4f8601893e0a0d7180401a9656a08f176c2f3871a9d531834af24e83a076113c823429d853a0ac414d8e82853b3aa414e906aaab30a2c0165557849a187c3b6554d8c3a0f32aa3cae706b6312aa9fc077036954a63108874a1af56c486b5505a1ba0ab47d84e859d0a0eda4dbcb7f136d10e604e8438aa0728d4ae2500d813a418486e829d1d2d3bd677a900d06463dc2a73d38d101d110e28484430b3150e652e80871691320653d808718152c1e583835b19012c1ea1c8b06a9cb144c3f747958f2a1e447ba4e73a4d639caa70cbf70efe3112a6ec615247952ce3fd87f31a29528611896e0a92b14141058adaa91f4de43788504a8ab376ca2a8ec0a917045c355547582a617528dcc44d237151b63f587e30ee151a6c8a87008d071f9c3414c0395aa301c5a495971805516e521876ca89f045c3544ab781b62adaa1cc35716011a0e341874296732ce40b28b9ea863187c12453dd8c2e4d04354536da51203c297eca6906aa29220ccc01b03314a96378929ca49701cc1fe5173a592056a8b8c137025e086a8a7c7430fdd3ab600d8eaca2532b5c0b28b4aa1f702bca8250f780e60fe2840c0e1289d41d6c75802ca0df1ffc7775069aa12175281cc56d13e9409e5a5889717dd3d9601f84209ea33cd41334f058446088453b434386861fba3a0c81b0e813af633987910bed3ab600894388b5716ac3a285f69d4b1cbc1ab8f6a9d0f43ec18a8f50901f56a487b880f203139f62f682849cb3591c98f419b83363912729c04f1bed39460ab929c9c975bf47b24e019ca239642278e529bfb138c270918e87f73afc1fd47478c3623c23a1c7470e8617da6eec1c30a95375616486f70d8a1b046ff83b693db1ffc16486f70ec24a9474249dd8cfa1fba372d4752be50f1e028943085531d843b387ee854f011478242a59bea40542048fe88333008c0cc42a3892a10a2148d3f709290a360908e6e837f2ad43728ada813b0a240df82a313ba02741468615249648f40098e870506179432d428d837e0a24855809d055227740df828924e20a3414889ed054d0a361e3809d055227740df828924e20a3415289edb1ba177491e409d837e0a240be8289051606fc1518ddd013a37544ee89ec9bbb06fc15198cb1baa27740df828913db49c44f69273054d02760249225013a392c16f801d25f937560df8289215637544f6c2a3037e0a244f692732156204a6eac9dd037e0a24938927305490aa61519616854f0aa46ea42a5854e0a9475e8ddd08123b8a146c28d054e58c470042919bfa39f4752840905210aa675282a91d5a10247534ea5a2e210248a7476f94861dba73cc0cd0196297a151c1bf051249c4939824d215605f430d82a285cb0e5c1cc821126d90a46148906e85c72e9cae442a39d4a10041718dd51cf20b9415491710546453a700c28d054e409c8408e01054641d26fece25052237f273ed0690522453a6eace2505523752172cead05463a9a171c2a7054a37747718e7d1d7a0a8e15182e505c539e673c82a920713ac605c84369d4b06fc144817d078d3a8613a852a878f0f1ca2d81bf05122774743824b049a004c02985dd18ba0a124eecea5037d0f1e1e3960b28b60f1c93781bf051258bc75897f3072e0e64b4e82110fc6201c1c682dd1f7e45cc75089dd274644a24eec38d0552031c8b8875114f2277453b51738c36551a758c1bf05124cb47438eb12d3a092c12680110026176c2ee951b1fde0a12758c387037e0a24125824d0022176c30f826713b23efc3828eb1055245ca752c289265905fe31e817e9d433a8415382a51d4944a69ee8eac8337066c7bd4ea19d420aa489443c7851251b4a2d8231271651a409d86ad020a041c1e38e86a8e3255c2ca546d837e0a24939881328d306fc14490aaa8b706fc1449272a8b31ffc3e0544f84ce06d4a22ca21043550e600e8b62a7a307940ef821a853f00ccbd841bfa8720a7c0df93d09deb403477a5439853e3f6a151c2e305d256f214fc2a3053e06fc8b4542d8332086a79bd12b065a3cda0dfd3d3037d50860348a7085fb0bf42fb540f9486289aa04c7b726f106fe14493e7037d500e243849481db014407653d3a7164f4a9fed3790bed3d6e2ff8f5a85c7017c31580370bfe0b8a9f9c01527194f9eb3780ee85c7583432682e32bb14f8602f862b29c93f8e1928fe2a7bb1d4475853dba3d203ba9e9c2890d594f461539016837f59a40df4fcf82a200b2509cfcf14254f3630e84f12c99433eb1e90ce93432084180818f1341429e19083251f6d3a568538e95219d4f2e0e18548a7635f6432e53af97ae15129d0c321064a40629cfc155033140361908325201926864d0834f0c62195a84bc7a50f46474a843d0a30656437a7e7c32d210d398e7e78e63212d42ee358851a9fab1cf47ea43a9874a0ea485d53979bfe49129c8d00523920c5c883538f865a45aa9c6c6f306054e265eb854aa6eb3ec478d831521094dce77287cf247d43dead4832d21ed4d6618a832121d507060e081bd00594d56278984496cf2d9ca195349887a1e4cc1b8486a68b186400c533d8a2614dc29c87ef00e65ea2038c07100da086a37cc2172406) (ReplayFast.packedGroup 6 0x5e6c1a690c9007e0bb46ad809d30f65b4c08297892ef1356e04e934b200a5e6c0d2918285db0d346ad834d219200fcb7b934b0842493c99a85e527162ffca6a82ec9e1b0544bad4d5ba49e48621a6c5c7069a4324327c04b012601a402d803f28fe5bf404d840100f24714821904b200a3b348cf955b10be21843ce887d04b218047aa864f06660b24867434dadfa43241a68d5b2f251e56403873f2d1d0d36bcd96fd2192026c01f84212f0e0d3432990850516201c90991511e1a1e543af811714493c369ca84808f2b0a2c2108f0d0caa1e5420097af0cee59e2bd7c6530caa0a2c7ba98a7281e31b49ab97a785fe203a3cad5ed21f223c4515434daf0e026cb7e90c9007e1084842828b24324a9c39f97a7142a201c1a687ef0f2a455abd3c09b219200fc21092a72f0e0a2c786c73f100e0d741a68f0d0ee21bbc7ba578781365bf4864803f08424314bc3828b1ab6183c95d9788af0f026cb7e90c9007e1084bc3828b218a5bf404d803f08425e24bc9c2c72f1702745d95789b0fe47bc928988714765e64401926b057a3d743c68286af0f027495d860f2ef30b1c5d956fd81360124951824f2df95ddec3f9798aee73ec40d290b09e1b1cfc08b4dff8ece37fa509ca131e195d9e35687ff29161db2bafd5ff2ebb02745df5759a1ba430c22b8e96aeaf433cb4948898bca222499a476f8d4a1dbaba7c56d16f15d2eb7f98a6ae231ffc3e156f58422121ab52c74317193eb672f8fa908a23eb23e4c7c92da545f67a596f4a19f5a948be5079a19e41e29bdd71126f63a72b96d8491fde39d42cc572bb1ce5b4a83aca091d0102f60e1854b017a41d244dc89b0fdd5c462279710ae2b5b2422484470f260aa2b89c7f912b55c4622b8e8eae1742c474b845d21b94aa613d92a8ae134bfc94888c6ae0f5a9c5b195ecadff17942ee865a948357e4aa58a40adfb603404956f5847a6124a5c56eb9ed23b340e4915aa2fb2f9c620917d15c55b9628f8519032262d2b62ca352da55afe8518e9703923c6ab5ad0a305623a5a7b3cf67052d47be2f391ee897b12f49d756b1a1be42c426e90d8abd71ffcaf55487a50e5e62312c625290d5ab604e8bb0a22344445ab56a5a62a1b248be8a692d3f0b9c5e2569d96ae312462087ad17f1225e5ac8c431896225c5fd5693add6311ab03cc3518923104b038ae2ac7f28f4242548b8c2e1edca4555a98bb6605a954c25d0bed440e2f698a4a10b00549544fff8a1214142bf84ce89c345ac7a084e122c926f633b97748c7f48c431f89bc855702747d88e970556428a7fed0df210a0c6478d4feb89a256a27f2d0a31ec7437c1958f1a9ce33ffc88183151ec539ae300963e9ccf39ac7388feb08aa399a738c44d08a239c2735ce6b1fca116c7fe4dff8ec2045c6ff56918892177498d508f813a2f045668bbd28462ee24b2d0c312ca42c2745d08f1d161144845568f86ba5c42ac8c20f03d14d1614593448a63155c29845f18ff617c2440c787110100661458018a43f027490f506b880e41aa963c673258d331e2b68cc68527027414949ff8bda27faa59c09d2b2128ae1458a2aa0ff014c83f53498ff252ca729c2b51ca51afe35f9348a5bb200c96e52bf8ff64afab46c09d14195a0e20d9792ad0314d427585dd0896008c2ef84cca21f0a2c2fb402b874e00aa12bc23904ad26e601b910e8be30d6c4dc42e985d217c24c1c56d130550d63fc94349fc30e2c7f048818fce2202b3fc675314104ae0dc812a8baf175cc3940a584760292b1fc09d2c7d1f363fd87cc8db31ff436c43eb87d64f929efc37f27bd4a1e3389286947f091451f56798872460c0d29004aa0b07940ef90c09e7b0c9c1948f3ca9e30274a8290a2a4870114a78809285fb490c8e341bd837a0bf2b34d18f232a13847a65667a6fa48fa79cc5050a12161c2674ef59dea3ce2b2bd161228e138c79f5027a04e305ab2acc1b0e0a3072b29d5f72b453f0e19483131f85593644e83bea0ff550c2ef918099f316742cc85390a09325e85e8fb121b61dcc7044c85a0fe391c8f0919520ae5de486f4947928e478a465cd1319f232144658c96948359fc52056478a9a13ac9c4563da77a424ab1ac61d2a5d413e7e694b5225d0bf614582fd06ed3a0e741904ea04f409c60e524184d24e0492042ed85da356a9f9d3f3230158ce7158f411fb60c5487756319c623282767c7c71d9e1652b17c7f30e0a1d52b15cc4507162d5217ec27f05fa0dd2809d1d92026469c3b98e40ac3308ac2c381eea5eb15ac97a56178a02055cabb561582ae102ab05c2bd04ea149297ac7f725ea59f2425c7f710964bba95ed7ad2579580e09c8131043516ae2d587ee9427058450947ad870a1eb209fc13f1d564db2af7ca432fad57ae521945b2bcf1ec43f755e58172111aaedc07104c93ebe7d78f19065a4342070c0db01c200b2aecc5370b2557160ca8ab6ab731e2c3f74aef95fe15ac577559dab3a56e2adfcb9124625092adcd23128a60fda83dd07b172156de6068c070ade2d22adac28b03de07c402381b481a300f406883baab5f154c2b68b52ab5b036c07095a2ab0715acac155a98996082a1b9c377037a4e341b955a3944200b410d815906a150b65a48ad5181a27a46034b7da4ba50b22aec4c519ae33242ae8b80898b13145be5599ab322d2c2b28b4eab33))) (q (ReplayFast.packedGroup 6 0xeba04cc35300c6431402595f9091e107c09c801b283e041401180792ede02641af88070eda1ce439e96a916fa253c05c81b7099e1414643859526d5026602580630036507cafc976f218a105409c97972a324c6c2ef8e6d27ca008c28284cf0132253a148c1172885026619e8ffc80c7018cc2a8291200e5e948a8804b00c604c409c80470132019c92f839d0fc2201c1af90a32bee551483f90df06523ec281dc08302f14026c49835ea00f018c025808f0522011c09c813101065562665c303101d321e6438ccb163e59246644f8dab6217b4c5942918522012c20880629d1f5be49ba464f8a0a1424c5085352a590a460258291282e012ca0a82911d1e193ca3c8f8d0c2e1c8437793748c9f193cbb782911cd93a3e14880631d1e3fce9c5871e9d1f0a44bb78e6d2ede012c031848b052210dc4b28c108523012c1489635009650547478063052219f47c6d0db2e163b4233ec67d0c2e4e2cb5c4e8f852251e40258063027204c4200841b0122023c747415582b2055410d4e8f875e19f428081572ab10a46148824f2f2d0a4602594151d1e0d7c282976310360a441dd8ae49da32ffc60c864b18353a3e0258063027204c4284850502ae193c768970b1d1e012498d80990bbe01ac92e93e51ea314e42674e8f8a0a284c7478ee49da302440479797047e00b2747cc5d1d1d3a7632590da80c7012c145809b210a106c0318047257255548a88093045a019c0328a2f24be07748f4839d0fc2201c1af835110422fa677284fe819f1664abb4063a10a018c06796f928f24dd250ac8c73186631c9ca467193ba112a1ddc35517d10a4678790990632420a067c04b0136106c148970b0096026c20d976f1822018c025809b0836141440d8a130522018c025809b082a106c20095d7210a012498d80930bba177c03298a1019e201c1db97dd1ffe500a067c5050a120d7c41497f323d25c6c067429180c6012c04d84150836193c1dd858d0ce2635cbad82908ce319cc338985b05525fca2c6c8070516510c2f286710cea37fc414839f2dea12521ddc61706be19f4bf99278875f3a5c85890dd23763ec2031c3af142a012c04d95d731fe106c031871f25d65c2c7474063942a012c04d841b077612249fb858d0afe111c0318e8fa2523c6a1ddc4d10096026c20d970b00961254234809b082a106c2008e97216242f41dd889d0e9a0f7c81592b3240e5de21d7c04b0136106cbb78a15075e39b6b858c10875f2854025809b082a4f9420d8401210a033c7ff85df13fe4c6c50940cfaede125423480cf00c63a5c85890dd21860ebc1dd4a158096026c20a93e52bae63fc20d90852a32193c3e4c617051619f49fb9279092a200c3d8839d041a1f249ae87211fde43e49bc86c729b11f26abb90a70a9519f6c6b87bd2681193ea8c97968bdf3d4484945bf8b7e3a3c82c90b28b7f16fc22c845b1d3916fe870845d1d31033ec5085050bda10f42674063a6f617ba025c0cf049e012c16390c928fe5d7a025c0cf00c619d430c91192192033c0319869009618641e885bf0c9d033e03190c91cda19f492780cf142a1f24b1d85e50bba4cd498d82c71da219e4b7e4ed1813a3b445df8bab0da641e250ac67d2da6041406780632d2228527b2cbc11eaf0d6c5664a159cda5e4c864467d9cda432401f8063218a3d5c9868ef50cfa502c4aa84491e96631cc3f8807142919f68648e6d1eae4c34bc946798cf219f492d987e9eaf026c7b290c89deb0b1caf64eb592824c540b28a5d05ce2d0a736c0630cea5cac8428e6d06a6018c33a951923d25fcc8a8901b1de939b603186752e5644d404d8401218a0a2c03186752a324324736860f1d6a460c21b98a716065e24867968706ba0af48be881b04163bdebc390049d6b4a9c1ae92ba9cdb026c20090c52a32432401f809d00c65e4487e843708d2433ca0596791cda461c8ba8fe71d6a40ec9dd955a9cdb10dc23486751eae40247368ff31f1a17fc01e845b07be401c3a695b131ae227477b83be9eaf10dc2348a0d296a217c3a68f57209a116c26f8e54a09b41341ef91a09eaf10dc23486752b62635c78183df1eae0cb48d25791a192018cc78803f218a502c21b5787813a52d2badd68720355bf6bec987f0f915bde1ad96c5a62a2b8ab47c6ef0e4528560349219142a0bb2b43c6170e1a0a2c7ba8a3d2bd550c602492a328624c6ab3cc06902fe4cd4bc894d52b73200cadc5597b1da1422a21c7152035429e853967ea19f011cc7990ce98db1c8c636937893bb19e44ee53958a8214028d7cfeb101d433e842804722a2024c0329443090942fe3c688030fdd429e33a901b0c2e200c38887b1147a453a825c4c3319d3d9e1448f6691375b2444d41a382ca068a821c04b313d3c5678a90bf06564272264c5350991338e5938b8399ba338c4f48b829eab4d0480d4f51a14e3b9c1918f229ab708ac7844c678346089cb434889b0b6406a1a6c1772b2d0bb67778f5080c70d34c4a8062819f042cb694063869a046486482ed049e51fc444803f013a471482590051d9a467c8d7955b0472018c051803b074a217c432880b106a051406781c722a25baa444c2ed069a319cc40861911124462633c34d21920bb4a3f824f013a493c99a85db0bca446416395ff18cd0bb6864803f069a0bb411f804925461084bd296c485db) (q (ReplayFast.packedGroup 6 0x1e405e8241004a178c12285f51722284c4f38971135a275437e871d0e5a163cb8289da817b0124047803f026a01140968eab2a120124047803f026a01140999273005a378c0579289067a0d1405e8f9d094e2eca05ec6ad2916284a04cc09d189e2bea031c0452e0d012ea53804503b607849564049a48600fe03c804b00c600fc0248099049e5a0c20d941f1d8a026cbce95f92f4a019c8b6813930aa28bc1a981dd27ee146c1ce82c7100e423a04cc04b017a107c04c40bd8092011c025809b2f3a57e4bd2954b026204e4c2a8a2f22a205e40ee81b9073a1f84403835f2ca655145f440998092011c0258163013202f409881392075058e025880731fe058c09c90092fb1058e02490852426454205ec04b00920264098813925e647a402580490132023c09c81310106123c023816100f20d4c05e823f21565464016926305861fc405d852b055102f6024804b013204e409892f3011e018c01f900902c60cf473a8047017a4f941a9821525d6020c245848f02c201e48478f5324c600b43f895b52c325e8c13c854f2a260aa4b8181d9119610461bf8bf683b34e145678ad915be076456942a9982e4e1456b4163827204c4023828b258902f6120834125890266024804700c60a2c86290852e0e4ae4049915100ce019411691e92426497c10d835f0fc21f8cb298ead20fe14e2024c0990096012420d985501350266937804b0092106c04d813931260d4c02580490836026cb418063007e093c03c835f27ca5e8c8474091900a200438f4049a4de0124025841101310126024835f0551012605e80991fe602f404c80910cfa4b844c687e1148201240b1467d81324e2c02580bd282a018c01f93e506a601e4354880f09963faca4a8c2f185630a4b3d8b8681230264c2a809927160d4c04c804b00c6505405e803f27ca01e433e8f5301221aa6a8c967b23c2478c36996068123122c0478091101e0cf47f596031822191c0e195e50a490ebe1d78ae08b1b141440d880e8a7353641b682bc875f0ebc55c40bd8096026409c989301790aa6c2a809884fb0d6c56a427984f24b6205ec09930aa0d7c0258099027204c4031803f27ca0aa411f80492156546498d94792716177c282850902ae1bd426785390a6a3ce47ff960324ba02f4510826b04fa14ac81342a980c600fc04c80790b1a49bc1af86a927ca0aa2364cbb10eba2f02354d38b2682406c163467d86a601e4847458d86be018c01f93e500960264282880f067a3b9491f81c52c050bae19e880e85530d4c847409f8676203a04cc063007e012caeb8099013e1d2ca1892832bfa63fc403839f12c2084411682df1d6a3d3472b8f591ef20bac77c409f813e0264154858d2fe61c7a154c2a900c51636bf98163acf6450c9d08f7c813f026402595d700c6027c0b19431250657f4c7f8807073e258410882df1de9058e04f84d10132026c200806302c651e40db82c7013a3d5c7df43af95a658b45734163813e026404d806302c60aa698d92b305ca5a4cb7b817482c7134420081b727420b1c0b1978a813f026402595d700c600fc04f858d0491027e04c809f0c2e5fcca6341b79f9a5e1c897409faa32026402590c500c600fcb3f8829092a231caf69693013e5bdc75a8f3a813349bc04c40d19c02029e725845708ba3d2204cc0a70132012caeb908500c606dc40382a90092546498d94790126484c2ef83b7253a3ab41058eb501a10aa604c88070096026caeb98ff036e029c84290c500c6148c3b096f905520b1c40383ae85531d8404e97072bda5a9c01782c905524de494e864f284e444c63a8e6b3215193e30b81170f621aa2291c3b729cd0ebe08b88892d0e1252175d4bf2ab506de04c8063007e5f441079892814f0264025809b0802575c84290c500c6027426880a728f21d843b398ff2df206dc244971505220b1cbc597072bda0ebc175802f059239aca5a867c836f029c025809900c600fca3c90c50e1e1c5c3b38761051612541488a3d0552285477a40a78096575c04c9085076e142428280a7100a15fcbee948f099d029e025809b0a0a026428495d7076e13442009085218a018c01f98ff100e4e34bee948f099e193c24a85230a7211a42438211255a00bc0248ef1014e17fc1df9787113a28640db874f08a25ffa04cd26f013119f63698e86875f39c41d7844f08a23b8a1d7ce712332115c75d409980964314842835f013251e4031803f27ca1f2424a97930a563bd49ec98c306766124163970881a3519461640998132018c01f835f27ca421403c80d10092546498d92b30bba177c94e820b24de012c031849527b2304429581631d6a08b48ff92ac81a349bc06841b79de6400c18c8fbc81a30d7c9f291af06a62b6c6178c2b284630a204cc04b0a0a126c031803f06be4f9484290c500f2193c06895192636177c7ff8495118e5a4c295809881a30d7c9f2864f01a23ffc4ff880e81a314242a7850506be4f941a98495118e57b4b49809f101e48fc2c296070d923ad49a48c672629027e62e94d881332b5c60988e3182d018e031809930aa431204cc063218a012c09c95f900360264011801302f2454426881c70916100408c941f013e0344ada89650b0e544cb8540d19d2e034485840998096018c862801b283e57e4200809928f206dca3c80231d1d06de45a8ff30cfa) (ReplayFast.packedGroup 6 0x37d23e4d7d9027e4e8c3e4928b12da37d23e4c13f0ebb5f643ae8ae114921f2456d82290ebe1844b4c92110cb62b8c45587230c6a18cca24878d0f16268447d8ad315be59841d8889106f6253448a8b0a8f9308a4321871515ce1fdc2dc890112222b8c04e868f0dad1d769d1875d0c225a64908865b11561c8c31a878d134238541d8808725f91d7638a875f0eca18449d1944f29e10d361aa906f0e2a2f841cd834d16891c763ea89ce8df302741c4868f139e24b436b46f5b1fe2f9234ed5810cfb2f045d8875d0cba44fa336c6bb2ec1163e1ad8c808a5b391c19183251bea571c6f3427d84fa302a0cdd6090d1e5af4ae3819a8a0f18cc32d444395aa0d545ee441d86aa021c5f58be517c61fdc0c386e4882f0c347d1439f900e3bbc1c1cacd06aa2eb2175c1092c5105660ac837685af4cdc7ed831f203109c679b8fc8848f0c8c7d3413f827e61549ed41d982aa0c120ccd1f12111058eb089216827f058cc2a813e82c749c4125824d02fa014c30d824903e21f1c0ba85092a8e091cac191e4827f5fcc24c86ad240e4a2c71b4133a02e3dec18a9114821b0e0c97b40f1808e078c0ee92ac8133272c5c740938eda1bc47ba408f82d605a4560406ba0ea18dcaf540698f6e1ec48a74063835e14b2025c2152b2101262848f510a0900fe024809b007e04ccc49803f0092026c09a80630b8e012401f93b7013604cc538925d035204d405f804b01ca4e2cc0094730cba4324aff8c4718322d5c62093492d465c34802404b809200fc9db809b0cba04d4baf804a80c700fc024809b026a171c024809b00c64e2c024809b007e29c403580e50cba04d405f934b18162b5460395b713ea2d22031c04b0092026c32e803f14e201ac09a934b2d59012e024809b007e04d486440498516012401f8063009604cc0968083011d012e031803f008a012c049406380c600fc0788133013201a430891ef03b103c601f804500c6026402480f1021a1da4283410d807e01140498065210a018c04c8611009203c49118417083a61fc8f78b672c7e043438e8721294e079422495d32aed0436031803f23de011404980650c2210749568721294e077c0dd9616813300fc022813f0092018c01f804505d6026404780830219026604c803f008a163c0494099807e011404c813f8266024c11694a6813300fc02480f1008a0bac04c8083011e012c0164099807e0bac0318049008a0264047810d82aa4a8c4074099807e0114956809905d6018c91191ef009203c420b841d021a394402280eb03be06ec37c91be821b4f94a1987e12d4103c606e90c481c3070c2a64099807e011404c81330126012c01f80450266024c031841d0a120794a53409980c600fc024841d008a0bacabc808f01264ab404c81db294d026601f80450092018c20e82eb2af2023c04985092a0a529a047c08f14590126145803f01e2018c04c8069007e0434047816305d6018c91180990092194c32a94dd082e0114070950926da085409f8faf2d4e201c3ca97d916fa496c4778bd72c2904fe90c866d28da285a070c0e102aa203a086c2710131012601f80f100c6026402480698eca1da41cf4049851600fc024812d011e0264034806324461a74329865529ba105c20e80452af200b40709289021a5a9c3ca97d92d521d8c0b98a2708850436abc85d5021a22d40cc410d8a0a4f9440d8a1280d3018c20e803f24460114120806924320bac0499579005a285c05682d728d9026601f809901e304cc921409980c604348f7948d007e490c0478063244661fc175810d30f647bc20b841d008a01e4078816321920274b5385c731a260cc04c8fab2f424f94755813f1ca22a2410a8957041631847af42eb842e04b486040f180c600fc911987b008a01a4953921901260424755813f01e219b40578e58821b012403191ef021a18440ecd38b0e390436031803f24460124096808f03b261eca6e841d008a01e4abc802d01c24a2408681630b8e432404e809905d6263489a9547168227e45de42eb85d60d7a0ecc063007e488cc3d841d008a01a495d9219012618440849579005a285c05687e305ae0e7a031c03f00c6076433e46a9813a259a0b1c12d0266058a341cbd70a910666078819926d919f601f80450126018c2c7c8072426529a210ce2b224e3f6c1908f4084e3431401f988d109907660999892817b09c49184063807e018c099839706be0d4c05e841b007e018c0968133011e076407292f30516093c51681552d8d076605e8d8f27ca106c2e38079211e1082031c0bd083600fc02280930842529c01f80450126421486280630b8e019c03c92130fc63ab40ec9756884302f420d90c884f31fac34140bd817a0d7cc2a82788553176c9684279817a0d7c01f8045218a141a05ec0bd007e011413c8135011e04cc09680dd0516498c5168a210fc21f8c0ab93cf2b4663244d98ee9084109e605e803f008a024c14590c514424214a5381d980ca011411692eb2426497c3f087e32bee2d8c18285ed0bbe0a1c98d89a4817b02f4c2a8048817b02f404e8967017a00fc0ec8135025a023c0228eab27161ab4a84803f025a04cc0478135008a3aac97996a7142e026404e8b412c962efa0ecc03f008a43148429706817b00fc024808f026604b405e816381064bcc14580e0817b01241a9803f24e6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x182c5f5426183c65912036d23104c25e14036848698eb0dfc5a34c6798ae121a23fc6bb0fb9109623f842498c34d243fb87fd1a31315e0878f32986f045cbc087ee985f52d48c14c25a3a2462c2048e3e97d747eca5a885f229a40d4b7d8e1e97d35c3caa1939087cf0f9c24c49a38fc6268a5f2d6671dc9097e14581f1240247f40b8945304be4b125becb7d16a92f8ead7958897c33994a5a8ea696fb29dc6208bd52e26310a4cec7e113392d9e987849296c75df4a89464187e219024fbcf351d01274e4c289d2929b56344a6493da96a27dc07486091279078e307850683bb078c0ee821a96572cac5ff4b618026524a595ca6d18122d24605971317912c9e215925908452c2e3188b8c95074abc29b94e515052bee05089b895035354a4c89a493ef27dc73b40998132399c5408327296a3d3a56cc3e715a30a2c3528ac194461f0a505ca2106a1026626280988c17282c305860123352a2600e951a95071bc49504a819fba52d48a5455d898a02642ae49cb8fc2272a520c55d0ab215cc5cd4a2fa382473426b9184943306ec2a343e78856109c1f3849493a7391c80c919523c210240d249cf939e274a50bc76127ee045cc6b4a158fbe169a4ffca0b234527f630b86a3146e01a2428c85106cd27e638887b11d7e3a024fbc4512005279e94398a693ab1d8414849cf9f86407c187911c862f0c5c4e783131849273e88b830f20310c5e8b590ef062e3f6a4e5c7e70fd616aa4d9ce6f1fd211447fd49ad9d7e17da1dec3bd0d3526965eb854c93432a0c0648b6092e308a4832496d82425f6a4b3d4ed23d51d4e3fd95d50ff61d4a4b2c07304362e74087802c92af255c76343f9802a4a921fbc3f707f21794a8549619f2e3a8a4abce791501253e2048f5a929b11e410d4915b092164a24ec49d1696031c53748cb94fa29dc4f48a5c904b065441248b59c5a048475b4883817645f2426c1e7267d20960899352901b3ae41ef47c98ad6212a1ded23707791d763d68bda8e4b05bc0ed807300591c061148223148d1be638887190bed1bd65f78b4b183a58b460b46e5b00244ba2cbc59721b91afe02792a28d3b05bc392467fa25e06947e6467d8c3221ca33dd5d1177d143630c850c8c73187428693f685af113486340d39052034a123c2d720bd06668f88199048e42a2170c6c7118e04541704027a126009c78d458fa4d617da296d4050871127606680cb14b9107622791b4827f04fc59343d59eea19ec33f88aa877702f4214439fa55e2302126c08323d5066e194912481a7066c566819b177e0e7cc80819b1eca034c2008e1d049a44fca3d8bc1177a217c3a683bb17720f84898913503ae57d42068bad11fe44bc46088e1034a52d424d870702d25cca1ddc7f9030e519c1968b86873f64040cd8f6501a610043218bc1177a089c0ba8fb5257618cc819913103ae54e4412424d82ea09347e6419bb2025604b1199012b02066c57297f32a8e0e24347870522d64f748b4419bb20256041cf835b0336200c1cd8b59070e4b8453d93190ada33320cdc39f2a8e0e2434786ad03361bf44fb8ccc873f310c1ad8ae0869b0d34572835715a10d361ad83ba86130e1c0b58f4084fb0c6c7a0424b86120c8c88b41f7901a1b5a0c6c071266104fe3478b2a81a7034cc80834c81a704fc0c6827d01a619740fb8ae515c6192c8f08323064a6354ae38f7883ef04fc32e80d3031a14b413e835b0b1e0eec0fb927104960934c4b8e310022176c62b83fc83ef063406982d6831b04fc34e40d3827e4e8c069818d2b02197431c418d8dfa153c13e8c0b15aa301c0ba8fcd0ff6089c1ea85b5180a23fc24e89fd0dde2f740fb8720827f04fc124817d05ae560209fd581027e0e7c9d180d3083a2b840c68ae28c7b1874286c4f7079106364b8818d2fb2292220ec3550dea0274c7f8be72fb229a43fe841d269a1ef405f9206873f04fc3ae9580827f5604403844331fe1cfc3b8958115aa0d541cf8bdc81a7034c09f834d9eca19f209fc13f01a60d34ac0850d0c73027437e863d0d7e1bf41ad96090776310c3a4888327ca51a438082270c72208477d88fd1202243c488871d217e551a31ec09d0c7a1afe5728e9d15c518f61ad9609188630dc11387fd030e3bec47e8901121e244438e954710060e6c5ac81650dca4b842c7450d81a609f4ac0449d8e024d64aa48bdc87ab2b541138c0b0ff605d437e94d32c3a4d641cd9572876323047d085190a3618f47cf434d8cba034e06983b11761034e1a6874b027e4e8c1d883d502ea44f470e8fcd227e44d49458409006a51ec9b78119225e21948988a0710ea20d48998ea30146115406943d5827e1d7c3b2861107620d3432d86330c6a4e8c5de8acd177e1ff489a913d1c3a3f34819913124d600d404384050c9e44bc8a084e70c0e3a8c8fd845f10be377c3ce8ff706cd0ec6ac0834d827e0d345d88ad506aa2f74c7f839f8c22190c37e96992422196c60488ab0c6a1de41d886f913421e34606434dafb20a2c09f93a30f9257f4941839f069a2b845248ae3031b08a494195fd0dfa512447f88fd1202239c48789110e3a2b9c72e87130e2a41bc393873d14862b6c5688add07aa14340c6850f093a2b6424d83d30d7e2b7a38ec3890e3a52ca1a6d2832bfa0d5437a834d083b201cc7f877525fa1cf4043841d0642) (ReplayFast.packedGroup 6 0x4aac1b740b390062b44319839d0c1e268c146899d2b724b74108938b0cba108c24a80b3090e39ac87e428d8c1e4aec96387692e21099e401839d0422083410e828b27164bac35180590c1e190c342854f0f7a1ed49359251281e0d74359828d25560adc95192950022005413382ff05b2232c7fe8dfb098e287476f428d80b2183c40187b524d60a3492886a30516503c2a7839d043a4e2c32186850d6638bc465428d80b2200c3da926b24a20d7415e86f30c1e1a8c145940f0d663a0436f874b0cb61ef42a7839d0422083c10e938b25d61e6432182890d0a125471193d9138e22dc7f78b5f037a27ec0169347005e165426888cb1bd60a3449e88b4919729dc87a8a78916f5364009802305fe05cc407482f8f621edc9464811ae2e1422059d3d9057a536430580b28de74a64169925a8c1763f4a5c40b38166121a02cd26f00b114e65ab8b5916b62d345a58b530e0a22da292cc0d119a301a291c21513490a36bb988b5034a0a346fa43ed8faa4c121f3c4c722d60e567be8311222d0dbe6c78f3f22c20c6487640cf89fe3b9418b4099981a302c60380d91691016604c938b06a60164a5080e52859016604c92630fbe1f849c5910329aa625402c82bb0c360adc40988112bba2e9c083837706be460413280152d750166145809927162fac93187e30fc2440c1189895072a0d7c02c82b901ba038c072931f05162884213842b246204bc1a895a310460dbc0ec4059857a01644098811019e19dc0598107147e0a1a1cac099072a0394520842a872b0264c4a938b22060d7c1458beb24c61f8414482bd1022050c0678677020e042c8a295430d4e639c51f85f9005e57741af83330516323c28e839509a23204277860b0a4a27fa1cac9d3136647ec42f879d2cf6478482b93f91c8d033e40980ce86df0fb43cb40cfa4c61f7c15e8811174e19dc05996ce81330a2c0678beb019e440ca6a809909320f9c4ec880724260e74108852306de186c73891812e6a4fcc00c8b69005e098c850914722c2595c1ca45238b86547c9c843e787ce033c04c849906de0aec30d9499238a5e6c76843e78132148c9ab84990d0a2cac90981b90fbe0ddc15c83e68a47026424c80cf2206547c5f44395905e3cfa1b7c4992e1d033e401839d04220834352809909320a2c1b78fef0f1a4a5415b82b9019e1ef43778e811d7e58fcb058bfe819f200c1b7839d041a4a5415b92eb0132126406784d121923bdc8c1436fa5d6026424c8353072a1ef41b785230a023b947b4915b0622441a291c7bd25d6300a1cad2eb0132126406783950a0a3b9440782bb07cf38bc5364395a5d602641a9836fae4e058424c8e2f14a22a3c54b8a8d14be2a54bcf8e64819f026424c8177019e0aecb8740cf8fca38bc549409981320a2c5f5842b01320a2c24a842707ce11eca048e80813310ac379910329aa125404c836f0576186c15b951f23024bfc008801504ca0e549be8c5d2e4a033c3cb4395856e0aec30d9181002a440c18294d5092a4bfc00882650a450dbe04c84952e4a232c04c849506de39d40dc822d067a321c10d436f91964d5c04c86f315b212548818427190e0c5c23a833d067e0dbc15c972726fa5d543cb436fa6ae0af45af853906de0e5256cd231084d232e465822d092a1bcc8818c8703b20c5a465c09906ba1254379868506a630dc9ec875d875e3f145be969d0eba2b644654c3781322a0e19d83169197232c1d7475d978e2df43ae8b42943b2d0c0648bca898b44342d84373ad3e2f9a04cc4950de6440ca6a8289084e0f9423d84751f420d7cbda880724260e7410684c51ce20dcc1ba82b90b86206c1818feb0a0a4d1cc758099182113161af849527b2440c1808c37098a163415d82b70a4520be18c80e90c1240c4879882f1c25148e7338a83098f131c195831921dd131e79683131e811316403839d041e083490997b522060a2c2ce9659098a131c0af85230c36287475a8f431e5e0c4c7c14c37aa3e0c5a3cbc59d0f2e13142638f7720a643648c791d91c82082c3159885008246321cac21b072a30da738c2b70c360a2c75e8371037a0c0a736d5791e712b66173866c8de71bcc4018ad90fd61fa461b4ad985161a94351880328b62b64b52835e9cd7004c8c04e67af8e428a732c37d2db11d5e3fd87569cbb306c25a8bd896fb2df460b46f38856200c24a92ff056e1b1c14583e71d021bcc18b4a839dbe391c0908c848de31bc45414e59a48e0b7a725ce8d2136114484f4e3fb0f22faa715d3d931a2124a70fd2ff047a231a70ac5e7247e4cca702c179029e07ba640cba71902572234ec1710d39380688194d50c2e607cb9a84869be352ac24348238a12141467c882281cf037c073802c9bcf42c4a5a8fb097d7440ca6a8beb111129062ea855dae4e05340a79170898b1314520855c9bbf3e9c8528e05213a51ec6ebc061295928ae97f80751456438c16c4d8f9b1e3ca4195910a9b1f0c441898f7094473a0451186fa950353e49fc4a1da9322a042c98a1c999b085c10881e8991f53543ac8490990f10ac23e8426990305bc0b89502986f30dc2154a0394060b7263acb6102f228840a88350986f30dc2134beb9bfe4fea5b4cbeb16d22de25f5c38b06fa323a5f0c38b18e927fe5a5838b1839182e5f0860b1fbe3e2c7e98df127f253e44ff460b9bae)) (q (ReplayFast.packedGroup 6 0x4dac4e8434b870e0dec5a342a38c2e561a133c59f0b46169467841bd970a1a94672406b809a05e2034c7a72fe61e9c0de806b05161ec435189ed127a1edc30b826700d21d0c4fe935d10d20b4c1a5839c84cf1ec435189ed06bd01ae3d397f3037a1e9c3db893d00d61e9c0de87b704ce0a2c0de86170f4e1a8c1af874300d200fc49e87b724de0e7410782a307a21c849ae801122dd0a8e3d386a3037a0a2c37c86f30d860a8a4dec24f12791e9e0de87a732023d52434d3b525620af23d3ce3f03791d763f987a68df717fc52f4481ab0612045ad40b381662dfc5c08ba30abe2e6a352cb85175215b468b44818ada31121dbc16f10d50dde0908e54841b05dc42041bd80320a2c4de81bd0d461a943ff89bf17d257bc5218f75138e21a43e1893d0eba27fc2c8858513b20e7420784eb049e083410886fb076e08f42408376876f0af494a94ee837b06f44f39900837b26f412497b5076e24f430c9869078627649378807073a440ca6a9181042206f44c89390937b64044de86a30ffe49bc49e988d276a4b3c515803f13f126f6c80893d276a093c4de82bc93ab4554211496783ce259a035c61905161da43b08a1713aa2fac03581172d0e1254a3e4c618ffa43fa26dd16b22c6136c7a04a5194a2456a4e3ca430eea194c9cb40b5816a58fa444c7bd11110be617c89c6986f44f4751845b225d30beab292db0d4243f20cdd507033527de38887b10f6e27da601c5530ad634022acc5650ab215c4689476f8d461eec3b74ad1813a2b4252fc03714bd25c604e89709047529c41140b3998e02ca5f4c8012e851906361864097c316bc6304b7d81ca356a0c8c191209509161228fce96bf08ac8404b2b81ca4af2583c22b2b592b665eb964695a3089c9844ac18c224b0a541c20d2475297e315918c94b3185c6fc41d3813a074a51fc28b1aa9253e01b894e93f71ad435b885c93a30aacbb949b38732643c1cb461b8c3616e24d1c37d175d26764d192dd1006455a44bc1b503dd1c060b8816f0059056618181590601145e5838c8d05ce29621b3c5170435006614580190d5a56a438088030eba5ddc9b8836701de10040bb92e9240a225c1af842708561254b92847b08ea2674af68a831cb126761558dea912f0064447d7f30d591d7630c92f11581163640785050a12163478685852e4a133a380c019265a210230dc2270e010dde24a970e86df20042c089d086cf0064b374271a3fa4804a9f81ee833745dc1b3903e803349bc00c8a3f033624f430c86a70cee19cca069735045a2674c34910304e20aec0f88ccd13f607641b74271911e066e8f480188223036454981111fc63bb2088c31f063a3bfa06cc2711e7a3f441958eea815b066c088831f06463f6202ccc7b16b100669378685147e535488180ad0c360adc3538673049e4604a8c8059002a0e5c1cc820d04221f841bb801926ee0d343ae40ad947e440c93780d9127a1864c3486a72e6a19cc33b82bd29da014407589b3015a0ddc5f440d9947e440ca6a926f08021a141cb821d0332225c5be96932d8a15841ad80d90e0a3dac5a587d30f91225e1cc87e3072e08441449357268a0b741d7826b112e0d6c52f8be117fa0df45ad4a3f947e5fca54bc413090d066e088819b1f952a568f9842a94bf3f2489591230e0e52d2192c32514bd2a4e190831b06463d1a546c7e12e8906f618181bd06011bc627786f0864b0c94791831d21510c9618f83251e21297e844909906563c3a51fc93d049e223e4ce8841947e21044478ef894473f14380499d927a1864a99805530824fdc4ce816f25d661a4b9a86a7220626cc3398677281a093c5f440b3ad9a02ca4cec93d00aa2674a768172933b24f430c80552aba05cc011899d0d4e19dc546499d927a54cc838828b0c321a8c4ce89a310064b7451185e714be2a3612782bc94bf0a1c7ae92a906bd29467b48327200928fe7a0938f1fb528ae145861909321064a2d49ff8c320a2c35187ff0f6a516cc5c84192e8612624fdc991199a600402b98eb136527e671796eb14b926464c8849880db3e84463806c93a743443d190ca938f40f401649b385161034633849493231034a01493d807e0162466c0152a2e179ca8d48cb98ae125245bc1c3134922d62e18316904b30bc8024823851653b46f1406b8d461a94145806a8f23126486446f38f6e27e2130c5ad21ed016613098950f22016420086f30c1e5eea379c6f30f231e4402c840115164e2c130479184c262543c8479782c2519a3c8c2612716016493187e10fc61e4415c80e501ba038c1458beb080249bc2489103263e04bc1188a4106be38c41458a212462568c1a8882503b2208c3cb479184c249bc02c8401294115865ed8c4905ce29f216ccb912b39098616c80590ac2100413042df85be08449344561a4de1582392ce0503e101d697f80748de75b7c02c42d9a4de0b622b0c99100b10b6e1b883770f220c0a03aca2b00ea176cb1342d980b2100424c96de80b349bc02c42a183c21c92146c2d905420b6a059cce10ac2344a02cc0b313ce0162059c803073a083405982b9252a4bac9c594ed0576084402c8267051a0d74b9397a6851b183c92895e10cba18cc31884232b7237c424a40b39006016405982678f6239ca059c05904ce0a2c401938b0f864b743c380b306ba2914180849917d2) (q (ReplayFast.packedGroup 6 0x66c118916d02e60bbc7dd955d029a053c084839d24de1f843ef828306a224f41e296d09457079c5204a2384c2066c11885c714460eb40f3817722da05cc177955d09f205340a78109025a0e749c587e10fbe0d441ba92312662109c2924a23846240221d6c03f02850a0e0b083532b8e0a0c1d644ef825e2a0c8b84261807e098427782d985163182130c4ef145613e49fb84f31446571c200819b02c208c41a982d92fda0bbcaae8173042e0864084810b025e098428d9207075b2b341d68bb885b3288c834814284c308c416c82612eda0d7a515c401046228acc49865c945700fc51184ef03365f3c3548a2b18c300fc1188e27201128ae01f823105de042c937955f2dbd288e2778401033608c401f8a23051662541ce865d0fc238c41af8e271f760bbcaae8a2130ce0d42511c4ef09f24fdc01f84010462625432e852d01ca21cc2ed8a41226e5b9a296c03f294113be200819b09de0f2c01f840104620a2cc4a839d0cba1f8471896df0a5a57745d38c7f145514b6118812f01ca0932277c2fb24de066c0b0835309de2b345df8bb717862ef43fa856721fe4eb45dc8bad29022302277c09d2b8e10040cd8231007e0e74403865d2f9e5f14a7843ad977e31845de42838a5a481a0cdc2313126344c0268053058e344c023804d046204ec029805505060a5c0cd987f31ce14ac5d9419b85064e2c0cd42839a2601341188047027603d45d395dd0b5a050c409805306a658a4903987f0bca0044023804d102601540b08bc1159a2efc5d58bb50ff21aec1418bbd2bea519c87f88fb030a2ee4464965f17590a0e2478de31c622ec20cdcc8f1a260d7c0cd8047009a2e9c11895dd0b5a050c02982970506123c3648bb300aa0134757428380a6013414b817709a20d7c023813b028601541a996e108022ecc14184ef084e23048fc83ac8507011c02a804d002600440ad98c108924f042f2875883370ccc0bb84d1008e01345d382312bba16b40a1881300a60154009801109ea13ec96982a926824fdc46091730eb2576c14183ff094e066c5114d1380aa344a647c04d00a601549758e2d0d5a0134023805300aa38b49758231027603d45d395dd0b5a204c017816106a6058c9758231023249bc0f79213240e323c2a787f1159a2efc5e18bab176a4e1411390ff2b961aec4f095a69c5b24f41634029802e00a40bc4e2782de05c41188a3502762a0c06d94449c4713bca4042738cd209ca431c86323c9384e8c4917908a64612702c4592361218e43196752325323e16392071779218e22d84591db91bc6319841331750086010803f1c09008601f90b11f62283401097732192218c26884012ed648cc3198c8f21be5ac426b90d31c261dac37894c12f51384e2688c8f21be135c869815329d64374c5e98b321861c24a7f4c8f8ed2323a702d7cf2ee537feb288e0899c7055cc5a4c8d8afe12dc76585a70fce59aa642c03b23f51a5e01a86968e8f0adc3a346418c822f5a426d33f109a4c1a33dc0ef2cc612620bfc07102fd058e0b1867a98cf43a485b4343a7b21b1c1a142d9a4620b62045c08b253641220cdc32f28aa3fd4a74802103352bee02a8df48df7162c3e343ad823232141d68afb2e163abc6338c8d08ba376c37d8e7a95f704646718dff216238248308afb1d2d37feb288ba3249a002c02f89b91cf537eeab08f029bf31f64ae64df58c260f326f8c45322f518de30c893c81e718dc0794deb89d60f426f4c11920252fa63c68be8816f0cf405b821a827f506409f4de3891e389a6c7c06123510ace77886d30565356e083810b2ad2639a6aac50927a21ac473641d983b20d4268bc3a500c2596a3acc48b0eb1096631582589a2724f425c4d01a71616722f1c65d2dfe178c30797232e96290c5c64cf1a3de523248ad40112291d563e98754999b3e3c3d988aa998f3afc1fe4c8fb17a5232646ce4520aa4754c484c679d6e38b481f8ba327c12fae7fc8fe6942f181c50b476f8f7a1dba29fc53f0b292ea68888b4893ff4cbc49e49a393fe1b4c7bf45eb8c96051a2f1c5eb0bc6196a159c2b32242409418a8f8686970d2c4d18b40879f18741e740b9817211221b6c5db23ad02de05b836d1cfa0762290c9cb0a412e8e9f59190970b39241958de896ff5b7ca429644968f11640104b2788b246e252fc53d2bc926fe4df945894572e9c130464f8fce1f7c3274a2398a6026250bca092042180c8114a098c0217f42fd9024850b518c94882850f2615124ffd01d1f020c5488d49fd945a04ea4fccc41182e1a3462249ed978615bc5de415f8432057c62b49e794463f1457049d197f22f1c1738a6a84ff09fc15f49c791520cfcc2449ad97762ef42aa8bc2853b0a74bb448b59da63dbc0e4915e8f4f45748e6831322111d0e22c844f1ec11d069f287408e431ef400c46a58a261a92361c7d30eb91636909817686f74b242a3420d841a01a4a43420d807e0dec106858d14121ec43b087670c2e0a2c21386a5822e26b22c6c0692ada083430b872306f60834034828b29ae37fa106c6a500d216341c3932d25d608322c6c069070e0dec3ff92cb240a1254504932d116a16321bdc03f06f62c9a352c03f085510e621c8dea821b1dfc086438780d21ab21bdd26f00d2100414586ad2b5243e400c849525d61ef4c0f861701de23c497f95ed265a) (ReplayFast.packedGroup 6 0xc4c8ad41e9845a07a26fed6691bfa137c8ee408b880e01840454eb9a1ae41f275bc03130e13ad61d291f69d5b229434895529d573c4414d8f0a9d4f1c544df4e9d83fa23f4831939c9803300456a8e27180d25764ae8bc88f9705f4aab42cf8d760b3a198c33102c207a23aac7cb0ea93a3eb4084eb07a2004c00a8f8c9d0f079c2ae93249cfb15748f54e7b81d65cf40774e779cee46dc22991d89cef39dc8db844f232139de73b91c49cf304d420d80649cef46dc22b8edb00a239dc27c81e70aba05ea73bd1b71ef2115c76d949d23c20cac8b34c75826a106c17a93ec8283050490441c1851607024fbc24113ed12f62f384bc8f7f20043df4b698ace2da2153c135054d10fe087843e96bf09045af42a1809a0a82014c02918e93806c3c8e00897b177c25e4e71a4de5cb2736c6ad091e01a2428c85107bd239629788e5288139ae1638ab705791efe3c587be980707fc7594b69844e4d6a585c05509e64b6a24ec49d168258dc53240b5889602d42224ab7807e2adc0a19029280d2ade33b8a6927161a9c31b985494d300644784a2f8c6e1a9a4e9cbff13734e2c03441d38fea074a266cfbb0489055ea5185350bda630426695a102ad26de30a9148801710242ff800a93331ab424c931d12ad002e926800b13711e9e310952e8f0711d4a6746418cea14d4ad8917f0046133420585df0f7652622acd6250962121c3f39838882310442bb856b16e51046ba78cb287770fc447743b78c8216aa033c60f2b2a195c58594d480cb5c84a54806500ce4f42016c02d00e61ac488f83ba85af116416b407180e249ca1b9cb69136e4592038c07103ea5c9a1a8c37314d101c614580712e4e0ad402680df242628843f087df06a2503483f4071856a60a42ed878313b249bc12792ab25da0aec145804d228a5c9c0f381db03c2037c1db921325d601c4aed94810fbe4f2c97f98c3092a15642088999130a45822acd26f092a156460887a71806340a2acca2f0ab23072208d26f092a0dc44e984110e1228bc55b85712501104624a8c110f4e300c2084783a3d20e644d992850fc25a5a1dec03707790f3e27e83ce85ef1e0c17b93be9ccf282c1a880e32bb920be30b882e9ccb1d0426541418212050272cc0512c3d157e72c8c450abe305a72cc553220106de200841909a206dc849436786ce1fba72ac2310f760e72724c67521e1391e41081108383070494a4e2d82ca583a0e9c6bb0d1e074a3aec54f0eb9389e1139138912f0a2c11681710e02037c44b4deb8efe1fdc2aa920f26710fe66f584eb07f1388e4e585189a27138c96a4cd1813a1dda647c119051228b402d8776990318acb46886110fa217c3ce860d013a1024aa895c12ac131fe173894e80eb48c45d882b900e9318603084051f712a0e034920a929f1804a3d840723e91a5e300840700c21a5a2e7c41930010ef620486d30bf602744a785cf07790bd68b6806500222a0c0f0925c81af028417a883324663b8406b838530d52ade8e886d3127a474a54bc09d2b652a26723919508124782512d51d2ae251ea511cb6120a127ee21384750855107620e91da93b714741458f27009527561458c8090e32a5c4384839acee57d23f8c069058d1d0e3d8926b14490a1e3c482868bc701a42f1458f8f721ecc9bc858e8e4b021c537454b86da187c9fe4539afde1d0c7a784531e9112ce2d185a119a111c6bc683c084e30a2c13844318516571490040ff829200cc314874d11a627ec42e951d096610c407f84708033186425c8019041a58e200cc829003212e424c43bb8a3e146c3f087e70a96102a00cc60f0c2e12e412480188337066c17743af8bbe176c544951685471ef415141d9a4be0762126c1e704990dee41c88c9262d0b6627d93f6850310bc98b426d807e034a132c67531450986118926f007e5b820dac19b046200fc1ce938b2bba2e9c09d88130fc2201c0f781072aba0d7c1a882650bb60aa48c08316829b06d4130819b02c208c41a9828b04da2b5460487fd050243fc602814d09de04bc0ca8ab705dd05360a6803f10250536130826d15aa06d460487fd02c20d4c87f8c05033605340bb81732aba054cc8495bf06bd0536145814d033608c46308724850306d4130826d18121ff456a828b033605841188353050204140838a35048a054c1ce880721fe0d7c60281092b7d0a06118814084db066c118826d010605e416c82ee84db0a2c0da85af029a066c0b0823106a6085c10c8105020e04240858a35048a054c1369171073a4e2c1bd91fd0fe21f7c403837506be0ebcadf853921fe27a461c426d875a042c0cd828b146a054c10b8105029a4b24083824502120864118812d073a1f84403835f06a24cc41dd41b5829a4fdc11881b53126310a0dac9db007e05340cd823106a61d2c1af89d51c4e4bac85794c102f22d84b3d871f1cea06d40418bf730be04245de828104da2f524eacc410ff21d2c5708161046205cc177955d16aa053c0a980f50212042cadf821f17aa099c6198393030e534c9e490d5035e1a8461d4141807e05024c7c98f0ffa3cc24c7cc410ff2310a1e2c227131e0682141c9d5085505361189009144628ac0cd8e2304620f1485794c102f22d840bb8083029a0424adf839d24de39d43f0828306a25364be48264878b288c515828b0336388c27c88c118c2)))) (q (q (ReplayFast.packedGroup 6 0x34ba260c1d51a72019c6e681d51b7613046d980671b9a172c6bf44c18c3254bc2d285a10b3e01a4245840d091e57745d38a3119ea099c82089a515b25f442608e8119d260bc67b45cb811e115433e9801265e13442e58dbf09d6371a2e5c0a3051216942d0980b11ba235c43388bd0876172cc0e8c851a7d1896051981111623ada1d6c3ad00d1019e0338dba84871144c088f952a61019e6bf98270486023c2288db3127a36340338dc90cea3734320824300ce24f43a886251b5a11d422282490b4a167c676962119ed090e6e6893d1b120c7c6c8406783aa35fc3208243304e1dc4047806717e2368a3b8cc1f0c1e24f435387ff0ee20a2c5214c1f83aa190412196fe980311446d942cb93965072121c5a50b42167c034803f0916104c24795dd04ce33a47cc8cf48483090c12086f71a660b2c6984625880618941ed4bf188b6371a320c1d51b9a35fc6d1980f1a72135c6dd84d1011e11446d986411b7d0dbe91383da83ab3b1c15d81d51ab235d46e641d59d8e0aec0ea86b3127a02b4034963883ab3b1c2d2859f1ac20754600848b1841075676382bb1ac2023c0728e2d017e16942d081fb0fa2123460f8b4d26fa0dbc5f881d5184d358676382bb1ac23732765c67522313b1e356938b27cd3a1626e84e31aa135d61948d749b2b100c1ed4d619ac20ca46ca4e2d857259bc716467b956e0ae433d4815afee052440a496d813a25b273ac8172fed396e01e8df98c0a54426f8c5a50b46018420283dc996f113c2194b27813a47ea1f1c5a50b460f8a131d31f04c520ee2458068883b2c9c6f89192833f10748c74129810e04a441d819e9817107c24c4c01a76e24f4c2a4bdf9cee473a5bec1b903d92cae04790a29583411c560924b1c6127fe03489fe963f47b42134aa986a647a2541c0731cb5056e0ad808e948b4f8c04749d58fea50fa4e2c1631e41238e81d8047009a04ea324c09d0d1e4c1207fc227030e1cb43fc8efb0a1e4d4447f88fb00c2251446481870e5a089c28788e30ff246f4a9c90ff26a21b8c324803301fe58024e1c29511f125760ce84b72f1d1ace03493b687ab090c1ea410d980e3034604810d14da08a44ea8bed148a49949a78bb1138a270c9ab8733179104366058c0d180e2b5408696e91751043660386b317da04345d882e381ca0b8a086cc0d15aa089c65b8a4502191ace6038ad5044e30246068be115062aa43648cb71802042c11885b912022444a59895d0d664c7c8f48e75016e0d7a554cb7d029a6152541c09d23d22ec40a68b7c948b15ac5ff42e3b0aa00fc0a682e293ab301c6068c091da21a343bf837f25e9261626f8aa88253089409446af813a3ecc15690e48cef19dc55b80690d5d21debb2864b1bf11b061be8fd6811f023c36089b304d65e2c9ab91e92fe621dc8134895b0aa01a243bc8290d830d4c937809d1766023c9ab803f0d8229bc084938b2db61bd2360c6c10e96305c04e8bb3011e4d5c5f78c190ff2512447f88fd128a243c43b92eb183a59543bf837f028e1b4c3d44877982e3064a2488fd20c623fc4228ad7044e2d2c89481ad06fa50bc0d146c5813a19fa360c6c118362254bc546c1983a4e2c9758c1b0d82023cbc597f30ed221dc3628a832e3d21de4ec97f30516496c16f8a4510ee26dcbf594a7058d1b0660d86c12f16307444ac08f311a4d5c56b8b4b17de58b460b882906ba4fdc5ef854f2e6d1b06360808f18364e2c975978b26c649bcbf989d906a629bc56b8b4b17de305c8948bdf0b3e2252360cc1b011e1b04362828b1d09023e60c8bcb31de2c7c047803f130a27545a54b1f95ae4e2c9378c1d182e5ba4c4a8c1a811f023cbc58b4b27165efc8f4814d16552616bc580e51695023e9c59895038e05dc04789852e71023e0e38165011e2c7a739c64b1071399e0bb8f6887ef11d41fb486b85624982168c1e12972182c168808310d538b655b935e875f0ebc8c04e178c221ef4c6b97350ce622ac7aa4e059c0a46cc22691ca955313747be4aa7880a5bba54cd17f08ee160424844bf80aa557223fcb57018e2efa1b9caa9154e1a3454c42f9872611fa0a0d73d2e7e0b1a096c04f254608fc096812f24e6460412780e50bb61774c73842b0422050451a810702160414b608e29312a498c9c5926f1c2e0d7c3ef84bf0b320be41b94e25847e013c51a8151025a04bc08282112726571c8c085db0282385ec4a926306be1f847334defa4362404a244be585ce03ec7cd4b859c5a2b6c0b58ab88eaf18848f647418e5e1d5a19cc74117c90cbe2788338863313f438f4287849e464c9868287255638945c28287261a389476392a3002a39cc1888e16850f37bc19782871d8e478c18c9114850f1da49558615049e05f495180130d7e0b0c3f692790f8a20f416f8fef050d0cbe9518015065e478c739ce731042626c836432f9d9637bc9868ec7049e185430484e321ba048482a805f065e536a765c6bf1db937be95180111bde3b1c88a831122d13b1e9558f7a8fdb185411f87690fd93186090862d2ade31823f6d2d30fda61fc2c7463f876218fa739d06d0f721ecc739432f8802196c319832e8073115c01c4ec588ea3eaa316c0610c5a54826aac1e5016214d4a518157318217b46aa40398562199c0519261270200e2060c0c100f6003a75ec6d30242490275dd1c9220e) (q (ReplayFast.packedGroup 6 0x36b21e0c4f30afe122c67543599b76010c2738dc88363010c6dd80671b9a1034503950d2f7213446d98dc700ca372a0bcc5a50b4606c203ec071304a3732032c45311e5010e6d180651b9a603c02180651b8d010e0338dcd008601041ac404382f201f403380431aca01c46a984c11a85010e0338dcd00860d662388dca82f301940bc835900fa36ec03383d682f30f040328dbb0072019c6e685a300f2135c69a8da91b4a351c09b812f0f3e01346bb8083013a05e417784ef2db6382c2188c7889af135c47844718c1211c226bcdc71afe130622c808e878313040328da3078223c422c8dc6878300cc6e681611d0a019c6e58dcd0c120f0445188f70af2371a260c16100ca36ec0338dcd06b23a1402084c107af04d468e83d7011d13066e686090072019c69e8d3b08e31164238857887af349c22c8d2a86b336ec01c8d35026a347a032cda300fa36ec6e680651a4a00dc2608d4f07ae0d6497c8d131b7e227429a874d242a37c423a8dac86b3100420284091b5a0d646e444c19a4a00dc0338dcb1b7637342ae8401080a10246d68dc90c66584c6df84d7048636cc4dd8475026e13022aecdcd25f2584c6df44e3806e010468d44c194be2e721acc4750de2297c24885bd00e5019603e8dbb026a0d64200806487af019c6e68dcb1a9e36cc02084e304850d6603e8dcd06b2135c2718dbf2c26353a1acc0671b9636ec03e8135051601146e683d71a9e010497c82431b7e0d646d943d7808a079c2ae817286b335544114243996e3e54b20407d9a7200e66dd8dcd11e200e401e845d300633b46e688f1155a00e401e860308ba0f0445188f71396371c6e688f1155a00e4301845d048601f40478d7a81d3168466c8c6280fb168429a8c14807301f46d180e91b9a60042bf80391a7e0ca47a040399b9a00e46d180e9300201f4260857f06b2371c55688f100ce37342d1859f0f3e117c4e588f712460cb41eb8d57047a333c3df8b0a8aff13ccbdc44c189d634c203ecda300722ab447880e91b9a01f46d8980b11ae23d44e58db52a1a60041acc4c11a9501f66d18039155a23c40748dcd0b46167c50386e106b201f42bf874519a6117c6e385a30b3e16146854745b002146c28c981d042a1f9c2a4950d1a9d15fe50385a70afd01f62d192fb275201f46e18ad91a45169ea0e87e1191915fe03387bf01d2600455688f1017e37342d285a30afe09d465e8cf30d2a0b04637457fb002168c24685a70afe2a6c558868d155d15fe2d1874519aa33143cf857f1b82359c46d94e88e8b03245cc868d172d169e2c1822f142a567a1acc5a50b42168c2cf835909663414677848d1a0e2aac34680c91a124bac5c94359940e0d64c00851b0a32083c3f087450b4e5434c0e8d3f1a920c8c6108d4518be3502370d801115e205c47b980b139628446e0832d2a1a35321acd425300216842cf8c8b11de34445998dad06b222cc4578867102e53a4c058d6286b30d640fd82050fa2168c61086e128560f844234d0b9a1a1a346854ccf999e12dc66a4b0b917e3322502c5a50b3e099c25b8ce880732ab46e688f108ae03a401c85ca917f16842d1859f19a612dc66b403980725434c0998011ac900e622b85a51bca22fc47b8579102e602c6e08b0b1ace28142798d5100723662585c5a51bca230c41b845700760abc196949f1aa2071c5854aad81d237342688aad1a5a603cc1e97b91b4934b647880e91b9a34b42688d2f1a63368c502950d304534be26884e31a9e054c697845d007a0ecc30185a51a6216ec384922f1b6614d48bf840a9a63134430185a50b42167c66b95631b6637944618837245e527c3cc94ca9a5f0ac46cb4d2d9a5a368c01e8dbf08ba600a696c4d100fa36fa67bc09d1aed33b60478d7c990b168c2cf8cd2984316942d19642983f115c22e8d9c95b30f846d54aad9b9a03a426e84d130425ee46d14771814616942d084552fea1dc2074c06701d2372a478c0671b9503a6074840d0832106c47849cb88be15e2478cdad13963722074cda301d2104c6d68401007a37e444e874d01d2107c6f88d2481d337242008da3007a03a44784a31881a104c6d3496d92da35da508cd5f1ace3a3c6b149cb9a4a4ef46bf492b855e51ea478cdad05970dbc6fc42418b4a16842d18cbd197e12dc65d40e9848210046e68609142203a40338dcd0b4a1684c078dcb1b6614d422e8475197d03a66e68609142200f403385a50b4203a44518dcb1b6623dc22e857908ea371c29a8cbe848310046e6803d25f236fa0eac40107b637c46e1841f1a45019e0ea8d3900ce36ec165867504810b2e6e688f11b4618241658401142236ca478cdbb0c320b2c033892b083210342008dad0c3254bc2d285a311e20f6c1ee80611a5123c630c88ad117a60644788d728b97023c6bb42cb8b96368c0ea82cb11ba34e23ddc7bb0d59237622888b1811e35fa165c2cb1b651dc62d0859f08aa5fe22e5c67d0b96353a320c08f1a85172ec00981d1b9913061968d5e859736ec33a80670483006435540679b9a07546bf80671b76130433a8a070b965fb400990fd002e4cbc12086192a5e3b2c16596210b46167c55681211a49172e30c952f0b4a167c034848b091e57745188640848336ec50386750c3254bc12085cb00d2122c24795dd0c83099c4e5851e8b9719f4c008d2d065a) (ReplayFast.packedGroup 6 0xf06377866b25421d240cb83c108ea147a1e0c49106b3112404889dc865f16942d09463096632fc187c47528490b2e20086ef0cd613ecbf490af008e0a5471888c107ed0a567c7948d153233320bccd39004a00f420182ca826f36cc09b8dca804b05e46d180251a7236ec016861d08020f2427b84d1292e0f3c6a78d251b8e37243b884071b66281c6d641eb8b42167c68898531a1d05ee0648ab282f300b401284011b4605e40bd861d079260049aa8df5292e13dc009801703d61da43b2875f0e1e277433885f728c618d4069860b058107ae01284011b4637d400b8013005a18741e484f726aa60040bc817b0b46167c32b98750c6618d42258e231e96518c7b3860b058218e463b417b8c3a19d41e49869288620ba0bcc02d1b4618740128401079e34e431e9801079213440bc817b0ee21154320417b9a96364c1938d5e82f3359c6a883271b3105b6308867500ce52643b2874282a718d4905414b8fbe257209bc5a51bca230c43394e882631ef41c3403b8b4a168c2478489171232f40648aa4804b368c6dd8025005a16942d085a30b3e187401d81310a9e052c0a98137196232ac6578a1f309a06ec69b8a3d03d60fc4b7a41378a9e566c016840d026d054e01d959b0b4a16842d1822f03d606ec0a9840d09124c1ca378cee82a700b430e85a10b4632b41e49355320a22e20a5c03b0a9e566c01685a10b46281c0a5822f03d6480c0dd8489195a4d5428d414b8076281c2a7959b005a04de30e81370a365f4419741378a9e16842d1859f30b23412098c0251b7600ec016861d1b8e13dc31e989f081a004c00b813702624bac0a584890b06111a0a5c0250c8e07a2098c5a10b46167c09895d3263a012c28d8d04826300b42d285a10b46052c38d94fb0dd6388c2ad84b10261052e2d285a10b4623bc0a581310b25052e01681bb3116269209bc02d313e005427b96ed0b124f3201dc02d0c3a34e4a97803b081a106409b84d109e2052c68d8d211a4652c4041414b9a9e36b409cc179115e39d46df41379a9e04dc1938d96826f4ac46b24131891233ba01dc02d0c3a18f41e483cd26aa005c01d8d4f0396371a01dc02d0c7a18742d285a10b46167c5b68b7316de2dc42d383f1140e4eba012c02d026e34e4098802d0b42168c2cf816d004a052c27d813908ea11f401d8d5d047e014c30f81b1196232bc1f983f1116e054c28a81dd02f506c602984fb0b7a40ea09cc5a50b42167c6548cab0b0616ec64c8b6d0192498c548403b82720a2401684fb026205b423a8d9d007636a401684fb111100ee01d87d70b4a08040fd87d10c0e307c219922f1936230c41b8fe1293d04e6016813102da16842cf8251027235746d482af18b2316c2c08c52829734e4016813102da00940a58d771a7236946d4845f011d052e016813102da0c3c01d8139005a185c098816d1b4a16942cf814b1b3a11d444c94991d6232ac63980130de64c74617414b85121154c0888c3106e62a46c84139805a04c40b685a50b3e33dc62d8c5508ea11ec2418998804b00b469c813102da04e467b802d02da369420a8d1f1a720d646d480251b3a35dc22a8624827334e4016816d082a347c09c802d1b3a13ec01885a5029625b46d4414b911200b209ccd39027200b40b684151a3e28c4a528d6d0296357414a947a829700b430f8251058663640164139805a05b442f86270e9e052c6ce81391aba187ca528d6d03620f04c6c8da8878300b48ac8d83292236420d8c02d02da06c21acc45f0b9504e6016816d10be1d3c0a58d9d0c4e52946b6835902723b846d4836f8c2e636209cc02d06c2551409c4359805a05b442f874f029636740d8c4750b4a167c6d280251b52117c9fb8cc0804b11d4016861711325264a898025259a1ec43db94c30dda1a920b6c40d079d04c601681310702366a098c02d026204de1c08d9e826300b409b81310c220d64459886702da36a40d88d9d0cea5264c6b87b10f6e0a2c93598e3303e2d8c23b940886b305e401f8d1e82db04dc01694e9061d04c609b8da70c520f6c3a68913026260b46d4413182da04dc6d383db115e23dc4598867005a185c0d88d9d0cea04c468f86ab005a0a24a3d830fa5da35720d8c02d115a22f4c08981908aa35b46d295410a52357409ccd91061e360a098c675008e00b430b85a10b46167c355949931ae24f43cc87b10f6e36946c4828b1b2207342be84d1036204c409c898924ed06c624c8493263a11dc2d58b6e82db00fc09b8426829700b42d298113032379422a8d6d1b52369430b87bd0ced04de1c0802c81070f6c0bc8d2880fb1b9c0a5816c80cf19d441798a680cb100c021c36f2af500e633988aa805b00e469c80431b9a00b403284d100cd019601680431b9a0194033d2b1304501960168dbb0086019c6e6807d09d60d646a78dcb1b8e01946d980831a4a1e9cc0e40839b76010c5038dad0c52019c6e585a52a3a101c3a68913296e35fa03ec0431b76139c03e8dc9005a010c6dd8dcd0b42168c6a78dbf0dc62d746d6840d065a54a46b2407d805a140c6dd80431cf23492016cdbb008631d401684d103623492016cdbb00fa04dc0978083008601441e5828b07a239f4126848b091e177406d81db04ce112401641b186b236ec03e804300ce37342d285a10b46372c6bf86d3078236fc37181b116ba))) (q (ReplayFast.packedGroup 6 0x81401d81c30f9e324c0ce8cc902c200b437e87d7040207ec3e88ce1051e00b40bc86ed033a5f940e180910b3e169466092a1040a00ec6dd932b0fd204dc10c8486826f00b40bc86ed033a4a8404885a50b3e330451482050376070c01d8025076634e428a83f107e60f94b32938914b232849f68611026e0a920e1c0910b3e1694660802d02f21bb40ce92a11b76070c2ce821903ba074c28a8e0083a700b40bc86ed033a4a8404885a50b3e330410281c30b3a5f94670854f0076077428a8197118e121c3358c833092337464981d316c25b8c6324219843211f4be8871e838708140ce803b308505e60ce8205012200ec0b08d39005a167c6428cc905460b143de87b30a9a08542cf8a290b4a330428d83f30386014c0bc42c582c200ec04882050b3e067466482a3145216946608c851a7200b42ad859d0dd61e4c2ac97e507e217dc30b817885474d1c2cf8c93005a1bf43eb820103f61f447278a1919c20a3e1878b80833b0814048803b005a168c2cf84fb09ea04a42a285470fce08540ce8cd2840b024401d802d0b42167c10284fb0252335a102c2050b42167c04885a519ea00ec6dd848b0296335a102c5a10b3e024467f8025196206c61da8cd682f304dc6b24091805a0b640484129804a34e4228845b1b69024601d8dbb0b4a16840488489091e052c65f81290b4a1684c5f8cbe8297009469c802d08a2117422d8db7026236d2048c03b004a34e460085a10122327cc5f80910b42052c64f40919b76058404898bf029700ec094c177051e5d02048c08f0b4a16840fd8205041232fc591848d02522a7201dc179029600ec0168091260e05da0bcc03b02f20f5c2d2859f198200ec0bc83d71b7611d40d88c850b3e4f9464441b19b7611d423b803b02f20f5c6428161004a0ecc016859f036248342a0843f14520a8c39e88ab2866011c4fd96308547167c66f802d0dfa07ec3e89549164906c66dd8475007605e41eb8c8502c200b437e85a103f61f442cf851911de146c3f382150a923444aa48b32829700ec0bc83d702c236ec01685a10b3e13d40d8814b054611d428c851b0fce08542a48cd6854736ec01d817907ae00b427a8161036210540a5c5a50b420a8c23a8cbf191a1f840a542a38a322a3428d41b19b7616942d18c85197a12242468c9d1536168c04781fb040a08240948b2082f300ec016817909ea00b46dd867503e6185c01283b30b42168c2cf901b04ca24f43d88b63051611dc2d581b1105234120d8d74d0d4105e60168dbb0cea07cc30b803b02f21bb4950920d0a82150c14585ab08ee5b24b9a801325d630ba0bcc02d1b7619d40f9803b036205e414ac83b04c907ce30b87b70d4d05e60128dbb005a00ec0d8847702f2099c33a861703e61ec414585aa84cf168c2cf8359195d07ce1bc802c836319d430b8b630d4d05e633a802d0c2e406c14588010f6207cc3f7403b9b7600b427d803b08ee11d40d8848906de00b46dd85bb26f236b40bc82951b9106c601d802d004a34e42d085a30b3e06c46698d0508ba10f4c6b8dca836336ec01d847508ee099c01697e909f605840128d390dfa07ec3e8859f2dca23bc3f082a31b9611745928c892a92337a01dc02d2fd213ec16581611a7200942d2859f00760cbc0d88cc108ba00b4b7288ef0dd2615a0d8c161059600b427d97e9065e36ec01d827504ce1bf42d281fb0fa25b94477851b0dd2533410c81b1052e0b146268c712a922bc2197cdbb00765edc52f83850b7a16ec19798c122fe0d9a1c2c02d004a34e42d2859f198211741b7c36f1b950de633a901a865f00b46dd8a5f04ea5edc1bc80251a721bf43eb85a5040207ec3e885bd0b76160c2c0807307f639b46e5845d19762dec6488cc3061f0e1442a4267805a5fa427d830f118200ee6dd80251a7216942d085a319de099c6738cbd0b060ed401d8ca6861f00b4bf484fb1b7600941d985a10b4611d4a12830f06b20cbc25983b519f50d662d1859f19a60ed467e432f88025fa423a94250a7610f429e847709f616f42dd8581091a2534777819327da2b02187c02d1b7613ec1ac802d2fd236ec23a9425004a34e42d1859f0912122c669813107950b2e6dd80251a7200b42d1859f0cd65514165832f061e5fa429490af00260d641e084750912509466983cb88ba372a1e0ca5f089209d49b34359805a5fa42d285a306b223046534359805a5fa42d085a30b3e11d4a128cad317e32ba187cdbb005a19acaa282cb0b42168c1ac83c128c60f441878cac878300b43359545065e0f021acc02d1b7619acaa282cb065e42bc00986ef07964a843a483db06b20b2c0168dbb0cd6551419790af00260f2c1ed8e6511320f5c20ac5a50b3e33021edc02d0cd61bbc6dd954505960cbc1e5972525410f5e0128d3908ba116c6e743cb8b42168c2cf946307a211d424483d6865f00b42d285a10b46167c27d84f528c623046828cef091232b2165c02d2a8a19ac6dd8025076634e416583cb09ea2fc419743cb879600b401283b31b765514377866b215e0044009804707b61cfc20a87230f1a1ffc83789dd08ee112220ac02d0c2e18446e884091a550f6e20086ef291a0db4c5d8e30879700b401283b31b760b2c2008d3908ba0f2a1ebd4251a090f462d285a10b46230467743cb805a5514335832f09ea0f061e08013215d) (q (ReplayFast.packedGroup 6 0x353c00184d30075000e6df80831a9e1024001400d804a00b400680671a9d0036204802d026a134426f8dc7026e0034a448dca826b24ec44e83150f3a361c40d815d06664fe46b540979a4a00046dd8025008a04d404b4001800236b209cc31b1b2d01960168da30c3a0192094c025005a0246027947681071364bfd893a80cb00040128dad1b76368c021c40d10e9003643d8f95196d0016308863329e9000e2ff8037077e227c43e88a311ee229c433889d11a6009405f802d0fb616840fd82090fa2168c2cf978728f635f425784ad001a05142e894db0baa4c9432681c705d224dc2bd82ad1b3100060028dbf1b7600b4376800300ca010c1e98e31025204e40a580830a9e540409b80011b95020e032812909c6000c02183d31c62020c3a6889d02a617fc1df80911a9d054e0018dc88297019409484e30006010c1e98e3101061d3444e84d1077e17fc6e44139805a019c012406580ca00940228005005a36fca418d4e80cb04a40018005004a36fc6dd8dc90806365403288ad09a2137c45e8137000260646e582a71ae5019e02694828007010c1e9802d0006019c37681391b7a00e401f8422827300b403386ed0272052c01cc28b147600e42f2863129aa07ccaf3403994761844a7580390bed052e0018dca8273000c6e5802502961ab4b61848b0271052e034883b0273123cc1f40678006010c00280251b4236e46e280671a4637c445688bd0272052c6d898191c5a35c20a5c025005a0a54a674139800a010c6d080671a4637c4459881f1b72009433d8d7d1ae218b40a98d6880cf00146dc802d0c2200941538ec31ae235a41f18d7c800700fc32180431b7604e46d184d11b76000c00286050296116403383b9113a1d340ea88bf091209020a5c4d100060014016814b09c60efc44e874d1be2348c2768d26829700b427d84f51b8104e60948d25000600043028df10e9a22744828459000a36fc09bc0251b8e055c6d941298086368a03ec03523f5019e01280bf0fb616940fd82090fa2167c6508c99011e12346518a8f107e1b6a001c0431b46101469240018b4a168c302844f196e000c3a783dd113a0002021c02d0c3a001401291ed09e236fa002c025005a126c002949d0c3a36ec6e3838110ea353ca97840109aa04e469240059b460094016800509b2134c6dd8d4f00773a1c6e34005800a22743a6803a800b16842d180432fee01f425784ad000a17341df8401080a00946dd8d4f1a4a361c026893905ea0912021c8d504de00ee6f88c211b2a00946dd8d251ad6372420f9420804b34e40128dbb0076052c6d680431a9e1364bfb806511aa205c6e4826f114637c4610893f1a4a35ac6e5841f02a5010e0168dbb00ce04a402185bd026e36fa0a5c02d1b76019c09480430b7a04dc6df802d1b76010c033847502525edc2dd85bd14be01cc1fd8ebf1bc604c4200803b004a34e46a78dcb08ba5ff209bc5353182338a094d3f70085024626f8dc680cf36cc69c88dd0049010e01285a10b3e010c0488cb1036216842cf804319fe16842cf8043012232c40128d3919ae116c0338129029502462d0859f026e010c5cd85a519ea36ec69c848b02f6335a033cdbb0b42167c2d2804319ea11d42d18d05005a10046e384ed11de07ac03380908253010c09b802d0b42167c66b953b0251052e0488043808600ec69c8d4f0392365a021c16d026e36ec0128d39005a1f6c2d285a30b3e2e045ca8b8b135211740218a6109162e7c5628b73076a2e3c27693c116ca24bc5d0871711de633c1dd84750a45010e69c80250b3e04dc5c0845d0b4a2e2c4d385a3172a05b401d8dbb007a0ecc1d1802d0232030c24c814b080204c41f285351aa637146d79847102a010c0308dd1083e34aa0b6c16d051216942cf819d1982167c0b68289033a337409b8b81005a070c0e58cc9117e1514727864f18fa05e20e5c59f026e2c945c0809d0076059c6a141c38b3e05b4144819d1b7604dc5928b81007600b421e847504ca05e4a1481c3309633220e1c5a30b3e334c514802d117e1c6435082150a410676016812904ca0f5a0b6c1371b76009401685a30b3e06740e1848b03962e045ca8b7313522d0409483d7076a10f423b816d0c2e2e3c0f9901b13ee0eda0e5c03b1a7207340e9808f1b02072c6a141d3804a34e422d8d98838704dc01d80251a7216942cf8b8b19822cb40e1845b02ce35420cec1d3026e36ec69c859f0932067403483d702f22e020e9c1371a7200942cf845d011e2e040e981cb1b01074e047803b1a85073601d8d39039207346a841c3807600941d985a50b3e28142808ce8833b26846324179807634e46a981cb1b9d04de01d81f1005a04dc3de8617004a34e42d0859f02f2335c22894991b6505e601681370b0e222209bc03b0b3e02442c3813719922c940b48d4e826f00941e58d388123009469c85a10b3e0f2c66b403b9b76009469c802d0b4a167c01d8091033a04dc228845d025236dc29486170f7a36142ce89151b2605e42488c950cee0d8c6b74179833a024401d8137025200b469c802508a211746db87bd0c8e16741028dbb02f2099c245838682f30a2c30b9489134a0fc42ac4137805a05e4376819d25420814048803b1b7616942cf8cc1038604dc9888215042e074c24385132b71074e37692a10fd65a1209bc0910b3e) (ReplayFast.packedGroup 6 0x44c00887309ce0564bba8a8b30d21ab4c3a8179290a1cf4a2f82439cd612620bcc0150be6517c39f8cca82b3056420c980102f23ec210ac4190cba106430983cd002e057c51d80133002139c3ff876324b6045c5138b8d0f1a1e2cbcc863316ce387ca6c41598832184c1e4810910e605640bc8a8b03a70cb4549914282f3106430983cd002e057c51d83c90212004cc0084e700fe3a0431a8e2b1cd653645f4849882bf106430983cd002e179c2f698bd220618bca074159865a106430983c90212437a09ed0cd17be023a098c0350115043e2af8c1503a630fa076c13d188a15c461540a98d56125433a88c6813f01dc87886610d5a29a4206977b2d06392420c801924de027c24a899108d2085c087931101da01fc975849d1d32374c73f8e931d363a445f180a9012d027e25c8077912a01a4c4a8069046224f42068ab7003221a41e18077049e0af4072812f05de140c19c880e80ef26e47aa401980ee615400c407782b204c400c8ab7007e49bc31b893d081a54cc6808e5509ee0f0c275859930f25354a4c9735116e26941278107042a01dc04f826282b312e400c4131a3d20064b37893d01ca093c7354019a4de01a41c381310486006453487bb02f21cfc39e815f25d605620afc2491816034a0acc0690d5619d4ac583870f6a43e43dd8495051608344c8953307f2056410b94710786057a133d2eb070d090e39083868483014407780eb0d665cf2115c79f22b90646573943d15c505763698e76821300e43889102812f48d4a8e4085845a2df203fc09d2b86025c04e807f13b22eb203fc09d012e2b3440396a706660e0c0428bb90e7a1fbc03f92130f1a042203fc09d06662b341c1807f1776089cbae87fd175e05749758b41069605942ab85b682bb2eec2d78bc3135a50dc50d4085813a5d7404b8acd044e061439b8085111a0ccc403838327ae0cdc5d782f124263fbc084407f813a025c5668227007e5d7403f8bb9030e034c1a9835d175a1cdc042888d27ae0cdc5d782f1309104265a089e9178502163fe932080ff5d7404e8097159a089c0848bb11df623fc445884511f65a9c39e95b917861ab440388a9175e1fbc3c78779007e034c0c8835306ba0c1c5d687cb030a0bccb02837f1f82021488a92df066e0cd403f86070e6a53ca084d75d2d4e025c39e95b90d5a201c3f787930f1e22a43fe809d159a00fc3548f7501a60644c7f876d06a60c1c5d693a3030a1e5c8894097821257b4b53809d012e2ebc0ae8bc30f1a08aa0aec241013a5d740848a6524de2ef4a2488ff128a08a47df87990e0a3d940ae95f1028e2d0454b921310961f7c2b389ad2b4a2eda120c09d012e2ebc084926f177a29941148fbf2bda5a9c3e9877904562f0c7b28f6a8457200c7f787ef1eba5fcc1a3835e812f5d74084809d14ca49bc5de8fbf0ff208ac04b877f17864bac5a081ad1d66023a04bc09704560e3cbae8109013a29949378bbd289223ec44882291f7e1fe4af680650d9a1b3c35c8753286a2ed4186836525fd025e115975d02120274532926f177a512447d88911f7e57b4b5387d30e5a1cbc5dc8bad0dba025c0d681b316822eec9758bc327be4f045db422b86c202741a5837f0455025e04e975d02123efc3978bad0fa61c9c532926f177a512447e890f11fe251447d82290ff25a9c12092eb17861c141bf87a9012e2a5c1a9814684830d8447e906316820d2cb168bc32b722b344c98bba821300fc069803f24de5a9c04e938b04824c7c08498d110260d7c12d80af017e09745af8b4117822ef456689ed13e909061a9926f2eba02746278bc1177a089c9c5809d17861c1404781630f921f4c4f9422ba5d62f0a10cc995011d08262b6808e800b059c2b48004840b472c3d091cc84031ecc3dc87ee83f7087c1ad967283e742dc91690ac83e32adc98f41eb882619720eec1770456238a0eac4d11ca2082a0e9c56b1875073690192c8836306c424341cb8fce1cf466341c98fde2f5c338419587ee1bc423a8011003a06542488a5f0b7a25920e1d01708be39ba0d8c0b1110653da0cfc3771e310676047909282f73814709417980d2045cbcc976682db0a24253923d201905765de8bc11eca56ac5dc4153889614aa0a5c1f9002a537a09cc0731f0904de16486f7146504d67738f21055a3d02000c00105f104a6000939a823b000450040e98002047204bc0012789020e000881c80df000442b406780021f72032c001121500ee7898f17089e3c82016ce2500e1009623e821a801b59a46fe89851eed00163fe965d20e5000e20e819e8003019401d8dcb001a371c6dd8001000600b4002802509a213ec2768d4f00ce010423a82431b6500960168dbb0002000c002806f004a019e00080031b76104c3198fd530b90096037800d1b8e00b4001876500ce22ac3d9875f0076372c6dd8025000218cc30885a108ea36cc145844f17ae12cc66d859b01d2079c4ed406f801a371c01680030eca019c45587b30076372c6dd80010b4a1684aec81370a6e16f4227961508fa32fa033cdbb001a371c0008003082600b4bd4847b00de1244c2e96d70b7a1bb4276933d1c3100ee0068dc70006385c016400d800236ec00688b0800704a46b2800302723632006c025089a11646d987831b95000e0328dbb012e04a4012802d1b9235940068dbf0106))))) (q (q (q (ReplayFast.packedGroup 6 0x274553811900f901de005913f226a036401c8077111d00e601c98bd0e1a440a06cc07901b2450c02b80a3225e424c04e8fcd141a219445294b51a261374bef8f3b2c2644f2051c00b02be44fa03ec057001644fc2278459226644f405891531376631c79d88ab1175017e89791410802413c33f84d1226a113c22c9855020244ca02bc00b227e017c03e80572416025e03b83ac80af3a8c04b90670142015c84995811f9a00c4005913f0c6618d4822903331ca172204bc00b227e017c03e8ab700d2640432e405f801644fc0af93e32126015c03c80d90d89015e89a800b227e173c005913f00ae450411f8ea3225e017c15b80772126419c4db903318c244c40478633225e3a8c61b8451032a44ca02fc00b227e015c8a08ea321262c0c46c808e80af002c89f80570b9e44d202bd0930d0a2912005c6430016015cb79909280af44d432198550016450403c8a7912c2040c849913500ae002c8a0805f2066190c03c912f084e0ef42278459246244cc89e80b1294a630c29a863e80af44d403e8289001645042fd817500ae1024051912f226621d404b8ea3006207c202bc057023a1b940059141077a424a08ec0570016450404b912f27c6113c0278075a26602c42ba405780fa0a24005914100be40cc7e6947b10ca229403a8097225e4c0443d8056812f002c8a0817510ea3a8c22b8243226501d6321807900fa0a24005818b2281015e89898c52265002e89a805f206601e403a8057225e00dc204807d0512225415b82bb20ce3a8c4b0823b0142002c2288c3722666314898806113c2345cc47850b028a127c26884c9227501f603c80d280af01d40ba980100ae225491240758d0a190c03c817500ea034c44a887503a63a8a03ac07901a644bc2048fcd00be40cc144889528f619fc42f874d00ea44ccc6291310ee652bca8e40759f9a0a24a3d885f0c4e2254204805f2066114475182b9212601d4833913111f231fc3b9405f80be025c8a0807901b2047202fd1330c56017c129864300f244d4051909301a6027408e91412de617eca5b960d1232246cc72882d10ce01f47e682b51d4625847dc411d84a601e40699093112a04747e69801056e4ad489798e512c256f208ec07901a6424c02f860119a2320408c89610d6644ba080d13d02ae26ecc4140978cce025a051c407081244c4503912e812f01e404b828901a5025e321811d074e17ec315805f047201e46c59135042a04042ec8859121220cc45e9233114a39a434d955304b21b2c89782631d4600c405180971bca527c40c82692fe203f42398221035e062403788d0820344d4321811d0bf60954365869b124a247c452887d2aa661bc8978407020244c208ec457023a3a8a12ad1350c8601e46c58255225e085408082632262025c75141018c8601e4080821484ab18ac2048ff104aa26ba10ac0d90317085433f411d80f2113c89a912f0207098c10a40978bf608e42038d8b0062028c22b818b012e040c35e811d04ae244c48e904904aa1a7a12bc6df00c20e943a6874f1016175c1f097f1028a44ec285932684ab1ca43bd86ff0fe60194a7e411d88ae028c01885fb047218a40308407074a3ad42ec93c712124f0c12a8827106222f473487f329923ee4a4f97f104b208940d5877d0239062e0518457012e11ac2368031047218a403083a50bf65834aa8967104ae1b44437886d0f3a39a40c5882d106a48ac9198913121253247dc949f2fe21a7c8248731095208940d5877d0a4e2392131d13f02ea21d4021840130aa44c472990670cd249c42fd8289224e424c36996f1122e48cc792869922861e94a4e913c842b44fc06c80d3051238747e6947b10c221f410a840d22625bc4849421582ea21d410a41d3a27e036406982891c3a05d48a08895079a60040e980131f9a44cc44c843728f644c42348dd683a73f340ba9141033a115489e92f11e7614340e942159d460364131913308ae0854898840d17fd098e70e913f1d46090e503963d2261085689f963d1c39057e00b913481b30364131913481b30854200815f04864504c00867d01b1090e0af913f228617f489a82151c3a101c8988a072266090c751803101a60a2422b81f19d7a424a0afc21503e2090c75191351c3a44fc2039131140e44cc200863d227a11540af4263802e085620082151c39090e2008e1d0486085610a912e848710040ba887483e310040ba81f110ea3a8a0f8c0bf0286387401881190802034c14498011f9a005c89f840728f644c44328a07106a44cc1349141156e419c20098011f9a05d41e6801101a60a2470e8017227e101ca3d913110be281cbd48627226607c44e19231075508560ba8405081244c4283913e82f34ad48a0415f97fe1c9456b4159956a5a2208bc2270ff616e447f88e728d6211439685c5080e573200bc0171052005c20c93b109310426aee851c802f106432e84190c26005c3b4887300fe3f9200bc0170832600427382c6802f106400b82151515005e08b84190c260f3400b815f14760f24084865d28c2290c33a92050be504260ac84190c2621cc08b83c902123df41e6801702be28ec00a98012eea61a4c3a85f328be1cfc18194c4822f106430983cd002e057c51d80113002139c31994850cae17dc39e8117144e201412186ac82b3106430983cd002e057c51d83c90212) (ReplayFast.packedGroup 6 0x16d215cd37520da5e5a15bd5cf00150ace38a94588497092c1d042ad8716158a153ca2f0d590a96168929085470a2c753414b89e2052a14dc035164d0a5630a92ba852317d425e421f891e087a147c03f0eb109be11f854a81af0a6c06b42698c22163a0cdc2310335098e2008b7e819b01dc54280cd14c5095e52480c91571016602c926f188509564b893f103fe3e4c47e40599836016412b814d04a9095e60d8ae504c6312c12b8b5918f629ea12ac2631896095c5ac825507163d0202cc05930aa29ea02ccae504c6312c12b805884c74e2c53d826304d22f04623825716b24d5c72e426984ae2d64134856d183509a6623825716b24e2cc4e8a7a84c72fec60d85af271629ec12b8b59035a263c4ca425784ae098c5e0838904c62f0460d86950f3201fc9bf426384d2311c9758c4b05c629ec114826317b21aec4428c1a84d30b8cb498263a5d6312c9ab8bfb06fe1dfc6238ae5044e306c130c56b1f8d07463fb96ae834323fc47e884520c606840fe81d084b315a48398e9d0b65095e9758c4a84a7094c571425595ca05945ac425395ca192c56a4243a2da00e4266423b95c629e40438c0884730e34111856f0d1e19243ea84ba843f202408e92e0842f1ffc4df8ece8397023c8648017007e640404781cb07025d8c60d41cb811e087a084d26f0206027c08196830c3221d41e68011042e4d540e587e10fc61edca6a9869093217cc08483fc843f009c56b41cb8206005c30c83c9079a004410b84990922042c10f87150522072c700421f811e3b4486d42178c3221ccc00808f2f2d085697593dc84131a344ea41e38e6649ea029c497219100e6029804d058e00e402a893c834b5f3c6f3403980a601341638209034a1974905873b03c600e4a2f41e380aa011c04b81a50412078cbb58c090c86301c10a91e91691085634286d7126a240c9f88f73181a15b44e941a580aa011c04b97cf002600bc0268055008e014c04b8289034a082404b8bff2192025c0298055009a08547d6831b1c95085604b8053008e004c44c843708d23ec418d8dde834b380c8458fa5212a5dfcaa781a510be4244745874d113210dcc5b908c841301340298098840f16fc01041df900e49120e9c70f07a90676807824b082e3eda04cce6b0fe1025e0ef807f00a60134163868503a601fc04b8207042a0674023820910525fcc8f4809700aa38a4c80809883a7011c0ce8053041220a4bf991e9012e081c02a83490f2a074c34297530132386c6f9832318490856918910526ae593a0cec0970339082604b820713b2197204bc07f009a025c0e9420783be64040f8c34d0015077e03f8055127a074e029807f009a0b1a0e4c477039106f63b4865c833b49bc0cac1450931062e4aa808e82eb102430293f9040e3ab4437415f8ff6084410b921d28ba02fc1958311064e0cc20a2c11d30a904b63f19718823b05149c5826124de04740728353285904760a2811d04c208c4937803f300224f40968921092203940cd80e32546625406e938b047e057cc14835f0bba28842d68a891c6233e4b2a8ec50005057e0a2811d04c2038ca3b4145823a49cc118811d215649bcb70411db12a06740ca811d02be05149c581bd031649bc1a981750c96310a0bad62b02ea310a0c5c65d031604740af8b4b1da2023c0b2814d1e3d06f69378145180d06760a2938b24de31120cac195271605149378d14832b04740af8145033a62540ca419d871649bc5cf4195828a0474118819524de0e747358b390fbe038c7a08ed52aba0dd20cac18b16ae30642bb8bf902ca087c3bf887910a625649478c4682eb1a343fa8705032a252436a87d302e9065638287d90faa250cb17418b828a49bc5704175925a1ea20a2c353023a4e2cc4a814502ea062c1be81ad032a16bc2964195838e2f8405f819528364c4a0cac1c717c216bc0ca81bd2625062e9c58be106a639ac05f818b02ca27a40ca8ce51a325a8c0fe89aa832b071c2d7819520722e0a0cac22310ee08244fa418b8446071c9c583532836062c59f8b3d0c9649940c89434831702fc111838b2be22cec5898b2913ae1a34a098b050dfa2cdc0b0937d057218ea0bac145023a6254735938b06a603945a5817515922b2c563864b031359f4346943482eb03949c58be106a657cc47f894502ea06245d28705175220e20c4c35316b21c142f5417581ca4e2c5ad4145b12a04741a981450b5e4e2c0ba82271cd603945ba8b7916ee2dac7b5870508221a340bcc7d3109505d655f815f81ca39aa0a2d895023a4e2c73580bf02be2c740a28b1482bf071c2d789e51972329420889f4828b2c6cb978b18823b08c4c49811d24de0d4c03f814482af1b2486d4145977a2ec45668bc1177e089c43b411d823a4f4c253411d956e53c2081c08f2191040603f90c881b34bac38f831681472a0449d407d829a0e1a03bc0c901962d0203ac2b31425017e399944880af0c7c18e8f7c8017002c03f909280176154414828b001638740ba91352a5e126424a912f112a45040ce93e3089e11640229133227a11e405888231376077c0f293d11e76449c92e86b114424e7c18890ea8017002c02b81792126023c02b800b009e028c897844f00e9002e0ce8175001644fc02b9093013a028c03b805f0cba01f4283913080fb3f34051912f212601dc8a091350c1a)) (q (ReplayFast.packedGroup 6 0x30b405487090f321c7c8b5815901520064616870915c605a43cc814914f208941c5837f07122d5c5fc8bbf045e614451181b91052202402c871f2766306415387f325ae3df461a802531ea4e9c338894682b302a400c8c2d15c6052453c822518822da42b387f711fe2384b94849b02b20e2c5ab985100b24b5cc89415995c602a400c8c2d0ace5acc0ac985100b10306384877f06fe4fa2054cc4925d62d5c00c8c2d24de31042b48ae302ce02a44ec8be706aa4eb2054c01918924bac0bb8ae3185a2d5c0b380592c123cec1a98c4925d62d5c00c8c2d24de31042b48ae302ce052453c822513c6277c3fd85b5078a4e0c0d081810102032423f80c7018227fc49381770a663dea00ccae324de310400c8c4902be02a40b7415f96ae49bc62080a900b22b8c11680191892052453c822913c6277c382835b02fe2fe40dc8c1900d625d497289f31d4a20e45c388ff0fa61cac3948be7186a221c42581970d121a4c10d885d02be538a0bfcae3015201641ad801918921c149378c4106fe5aaa054c0191892052453c926f18823064c468b5718f62b8a04dc56f04a9006660c806b24de052400c817f0152026c11d84991c7100660a48591030e03bc937817f16ae29e460c80c9034e0a8c00c8ecc834f052404d823b093237620c3d26f02fe1c542c881490516061c10b809b0476126471b41878bc61dbc31b86a32bdd05fe571805924de31040a48a79183201aca1d88ff108a58240bf8c09013608ec24c97491c7216444a0417fa4de052402c8c4103ae2f9c53c943b11f6232460c817f186a4f049f29725187a0f4c611842f08dd05feb04926f1882263c87f92eb128105260a4817ba4de31020a4d38b18922b8c0a48b57312a05beb748058829361549c5811d00fa0b8c0144139a19205ec04741258c665daa08fd0db01eb005c86440ed841a01f6c2a938b0d5a4e2c03e80ed127a027c127970e81db4e2c71f40db875e004446640ab871602aa06cc22101920822054c28b1e5501ae03592eb0152069c07640cf86b60162054c06b27ea01ac087854f23d201ce11681bb133600940f6406b80d6069c240406b80e601ac0d3854f17c615cc615938b14ee032457080cf28c62fdc1be878b019e152406c805906b606a40b28f0514ee073c42788452e92301c0548e4f259a2ef4077828501b64e8c132829681b71e2c40187c281b31e2c42140cf8f16210c57084b71866061c02c80cf11d621240fd40cf893612dca208c32815301a441e407380d6069c5aa406b8a9e15b4ad785652b321e2c41e938b16ae1ff43428ab9044e16bc52e806b169201a403f849d16824a5c4cb8b4d16861b1c08a807316a2061c568861b0fb223f4480850f118a486c48883d3024a1b5ca05848701025474054842d0e9a17e4b26846280e712dc1d883e528c60b82035ca5d157216bc20080870932026c71b402d80fe1e42007c00f16822ef4111807f0a9e01cc532806b0b0a2ecc24e8bb702d6033c09381ff005a5a8a067c22326c102be49893b9059902ae3fb8c0327fd01ce9c5806b97862ef45df8b4100fe0e2c82e8bb2801f1664007938b14c9003e2ca81190b322d045de849d01de003c016c7fd177d003e5de8bb309a204645dd81af044626c44da807f0a9e257c97788fb11fa240447688c52436049c092944b01ea03e407d80f7000e2ed45d586c7219200b4035846700e6052400788a712764c0c5df407380fe14bc3ea811f177d01ae216868517662644295402d84464bbc47e88c511f623b40d7895f09a21e64298806308c211943bc87d50cca052430286851032003c1598925114e016434c9765077d00960a68024805301fc0b190dc804b079c9fb80250156078401f802d0516013424a84990052109c64382a1207500a60168499092a02ac026806b004a07840ed803f05161034039835f1442086c62b811502de2c7c01485db2bb501ce035835f03b607843f380ab009a4bac1c0802d092a0a2c510833f019e086a035c02500e207840ed803f005a079c026945700d61254057842700e60e0404f87e70fd64bac39c873f02fe170c0d880cf80e20a2c0f3804d022611e46ee810f139d02be01681e701b101ce01f802500d6109c1c088070ed901ae055802d0516076c0f0804d054201cc035903b290211f4bb683ff0272201c3b692eb31150096055802d0516076c0f0804d01b61d8c05794330d62104c0128a82815f036c3b58769005a139c03881e7015e13fc067831710364dcc91f9153138d02be06d876900e2013405740db86be0134055828b005a47bc97581e727ee01c40ed81e114424b9c10d80af270e232a057d0af062d02ae13182150802037c03f80db00e2078405780b1015600b45b084d104ce0e7425387e31322379a131c1e727ed08560f3802d01b64fdc24c40d9a8ae1262016c28b009a07840f380d9270e098c51a8b17005a08549c8899d311a0b22165d1c9200a0ca48ad42c9a1925a4cba8856084c708540f081db0516086cc46835f06820d140c9833d160e01c418b421583c2076c01f80d909a2013497684fd0592086cc46828b06be065c510819304c6037c0578825042a129a164c0d909ea13f437e803f0b820a2c02680ab054242ec2119645311a01646028c07170e2b5206cd88d009a42bc0f0903b005a0362162c4952e4a126215ed1bd2582) (q (ReplayFast.packedGroup 6 0x1f84934839701fe49ccbcb96f92aea1bbc19e89c503b244a2024c08f009249cc9ba4049846249a4097821f007e5b6c02482b506e21bd2024c08f26e900a6049813f046200fc0148ba71026063432e987f0276639caee8131080207ac8f780ff002e4f945e6809900924a8c95580151e7214ac04796bf16950126118803f0276639c07f8017058e01fc1758438805304c400b81330052073c4c692d2805307ac098813327ca04bcc3d91ef046203fc00b957930aa078428285090092133c8b88585032628b401441338d7e19741af834d036d04c632e848b03d647bcc3f8cf1026204bc7d5813327ca04fe1af81f08267077411880ff002e0754608859700fe0b8c9c58068826333c432e840130fe08c407f8017007e04645d3813b1026639c0c6852b011e304481590b11c125dbc75492ab1f6103fe016985481c3005c7f6803f202a390c6478eae8173005c2cb408b813a1a440fb40358d1a2d2a019c4f90f8d005e00b814500fa00cc1278035011602e480a80190da63ec205cc14500fa00cc00b824f007e103401a808b142e100408c80b91c8646a40308cd121b502e60a2807d002e00fc05c8dff003102e600b814500fa1034019824f006a022c05c800b04961d441ad8a93235a1a5c09f92eb097d02e60a680190da65e52045d1e3056e405c196814d1ef500d61278033028a103403e8017007e046401a91df1c8a46ac80b8a09026100d60a28033002e01f4206824f080200fc08c8a17003237fc01a90db217a04c47d84035abd21b4c6c78cd08067093c01a874b023200fc00b814500fa103407f83812c3602e407090db1c123c6c85e80330115038627b81b4817304cc01a8767023200fc00b814500fa103407f83810c3a122c10f81f923da004c5d395dd240e5c54be88c970386052c809947100fe4bac4c38c6c806b0e0430e8145081a01f400b821f007e046401a91ed25624d749038c97011e03849c597ac806b046401f8017028a01f420680ff0c3a122c20084f709e200d413a81b521b6382485e85fb00c2072c11f938b0171072e70484a70eee3ec20dac03f0702046400b814500fa1034047806b036903fe12791df1c8a43748d59017013a1dca01ac119007e005c0a2807d081a0e0427b81b509e2134409983530802087c127961b2716070c86d8fb11c1242f41d490c3046e00d4835877308a6022c4f0868f027e03fc67041c3811e39dc2298f5f1c6a0a7c8ce40b9a6820aa422280b90d0504ce01f813301a506d67208f7723b2476c8d3829f21b104ce127861d026647b473541338396051400b806b081a13dc144803f1bd10386809813308be070c76d8ddb0ee63b02056c64b00b1015634690dc808f011c8c181f3015a01541c081b504564582056c02d02920e049b880ac80ab457c1c081b4808f460c27c92b12a660a2c3cc81fb09f2015497881e70bba16742cd89672616011cb098ec90fbe3eac07041f383e6460a0fdd0c9058e01fa0f9c24f079e0b2a0dad097040905c6aff801882a34da43f7411180720912076c0fb05ce3c1a059d49b2eda0bfa02bc863319a14aa006d1e909a205dc005800d00ae0444270978309b500362689077001a20a426897f331ed024ec80806d900e498c1ae806d0cde076c049881b04161414076409380da19bc1f3406d900e1634c80806d02a228ac955806d005a201c9379213058e07b2036d9010cde076c40881e1036a0d7427f881b27ee00b43e38151007e1d8c9558807051607cc24c84950ca6104c049806d02e2273c059829117ae28f492d4171845a05c2049c9dd08ee024a0f9d90127ee054432a811d0931078601285d482a34aac3379391320205440ed802d06ba62342e3881b02ee175427f81e103db481c00741e1805a0b1a0edc01702026404016824f100e498cc4681bd84820b1a034c17700d105c60b8827083631aec40640f3938203ca0d4cacf2a46292208ac11510e104de3868137144d061e7738f211e3a2d1c7894099805a06a40de840103620264a788bbf0c221da495d8187007e01fc86e8fb12ee63824815868b2e165044ab04187837a10640d881a9315e294204cc02d03625cf40de8099051606a43b486112576196431881db00a20d7c50581870481076e3b4835f007e1da40de8611152a06c404c81cf8c221da495d81bd30fe0fac32c86312bc20a2c0d492d319e209a4adc8a411c2a14020d8c1bd0ed2184412792ab28ee0d7c00a92bb0cb25784c3f87ed25a633c41f586312b7255da0d4c1a90ed233c43b4859125a506a630887690cb208b43b4863506da0d7c04293871042514c12f80251e89069e35c879b2651061e9c5906c82ff4bac2ca417b84ea04e624a813882df185430782c72e7a05bc975938b267e203a0b7c16f2b765fca0b7c60f2a2903b69378c2b311a2d3c539801901da2f3c25a8c1082cf153cc4d40edb11a03b40bb8bb7170a2602076c17726ae2e14b9d8bf2813f1fdc2b58962808f042c119824d24ee011c92a4069acf62e147be402da4de059c0168069013d00b60b3802d127a03b424c863710e62942016c167005903b64de932c813f03b404f810082cf01f408e415f8c8610a20acc65d1c1902a60548fab0b7d052603e80688153267c16b81f2810b08b40428025252500660548ae3003230b40a48be7030a0d54a9a817a8293056411a8f910032) (ReplayFast.packedGroup 6 0x1ac03a80b913450546c80802d020e05c209ec80702ee62bc8b68dd52f6a0bb47ae40e19c62038200ec2ff0602007442d407980f21a34083815f0da901be1c980fb00dd04b6096813d009e4cec97581eb038104f6016812d25d603bc13b81eb027a5dc400c87c50a9e09fc0ee86fd017e0d4c738926924de5be410e879500b2263c0a8821f042620e44fa86d3031a4d945a14151abc6000a09ed2eb03ba04b4016989b1ce2080419f96f8826f000c0ca808f00ae460c09e84091c7904b609b827125d607744108803005a0244c7a973d057e04b40a8413784ba4bac0ee880324d2083c09b4283adbe09d213cce31084e09d602b8002826f0264c7a835f319e2204389851f1d7e04da12ec27125d6077441087491722065c12e880300c209ec169820d2b72102c28e4271a5d603ba137ce071c1d01d603a80188007000c3c842698006577a05cc28b017104de1458136837b000c0de4267800639ea0d4c00303510996001922884af000c12b41df8516077a0bdc00302f5098e00182c480a7000c029425f800650e2066c0030199072614581c884ab000c72c40e78516039a0a0c0030281093600183728497000c24e424580061aca05ac28b01690906001835080e3000c038423f851609a211dc003109908d600189d084670a2c38042318006186a117c0030a2d08ae00189e68443000c411421f80065b1210cc0030ac1084e0018212842f000c4ab421580065c9a106c28b0df1082e0018efc81e3000c07842098516453a102c0032d2507ee145827883ef000c6fb41f1800660aa0f5c003294d07a61458a3c83c3000c7e241dd800653b20ecc28b146d07561458a2081d7000c07540ef800603ba0e7c003092d072e0018a56812b000c04a41c3800629920dbc00314e906d60018a668337000c537418d800629720c1c003150d06060018a4a82c7000c53f414d800629aa0a5c003149d05160018a5a8287000c536413b80062a7a09cc003154104ce0018a768263000c524412f8006294a08ec003149904660018a7c8217000c523410780061252082c003154504060018a5481ff000c09c40738b0e01ca014c029023a2c64bec800b06b632d2014d26f00ae1e42001c02900060402074c45d16550396723842081c74e9413740e1884e015a06ec02d105102f601697f280fb01f41c340b98ec21d9c27b861d04024de4c2d988b0bed02a60c081831031015e0a28c0900fe29b41738bc900ae02a402c926f180e1fe403f82e717924d5c5f680b925d6303402d8ad48173301c5f68b49035a0862054d357311a0d7441497f30a49015e03f8c0914da0b9c5e4935717da2f74054988d16922b54221818500ad02a602c8bdd15aa49bc0eb8c0680c35fcc934802d0586084415f82dd009e51dcb98405babea23f448788ff128a0d6c1bf870505aa1b4c41c405782ca0df40744029828a00fc01480031c6d00a602b80032192023c03080a90052460c01f807d08020464144842300b62fac05e860d2ac23a0a02dc05b000600fc05c987f31ce248205cc05b000600fc02b84230c6602a40149695319e35e2014c02901ca51d2054c05b00c200a400190c9011e015c8c1803701ba01f420080b90152026492987e5077e229c433829b20162fac9ea86792b6102e602d806100064324047803f27565a5402b918300fa100408c828920522484118818d020e042c054809924a602e4c3f98e717d637eca5a40b9b19e0a0a054c02901ba038c2ba405b80ae016a030c00300c200fc02b842a80c300a407192a280b700fc001842a80af000c14480192192015c001807d238e000c20081190c0e1b4c3bb8061238a103c8cf40578006093c8024029807e00a2024c70324fd00a60018142803f0fb44254017804a41a2001c00300fe00fc7049855007e005c014811d084e122c0018231009203fc934839d0fc6007c03f931f04ea02e200fc23100ae016c00f8003312a00a407f801706be01fc9188163066642dc87280a32059016e5208025072d015e001803f00ae05340694057846200fc09d81052bba2e9c2d680490006625407f801700b614ac2248d5b0152015c06940a9a7164d0202bc231007e04ec08280492bba2e9c2d684471026625407f80172b2e0d7c83d80571181016e118821f007e052cb70401f89a2000cc4a80ff002e1c7c03f816318cd000ec2a821f002e03fc0148049271604742458019312a0d7c171806b00061c7c9a08401015213441548289007e04646ff828f0022016c00f801d28ee03840d2988f174502a63a48197147262c405441118be230e2001c2e327166254024814d06be0474245823101fe005c10f803f0516044409d80e301ba28848b8812f057e09d4001412f8516087cc4a8231007e047424581110276038c06e835f144245c4171938b002e03fc0a68049305217747d5800399f2000a088c04901fe005c0978ea105850126118821f007e01245d3813b020a041c1cb9269073a0d4c3ef8ad7026204cc1ba811103d22d2c60e89e9182d04c61189269007e0124aee8ba70b5a087c098414b8052005c2134133846249a410f82e30de904c656b808f0032305c0b18e27181d01260978231072e0124012819a80930514047840104620a2c09780ff002e00fc08c804902aa04c4b6d89fd00b644a47908de12d963c4a098c12f046201240aa808f073a)))) (q (q (ReplayFast.packedGroup 6 0xb0a00dc25109f64bac93a9341289a112c00d88968113018401f84fd013209e2038c02d004a0184044807f00e10226012818880e313ec27e820680c34bac38f876724250146b47812a808700b4903402f80c200bc021811f00a2115c86490c321be3a3c50383a921a642f4371808900e23ec431092f11fc901c6157807081133824044841b2a5e000c2ee85bd2b1a497404a4071846e18a42fd892b129e52f442f4051808603d40288e96805f010c07a80511d2e010cc4f802f0c3a13dc1e492b1208603d4028811f0bf61a1422b90c9081a3ec49038e090152430c85e823729d21a1c74783a50c521dcc42f885d21a6030c2eb4051a93a01c2021c0f52192436c04880d500e2187402190bd0122014434280e901b63ec2074c28903ee129a06dc685012201c4028954d083607e427880db04de02fc86c87730d2e253c5128453044a0dec9cc40db816209540f881cd051211a45128e088123024474b40a38f42459a038c0a300e2035601d927081470924bb180588123117c86c407182e25e5a036c07f01ba1f1c13492eb00da54540388b4121460df40b1807718a101c686e9207056249c4074909a80db3a7c746832b06260ca47268e89250a397a008c325210e437c0af860302fa0a24951801300223ff406d86bf005a4c34321806d1e2637847268f011cb6117444e88a7114622843a68837121a48cc7a0843510d61e842e986610cc6199c78b807101aa5eaca938eb90276304437d810480e33c5c726864300da437c08d819f0de23ae478a870b07be1fe40d3406daf2e01b401f86150802049432d406d807e5f3a030c0dd21b901369758264808b00ec15f401580e20144022926f00ea013400a878b0b0a20f2026c1c90cba06541414015afe601c4028926f00ea00ec00a85dd0e32188c0b7926f00ea5c7c01d951505be52ea00ac071009a0144022801524de01d40e484d1152a041c036880306be098cabb8061291e5c72030c075007602643d9820113f608240fd827b00b60182038d26f00ea00ec975826680c30a240d2403b8076013ca3b82b525d607ac0e0806103ba01c4c1485df060a3ff2036d6d503d1018601d92eb03ba016c01d8061056a013c50181d92e6101a6117800a807700ec04882b500d2016c93792ff020e3aea034c03b00b60ad4c1485df00d900ee0488061056a013c15d807121ba01a412790c90146428c3d0832b183a3c4c01d845901d63c72051c03f00e2093c85c832501b640bc35f90e7215260a42ef806109a207cc051833303ea0774181408d8c0a0232075c0b1318e0294a06858703ca6304635815527a217b40ea8306811b48e44944069812201c47fe405387ea0fbc029406181220aec03090dd056a02fc04692eb01d601a400c8c11049a1a348648d03020e4bfc5e780fb027103aebdf808d85760184034804f0eae02942cb8c1080d34ac4038976f00c3023415a805b003a0184034408daf7e0ad4075808d020d03ae038915b23920cac7b440e3803a197206bd37901c60724bf240cd8a7e51c2057c707072902a67048fb1129e42f2052c0b101d5023697f805a80f71aec07d839304523bec066897f0cda548c09c88fb120e01ec04090b524da24c433480a1010602940469010810704a404193f9015221ba046c0fb035a06ac05740318cd20284018808d0ca2209c415862710ba035c17b827284271cb428782030271081615f804f01d507ce708832b1bc107260d480dd28b2024cbda41a983521c54975801d170a3c6a0d4c71505f5068e3fd82bc834328740da418981ba0b1a08ac6c7022905be308816e82e3009410a416781ba20f20afc02d050d017e4bf805e82af19740ab4151844609620a4c1c91135051e03a8ece826b027409a413d820e432209ccdef1f3504860d48ae081bb037403a40cd919e5122063c477084902f60668b4b18d2031c09c407d92be07fc262407580ea02f403e407580ea01fc001407580ea052405c4075827a04840a4802d007e01d4b6f83b3048a07cc76696dd23d2095c56b413d829209d2090c14930ea00b4bf998a681730074001407582920652036d357051a559c4d9405ba4de084c10f805b24de084c00e821f00da0064173898f024202e40168353031a059487f81b728ca007405c835f012e01d4aae95be824349bc00e8205024202e404c8643005a0d4c036835f0032084c4c7821f04560b9c0c689e902ca04643ad9515200206da090c64325d60864047926f003a081405c83530032062410940b980da02e417380188173007402c926f23d202e4109818d2dd2087a05cd7f3023101b600e805924de2f540da821f06b657d447f88fd108a418c02d8b4300da5a2c0d1821902423fbc360823480b7007402c95f511fa243c47f894506b6006497591e904321c1402d95fb028e08d43e986d30eba0212036d26f17aa06d403f801d00b2087cafa88ff108a0d6c1148b4304865a2c0b281a304323cec7a08121005a0df40d08167046900764038399003a087c1ae8241030a0d4c0368165003249bc4d5821280db007400c988d16860b9c0c6401db20201b400e4075812e5ada00ed90106ba201c01f801d01c23e847ae9901007e0074070835d1f424f6400c988d005a37545c281771eda49bc083401db2020d74049801900fe4d5cc469901049e00b409e926f02a24f64363801d011e) (q (ReplayFast.packedGroup 6 0x23429740418262561447e88c520c623ec47680770aa6564c2d780ef1d9a065420087fd035e257cabf80490d1a1a444bc8aff12ee2ba40e48afd00be10b4031846109b2010202fc6910b5e04c407780771d9a06540838229118e04541e983e502ba084c57a40418d0e1a2c0d7958511fe25143fe844f00820efc298889d0f0221744c1832b0c8a1d52024c5af00ea01fc86e4023910a2b5a006c02315ba1c1c011804900be126c3a584d1001a132c474830b25d61c7c88b405f80921fec02f80a5045201c4a2492ef0b52154459a40a5839601243a585af09a201d438392eb0e3e029a02fc0490e96008c006870711fe2514052812f2afa0d4c02f40a584520124011800d0e0e1d2c02f83532b562b7202fc4d102c20e6c005871f292a4ac49d0402380464bac024c00d09a22e12011c74b0e0e16bc268871f004601c447f8945014a017c13191c8804702a4268874b0e3e00340b080230e0e051408580ad11fe23f44808945121e2444052805f032e08b402481bb0986086c05781cb0b5e4f7c38e814b0302317401d81072e1d02be011810b001a05840898ad70f5e4f7c0c0814b01ce3c22024c1cb09a2479c08080af009102b60a285670ff616c2054c7fb0e0e230402f83570e82252c4818071028a159c2d8407184525124b368b3c80bf0474586897b12fa2c3c2b393df269e2c2402f8aea801b1344383874b00e21c7c2d78075001a072c053c0b10289003638380a7045216d447f8945014a02b458688e109ca126c46080ad0452029c268874b00e21c7c383800d165d017e02f80a8815b02b438384d10e9601c438f85af00ea02c6a1e91e2815b1c1c05382290b6a23fc47084e50936251405284d10e9601c438f8b0f11822cc4006c1a306a60032053c56515ad01c601180710a9e15449758ac30f16059a038c70709a201c417d8f7c80e3134438380230ff616c447f88e109d2139424d80ad0766251405285af00ea2b5c08392eb021605dc5638abd016214e406680d128e2029c3dc859500e207740e2959301ca0d0c55d40b180423dda056d2eb1ccd008e3fd816b0ad213443a58707038e05dc7be871f0446237c1d192bf11fa418c47f887f11c2139424d85af004602b40588309159902c69ab8ad28047071c03a8b113136008c2f040ad826225bc569805f159d02a69ab8b00814b0d5c3a0409780322f1c32f8bee812b00649ab805517dd00d601a90dc81231e2c2c2816680570e9c046843b00561d3c915889d10b212941df408d895622741df84a30942499a044c7a31cc101c601d80ee808b0114161406f805a055a036c803004628fa030c02d177d01361ad9220805f5cf4026402d851200b435694f100a60aac04e8e97005e428c86e82990e8e4182017c09d2d6900b606e806125d60a24016806d037e027486e8691225100b614493a325d60274144802d005e042425383c7240d00b604e806102c24dd403792eb051201c47d28fa71f5200b404c86af052624cc86e90fb2a1237b4b7c9575066605d47c44071813a018403792eb05120c9c844802d01de481a037c31d06423e9a030d2eb051201840378fbb02ee5a6c03680dd04a21eac731406f80c2027479d806f04fa3b9a037c0dd051201bc04e952b1c9a49c478981a900c23cec97590dd08ba2b5c1ad80bc80df018404e832480c30a24030806f013a3d8c7a0406f805a0a240308f41013a437415881351d564cec7264061a5d6006c036817680bb01749378cb280bb16bc13a40318ffa262c4808911243623ec44890b5120e06bc2ab822907261aec25a80fb00de0b3c9368be501da4fbca92805d0c56028406285fb010600c2029c03b24e5013e0358c1c80871ae40d8403d815a0062011c07125d6008ca4e8221008600842158282804701c401e858503524e943dc92eb008600843d987bd0046112402780531d2a003a029d2b101ae54f407980c72696085c766404f8f7a1ee43d98021007a16149758023058e014c06b4023804602eca87956510420a741618ecd168222d402796c680a7270402d90c8809f4ac48c1845d020500f611e87bd0352014c9d28591007a013c161403d8352014c9d2859109ee13ec26885dd0cc208f401087bd0f3203bc0308b411d9a460c45a803d08ba0232030c7bd02d9014e02180530e3205fa029c04300421ecc3dc817f0e22083475f80b4809f02c403040438b8e0086937802125d61ef402180ef03d9010e937810708ea008497580430f7a06f415f81410d0208fc13c4021809e0084083404fa5d6013c021820108ea014c318809124de0222027c04f014902263de82c324e20222048c0430f7208f42c280d681130654a9e842680a7187c97587b900864de43de910f256e1104030953d00a65fca038c0992fe5018610282c2808711dc021917e80a702640108195020e62ac4fd40218f72162c2de94d101ad006e0b892ed003600840bb40438b02041a010c4fb09fa00b402984fd004200b427a84fb0086006c103802d02b611d4016815b012e3eec0b9814f2591014e0c590c8804300fc04c802d09fa13ec02180e10b7e13f4010401b804a006c02180708037018427d93f704a2018401f84fb09fa02640168089003603fc09b83e9112d006e04482510c3e018427d84fd004a00b400d87670ec21c3c4ee910f012208cc1f783f500a6073c0c540918176) (ReplayFast.packedGroup 6 0x1c0f0800912b6004c06c935718f62fda004c0190d1a04cc11c87ad038605349ab801300b6416a001d26f001200fc0058007000601fc02d805726ae0044043825f023204ccb16814c8023015c00e803d01c6007a004c00b000e5efc0f08011023204cc0a18009002a623400c8059155221da00ac0190fea57cc00e91e900b200f41a98e7322ce1e84a1a4011af7e00fc0038011003a038c02b803d010e007a008d7bf000e00fc0058009002238848b38087311a0432008d7bf311a002401f800b000e006402c8011180e017408680890051004604380108017072493792eb0016092c0038059005a2ecc5de90391681002e00a80070392033c02c92eb24de006401b8091003644a40b28b55031a2d4cafa88fb11920a040b28b552bea23fc47381d7168a01ac0b081e10016009c5a881172b5651ac19584c710a20cec81b402780ea098c460988123863a3c17e401b802a001c0e480cf00b249bc4c792eb03c2002c1af80270dfa534c00d8e5700762d440db80c91825009e01b880324de01d4b8f9515004e21041f3824f1e1a455a013d26f006e02440e48007019e002c1af80750f8e200c3e087870092153ca8a801500b2263c9758fbb006601040138b4b182e0df4b804049873e00ea020cbf525c62fda01bc015000e0724067805924de263c975880303c205dc5c2814700161bf41af94d3006e00ee1318f68806f2e140bb8b51036e5d1c6094015800e0724067805924de263c975880303c202fc00a8b85028e002c37e812d29a630cc5a881511851009e937807502a614ac43185e50bda1e240364025982e273401b400d805a2ef2003c01924de2b843fe803b001a001c55c802d159a4d5c56981ad0262265456b40078076003400c926f15c2009c003935725d62b4c573877f004a2b5a01dc019026249bc570897312de00b4566803b03922b9c0208ab927e258b45699357008f1ccc0094041b11a00ee0168acd15aa0064098926f15c2016432e8253287623fc4a2803b157247a4975835315ce459ca1a87a10bd500ee00c926f02424d5c569837d22cd00c64fc90dc801b00340034023896a3072006d26f0802004c02d8ae10046072402c8031001a2b6a018c97312de0064098828901222b7c01892eb1571008e02d801924de2b8401380130d76008c5734033a4de01d427e8032805f1c14361804c804f08a4113813080272f440da805b004e2d0c009802f17b5004e5678027168600ec5e7809117a6155c0098059034227d201dc1b500321ff40138b430ad2016c0b581a100f9009e02d85af00ea437400c92eb004d004e01d929f159e01cc009403b83922f6c0da805b168600be0558bca804f2f6c3468bca80272f4c0da822503922f6c3be94510aaa23fc47e888b20c6004c1568b42802707245ed8807036a0064112805b24fa61441a98bc5030a2f2c442868d04c21f644258313066d004601e8158801f00fc0098011003a037486e800f005e17bc0d48190801f0044069801d0caa037400780270332085476b876503521c3c377937900a20afc06f81e7054a08ec507811502f5009e0698011311a0374160801d048605dc0e9819c80270044069801d01ba06641ea82be8023195492b86530caa037401d9829003a003c8c0801100261d940138ad721920524bac403b803a003c3af8010805f0074013400f83b6011c007804101ba00bc1638295081e10644148399072e0b943f087e3041e08441a7848500d204f2017c00f008e184c01d8247007600bc18c9573084100be01d80dd005d011e1278099008e05c44204047801e093c0c4400f80821064007817d01320b2a007c04128fe106400796dd000d003e020841928fe0ecc023802d001e5fcc71781828083600457d804101322102020c6130092010432e40498cba18e405c4041adfe077a014c05d0052043498180a31cc100de00c89c9033601ec5e5402b87221cdc033402586fe0982010c18f0326039c0254015802a03ba00fc1951c75005e0028c5c801f005c8f490688013024c32e4005800a06e4077400584da03bc0298953004a0214116800504e20d7c00480b72c6500261af803f00a6009403f806f2f2e0ae4c5693410e3e0aa4213956b09da23049234005900e484c136801700a649bc06e80bf2a1200241e3835300fe00b45df8b41159a2ef40078165000a061a004c35d05b5001e56b8061005a2be403f8131000e032c2d780750042015457f4007805a04c4114897700422bfc577868d03a227c447f88fd15d2239c462846708ca10b40048401006e11a446383d307ca2bd403f809f003e221410180f701f218243ec86b70d6a14449248007005500de00481310452008457f81d11202244447d88c915de16bc3fe8af101fa1ae4ac7812307a601e2004c02115de2bfc34681310452074447e88c508ca10b423388fb119227c457485af00ea06545768ecd0012082c5388af11c66563c20385e880434bac2d7813100ee03bc766803700821a343488aff16822bdc25a856d1ee62ba447e88c503922bf402f842d08c20ecc01085851db1008603a8af310c614d401083d8808304c407780770b5e01d476e40378b5e04c407780771d9a065420082290ffa154cac288fb11fa240447688c5243624440208b4112d225ac04e86910116487c36c812708ce17fc01b87d50d6e1ad40ff80f701f2))) (q (ReplayFast.packedGroup 4 0xc0168009168200145d7877f003249ec47f888b11ce240c3fa8401175a09b41a993ad02c2005c5dc93430056010ca23401786be201c059873d0f9658ca002c22d003249ec47d88c90372001400b81ef02c203c406983532a6e2ee400d93ad1759006e00c93e52e4a0f4cac78bb4802b002c00a8007001649bc622800916b6006c0118119003249ec47d90b5120e27ac4f781e1003e2ff41c780210026016c35d80fb2b2603b49368931225a028404080828043002c00c811913de27ac9378c450036007c5fe800700ea00245ad802324f623ec464889111fe25144708003311a47a490980450fc609ac12d8c1d23d2623402c81f524261f8c3f0835300320464013869d00e6008461f82810f0a309c1b591970221009e02c8c310f9a30e4b3d871f02d25ccc7be849b00724c8a011c019023227ac4f781fd002a007c5fe81b3187e62348f4805906a601cc1e281691861007e14481e326ae004a00dc00b009d00560168bc28013002c004801517fa0df40058009002a2ff40d6926f0232006462287fd1d66307200ac00b001249bc08c802d1786006462293570046004a008c02d038500269378075003200240478c17033627244e693f101362eccb168095008e025a004d26f000e0784004802d002201fc0558bbc802300643fa868d24de) (q (ReplayFast.packedGroup 3 0x16400c87f5046223fc47e8945121e2d2c00c806b0d1a00ba007c80706ba1cfc0078774801b04fc00e8019002a00249378075311a00d2005c01300b61aec4428024800b00249378b55311a0004004926f16aa005403a800b000e006402c800d185600145fb94e123d20114039826b187606cc1bf8369112622444fc810f128a2544017400d80b21c0c0028bf709a21c7c1bf916a800b01d49ab805b00610006937800d000201ac0168bb28003004400a8007000600b40048b41000a2ebc3bf838f003249ec47d88c911fe239c48187f5002e614400d8059177251ac39683d300ca000435c80132e122ed200bc015000e) (ReplayFast.packedGroup 2 0x32001c93781e1002a00140058009000a001c001926f002a0034007805903c200648f483530e0a0004035868d02f227ca000c015000e000c9378001000a00340078059001247a43828075008a09ac9ab801117de0304608401180e630545f7837f1bd5002600280070006002400a800d001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36561 : (runProg 6 (evenMask 217) (s36561,get4 s36561 0) p36561).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H1 := by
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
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
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4053 := (m.poolC true [11, 19] [16] 0 0 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4055 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [19, 35] [16] 0 0 (by decide))
  have Z4215 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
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
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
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
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 39] [30] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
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
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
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
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h20 h26 h40 h44 h76 h84 h88 h90 h94 h96 h102 h108 h120
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u32 := (R u96 Z1606 96)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s36561 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u127 Z3293 127),Z7270,(R u1 Z3 1)⟩,⟨(R u15 Z734 15),(R Z4436 u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1818,(R (R Z5269 u20 20) u84 84),Z1818,Z1818⟩,⟨(R u49 Z2545 49),Z6791,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨Z152,Z3546,Z7486,Z152⟩,⟨Z1070,Z4789,Z1070,Z1070⟩,⟨Z2025,Z5441,Z2025,Z2025⟩,⟨(R u113 Z2745 113),(R Z6935 u94 94),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u15 Z318 15),Z3761,(R (R Z7607 u44 44) u108 108),(R u15 Z318 15)⟩,⟨(R Z1283 u90 90),(R Z4953 u76 76),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2184 u108 108),Z5846,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u26 Z2972 26),(R Z7054 u88 88),(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4076 u76 76),Z7747,(R u15 Z513 15)⟩,⟨Z1508,(R Z5161 u102 102),Z1508,Z1508⟩,⟨Z2377,(R Z6387 u88 88),Z2377,Z2377⟩,⟨(R u63 Z3136 63),Z7168,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3331,Z7290,(R u65 Z27 65)⟩,⟨(R u15 Z760 15),(R Z4592 u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1865 u108 108),(R (R Z5288 u20 20) u84 84),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u113 Z2577 113),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3635,(R (R (R Z7515 u40 40) u88 88) u94 94),(R u1 Z200 1)⟩,⟨Z1088,(R Z4874 u102 102),Z1088,Z1088⟩,⟨Z2089,(R Z5757 u102 102),Z2089,Z2089⟩,⟨Z2779,(R Z6971 u94 94),Z2779,Z2779⟩⟩,⟨⟨Z365,Z3813,Z7632,Z365⟩,⟨(R u26 Z1302 26),(R (R Z5023 u76 76) u102 102),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2241,Z5995,Z2241,Z2241⟩,⟨(R Z3015 u90 90),(R Z7093 u88 88),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R Z588 u44 44),Z4160,(R Z7778 u40 40),(R Z588 u44 44)⟩,⟨Z1659,Z5188,Z1659,Z1659⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6547,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3195,Z7201,Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3420,Z7361,(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4716,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1913,(R (R (R Z5307 u20 20) u84 84) u120 120),Z1913,Z1913⟩,⟨Z2645,(R (R Z6874 u44 44) u108 108),Z2645,Z2645⟩⟩,⟨⟨Z249,Z3668,(R (R Z7539 u40 40) u88 88),Z249⟩,⟨(R Z1125 u88 88),(R (R Z4912 u76 76) u102 102),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2121,(R Z5792 u102 102),Z2121,Z2121⟩,⟨(R u127 Z2847 127),(R (R Z7004 u44 44) u108 108),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z404 u88 88),Z3858,(R (R Z7680 u44 44) u108 108),(R Z404 u88 88)⟩,⟨Z1375,(R (R Z5057 u20 20) u84 84),Z1375,Z1375⟩,⟨Z2338,Z6107,Z2338,Z2338⟩,⟨(R u127 Z3056 127),(R (R (R Z7123 u44 44) u94 94) u108 108),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4208 u20 20) u84 84),(R Z7819 u40 40),(R u79 Z658 79)⟩,⟨Z1737,(R (R Z5206 u20 20) u84 84),Z1737,Z1737⟩,⟨(R Z2502 u108 108),Z6659,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R Z3225 u94 94),(R (R Z7222 u44 44) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3489,(R (R (R Z7406 u44 44) u88 88) u108 108),(R u1 Z92 1)⟩,⟨(R Z964 u84 84),Z4764,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1946 u40 40),(R Z5383 u102 102),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨Z2700,Z6904,Z2700,Z2700⟩⟩,⟨⟨Z284,Z3710,(R Z7562 u88 88),Z284⟩,⟨(R Z1181 u95 95),(R (R (R Z4933 u20 20) u76 76) u84 84),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2155,(R Z5813 u102 102),Z2155,Z2155⟩,⟨(R u49 Z2917 49),Z7032,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z459,Z3885,(R (R Z7717 u40 40) u94 94),Z459⟩,⟨Z1447,Z5084,Z1447,Z1447⟩,⟨Z2357,(R Z6207 u40 40),Z2357,Z2357⟩,⟨Z3101,Z7148,Z3101,Z3101⟩⟩,⟨⟨Z708,(R (R (R Z4242 u20 20) u84 84) u120 120),(R (R Z7847 u44 44) u108 108),Z708⟩,⟨Z1789,(R (R Z5240 u20 20) u84 84),Z1789,Z1789⟩,⟨(R u113 Z2528 113),(R Z6734 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3249 127),(R Z7246 u94 94),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 (R u96 Z3300 96) 127),(R Z7275 u40 40),(R u1 Z7 1)⟩,⟨(R u15 Z739 15),Z4456,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1834,(R (R (R Z5274 u20 20) u84 84) u120 120),Z1834,Z1834⟩,⟨(R u49 Z2549 49),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨(R Z162 u20 20),Z3572,(R (R Z7501 u88 88) u94 94),(R Z162 u20 20)⟩,⟨Z1076,(R Z4835 u120 120),Z1076,Z1076⟩,⟨Z2061,(R Z5621 u102 102),Z2061,Z2061⟩,⟨Z2761,(R Z6946 u88 88),Z2761,Z2761⟩⟩,⟨⟨(R u79 Z334 79),Z3765,(R Z7614 u40 40),(R u79 Z334 79)⟩,⟨(R u26 Z1290 26),(R Z4979 u76 76),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨(R Z2188 u108 108),Z5856,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u26 Z2984 26),Z7067,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4098 u76 76),(R Z7752 u40 40),(R u15 Z524 15)⟩,⟨(R u26 Z1518 26),Z5166,(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨Z2384,Z6455,Z2384,Z2384⟩,⟨(R u127 Z3152 127),(R Z7174 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3352,(R Z7310 u88 88),(R u65 Z31 65)⟩,⟨(R u15 Z767 15),(R Z4606 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1869 u108 108),(R (R Z5292 u20 20) u84 84),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u49 Z2597 49),Z6839,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3642,(R (R Z7521 u88 88) u94 94),(R u1 Z213 1)⟩,⟨Z1092,Z4888,Z1092,Z1092⟩,⟨Z2099,Z5763,Z2099,Z2099⟩,⟨(R Z2801 u120 120),(R (R Z6985 u40 40) u94 94),(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R Z378 u40 40),Z3823,(R Z7641 u94 94),(R Z378 u40 40)⟩,⟨(R u26 Z1306 26),(R (R Z5027 u76 76) u102 102),(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2304,Z6019,Z2304,Z2304⟩,⟨(R u63 Z3019 63),(R Z7100 u40 40),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z618,Z4174,(R (R Z7788 u44 44) u108 108),Z618⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5192,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6563,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3199,(R Z7205 u88 88),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3439,Z7376,(R u65 Z64 65)⟩,⟨(R Z887 u20 20),(R (R (R Z4734 u20 20) u76 76) u84 84),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1920 u102 102),(R (R (R Z5311 u20 20) u84 84) u120 120),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2658,Z6883,Z2658,Z2658⟩⟩,⟨⟨Z262,Z3680,(R (R (R (R Z7547 u40 40) u44 44) u88 88) u108 108),Z262⟩,⟨Z1129,(R Z4919 u76 76),Z1129,Z1129⟩,⟨Z2131,(R Z5798 u102 102),Z2131,Z2131⟩,⟨(R Z2855 u120 120),Z7014,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u1 Z415 1),Z3862,(R (R (R Z7692 u44 44) u94 94) u108 108),(R u1 Z415 1)⟩,⟨(R Z1388 u95 95),(R (R Z5063 u20 20) u84 84),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2344,Z6135,Z2344,Z2344⟩,⟨(R u127 Z3063 127),Z7129,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z688,(R (R (R Z4217 u20 20) u84 84) u102 102),(R (R (R Z7826 u40 40) u44 44) u108 108),Z688⟩,⟨(R Z1759 u102 102),(R (R Z5212 u20 20) u84 84),(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2509 49),(R (R Z6679 u44 44) u108 108),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R Z3229 u94 94),(R Z7227 u94 94),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3498,(R Z7434 u94 94),(R u65 Z117 65)⟩,⟨Z969,(R (R Z4771 u20 20) u84 84),Z969,Z969⟩,⟨Z1977,(R Z5388 u102 102),Z1977,Z1977⟩,⟨(R u49 Z2707 49),Z6908,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z294,Z3722,(R Z7566 u88 88),Z294⟩,⟨Z1198,(R Z4937 u76 76),Z1198,Z1198⟩,⟨(R Z2162 u44 44),Z5819,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u113 Z2940 113),Z7040,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u26 Z475 26),(R Z4049 u76 76),(R (R (R Z7725 u44 44) u94 94) u108 108),(R u26 Z475 26)⟩,⟨Z1471,Z5128,Z1471,Z1471⟩,⟨Z2361,Z6271,Z2361,Z2361⟩,⟨Z3112,(R (R (R Z7153 u40 40) u44 44) u108 108),Z3112,Z3112⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4248 u20 20) u84 84),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1798,(R (R Z5245 u20 20) u84 84),Z1798,Z1798⟩,⟨(R u113 Z2532 113),Z6746,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3254 127),(R (R Z7252 u44 44) u108 108),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3320,Z7282,(R u65 Z19 65)⟩,⟨(R u79 Z744 79),Z4484,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1848,(R (R (R Z5278 u20 20) u84 84) u102 102),Z1848,Z1848⟩,⟨(R u113 Z2569 113),(R Z6805 u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z180,Z3589,(R (R Z7505 u40 40) u88 88),Z180⟩,⟨Z1080,Z4860,Z1080,Z1080⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5672 u102 102),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨Z2769,(R Z6950 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R u79 Z343 79),Z3774,(R (R Z7623 u44 44) u108 108),(R u79 Z343 79)⟩,⟨(R u26 Z1294 26),(R (R Z4999 u76 76) u120 120),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2215,Z5864,Z2215,Z2215⟩,⟨Z2997,(R (R Z7084 u88 88) u94 94),Z2997,Z2997⟩⟩,⟨⟨(R u79 Z551 79),(R Z4116 u76 76),(R (R Z7760 u44 44) u108 108),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5175 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2393,(R Z6495 u94 94),Z2393,Z2393⟩,⟨(R u127 Z3163 127),(R Z7188 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3372,(R Z7321 u94 94),(R u1 Z36 1)⟩,⟨(R u96 (R u79 Z792 79) 96),Z4634,(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1885,(R (R Z5297 u20 20) u84 84),Z1885,Z1885⟩,⟨(R u113 Z2622 113),(R (R Z6851 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3649,(R (R (R Z7526 u44 44) u88 88) u108 108),(R u65 Z227 65)⟩,⟨Z1096,Z4893,Z1096,Z1096⟩,⟨Z2107,Z5779,Z2107,Z2107⟩,⟨(R (R Z2805 u102 102) u120 120),(R Z6991 u94 94),(R (R Z2805 u102 102) u120 120),(R (R Z2805 u102 102) u120 120)⟩⟩,⟨⟨Z386,Z3829,(R (R Z7655 u44 44) u108 108),Z386⟩,⟨(R u26 Z1312 26),(R Z5046 u76 76),(R u26 Z1312 26),(R u26 Z1312 26)⟩,⟨Z2319,Z6039,Z2319,Z2319⟩,⟨(R u63 Z3030 63),Z7104,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z4189 u20 20) u84 84),(R Z7799 u40 40),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5198 u20 20) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6607,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3208,(R (R (R Z7210 u44 44) u88 88) u108 108),Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3455,Z7387,(R u65 Z68 65)⟩,⟨(R Z915 u90 90),(R Z4741 u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1931,(R Z5354 u102 102),Z1931,Z1931⟩,⟨(R Z2673 u20 20),Z6891,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨Z269,Z3688,(R (R Z7551 u40 40) u88 88),Z269⟩,⟨Z1167,(R (R (R Z4924 u20 20) u76 76) u84 84),Z1167,Z1167⟩,⟨Z2136,(R Z5802 u102 102),Z2136,Z2136⟩,⟨Z2870,(R Z7019 u40 40),Z2870,Z2870⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R (R (R Z7700 u44 44) u94 94) u108 108),(R u65 Z440 65)⟩,⟨(R Z1393 u95 95),(R (R Z5067 u20 20) u84 84),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2349,Z6155,Z2349,Z2349⟩,⟨Z3086,Z7135,Z3086,Z3086⟩⟩,⟨⟨Z693,(R (R Z4224 u20 20) u84 84),(R Z7831 u40 40),Z693⟩,⟨(R Z1763 u102 102),(R (R Z5216 u20 20) u84 84),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u49 Z2515 49),Z6703,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3235 63),Z7237,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3506,(R Z7442 u94 94),(R u65 Z128 65)⟩,⟨Z1046,(R (R Z4776 u20 20) u84 84),Z1046,Z1046⟩,⟨(R Z2001 u40 40),Z5395,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2727 113),Z6913,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R Z298 u102 102),Z3739,(R Z7584 u94 94),(R Z298 u102 102)⟩,⟨Z1235,(R Z4944 u76 76),Z1235,Z1235⟩,⟨Z2170,Z5824,Z2170,Z2170⟩,⟨(R u113 Z2952 113),Z7044,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z503,(R (R (R Z4054 u20 20) u76 76) u84 84),(R Z7730 u94 94),Z503⟩,⟨(R (R Z1494 u94 94) u95 95),Z5152,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2365,Z6327,Z2365,Z2365⟩,⟨(R Z3120 u108 108),(R Z7157 u40 40),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4252 u20 20) u84 84),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1808,(R (R Z5250 u20 20) u84 84),Z1808,Z1808⟩,⟨(R u113 Z2536 113),(R Z6753 u94 94),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3264,Z7256,Z3264,Z3264⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3325,(R (R Z7286 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R u79 Z751 79),Z4508,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1856,(R (R (R (R Z5282 u20 20) u84 84) u102 102) u120 120),Z1856,Z1856⟩,⟨(R u113 Z2573 113),Z6817,(R u113 Z2573 113),(R u113 Z2573 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3613,(R Z7511 u88 88),(R (R Z191 u76 76) u84 84)⟩,⟨Z1084,(R Z4869 u102 102),Z1084,Z1084⟩,⟨(R (R Z2082 u102 102) u120 120),(R Z5753 u102 102),(R (R Z2082 u102 102) u120 120),(R (R Z2082 u102 102) u120 120)⟩,⟨Z2775,(R Z6955 u88 88),Z2775,Z2775⟩⟩,⟨⟨Z353,Z3799,Z7627,Z353⟩,⟨(R u26 Z1298 26),(R (R Z5018 u76 76) u120 120),(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨(R Z2236 u108 108),(R Z5872 u120 120),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3008,(R (R Z7088 u40 40) u88 88),Z3008,Z3008⟩⟩,⟨⟨(R Z562 u76 76),Z4140,Z7766,(R Z562 u76 76)⟩,⟨(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),Z5182,(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1654 u88 88) u94 94) u95 95) 96)⟩,⟨(R Z2398 u102 102),(R Z6519 u94 94),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨Z3177,(R Z7195 u40 40),Z3177,Z3177⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3392,(R Z7351 u94 94),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4672,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1896,(R (R Z5302 u20 20) u84 84),Z1896,Z1896⟩,⟨(R u113 Z2633 113),(R Z6865 u40 40),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3661,(R Z7530 u88 88),(R u65 Z238 65)⟩,⟨Z1112,(R (R (R Z4904 u20 20) u76 76) u84 84),Z1112,Z1112⟩,⟨Z2112,Z5788,Z2112,Z2112⟩,⟨(R u63 Z2814 63),Z6997,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z397,Z3842,(R Z7672 u40 40),Z397⟩,⟨Z1366,(R (R Z5051 u76 76) u120 120),Z1366,Z1366⟩,⟨Z2328,(R (R Z6083 u44 44) u108 108),Z2328,Z2328⟩,⟨(R u127 Z3045 127),(R Z7111 u40 40),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4194 u20 20) u84 84),(R (R Z7810 u44 44) u108 108),(R u79 Z647 79)⟩,⟨Z1733,(R (R Z5202 u20 20) u84 84),Z1733,Z1733⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6631 u40 40),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3215,Z7217,Z3215,Z3215⟩⟩⟩,⟨⟨⟨Z87,Z3463,(R (R Z7400 u88 88) u94 94),Z87⟩,⟨(R Z941 u20 20),(R Z4749 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1941,Z5377,Z1941,Z1941⟩,⟨(R (R Z2695 u84 84) u120 120),Z6899,(R (R Z2695 u84 84) u120 120),(R (R Z2695 u84 84) u120 120)⟩⟩,⟨⟨Z273,Z3703,(R (R (R Z7557 u44 44) u88 88) u108 108),Z273⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R (R Z4929 u20 20) u76 76) u84 84),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2145,(R (R Z5808 u102 102) u120 120),Z2145,Z2145⟩,⟨(R Z2883 u40 40),(R (R Z7027 u44 44) u108 108),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u65 Z449 65),Z3878,(R Z7710 u94 94),(R u65 Z449 65)⟩,⟨Z1404,(R (R Z5071 u20 20) u84 84),Z1404,Z1404⟩,⟨Z2353,(R Z6179 u88 88),Z2353,Z2353⟩,⟨(R Z3095 u44 44),(R (R Z7140 u44 44) u108 108),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z697,(R (R Z4236 u20 20) u84 84),(R (R Z7843 u44 44) u108 108),Z697⟩,⟨Z1782,(R (R Z5220 u20 20) u84 84),Z1782,Z1782⟩,⟨(R u49 Z2524 49),(R Z6724 u40 40),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3241 63),(R (R Z7241 u40 40) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨Z141,Z3524,(R Z7472 u40 40),Z141⟩,⟨Z1052,(R (R (R Z4781 u20 20) u84 84) u120 120),Z1052,Z1052⟩,⟨Z2007,Z5407,Z2007,Z2007⟩,⟨(R u113 Z2738 113),(R Z6921 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z305 15),Z3756,(R (R Z7592 u44 44) u108 108),(R u15 Z305 15)⟩,⟨Z1273,(R Z4948 u76 76),Z1273,Z1273⟩,⟨Z2180,Z5834,Z2180,Z2180⟩,⟨(R u113 Z2958 113),(R (R Z7048 u44 44) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4059 u76 76),(R Z7741 u40 40),(R (R Z509 u76 76) u90 90)⟩,⟨(R Z1499 u95 95),Z5156,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2369,(R Z6364 u88 88),Z2369,Z2369⟩,⟨Z3124,(R (R Z7164 u44 44) u108 108),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z728 15),Z4298,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1813,(R (R (R Z5255 u20 20) u84 84) u120 120),Z1813,Z1813⟩,⟨Z2541,Z6763,Z2541,Z2541⟩,⟨(R u63 Z3269 63),(R Z7265 u40 40),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u127 (R u96 Z3294 96) 127),Z7271,(R u1 Z4 1)⟩,⟨(R u15 Z735 15),Z4440,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,(R (R Z5270 u20 20) u84 84),Z1821,Z1821⟩,⟨(R u49 Z2546 49),(R Z6794 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩⟩,⟨⟨Z154,Z3547,(R Z7489 u88 88),Z154⟩,⟨Z1072,Z4795,Z1072,Z1072⟩,⟨Z2027,(R Z5477 u102 102),Z2027,Z2027⟩,⟨Z2750,(R Z6939 u40 40),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z320 15),Z3762,Z7609,(R u15 Z320 15)⟩,⟨(R Z1285 u90 90),(R Z4956 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2185 u108 108),Z5849,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z2977,Z7058,Z2977,Z2977⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4086 u76 76) u102 102),(R (R (R Z7749 u40 40) u44 44) u108 108),(R u15 Z517 15)⟩,⟨Z1509,(R (R Z5162 u102 102) u120 120),Z1509,Z1509⟩,⟨Z2378,Z6411,Z2378,Z2378⟩,⟨(R u63 Z3137 63),Z7169,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3335,Z7291,(R u65 Z28 65)⟩,⟨(R u15 Z762 15),(R Z4596 u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1866 u108 108),(R (R (R Z5289 u20 20) u84 84) u120 120),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨Z2593,(R Z6836 u94 94),Z2593,Z2593⟩⟩,⟨⟨(R u1 Z201 1),Z3637,(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u1 Z201 1)⟩,⟨Z1089,(R Z4875 u102 102),Z1089,Z1089⟩,⟨Z2090,(R (R Z5758 u102 102) u120 120),Z2090,Z2090⟩,⟨Z2788,(R (R Z6977 u44 44) u108 108),Z2788,Z2788⟩⟩,⟨⟨(R Z375 u40 40),Z3814,(R Z7633 u94 94),(R Z375 u40 40)⟩,⟨(R u26 Z1303 26),(R (R Z5024 u76 76) u102 102),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2295,Z6007,Z2295,Z2295⟩,⟨(R Z3016 u90 90),(R Z7094 u88 88),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R Z589 u44 44),Z4168,(R Z7779 u40 40),(R Z589 u44 44)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5189,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6551 u44 44) u108 108),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3196,(R Z7202 u88 88),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3432,(R Z7363 u40 40),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4720,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1917,(R (R Z5308 u20 20) u84 84),Z1917,Z1917⟩,⟨Z2647,(R (R Z6875 u44 44) u108 108),Z2647,Z2647⟩⟩,⟨⟨Z251,Z3670,(R (R (R Z7541 u44 44) u88 88) u108 108),Z251⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4916 u76 76),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2122,(R Z5795 u102 102),Z2122,Z2122⟩,⟨(R u127 Z2849 127),(R Z7009 u40 40),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R Z405 u88 88),Z3859,(R (R Z7681 u44 44) u108 108),(R Z405 u88 88)⟩,⟨Z1376,(R (R Z5058 u20 20) u84 84),Z1376,Z1376⟩,⟨Z2339,(R Z6115 u88 88),Z2339,Z2339⟩,⟨(R u127 Z3057 127),(R Z7124 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4213 u20 20) u84 84),(R (R (R Z7823 u40 40) u44 44) u108 108),(R u79 Z659 79)⟩,⟨Z1753,(R (R Z5207 u20 20) u84 84),Z1753,Z1753⟩,⟨(R Z2503 u108 108),Z6663,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R Z3226 u94 94),Z7223,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3491,(R Z7408 u88 88),(R u1 Z104 1)⟩,⟨(R Z965 u84 84),Z4766,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z1947 u40 40),(R Z5385 u102 102),(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u49 Z2701 49),Z6905,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z285,Z3716,(R Z7563 u88 88),Z285⟩,⟨Z1185,(R (R (R (R Z4934 u20 20) u76 76) u84 84) u120 120),Z1185,Z1185⟩,⟨Z2156,(R (R Z5815 u102 102) u120 120),Z2156,Z2156⟩,⟨(R u49 Z2920 49),Z7034,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u26 Z462 26),(R (R Z3982 u20 20) u84 84),(R (R (R Z7718 u44 44) u94 94) u108 108),(R u26 Z462 26)⟩,⟨Z1452,Z5092,Z1452,Z1452⟩,⟨Z2358,Z6211,Z2358,Z2358⟩,⟨Z3106,Z7149,Z3106,Z3106⟩⟩,⟨⟨Z710,(R (R (R Z4243 u20 20) u84 84) u120 120),(R (R Z7848 u44 44) u108 108),Z710⟩,⟨Z1791,(R (R Z5241 u20 20) u84 84),Z1791,Z1791⟩,⟨(R u113 Z2529 113),Z6735,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3250 127),(R Z7247 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3317,(R Z7276 u40 40),(R u1 Z8 1)⟩,⟨(R u15 Z741 15),Z4464,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R (R Z1843 u40 40) u44 44),(R (R Z5275 u20 20) u84 84),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u49 Z2550 49),(R Z6802 u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z164 u20 20),Z3575,(R Z7502 u88 88),(R Z164 u20 20)⟩,⟨Z1077,Z4836,Z1077,Z1077⟩,⟨Z2063,Z5643,Z2063,Z2063⟩,⟨Z2765,(R Z6947 u88 88),Z2765,Z2765⟩⟩,⟨⟨(R u79 Z335 79),Z3767,(R Z7617 u40 40),(R u79 Z335 79)⟩,⟨(R u26 Z1291 26),(R Z4985 u76 76),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2189,(R Z5857 u120 120),Z2189,Z2189⟩,⟨Z2986,(R Z7068 u88 88),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z525 15),(R Z4100 u76 76),(R Z7753 u40 40),(R u15 Z525 15)⟩,⟨(R u26 Z1519 26),Z5168,(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨Z2386,(R (R Z6473 u44 44) u108 108),Z2386,Z2386⟩,⟨(R u127 Z3153 127),(R Z7177 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3353,(R (R (R Z7315 u44 44) u88 88) u108 108),(R u65 Z32 65)⟩,⟨(R u79 Z786 79),(R Z4608 u102 102),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1870 u108 108),(R (R Z5294 u20 20) u84 84),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨(R u49 Z2598 49),(R Z6841 u40 40),(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3644,(R Z7522 u88 88),(R u65 Z221 65)⟩,⟨Z1093,Z4889,Z1093,Z1093⟩,⟨Z2102,Z5764,Z2102,Z2102⟩,⟨(R (R Z2802 u102 102) u120 120),(R (R (R Z6987 u44 44) u94 94) u108 108),(R (R Z2802 u102 102) u120 120),(R (R Z2802 u102 102) u120 120)⟩⟩,⟨⟨(R Z379 u40 40),Z3826,(R Z7642 u94 94),(R Z379 u40 40)⟩,⟨(R u26 Z1307 26),(R (R Z5028 u76 76) u102 102),(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2312,Z6023,Z2312,Z2312⟩,⟨(R u63 Z3023 63),Z7101,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4176,(R (R Z7789 u44 44) u108 108),(R u15 Z619 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5193 u20 20) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6579,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3200,(R Z7206 u88 88),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3451,(R (R (R Z7378 u40 40) u44 44) u108 108),(R u65 Z65 65)⟩,⟨(R (R Z911 u84 84) u90 90),(R Z4735 u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1922 u102 102),(R (R Z5312 u20 20) u84 84),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2664,Z6884,Z2664,Z2664⟩⟩,⟨⟨Z263,Z3682,(R (R Z7548 u40 40) u88 88),Z263⟩,⟨Z1130,(R Z4920 u76 76),Z1130,Z1130⟩,⟨Z2133,(R (R Z5799 u102 102) u120 120),Z2133,Z2133⟩,⟨Z2860,(R Z7016 u40 40),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z426 1),Z3863,(R Z7693 u94 94),(R u1 Z426 1)⟩,⟨(R Z1389 u95 95),(R (R (R Z5064 u20 20) u84 84) u102 102),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2345,Z6139,Z2345,Z2345⟩,⟨Z3071,(R Z7130 u40 40),Z3071,Z3071⟩⟩,⟨⟨Z689,(R (R (R Z4218 u20 20) u84 84) u102 102),(R Z7828 u40 40),Z689⟩,⟨(R Z1760 u102 102),(R (R (R Z5213 u20 20) u84 84) u102 102),(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2510 49),(R (R Z6683 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3232 63),(R Z7231 u40 40),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3500,(R (R Z7437 u40 40) u94 94),(R u65 Z118 65)⟩,⟨Z1023,(R (R Z4772 u20 20) u84 84),Z1023,Z1023⟩,⟨Z1989,(R Z5389 u102 102),Z1989,Z1989⟩,⟨(R u49 Z2713 49),Z6909,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z295 u102 102),Z3724,(R (R Z7573 u44 44) u108 108),(R Z295 u102 102)⟩,⟨(R (R Z1203 u20 20) u32 32),(R Z4939 u76 76),(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨Z2167,(R Z5820 u120 120),Z2167,Z2167⟩,⟨(R u113 Z2943 113),Z7041,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u26 Z478 26),(R Z4051 u76 76),(R (R (R Z7726 u44 44) u94 94) u108 108),(R u26 Z478 26)⟩,⟨Z1473,(R Z5148 u102 102),Z1473,Z1473⟩,⟨Z2362,(R (R Z6275 u44 44) u108 108),Z2362,Z2362⟩,⟨Z3115,(R Z7154 u40 40),Z3115,Z3115⟩⟩,⟨⟨Z719,(R (R Z4249 u20 20) u84 84),Z719,Z719⟩,⟨Z1799,(R (R Z5246 u20 20) u84 84),Z1799,Z1799⟩,⟨(R u113 Z2533 113),Z6747,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3257 127),Z7253,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3322,(R (R Z7283 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u79 Z746 79),Z4488,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1850,(R (R (R Z5279 u20 20) u84 84) u102 102),Z1850,Z1850⟩,⟨(R u113 Z2570 113),(R Z6807 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3593,(R (R (R Z7507 u44 44) u88 88) u108 108),(R (R Z188 u76 76) u84 84)⟩,⟨Z1081,Z4861,Z1081,Z1081⟩,⟨(R (R Z2079 u102 102) u120 120),(R Z5676 u102 102),(R (R Z2079 u102 102) u120 120),(R (R Z2079 u102 102) u120 120)⟩,⟨Z2770,(R Z6951 u88 88),Z2770,Z2770⟩⟩,⟨⟨(R u79 Z344 79),Z3793,(R (R Z7624 u44 44) u108 108),(R u79 Z344 79)⟩,⟨(R u26 Z1295 26),(R Z5000 u76 76),(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2229,Z5865,Z2229,Z2229⟩,⟨Z3002,(R Z7085 u88 88),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z555 79),(R Z4120 u76 76),(R (R Z7761 u44 44) u108 108),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5178,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2395 u102 102),(R Z6503 u94 94),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u127 Z3164 127),(R Z7191 u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3375,(R (R Z7338 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u79 Z793 79),Z4648,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1892,(R (R Z5299 u20 20) u84 84),Z1892,Z1892⟩,⟨(R u113 Z2623 113),(R Z6856 u40 40),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R Z7527 u88 88),(R u65 Z232 65)⟩,⟨Z1102,Z4894,Z1102,Z1102⟩,⟨Z2108,Z5785,Z2108,Z2108⟩,⟨Z2806,Z6993,Z2806,Z2806⟩⟩,⟨⟨Z390,Z3830,(R (R Z7662 u44 44) u108 108),Z390⟩,⟨Z1341,(R Z5047 u76 76),Z1341,Z1341⟩,⟨Z2321,Z6043,Z2321,Z2321⟩,⟨(R u63 Z3031 63),Z7105,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4190 u20 20) u84 84),(R Z7801 u40 40),(R u15 Z634 15)⟩,⟨Z1712,(R (R (R Z5199 u20 20) u84 84) u102 102),Z1712,Z1712⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z6611 u44 44) u108 108),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3209,(R Z7212 u88 88),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3456,(R (R Z7388 u44 44) u108 108),(R u65 Z69 65)⟩,⟨Z917,(R Z4745 u76 76),Z917,Z917⟩,⟨Z1932,(R Z5373 u102 102),Z1932,Z1932⟩,⟨Z2681,Z6893,Z2681,Z2681⟩⟩,⟨⟨Z270,Z3697,(R (R (R Z7552 u44 44) u88 88) u108 108),Z270⟩,⟨Z1168,(R (R (R Z4925 u20 20) u76 76) u84 84),Z1168,Z1168⟩,⟨Z2141,(R Z5803 u102 102),Z2141,Z2141⟩,⟨Z2872,(R Z7020 u40 40),Z2872,Z2872⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R Z7703 u94 94),(R u65 Z441 65)⟩,⟨Z1394,(R (R Z5068 u20 20) u84 84),Z1394,Z1394⟩,⟨Z2350,Z6163,Z2350,Z2350⟩,⟨(R Z3092 u44 44),Z7136,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z694,(R (R Z4228 u20 20) u84 84),(R Z7832 u40 40),Z694⟩,⟨Z1765,(R (R Z5217 u20 20) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2518 49),(R Z6717 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3237 63),(R Z7238 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3517,Z7445,(R u65 Z129 65)⟩,⟨Z1048,(R (R Z4777 u20 20) u84 84),Z1048,Z1048⟩,⟨(R Z2002 u40 40),Z5398,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2731 113),Z6914,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R Z299 u102 102),Z3742,(R Z7585 u94 94),(R Z299 u102 102)⟩,⟨(R u26 Z1236 26),(R Z4945 u76 76),(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨Z2171,Z5827,Z2171,Z2171⟩,⟨(R u113 Z2953 113),Z7045,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R (R (R Z4055 u20 20) u76 76) u84 84),(R Z7732 u94 94),(R (R Z506 u76 76) u90 90)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5153,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2366,(R (R Z6331 u44 44) u108 108),Z2366,Z2366⟩,⟨(R Z3121 u108 108),(R (R Z7158 u44 44) u108 108),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R Z723 u94 94),Z4266,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1809,(R (R Z5251 u20 20) u84 84),Z1809,Z1809⟩,⟨(R u113 Z2537 113),(R Z6757 u40 40),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3265 63),(R Z7258 u40 40),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3326,Z7287,(R u65 Z24 65)⟩,⟨(R (R u79 Z757 79) u95 95),Z4512,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1857,(R (R (R Z5283 u20 20) u84 84) u102 102),Z1857,Z1857⟩,⟨(R u113 Z2574 113),(R Z6822 u40 40),(R u113 Z2574 113),(R u113 Z2574 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3620,(R (R Z7512 u88 88) u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1085,(R Z4870 u102 102),Z1085,Z1085⟩,⟨Z2083,(R Z5754 u102 102),Z2083,Z2083⟩,⟨Z2776,(R Z6956 u88 88),Z2776,Z2776⟩⟩,⟨⟨Z354,Z3800,Z7628,Z354⟩,⟨(R u26 Z1299 26),(R Z5019 u76 76),(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨(R Z2237 u108 108),Z5959,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3012,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3012,Z3012⟩⟩,⟨⟨Z579,Z4142,Z7767,Z579⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),Z5183,(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨(R Z2399 u102 102),Z6535,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨Z3182,(R (R Z7197 u44 44) u108 108),Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3394,(R Z7355 u40 40),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4692,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1897,(R (R Z5303 u20 20) u84 84),Z1897,Z1897⟩,⟨(R u113 Z2634 113),(R Z6866 u40 40),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3663,(R Z7533 u88 88),(R u65 Z239 65)⟩,⟨Z1121,(R Z4906 u76 76),Z1121,Z1121⟩,⟨Z2113,(R Z5789 u102 102),Z2113,Z2113⟩,⟨(R u63 Z2815 63),Z6998,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z400 u88 88),Z3847,(R (R Z7673 u44 44) u108 108),(R Z400 u88 88)⟩,⟨Z1369,(R (R Z5054 u76 76) u120 120),Z1369,Z1369⟩,⟨Z2329,Z6087,Z2329,Z2329⟩,⟨(R u127 Z3049 127),(R (R Z7113 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4196 u20 20) u84 84),(R (R Z7811 u44 44) u108 108),(R u79 Z648 79)⟩,⟨Z1734,(R (R Z5203 u20 20) u84 84),Z1734,Z1734⟩,⟨Z2494,(R (R (R Z6635 u40 40) u44 44) u108 108),Z2494,Z2494⟩,⟨Z3217,Z7218,Z3217,Z3217⟩⟩⟩,⟨⟨⟨Z88,Z3465,(R Z7401 u88 88),Z88⟩,⟨Z960,(R Z4750 u76 76),Z960,Z960⟩,⟨Z1942,Z5378,Z1942,Z1942⟩,⟨(R (R Z2696 u84 84) u120 120),Z6900,(R (R Z2696 u84 84) u120 120),(R (R Z2696 u84 84) u120 120)⟩⟩,⟨⟨Z275,Z3704,(R (R (R Z7558 u44 44) u88 88) u108 108),Z275⟩,⟨(R (R Z1177 u88 88) u95 95),(R (R (R Z4930 u20 20) u76 76) u84 84),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨Z2146,(R Z5810 u102 102),Z2146,Z2146⟩,⟨(R Z2884 u40 40),(R (R Z7028 u44 44) u108 108),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u65 Z450 65),Z3879,(R (R (R (R Z7713 u40 40) u44 44) u94 94) u108 108),(R u65 Z450 65)⟩,⟨(R u26 Z1410 26),(R (R Z5072 u20 20) u84 84),(R u26 Z1410 26),(R u26 Z1410 26)⟩,⟨Z2354,(R Z6180 u88 88),Z2354,Z2354⟩,⟨(R Z3096 u44 44),Z7143,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z702,(R (R Z4238 u20 20) u84 84),(R (R Z7844 u44 44) u108 108),Z702⟩,⟨Z1786,(R (R Z5221 u20 20) u84 84),Z1786,Z1786⟩,⟨(R u113 Z2525 113),(R (R Z6726 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3244 63),(R (R (R Z7243 u44 44) u94 94) u108 108),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨Z146,Z3525,(R (R Z7479 u44 44) u108 108),Z146⟩,⟨Z1053,(R (R Z4782 u20 20) u84 84),Z1053,Z1053⟩,⟨Z2009,(R Z5412 u120 120),Z2009,Z2009⟩,⟨(R u113 Z2739 113),(R (R Z6927 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z308 15),Z3758,Z7595,(R u15 Z308 15)⟩,⟨Z1274,(R (R Z4949 u76 76) u120 120),Z1274,Z1274⟩,⟨Z2181,Z5838,Z2181,Z2181⟩,⟨Z2961,Z7050,Z2961,Z2961⟩⟩,⟨⟨(R Z510 u90 90),(R Z4069 u76 76),(R (R Z7743 u44 44) u108 108),(R Z510 u90 90)⟩,⟨(R u26 Z1505 26),(R Z5157 u102 102),(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨Z2370,(R Z6371 u88 88),Z2370,Z2370⟩,⟨(R u63 Z3125 63),(R (R Z7165 u44 44) u108 108),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4300,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1814,(R (R Z5256 u20 20) u84 84),Z1814,Z1814⟩,⟨(R u49 Z2542 49),(R (R Z6774 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3270 63),(R (R Z7267 u44 44) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u127 Z3296 127),(R (R (R Z7273 u40 40) u44 44) u108 108),(R u1 Z5 1)⟩,⟨(R u15 Z737 15),Z4444,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1822,(R (R Z5271 u20 20) u84 84),Z1822,Z1822⟩,⟨(R u49 Z2547 49),(R (R Z6795 u88 88) u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩⟩,⟨⟨Z156,Z3550,(R (R (R Z7496 u44 44) u88 88) u108 108),Z156⟩,⟨Z1074,Z4797,Z1074,Z1074⟩,⟨Z2028,Z5505,Z2028,Z2028⟩,⟨Z2753,(R (R Z6941 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨(R u79 Z328 79),Z3763,Z7611,(R u79 Z328 79)⟩,⟨(R Z1286 u90 90),(R (R Z4963 u76 76) u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R Z2186 u108 108),Z5853,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u26 Z2978 26),Z7062,(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4088 u76 76) u102 102),(R Z7750 u40 40),(R u15 Z518 15)⟩,⟨Z1510,(R Z5163 u102 102),Z1510,Z1510⟩,⟨Z2380,Z6419,Z2380,Z2380⟩,⟨(R u63 Z3140 63),Z7171,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3341,Z7292,(R u65 Z29 65)⟩,⟨(R u15 Z763 15),(R Z4600 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1867,(R (R Z5290 u20 20) u84 84),Z1867,Z1867⟩,⟨(R u49 Z2595 49),(R Z6837 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3639,(R (R Z7519 u88 88) u94 94),(R u1 Z211 1)⟩,⟨Z1090,Z4877,Z1090,Z1090⟩,⟨Z2093,(R Z5760 u102 102),Z2093,Z2093⟩,⟨Z2797,Z6980,Z2797,Z2797⟩⟩,⟨⟨(R Z376 u40 40),Z3816,(R (R Z7636 u40 40) u94 94),(R Z376 u40 40)⟩,⟨(R u26 Z1304 26),(R (R Z5025 u76 76) u102 102),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2300,(R (R Z6011 u44 44) u108 108),Z2300,Z2300⟩,⟨(R Z3017 u90 90),Z7097,(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R Z590 u44 44),Z4172,(R Z7781 u40 40),(R Z590 u44 44)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5190 u120 120),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6555,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3197,(R Z7203 u88 88),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3434,(R (R Z7365 u44 44) u108 108),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4732,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1918 u102 102),(R (R Z5309 u20 20) u84 84),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2652,(R (R Z6876 u44 44) u108 108),Z2652,Z2652⟩⟩,⟨⟨Z258,Z3672,(R Z7542 u88 88),Z258⟩,⟨(R Z1127 u94 94),(R Z4917 u76 76),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2125,(R Z5796 u102 102),Z2125,Z2125⟩,⟨(R u127 Z2850 127),(R (R Z7011 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z406,Z3860,(R Z7689 u94 94),Z406⟩,⟨Z1377,(R (R Z5060 u20 20) u84 84),Z1377,Z1377⟩,⟨Z2342,Z6123,Z2342,Z2342⟩,⟨(R u127 Z3061 127),(R Z7126 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4215 u20 20) u84 84),(R (R (R Z7824 u40 40) u44 44) u108 108),(R u79 Z660 79)⟩,⟨Z1754,(R (R Z5209 u20 20) u84 84),Z1754,Z1754⟩,⟨Z2504,Z6667,Z2504,Z2504⟩,⟨(R Z3227 u94 94),Z7224,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3495,(R Z7409 u88 88),(R u65 Z115 65)⟩,⟨(R Z966 u84 84),(R (R Z4768 u20 20) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1948 u40 40),(R Z5386 u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u49 Z2705 49),(R Z6906 u94 94),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z287,Z3718,(R Z7564 u88 88),Z287⟩,⟨Z1186,(R (R (R Z4935 u20 20) u76 76) u84 84),Z1186,Z1186⟩,⟨(R Z2159 u44 44),(R Z5816 u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u49 Z2921 49),Z7038,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u26 Z471 26),(R (R Z3984 u20 20) u84 84),(R (R (R Z7723 u44 44) u94 94) u108 108),(R u26 Z471 26)⟩,⟨Z1469,Z5123,Z1469,Z1469⟩,⟨Z2359,(R (R Z6215 u44 44) u108 108),Z2359,Z2359⟩,⟨Z3108,Z7150,Z3108,Z3108⟩⟩,⟨⟨Z712,(R (R (R Z4244 u20 20) u84 84) u120 120),Z712,Z712⟩,⟨Z1796,(R (R Z5243 u20 20) u84 84),Z1796,Z1796⟩,⟨(R u113 Z2530 113),(R Z6737 u94 94),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3251 127),Z7249,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3318,(R Z7277 u40 40),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4468,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1845,(R (R Z5276 u20 20) u84 84),Z1845,Z1845⟩,⟨(R u49 Z2551 49),(R Z6803 u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z165 u20 20),Z3578,(R Z7503 u88 88),(R Z165 u20 20)⟩,⟨Z1078,Z4839,Z1078,Z1078⟩,⟨Z2065,(R Z5650 u120 120),Z2065,Z2065⟩,⟨Z2767,(R (R Z6948 u88 88) u94 94),Z2767,Z2767⟩⟩,⟨⟨(R u79 Z340 79),Z3769,(R (R Z7618 u44 44) u108 108),(R u79 Z340 79)⟩,⟨(R u26 Z1292 26),(R (R Z4988 u76 76) u120 120),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨(R Z2212 u44 44),Z5859,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2992,(R Z7082 u88 88),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z531 15),(R Z4104 u76 76),(R (R Z7754 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1520,Z5173,Z1520,Z1520⟩,⟨Z2387,(R (R Z6475 u44 44) u108 108),Z2387,Z2387⟩,⟨(R u127 Z3154 127),(R Z7181 u40 40),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3357,(R Z7318 u88 88),(R u65 Z34 65)⟩,⟨(R u96 (R u79 Z787 79) 96),(R (R Z4612 u102 102) u120 120),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1871,(R (R (R Z5295 u20 20) u84 84) u120 120),Z1871,Z1871⟩,⟨(R u49 Z2610 49),(R (R Z6843 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3645,(R Z7523 u88 88),(R u65 Z225 65)⟩,⟨Z1094,Z4890,Z1094,Z1094⟩,⟨Z2104,Z5774,Z2104,Z2104⟩,⟨(R (R Z2803 u102 102) u120 120),(R Z6989 u94 94),(R (R Z2803 u102 102) u120 120),(R (R Z2803 u102 102) u120 120)⟩⟩,⟨⟨Z380,Z3827,(R Z7645 u40 40),Z380⟩,⟨(R u26 Z1308 26),(R Z5032 u76 76),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2317,Z6031,Z2317,Z2317⟩,⟨(R u63 Z3024 63),(R (R Z7102 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4184,(R (R Z7790 u44 44) u108 108),(R u15 Z621 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5195 u20 20) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6583 u44 44) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3201,(R Z7207 u88 88),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3452,(R Z7379 u40 40),(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u90 90),(R Z4738 u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1929,Z5344,Z1929,Z1929⟩,⟨(R Z2670 u20 20),(R Z6887 u88 88),(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨Z267,Z3684,(R (R Z7549 u40 40) u88 88),Z267⟩,⟨Z1153,(R (R (R Z4921 u20 20) u76 76) u84 84),Z1153,Z1153⟩,⟨Z2134,(R Z5800 u102 102),Z2134,Z2134⟩,⟨Z2863,(R (R (R Z7017 u40 40) u44 44) u108 108),Z2863,Z2863⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R Z7694 u94 94),(R u65 Z434 65)⟩,⟨(R Z1390 u95 95),(R (R Z5065 u20 20) u84 84),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2347,Z6147,Z2347,Z2347⟩,⟨Z3073,(R (R Z7132 u44 44) u108 108),Z3073,Z3073⟩⟩,⟨⟨Z691,(R (R (R Z4219 u20 20) u84 84) u102 102),(R Z7829 u40 40),Z691⟩,⟨(R Z1761 u102 102),(R (R Z5214 u20 20) u84 84),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2511 49),(R (R Z6687 u44 44) u108 108),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3233 63),(R (R Z7233 u44 44) u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3501,(R (R (R Z7439 u44 44) u94 94) u108 108),(R u65 Z126 65)⟩,⟨Z1025,(R (R Z4774 u20 20) u84 84),Z1025,Z1025⟩,⟨Z1990,Z5390,Z1990,Z1990⟩,⟨(R u49 Z2718 49),(R Z6910 u40 40),(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R Z296 u102 102),Z3733,(R (R Z7581 u40 40) u94 94),(R Z296 u102 102)⟩,⟨(R (R Z1204 u20 20) u32 32),(R Z4942 u76 76),(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨Z2168,Z5821,Z2168,Z2168⟩,⟨(R u113 Z2946 113),(R Z7042 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z481,(R Z4052 u76 76),(R Z7728 u94 94),Z481⟩,⟨Z1490,Z5149,Z1490,Z1490⟩,⟨Z2363,Z6311,Z2363,Z2363⟩,⟨(R Z3118 u108 108),(R Z7155 u40 40),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z4250 u20 20) u84 84),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1800,(R (R Z5248 u20 20) u84 84),Z1800,Z1800⟩,⟨(R u113 Z2534 113),(R Z6750 u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),Z7254,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3323,(R (R Z7284 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u79 Z747 79),Z4492,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1851,(R (R (R Z5280 u20 20) u84 84) u102 102),Z1851,Z1851⟩,⟨(R u113 Z2571 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3595,(R Z7509 u88 88),(R Z189 u76 76)⟩,⟨Z1082,Z4864,Z1082,Z1082⟩,⟨(R (R Z2080 u102 102) u120 120),Z5683,(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨Z2773,(R (R Z6952 u40 40) u88 88),Z2773,Z2773⟩⟩,⟨⟨(R u79 Z346 79),Z3794,(R (R Z7625 u44 44) u108 108),(R u79 Z346 79)⟩,⟨(R u26 Z1296 26),(R (R Z5012 u76 76) u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2230,(R Z5870 u120 120),Z2230,Z2230⟩,⟨Z3003,(R Z7086 u88 88),Z3003,Z3003⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4124 u20 20) u84 84),(R (R Z7762 u44 44) u108 108),(R u79 Z556 79)⟩,⟨(R u96 Z1651 96),Z5179,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R Z2396 u102 102),(R (R Z6507 u40 40) u94 94),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3165 127),Z7193,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3378,(R Z7343 u94 94),(R u1 Z38 1)⟩,⟨(R u96 (R u79 Z794 79) 96),Z4652,(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1893,(R (R (R Z5300 u20 20) u84 84) u120 120),Z1893,Z1893⟩,⟨(R u113 Z2624 113),(R (R Z6858 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3656,(R Z7528 u88 88),(R u65 Z233 65)⟩,⟨Z1108,(R Z4898 u120 120),Z1108,Z1108⟩,⟨Z2109,(R Z5786 u120 120),Z2109,Z2109⟩,⟨(R u63 Z2808 63),(R Z6994 u40 40),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z392,Z3831,(R (R (R Z7668 u40 40) u44 44) u108 108),Z392⟩,⟨Z1362,(R (R Z5048 u76 76) u120 120),Z1362,Z1362⟩,⟨Z2326,Z6063,Z2326,Z2326⟩,⟨(R u63 Z3036 63),Z7106,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4191 u20 20) u84 84),(R (R Z7808 u44 44) u108 108),(R u79 Z645 79)⟩,⟨Z1723,(R (R Z5200 u20 20) u84 84),Z1723,Z1723⟩,⟨(R Z2477 u44 44),Z6615,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3211,(R Z7213 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3458,(R (R Z7390 u44 44) u108 108),(R u65 Z70 65)⟩,⟨(R Z938 u20 20),(R Z4746 u76 76),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1933,Z5374,Z1933,Z1933⟩,⟨Z2687,(R Z6894 u40 40),Z2687,Z2687⟩⟩,⟨⟨Z271,Z3699,(R Z7555 u88 88),Z271⟩,⟨Z1171,(R (R (R Z4927 u20 20) u76 76) u84 84),Z1171,Z1171⟩,⟨Z2143,(R Z5806 u102 102),Z2143,Z2143⟩,⟨(R Z2880 u40 40),(R Z7021 u40 40),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R (R (R Z7707 u44 44) u94 94) u108 108),(R u65 Z446 65)⟩,⟨(R u26 Z1397 26),(R (R Z5069 u20 20) u84 84),(R u26 Z1397 26),(R u26 Z1397 26)⟩,⟨Z2351,Z6167,Z2351,Z2351⟩,⟨Z3093,Z7137,Z3093,Z3093⟩⟩,⟨⟨Z695,(R (R Z4230 u20 20) u84 84),(R (R Z7835 u44 44) u108 108),Z695⟩,⟨Z1770,(R (R Z5218 u20 20) u84 84),Z1770,Z1770⟩,⟨(R u49 Z2521 49),(R Z6720 u94 94),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u63 Z3238 63),(R Z7239 u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3519,Z7451,(R u65 Z130 65)⟩,⟨Z1049,(R (R Z4778 u20 20) u84 84),Z1049,Z1049⟩,⟨Z2004,(R Z5400 u120 120),Z2004,Z2004⟩,⟨(R u113 Z2732 113),Z6915,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z300,Z3745,(R Z7586 u94 94),Z300⟩,⟨(R u26 Z1242 26),(R Z4946 u76 76),(R u26 Z1242 26),(R u26 Z1242 26)⟩,⟨Z2172,Z5828,Z2172,Z2172⟩,⟨(R u113 Z2955 113),(R Z7046 u40 40),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z507 u76 76),(R (R (R Z4056 u20 20) u76 76) u84 84),(R Z7734 u40 40),(R Z507 u76 76)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z5154 u120 120),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨Z2367,(R (R Z6359 u88 88) u94 94),Z2367,Z2367⟩,⟨(R Z3122 u108 108),Z7162,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4280 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1810,(R (R Z5252 u20 20) u84 84),Z1810,Z1810⟩,⟨(R u113 Z2538 113),(R (R Z6759 u44 44) u108 108),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3266 63),(R (R Z7260 u44 44) u108 108),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3327,Z7288,(R u65 Z25 65)⟩,⟨Z758,Z4561,Z758,Z758⟩,⟨Z1860,(R (R (R Z5284 u20 20) u84 84) u102 102),Z1860,Z1860⟩,⟨(R u113 Z2575 113),(R (R Z6824 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3632,(R (R Z7513 u88 88) u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1086,(R Z4871 u102 102),Z1086,Z1086⟩,⟨Z2084,(R Z5755 u102 102),Z2084,Z2084⟩,⟨Z2777,(R Z6957 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z356,Z3810,Z7629,Z356⟩,⟨(R u26 Z1300 26),(R Z5020 u76 76),(R u26 Z1300 26),(R u26 Z1300 26)⟩,⟨(R Z2238 u108 108),(R Z5975 u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3013 u90 90),(R Z7091 u88 88),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z586,Z4144,(R (R Z7771 u44 44) u108 108),Z586⟩,⟨(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),Z5186,(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1656 u88 88) u94 94) u95 95) 96)⟩,⟨(R Z2400 u102 102),Z6539,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨Z3188,Z7198,Z3188,Z3188⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3395,Z7356,(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4696,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R (R (R Z5304 u20 20) u84 84) u120 120),Z1911,Z1911⟩,⟨(R u113 Z2635 113),(R Z6867 u40 40),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z244,Z3665,(R (R (R Z7534 u44 44) u88 88) u108 108),Z244⟩,⟨(R (R Z1123 u88 88) u94 94),(R Z4908 u76 76),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,⟨Z2115,(R Z5790 u102 102),Z2115,Z2115⟩,⟨(R u63 Z2826 63),Z6999,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z401,Z3848,(R (R Z7678 u44 44) u108 108),Z401⟩,⟨Z1370,(R (R Z5055 u76 76) u120 120),Z1370,Z1370⟩,⟨Z2330,Z6095,Z2330,Z2330⟩,⟨(R u127 Z3050 127),Z7117,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4202 u20 20) u84 84),Z7813,(R u79 Z656 79)⟩,⟨Z1735,(R (R Z5204 u20 20) u84 84),Z1735,Z1735⟩,⟨Z2495,(R Z6647 u40 40),Z2495,Z2495⟩,⟨Z3220,Z7219,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3467,(R Z7402 u88 88),(R u1 Z90 1)⟩,⟨Z961,(R (R Z4751 u20 20) u84 84),Z961,Z961⟩,⟨Z1943,(R Z5379 u120 120),Z1943,Z1943⟩,⟨(R (R Z2698 u84 84) u120 120),Z6902,(R (R Z2698 u84 84) u120 120),(R (R Z2698 u84 84) u120 120)⟩⟩,⟨⟨Z276,Z3706,(R (R (R Z7559 u44 44) u88 88) u108 108),Z276⟩,⟨(R (R Z1179 u88 88) u95 95),(R (R (R Z4931 u20 20) u76 76) u84 84),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨Z2153,(R (R Z5811 u102 102) u120 120),Z2153,Z2153⟩,⟨(R Z2885 u40 40),(R (R Z7029 u44 44) u108 108),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u65 Z452 65),Z3880,(R (R Z7714 u40 40) u94 94),(R u65 Z452 65)⟩,⟨(R u96 Z1427 96),Z5078,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2355,Z6195,Z2355,Z2355⟩,⟨(R Z3097 u44 44),Z7144,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨Z704,(R (R Z4240 u20 20) u84 84),(R (R Z7845 u44 44) u108 108),Z704⟩,⟨Z1787,(R (R Z5237 u20 20) u84 84),Z1787,Z1787⟩,⟨(R u113 Z2526 113),Z6729,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3247 63),(R Z7244 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨Z148,Z3531,(R (R Z7481 u44 44) u108 108),Z148⟩,⟨Z1057,(R (R Z4783 u20 20) u84 84),Z1057,Z1057⟩,⟨Z2010,Z5414,Z2010,Z2010⟩,⟨(R u113 Z2743 113),Z6930,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u15 Z309 15),Z3759,Z7596,(R u15 Z309 15)⟩,⟨Z1280,(R Z4950 u76 76),Z1280,Z1280⟩,⟨Z2182,Z5839,Z2182,Z2182⟩,⟨Z2965,Z7051,Z2965,Z2965⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4071 u76 76),Z7744,(R (R Z511 u76 76) u90 90)⟩,⟨(R u26 Z1506 26),(R Z5158 u102 102),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨Z2371,(R Z6379 u88 88),Z2371,Z2371⟩,⟨(R u63 Z3127 63),(R (R Z7166 u44 44) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4302 u120 120),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1815,(R (R Z5257 u20 20) u84 84),Z1815,Z1815⟩,⟨(R u49 Z2543 49),(R Z6782 u94 94),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3272 63),Z7268,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 (R u96 Z3297 96) 127),(R Z7274 u40 40),(R u1 Z6 1)⟩,⟨(R u15 Z738 15),Z4448,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1828,(R (R Z5273 u20 20) u84 84),Z1828,Z1828⟩,⟨(R u49 Z2548 49),(R Z6798 u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩⟩,⟨⟨Z159,Z3566,(R Z7500 u88 88),Z159⟩,⟨Z1075,Z4798,Z1075,Z1075⟩,⟨Z2029,(R Z5618 u102 102),Z2029,Z2029⟩,⟨Z2756,Z6944,Z2756,Z2756⟩⟩,⟨⟨(R u79 Z331 79),Z3764,(R (R (R Z7613 u40 40) u44 44) u108 108),(R u79 Z331 79)⟩,⟨Z1287,(R Z4964 u76 76),Z1287,Z1287⟩,⟨Z2187,(R Z5854 u120 120),Z2187,Z2187⟩,⟨(R u26 Z2981 26),(R (R Z7063 u44 44) u108 108),(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4092 u76 76),(R Z7751 u40 40),(R u15 Z519 15)⟩,⟨(R u26 Z1517 26),(R Z5164 u102 102),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨Z2381,(R (R Z6431 u44 44) u108 108),Z2381,Z2381⟩,⟨(R u127 Z3151 127),Z7172,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3351,Z7305,(R u65 Z30 65)⟩,⟨(R u15 Z765 15),(R Z4604 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1868 u108 108),(R (R Z5291 u20 20) u84 84),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u49 Z2596 49),(R Z6838 u94 94),(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R u1 Z212 1),Z3641,(R (R Z7520 u88 88) u94 94),(R u1 Z212 1)⟩,⟨Z1091,(R Z4886 u120 120),Z1091,Z1091⟩,⟨Z2095,Z5762,Z2095,Z2095⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6982 u94 94),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩⟩,⟨⟨(R Z377 u40 40),Z3817,(R (R (R Z7638 u44 44) u94 94) u108 108),(R Z377 u40 40)⟩,⟨(R u26 Z1305 26),(R (R (R Z5026 u76 76) u102 102) u120 120),(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2303,Z6015,Z2303,Z2303⟩,⟨Z3018,Z7098,Z3018,Z3018⟩⟩,⟨⟨(R Z591 u44 44),Z4173,(R (R Z7787 u44 44) u108 108),(R Z591 u44 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5191 u120 120),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6559,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3198,(R (R Z7204 u88 88) u94 94),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3437,(R Z7370 u40 40),(R u65 Z63 65)⟩,⟨Z864,(R Z4733 u76 76),Z864,Z864⟩,⟨(R Z1919 u102 102),(R (R (R Z5310 u20 20) u84 84) u120 120),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2653,(R (R Z6877 u44 44) u108 108),Z2653,Z2653⟩⟩,⟨⟨Z261,Z3675,(R Z7544 u88 88),Z261⟩,⟨(R (R Z1128 u88 88) u94 94),(R (R Z4918 u76 76) u120 120),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,⟨Z2130,(R Z5797 u102 102),Z2130,Z2130⟩,⟨(R u127 Z2852 127),Z7012,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z411 1),Z3861,(R (R Z7690 u40 40) u94 94),(R u1 Z411 1)⟩,⟨Z1382,(R (R Z5061 u20 20) u84 84),Z1382,Z1382⟩,⟨Z2343,Z6131,Z2343,Z2343⟩,⟨(R u127 Z3062 127),(R Z7127 u94 94),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z671,(R (R Z4216 u20 20) u84 84),(R (R (R Z7825 u40 40) u44 44) u108 108),Z671⟩,⟨Z1758,(R (R Z5210 u20 20) u84 84),Z1758,Z1758⟩,⟨(R Z2505 u108 108),(R (R Z6675 u44 44) u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R Z3228 u94 94),Z7225,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3496,(R (R Z7429 u44 44) u108 108),(R u65 Z116 65)⟩,⟨(R Z967 u84 84),(R (R Z4769 u20 20) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1950 u40 40),(R (R Z5387 u102 102) u120 120),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u49 Z2706 49),Z6907,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨Z290,Z3719,(R Z7565 u88 88),Z290⟩,⟨Z1192,(R (R (R Z4936 u20 20) u76 76) u84 84),Z1192,Z1192⟩,⟨(R Z2160 u44 44),Z5817,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u49 Z2932 49),(R Z7039 u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z472,Z3986,(R (R (R Z7724 u44 44) u94 94) u108 108),Z472⟩,⟨Z1470,(R Z5124 u120 120),Z1470,Z1470⟩,⟨Z2360,Z6219,Z2360,Z2360⟩,⟨Z3110,Z7151,Z3110,Z3110⟩⟩,⟨⟨Z715,(R (R Z4246 u20 20) u84 84),Z715,Z715⟩,⟨Z1797,(R (R (R Z5244 u20 20) u84 84) u120 120),Z1797,Z1797⟩,⟨(R u113 Z2531 113),(R (R Z6743 u44 44) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3253 127),(R Z7250 u40 40),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3319,(R (R Z7278 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z743 79),(R Z4480 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1847,(R (R (R Z5277 u20 20) u84 84) u102 102),Z1847,Z1847⟩,⟨(R u113 Z2568 113),(R Z6804 u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩⟩,⟨⟨Z174,Z3579,(R Z7504 u88 88),Z174⟩,⟨Z1079,(R Z4859 u102 102),Z1079,Z1079⟩,⟨Z2074,Z5671,Z2074,Z2074⟩,⟨Z2768,(R Z6949 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z341 79),Z3773,Z7622,(R u79 Z341 79)⟩,⟨(R u26 Z1293 26),(R Z4990 u76 76),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨(R Z2214 u44 44),(R Z5863 u120 120),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2994,(R Z7083 u88 88),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z550 79),(R Z4108 u76 76),(R (R Z7759 u44 44) u108 108),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5174,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2390,(R (R Z6476 u44 44) u108 108),Z2390,Z2390⟩,⟨(R u127 Z3162 127),Z7186,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩⟩,⟨⟨⟨Z35,Z3359,(R Z7319 u88 88),Z35⟩,⟨(R u79 Z788 79),(R Z4620 u102 102),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1873,(R (R Z5296 u20 20) u84 84),Z1873,Z1873⟩,⟨(R u113 Z2621 113),(R Z6849 u40 40),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3647,(R (R Z7524 u40 40) u88 88),(R u65 Z226 65)⟩,⟨Z1095,(R Z4891 u120 120),Z1095,Z1095⟩,⟨Z2105,Z5775,Z2105,Z2105⟩,⟨(R Z2804 u102 102),(R Z6990 u94 94),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨Z383,Z3828,(R (R Z7647 u44 44) u108 108),Z383⟩,⟨(R u26 Z1311 26),(R (R Z5044 u76 76) u120 120),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2318,Z6035,Z2318,Z2318⟩,⟨(R u63 Z3025 63),Z7103,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4188,(R (R (R Z7798 u40 40) u44 44) u108 108),(R u15 Z622 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5196 u20 20) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2454,Z6595,Z2454,Z2454⟩,⟨Z3203,(R (R Z7208 u40 40) u88 88),Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3454,(R Z7381 u40 40),(R u65 Z67 65)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z4739 u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1930,(R Z5349 u120 120),Z1930,Z1930⟩,⟨(R Z2671 u20 20),(R Z6890 u94 94),(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨Z268,Z3686,(R (R Z7550 u40 40) u88 88),Z268⟩,⟨Z1154,(R (R (R Z4922 u20 20) u76 76) u84 84),Z1154,Z1154⟩,⟨Z2135,(R Z5801 u102 102),Z2135,Z2135⟩,⟨Z2866,(R Z7018 u40 40),Z2866,Z2866⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R Z7695 u94 94),(R u65 Z437 65)⟩,⟨(R Z1392 u95 95),(R (R Z5066 u20 20) u84 84),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2348,(R (R Z6151 u44 44) u108 108),Z2348,Z2348⟩,⟨Z3082,Z7133,Z3082,Z3082⟩⟩,⟨⟨Z692,(R (R (R Z4220 u20 20) u84 84) u102 102),(R Z7830 u40 40),Z692⟩,⟨Z1762,(R (R Z5215 u20 20) u84 84),Z1762,Z1762⟩,⟨(R u49 Z2514 49),Z6695,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3234 63),Z7236,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3505,(R Z7441 u94 94),(R u65 Z127 65)⟩,⟨Z1044,(R (R (R Z4775 u20 20) u84 84) u102 102),Z1044,Z1044⟩,⟨(R Z1999 u40 40),Z5391,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2719 49),(R (R Z6912 u44 44) u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3735,(R (R (R Z7583 u44 44) u94 94) u108 108),(R Z297 u102 102)⟩,⟨(R Z1205 u20 20),(R (R Z4943 u76 76) u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2169,Z5823,Z2169,Z2169⟩,⟨(R u113 Z2947 113),Z7043,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z492,(R (R (R Z4053 u20 20) u76 76) u84 84),(R Z7729 u94 94),Z492⟩,⟨Z1491,Z5151,Z1491,Z1491⟩,⟨Z2364,Z6319,Z2364,Z2364⟩,⟨Z3119,(R Z7156 u40 40),Z3119,Z3119⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z4251 u20 20) u84 84),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1801,(R (R (R Z5249 u20 20) u84 84) u102 102),Z1801,Z1801⟩,⟨(R u113 Z2535 113),Z6751,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7255,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3324,(R (R Z7285 u44 44) u108 108),(R u65 Z22 65)⟩,⟨(R u79 Z748 79),Z4496,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1854,(R (R (R Z5281 u20 20) u84 84) u102 102),Z1854,Z1854⟩,⟨(R u113 Z2572 113),Z6816,(R u113 Z2572 113),(R u113 Z2572 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3596,(R Z7510 u88 88),(R Z190 u84 84)⟩,⟨Z1083,(R Z4865 u120 120),Z1083,Z1083⟩,⟨(R Z2081 u120 120),Z5704,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨Z2774,(R (R (R Z6954 u44 44) u88 88) u108 108),Z2774,Z2774⟩⟩,⟨⟨Z349,Z3795,(R (R Z7626 u44 44) u108 108),Z349⟩,⟨(R u26 Z1297 26),(R Z5013 u76 76),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2235,Z5871,Z2235,Z2235⟩,⟨Z3005,(R Z7087 u88 88),Z3005,Z3005⟩⟩,⟨⟨(R u79 Z557 79),Z4126,Z7764,(R u79 Z557 79)⟩,⟨(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R Z5180 u120 120),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96),(R u96 (R (R (R Z1653 u88 88) u94 94) u95 95) 96)⟩,⟨Z2397,(R (R (R Z6515 u44 44) u94 94) u108 108),Z2397,Z2397⟩,⟨(R u127 Z3166 127),Z7194,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3380,(R (R (R Z7348 u44 44) u94 94) u108 108),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4668,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1894,(R (R Z5301 u20 20) u84 84),Z1894,Z1894⟩,⟨(R u113 Z2632 113),(R (R (R Z6864 u40 40) u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3658,(R Z7529 u88 88),(R u65 Z237 65)⟩,⟨Z1109,(R Z4901 u120 120),Z1109,Z1109⟩,⟨Z2110,(R Z5787 u120 120),Z2110,Z2110⟩,⟨(R u63 Z2811 63),(R (R Z6996 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z394,Z3832,(R Z7670 u40 40),Z394⟩,⟨Z1364,(R Z5049 u76 76),Z1364,Z1364⟩,⟨Z2327,(R Z6073 u40 40),Z2327,Z2327⟩,⟨(R u63 Z3037 63),(R Z7107 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4192 u20 20) u84 84),(R (R Z7809 u44 44) u108 108),(R u79 Z646 79)⟩,⟨Z1730,(R (R Z5201 u20 20) u84 84),Z1730,Z1730⟩,⟨(R Z2478 u40 40),Z6623,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3214,(R Z7214 u88 88),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3460,(R (R Z7391 u44 44) u108 108),(R u65 Z71 65)⟩,⟨(R Z940 u20 20),(R (R Z4748 u76 76) u120 120),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1934,Z5375,Z1934,Z1934⟩,⟨(R Z2694 u120 120),(R (R Z6896 u44 44) u108 108),(R Z2694 u120 120),(R Z2694 u120 120)⟩⟩,⟨⟨Z272,Z3701,(R Z7556 u88 88),Z272⟩,⟨Z1174,(R (R (R (R Z4928 u20 20) u76 76) u84 84) u102 102),Z1174,Z1174⟩,⟨Z2144,(R Z5807 u102 102),Z2144,Z2144⟩,⟨(R Z2882 u40 40),(R (R Z7022 u44 44) u108 108),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u65 Z447 65),Z3876,(R Z7708 u94 94),(R u65 Z447 65)⟩,⟨(R u26 Z1398 26),(R (R (R Z5070 u20 20) u84 84) u120 120),(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2352,Z6175,Z2352,Z2352⟩,⟨(R Z3094 u44 44),(R Z7138 u40 40),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z696,(R (R Z4232 u20 20) u84 84),(R (R Z7836 u44 44) u108 108),Z696⟩,⟨Z1771,(R (R (R Z5219 u20 20) u84 84) u120 120),Z1771,Z1771⟩,⟨(R u49 Z2522 49),Z6721,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨(R u63 Z3239 63),(R Z7240 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z139,Z3521,(R (R (R Z7469 u40 40) u44 44) u108 108),Z139⟩,⟨Z1051,(R (R Z4780 u20 20) u84 84),Z1051,Z1051⟩,⟨Z2006,Z5404,Z2006,Z2006⟩,⟨(R u113 Z2733 113),Z6916,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u15 Z302 15),Z3746,(R Z7587 u94 94),(R u15 Z302 15)⟩,⟨Z1254,(R Z4947 u76 76),Z1254,Z1254⟩,⟨Z2179,Z5833,Z2179,Z2179⟩,⟨(R u113 Z2956 113),Z7047,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4057 u76 76),(R (R Z7736 u44 44) u108 108),(R (R Z508 u76 76) u90 90)⟩,⟨(R (R Z1497 u94 94) u95 95),Z5155,(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2368,(R Z6363 u88 88),Z2368,Z2368⟩,⟨(R Z3123 u108 108),(R (R Z7163 u44 44) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z727 15),Z4296,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1812,(R (R Z5254 u20 20) u84 84),Z1812,Z1812⟩,⟨(R u113 Z2540 113),Z6762,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3267 63),Z7264,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3328,Z7289,(R u65 Z26 65)⟩,⟨(R u15 Z759 15),Z4574,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1863,(R (R Z5287 u20 20) u84 84),Z1863,Z1863⟩,⟨(R u113 Z2576 113),(R Z6829 u94 94),(R u113 Z2576 113),(R u113 Z2576 113)⟩⟩,⟨⟨Z194,Z3633,(R (R Z7514 u88 88) u94 94),Z194⟩,⟨Z1087,(R Z4872 u102 102),Z1087,Z1087⟩,⟨Z2087,(R Z5756 u102 102),Z2087,Z2087⟩,⟨Z2778,(R Z6958 u88 88),Z2778,Z2778⟩⟩,⟨⟨Z359,Z3811,Z7631,Z359⟩,⟨(R u26 Z1301 26),(R (R Z5022 u76 76) u102 102),(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨(R Z2240 u108 108),Z5991,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3014 u90 90),(R Z7092 u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4156 u102 102),(R (R (R Z7777 u40 40) u44 44) u108 108),(R Z587 u44 44)⟩,⟨(R u96 (R (R Z1657 u88 88) u95 95) 96),(R Z5187 u120 120),(R u96 (R (R Z1657 u88 88) u95 95) 96),(R u96 (R (R Z1657 u88 88) u95 95) 96)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6543 u40 40),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3194,Z7200,Z3194,Z3194⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3399,(R (R Z7357 u44 44) u108 108),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4700 u120 120),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1912,(R (R Z5306 u20 20) u84 84),Z1912,Z1912⟩,⟨(R u113 Z2636 113),(R Z6868 u40 40),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z247,Z3666,(R Z7538 u88 88),Z247⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z4911 u76 76),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,⟨Z2116,(R Z5791 u102 102),Z2116,Z2116⟩,⟨(R u127 Z2846 127),(R Z7002 u40 40),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z403 u88 88),Z3854,(R (R Z7679 u44 44) u108 108),(R Z403 u88 88)⟩,⟨Z1371,(R Z5056 u76 76),Z1371,Z1371⟩,⟨Z2331,Z6103,Z2331,Z2331⟩,⟨(R u127 Z3051 127),(R (R Z7121 u40 40) u94 94),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4204 u20 20) u84 84),(R (R (R Z7818 u40 40) u44 44) u108 108),(R u79 Z657 79)⟩,⟨Z1736,(R (R (R Z5205 u20 20) u84 84) u120 120),Z1736,Z1736⟩,⟨(R Z2501 u108 108),(R (R Z6655 u44 44) u108 108),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨Z3224,(R Z7220 u40 40),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3488,(R (R Z7404 u40 40) u88 88),(R u1 Z91 1)⟩,⟨Z963,Z4758,Z963,Z963⟩,⟨Z1944,Z5381,Z1944,Z1944⟩,⟨(R (R Z2699 u84 84) u120 120),(R Z6903 u88 88),(R (R Z2699 u84 84) u120 120),(R (R Z2699 u84 84) u120 120)⟩⟩,⟨⟨Z281,Z3708,(R (R (R Z7560 u44 44) u88 88) u108 108),Z281⟩,⟨(R (R Z1180 u88 88) u95 95),(R (R (R Z4932 u20 20) u76 76) u84 84),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2154,(R Z5812 u102 102),Z2154,Z2154⟩,⟨Z2912,(R (R Z7030 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z455,Z3881,(R (R Z7716 u40 40) u94 94),Z455⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5081,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2356,Z6203,Z2356,Z2356⟩,⟨Z3099,(R (R Z7147 u44 44) u108 108),Z3099,Z3099⟩⟩,⟨⟨Z706,(R (R (R Z4241 u20 20) u84 84) u120 120),(R (R Z7846 u44 44) u108 108),Z706⟩,⟨Z1788,(R (R (R Z5238 u20 20) u84 84) u102 102),Z1788,Z1788⟩,⟨(R u113 Z2527 113),Z6731,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3248 127),(R Z7245 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨Z150,Z3536,(R (R Z7482 u44 44) u108 108),Z150⟩,⟨Z1058,Z4787,Z1058,Z1058⟩,⟨Z2015,(R Z5415 u120 120),Z2015,Z2015⟩,⟨(R u113 Z2744 113),(R Z6932 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u15 Z315 15),Z3760,Z7604,(R u15 Z315 15)⟩,⟨(R Z1282 u90 90),(R Z4951 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2183 u108 108),Z5843,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z2966,Z7052,Z2966,Z2966⟩⟩,⟨⟨Z512,(R Z4072 u76 76),Z7746,Z512⟩,⟨(R u26 Z1507 26),(R Z5160 u102 102),(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨Z2375,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2375,Z2375⟩,⟨(R u63 Z3128 63),Z7167,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4424,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1817,(R (R (R Z5268 u20 20) u84 84) u102 102),Z1817,Z1817⟩,⟨(R u49 Z2544 49),(R (R Z6788 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),Z7269,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36561 ok36561)
