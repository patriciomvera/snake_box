import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s29985 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3539279) (lf 120952453562404) (lf 90117)) (node (lf 1368227) (lf 6641602564839673528336) (lf 1368227) (lf 1368227)) (node (lf 614467) (lf 9297996777246626889772) (lf 614467) (lf 614467)) (node (lf 16175194343) (lf 1004396186532397094) (lf 16175194343) (lf 16175194343))) (node (node (lf 11476787339) (lf 3383707) (lf 134152767569976) (lf 11476787339)) (node (lf 33538124898341) (lf 11543085080) (lf 33538124898341) (lf 33538124898341)) (node (lf 51132995624981) (lf 963869282746941492) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135041811574325428) (lf 105015708975160) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 14161207443) (lf 878301994170105896) (lf 120953259130948) (lf 14161207443)) (node (lf 33538661834773) (lf 9297915703657241051164) (lf 33538661834773) (lf 33538661834773)) (node (lf 12839492372788973043740) (lf 116562057658446) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1056887) (lf 91263491948552) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 524323) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 66524816023593) (lf 7600842277067709333544) (lf 66524816023593) (lf 66524816023593)) (node (lf 1892455) (lf 134155384815624) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 9932603412) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335435) (lf 3244381) (lf 129749620686884) (lf 1335435)) (node (lf 127005338443943) (lf 7822239221555506102288) (lf 127005338443943) (lf 127005338443943)) (node (lf 58829979607051) (lf 954857685445673004) (lf 58829979607051) (lf 58829979607051)) (node (lf 16175194349) (lf 105014769516586) (lf 16175194349) (lf 16175194349))) (node (node (lf 86321394720901) (lf 89619862323216) (lf 14764703814) (lf 86321394720901)) (node (lf 15839109260) (lf 1080962874132037656) (lf 15839109260) (lf 15839109260)) (node (lf 16443416725) (lf 8043735279319965663286) (lf 16443416725) (lf 16443416725)) (node (lf 70926621122665) (lf 129755190755396) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 117108525670547) (lf 94568939257900) (lf 117108525670547) (lf 117108525670547)) (node (lf 101716973740181) (lf 100066027552796) (lf 101716973740181) (lf 101716973740181)) (node (lf 1827035) (lf 138553095848026) (lf 1827035) (lf 1827035)) (node (lf 2023647) (lf 1098976173398310920) (lf 2023647) (lf 2023647))) (node (node (lf 88521223348365) (lf 14228676692) (lf 88521223348365) (lf 88521223348365)) (node (lf 94905178124558541550600218) (lf 837761896110571560) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8255283307) (lf 1099000914021089292) (lf 8255283307) (lf 8255283307)) (node (lf 3260715) (lf 81368558567444) (lf 3260715) (lf 3260715)))) (node (node (node (lf 10000375941) (lf 3309929) (lf 828753597881057318) (lf 10000375941)) (node (lf 57727112241189) (lf 954842292282884112) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893197967) (lf 117659421818926) (lf 13893197967) (lf 13893197967)) (node (lf 16443662515) (lf 1564740) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956875) (lf 10939531288) (lf 1098976173398392882) (lf 9731956875)) (node (lf 1071961176664260750) (lf 131948912050200) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 51133398278219) (lf 12483035194) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599003) (lf 1062964973599031378) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838659603) (lf 98966985769012) (lf 5838659603) (lf 5838659603)) (node (lf 101717107957927) (lf 1080949679992602652) (lf 101717107957927) (lf 101717107957927)) (node (lf 942187) (lf 131949449314400) (lf 942187) (lf 942187)) (node (lf 17249050865) (lf 81373255860236) (lf 17249050865) (lf 17249050865))) (node (node (lf 86441664369572614215221262) (lf 119859854442586) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 68723570860085) (lf 138549740404776) (lf 68723570860085) (lf 68723570860085)) (node (lf 1941613) (lf 105013293416468) (lf 1941613) (lf 1941613)) (node (lf 3522871) (lf 828753594659684388) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9740061023700435124228) (lf 3309941) (lf 990885382684442666) (lf 9740061023700435124228)) (node (lf 90068884532267570048622626) (lf 774711497837576216) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 102158438002440724053245970) (lf 954862082686713908) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389300) (lf 16376127604) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1224996691971784712) (lf 89620667170844) (lf 115454224400444) (lf 1224996691971784712)) (node (lf 102816485367955) (lf 1080983764853276696) (lf 102816485367955) (lf 102816485367955)) (node (lf 8191345281055680184474) (lf 16912449600) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 114852675792889672658288700) (lf 801722100888010760) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269787) (lf 107214598307894) (lf 1269787) (lf 1269787)) (node (lf 31339772813353) (lf 1080949679992864796) (lf 31339772813353) (lf 31339772813353)) (node (lf 1990819) (lf 14965571592) (lf 1990819) (lf 1990819)) (node (lf 3244301) (lf 8117396131735627300876) (lf 3244301) (lf 3244301))) (node (node (lf 2214830105) (lf 954842291477086224) (lf 2214830105) (lf 2214830105)) (node (lf 1564735) (lf 810742497369554988) (lf 1564735) (lf 1564735)) (node (lf 1135039063399416036) (lf 14965768228) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178821) (lf 15838576676) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 155659) (lf 3293523) (lf 120952453627940) (lf 155659)) (node (lf 88255274414894044227608610) (lf 94567664025616) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1459221260487139394) (lf 94564442964012) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16040911055) (lf 1004403883113906214) (lf 16040911055) (lf 16040911055))) (node (node (lf 13624500363) (lf 107212852977692) (lf 14764703804) (lf 13624500363)) (node (lf 59927477723179) (lf 1080958476085461016) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327672045637) (lf 102266795671606) (lf 64327672045637) (lf 64327672045637)) (node (lf 8121147479) (lf 122609103093820) (lf 8121147479) (lf 8121147479))) (node (node (lf 7748434236364146507923) (lf 107213658521640) (lf 9003002015344788996178) (lf 7748434236364146507923)) (node (lf 64324987412501) (lf 94568469331996) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103053766813) (lf 119860995244116) (lf 139103053766813) (lf 139103053766813)) (node (lf 974959) (lf 11945787400) (lf 974959) (lf 974959))) (node (node (lf 51129505521685) (lf 117658683621440) (lf 51129505521685) (lf 51129505521685)) (node (lf 101717040857256) (lf 810740296198815784) (lf 101717040857256) (lf 101717040857256)) (node (lf 7047274535) (lf 860280996711710732) (lf 7047274535) (lf 7047274535)) (node (lf 3522847) (lf 115458653700116) (lf 3522847) (lf 3522847)))) (node (node (node (lf 7158066364012550996100) (lf 3408225) (lf 7453250308979743342630) (lf 7158066364012550996100)) (node (lf 100617059360903) (lf 837748701971038224) (lf 100617059360903) (lf 100617059360903)) (node (lf 120410416439435) (lf 1135001672419639340) (lf 120410416439435) (lf 120410416439435)) (node (lf 7986913395) (lf 1062954526829281322) (lf 7986913395) (lf 7986913395))) (node (node (lf 6346382602072256233604) (lf 94568939094040) (lf 13556842570) (lf 6346382602072256233604)) (node (lf 61026049777679) (lf 100062001020952) (lf 61026049777679) (lf 61026049777679)) (node (lf 65426781003847) (lf 100063611977782) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872496543863466164280) (lf 115461539381318) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 117110136348821) (lf 981879287706239020) (lf 117110136348821) (lf 117110136348821)) (node (lf 101167217918100) (lf 819740902141902876) (lf 101167217918100) (lf 101167217918100)) (node (lf 1585337444088922204) (lf 16107110512) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 9445859000902036996286) (lf 4563894280) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 720662262378037388) (lf 14631067738) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 138001260044443) (lf 954855485616947240) (lf 138001260044443) (lf 138001260044443)) (node (lf 8255266891) (lf 12819005460) (lf 8255266891) (lf 8255266891)) (node (lf 3408175) (lf 1098959680723976212) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1543577607) (lf 3244397) (lf 7748542329347709157414) (lf 1543577607)) (node (lf 31338833158153) (lf 1134986279257047056) (lf 31338833158153) (lf 31338833158153)) (node (lf 1695889) (lf 927837187193028654) (lf 1695889) (lf 1695889)) (node (lf 16846315699) (lf 778310) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222795) (lf 13087211544) (lf 1098976173398753330) (lf 11745222795)) (node (lf 32439284441139) (lf 14362001432) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626072694811) (lf 954865382027067450) (lf 67626072694811) (lf 67626072694811)) (node (lf 16846250203) (lf 1099000919389798492) (lf 16846250203) (lf 16846250203))) (node (node (lf 12282159239) (lf 98966986031156) (lf 12282159239) (lf 12282159239)) (node (lf 135802102669479) (lf 117658213859356) (lf 135802102669479) (lf 135802102669479)) (node (lf 1925349) (lf 122605479125012) (lf 1925349) (lf 1925349)) (node (lf 3219847) (lf 990868890009763852) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 131954482479200) (lf 1564833) (lf 1564833)) (node (lf 35738221977645) (lf 9298113868637915480104) (lf 35738221977645) (lf 35738221977645)) (node (lf 13429788193594314408036) (lf 1099000914557960212) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3506491) (lf 11408850980) (lf 3506491) (lf 3506491)))) (node (node (node (lf 1812045835) (lf 3424633) (lf 11945934898) (lf 1812045835)) (node (lf 96218878664843) (lf 837761893560287256) (lf 96218878664843) (lf 96218878664843)) (node (lf 120410819158163) (lf 1080962874132135988) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664576213) (lf 122607492366386) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 1812111379) (lf 927831143905607708) (lf 134148203774012) (lf 1812111379)) (node (lf 133603213631667) (lf 8053850136) (lf 133603213631667) (lf 133603213631667)) (node (lf 1810525) (lf 116554675683392) (lf 1810525) (lf 1810525)) (node (lf 139105067245789) (lf 91262015537160) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959644179) (lf 1135007172595253302) (lf 3959644179) (lf 3959644179)) (node (lf 35737953558553) (lf 1134992876326813724) (lf 35737953558553) (lf 35737953558553)) (node (lf 7315726437) (lf 105015306240008) (lf 7315726437) (lf 7315726437)) (node (lf 3457297) (lf 76972793823244) (lf 3457297) (lf 3457297))) (node (node (lf 2214797329) (lf 6641530507245635469328) (lf 2214797329) (lf 2214797329)) (node (lf 516143) (lf 100067101294636) (lf 516143) (lf 516143)) (node (lf 1135037413930598572) (lf 14965850148) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3293509) (lf 97861098684452) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1204357) (lf 3473751) (lf 115454224416804) (lf 1204357)) (node (lf 1368103) (lf 774698307187736592) (lf 1368103) (lf 1368103)) (node (lf 47834057990151) (lf 113261241024556) (lf 47834057990151) (lf 47834057990151)) (node (lf 1974385) (lf 1004413778718703654) (lf 1974385) (lf 1974385))) (node (node (lf 24740152582149) (lf 819744752043212816) (lf 573508) (lf 24740152582149)) (node (lf 59926403915789) (lf 1080959575597105176) (lf 59926403915789) (lf 59926403915789)) (node (lf 14832804051) (lf 1080963973643763766) (lf 14832804051) (lf 14832804051)) (node (lf 16577880279) (lf 12818645052) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801155093) (lf 981877088682983464) (lf 46732801155093) (lf 46732801155093)) (node (lf 31339638464533) (lf 783712101364776988) (lf 31339638464533) (lf 31339638464533)) (node (lf 138553297944732) (lf 138552693194836) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105583) (lf 573448) (lf 2105583) (lf 2105583))) (node (node (lf 51131384569877) (lf 13087014976) (lf 51131384569877) (lf 51131384569877)) (node (lf 12416630952) (lf 8855247895680004816936) (lf 12416630952) (lf 12416630952)) (node (lf 135255904018598) (lf 105012756185100) (lf 135255904018598) (lf 135255904018598)) (node (lf 3260709) (lf 134150351650836) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 11140628518) (lf 2483101701)) (node (lf 6715398561535624495238) (lf 79171280175120) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1053962173196812426) (lf 7822230230848925761582) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7986896979) (lf 12819251250) (lf 7986896979) (lf 7986896979))) (node (node (lf 774704907278172292) (lf 102265520603160) (lf 129757136912476) (lf 774704907278172292)) (node (lf 11142328850567594819598) (lf 12482723864) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248573974) (lf 927843783054721082) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8389615731) (lf 129757338239046) (lf 8389615731) (lf 8389615731))) (node (node (lf 954862087519248530) (lf 94568939716652) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1499191) (lf 837755299040804892) (lf 1499191) (lf 1499191)) (node (lf 1585337444088922144) (lf 981897974907617358) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067553) (lf 120952453627912) (lf 8658067553) (lf 8658067553))) (node (node (lf 990878240020267148) (lf 1597536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1126004372998013082) (lf 1134999473396121640) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 15906726091) (lf 81368088805396) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 1098959680724041748) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4764917767) (lf 3375473) (lf 101166478721066) (lf 4764917767)) (node (lf 12349415590) (lf 85766202163224) (lf 12349415590) (lf 12349415590)) (node (lf 1728595) (lf 819754096281436212) (lf 1728595) (lf 1728595)) (node (lf 68727597867123) (lf 14094426194) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 13892968591) (lf 878294296783290396) (lf 1098979471933276216) (lf 13892968591)) (node (lf 63225610002451) (lf 983064) (lf 63225610002451) (lf 63225610002451)) (node (lf 138003542139091) (lf 9298239979323086733370) (lf 138003542139091) (lf 138003542139091)) (node (lf 2072701) (lf 1099008066416705644) (lf 2072701) (lf 2072701))) (node (node (lf 13745439023113) (lf 1135014320561684532) (lf 13745439023113) (lf 13745439023113)) (node (lf 135801968320663) (lf 10469965852) (lf 135801968320663) (lf 135801968320663)) (node (lf 1925351) (lf 1564767) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 9395732492) (lf 3326211) (lf 3326211))) (node (node (lf 1564827) (lf 131954482544752) (lf 1564827) (lf 1564827)) (node (lf 68723839311917) (lf 783720899605282860) (lf 68723839311917) (lf 68723839311917)) (node (lf 13429788193594314358828) (lf 516132) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3350935) (lf 12348489764) (lf 3350935) (lf 3350935)))) (node (node (node (lf 5033287691) (lf 3187075) (lf 12348522552) (lf 5033287691)) (node (lf 102816082649227) (lf 92365419511832) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 119858847760436) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664461493) (lf 122607492448306) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3422773267) (lf 981891931620196380) (lf 1098999263142838332) (lf 3422773267)) (node (lf 8929061900174174208146) (lf 138546787581976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 68725718605909) (lf 117655797940288) (lf 68725718605909) (lf 68725718605909)) (node (lf 141304224653533) (lf 101158828146696) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361547) (lf 13087752250) (lf 10537361547) (lf 10537361547)) (node (lf 66524279136281) (lf 774711499179786280) (lf 66524279136281) (lf 66524279136281)) (node (lf 7852630117) (lf 12818366472) (lf 7852630117) (lf 7852630117)) (node (lf 3277077) (lf 81368558370836) (lf 3277077) (lf 3277077))) (node (node (lf 6509830161) (lf 7822122127965194256400) (lf 6509830161) (lf 6509830161)) (node (lf 11806208975238779568160) (lf 819749698234925100) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 7584211047) (lf 122609640030244) (lf 7584211047) (lf 7584211047)) (node (lf 3293511) (lf 1098976173398310948) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1204359) (lf 3391835) (lf 990907372917112868) (lf 1204359)) (node (lf 88859811084653856798556166) (lf 98965710602256) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12027736550504384708614) (lf 11543511084) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1657386792662171752) (lf 1099000915765919782) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9887652997285959254020) (lf 13087408144) (lf 852036) (lf 9887652997285959254020)) (node (lf 15839109290) (lf 98960341893144) (lf 15839109290) (lf 15839109290)) (node (lf 121510330785941) (lf 117659958689846) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577650871) (lf 122609103093828) (lf 16577650871) (lf 16577650871))) (node (node (lf 83418980840614172431630340) (lf 810742501865848876) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 64325524299813) (lf 7822230220953321111580) (lf 64325524299813) (lf 64325524299813)) (node (lf 794719) (lf 138552827412566) (lf 794719) (lf 794719)) (node (lf 2056431) (lf 851976) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736280076) (lf 138549404860480) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 67624059232283) (lf 9297978760649094119464) (lf 67624059232283) (lf 67624059232283)) (node (lf 13282160193960349040680) (lf 945860934504169484) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3309863) (lf 801722104512135188) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4630618117) (lf 3309923) (lf 11140923430) (lf 4630618117)) (node (lf 8486322024707295297670) (lf 119856431841296) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 43435743043599) (lf 95663954591790) (lf 43435743043599) (lf 43435743043599)) (node (lf 7718199347) (lf 1564732) (lf 7718199347) (lf 7718199347))) (node (node (lf 5301739535) (lf 1597464) (lf 134156257230956) (lf 5301739535)) (node (lf 131403384971407) (lf 524312) (lf 131403384971407) (lf 131403384971407)) (node (lf 1108007568553951382) (lf 102262634971194) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8255266907) (lf 1062960575552520266) (lf 8255266907) (lf 8255266907))) (node (node (lf 1677910035) (lf 13087653934) (lf 1677910035) (lf 1677910035)) (node (lf 93694038668630720082395158) (lf 10469507100) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 876647) (lf 981902372954128470) (lf 876647) (lf 876647)) (node (lf 8658034753) (lf 1098993765584617480) (lf 8658034753) (lf 8658034753))) (node (node (lf 270351) (lf 16912769148) (lf 270351) (lf 270351)) (node (lf 35738222026781) (lf 119858042454056) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846250187) (lf 122605479182356) (lf 16846250187) (lf 16846250187)) (node (lf 3424565) (lf 9002956945263654748180) (lf 3424565) (lf 3424565)))) (node (node (node (lf 91269532598407) (lf 3506545) (lf 120957688315946) (lf 91269532598407)) (node (lf 12349415590) (lf 85768349646872) (lf 12349415590) (lf 12349415590)) (node (lf 63228026216531) (lf 837768493180338228) (lf 63228026216531) (lf 63228026216531)) (node (lf 68727597867061) (lf 1564776) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 18143082815497) (lf 819744752848519196) (lf 990893080071340088) (lf 18143082815497)) (node (lf 92487031319405306755432466) (lf 1080980466318344216) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 138003542139035) (lf 14630469696) (lf 138003542139035) (lf 138003542139035)) (node (lf 68727329235005) (lf 9395339272) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330428900450345598996) (lf 12215148598) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9076653869361651826838) (lf 8043735265026314502172) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1990891) (lf 122610311200831) (lf 1990891) (lf 1990891)) (node (lf 3227913) (lf 120955675049996) (lf 3227913) (lf 3227913))) (node (node (lf 1564815) (lf 774698303697911824) (lf 1564815) (lf 1564815)) (node (lf 68723570810909) (lf 98967589650476) (lf 68723570810909) (lf 68723570810909)) (node (lf 139104396091621) (lf 122607492284452) (lf 139104396091621) (lf 139104396091621)) (node (lf 3473729) (lf 13556596772) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9597722763) (lf 3416479) (lf 115461069619256) (lf 9597722763)) (node (lf 8633859947400709554314) (lf 810742494416699416) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206034056095482002) (lf 138550545711156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135041812513980596) (lf 105015306682418) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10403094675) (lf 107212853674012) (lf 1098989367538040900) (lf 10403094675)) (node (lf 31339638579237) (lf 756690503600504860) (lf 31339638579237) (lf 31339638579237)) (node (lf 53332555767837) (lf 138546787385408) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606975708) (lf 6979616776) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111123) (lf 102265521111098) (lf 14698111123) (lf 14698111123)) (node (lf 31339638497305) (lf 774711502937882664) (lf 31339638497305) (lf 31339638497305)) (node (lf 7852564517) (lf 6980100104) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 1098959680723779604) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 92368640737296) (lf 303139) (lf 303139)) (node (lf 11806492703664705568800) (lf 7822257251347178405932) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7449960495) (lf 129755190755364) (lf 7449960495) (lf 7449960495)) (node (lf 3293515) (lf 1098979471933243428) (lf 3293515) (lf 3293515)))))) (node (node (node (node (node (lf 155653) (lf 3162451) (lf 6979813412) (lf 155653)) (node (lf 1400995) (lf 6715389541134645952528) (lf 1400995) (lf 1400995)) (node (lf 680003) (lf 11543248940) (lf 680003) (lf 680003)) (node (lf 16175194287) (lf 12819152934) (lf 16175194287) (lf 16175194287))) (node (node (lf 13624270987) (lf 3441023) (lf 557116) (lf 13624270987)) (node (lf 24741897609229) (lf 954857684640038936) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158341) (lf 1080962874132398132) (lf 64327135158341) (lf 64327135158341)) (node (lf 2023543) (lf 122607895101496) (lf 2023543) (lf 2023543))) (node (node (lf 12013756563) (lf 837761900606865448) (lf 1098999263142838340) (lf 12013756563)) (node (lf 64325524299827) (lf 6641602571436743295004) (lf 64325524299827) (lf 64325524299827)) (node (lf 12839492374438441811996) (lf 119860592590926) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 1056879) (lf 91266444738568) (lf 1056879) (lf 1056879))) (node (node (lf 1286173) (lf 1335360) (lf 1286173) (lf 1286173)) (node (lf 66524816023577) (lf 783718702192640040) (lf 66524816023577) (lf 66524816023577)) (node (lf 7449944167) (lf 860268902083624972) (lf 7449944167) (lf 7449944167)) (node (lf 3359007) (lf 9932668948) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597579) (lf 3277149) (lf 134148204068900) (lf 1597579)) (node (lf 100616656707719) (lf 819734303461523472) (lf 100616656707719) (lf 100616656707719)) (node (lf 12175256455500754599946) (lf 954857687056285740) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 17248952557) (lf 122606955577386) (lf 17248952557) (lf 17248952557))) (node (node (lf 95117487743109) (lf 107212048367632) (lf 15838576710) (lf 95117487743109)) (node (lf 1433647) (lf 98964099989528) (lf 1433647) (lf 1433647)) (node (lf 134705007206549) (lf 9298113876334496874550) (lf 134705007206549) (lf 134705007206549)) (node (lf 66528306077753) (lf 134153237332036) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 117110136283283) (lf 11544059948) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702591025331) (lf 7822239228152575868956) (lf 134702591025331) (lf 134702591025331)) (node (lf 1827031) (lf 16107044960) (lf 1827031) (lf 1827031)) (node (lf 2023615) (lf 101159096745992) (lf 2023615) (lf 2023615))) (node (node (lf 121506840682645) (lf 14362001443) (lf 121506840682645) (lf 121506840682645)) (node (lf 102816351084699) (lf 9297996775047603634216) (lf 102816351084699) (lf 102816351084699)) (node (lf 7315742795) (lf 105013292859412) (lf 7315742795) (lf 7315742795)) (node (lf 3309867) (lf 909808493555843092) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9933258885) (lf 3342697) (lf 91264028999718) (lf 9933258885)) (node (lf 31338833174537) (lf 1080943082923098128) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040714383) (lf 11677728814) (lf 16040714383) (lf 16040714383)) (node (lf 16577880275) (lf 778308) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731956871) (lf 13087014936) (lf 990889780730953778) (lf 9731956871)) (node (lf 1071961176664227982) (lf 8053587992) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51133398278171) (lf 131953878499386) (lf 51133398278171) (lf 51133398278171)) (node (lf 16980598971) (lf 1062972121699680338) (lf 16980598971) (lf 16980598971))) (node (node (lf 5838921751) (lf 12080930868) (lf 5838921751) (lf 5838921751)) (node (lf 101717107957911) (lf 85769960554524) (lf 101717107957911) (lf 101717107957911)) (node (lf 876579) (lf 1135039055815114848) (lf 876579) (lf 876579)) (node (lf 17249042672) (lf 9395535884) (lf 17249042672) (lf 17249042672))) (node (node (lf 1319067) (lf 119859854639194) (lf 1319067) (lf 1319067)) (node (lf 33539064438813) (lf 7896161319033439420456) (lf 33539064438813) (lf 33539064438813)) (node (lf 68727060930667) (lf 1062954525352886292) (lf 68727060930667) (lf 68727060930667)) (node (lf 3359035) (lf 91263491948580) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9740061028098481635332) (lf 3342709) (lf 1098971775351947306) (lf 9740061028098481635332)) (node (lf 90068884478223274941366282) (lf 783718697226534936) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438020455122562727954) (lf 963869282075672628) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 112434528969722038816768052) (lf 16376389748) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956877) (lf 107212853215260) (lf 120952453627964) (lf 9731956877)) (node (lf 133603213615283) (lf 119854821228568) (lf 133603213615283) (lf 133603213615283)) (node (lf 9224371956933029675162) (lf 113256140750912) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 114852675792889672121417788) (lf 81368424022024) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1946378259) (lf 1080963977066709046) (lf 1946378259) (lf 1946378259)) (node (lf 31339772813337) (lf 1134992876326617116) (lf 31339772813337) (lf 31339772813337)) (node (lf 1597603) (lf 105014769303560) (lf 1597603) (lf 1597603)) (node (lf 3293453) (lf 76970377838604) (lf 3293453) (lf 3293453))) (node (node (lf 2214830097) (lf 79171279847440) (lf 2214830097) (lf 2214830097)) (node (lf 532543) (lf 9297969755648862617644) (lf 532543) (lf 532543)) (node (lf 9298240007368016167084) (lf 12818350116) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3195205) (lf 16375513124) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 6979878948) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 7822194185559232315408) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1459221259480481796) (lf 1080958476085624876) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040911023) (lf 122606687060006) (lf 16040911023) (lf 16040911023))) (node (node (lf 7453250302387237781643) (lf 89619861536784) (lf 852028) (lf 7453250302387237781643)) (node (lf 59926403964941) (lf 94566053412888) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132995510293) (lf 12214337590) (lf 51132995510293) (lf 51132995510293)) (node (lf 8121147447) (lf 122609640030268) (lf 8121147447) (lf 8121147447))) (node (node (lf 1220629) (lf 11275624488) (lf 1098993765584797778) (lf 1220629)) (node (lf 33538930286629) (lf 774704904257503260) (lf 33538930286629) (lf 33538930286629)) (node (lf 139103053717661) (lf 14227865684) (lf 139103053717661) (lf 139103053717661)) (node (lf 115457138689183988937637950) (lf 12348489736) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51129505521677) (lf 119857706909760) (lf 51129505521677) (lf 51129505521677)) (node (lf 101717040857256) (lf 98967321215016) (lf 101717040857256) (lf 101717040857256)) (node (lf 6912794663) (lf 12818939916) (lf 6912794663) (lf 6912794663)) (node (lf 3178789) (lf 120956211920916) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1089541) (lf 3440993) (lf 97867675353126) (lf 1089541)) (node (lf 127005875364007) (lf 837748703581650960) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053962173398212802) (lf 1080958476622889004) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255348851) (lf 1062972119015325738) (lf 8255348851) (lf 8255348851))) (node (node (lf 702640716170477700) (lf 107213926793240) (lf 120960372670546) (lf 702640716170477700)) (node (lf 11142112669538808283150) (lf 100063611633688) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 47834326425623) (lf 1135007169977778230) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872528070710259417144) (lf 122609640030278) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 117110136283269) (lf 94568939520044) (lf 117110136283269) (lf 117110136283269)) (node (lf 134152768102578) (lf 837755296893321244) (lf 134152768102578) (lf 134152768102578)) (node (lf 1585320401457348640) (lf 138554572243056) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 2105473) (lf 120952453562376) (lf 2105473) (lf 2105473))) (node (node (lf 8117288054694580748428) (lf 14631329882) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 855786745484361882) (lf 92365419708456) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 7181262891) (lf 14966489108) (lf 7181262891) (lf 7181262891)) (node (lf 3457327) (lf 945837291111743508) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617319431) (lf 3309933) (lf 8117477210822571278374) (lf 2617319431)) (node (lf 57728185999397) (lf 783712100156669976) (lf 57728185999397) (lf 57728185999397)) (node (lf 16174932113) (lf 1080959575597514798) (lf 16174932113) (lf 16174932113)) (node (lf 16309182643) (lf 1826886) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706443) (lf 138549404860440) (lf 101159633649720) (lf 13892706443)) (node (lf 63225610018867) (lf 14630469656) (lf 63225610018867) (lf 63225610018867)) (node (lf 104576584825608357357961242) (lf 9298113878533520130106) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846250171) (lf 129755190755432) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642887) (lf 107214464090164) (lf 14429642887) (lf 14429642887)) (node (lf 135802102669463) (lf 119857237147676) (lf 135802102669463) (lf 135802102669463)) (node (lf 1990885) (lf 14965792804) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 93467883945996) (lf 3285391) (lf 3285391))) (node (node (lf 1826977) (lf 13087211616) (lf 1826977) (lf 1826977)) (node (lf 35738221977629) (lf 92367030583336) (lf 35738221977629) (lf 35738221977629)) (node (lf 13429734148749317144620) (lf 122606686879780) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3522875) (lf 93462515236900) (lf 3522875) (lf 3522875)))) (node (node (node (lf 2885787659) (lf 3449251) (lf 11945951282) (lf 2885787659)) (node (lf 129204361732267) (lf 92363272028184) (lf 129204361732267) (lf 129204361732267)) (node (lf 133604958691475) (lf 98964100087860) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104664576181) (lf 105015306387506) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422724115) (lf 927848736091652124) (lf 990907372917112892) (lf 3422724115)) (node (lf 6863008549520194945170) (lf 138546787385368) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53332555817045) (lf 116556286296128) (lf 53332555817045) (lf 53332555817045)) (node (lf 139105067180253) (lf 93461307228168) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 3959644171) (lf 1135014320695902262) (lf 3959644171) (lf 3959644171)) (node (lf 66524816023607) (lf 6641602578033813061672) (lf 66524816023607) (lf 66524816023607)) (node (lf 7852597349) (lf 105015708942344) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 9932406804) (lf 3490065) (lf 3490065))) (node (node (lf 4362346521) (lf 6862891436130552741904) (lf 4362346521) (lf 4362346521)) (node (lf 1564859) (lf 7822239236948668891180) (lf 1564859) (lf 1564859)) (node (lf 1135039063399366828) (lf 111063492804644) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3342661) (lf 97861232902180) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1335429) (lf 3490135) (lf 120952453644324) (lf 1335429)) (node (lf 30239724216359) (lf 774698308798349328) (lf 30239724216359) (lf 30239724216359)) (node (lf 12027736550504854511682) (lf 116559775957036) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129856946281) (lf 1004418176765280294) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 24740957921293) (lf 837759150552727568) (lf 13556596804) (lf 24740957921293)) (node (lf 59927477723149) (lf 95665565057048) (lf 59927477723149) (lf 59927477723149)) (node (lf 16443416787) (lf 100063611715638) (lf 16443416787) (lf 16443416787)) (node (lf 16577880247) (lf 134153237332028) (lf 16577880247) (lf 16577880247))) (node (node (lf 46732801187861) (lf 107213658783784) (lf 46732801187861) (lf 46732801187861)) (node (lf 64325255864357) (lf 6862999529118679597084) (lf 64325255864357) (lf 64325255864357)) (node (lf 1135028616763703452) (lf 119861129461846) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105567) (lf 13556596744) (lf 2105567) (lf 2105567))) (node (node (lf 51131384569869) (lf 131952334995520) (lf 51131384569869) (lf 51131384569869)) (node (lf 12416614568) (lf 9297969753449839362088) (lf 12416614568) (lf 12416614568)) (node (lf 66527500754985) (lf 105012756250636) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309861) (lf 801722101559345172) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630585349) (lf 3539297) (lf 11140644902) (lf 4630585349)) (node (lf 8486322024707362447522) (lf 79172890787856) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8634058124478159274122) (lf 810743596881182766) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7986896947) (lf 14966734898) (lf 7986896947) (lf 7986896947))) (node (node (lf 774704907479523460) (lf 10939269144) (lf 134155183489116) (lf 774704907479523460)) (node (lf 91277957943849737030778894) (lf 954865381221548056) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 16577650899) (lf 954865381221597242) (lf 16577650899) (lf 16577650899)) (node (lf 8389615723) (lf 134155384815686) (lf 8389615723) (lf 8389615723))) (node (node (lf 954862087049461892) (lf 107213927415852) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339772796967) (lf 8855274910680699322396) (lf 31339772796967) (lf 31339772796967)) (node (lf 843877) (lf 1080977167783559246) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 134148203773960) (lf 8658067521) (lf 8658067521))) (node (node (lf 990879889489035404) (lf 16107724912) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 9224227823600260169882) (lf 113260972589096) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 15906726059) (lf 105013293056020) (lf 15906726059) (lf 15906726059)) (node (lf 3227955) (lf 1098959680724058132) (lf 3227955) (lf 3227955)))) (node (node (node (lf 4765048839) (lf 3441009) (lf 11408998442) (lf 4765048839)) (node (lf 12349415590) (lf 10469212184) (lf 12349415590) (lf 12349415590)) (node (lf 50033618231379) (lf 837768491032854580) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528306159701) (lf 14966997074) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 7600842263877932630150) (lf 774708756574732316) (lf 990893079265837112) (lf 7600842263877932630150)) (node (lf 63225878437907) (lf 16912449560) (lf 63225878437907) (lf 63225878437907)) (node (lf 121510733439131) (lf 13825065024) (lf 121510733439131) (lf 121510733439131)) (node (lf 70926889558109) (lf 666609712007053320) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 18143619751945) (lf 837769597188259894) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010591510958326464662) (lf 138548935098396) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1990887) (lf 12818571332) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 9395798028) (lf 3350935) (lf 3350935))) (node (node (lf 1826971) (lf 138549404860536) (lf 1826971) (lf 1826971)) (node (lf 68723839311901) (lf 6715425585324827770924) (lf 68723839311901) (lf 68723839311901)) (node (lf 139104396091627) (lf 1564708) (lf 139104396091627) (lf 139104396091627)) (node (lf 3375425) (lf 491556) (lf 3375425) (lf 3375425)))) (node (node (node (lf 2885902347) (lf 3219847) (lf 12348588088) (lf 2885902347)) (node (lf 129205167055019) (lf 1080956277062172696) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043744303020015894674) (lf 12080382004) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104664330421) (lf 945860937054306354) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 5570256915) (lf 89620667432988) (lf 134148204068924) (lf 5570256915)) (node (lf 8929061901273685835922) (lf 6346436651858344083484) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398294557) (lf 119853210615872) (lf 51133398294557) (lf 51133398294557)) (node (lf 139104664527069) (lf 4026826760) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550643867) (lf 963877535123947578) (lf 12550643867) (lf 12550643867)) (node (lf 35737953542185) (lf 94569274638376) (lf 35737953542185) (lf 35737953542185)) (node (lf 7315693637) (lf 14965850120) (lf 7315693637) (lf 7315693637)) (node (lf 3293461) (lf 945837291111481364) (lf 3293461) (lf 3293461))) (node (node (lf 6510092321) (lf 9297861653864642740240) (lf 6510092321) (lf 6510092321)) (node (lf 11806492703664705601592) (lf 9297978762848117375020) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 7584211023) (lf 122610311200804) (lf 7584211023) (lf 7584211023)) (node (lf 3342663) (lf 101159096746020) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1335431) (lf 3440987) (lf 1098993765584617508) (lf 1335431)) (node (lf 88859811120682653817520134) (lf 7822230214356251344912) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 98531217821735768159698950) (lf 131952938975276) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1657395039200723052) (lf 12819185706) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720907) (lf 963859940119330832) (lf 15838576708) (lf 86321394720907)) (node (lf 129753983303820) (lf 12080021528) (lf 129753983303820) (lf 129753983303820)) (node (lf 134704470319253) (lf 12214599734) (lf 134704470319253) (lf 134704470319253)) (node (lf 1112522164304265398) (lf 122609640030276) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 83418980840616371454885892) (lf 819749701120606252) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 64325524299797) (lf 810733701276532764) (lf 64325524299797) (lf 64325524299797)) (node (lf 778331) (lf 14630518874) (lf 778331) (lf 778331)) (node (lf 2056415) (lf 15838576648) (lf 2056415) (lf 2056415))) (node (node (lf 86322065875085) (lf 13826023502) (lf 86322065875085) (lf 86322065875085)) (node (lf 32439015923739) (lf 837761893963087912) (lf 32439015923739) (lf 32439015923739)) (node (lf 13282196222757368004648) (lf 990896930777956364) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3326247) (lf 9002812830075578630164) (lf 3326247) (lf 3326247)))) (node (node (node (lf 2483200005) (lf 3342691) (lf 134151559610406) (lf 2483200005)) (node (lf 1384489) (lf 9664462864) (lf 1384489) (lf 1384489)) (node (lf 12322920488879339945998) (lf 95665565204526) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16577896691) (lf 778300) (lf 16577896691) (lf 16577896691))) (node (node (lf 5301723147) (lf 117658683621400) (lf 828760191998033970) (lf 5301723147)) (node (lf 131403384938639) (lf 113254932676632) (lf 131403384938639) (lf 131403384938639)) (node (lf 1761493) (lf 1135009369000771642) (lf 1761493) (lf 1761493)) (node (lf 8255135803) (lf 1099000918181838922) (lf 8255135803) (lf 8255135803))) (node (node (lf 1677910023) (lf 963877534318641198) (lf 1677910023) (lf 1677910023)) (node (lf 93696104730989123407855654) (lf 927827290380304412) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 942183) (lf 117655798022230) (lf 942183) (lf 942183)) (node (lf 8657969249) (lf 120953259130888) (lf 8657969249) (lf 8657969249))) (node (node (lf 221207) (lf 16913031292) (lf 221207) (lf 221207)) (node (lf 68723839311931) (lf 11275075624) (lf 68723839311931) (lf 68723839311931)) (node (lf 16846250155) (lf 1004413777510744084) (lf 16846250155) (lf 16846250155)) (node (lf 3359031) (lf 9003001981259928535060) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13745036271623) (lf 3539313) (lf 11409358890) (lf 13745036271623)) (node (lf 1507497) (lf 1080949679992307736) (lf 1507497) (lf 1507497)) (node (lf 50033618214931) (lf 8855274923874838855732) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528305913909) (lf 1826920) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10035172900632860393480) (lf 878301993364799516) (lf 9003002001051137835064) (lf 10035172900632860393480)) (node (lf 102816619602099) (lf 116556286296088) (lf 102816619602099) (lf 102816619602099)) (node (lf 138003407855819) (lf 786496) (lf 138003407855819) (lf 138003407855819)) (node (lf 68726792364093) (lf 76970377445384) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10330428896601853558792) (lf 13087719478) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9076653868811560468630) (lf 954848889352650780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925315) (lf 122605478772744) (lf 1925315) (lf 1925315)) (node (lf 3293449) (lf 9396092940) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 810727101253746704) (lf 1826959) (lf 1826959)) (node (lf 68723570745373) (lf 7822230229749414133804) (lf 68723570745373) (lf 68723570745373)) (node (lf 132507057823917) (lf 105015708942372) (lf 132507057823917) (lf 132507057823917)) (node (lf 3506497) (lf 14093533220) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10403029131) (lf 3506557) (lf 120958627840056) (lf 10403029131)) (node (lf 8633913990596238000266) (lf 819749693805658136) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 954862083492184116) (lf 1744981) (lf 1744981)) (node (lf 1135041812513849524) (lf 1062954527366152242) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 12013707411) (lf 1134996726765027356) (lf 990907372917112900) (lf 12013707411)) (node (lf 31339638579221) (lf 92369446043676) (lf 31339638579221) (lf 31339638579221)) (node (lf 68725987057693) (lf 131949449314368) (lf 68725987057693) (lf 68725987057693)) (node (lf 1153060609606910172) (lf 134148203511816) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550627467) (lf 107214866939962) (lf 12550627467) (lf 12550627467)) (node (lf 66524279119913) (lf 9297933724652820332584) (lf 66524279119913) (lf 66524279119913)) (node (lf 6778560549) (lf 129755190755336) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 91269397528596) (lf 3490073) (lf 3490073))) (node (node (lf 319523) (lf 7822176171160722800656) (lf 319523) (lf 319523)) (node (lf 1597507) (lf 837764095133827116) (lf 1597507) (lf 1597507)) (node (lf 7449927727) (lf 129757338239012) (lf 7449927727) (lf 7449927727)) (node (lf 3359055) (lf 4563894308) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 286725) (lf 3227987) (lf 134148203708452) (lf 286725)) (node (lf 1466531) (lf 6862963493724590800912) (lf 1466531) (lf 1466531)) (node (lf 1663171) (lf 927836086473326636) (lf 1663171) (lf 1663171)) (node (lf 16040943823) (lf 14966636582) (lf 16040943823) (lf 16040943823))) (node (node (lf 11476885643) (lf 3506559) (lf 573500) (lf 11476885643)) (node (lf 59926403964965) (lf 981879282806915096) (lf 59926403964965) (lf 59926403964965)) (node (lf 46734814781461) (lf 1135006070466150452) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147507) (lf 12818350140) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161240211) (lf 878304193193394216) (lf 129749620686916) (lf 14161240211)) (node (lf 29140480991253) (lf 6862963500321660567580) (lf 29140480991253) (lf 29140480991253)) (node (lf 139103053766869) (lf 13825212494) (lf 139103053766869) (lf 139103053766869)) (node (lf 1007735) (lf 11408850952) (lf 1007735) (lf 1007735))) (node (node (lf 33537051025429) (lf 548928) (lf 33537051025429) (lf 33537051025429)) (node (lf 66524279021593) (lf 6715425583125804515368) (lf 66524279021593) (lf 66524279021593)) (node (lf 7986815079) (lf 122604942032908) (lf 7986815079) (lf 7986815079)) (node (lf 3440927) (lf 9932685332) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335443) (lf 3318163) (lf 93469628776486) (lf 1335443)) (node (lf 127005875314855) (lf 837748699823554576) (lf 127005875314855) (lf 127005875314855)) (node (lf 12175328513094792527882) (lf 1080958476085887020) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 140753663541484) (lf 945860936517435434) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 95118293082253) (lf 89620666875928) (lf 16375513158) (lf 95118293082253)) (node (lf 25841409253391) (lf 100059853537304) (lf 25841409253391) (lf 25841409253391)) (node (lf 1098999269653364884) (lf 963870382258569270) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 113643749955258445950943288) (lf 134155384815684) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 99516339626117) (lf 13087637548) (lf 99516339626117) (lf 99516339626117)) (node (lf 134702322573461) (lf 8043600157037493141532) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827023) (lf 983136) (lf 1827023) (lf 1827023)) (node (lf 1958111) (lf 990893079265738760) (lf 1958111) (lf 1958111))) (node (node (lf 121506840682637) (lf 14362632278) (lf 121506840682637) (lf 121506840682637)) (node (lf 138001260109995) (lf 11274813480) (lf 138001260109995) (lf 138001260109995)) (node (lf 7315742763) (lf 122605478903828) (lf 7315742763) (lf 7315742763)) (node (lf 3326251) (lf 945837291111677972) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1105927) (lf 3178861) (lf 990883183661121574) (lf 1105927)) (node (lf 57728185999399) (lf 79172891050000) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998050958) (lf 11677925422) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 1826884) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745239183) (lf 131952334995480) (lf 1098976173398458418) (lf 11745239183)) (node (lf 8781505959233624260750) (lf 138546787123224) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 67626206978123) (lf 12483231802) (lf 67626206978123) (lf 67626206978123)) (node (lf 16846315739) (lf 1099000918718709842) (lf 16846315739) (lf 16846315739))) (node (node (lf 12282159251) (lf 13087703092) (lf 12282159251) (lf 12282159251)) (node (lf 135802102669491) (lf 1134992876326354972) (lf 135802102669491) (lf 135802102669491)) (node (lf 106994141370981130044981282) (lf 138546787582048) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3162371) (lf 76969840771084) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 1135026965952036954) (lf 1319063) (lf 1319063)) (node (lf 68723570860077) (lf 954855486422417448) (lf 68723570860077) (lf 68723570860077)) (node (lf 68727060930661) (lf 1062972117538930708) (lf 68727060930661) (lf 68727060930661)) (node (lf 3391803) (lf 909818389160312868) (lf 3391803) (lf 3391803)))) (node (node (node (lf 9740061028098951421956) (lf 3252619) (lf 101167015591986) (lf 9740061028098951421956)) (node (lf 90068884532266470469812234) (lf 810740295393411096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 120410953392339) (lf 981883680853590068) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676543674628493180980) (lf 860288695843356722) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10805715085) (lf 10940022812) (lf 6979878972) (lf 10805715085)) (node (lf 133602810945683) (lf 1135026961187029016) (lf 133602810945683) (lf 133602810945683)) (node (lf 9224371956933029609626) (lf 113257751363648) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 114852675792886373586534460) (lf 945837291111350280) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 3959660571) (lf 100066497855542) (lf 3959660571) (lf 3959660571)) (node (lf 66524279136309) (lf 1080949680529866780) (lf 66524279136309) (lf 66524279136309)) (node (lf 8929278100447367282850) (lf 1564680) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326221) (lf 990868890009960460) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 1080943082922508304) (lf 4362346525) (lf 4362346525)) (node (lf 516155) (lf 6863008545114027376684) (lf 516155) (lf 516155)) (node (lf 1080994218402152620) (lf 14965833764) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3227973) (lf 828760191729549348) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 1106053) (lf 3408215) (lf 129749620391972) (lf 1106053)) (node (lf 88255274414891845003001860) (lf 7895981161854204739600) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 11953940565910645915652) (lf 94566053576748) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040714415) (lf 122606687125542) (lf 16040714415) (lf 16040714415))) (node (node (lf 1155085) (lf 774708755769425936) (lf 15838576700) (lf 1155085)) (node (lf 33538124849165) (lf 837765192095219736) (lf 33538124849165) (lf 33538124849165)) (node (lf 64327672045589) (lf 954863182198341686) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986798647) (lf 120959097602108) (lf 7986798647) (lf 7986798647))) (node (node (lf 29139004497941) (lf 954855485616750627) (lf 29139004497941) (lf 29139004497941)) (node (lf 33538930286613) (lf 8855211860285916020764) (lf 33538930286613) (lf 33538930286613)) (node (lf 138553297944788) (lf 131955623329876) (lf 138553297944788) (lf 138553297944788)) (node (lf 2105595) (lf 491528) (lf 2105595) (lf 2105595))) (node (node (lf 33537050976269) (lf 119859854393408) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416630964) (lf 7822230227550390878248) (lf 12416630964) (lf 12416630964)) (node (lf 16040911015) (lf 14966423564) (lf 16040911015) (lf 16040911015)) (node (lf 3195173) (lf 9932963860) (lf 3195173) (lf 3195173)))) (node (node (node (lf 872488965) (lf 3473761) (lf 101166210285606) (lf 872488965)) (node (lf 127005338427527) (lf 9297996761853464100880) (lf 127005338427527) (lf 127005338427527)) (node (lf 981897982089117834) (lf 1135001672419835948) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7852679251) (lf 1098983323848310826) (lf 7852679251) (lf 7852679251))) (node (node (lf 774698310208405636) (lf 107214463729688) (lf 134154512400466) (lf 774698310208405636)) (node (lf 11142328850567594852390) (lf 1135007169977434136) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12618104422856248672326) (lf 1135007169977974838) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13872528070710125199416) (lf 122610311200838) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 810733704834072708) (lf 107213927219244) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 134152566751380) (lf 102265050841116) (lf 134152566751380) (lf 134152566751380)) (node (lf 12987084341976450695200) (lf 16912449656) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067577) (lf 6979813384) (lf 8658067577) (lf 8658067577))) (node (node (lf 990879889489084564) (lf 786467) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1126004372998078634) (lf 1080956277062369320) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16040960235) (lf 860285395295158292) (lf 16040960235) (lf 16040960235)) (node (lf 3506479) (lf 990873288056537108) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4764803079) (lf 3342701) (lf 8707773021182350671910) (lf 4764803079)) (node (lf 57727112224777) (lf 810733698323546136) (lf 57727112224777) (lf 57727112224777)) (node (lf 1974417) (lf 6863008549512073887796) (lf 1974417) (lf 1974417)) (node (lf 9224480056519836713138) (lf 13557555274) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222791) (lf 138551552344088) (lf 101159767867448) (lf 11745222791)) (node (lf 63225878454323) (lf 786456) (lf 63225878454323) (lf 63225878454323)) (node (lf 104576584825608357357895706) (lf 1080966172667281466) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846119099) (lf 134153237332072) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429905047) (lf 1080962877555081268) (lf 14429905047) (lf 14429905047)) (node (lf 100617327796375) (lf 10469769244) (lf 100617327796375) (lf 100617327796375)) (node (lf 1876163) (lf 12818571300) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 8117333081340843999244) (lf 3293443) (lf 3293443))) (node (node (lf 1269911) (lf 138551552344160) (lf 1269911) (lf 1269911)) (node (lf 68723839311925) (lf 1080956277599633448) (lf 68723839311925) (lf 68723839311925)) (node (lf 13429788193594314407980) (lf 105014769303588) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3178813) (lf 990885382684229668) (lf 3178813) (lf 3178813)))) (node (node (node (lf 5033271307) (lf 3506553) (lf 120958225186866) (lf 5033271307)) (node (lf 102815948431499) (lf 11274616856) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605361377491) (lf 1135006070465888308) (lf 133605361377491) (lf 133605361377491)) (node (lf 134706483601589) (lf 122607492431922) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5570207763) (lf 963877533110681628) (lf 1098993765584617532) (lf 5570207763)) (node (lf 8929061901273753084066) (lf 131949449314328) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 68725987057755) (lf 1135023662652096576) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304224719085) (lf 294920) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107389979) (lf 102265520652346) (lf 6107389979) (lf 6107389979)) (node (lf 31339772715033) (lf 6715389554328785485864) (lf 31339772715033) (lf 31339772715033)) (node (lf 7047258181) (lf 14965768200) (lf 7047258181) (lf 7047258181)) (node (lf 3522833) (lf 801722100888141844) (lf 3522833) (lf 3522833))) (node (node (lf 6509830169) (lf 702640711002193936) (lf 6509830169) (lf 6509830169)) (node (lf 1564855) (lf 7896026213243641315372) (lf 1564855) (lf 1564855)) (node (lf 1957999) (lf 122609103093796) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 990889780730806308) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1597573) (lf 3539287) (lf 134148203790372) (lf 1597573)) (node (lf 30239724199943) (lf 9297933711458680799248) (lf 30239724199943) (lf 30239724199943)) (node (lf 12027664488512300269574) (lf 117659287601196) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 70926084186217) (lf 1004423674323501094) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9887580933094851559428) (lf 89619861864464) (lf 14093533252) (lf 9887580933094851559428)) (node (lf 130303739125901) (lf 1135002771930857496) (lf 130303739125901) (lf 130303739125901)) (node (lf 14295916693) (lf 1135007169977516086) (lf 14295916693) (lf 14295916693)) (node (lf 16577781975) (lf 134155384815676) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980732527781374738436) (lf 1080956280485314600) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 64325255864341) (lf 810733699129049116) (lf 64325255864341) (lf 64325255864341)) (node (lf 138553297895580) (lf 14362083414) (lf 138553297895580) (lf 138553297895580)) (node (lf 2105535) (lf 14093533192) (lf 2105535) (lf 2105535))) (node (node (lf 85835946946058649289785356) (lf 10939727936) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 1531963) (lf 819747495453573160) (lf 1531963) (lf 1531963)) (node (lf 66528037642341) (lf 122604942311436) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 801722102096216084) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409392645) (lf 3162467) (lf 111061815083046) (lf 1409392645)) (node (lf 8486285992611741450374) (lf 1134986279256588304) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 837765192497971246) (lf 1695823) (lf 1695823)) (node (lf 8255332435) (lf 12819300408) (lf 8255332435) (lf 8255332435))) (node (node (lf 1171471) (lf 13086752792) (lf 15838576744) (lf 1171471)) (node (lf 96218744414351) (lf 1080966172666970136) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134423) (lf 102261024358458) (lf 14430134423) (lf 14430134423)) (node (lf 8389615707) (lf 1004418179181199434) (lf 8389615707) (lf 8389615707))) (node (node (lf 954862087519248516) (lf 1135001675037114412) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 30239992635415) (lf 837755300651417628) (lf 30239992635415) (lf 30239992635415)) (node (lf 876645) (lf 116556286394452) (lf 876645) (lf 876645)) (node (lf 8658034801) (lf 990902974870536200) (lf 8658034801) (lf 8658034801))) (node (node (lf 270363) (lf 1335416) (lf 270363) (lf 270363)) (node (lf 35738222026805) (lf 116559507521576) (lf 35738222026805) (lf 35738222026805)) (node (lf 16040943819) (lf 122605479100436) (lf 16040943819) (lf 16040943819)) (node (lf 3277107) (lf 8117513229723985657876) (lf 3277107) (lf 3277107)))) (node (node (node (lf 11208351879) (lf 3457393) (lf 11409063978) (lf 11208351879)) (node (lf 1384614) (lf 927827290380009496) (lf 1384614) (lf 1384614)) (node (lf 63227757764691) (lf 102266661453876) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867109) (lf 14765514844) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1187857) (lf 810737553593761820) (lf 1098979471933341752) (lf 1187857)) (node (lf 92487031319406406334308386) (lf 113257751363608) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 138003542139083) (lf 14227767360) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 76968229961736) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 31337759285257) (lf 100066497396790) (lf 31337759285257) (lf 31337759285257)) (node (lf 9076653869361651925158) (lf 7896134290838605381660) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892547) (lf 14965850175) (lf 1892547) (lf 1892547)) (node (lf 3178761) (lf 9395814412) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 138551552344184) (lf 1237135) (lf 1237135)) (node (lf 33538661785629) (lf 6862999537914772619308) (lf 33538661785629) (lf 33538661785629)) (node (lf 132507057873069) (lf 1826852) (lf 132507057873069) (lf 132507057873069)) (node (lf 3408193) (lf 557092) (lf 3408193) (lf 3408193)))) (node (node (node (lf 5033385995) (lf 3375485) (lf 12348604472) (lf 5033385995)) (node (lf 6862972516324592599178) (lf 92367030124568) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929188018558074372242) (lf 131953475846196) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 134705544077493) (lf 990896933328093234) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 5570453523) (lf 107212853477404) (lf 120952453644356) (lf 5570453523)) (node (lf 1482805) (lf 6641584557038233780252) (lf 1482805) (lf 1482805)) (node (lf 68725718605853) (lf 131948912312384) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513900345131228) (lf 4563697672) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698127515) (lf 102265520914490) (lf 14698127515) (lf 14698127515)) (node (lf 35737953542169) (lf 774711501327269928) (lf 35737953542169) (lf 35737953542169)) (node (lf 7315693605) (lf 111063492804616) (lf 7315693605) (lf 7315693605)) (node (lf 3326229) (lf 990873288056274964) (lf 3326229) (lf 3326229))) (node (node (lf 10805813393) (lf 6641584550441164013584) (lf 10805813393) (lf 10805813393)) (node (lf 96718788228421268288241696) (lf 837764092986343468) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7584210991) (lf 12818645028) (lf 7584210991) (lf 7584210991)) (node (lf 3162443) (lf 990893079265738788) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1597575) (lf 3490139) (lf 120953259130916) (lf 1597575)) (node (lf 100617059377319) (lf 810727104206766096) (lf 100617059377319) (lf 100617059377319)) (node (lf 1663051) (lf 11543707692) (lf 1663051) (lf 1663051)) (node (lf 1657395039200723048) (lf 14966669354) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 95117487743115) (lf 963877532305375248) (lf 16375513156) (lf 95117487743115)) (node (lf 129753983303820) (lf 954862082686615576) (lf 129753983303820) (lf 129753983303820)) (node (lf 16443482325) (lf 12214796342) (lf 16443482325) (lf 16443482325)) (node (lf 66528440393833) (lf 122610311200836) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 83418980840616371656237060) (lf 878301994438541356) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 64324987297813) (lf 8855247889082935050268) (lf 64324987297813) (lf 64324987297813)) (node (lf 778327) (lf 131956025983066) (lf 778327) (lf 778327)) (node (lf 2056383) (lf 16375513096) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230805) (lf 14227767331) (lf 121506572230805) (lf 121506572230805)) (node (lf 67623924949035) (lf 102265856147496) (lf 67623924949035) (lf 67623924949035)) (node (lf 1925227) (lf 1062954524816015372) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 828743699323617300) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3178857) (lf 801731997163995174) (lf 4630683653)) (node (lf 31338833174565) (lf 131951059927056) (lf 31338833174565) (lf 31338833174565)) (node (lf 12322920488879339913230) (lf 1135002771931004974) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16846332147) (lf 1826876) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301723143) (lf 117660831105048) (lf 9002839868166017318962) (lf 5301723143)) (node (lf 855780147877691534) (lf 116553870213144) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1753300) (lf 113262180548666) (lf 1753300) (lf 1753300)) (node (lf 16980599027) (lf 1004423677276291154) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 107214061633582) (lf 3691192343) (lf 3691192343)) (node (lf 93696104730989123407855638) (lf 954848888547180572) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 843843) (lf 1080983764853325914) (lf 843843) (lf 843843)) (node (lf 8657969217) (lf 1098999263142838280) (lf 8657969217) (lf 8657969217))) (node (node (lf 221199) (lf 981902379597906006) (lf 221199) (lf 221199)) (node (lf 33539064504365) (lf 131952670539816) (lf 33539064504365) (lf 33539064504365)) (node (lf 15772246187) (lf 1004418175557320724) (lf 15772246187) (lf 15772246187)) (node (lf 3424567) (lf 1098959680724336660) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13745036271621) (lf 3178869) (lf 129753781469226) (lf 13745036271621)) (node (lf 1400875) (lf 85769960259608) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 9297996781644673400884) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329169461) (lf 15839256684) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035172900632860393480) (lf 837759151358033948) (lf 4698177596) (lf 10035172900632860393480)) (node (lf 100617462112403) (lf 1135023662652096536) (lf 100617462112403) (lf 100617462112403)) (node (lf 120410684874907) (lf 16107044928) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658419804) (lf 81366276538376) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10330428900450345598984) (lf 963877534855512118) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1515577) (lf 8855392004271011168284) (lf 1515577) (lf 1515577)) (node (lf 1925283) (lf 12818087944) (lf 1925283) (lf 1925283)) (node (lf 3326217) (lf 129751768203276) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 819734300642705424) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 95509714830349899919687724) (lf 7896017206044386557996) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 139104396091565) (lf 122607894986788) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522881) (lf 14764703780) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11476770955) (lf 3539325) (lf 12348883000) (lf 11476770955)) (node (lf 8633913991695749628042) (lf 837764092583575576) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 8855392017465150701620) (lf 51132995625029) (lf 51132995625029)) (node (lf 1103514964915290292) (lf 1062972119552196658) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 14161191059) (lf 1135014318951071772) (lf 115455700910148) (lf 14161191059)) (node (lf 64325255864371) (lf 7822176177757792567324) (lf 64325255864371) (lf 64325255864371)) (node (lf 68725718556701) (lf 1135039055815114816) (lf 68725718556701) (lf 68725718556701)) (node (lf 1139548161054703836) (lf 11140382728) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 14698111115) (lf 1135009371618508858) (lf 14698111115) (lf 14698111115)) (node (lf 66524279119897) (lf 783718698434543656) (lf 66524279119897) (lf 66524279119897)) (node (lf 16443613413) (lf 129757338238984) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 97866467393556) (lf 3391773) (lf 3391773))) (node (node (lf 352291) (lf 756683908678221840) (lf 352291) (lf 352291)) (node (lf 565315) (lf 8855274919476792344620) (lf 565315) (lf 565315)) (node (lf 7449731119) (lf 134153237332004) (lf 7449731119) (lf 7449731119)) (node (lf 3457359) (lf 111055640952868) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155655) (lf 3277139) (lf 115454224400420) (lf 155655)) (node (lf 88253503491431971867082756) (lf 774698305040252944) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1728707) (lf 954857684640202796) (lf 1728707) (lf 1728707)) (node (lf 16040943791) (lf 1004400584578973734) (lf 16040943791) (lf 16040943791))) (node (node (lf 13624369291) (lf 3539327) (lf 14093533244) (lf 13624369291)) (node (lf 33538124898317) (lf 94564442800152) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135158293) (lf 9298239976024551850036) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147495) (lf 14965850172) (lf 8121147495) (lf 8121147495))) (node (node (lf 14161436819) (lf 92369916002344) (lf 134148204068932) (lf 14161436819)) (node (lf 64324987412517) (lf 774704902110019612) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733455517) (lf 117661971955796) (lf 121510733455517) (lf 121510733455517)) (node (lf 1007727) (lf 990885382684229640) (lf 1007727) (lf 1007727))) (node (node (lf 51129237069845) (lf 1597504) (lf 51129237069845) (lf 51129237069845)) (node (lf 101717107974313) (lf 6862999535715749363752) (lf 101717107974313) (lf 101717107974313)) (node (lf 7047274567) (lf 1004393985764278284) (lf 7047274567) (lf 7047274567)) (node (lf 3490079) (lf 111060607123476) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597587) (lf 3375457) (lf 765703200144965670) (lf 1597587)) (node (lf 127004935774343) (lf 102264245534736) (lf 127004935774343) (lf 127004935774343)) (node (lf 12175328519691862294538) (lf 94566053838892) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1990771) (lf 990896932791222314) (lf 1990771) (lf 1990771))) (node (node (lf 95118293049477) (lf 107212852920344) (lf 120959835799626) (lf 95118293049477)) (node (lf 61026049810471) (lf 12214255640) (lf 61026049810471) (lf 61026049810471)) (node (lf 1761367) (lf 1080963973644025910) (lf 1761367) (lf 1761367)) (node (lf 13872528070710259515448) (lf 122609103093830) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 117108525670533) (lf 963864889196724268) (lf 117108525670533) (lf 117108525670533)) (node (lf 134702591025301) (lf 819740900531290140) (lf 134702591025301) (lf 134702591025301)) (node (lf 70925010313249) (lf 16912449632) (lf 70925010313249) (lf 70925010313249)) (node (lf 1958079) (lf 101162049536008) (lf 1958079) (lf 1958079))) (node (node (lf 121506572181645) (lf 14362894422) (lf 121506572181645) (lf 121506572181645)) (node (lf 138001260109979) (lf 927833887450071080) (lf 138001260109979) (lf 138001260109979)) (node (lf 7449960523) (lf 860280997248581652) (lf 7449960523) (lf 7449960523)) (node (lf 3359023) (lf 990873288056471572) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1006706695) (lf 3195245) (lf 91266444918822) (lf 1006706695)) (node (lf 57727112241161) (lf 1134986279256850448) (lf 57727112241161) (lf 57727112241161)) (node (lf 1974479) (lf 138550143057966) (lf 1974479) (lf 1974479)) (node (lf 16846315731) (lf 1564742) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892722831) (lf 10939727896) (lf 1098976173398474802) (lf 13892722831)) (node (lf 1466419) (lf 14227767320) (lf 1466419) (lf 1466419)) (node (lf 67626072694859) (lf 138550948364346) (lf 67626072694859) (lf 67626072694859)) (node (lf 16846315707) (lf 1062972122370768988) (lf 16846315707) (lf 16846315707))) (node (node (lf 14429642899) (lf 981891933230809140) (lf 14429642899) (lf 14429642899)) (node (lf 101717107859607) (lf 116558702215196) (lf 101717107859607) (lf 101717107859607)) (node (lf 1892581) (lf 1135039055815180400) (lf 1892581) (lf 1892581)) (node (lf 3187075) (lf 76970377641996) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 131952334995552) (lf 1319055) (lf 1319055)) (node (lf 68723570860061) (lf 954855488033030184) (lf 68723570860061) (lf 68723570860061)) (node (lf 68727060930605) (lf 1098983322371915796) (lf 68727060930605) (lf 68727060930605)) (node (lf 3473723) (lf 91266444738596) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1138699) (lf 3375481) (lf 11945869362) (lf 1138699)) (node (lf 102816082665643) (lf 819747494782369816) (lf 102816082665643) (lf 102816082665643)) (node (lf 133605361361107) (lf 98962489475124) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676557187076642734132) (lf 105015306321970) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 87970662170764) (lf 13087506460) (lf 129749620391996) (lf 87970662170764)) (node (lf 102816619585683) (lf 131948912312344) (lf 102816619585683) (lf 102816619585683)) (node (lf 9224371956382669815962) (lf 1135020364117164096) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105067245805) (lf 1098959680723648520) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6107144219) (lf 107214598504502) (lf 6107144219) (lf 6107144219)) (node (lf 35737953558569) (lf 9298239962830412316700) (lf 35737953558569) (lf 35737953558569)) (node (lf 1876069) (lf 1826824) (lf 1876069) (lf 1876069)) (node (lf 3440913) (lf 76970512121868) (lf 3440913) (lf 3440913))) (node (node (lf 6509830173) (lf 1134986279256260624) (lf 6509830173) (lf 6509830173)) (node (lf 516151) (lf 819749694476828716) (lf 516151) (lf 516151)) (node (lf 1135039063399415980) (lf 12818366500) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3260741) (lf 97860561813540) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 1138821) (lf 3424599) (lf 134148203773988) (lf 1138821)) (node (lf 88255274414894044026257412) (lf 8043555114444149587984) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 11953940565910645915652) (lf 1135001672419377196) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8855513644349823500462) (lf 122606687141926) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740152582155) (lf 810737552788455440) (lf 16375513148) (lf 24740152582155)) (node (lf 59927477723173) (lf 95661806960664) (lf 59927477723173) (lf 59927477723173)) (node (lf 64327135043605) (lf 100062001102902) (lf 64327135043605) (lf 64327135043605)) (node (lf 7986667575) (lf 122610311200828) (lf 7986667575) (lf 7986667575))) (node (node (lf 46731190542357) (lf 954855485616971816) (lf 46731190542357) (lf 46731190542357)) (node (lf 64325524332597) (lf 774704905868115996) (lf 64325524332597) (lf 64325524332597)) (node (lf 121510666338460) (lf 14228062292) (lf 121510666338460) (lf 121510666338460)) (node (lf 2105591) (lf 557064) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 10939531328) (lf 51129237020685) (lf 51129237020685)) (node (lf 101717040857256) (lf 810740298346299432) (lf 101717040857256) (lf 101717040857256)) (node (lf 16577781927) (lf 860285394758287372) (lf 16577781927) (lf 16577781927)) (node (lf 3227941) (lf 129752305074196) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 11140562982) (lf 1409359877)) (node (lf 127005875298439) (lf 9664200720) (lf 127005875298439) (lf 127005875298439)) (node (lf 1053955576127045770) (lf 810743594733699118) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7852679219) (lf 1099000916034355242) (lf 7852679219) (lf 7852679219))) (node (node (lf 774704907479523466) (lf 107214597963800) (lf 14764802140) (lf 774704907479523466)) (node (lf 11142328850567594852366) (lf 102258876825624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248672278) (lf 12482773050) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2056315) (lf 129755190755398) (lf 2056315) (lf 2056315))) (node (node (lf 954848892909928580) (lf 1080958479508570156) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 134152768102548) (lf 7822257242551085383708) (lf 134152768102548) (lf 134152768102548)) (node (lf 12987084341976450695200) (lf 963883576398102606) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8658067569) (lf 115454224400392) (lf 8658067569) (lf 8658067569))) (node (node (lf 990879889489084556) (lf 1335392) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1126004372998078618) (lf 92367030321192) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16846266603) (lf 1004400583371014164) (lf 16846266603) (lf 16846266603)) (node (lf 3522863) (lf 81370840334356) (lf 3522863) (lf 3522863)))) (node (node (node (lf 2617368583) (lf 3285391) (lf 9002920926362240368678) (lf 2617368583)) (node (lf 57728185999369) (lf 837755296490422296) (lf 57728185999369) (lf 57728185999369)) (node (lf 16107815056) (lf 819754092523339828) (lf 16107815056) (lf 16107815056)) (node (lf 2007157) (lf 14966931530) (lf 2007157) (lf 2007157))) (node (node (lf 13892706439) (lf 756694358065217564) (lf 101162049568824) (lf 13892706439)) (node (lf 63225878470707) (lf 16107044888) (lf 63225878470707) (lf 63225878470707)) (node (lf 121510733439179) (lf 1135009369001033786) (lf 121510733439179) (lf 121510733439179)) (node (lf 9298289549712696230074) (lf 1099008064269221996) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 963870385950048390) (lf 1135006073083625524) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 135801968418983) (lf 131951865233436) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876131) (lf 122606687084582) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 101164465455116) (lf 3318163) (lf 3318163))) (node (node (lf 1269903) (lf 131952335061104) (lf 1269903) (lf 1269903)) (node (lf 35738221912093) (lf 783720897457799212) (lf 35738221912093) (lf 35738221912093)) (node (lf 13429788191944845590572) (lf 122606955348004) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3277117) (lf 11945787428) (lf 3277117) (lf 3277117)))) (node (node (node (lf 2885804043) (lf 3539321) (lf 11946229810) (lf 2885804043)) (node (lf 129205167038635) (lf 954855485616750616) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605092909203) (lf 116560312827956) (lf 133605092909203) (lf 133605092909203)) (node (lf 139104664461525) (lf 105015306403890) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570224147) (lf 981874339434151964) (lf 120953259130940) (lf 5570224147)) (node (lf 8929043885775664726162) (lf 1135039055815114776) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555816989) (lf 117654187327552) (lf 53332555816989) (lf 53332555816989)) (node (lf 141304224719069) (lf 97859890610184) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 12483584058) (lf 10537361555) (lf 10537361555)) (node (lf 66524279136297) (lf 6862963506918730334248) (lf 66524279136297) (lf 66524279136297)) (node (lf 7047258149) (lf 14965833736) (lf 7047258149) (lf 7047258149)) (node (lf 3178773) (lf 81368424153108) (lf 3178773) (lf 3178773))) (node (node (lf 4362346513) (lf 85771570872336) (lf 4362346513) (lf 4362346513)) (node (lf 1564847) (lf 819749696624312364) (lf 1564847) (lf 1564847)) (node (lf 7584211051) (lf 115461539381284) (lf 7584211051) (lf 7584211051)) (node (lf 3211591) (lf 97863514603556) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1138823) (lf 3359067) (lf 990902974870536228) (lf 1138823)) (node (lf 56628540203047) (lf 810727102059282448) (lf 56628540203047) (lf 56628540203047)) (node (lf 12027736546106338197510) (lf 119858310889516) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132323242088) (lf 1062972118746890278) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 9887652990688889487364) (lf 10939924496) (lf 14764703812) (lf 9887652990688889487364)) (node (lf 11611226252) (lf 819754091852234776) (lf 11611226252) (lf 11611226252)) (node (lf 134705007206611) (lf 116560447045686) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577781943) (lf 14965850180) (lf 16577781943) (lf 16577781943))) (node (node (lf 83418980840616371656237074) (lf 107213658980392) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 33538661720085) (lf 98966515908636) (lf 33538661720085) (lf 33538661720085)) (node (lf 1826911) (lf 131955757547606) (lf 1826911) (lf 1826911)) (node (lf 2056439) (lf 14764703752) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736280084) (lf 13087211584) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 33539064487979) (lf 819747499211669544) (lf 33539064487979) (lf 33539064487979)) (node (lf 66528037642281) (lf 909832137485139980) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162407) (lf 801722102230433812) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483134469) (lf 3195235) (lf 120957419880486) (lf 2483134469)) (node (lf 8486322021408760414342) (lf 116557896908816) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 61028197556295) (lf 11677466670) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332403) (lf 14966784056) (lf 8255332403) (lf 8255332403))) (node (node (lf 3154255887) (lf 1335320) (lf 16375513192) (lf 3154255887)) (node (lf 131403384971431) (lf 102262634922008) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650839) (lf 1080966172667019322) (lf 16577650839) (lf 16577650839)) (node (lf 8389615675) (lf 1004423676739420234) (lf 8389615675) (lf 8389615675))) (node (node (lf 1237015) (lf 11678277678) (lf 1237015) (lf 1237015)) (node (lf 65424633258023) (lf 9297996768450533867548) (lf 65424633258023) (lf 65424633258023)) (node (lf 942181) (lf 1135023662652194900) (lf 942181) (lf 942181)) (node (lf 8658034785) (lf 990907372917112840) (lf 8658034785) (lf 8658034785))) (node (node (lf 270359) (lf 1597560) (lf 270359) (lf 270359)) (node (lf 35738222026797) (lf 117659019165736) (lf 35738222026797) (lf 35738222026797)) (node (lf 16040943787) (lf 122605479165972) (lf 16040943787) (lf 16040943787)) (node (lf 3309875) (lf 945837292588253204) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3482023) (lf 11409080362) (lf 11208417415)) (node (lf 12349415590) (lf 981870486713761816) (lf 12349415590) (lf 12349415590)) (node (lf 63228026200147) (lf 7822257255745224917044) (lf 63228026200147) (lf 63228026200147)) (node (lf 68727597867093) (lf 14967079004) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9346855575561) (lf 878300893853155356) (lf 8117513249515194957880) (lf 9346855575561)) (node (lf 92487031301390908245950482) (lf 116554675683352) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510733373595) (lf 14362001472) (lf 121510733373595) (lf 121510733373595)) (node (lf 68727329366077) (lf 765688905285599240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31338296188937) (lf 107214598045750) (lf 31338296188937) (lf 31338296188937)) (node (lf 9076653869361651925142) (lf 927827291588378652) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1892515) (lf 122609103093823) (lf 1892515) (lf 1892515)) (node (lf 3211529) (lf 115458116829196) (lf 3211529) (lf 3211529))) (node (node (lf 1826967) (lf 702640708586242064) (lf 1826967) (lf 1826967)) (node (lf 68723570810925) (lf 810742495222071340) (lf 68723570810925) (lf 68723570810925)) (node (lf 139104127639725) (lf 105015306240036) (lf 139104127639725) (lf 139104127639725)) (node (lf 3440961) (lf 573476) (lf 3440961) (lf 3440961)))) (node (node (node (lf 5033517067) (lf 3391869) (lf 111063023042616) (lf 5033517067)) (node (lf 8633913991695816810658) (lf 1134999473395925016) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929206032956583854226) (lf 12080578612) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1135041812513980628) (lf 1004423675128807474) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10134659219) (lf 89620667629596) (lf 990902974870536260) (lf 10134659219)) (node (lf 33538930286643) (lf 6862945485923151052828) (lf 33538930286643) (lf 33538930286643)) (node (lf 68725987057749) (lf 8053850176) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975724) (lf 120952453365768) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627475) (lf 1080966176089964602) (lf 12550627475) (lf 12550627475)) (node (lf 66524816023605) (lf 8855211866882985787432) (lf 66524816023605) (lf 66524816023605)) (node (lf 7852564549) (lf 122609103093768) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 81370840072212) (lf 3375385) (lf 3375385))) (node (node (lf 10805805200) (lf 6862945479326081286160) (lf 10805805200) (lf 10805805200)) (node (lf 11806492703664705601568) (lf 102266124582956) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7449960527) (lf 6980100132) (lf 7449960527) (lf 7449960527)) (node (lf 3244363) (lf 101162049536036) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204363) (lf 3539291) (lf 1098999263142838308) (lf 1204363)) (node (lf 96218610196615) (lf 819734301314039824) (lf 96218610196615) (lf 96218610196615)) (node (lf 58829979639883) (lf 138550008840236) (lf 58829979639883) (lf 58829979639883)) (node (lf 1657395039200706664) (lf 860285396771553322) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 95118293049483) (lf 89619862126608) (lf 14093533254) (lf 95118293049483)) (node (lf 129753983303820) (lf 98962489376792) (lf 129753983303820) (lf 129753983303820)) (node (lf 14832803989) (lf 138550679928886) (lf 14832803989) (lf 14832803989)) (node (lf 66528440295481) (lf 12818645060) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 99516339626131) (lf 837764099630121004) (lf 99516339626131) (lf 99516339626131)) (node (lf 93091568025198314593222676) (lf 9297969746852769595420) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 778319) (lf 14630715482) (lf 778319) (lf 778319)) (node (lf 2023663) (lf 990889780730806280) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230797) (lf 14228414548) (lf 121506572230797) (lf 121506572230797)) (node (lf 94905178124558541550665754) (lf 7822257249148155150376) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7449976939) (lf 1098983321835044876) (lf 7449976939) (lf 7449976939)) (node (lf 3244331) (lf 8117396136133673811988) (lf 3244331) (lf 3244331)))) (node (node (node (lf 4630814725) (lf 3211625) (lf 7453286337776762372134) (lf 4630814725)) (node (lf 22542605918217) (lf 138548129792016) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714443) (lf 116559910174766) (lf 16040714443) (lf 16040714443)) (node (lf 16443662547) (lf 557119) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301985295) (lf 119859854393368) (lf 97861098766386) (lf 5301985295)) (node (lf 1071961176664260774) (lf 6442975256) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1794139) (lf 116560715481146) (lf 1794139) (lf 1794139)) (node (lf 16980599019) (lf 115461539561554) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 837768497676632116) (lf 5838675991) (lf 5838675991)) (node (lf 93696104730989123407757334) (lf 85768349941788) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 843811) (lf 119854821277786) (lf 843811) (lf 843811)) (node (lf 8657838145) (lf 666609713080860684) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 1135024766928781398) (lf 188431) (lf 188431)) (node (lf 33539064504349) (lf 11275272232) (lf 33539064504349) (lf 33539064504349)) (node (lf 9224444023324234301610) (lf 1004423673115541524) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3506487) (lf 11140382756) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541666230281) (lf 3277173) (lf 990885382684377130) (lf 22541666230281)) (node (lf 32438747504683) (lf 1134992876326060056) (lf 32438747504683) (lf 32438747504683)) (node (lf 102157552558725185994768402) (lf 12080119860) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 112434676557187077582389332) (lf 15839518828) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1224996691971784716) (lf 878304192388087836) (lf 111055641018428) (lf 1224996691971784716)) (node (lf 133602945179827) (lf 119853210615832) (lf 133602945179827) (lf 133602945179827)) (node (lf 9224371956933029675210) (lf 983104) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 114852675792889672658419772) (lf 9932275720) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10330428900450345582600) (lf 981884785264377910) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35737953558581) (lf 9298113862040845713436) (lf 35737953558581) (lf 35737953558581)) (node (lf 1990851) (lf 6375637000) (lf 1990851) (lf 1990851)) (node (lf 3178765) (lf 134149814779916) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 79169132363792) (lf 1318945) (lf 1318945)) (node (lf 95509714816837451367415836) (lf 8043591158634331406380) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 139104127590573) (lf 12818284580) (lf 139104127590573) (lf 139104127590573)) (node (lf 3547567) (lf 852004) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13624254603) (lf 3359103) (lf 129754720993336) (lf 13624254603)) (node (lf 1417261) (lf 94562295316504) (lf 1417261) (lf 1417261)) (node (lf 64327672045651) (lf 9298113875234985246772) (lf 64327672045651) (lf 64327672045651)) (node (lf 9298262528114529304756) (lf 1098983324385181746) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 12013723795) (lf 774711505823563816) (lf 1098993765584617540) (lf 12013723795)) (node (lf 33538661834789) (lf 756690505747988508) (lf 33538661834789) (lf 33538661834789)) (node (lf 12839366271999406669852) (lf 138546787582016) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1153060609204256988) (lf 828753594659684360) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 14698373275) (lf 1135014320964337722) (lf 14698373275) (lf 14698373275)) (node (lf 35737953443865) (lf 95668786282536) (lf 35737953443865) (lf 35737953443865)) (node (lf 16376496357) (lf 134153237331976) (lf 16376496357) (lf 16376496357)) (node (lf 3490077) (lf 101165002326036) (lf 3490077) (lf 3490077))) (node (node (lf 417827) (lf 9297915697060171284496) (lf 417827) (lf 417827)) (node (lf 581699) (lf 837764096744439852) (lf 581699) (lf 581699)) (node (lf 16175194347) (lf 134155384815652) (lf 16175194347) (lf 16175194347)) (node (lf 3490127) (lf 115454224334884) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p29985 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbca8f9c0cd019200a2206c3fd081947c62aa801d046947be28c873f0a5947b67c59089031a3d627fcc17b1ff1479e1dc91e6a3d71b0428486f888eb101c23a51e9879e479e27c91e2a3cb05940cb51e1890e43ea40cc48f090e43f2406c7370a3a478422988171032220443c8827101a14b40db84ae8f031f7c3c051e383e6475a8f0c16d0d76114c26551df8d860eb2881c273075914c628c85308bff18042ff8564972b20ac434c86b10d12a9628c81e709f214b2533caa5172a29ac1b58a66972b0e0c1b88b94954b0e141b783811549241605281b091a32344484891322062412884c1e5173e2f14881c3b923ad2ffe3d887e0966b3eec881848522112aae1fe803d023246ac20644758c9611d253acaab14e92c3e5ff8b43166a0edc58751dd82e2027c0d451db8e82177437b50ed9f5243b424290e8a3b342747c88485215911d60838474a3af146439f852d22fe0fda8e4c4050b7a15925ffd1c9181a0ee45ff4baf95d22f2c02f8a44972f155400e8236875f0fac1d747a58fa21e92555caab06fe0da45cb4aab975e0db46494a75955629d41b38ac2a3ab03f423b51d38a4612f28e8c2f3005209c40bd83b0a39f14842918470a39b163c2c68728a397099c1d642d783fe0b5a8e4c3c3079e32e28e3c2931e85471624290eaa3871b0c1d751c199be2d441dc8cc4a2f31d048bc511f880e11d23adc8250eb51fde3918721223d1e9e3fb87a6a37f02dc15843b187d60ec28dec3eb0d860ec28ddc173035d46e62de808904f546de39686590dc10b0e1f782c298d715b42cd4c518c16181c2b24aa383fa01ac132479d85161e7254bc56d08190d8e1b18a971546313c1c18c5095470da41b88c6a952f0d8c5518a9706d62a628dacd1d1a5613b469151b38e5e1b82212c4010b5610948d751b18072103a8d7c1fd00ee0992207c573081d1e762b985a507fa07f4035803904ca1e7420747e9904a1fa23b9c8250ee546b61c28662a3571fac3bac7d10ee93cf679b8f3d09063cc28d4c5510aa61b3a8d3c5f507d202dc15751a58e660fd2297c5190e7614ba37fc0a5013e1bfc02a802885ab0ff42b9840a84c307f4317839705aa1e7c13051a38ae21b5c2e751a18aea16940fe806b22ba098c8cfd1330f151ec643887b0a33b30642e38d26a337041c23c433d87ce0cf23abc7570fc545f61f1917ca33300cc205519780fe10b28cac5230bd600a40b781dca3271f4c8c8c8810f4d463e414877d90f21df28c6c6bf0d7a1592059c4ef182d02be057800f016508d61008234a31701fc2175189837a037a8c3c6c10a121bea8c2c5f50c39460e03f8430a3031b1423384e2a2ff1f6c417c831105d45f60f983f8a2f701048918028a2f317fc39451778a420fac36687288367192c08382ee836306c40e181b2a2bf15148af85cea2eb0c2424780eb023545ce2b7820ca2e3162c0298418a2df02142ab85550aa209f40bb8028a2db082c8b5c06110e71e343abc8730ead144e0c18512a2d312fc3688512a2cf1b0c394516590921e3a8b1c24d0415458636a85cea2bf21144388834a2bb07e401b8291041d456e2d185caa2b307e418c8281041d455e2d2828b0b95455620585cf22a71f94424c8651091453e18c86d70cc91e768a7879c8e971d2c42f8664a2a31a640a683568feb1fd48a7c8710fc145360c78098a2971fd4438878aa293192436682f0a28f121c076811aa28b046c3b8c791109e1dc28a1c13f0d12057435591418ef620c4436513f8c060b0a09ac6c109c504c609a8011026144e603e80a88ba3101489c45cd8ba214d42e6513da24604b289dc5a30b9d44e62de8089085d44de36583aca26b1594307863d0e51448e07c80f703b91e5e89a879685830fbc1604f3f8a4a183422246ff8336068404f81dd01ee3cfa37ec6fd0e1a1bfa79fc201015600a40cd81a11e7d1e6e102832522451d4e3a9879a8fe320943f848518e16187443f87f7910221423f6c8710fe91d1e3a387ec800b001400183030fed44d6438883ca26721c43ce48078e96201a41fc587082d20162cd87498e9220fa3fbc3970c5e0b623dac74b0f691fbe3a487ee8e9f1fdc4328804884b10943a787a28ff3173c2e5872f0c390af61f782bc8e9f1d3c3fc51318e6a1a9a3d9c8710f2d1e7e3d988650f3d44be416876990ae1da22f5c147029600a22f3c5eb0a92179a896c149028a00a2895c6c102ea138a43ac7c3110221d21fbc3e307ed1a0619080fb05dd19ee340854b0cf50d861b0837706be0dcc5cb4361a256324c1b08baea2570d941bd8b9486c744ac1b1837d06ca2a921b1d12b19260d8c561512b86ee0d7c1ba8aaaa2533d2c148905ca24f3d0c7f0828b1f9144961de8cb2a24703ec32082eea24307140e681aea23f06740d181dca23b071c0e781aea1a30d041c6420b83f2082a187c2010aa60ba411c42fd861e434417e900505f243027fcc7150e1a09b41d8430f9ff20c3c17b830b1fe1445e88b830f06163f8a88dc7150e1a05cc1d742fd85fa0c4c7f351199fa60c1c83350d19ff2434285ec0fb0052157c1784ff99ff20c0c18c8fe49ff33fe417f90bca22f3f4418c9080a1a33fcc85d830721a144561ba83771191444e02a8f3f80ae0772769d1111da600b40188f3e9da7444476e80371da54446017803500763b52887c289051e3f22886c1f307e9) (ReplayFast.packedGroup 6 0x1d94426529f8d861bea94ec25f20a54a6e3488728a533191439452978bfa0aba94ac28b0c354a4e2cd92918e921e3293fc17324fd4a3e01c8098a51b16ec13e528b8d960ec2944c0b70bea1db2943c3d30e660fda131c1e325060f1c1315285816e037a941c4fb25031cc490d527f84ce497493ec719076149ee0b292798d6e0e8293bc5b304ed49d60f9873f0a6149ce399927187ee1b8c937c85f0fa949b6298921502b9211e3a48846a4d7084412a5269857a0b0c303827aa4cf0834932c7950fd5498e8978530a20744b41ac443d817e10f2422c6cd09cd1a362ed85648bf7028c04e802884c71adc0b283e509f61cc40f38519104e20a43e1877d10be0e841cf819703321b8c370910300d6169431780eb0b96211489987b1106a098c16b868d0bf620da930c041015549162fa9244a4bf031492ec26705814916922885b0c35496e0bf84e4a4b31e0443e525782da1aec1d0525582da133290ed21d243546268c48198a4a704fc0ae525182ea1392927c5f30875493635a84cca49715d4148915d249345942e75247a45e186a381c17f0d9a139230fc10f032d186630f87030c3149160f2923ea48748e4920c7db105e14c291fc73d07ed48f63b587daa477031416052398e7e0fda91bc82f0f5948d642a861ca4671b04272485b8fba216a918c7450fc148be9148530a45b1dec3ed522b8be61872914c82f10b1489e30182c0a44b183416052238bfa0ac2910c08d0b820a6a403c8070fcd487e35a84caa43b1b8c903c85f105147461238fdea3971f6c41791eea38f1fa43c347a58f4a1e228dfc751104d46963a68786a343070441d476d81be186c3b6885aa33315dc9005179817203828bacfd522e715dc7f1516189063e0a3e4c7c90e6213ec417921aa2b3180c15f51558f9620ca8a7c1070c960bc2886cf1b0ae63c3a881c6e10ae21b8a85ec20523a11bfe02086fe85770fbc15d4a9787fa4552406c6891019098618182608a5b1cdc2964a758af2453a533c57122c1221e10290bc910b0fac903488387de440a440c033152d1afe35f9178884b01dc212487f851e471a43cc3e9237d21de1f791ca90e3299c53a486b87c64692207c3fd081d219614891a090af0ff48cc483f87fe20fa418c57922b120960fc9172903b00f48ba420783f2081a1fcc3e307f10abe1f482ae84cb07f4132426383fa098a209c3ff082510661ff8418867f0f9c19f421b83f6086a10cc1fb04310ac61f482b085570fa4155433b87ce0cea19cc3e706710ace1f482b2855b0fa4156420d83f20832104c1f90411083e0fc820e85b307fc16c47df87c644321fac3e307e90fce1f183f287e30f8c1f8440b87fa102a204c3fd081111862018460882b0ffc20a441787fe105a20dc3ff08351176201845c88bf100c22f44cd8a36133221dc51f08751e163ef87848fbb1f7c3ee47cb8fbe1f2a3e0c7df0f811ebe3ef87ae8edb1f7c3b641c1906207023bfc8310efd1ffe41887fe8fa320c440e476b90621daa3bdc8310ef5002e3e8800a8f2b1f443ca47658fa21d923aec7d10eb91d36412874c8ec720943b14809904a202242ac85710a91ff642b87fc8f57215c3d547b990d61ee2407c86b101d217e43c88768f8b21e43e24837910220da3a8c8810ea1205e44088169017220440547fb91021fea3e1c8810f851eee44087ba909f213c42f4823909e208a3e7c84f0f9d208643288208ec321943b0483590e220d23a2c8710e89200e43888028e17221c385483b910a1c2a41cc8830e1520de43f870a8a8b20dc2a24835906a15123c4c83b0a891e1e41c854483831e1c0e047858f1207023c1c78503811d463c181c080171d44005474d8e9a002a3a2c74500150e7e1f2839e87430f941d044cb8a36132a256c51d095912be28e84ae89631474258443d8a3e10f2211c4010845109e200842688c7100c231521b8a3214b2294c5190a5114ae28c852aa3ef14848fb51ef83e647ba8efc3eb23bd04d62908134a393080c8e451c387d6470a8eac40723a9473e0f8852ea2fb1cfc8be51af8b5646ba8cbc405232d466e325919aa30710148c1515d8aea45728a4c2052291462e202918aa2e30ffc8b851818a42460289fc3ef227d44de1f59136a257142489542bf87de0afa162c3ef05891116292844484eb080c13a4279840609e213bc20304ed137e29084de88671014219442d880a10b2215c40508551a06102868086ab0fb41aa435987da0d621adc3ed06b511c6203847087670fac1d943ad87d60eb21d5c3eb075508de1008236846708041194239840208e213dc20304f50bae10282ea85df08141774479880e11e2239c40708e508c610082308973148c25c435387da0d4a1abc3ed06ad0bce10282f285db081417642f1840a0bc213ec20304f910be202842e886310142184477880e11da273c52109cd138e29084e289c3148427044e58a4213928dcc407239d2e5e10191b88ac7158c5cb41b3840a06ca8a8c3ed22a148667f1848f1fa9485e0ac921590561de64358778a4273f8c36a8fdc89a7134c0ee5211807a1032907c11b241b46ac206520b894219ea409c83110251ef643587bca413180c312520784ce0eaa902c05f1e15480e0b981a8a403198c8ffc40d23fb1fa443051fb8ee621828fcc5d30bb215928fbc17d02690aee39482bb03b947d610286c30d7a)) (q (ReplayFast.packedGroup 6 0xfbc118823b05ea374c01f8e218c6620926f5ce311b830fac1f683ef1aeb0bb417585531ae3006411c47ef84fa0a62168c3eb07da3a7c6fa8ecd1d9639e401f936f0c820bb41928ebf05ea37047488485051e4dea165c2cb1cb10b3603e827c85970b446e98e411cba0b2c726803f0fde08ec16687471aa71f8420547efa73a00fc6b182850b7f18cc10542d3859600fc1fe85bf03fe0fac2a287890fde1e54166823b041609fc14282d3172e358a166c3ed07de08c41198045002e15446b88d75085e10d441f42cb807e0ff42df81ff083a168c1698d5305960b343c345bf8b0e35c2169c71d07d61c9c1f683ef04fe0b4c2a885bf0472005c13a4d53807e353610786338f260b363f4840a85970fac1f682cd05963222169c3eb07de09fc14282771c350b461f583ed07de18cc11d824d046208cc6f18de71bf2011400b85510b0200cc13e8dcd05a237ac2178435107e1d1c3f0885685a316941fe81ff07d60fb403b840b0fc220d43a282d305a23222319ce4707c2354c6f18d4d1bf238843198dea9c4300cc2c3804d07fe07fc2d1840b0fc21fac3f18747106a1d749cb4633806635342c3804d07fe07fc1f0939d1b9a169471088410f0e16642cd86390c6e18cc39a86131076204c20587e10fd61d1c3ae84192646018a9ccc55104713a863c98e218fd2215a6a9c587009a0ffc39381d907c200c49d08d531d424e8c9cc87930f1a38843ad8749273a01842cc844501aa184422753a3904a3a1617f8e84a743215c9cfc03107da1fac3ca882505ea0be41c68e34a73b0fac1f7939b8b7a022413e53998b0e01340ff85a5050a082c3c587930f1a1d1c41a875b272f1d2441f84190c7218dc31980630b32166c2f993230e6a204c41d4eb98b0e0ffc75c53958f1e21242e54eb98e8e20d441f85ab0b4a10d42178eb8a7274a442cc539195a24e3e64e836906e2337a9c6c55305e54a4e2b7929310494e2e2bc830704194e26439820aa70f147c05f81c08ee300ec18881550ee14e162a89383802e08e28c1c5b123054e062ba820f22ca44ea9bfc01701554df603687930ec602629bdd2b5041d104e2c38412a6f3133c8c1537780ee16ac213537580da02629b9c7bf0ef60562330c791109e19829b8c63f0ced4dbe1f583ed26db041c32582f2a6d716c42f0535d840e4d7404b53698002000c132879f05b14d9e2fa82ad0f5f1ebc385536587d60fbc9aa51fb981a0da45f851ad87d60fbc93b47b78c5e03ac8fd82d70f6e1ec43b9885d235a04628fdc36d06de04648fd866298bb0ee462e484d909a02629b1c06b01312a5e2b98a96a6c31b4433f535f872e1694551535d8ec21e3a9adc3ed07194d66379867aa6af18fc379867e963f2c5458983bb163d4d5603e82748ee304643b88824a6a7161c9a8c04d08314d3e2c38c6aa69b03f4099534b909e1e429a4c63f23a92996532836706da2a62532ca6506d22e229a3c5f50c354d161f286b7106d4d0e3dd87d2a68300fc204926504154cfe1018201057d4cf623784b8a533192494c533b8d6e1b8a965c02923e64b2a99cc6690cde314299bc2c1058609ac1108564a66b1c3c38f8624a6671a2409f84b0a66304fc39b932f83da05643bc882b0a614cb60bf86cd09c54b7639892dca65703040618028a47b48f41fc439f82ca1adc1cf53298d2e0d6a95bc1f1256d4c9e3478143067d4c9627d8198a64704fc34484aea6431e543c4531f858e193c196531d84923f7a98dcf0b20fa09347e84617905620b443488550d561c2430b5319820200a23e0c53126221f044195317a25a00a416e8356a62b0b841d7517b80fa080c8bd531380fa02c2988c371027a1a2c19f530f9eb60a447ef519da33a348a986c49709cd48ae2cb922aa617053425c530989da297a0aec1ed02b92fb634486a6820b04f409f8bec8203041408081dca60f2b4c27d8a5282e306bc8dd817104f54c1639b926d83da49b2981c00d002e02c2980c1eb079a1ccc1ba83f4a5ff0fac0b981dca5fb05cc1d852fba3fa197a97ccfd31ea20a0c8295257876e097c92b52f780fa4bd62d98278a47307cc91c52558d764952979c17323854bc6320867ca313078c3b5877f23114bbe0b992aca5db033411482c2a4c707c493180e0a37f146409f91bf0a614bae2be8678a5d3012c10d52d18c1a4b42973c44f25cb4894068860d172e1112971c6b50dc54b8669284fb16a1452617891490c96138a96fc0fb05d54b7690d92dba40e1b8296cc7c10e154b5e23c84a4a43b1cc490e52d5a3e60b0a969c407080a1382968c0d105854b3e0b981ac90031e14400525982f20772425c70f0e22212a3e2d25903311ea63e287a8a59b084443c5139808244e2965c2690581212e10e82c303aa0d623fcc75f0ec620d442585f10ff2161441b522581a248923d1c26500961d343d152c98e921f8a963c21104b14b16903921aa5871de4960c7d707f14afe0bf83aea57b15242ac867ca4b709e413a85bd24b54aee407882aa5730fdc0cc877f0fb54ade05c80dea56b4994206476d81721db2959c71924b94ac640588270a614abe11482e700514ab613391bca32b02848ca527982ca49e2955c16f02e200a293cc3c724f14aa609e815ca54f05cc8de52a582de04840d652958bea02dc413882d23221da442a91a7252a037a951c70f0e2e1bea950c5cf109b) (ReplayFast.packedGroup 6 0x137a748c4df1cff13046844e7b8b66179273ac28d1e1939ce2d8842e9ccf16f42184e6580da025a034c40301e601a43a24e2d8a1a05d428a4e298a1a1454713c17509cd144e36885129c43161c02684169b8f16941458aa29b670d0411b4dad8b124ba26cfc5870b3536761a082ee9b3719c437b4d998d324c2a6c8c03f041d363e01b80311db53626136817b0755360e07a82ff05b23624107453780760e5c07582650f4244cc3da878b05b214dc1074c4d864a4bc2403c01f016119fe403840c842b0c9c9ad41fb9ba601c410a847b1c8200fc2bd867f189a363c6c18d911c420c14075820f0f161e4c3c787950f621dcc424811b032207ec6cd82d9092e18e46cc4c4d989a367417f83051b65367671c857b007e11ec7144c4d8af600fc6d68e67062e31343c987731b3a06446e3467f8af600fc23d867f1b3e389c7148e669c4f15ec01f847b1c4e3a4c714d2b51899389e6d48e3901d618bc2bd803f1c4e31326cfc67f0af600fc6c78d831b2238846cf80eb041e18bc713c78b0f261e443d88773109e0b6440e83c70cc9371e24e8e749b3b11ec08d80ed092639ca6cbcd7f0d4d19fe33f8dad063a39fa6c9c01f015936263d8878a9a9b079495c467f860e0c146e3433381ea18e42314215842a38e2167d3871075085e379857d0cfd08566e980710666364c6c7803f0af60bfc7108d4c83f70e5c6cb8d8901d60ff41f683ef03220f1c1dc8d9b227636743798c95187a0b3c16581fb07d60fbc10b82150f121d142ce806704f9388613f8281051e36248d68d9c8667374c0388e411c420cca712c00905b1388601f857b05ea313470fc7930fd2369e2bd803f08153136107827f05024d9470d433387d60ccc6d38dad05fe315c1cb8c4c9b4f15ec01f83eb062e315c63083b726f50cce1f683331b4e0e347324da79b5a123c73f8485091639d418b857b007e0b2c11e820d0f1e21246d382810cf61b443798e7b1b8716942e74da79cfe39cc31f8e1f1b864d947488e7b04fe16742a4867f0da2173a199c2ff06663134242848f0916370c2bd803f1b4e0a3c6a64de387762f5a6e1cea31c5a3894713857d26ad369e7678ec11c5218fc74885490cf931362bd803f1b4e4d947518e9104fe370c2ce85490ab2083c3c788492346173c9b08dc686670bfc1cb83eb07da3134165833326b638d26bfc7dd10dd35ae39c8d518d4e21bc3ee83f8809f1ce41fc400b83f601bc027800a991315242ac867696432c8464583b919111d4e3a987ea80e301c46e9486d82aa2aaa038cde300e1133600b80ac87c3004400f80aa823310348a985ca80e335ac6d480711c824dbc08c84851ca10466165803f047a0c446bf40719c8235ac7108da91b16046418e807082330fac1f68e611c6a190419182ec80e300fc9b78119041e39446a88070823309fc9b28e1b050238e2038c62d090e03b420182cb03f60f843c587930f22200c3b9884f08c2118c8a381190cc61994344813f0d6a13d40b381e10e5a1aac8a1886d00961f440e0874500e213326b5cd6b1c813a461f583ef059935ae1f683eb25be0c8417a879b26de35ac73084831ca135ae01f8d7f059608f411f8d6a9c430b2c1f583ed0482390401f8e9125be0bd47104ea98d46198a748cda91c823aa401f82cb048220949b78e911ca13aa61f583ed05ea0c7417686411cc13a8e1f583ef0b660b3274fc2910415299e2d28a669d0b13042134e81872e4da26cbcd89273a365a73cc5870b3139be1f583ef1c0539ae2ac827c9cb300cc206875700c1391e01f8d7e9c070a8414b85b304f937f6249911e8f4b16ac3d291ae9bf30dc41c18be69beb15442f44def87d60fb41f78deb84ee4e1413a42cb8596378e6f5856f0ada378a6f5ce9f0af637d2165c2cb1cb120462a885e08ffb1ff440842cb9ba60b2c1f6823b049609341c88d6a85970b2c72042d38afa19dc2ac85e08597380c6e982cb05a60b426f3c0fb05e5377e09f8bed1bb745040ac4dd7a68e1e9c43c4dcd8c2216626e0c5b12315368e2be86f30ced29965328b849af700fc6d1820c9ad301340314d5d8ab219e2169c2f51b820b4c6f18e851cd50b4e16982f51b82375c6ae935b1bb5358e31f80fd0936447a6aec2f71bbd0b4e17a8d5d05a60bfc17c935b1d010b4e6e08e7f1cf20b4c1268d6885a7358c01f82d30415358e13f91ad1c3e0a0473342d38afa1e4c3f4840d08f619f433d863f0de639cc23e8e7485970b2c1698dd31abb0bd46e083071c610b4e72082cb1aba39641698df91ac635ea6d1c78d0e924d3a6b1c03f049a4e7c20542d39cb2374c31783eb07da0fbc168823b049a08c411982d3002e15442d2827d1ac535761658d5d1bea39e401f936f0c663afc11d8da29abb35746f38e6f1d5e00fc9b786331d5208ec241820d0f261fa42074d5d9c624dbc319823b1aba37e4760803f1b47120c6bfd2b504193576319823b26de161c1fe83eb07da0fbc1688def0c5a120c6ae82390aa2154c179801f01f609f46d18dcd007a07f42d291c7081935761fe83eb07da0fbc022801700320bcc6ae8559110209f43f08dcd03fa3ae2319c3eb07da0fbc118823300324e32168c03f0c660832165c3eb07da0fbc16582d11bd60bd47188e4700320bcc2a9864104663a8c6bf8dfd047600cc750820c9c8f37ac7238e409d23121495a4e4787da))) (q (q (ReplayFast.packedGroup 6 0x212404c85130b9d108e2c4804b048e086220bc56f22c5085e2b7820a83731a2c41b418b8b6609ea0a0c49908e503c62c38de881df19042518325042d01460f9873f23960fe2004ce5b08a600246dd8db91b9236fc6db84890ad600e420687e10fda01b404681cb03a606ac02884270b52169c2a18541084611743a38401087203c40778419009a356a077c4890ad600e420687e1082203bc3a240f19b9236fc6db84890a4211442528d0881df0504244856b007210343f38823109e352429185170a4236f4203919b1b5e03c40c5868901dd062e2578815101e1e1441c818b0a4e13fa028c45d091215ac01c840d0fce213c3f087470802352429185170a4213042628dbd080e466c6d781ff0c5e06e434e86a1106a169c20f883b1026131c25684af00a2105a263c5230a4a34bc2778b5488bb161c6dc41b98c5e03be32f86d91b6902565a884ef1a49002672b84531cb64e8472283fd0ada00e400480951d6a3aec23e862d081a1f8406b883503f237b206bc5871d4d025672d856d2742394c01c847d1d0a1fd4206400980124e8472940098a82395c2298e450072396c2b6851708fa10343f087eb10061d9422e8d571d7635dc0dc84630012001c07780f324f617dc04a80d901ae39641268dec81b3200421d40958072062c06c8094837300e42b6847d081a1f843a381b91c423a9a0dcc6b91aae00e42b6847d081a1f842a183fd0a2e06e43b0845b017617dc6ab85171a4a1a7435084c7107506e62fb86b9007215b423e840d0fce213c2a084ed0cbe1a7435088371076209c26381b90a61131e3ff843a88bb395c2298e450072396c2b6847d081a1f8440185410a7201b4260845d08c6001c3698dff1b021f8c3a487eb0f2a1d7401c856d049a26744128599098e018c39a837d1bbd1b4e2a08e571c8a11f401c8e5b0ada10343f08803098211743f187490fce213c29c86d30eb2197c36c8d6d133b15b4126859a8eb31a8c2908d1b26622b2a369ce571c8a11f42a080391cb615b420687e11006130422e8463028201b43f187490fce213c3f587650a721d64900865f0b361b4c2908d3f15c613ec1bc926d00be02523acce5b0d421a8c34e8541275637646a58ddd1ac20c843ac823b048e0e3c1a08dca8ff3161c74b47598b4e145c2d4883b102620bc260806d0a42149422e8463000e050407984b1098e14c405e8d30898f062c06c87590129115e07d82f088ab161c75644539cb64eb45ac8e991d223a7401c8e5b0ada459c75e806d0802148c290852508a6341c6848d01133a103422d87e10e8a10447564453a76600e472d856d22ce3af403687250e26148c22a8ec71a32131c22984571a2a268c3fc86251a2d1fe62d18d590802145c29286110e7614a42278827105a035442a87f91cc934662d1856d084e1fb46a94455a2ce3af49d993b50c9e02342e093b71a3211546f94d198a46072c0e984c708a6345468c87310dba21ec4178aa5035e2d2222ad3b3011a148c2908d131a4211540e581d30a4206bc7478b4b078e0f646c18c71064a39da9dbc5dd03b6072c29280e7089d4ed62918521182e114c60a53b39be60a347474e919d3201b48b3871b276a15b401c8e912766102c3f58765276202646f8828d1d154ec629084f327614ece04693b29d2311f474853b5a2ce023438d81cb03a6148474d84c11d22346c27c81af16953ade914861a9d33459c0468eb51d6e3a6423e93b38396074c2908d091a1613bc0d78b4696b3459c04681cb03a614846df8dbb035636f426093b316b211f46db53b39b7636fc8b38dbd09821c6c7488521276313e468d53af8ade00dc10753ad894236aa9d5c4c106654ea632080fb064a0bc29d3c3410f354e962bd8d90a4f714842928d02903f148437985108eb31d64030481b83da1cdc90d87cb972a1aaa31bc521228e199421bc183086d002e31787750aee0ff4184881d01d6199433181e102ce18dc16c82d709ea132c1e3813d1036207c3de87cb0f0a4c44005927a9a73148c28b85210a4a34e46988143264602ec3c1c80f0f054e8e24f91d2a2870e148a153a1892a11ca9cfc04b0e891d2e3a587e69beb151c6fa539798e62c5c2778c70a70f1bcc24e9386a283072c0e985212281299e1458a66a71b148c2908525085a10ac00f855908f14e1e290850ca70b148429280890b7a10ca9b7c64105e110de3688510817b12ac2548439086e468205dc0bb017a1d129b4d26f0dbd4d8629185211ddd4d5e2778aca95cb04a40d64adf844a159252bca5726ae2b7c27d8ae4a6af13bc27a8aeaa69f02fc94b53478a46148468984ed1a314c2677784a4a5d34ad490d47618a4634523acc7610eb148d691a83f8a5731cec8e792b5a452187291ad2350fb149c693786e08edb1fac3ae876d1ad146e61a0838888e7148c2908472a2cf18fc8dc51418352143a239c0fd08e53bbe203919a8edb1f8c3a487eb0eba1f843a385871c4201342cc80610be607a43b64ee18a42149476ec5b108551b9639886e49d9f1b340bf83b09d9b0f4c1e38aae9d971ccc35a92708233168c2b981188c6f18dc35b82d89d8308041294ebf8a3213dc32b852d172a1a9a52bca572612296275cc74122cd3abe96485989bfb04046fe430f86820c3c1774e8580da3a12751cea3060e0c2476e4ea39dc20c747774e9188a213a47484e938d82) (ReplayFast.packedGroup 6 0x208c3f587950eea023402485210b36166439a845d230615f422d80f10c8219e436886f3030e0c5c3b68d6c88bb392c024856d007a1ae420687e30e92166c2cc87350eda35f20c3cded1be6061c260850088b703b408d820d0306207c0c34455894212f20c4c4ff05ea019c2b686b9007a03b420687eb0eea046c0c18e5f103e395c0c88e3c80cf019c2638dab01da0622219c3051c6506262638dab007a15b435c840d0fd61e543ba8523031203c408d84bd093a061c6c8828f1c790626005834106460e320c3cdf303223782078c0f11bb20c5c73440f1860a0c046f0406780ce38dc1258dd480cf15b435c84c71b5600f420687eb0f2a375410683111c6d002e0058dab2742384c03384c71c32120c7064067801636ac0048d871b964e84709856f03f2392c1ff80490312386431680671c1a061c20687e12746200c41a8e150b3a03c42198e171c22116c9d58e0680cf062470c800b1b56372c033856f1c96382412586a31af638320c4c00b09fd019e26387611c31002e8e986b91c1a061c2b6840d0fce213c3f587750016384c0338e15093a38640c4831b1c150626316863680cf1ae47258e0d030e15b420687eb0eca1f8440187ed0016384c0c48d4f0a42149403a8e11270a10b477091971c02019c70b8d870516453203ac5170a421494260845f1a36118c68185410c6a109c5658d1f00ea07b439b80bc8017383429186b91c960ffc2b68187097a10343f3884f0fd61dd43f087b10a461484203919b1c0e07fc22881891a9e145c24884931c2a3864184862f00150626291852101da03ac7098eef1c0d061e01f8dca822b38843f88792801720749008aab0cca0b5c0c38189001613ec69c40f18b3a168c2198e1081af4e4c106406f9b9a113a024c5871ae616a42c380491d6603c418c8e868093161c3fc80331aaa1614299853b0a7a14fc28b84c708ba474c23d849d0926103422a8eab0fc203b4401846108c6130426180d7270a01240a98151096220543c280470e8a01bc71140498b0e474c2498eab093a115429d847b098e117407687f9006614cc20687e11006118c26184610fd61d743ba8d550b0a145c08a84ef0092164c574404980ca018c0f18049008e1e0c25845a98b521fe2369c24d041916a62c387710b5211ec24784851d66459c75545a98ee200f429985a90b0e16243698eb3081a1fac3ca835d0b0a14ec6b987871ce20c8c63b8593041a03c23c3c03d081a1f8440187b10a4603ac55582d702a20cfc25e87bf0926204c75584b108c11b4e3b8803d01e214cc29d86d28ee3161c299853b1b5603c49d084c7007e3aac75984830da74804206859324cd16a62c38e830a661b4c9b08d730b523aac3fc80ed090a21b22d4c5a91b551b4e07885871d06092c2d4845d1ce203ac6b987710d7311ec8e945a9898e03c42c38e830a6614ec2918eb30d4612f423d87f9007e480222dc0091cb6116c2c38d951cb6116c2c485871b5616a4190871b03a60ec496f83411c1d16a672d85890b0e16a4707445b9cb637542b78dab064203ec9b084ff00121c940ed852108b63684762804123063aec35c8e19048204b409981a708f63b2426086d3052a0b0c97b46d39d2a4d84762840303f21c6c0e98e2f076216ac14082f10c4e20d43c3878b1012082c00184628d730c8438d81d3068216a41d892de88b7116c6d5832106824b7c004871b03a60ec46c685a9852a1ae497b45438f661d5222dce5b1baa15bc6d5832101f613fc38d871303a616a422d8041025a069c37c86d304fe0a5404f85430762221c96f82f1008a0cc42ac854b0bc218442cc883d10861ecc3ca821b04121d8618c8e0a8da736ac22d84ff0da603ec38d871303a6010409681a707621be417887598ab2152c2f446d380124bdc6c646b980fa010419080fb040a0d04340855f0052087c1c4465f80fa09e22d4c72503b60b0a2d3c24d1acd150e1208e048a4f1d743f9451388fa39fa27fcdab098f12848e942ed86820bb2219c5210a4a01fc21944c5834e148424f850e88b700246c6443986ea10460ac922d07e905068cb8e4e81df124c8b3400980123b846d5814101de002472d93851b9e10e46f98de50b4a0a2c035856907fa00e42088dff274237c423e91b10f3a1f843f587e5072a200c3b28849275202642e78dd909ea0cca21cd3851b9e379401c8569093e102c2d2828b00d600e421c4453a59231aa208c3fd0912299c8a991b0828337ec077c0091cb603bc22984111b8a116c0a0938d1d85116e2c38eb0828313149c281410ade07e4290852508b6167421544c5a70a050401b878b082e35f2239c01f0259116e2019133106a2a8c31c862d072a39f49d48ed088b30d04118441188a616940358009270a03bc0a080371cb615bc0fc808d05364e347298e4b0b0e100c29185210a4a305c6088c1508b6104422c91a488a700249c28e1c82830a441418e2a81df3b84004c0091b56375407780371cb615bc0fc8e4f1cbe0a440a084c51c7905062d1806d0282114c23d84a308e5131601b856f1d3e457411d824b04820bd417f8e371c0a46e471940ef806e396c2b78e4508161fac3ca8e3d051a13149d78e6305fe03bc71944c5851a0c649d744ad81f604b221cc5210fd61f943b2843888e710043c587930fd2103474d8ea50ff218b441a44538a421e4c3c787630873)) (q (ReplayFast.packedGroup 6 0x197463b4ebd87a20e0c4354ebba58a4cea756c86910be3ab26ddc3831b753ab632c8eac9d7312442734eb59d6a0e0c1bb8a789d6b29fc1be8bd6801703b40054eb387a62c2a758c50924a1376e6ed86a69d5f1cdc29847778eee0562755d2170a55384616d91509c0f05341ad4dcd89ce124428a4143828612ba5aecdcd24d118d65ae863516392d76086810f18f918d60888b5c8a4f18d47088eab2045018602693530a4e01820ddc1bb1c0d3ab636f87050d4d3aae184831d1fdd3aa61f3868f25b24c9a753c2db0659373e0bb8dcf075d3a8e27d83d31b793a8628586f89d3f0e1c1974e9d843a3a661c382529d2f0b6c8e14e9185b6470c747c1cd06b53a1e09e833c9d0b139426f8179223d3a0e27486f89cff33ec5608cf51cfb1cdc3e0c1ed0f8139de39d85309ce304f40ac4e698e7614a2708c6351eed18de31b8e109ccb052c11c4e638b0e4a4a72fd123029d38f634583710d5538de33a857e9c67040c0ee4e2f82fe05dc23b4e2b8062105c026916a9c471d6c0304e1d829a0d6270cc7190e221bea2dfc03f0b7d366e0f283d310d51f160b387c525c506ee7518ee7060a3c820dbd14b084d057e38c87111b35056e0af81b702b5065e0dd81969c2f0c7424784609c2b0e145604e1380ae08da708d0151ee20c247f54e0f80fe02b2706cd0d0b8e3442705c5c719c1377602b8ddc9c13171c5e04dcd819237323cbc7970b31381e7518efa9bab1ce40f58dd49c0b1a2c6834e0183da1a2c09e87370a6220ac6fec7790f7a21a419e815906121a9a6fdc75500c10c7e088865b063d37ce28586f49bdb1cdc0f685309bd30dd45b84de3a2a6103a3f8c7990fe245c26eec347046d375e0268e589bab4c449a183f494f70dac53d4dbb83d636ea6e7c0ff03b9373603e82bc9b9707cc6dd4dc581f60bba6d6cdad1b7f07540734dbda3de45fc3ef4dbb8e7e49043ef4db98c1a113a054c01f015136be0a98bdc8b3704f42cd443f887e17426d6c5490a8e1c9c6c080e70b4e03143074da1864206a26cac17f09cd1d5e3ab88569b232e542984d8f82e60eba607c0c50579300615b860e8a87150c60783cd076a3002607cbf50782303a5bdcb7116f60eec5b74d8d80fa02b26c3cc1f17ee0eec6014d838892183a6c0c1c3039e039a6bec0ff05dd35ee1d892fd02f602c22a1cbe31bc62f52211c0330096108c2a180609aef07d40d44d739d5e102a6abc5490a8e355a6b6c0c51acb07d40734d5981d6061a6abc2b7046a355600b82789aa7021413c4d4f856e09da6a5c54b0a8e0d046d9801905e51bfe10086fe9a9318e46c140ef81de37f229bc3010a6d1e9620087a48f6f0c543db4d3fa67e4b2a69ccc51266d34c60f691be9a3308149574d178ad63aa23b2c1ef0ec9341e3968ebe9a0715cc7504d018bea375a635c56d1af5305e98790b4982b079c9924b598e7a49122c2c1e70b0911862bd84608da715bc3694b55806e3a7a571c56d24212aae1f58eb8954700e42064a678ae644ea4d1c28926bd26760f79284933307c48eb452d8a3214b23c1c1490f05164e34c8592882f00c420b497d848e36b247dc03f1b1d22f6348933c873f0f1c1cf48bb83ca4a1a443c1e72505220e365888291030ff444047df8e7e1f7a436c29525ed20ee24d934890731484895481f903e20e44be83b911f520e61dd83d311b9207e4b68999078e2382404c56d10ad20062bd848b08c11fe693482748feb1904191867c88cb141c232433d8d160cf23f9c2671d9d1e7603e807905811196232878782ea138a3c1c22306b11dc698d824f26391d961f8919310f11d860fa80c303b91ae62c482188c6f18dc18383051f6518de7cb831d218d18d631a90c9063a3e6231ac307060a3ef22d4c2cb047e35922d3c525018e07722cdc1eb02b1164e249930a8b0b13bc90d453f917622f42b2453d83ca07bc0f589d68a6714cc29e8c61021a2af229ec113021e2a62299ca51162a044459e4501876a0ee458d44ff8b7a02242848430899318142b244c38c8219da254c08709ae10c2230c03f26f5117e03e827a88bb148492c445b83ce065a219c36b06d22ba220cc73717d90b5e41987dd22f9061e31782d682a71cdc0f692b1264503c6291852109de344a047c523169101d62768ad280cf0a54056403586460bba005c03b228a0832004ce450ada019c03a800b011e092c6f08d85001200d40c686b901da0c34907408f801601d403384ff0ada1ae401e80ed081a1fac3ba8795030e37846c2830d0831002e03a8e37098e36ac07686b9011e08ec033800b01e20c8c8dc40f1807a15b420687eb0eea03c42198d8d083238f2078cd851bc203c420c408f82a600fc2b684c71b561ae420687eb0f2a083418b8d6d02a600fc2b68e4b098e36ac35c840d0fd61e5410587e100ea03b40fc806707fe013472c8745011e36320a9c06702a6361220cc18d0235054e72580490ada002401a86b9081a1f8c3a4859b0b321cd43f5875d0fc2200c3a3807501da193c28b8d4b1ac201347108d69083239642f9815102a612a45f680b910ce21bc3c28837099218d423141899016219a0c3c3110419019e033807581de394a033c4ff00ce397c01e8e4b0ada1ae420687e110061fb4076818700ea4e1c6f940758a42460c6f68d4b00e9061e03381890b4e00f4725856d0d7210343f187490fce) (ReplayFast.packedGroup 6 0x21664578383116916162e0825b06ba161219dc68b0675214e76284bc8b0b17b42c288f91192272c4e8899703c21cfc9234585880e1c6438885ed10a613a437c84df0c9e19cc2c2898d132213bc471458594b21614552896087e34b142d686030e22170438c85e50ce23a7412d825506ba084474185ed10a60fc467b8cfb262e35421f8c5ed0e3e0fc402887d91a822154a0a4853994e39fc39a861b10a621643de882f0a522afc9888c8e9cff39fc6484ca794b21ce402883f90fae1f643de8855282a2b9c9888ca6a82b1cf430d5413893e0cba962c62125893a8638c87111d4145868b08f88a82339a499ed2290c313b16762850ea48349048be52c58b5a4cf46c1524381f604ba8dbc2e31855354639d924699433adc2954bfd83e61cfc9214b25879e0ee45fe45858e720fe43eb87db10d220bc35391ef0d161612552c7390d1610cc6a84585964a16145528ca0964b2c8c2758b2495bf0e1c1aa814d1c3a3e5c56f4c2ba3be46dc8e14b29870e4b121f8ca5907e20d7459492c5161e48e491f8d4096532ca46549239079e37e454543f187e20fe439e8b65079e30aa52cd31703d6079452c540fa81e0eec1e98b30a81f333c1dc8b62a81b099c17191dea817023414b4b2996520da452e540984ce0a62172c7190e3e00a49f4866b05ca0cb407e864ca4f31c6438886f702be19ac6285155910e455493c54078fba1f7a654c4331951259e4b388c8a80b4cdc9f7540388ce1452713ce270a19364639b8d91083128d64f58a34a79f1c9c39285b704fa4f3c04081dca803141437a53ff8cae13dc96e53fd84060a5a10dd14f1b31014e029821aa7f705443a853eb879a4faa9fcd3cf035d289609481b093db152c9f7461f89fa187a4f5c9eb13da0f1c51253f78cd60cb25a2c3bf07822d129edc73927b5312605c80b718914fd603e8298a7e7096c1a3825493d70eec1e989eaa7e335fc5f653ef8b5a1782757c1f11d5d30f661e8c2f078230d27cecf9d21760c147f9446f88d611bc25e53ed84ba0a629f5c3c1196d4fa62d693e78bbe159236ec85f0db91f0639b926b0f814d2638c93490bba057c2ff47cb8e6e1f2a9f2c3e123354f8e0838476a26b1c9c38c87250e221c7c14c86f7040619ac26485b722694e269c48062a7c3004c01080aaa6ff00349bf53df835e127c0d453dd823e06a2269c4b509a53b1638c871f1d890ace05f82b2915f22d41b588aea7b71cb467c4967932e0da44b353d9932a0da44b24ebb89f63aea9ebc2db1b1136860b98da1075d4f562be85e0a7a738cc19653d18cd60b7c1954e338e4e1c9407f8e32a79f02149d653cd8aae157430753cb8e720fd26e7c7270e321c9414c8dcf27594f2659f8cb5078e33e29e3c4ef19b14f0e9e18b53278b0eec59653c39d460ee466353c1a5c234b29dfc0fd025d4ef609e8338a2c71c9c38c87250e22095414c820122c54eee1a08254a7731ecc4be4b1d963a31a465b83bf16814ede39b873919e94ed60618058a2db00c48b653b380ae4b8a98bc1f303ce07b452847838f064c5a9d6c5b704f94e868688254a72707d405280e69b7f07146df538d8186052402c53378a8e4cda9c3c01b002e0034111912d00b14dee24b8476a6bf33f45a083c7196d4d2633591da966f0ed41e583cd166d4d0e55f81e1167d104609f8410a67b163412a53378a92183a992c7331a894c7627a8d1aa6331c9c392871f00b212e42039318963b4c7458e83b918b54c761e583b5166546c62aa91b0a5c71c9c38c87250e224b8a2dac5b5085d4c3e03d807903b93e6603d8f98a61716dc13c52f7810a0772971d1cd04714b660cd80b0a59729640898a9ea58b0b6c8e181cd06ad4afe33986f8a563007c09752af826e0d6a943c4ed18e13b2632c87371d914a0e0f88e04a4f716dc13b526790261f6a92cc5c718f137f632b8dda9b1f0b8c6c74957827a1a2c6fe48b5916a0dc44ab47cb9d5e1a243e5486789d212923ddc33d0f7e1eec417877b10ce14b40ac848d0d4d491625e922d829a3664303860b0e3e101c7f78c5104020d6a90bc46d0c9948460f88530a4033b3c28751fb8aa615643074197821a0f2c0f0819707e9475e08781eb07a613f443581978fae1f6c3bc877f032d376e09e868b1bb5472e1ba8c769d4319cc7504bd58e321c4437c4b0585c64afa581cb0516060ee45ea4b0587960ed458251a582e646928dfc67905f9354e1d68d53075d46de0bd82789b2f0e0c98086591b2d3ece39b8fb2a363156c30751a58e324bf45ca81a8a3370104096519382e6459e16d83aea29719cc8a54355840208141aa4b958b6e197a354cb950d51452e38c87112295065e0cb81589d933b2490d5163a39a16dc2b2514d806245ac20b514b8dee45162d685e489931824264513b85c60eba895c72d0cae1a9a864c015004602c2208c1eb0821431e3278bec923b246c48e8c50882304341e58410a047010409750158e321c4437b4df99bf247ea7f7c205080e192c2b24fb3a58e1f02455c8a911561592499c931126615927ccc19f01613e5e16f83569eef07b4087921715493dc632584a48e03080c1008c0e8d5b18fc33e46a98d5a1c043544f218d121aaa770c0d303b93b4639b86590a523b26415882910d2217c3538705236d3b1e04082788cb734b432d8c789d8b139c0e684b89d8707b409e8eaa9d7f)))) (q (q (q (ReplayFast.packedGroup 6 0x1bec05180a5013a31443e3827d0b6a038c0728dcf1cfe143c88f8d948ac71a7c26983f102be163414c82b723e244d2269c15f05ca1a7c0518673013a0a542698c0f1512112407180e51d8a12f2269c3f10ce619ac100858d27d22644922856285cb1a7c17284d2932316b46c144d38e321c4437b8295181e2a2426987190e221be404e80a307e2127c197832d0722081416e912d0bf64cac02c44d38e321c4437b8295181e2a2405280a309a6259e19792430655134e052809d01460fc438f8ed7072244b482b82dd271a17ea172c69f0e321c4437b858d0b5a1be405283f10892183c172856309a6127c48bc32f0e4b0d0419644d381c6134a172c7190e221bdc2d680e501c611242c682010df2029404e80a30e4a1c7c9f482e5281a006402b82bb0302141426946a39e223c3c78c8f0b0d46092c63549018af242e2380d039234a3c6211ec701047a3be477482451de108f6480824b047a3c0a480ceff1e4d1c0611f824f048609247e3423f847e3f041238ff6847f093411f90408d3f45d4916924924ae259c0fa809b0892038c34f83f105ea035438c870124d249e48c992f30646331448090391dfa08f47764901922e24041b5890892cf0fc48ba9249245a495c27486732192263493c8b951552259c5798f0120722c3c4c885971e312bce8848b7115e62dd48f38b6ea04315cc2b69020a20b15bc2ba857b2209495e1f887270e4a163492b81f5034e067c07181dd1bba384c1a68328a4af0804864930324f2491a924d1751c31491e2c68234a45b40548bac15f22893bfe1208efea0d712549df4ee7a2ea3b962bc857b2139057e83585df02bd3b8e9168ee31dca120c773522da45a123c2428f38a45b3ccc2438f2ea3a3121480d510995fa44245d44ddb847e376a8dbc62f0cc946c625c84bca21f010424c93bea0d719c42a483f10e321c448d880c501ca41ac37c910f034e117c19791930721429681c8f19234a3bb281cd03923a23efa81cc24d047e40e2211cca91f7e3f7c2118fd4a0d70fc433891b1018a1c6438891b7097a48b424f86f8830f3c641258eec800f0834654878b000e01343d890a5030e41aa916c671065e0cb41c8834105b62d726ebcfd71bae3f528dbc6712362152430680c50e321c4425d84d30df13e1e8db91d88a273e1c7c58f830a263e228dbc487091e42528d8c449266d201e0088806a34b09341208efc9323264466e4aff95fe01445d2516b8c5a1992780d0471e5a3bcc1208f00a08f411c80182471f85411e11f824d208d458e8038f6f090e403a662d07f205a3c2c7e8823f1989452e82d908b05023f7a887c7190e2219c437c854f0a9a152c3938725254e028404d81a7033e0cb40ee80ff225a0bca82bc32b20670d6c1c84ed7804a0814097832c9d8b303c9e68e7e974319c45d04ea18e321c4437b815f174319ac2ff4aff97562bfc1dc8ba09d071cec9744e7f8bd64c626fcced7050a3b526edc04b195134ce2db8277236e1592662c04b1989333615b930a998b15d4654c03122d60832653c01908ed24767eb8f55123a415a625c04d009640ca612c3230ded2c363c9878f0fd221246d385cf050a4152499c291249124b632593e2923b01ac141935c8f5315d410640658062019204bc5a5051601ac95080968c0f00cc40492650da50fc6226871107e21c643d486070542057c37b86fb014a19cc58646078f521c041f88c251d4240540af84bd0cd648b4628860b0c0e095415b8aa9123a24cc49687c111552aa65708aa8984b1ea41f88e1910a62c968a58b0d818a1c0430686070e3e12f428784d31b7e12e4203846d18a1214e338857e89a7143c25e87270e4a03948c584d310a52b86887905d05023f8252cca59194d2aa6829908d050a3f4a548c38315991f1e38c87110dee057c54847a987e21f1c0fa84490d3e0294150469f8e221c6437d84e9230e40542f68ca90d3e1ea23e3c7c704b529f66fc8a7e8f8f0fc422491fb23624cdc8b183f11c3213a41c387110e321bdc327867304aa143c9718a7d01864c0c07381df0f8e2c945864a918cd61322544c44923612a1639d92b494fb1c643888aa90ded29ee2778d0892cf1c643888ecf0dee1bec339850e92c337e453d8a8a8f8f337c66a8b39157233746458735021e07843d5c3711bb51ea666f8cdd0e6a336c29488272322300c61b8cd312c232ba34fc69f1a4a478c60e83b719891a7e1f187390f521eac28c91e323de0144413882d0706215430e869f106e1f1c1db8ab08f8f2a1435d8a7c8f57306468d8cc11a0a310c92b825f0f8e1eac9a747a98f5247bc028882707061f0c5448ab51522495c57047a99a7a33346128c4b12ce1ea492b4ca9a34a0c949794ca7a62e4d0a594c3b9079e2fda592c8af00a22a9464d4b0d961e478c6924aa98e3e3b3c594817f23864c2c191801725c6095a4cbc3c3195d26465928b0d076e2cca4c6c013004202c24b3cc4b199a34cc612896184be4d3a471c1f3118307ac4604433886632a41c18aa890b321644b345859f6a120c7d643f18b5a4b1430180c50e021c6438883f103ea039c9c980a1013617942a686710df209540d3821f27a600a21f8d2c50b0a0fc414b82b704a922d639e83f88b7f15ec2df48af86d60e0c5534585a58a1c04306860b0c0616b48c583f10146027414a8c0f0422087410f858505c9) (ReplayFast.packedGroup 6 0x364e0088d929f2b444c11c4f6f9ede0c741838f949f2f467c1074f6f9ede0c247f44f139e260afa75fc6571d7d190e32386430e513e1e34887290c8e12e27b9c47f200d3ce624190189e4f344463786591a1d3c6673985d101920b02789c0c904f521d643a83a09e2318f431d87289e0707bc39c93f107f13bfe08f812523e5197639884f70cba1adc96d85289dfb02fc91141178e7e045a77cc7db105e4842778d2c302b13bae2eb93e69daf07bc76b4ee983de017c76bd23d01c13b1639d92109d6f1c2430e4eb1870645f2755c021086106ae0d58e91811a07ea743d07b20fe1b548404e7f88fa122488542c584020b123d3c1ef07ed186e2fa861b0f4e0ac23d7c51f07d217f43d782b08ecf21a43b34c57a47a037a5fcce7f18ae2f6c1da8bf898af0f241db8c569cff301c8928c608fcb1f942814b25964a441a70fcaf3212e42cc2478f8a9c3b122c84a4df9a12e42ac2428f8a95ef071c0e780a51aee4f74092932a8b7316e4215470d8a161bf208ec7190e1a189208bc1f3248100260048e5a80070474001811683270eec57b418f831e064c7c04dcf81124e6c98a802899632cec65883c719cd2e6e57c8bb1078e2e6a5b3c3bb16cd36b6a0793c89b2b1cec3988cfc9a7b34f46a184f516c1363e7ad828320b52036275880c830f16dc0c34d838af640826abc1a7221d353e39b93da9a671cd49db4cc58d263e5a661c3711d0d2c163668b04887b17f421e46d380621b4a5aac57516a932863638d8e98d71b0475848bd8d3238720a3c147117902f628f80bc81b3147c06c4c4b87d24d9a542ca851ced3096245907a982f1bcc1974adb86fe0e0456d48d191a22de660b8b7919bd305e1c08385157117262e491530811300604a8d1e96f30dfc568428ba24e0a2c89482831eb92ca65948afa96ef337466183b9169d2ca65ce83b9174920866018b2916111f9641087e485a315ec1684b25a21612147de4b0f961e47447bc4b0f8906123c7b946678aee00f424791ff0ccd2c367c3916123b12bce5798f9109123e0a579c48d09164272003c44d000d08fe1c08ae882bf165c5a84007800e08fc0af4ab58e763adc734491d818a039a432c3b91981057e0af82a08f8f1634119472587722ad21f8c13d027e329211fc15f000e16b41f8823e89a71cec65043f1852e11240c390a4847f001c0af82a107e2001c11f84490b5a057c17a84d28ac71c9445a44d381aa1c7c6df8297030e0d642b184d2847f001c0af823f05411dc66cc84bc847f1c64388800702be0a5c2d68449030e08fc19186f909d20d74579423f82be36fc1f8871f2065061e2c68c00812f08fc78540658ade01346544007812e001c0af83f105ea035438f8dbf00ca21943e3406582be001c032809705160fc436882f5123a2a243b8818695132dc4530838316f124768288fd11e9e16949254065812e001c0af83f10e3e01944328dbf06b221c483f486584060fc42c68d57056e2a246994065812e001c0af83f105ea17b406a905d1eba3c6c7f0907f04920a0c0328b7716ea055c6a8428ba24e0a1489440978892001c70c84e906ba057c36882f501aa24744328b25182e0a2c76c8f0f221a025c782428b851640e42c6860f0b3a2c347a18b0f1fa92c3647d9105161a083a592c7190e222c9260bc35d000e38642748af290cb0fc443282b7214a216a432c2a3000e057c36882f510ca2bca04bc039012d219614588651f923d0c7768fd50b4a2c3e0168a9690cb2c3c76c88651e092c3e1268f5b10ca416a145cc17224e09341454af387e2216a48ec0071c321c64388891d161e2bcc592c5b724f630946154b0f800e2bfe4c890b495e7001c70c84e906ba057c1f88f5d04c23f84141905c93233c6c1268fe0923b001c42980c502be039c0fa8b2485170a2c6fc485b974a01445dd428b85160a44775482583da3aaa3d2d23f0e4b216ca0a4701a3ee39ca003c449000d1a8e244847d1e71108e0a684bc84c32dc40288b74800f451499b82a30ce2159c2d6815f07e20bd406a87190e221c7c6c08dbf1b5a07d400382610ee20cbc37c832b09d2127c07d84bd025e129c007802b08460adc13d8e9109a5108e17a83b115e6452c030891c84c33c743518eec800f451433885670b5a0bd438c87110e3e0d741c8833108460c8437c91c306b613a424f8d4f097a143c25c84cf277e00ac13080071db23c747768f111e1a3c247828f1303f2161c14683970c5e1e92003c701000d098685b908b229641bc82d90a90b560982380c24d1e863f4c7e78fe31f923f5c7ec81ff072e18bc14385870f49001e0038aff1fa5108e1c891450ce2159c17a8ed30e4a11ec2118ed91dda3c3c78c840d0fd61e549d7882505062644380442385ea0cb41a084228e4b451433882f5097a129c3928ed91e3a3bb47878f191dbe3c442478ae30fc21fac3a3879522e24ebc77e82831323355c7824725a28a159c17a8725084740e462584228e4b0e448a286710e4921ce244846080cb00c40328873040d244e114839092131c941c8415f889a057a468ca6d177e0e0c5d247c7998a0d64438469f80ee48c22b1c87120fa15bc7e844d3872221c4785902d1bb63f42172ce1f2749057e2b187110d3e1c6426986fb09d20fc40af82e50ce619ac05287c71512502485288d1122607cc48447c7853216dc10187110e32)) (q (ReplayFast.packedGroup 6 0x17f416740bd817a193c24e936711fa0374492875723de261a3abd3670e6220a4419885f0fba1d5c0f6898707a23af43cf89c28eaf4d9c45f86b511d61b8206ec027003a008c00a88b70e6207b490d88330fba20b43b4882910be20ac434810b03620234482936701ba06b43ab81c7130e270c451879f133a0eec49e927f12f51d5e0f681b1011a24149ca8731080e06b40e3898707064f2c6c886a707761a0c25c8973113a49fc4ce893a81bb1cc40f6921b105a1da4413810b03620234482851902c205cc4b8889907ca1d5c9fd80dc817b11ec24e80bd025223c47d3936711f91b7636e88289b630e0c4c348f1a6ce0bd447588f111fb13b44d548f19f5a11847ba48eb87a2261a05ec4a10179229e89492dd03da229a05ec731080a101c47e8fa31f4236c47d28fa709f623c445392d309be07b40b081cd039e1c5c35787190972111447680bd11d523f69ff88fd1f154ffe2028407108a4ffc46f83d3130d50367e885bf20e503d631c80f48eaf02e405b8756a7ff0eec4c3479f8d6a1ccc370467f83a61ca216cc03f0af619fc9d540f581ea0e5c16c879f235d4fd63a58408a7e305cc1d5532186164e9262ec1f90aea168c990820e966f317459b53eb800e48ea9f4cfc70fc14ebe2bd820a927317d42f9875792724ebc4cd40638eae018a9bbc4c126ed014e2c580528def1c5c37b49bf92d636644df50c9880a101c86453e783e2037a9e9c08d01bd23f647893d311f94f8e1a482369d931cdc29449d183da3b224e4c9c913961cec4e849c98e6a1cdc4e453d3a7a627329edc8db1b3223b29e9c4ef13894f3683690b3060e3f729e4c405080e3a4a4e0c5f31aa123c647884f509f62702478c8f509da23c2070c1f101c24ede3b4882d1d894ebe306840501a211129cac1cd038a06b29b3c17525a53cfe0688f3ea2c315dc8b0535fa6de453c0818134a6bb05bc08f81ac83131a241c1932303121a9a98bd317177531761e98b1e966f2c7c59b8c5ca68713f45a64ff1870a0e045624f7987764ffa643cc8706323e6a643cc871ef20c0c7b64c8786020c6c7f84c5b98b631a46439341877636f299ec72909b64cda99dc6f10dd61ca2964c57d25914cde3218476a63306a40b98e02a62f2bec7518bc0a62b0b6c1c9530b87764cea90ec4fb03ce487297bc4d10d9d430626d84a49edf3dbc86045ad8b5a16bc39452e9827a0dc40ae4ee1a61e3b82408c54710214b6e2bd9340a59331442b285b305812a8631a8a5b02262a82668c32707252d9e2d685b324752cce9af8b6716660f4c6684b6787722d9a2dad2d10b6a4b226aec5491ab94b262e882bea58b09ac14c52c38c7e11da805d1051b07360c806856920154ad696885d099770f6465d52b1a7d631a2954c327026148362d9920c818f031c060842ea54318bc16c529b8ada16246b95295813e415a261c57d09854a469fa82a0830b0614074811aa4f3177414c4e25872e3894132520d831609dc04082c29c8f15ec72351a5818a0b0a627c5b3052a117a1b7c36f189d3d763a092088ffb1a2409f85f3017210ec3fe84ae80074834001487f90fe3f841468f5c9c0f1a64703445388a62022860d1a5201d3ea626a85b89f270c1c18c831d1f253e6e7cd8305062e43027cdcfa905fe3e6a937c21d058543c6878848f21c5459e3669166a4d30da42b1419982ca0f1c0cc47c589ea1f1210dc21b22a149961b492a89c5709347154b1f963e2cdc5a28b2aa177268c17f91330f164572164c2c9217500260048f10a4af148c94d524984ba4882922d29905e549062a585e0a47b15f42f25231829a1a648a8835b245b08741c95223a0a241941cb9070a42307d40d64eb78e6a1f5c3ec886910aa3adc35543e787ce04f43c241678e66059c27a8d4ca3ff4b2444042438486091c355513b8d8e44ea8fec3091fc547de2b68e58a3e74cf48e751f184ea020497b4f278bea1cec95a8ec49d7f1cec94a8ec48cb73c9c75f865aa3cf24b46cc48b986420e4a45bc8b9116e00a28ecd1d923962b428ecc37707062a6a0adc15b03d64b0a218c5b10861397e72f81dca3a315742a785e894fb29f460f83bb17ed29f61e883b7198d20ee496883b065525864b08a7ca34b3dbc86283051f6138561c08e1495db2bb41bf8cfaa34715742a785e0858b080c162519f8aea4e545aa517f878e32ba8bac1eb03de278a77cc7371df13d061b382132059063e0c78f4103223d428b8cb471a2213ec685516189062a8c8fe916a9d5b1ccc1bb886b0fae3ab43ea51438c5a118a89ac56f049a105c9488d9ea25313ec0f392dca24f3b148bf88b4a24b4bcc0b991bb035a0104803460b87de182c394417d83ea02940d7417982fa05e2889c6e124de4f2a887c10d18f518f631e863f0f0d35fe0bf86cd075d1a966bf86a4a21707140d451098a9e158433b5039880a15f481c417982f200a2755ceab0ac9432636084e6908b05fc42250a98d8a1b242b2505d810e10c282bc00f256141062d785b109bd40e62d88564a06715442f240b1834e02c2810c019025d401e07d81329fef0a3c8d14fe9868e053a697c51f0a3a1464697449989324752209c51f0a3a104a7e3c74726a51056026841482d31e5420b4073a26601cc13281690e893f0623e8460884f168c21344b19cee4aec258468d8baa1a327dec1e900be450a733c0891ccd) (ReplayFast.packedGroup 6 0x18762cb861c873319cc37e4337873220da162c937058a236c2274335873a0cd419b91a091b70804101915891af1a0c1ad48cd81723b5a464c5f30ac5230e1dd891e917f22fc46983b9123d22fe1db83cf11b9156e1c085970ab522b64a0894f077624fa3d3c3bb0f4d229e1bf8ee8858b034430682c490df080c97c47c584060a6414b85c1011a1f123c0c78110dd228e35b927290eb042c1848874913b081410193f0913302949fe4889840649e2442c201205d21d61028f9b200921be0f384fb10664a021d9c17f0765219e39c8ed690b3165c3cf480d8e660fca3e4c1e10f920e7a3efd2c10d4f1a2c09e87790f7a21a40ac8cc30d4e042c98f47bb875e0eac3d5c5bb0cbd1e7e0f985f30ab51dce0d3876f80fe49823abc6210c463c423a2c57b0ada3f7a382c1c7039e06b2371c73324e20fca35cc3cd16a51ace88c908e8d6300cc54b418f831e47b21d9c20504061b341d9465589f61b8a318c631079a0f2c5af463198fe0f4c58c455f978a2bf45d48ea31791156e39e9234880f087c9da44058aee10320dcc04d23ed009e0fa93de804749740e78884803b0f4c8f14015936e00746d8801511ce008c4d081b90ab64bcc163801d136226dc20286310046157c01384070ee20bba318c1b90ab61b0c8c9895a880b07b439b868b027a1eea0dcc1b912e100560dc8971004e008c00e8015030604bc4d881ed136e1cdc2028407108a2684287810f09f23ed47d684bd090636643d5895a80c700cc031455b9362156c2038d99004612f22a2c6b30d6215122adc9b70ab618c427b8ec9105621a435c895a8c6319544db855b080e10140dc897f108a27142758ec9105621a43cf80230c621dc44b54655936e19542ad46b98d1618c489546558cae26ea1b5c68b06d61a9a318c36b130d17e638b86f88b074c2c90391ee836b06d443a41b9804626dc0dc89a11362261c2aac6b703e63de20dcc9bb0bf206e49e484e9219205844db85550b0606e46c090c88bf306e4203883911cd160e0dc84071072239c0dc93c909d226c444c8987077226622adc023134115564c3808d0e720ee46a641b9935606e44d889870046156c35d851b0e820f944db8407134220344d38d9912b61a2c1b585551b7a17741db89248ab713ac4d045558e6e47bc41388370bda18920dcc9c907ca26dc01184070aaa26844d889b3127226ac44c880d0a3213ac35d91cf0372269a2aac4491336147c4e483e5136e008c20389a1136226cc49c89ab101a13ac35d89a71cd206e66cc88270372256a296c0072349008e4db84bb004505762b68ae30b0e471a011c023134d02f628584a4804700744d8802302ba19cc09f840703da02f46d8815902161294274852d10661f748be89868a9b4854296415d928a057400e443983ea029448e415d827e0df43448023130e1ce40f5841102ba4b041be877910d2056418d86a682bb07ac39c837d080e0fd421c87d70fb6042c434882f0d4e193c25284e90a1647bc47a402382ba008c4a889d5119a0df444e855f0a9a19e420389870e7207ac2aa84a502163bc22aac1eb06fa227427489cd1b7a14b4415877910d2056418d879e8a7f41447e8828520fd0b5e0f88ebe82bb057416b9115130d0b5e0ae855f0a9a008c33c82d71192261c399858285af05742af854d004619e43968659130e0f3416b868917da365c43787dd0fbe230a16bc55f0a9a156c2aa82d7097614fa16bc3cd0cb21cb42038d9703d61a0c382911309d212940858439026e12e44d3415d804622b44c3802318ee0e0c4a582d723de13b4751894702ba235a2c1d3010fb620bc2c188f902ba272c4e184ed23dd160e0138015080e060c0cb812d10cd0fee3ee83f2859f0de41c28c76855341447e882831e9d0866062926e82d713ec8f1415d8a0e4d9a023cd811aed008e4d8801d1376011c011898681d30f1c8f240239d460e0c4db401d804e00740118015116d011e013801d0046005445b89b7008e02f63bc882b1bd9011e4dd80bd05ea101c0238d991b6203a409484a509d207b439888a281d307b4398847b07f6101c44482cf11da04fc0ae8159021600bc25284e9243620ac413880f10d21fec999932301d21a9c3558587009a03b432a91470ede1d1c40188350e8a20fc8a18421017617dc21d404790b207b4398840702d61294274921b105621a402392e912b505ae085812902b204f446d404783da1cc428c82f507f6101c3de804701d2256c09e868b198638f498881590d4e07fc075856b048e1624025810b005e451c252876f09d21ecc3d8883524361ae410c88270bf24d12074c6310ca21a9a023c7bd101e07b417a9323008e056409e8756808f07b4398851908f6101c085802f094a13a490d88271066011c074811b0ede1ec40b588a702da1d5c10cc68b19864a84353416b87f6101420388450a0e237c44488db02d64e7c9884047902e13a4017847b080a101c90f88a7108a141c46f82cf11b64d143558cc307ce4c44154858301d6011c123821902361dcc3cc48a7897626f2451d21b10661f747588986913b101c09f813d137d02f605e89ba8f3f1cdc20386a708321a2c4df40bd8c9e02f424e89870f3e239c202840707a63a8c27d88a707061abc35a84df117d1e7e202840711f20f4c27d88a70d5e1ad426f89c28eaf12ec4ae42cf880e1a2434593da81bb))) (q (q (ReplayFast.packedGroup 6 0xb2444581eb070622d43eb88690d4e224470383871136431c19542c983ca07bc1649127135d0b261ae8ec0804300841028203000a477c4c7896d112a22cc4ca825f066e0b244aa43379bda0dc4353882a8593263c16280b70a3217d41f482050402381c4c48ec5132a34c43448337104d084e0f993fd0532023446f41e5938e080412b88c503e61cfc1ae838722fa273c0b58962832b0814101906f072e416a0b3c98311ca0814101800523be059c1dc896e82cf07944ac8161110a059c0ca82130592009416282a5054e146400283e904060e6c19a927904bd0b260f981e711c1097e39f873b1325084e0ca8203058a23cc14c81b50b82263c5ac89c683cb26bc0f2816702c20e6c01241e582ce0b1410081e5054a40ba0f2c519040a08047038005058a0fa44c181f324721f5c3ed8869038204dc1a9835b06ba1c3c38b91e309d21be432789a5083226d20dac889000906560b38205040600148ef82c50402065448f88d3125605940f381b5004a40bc1ce82a7054a079448d801b1241079616282a5054e14641f483350e7e24820dac205040600148ef88bf1241006e28c82c507d20814100873f24721f6c3e981c1003620da0cac167040a080c00291df058a097c46e8195079e25b20cac98d10dd059e0b0898302ce0ee447241678406414a0b0c205040600148ef896e800b001413f820323a22aa206dc6b70e664c2c0da927280ef1f6442a87db0ed60b14101941524422672009c3b506be0b22002c2050406260c03b8935000a004c1e983ab02e6234a002c16100ee24d44c180050ac2153c2ae855701b622ac1c3891b12620d7439981eb02d621aa06dc0770ac2153c48c867901b6423a0b0c077115224d44c18205126205841c1891920e20ca419583d3221204a446940779306001403b8ec082c31584102854f05ea46fa03bc9b902c201dc44e8167079a22b20b3c0770e6605841ae8203053217044a180db02ce1adc36f83fb10f9059e44e896e81b7081488c407782c20d740b380771286080c14c82052232366c3ea885f0e66170406d86de80ef05840b388d50ac2153c33c807711ed059e1e683d311a905861ae820305324ff416283e9040a0e1c0b382130e660f4c0ca839f103e229447b88d907660eb41d5813d0d1623bc35781610a3603740f288e8873f4ff410983d3032a0eec399889d1162254c3ef8978842725a446589d303d61ce43ef41e5a7c2112c8d1416782ce25a446589d303d61ce49e5816b8d4e1f5a0b3c203053217049fe873302ce065443587d70faa079442f816b0dbd079610282030d5e1adc1d688b112a61a9c4bc416ba7fa059c0b5819583de07ac44580a5114905ae102864f065a059c0ca88d912ca195c0b5419590d61f5c3bc82050c9e0cb408581950b36231a0cac86b0fae1de4102864f065a042c32b816b0b3622920b5c129133d059e3998203053217049fe808d040a07946cd87db0faa1dfc42f80db0dbe193c196810b032a05840b283ab12dd036e10282030d5e1adc1d6896e80ef19648474025840a419a010c8e3131e07b4459401391862482002c0050026248449a88ff123e24ac39983bb0a3207cc91c87db0fa60b141f482050402080c817905320ce084c15382a50736246c9a281c100371a0c9574013800a004c4c189b9077625ba009c983137201dc16282010e66059c3ed876b12164ff404688e5014a004c44f80b703de411c06d4013858a009400d8021002607cc44b80b701b6017c45b416787ee48e44604077800a060c40f89b900ee05944b6816b12e901de0028183103e26e40b380770fb621ec45d898f0f02080c4b6898f0d6e1cc460a92210ca901de3bf80050306207c4dc8167040601dc4c7940b182901de3bf8167040a080c45d87d510be01dc4ba84fb182a116c046810b053e1704372864f065a24fc7c988751fcd01de03b84fb135d059e1028921123e24ac39988bb0d6e059427d87db0fa61f543bf87c310be116c1cf86e102160c24327832d123101de45d87d510be1ccc0b28203261648846a640059372081410183ab02e6239c1ca82c50402059c37187c50426233c47083cd11aa20c43e88f411f7e409481591af0b5601dc29b87a122663dec3da878b064e001481d47d1802a0f3416283b3042615842a7855d0402155c4758eab07660e542b08205004a0804101904d1f8a40a481f86db0dae15d42d2904b209e1f449bd904891d7460c81a4831840a080c1d58173119e0a5c4694005800a20c2467c2c5040a080c1d5817302ce1b8c47387c504260ecc1e9898b09ea0ecc1008511206d1f4631c8e811a911f164aa83d311b11b8e48383d3119d059e16281670dc6084c3e288fe82cf081410183ab02e60eb435788e70766255448d895f11b2079427a81668dc708047e18205207a080c81383ab02e60eb435783b3072a1b8c3e887c5840a080c1d581730766241c48888cf0e6607943e2416782ce488493947d1872a0ecc1028203075605cc100902702c20b1447588e111de1ccc1b383f30fb61f4c3e891911dfa23b4212924c91db13b447948eb8402080c10283ab02e60ecc4758511208923ae1d984f513511b8e49088ff1252234c1b384f503ca059c3718ecb006e0c1c2bc8f971b8d239e102820104060eb41d587171d1d237e2e0928891b71cc429842c5926e08041018c0f0589) (ReplayFast.packedGroup 6 0x1aec6e44517811e395c29187131bc20c7428b8db48e270c6418d8da50d77023c9d18e568a2f127c25e44c7803e09ea260c08f1cae12748e943f598ca319c2768c6c87430e8401e80331ab50e866db802f1add075e1428dc283a70c848dc4003807a000a0e5cbdf17c213b45f1416d8af20c1c8db40f18c5a18bc6f893611bb10256416876927cd023e047852102da0e8446f408f811e0e84078408f89d205b40eb871b0e261be432788cf0396074c1fa84a1035a023c45988c501290fd629185211a26238c63843a189d2072c0e981ad0e361c4c0eb84c70df1075e0b684e90396074c29088bf268e06b4085807503da04fc0eb81590ef220ac93a88d283af14840b68075119e237445b416d83ae230c66d88cf18e60e8466083b502da148468d84e90e361c4c2928e8b0df6130476e8e888743336c0b688cf18e6148468d81d303ae230c5a691bd07964e1447341d782da148468d84e90396074c29281af232e23a4729416d99b64d844728cc1119e31cc2918d1507c6075c1da8d250d121ce40b687d307ea076e0f58acc82db148468d816d0d76149468281db0a2e1f0c41b83a10be617f412e8d23244e310a0ebc1d70e420d741ab8432919f233c27481cb03a6235457288c2919f233c07848e98982393a473ce8909823a2a472c71b03a60eba471c64f118a347a470d3c71671237e9ab8a5291bb0dd446948d9a3b2337c55c837d18bd233e27481cb03a6233c0d648d7947e13b451c48d58e361c4c95f48d399b213b467044f19196346c69384f11a15233e09491d29197232c27b84eb1a41232e68884ed1a11231e09f932e80eb01d456548c583da0df46c848c38a42230645f8d271a3613d45a648bf91762d4c2768b4a917713bc27d8d20916f148444dc89b18f105062908525028122ce290939681e3148407888b1916213e453d48b1969613ac5a348ad8ab2152c2f248ab809a392a266c00d099922a6316862f1d364d8473640f1969a4ec4685408f81e2023a452c0b9252d228626a90c090bb49ac010468f9d9a293c1dd8a508cab1cbc1ed85c70ca9050e34781428f6318bc2b886d70b4a199442e91330f62389244fc57709121b543a5840e913b3b3c179489ba50e31ca3afc75f26c52266703838c912f3e447be83071ed5225609e813f0fe106ae0e881c90355224e0bf9166912302242de8278911f05cc908488d876e2ff2445c0cf0051222698180e6910b029c04f855c90fb18fc43dce2f2385019e03e806690eb15e4189824b1a2e4d2c104486f81da118a42cc7d107520602418c38722790ace2fe82b2903f01ec96c47f18fe2014a00ac0151b9d203600a92c88fbf005477547d5802a4b523e8c015215105e600a81788f8b00548ca47b5802a4aaa3d3c01515ed1e0e00a8efe8f030054881468d802a1a323bfc01517411d9600a8ea08dff005456f46e5802a4d22371c015270d1b8600a87828993005426446df802a4ce2341c0151a7d19fe00a932a8cf3005469c461f802a45ea2ffc01518a117ee00a8d188bd700542fd45ab802a47e22d4c0150bfd166e00a90bc8b07005437f4565802a46322b0c0152259157600a85ea805300540144557802a15922a7c6d50b9914de8fe8fce8a3717f43b245198b2e3ada22dce070721112e0e8867e88331ccc2c142a783ce0a9a208c1ef07f10fee39987a687ef0e0442c43b387a2203216cc47d05b100261658008873f1b04a00439d83e6449a14fc739053d0e6e01f93ae86cb16a46e9435f8af645ca19ac1f322e90c7e39f8d94854f1cc475d42a586ca255a14fc383082107860f0861e84bf1ccc6cb419786ea065a102c24d2299070628e8ea8836b0df418f40ef8c7e03ba032c24d00c9059e1da8b4482c305bc9ee4025819e0162010c3691ba9006e1be8e00800b0b14101802102c24a7400d8005040649e4491401b804a006c0b3889912450096101801b02ce22642a7855d0369006e10181c10532170414b8897003607c40f7898e80370804010902f0406414c0128e3b011a006c102873b0e7a263a102c9930e7e271a00dc2c5054a05841ce82a7073600841f48335040a264c4b1801b138d081694482c48383008401281c102c20b141f482050402080c446892f124202dc2fa81ef0e7a48fc829902f1c761f4c1cd839d0ea20cd441b813711ae246a0e0c16100420b14101929c836b1794554402180420014102820323be25bc1db89828043248c010889902cd0656284817c804300840b0819513060edc12f851b02da06d40f782c5016e0fa41028201115224c439c838307f21f6c0e0813d027e246c703892684bf05844c183b7000a00843a0816704be461c2ee892284bf06d44944213a32221e20cac161000a00841018895076e49e444640779e960a047a14021832a0084109819500420814101800523be0b144498977127e07bc2fa83c9123e01dc45a837712f1084e1628203076e0ed44a4888f1232253412f8212832b00844c98205040600148ef896d12820ef44908895131e07c416285f5016e080c7628d51105a17043b493d3053d00860ca8021132506561028203000a477c1628201032a231c45089cf12f207a42fa83b7126201dc45a835d27b20cac164ce0703cb19cc25e4195840a080c00291df03ca0b2448a819512050b2610090a4832b06542cb890a83cb1ce4102820103ca)) (q (ReplayFast.packedGroup 6 0x417c7b2828320012ace3668ab296870fb42b0802903ba040c1ad4b1982f241723d7c01f1ce502fe05f87ae95ef0cb490182f286db2ec41b68c9495cb3c9486c824d1fe92b8e21b812e916333545fe8d0a89e722c468d8d0b09e62d3256fcbbb15f613e45da4add96f24c6a56cc6bb0ced2b2e5368bbf17764cc45db42cf859e2aac1b9837b15852aae5558c769337266c6704ab389ca139c248911e95570e141c08a9895430d7c9fa42d9a0e641dc83d906520f20b647e84915a05a41f47e8891520e51e5e98b8ba486df3f5484e830720d10d861b0836e848f091c2c4879712f92a5e1ac931506b5245601f85890482245253ec561072129ee2a385530ced29961c2837f1685135e03f84d7085917262b984890daa1722527c5bb04ed28e60028028946731cc0288c5e943f16ec210423f847e2afa4f8d0711fa20a3c83f483187da053446e915086df20c463b838106dd277e5368bbb177e046c5d249db9fa6422c1268f0c93af053434c82db06b50f1613f8a7d195e0f1467049d5844a272218ecf81063a423a4e9ce1b0502374a4e8c6bb0a460cb24e7cfd10502414203bd2f900ee0a341438fc8939b0e9439449cba0e23d3c1468fd09393174c2ec8565131121fe43f8fd31ea20a4484649c7896a26324e2c56d0ad2426a4e1c67f1ac926fe01e8f6a9203342c0288cd491db15d448048afa72223b44578ab891db23b49c749bd8d260d5a4ddc13d26e64c42474c8e9172526e6042827a936f500c28849b58e6a1aaa34bc6971f3d26ce2d685e49363263440fc041103d26be15b82509357048c01449a9a576050a4d3c10108f11f1604d87c4934b4db425249a18e8218924cfc6bb25d5256e00b895a8c87190c88f499d9b3a0d046b8499b98be2ae44e88cde83b307240ec80e68c6b18d45508ad8933322fc69e499591ca08c24c9c4a30c3d263e6b882ee931737bc0e3898a931b039407181dc93173b1c2a8861e93131a4c21049878a2a1444248884493070a8c16283ef08420b0c349858f046d25fe1b48b9892f7128c11b4979a5764c8a4bbc1f707220d1c0ee4975891616124b9c585091e2cd2363c5af0d8e155a34ad2570d2a155a4b8c55904f525be22681f692af323c4ab8cf692db28c450f8a331cfa277a4b5c1ed13bd25a63e8921692cb040488f48ed91da0dc464546978d2e122c24690d48d2f434c24790da8d271a5c349855692c705e4272495f84f6156417942bfa41a0afa4aec5b30aad256e00f814e92b302140c5495786e22afa4aac08101a5254e38a87270c49254608f867e929f16b43e185e884eb01f43dd8274929b1a6c2d6476d8eda22024a5c58f27c525260498b388ecb00143a087650c49251e24490f2928b16b42ab49438a2214543e88eb89283084416581dd0ac2187a49fd1c304f524f611b87b50ac2077249dc1c7035924e60d2819f03b924de29291770a1924d625d92d6924f03944934931818a0fbc050817325e614842fd88e50aba240a497c337191924ae484839292530b8401449278082231440f88e4924b15f42f489078bb21d043ab86e7120d248e2c3891492431bb435d491f89fe2476222844e92370bd41c6474f9f9640047fe8fe71ffe401424493770e9e4eaa48cc2390c3e05cc98149158ada35ca488c4a30471242e35f80ac920f128c2ab48ff8daa1b6c847453791fe14da482c905120e276c08989d6920f043c08889e8920b278450d810d13e10c5618883151fc5022e0458028920703fc0a748ff863a3e6a47ec2910b46467a201c3ff0806427a0dbc5a3036d23e629182ee91ef0ea413e48f5a29e1c0c77748f3862e0c647c848f19fa20c347b542f986160be4833417b82f623be0bb802891db0da41c18c9c91d7160c9814109828a0422474cb8f171a4a0c5c248e79d9e24b2138c27102f649f416048e580ae01540ee48e3820e192c6ce48df849a391a46ec3a303b90c261848d58903b123c40e91ab0809235600f81328b0b161446a8fb909123eaa46ac47d08fe3ec22c2c5851f75234e04281dc919f3f8c85b824d1e391b861c386e0918b039426248c3856e4eb2418c36114c9012602488308eaf01243ab48b7809244f2459c0491dc116b602485ac9157012499e48a980924cda3e1c04926751e260248e5e8ec301248f8472980924912305c0490c151c860248f868d7f012498746438092190a35dc0491e21187e0248f948b0701243b0452580922aaa291c0492531148602492fe898b012430f41018092040215dc0490575130602486be894701248e644638092160a21bc04922451086024872883bb01240ee43a1870201420a0c049033644f208dc383022d03c625181a72551023e55e8add07762aca024c08f1ac201246c28e5b0d76369401680f0811f0124260808f1cae359c72286bb1cb60934723847b228101be5eb8dbd17c101266b381411cb622ac02484c10a4613141d08dab01e207e42b786d300de1e2c3c98795100612f4200808f1cae11ec24e84911d4a3a6c45480ed08c61e24210874c81e313040478e570a4237942b691d308f6127424888811bfe37c43f587e701e203b43ba884f0cca10dc08d44c5811e131472b406f8af61304455824d195203542bd84c10a4a012412686d30f1a1d24037471b80624a4a389c22f00510e3e198838e8a2f0a442df44c18982145c6ff8e95062e) (q (ReplayFast.packedGroup 6 0x1d0c2d64f4d9d423354685888d197d3d2e0e6910a914b0fe402887d3232228ec62188a51a093d262a5889c89cf05e42734f418e6a3ef2796c5eb1ae20cb2792c31727493c8e2458fdc9e3b2ea408b8bc49e23479c25e4de99bd23daa77fc03d241d3bc60148d7181fe35c2775c44d0bcd3ba64d985e69dc3113470a85e69c6b0fb44388e348fab3e04841908f0faa419a76bc8bd097925d6339832e92e710dc099458592e6161424689749d9b2e246e58b8e9d97380c1d182969d932e2408b8b8e9d833e0c23e8f889d7f2f5c53c837f16d53af6381914e8e5f0f4c5fe41c18e5e17cc0e04379862e3af21b9c37906e629fa75ec30520cd3aee7e98eb9a5b6420a75bd1fb0d75133e2678e1e9d1f09fc7474eb598f6014463044cf899e2c32759c47b25b535766ae93d49bd30c6c7f14a619bd22982305c60b1bba0aea44bc38323950c7618e8fd28a6f14dc44b4aad8e0e49ca4c4c3ed1311022e3da808a86cf0dfc1b38aac9d5b16d47524eab8b7a09f46bf8e6697ff175c3498e1486132ffc1844e6b8d2a12f270ac0070f8537fe28481b092ff25fc1b64bcd874639ac1794aed84d637fa539caed14e62f345d64aed9c2a2bb2754c1731a7d1b6e60f86db00a13a967338d7f27353a8660e8a811806046c60c4e9b8e3e1c6432684c89d2b423c7c0848f21053a3e448828a9d17073c1604b5fa0e63dfc2429078967b3cfc2274b2f965e2d7c1dd8b3c992f07240d44ac7987e343466a8c9716062b1a2f1c54b0bc5130e26183289d1317fc1614e819eb63f7c146908a9cdb3f4c1689082996317cc6584e6996ce48ec00385e0979b0e0c5e64e5fa5da1a0a72dcb4f19ba348c7518d2a82bf057c5a74e5785b60ebc729c717152d393e7e982e5210526ce2be86ed1365392e8d484a29c8b13ec5774e3b831e389603b8b0885930c8c1644e179c0e12f26ecc22b1bb138062a390329bff08ac2ab4dfda0e60b947e84df18ab249026f2d1c116ee165c5944de18e3e0d6a6ecc2b51019375660d8a0918320e746014dc7962e315463c83c71b8d37267c68fdf060a41ba291c3410a4631c26e3cb1718e6487463c48c581c6231238dc24d0e351ec618187b096271cb46e4480d800a2032581c1eb1b8d262e92c8bd890fb2c0c1e48b12903b0ad44c547d5807a20720ebc57503ad125e24b887c86d71ce41b541898e72062237fd33f0fa919e634c86fe84e3001433c40358c8200d2064c0c904e10e9e32483a69b9f17642e98dcd800a155a251c211094537261b88dfc8c2f1cd430b4dc78bea49a2039c1fd00e5370e39a922a81b70eec06d465d878219726dbc49326e136d67bf90731fa2385c8404db19832045c6014daf9a4e336c1dd8cc098e3176c002868d0b5216425dbccdf19c2195c66a40d381a607725d0cfd521360a447a94a8997422a2258cc12924c100562de8b19002929b67678eee853f29b45d28bbf176e2bec14f8b8a98734f3c14c40dd99f233dc39680dc9557338427d8b3894e3353c3988cfe86ab0d5c1aa8560847f08fc53849bd937a08041a940dd94b22afc6778c3919ee32d46718b3f19f21a2409f83e901b90dee555837b06ee31c45df437b974a0dec66f4aab95562e2a4bac48112ea43fa6d5c26f053129be5e38ba9070629ba6d2d0a50f2d366e56e8bcb91a21e5a549c38106fe2a4a56ac38106fe2b5211fc23f06fe0e1467b4a7197562f2c1c18a709b2f33b41ec8b3c9b2b4e342f54d859a9e065a4cdcdbd1335255e32c872d22251e061aa8780886710cc4ab4d73963207726b8c10303b935be5dd8dcb17492e8e390868c82ef05dc4c64b9b800a19fa060c0c104f92cd669291c11b96337a598c7a727252be66d693c31669064e57c81929603174414b436d86da2b124bfc97f14ed1406580850118ce0efc65a45018a020f2c62c4b01967e14045984af997360f4c1dc8ba283272c040c98af89acf05dc2f54d45959a351466d4d619a7a261c9464d459a4e2d348eb8d0a9993415c70140dd8d6e0372655cd3719920eec674485d995621746a2486b8e664da443547d18fa219324d2c9a5065932ee19d8c8a89b31364288416782ce32ea6add39b22764722347c68f15a53566326868c9a9b13dc6704d4983da2ae269fc08504f92cd66578b39078e33824b9cb3512e647842c24d3d9b9a144269cd17109ee13e45a94d219d6a2a2c8e58c0c8b5717643a085ab0aca495a68fc5a9084127563a08211059608044ea46958d2a108229bc10b0a6d346608b8b70854f0f1c1534d17879a3ab237dc7410df531966328c08885b021c2164d1391ca08d2688c63f0659342604d80a1005132765f08c771b5e29e264acfd308c2420a18ad11720e20c547c044d189a214323e2c14b0f8925460028951065d31fe1e38bf498e30dcc1c08c7698db045c61340dd82ca0372632ceb31851317608f8125005131466288c5d200609247964c5d8496093c7794c51a19e3fcc1268f22890f123c24390e087e71ce41f94c1598322ff46014be38d3212f25d0cba1181a0dfc5454ba187020e1453f4b99842208cc251c2cb094510062008c5c92a304944a84b85a0023cac12690ee850f3d241438fcc96b30a341408f4c962b1ed43c443c387862c525a5c3b7079e2cb25a1c09b01422d0a1d3c3a702060bca5a2d0cd1e463fcc03290ce96270edc1e78b128507) (ReplayFast.packedGroup 6 0x2bde3988e5b186a4b8428c88b482c3058457b40f5a02e3f347f680f52031183e30784209117032c4454f7b98be2ce41df8cae9e83082c96d878b21ca410c9dc8f28962329645884bc98cd219cc2278bc907190c1e96d8f45060d2d3e61a811710c92d2657d89ef16922d3c5298f4116a13d8e6b887289e8b4b6c7bd4c3599ba30dc7c58cda9867045c6418fb718652c767a292db1ec52c4658e8501022e35442fa8c2f186a0efc5884fa797762ad45de46bd8d7a17e47d38f7913493e9e24a83210c993dce984832c8bf31c3c2fc4e85a1d63e9c24290e28a7b14f42b147018e023b723d7cf73097911c6238911f0f5e3a127fec57d0bae1b9c335844f09921a527c4c4a30fbd3dce2be8e071b3218fc9b887df0bae16347ba4c29895230a279cc4050aee4bea79bc1a3033a077246ac00f11a9183e251860e99572ad439a8c331a02287263ec6eb0c8e4bda497c3210085023e655808f063e01444978cea97ff0fb42ef8bfe8cc315e4330820e98f72b0c57883d314b9318687f90f9218a03d4831445b8642116a618c7df0992164250dca1b18c230c463e81ef1f6d2a7654e8c61023631ea1fac11707e90c1e7fd90bf060e43a2324d2df0d02192497e4f358ac20d6a799c65b199d3cae7958cf91aa233f2795c1171f11333e80285bf21d12cbe5978c65a2e23c1a351c6a318ca333a6d9c0191b653c7e93393329e0f2e1480092db21c539fe79b8f1f1e563c1c07a8f34998339fc6604f2fa186418487d80f521ed13f657d84fd1781333e7b9900e998343f423f9106928f251c87246a3a03e3ce480443cd8d463cbc23f8f32878333041e083cd076a333a672c70f19c93fd66748b5b07a634da660ccc118cd3f2e767892d1f953fce63984f9162d3f2e1d683ab0c8e38ba7e2d0f11f4d3ede2fa85629f5f165c30c4e718b2e461267acacd1ce2326a36ec6570db9338e0ba84e0838333e46718c8f19ea07046774f898ac6350a781ce1707211d3e3a78ffa946f28dc6854de38b2e185a0c0c43703ba25a40c04d73822e3352688c00d204128de6868cd5073a28da672c7170e3e1a524cac32111ce16121d3c233132a0e9c2514c65891211f480d4aa398f22c5c1e38c5486bf0d7c5514bd38afa175c36f8f74979313247ba4a6d865a129453689a48e471c5c38f87230d292f162d8905c973f248433e4b7f87de113c5bf8f3e91cf239c9b64b7f8b6211046b94b4b925a344423b4b25974a2eec5bf8bb324ea48dc77e451b99b6310c51d851b1a09219666d886516992bf610882cb034a067c47285ca95ab2b5467283851f11242e05781251167068448545cb834a067c459440b8816172a487c249049e4072486cc7717c22f4c7d98a7890332c9440c8fb709063eba263c5bb074a131c3944263889a184457e890f13f624345e28bc904c62e7a4cbcb4b132e2ce2582cecf160a17440bf8d7f05c22aca4a4c9491806014460c494996c601444a443db87b631925b1ca3b01262d321edcb6319f20f6c59f4b6387a20f3c5b14bc79a724d0c6934bc3a6da1b3449645cd9bc61732469c08111a502a600880a89197232c6854ba9978e27ec5d48f0317853efe25988aa985311040ee4949929228ba398cce1022e349a1dbcc2919f20edc66746dd8e621b749404b759afe143248acd1916e9072e847908d0daa4222037c543039601ba12cc25912293ef61688f42922b234430889149d5b0224756416982d239e250fd365143e117a7d6ca07022e2842205d15308152e765dd8bc115f60a9c5ce4d87810607721becfad17620f245c943779b0e0df41bb8abe86fb0df41ba8cf69f77045c4704fb9a69e48dc6f645b9a5fa3b3c2dc442da37a3b3c2164fb5893e1452548ccdb15223492713c4bb0966389a46ec90311b9361e63b8c6707062a7a1bbc37715d10f161e28d869f6311a43c34fad87ae0f445c44b7196e22ff45ba4fab975201445e24fa5893e12741974075959a01d40284fa387ae0f24670466f8cd219bc2ab4fa18a5644bc9f392b7016e2e020b4c16910853e7e053809f0f012ee65dd8ba515f62ee42778050997f07dc35f80aa968f2d1c66a83b9197d29be5378adb157a0e146754f8995aa2aea72fc6031cbd379e1958de7065d25fe08f8462869f0d3c194436da19616fc7f9436786da0d9c4bf4b6f8946344a5b6c9cf20e1004e5b88b6d16d6004c5b74ebfa22e3e2475f908e9f3730446f692291b853e5e34983589f2b391c7764f9380be28ea7c8c01703022392705ce0b19b926ae09589aa8b1316242294f8b8bea354275fc3131fa529866b882f086e73afc1b98a609f13445c8384e099c122ef26cbc49d0a29253616993d5102212ec336894c93db1ca44f682f2934f14444d384a4998f22d41fc8d331a81330662c83bb190923be9eb88ef075518c63188d9718c1178e2ac85e299674404230901c96a7331c67083b916a52cbe6608b2f19da0f1c6594f49a3ea1be265ac4311e924daa1e0ccb5078233e2665c65710d5330659783d30772332a514ca47077628a2587ccc10776349a452c33511490906587916281af15bc120858901ad3e1e44d8a3281b7330406d8d26980f301c0288c208847108c1c843d987b2317c58b83d318f13dee18c82ff21891ae66b8859a87b31ae467083d916711ae61e586b89ef30b7c9fb4f758dda1b9c4c44f65a7aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x399c21480151d9623921fac2110596080c15a821f04d23bc2116c5df04060c840958123093e12544458bd50bf211146798e67085200a41168eaa840b080c2d985df1792113c14a838d07261a4c12a822521a215943ef864d092a11bc24884670086222c5ea8e67123903fe0208631252a02aa05ec297017a081405280ff04aa42941ae879681ff02f414b8205014a028c04e80ff07ea08441658df1102200142e0844901c603946e08407280a25043a183a7129a08e419680191ec622744c384ad132a2b1a203c211059637c4408835d247620343888719065a245c35c8e3313da227402b88e5080e261c25689950abe45c458e43f5852e08140528005014641ac05e8fb501fe0c84193810b04220b2c6f8881101aa0bd413f85c106ba112407180e51b8210dc2f5812f008a11ec25d874307ea08ec1c3821f0d3616b42f085670c8a396c551874f05ca396477d86d91ded1d3e79786d918c119163a78ca908c23ca21fac4bb14b217041ae839104522b2c57b8b1c840b0fd414b8205214a095405e80ff000a09fc408844f1be210d420b86450afa0c8c9ea82d320724fbc89b849d123a1c140c94645800a0cb41c882db06860b740c9802508e3027c053802887eb0a5c10280bd01fe0c84852825504fe113c21a84171e060c84020800502520e449bf88ef0325081605e80ff052e081410882cb1022113c9128743074e253411c832d002e006402a937f196a27b448e871925f90e9e10882cb06923d9448b4205852e03fc31883f4817b03fc14b80bd04aa429410283a7011a07ec00380a50bae177c002827f0892038c0728645065a477c9fb86f30dce1bb4339869508e22b7c5948e848c8b028c04e8d710bd629f49da43a781fe081414b80bd04aa0c840028f03024636541c84205817a03fc1028255089e0e9c19081291e05081614b80bd04aa03fc2278205074f0e9c1c8461b865a239c58643a78bae177c0028f790d2630c2102c44f07c2001402083270ede222c811891d093e2f5205ec5df01fe0a5c002827f04220b2c3d780bd01aa0294734844901c603946e0861b065a245c6b885eb008a015c4bf88e7040a0e9c11384bd0fbe191425c43a784220b2c11983a70aa61bc45da889d09e62c724bfc0050f5e245c1968211059612ec1c88a6d044e385432287de8c370294051821105960014190906b086e477c2f590231f22127c74940bd852e03fc30d92a7000a02f43d7c6e70dda19ac7c440bd8c62084416585d70bbe0014196891726da02f425e888519ca12e2318c211059625fa30dc0ff052e4dfc1f083f504220b2c002844f244a186c37686731ffa12f230dc32d122e08e4971855305e622748de9183039e24721fac3e126fe08441658041204632fc25d8fe881ff3b8c14b80ff014a029c04f827f0c6220443d785c1102237c46ae835d089e10d491283f5133a084400293f10a6e286c20b84e9034a067c1e08941063e045c62d80b50c3630f21fac211059600142e0835d071a0d241a08743072616b49f8853704461ed40148417021211a41e083f514b91ebe10882cb014a029c0028463034203e407e80f70242006410882cb16fe1dc430f4631852e03fc31892a70bae177c0528005089e489463289a717921ebc1c649a784220b2c05280a7013e00141ae8537173e13a40d2819f0a161bac3788eb511ca128c4d38b0c973f17041ae8b9f143531961a08d749437387c50d4b9f871a12941c98223044a269e014846f0fbd18c614b80ff014a08441658463034e068407e80f7024210dc2ef82110596113c2218b9f0bf246c2081c30106f23f3a07fcee3052e3adc10882cb1aba37c407f81671d9e14440818631071a12b41a083aa895b073c0e184bb134d040e020919b095a03e41d540ff84fe0a5c75b8211059635746f888112026405c6328d9d020603fc4c64c65852e09fc75b8d5d202614dc80285151f8a3192802c47b200a0e4a80bd37f200608d411d90831f02423c2478ebaa02708441658ff2a00b08ec75d4ff3a3364f9407b80f913193ade75b8ee384aa0e4a75bd00521a2403c8ef85c106ba2c4240cc6ed1d6e19f2102c8191dc608141204fc59fe63f12807cfc307253a167428f06882f3f4c8458f0d210a045608a8416a00b09fc7e9908b1e1a420c12685bea0074894227500197fe0e42030d01300c2407242ec85d15d53ffe54c88c718c53fb696d8fcda1ea38ac7984fcb86920e327e1c21d07193d062df90909de73f8c2df909c81a723941a380d28c6318c40b38fcb0b0933e60d8818f1c3e18c43ea4cf38fbe15943264899913212f2184d08f1f02422c84190670ad60c2420641c1838233cc35a8cf89dcb362479a4589a1163c348418589205d338610e82549963170429e4c9f963a2c7a623c50b036130d60e781c703512cde090812713852c7e7ee85bf212d2c767ee90af049a3c5a551cce1188e2b4c5818c9e8ea7400c23090e486bf2c7455190031f863fec779897d0ea60d7a551c8fb1dca3d020b3caa3163e2cdc0b34af184621f1c02a8444956b014465884d294bb1b3c1e0842118b617b455a416b911611120b0caf109f6297203ac53d0a0e05840ef8731186a045c663873300ea326c0b58d249f6f30d408b85631a4514f652c8c351cb614f408b85f5188514f652c8c350a7a396a68bc7311f0e30d408b8d171a49) (ReplayFast.packedGroup 6 0x9a410f821d08f608ec101827f06ba0e344d589a509d23aec52c8b33156a36b203ac0bd052a005403085b327aa01d422485d110221d0c12a8d8103b2170425e8147071a43441a48d990c1e14f4268817c8a7b1454098853718de0f647e2414784aa36fc6c081d9070e08e400b85831a22380c6b0832d0e0624b42c28ac680eb08ec13f835d0872099c28a8b2f15f22cd46678657176e372c6934061817a005412a82950892061c2ef8d8103b216cc101827f00c201d4013838d21a23dd411283490fbe33cc3e19181092a14dc9cb8c9e80eb018405e801504aa0a54224818700ea17441088d8103b2080c2e0835d0f5e0e1c01384bb14b2051c9198f7302160c848e18b351a6612b46918b7719ba36ec56744ad895a14f499387bf105e1dec73b8cf48a7b2a9c4638c9a895b32645648c411606335a0a3ce150de2127c2c789d10d35018605e801504aa0a54224818700ea17442ef81d90b66080c0a388190bbe095411d8d8103b2035413f838d21a212f411283492386129c3ef87c31c0625a40be88d509e63b4c03041478bbe09546df8d8103b21ebc25e814702fa17e425c9233125a0cb48e18cc8828f3854378872280eb0a542ef825503b2080c062925f04d2087c10e8271071a01d40ec85df018a09c44908255043e36fc21c823b01aa09fc25e8147094e1c8434886830de212b401584f300c301842df84439f9a4402030c0611ded08161818fe2811f0cb448989aa80eb24844d586bd0de2274200ac08f040a005405e807507ea0e4c1c887190b820d7492380171186464c29e4075811e1c64102844308f6005405e85b3052a09fc2e0835d0476095475d8df127aa157c03a90d1075e05cc658407586ba0e1c03a8a250a7901d624f80748abf09542f6835d1c06005c971838727e60f049e7811703be3cac6a892b088870814221808f017a005413f83f50e32491c3e380170682230c6bf83af0a1a05cc26ac4f3193d110e102808f017a16cc38c85ed002a0a54101827f0b820d7412a8187086a110c20b8df127aa1354136855f0ace3edc1ec81df224214822b3ce2d21a20eba2afc58d0bda1c7c1ae8387097a4b8c9d9800d097238bc2af894089ab09541ae8e03001e005c00f92e3070e4fcc1a0813307824f3c643811703be30f4203cf8b18d108166dc808f802a02f42d9835d040a02244088df127aa399c047939b1d561d0c8bb83450d021a6c25d84cf146d023e05e8205002a16cc9ea808926d64e7410182670b6a023c6a5840707224bb480789ab0659101e1c98407065911b608b8d4c880f1d0c25e83911b3203f47df408f817a081404485b51cce00542d993d51be220449ce8203043e087404784bb071a26ac3a1869b11421082047c0bd040a02242da821d043e099c2278435002a399c2d9939d052a09fc047838d04fe0d742038af9082d101e20381b0811f113c220843527aa0d74274851509aa1d0c25e838d084212dc3fb8c2903be105c267808e840b005405e8205167a11b4852829506ba24740e781c70102380c322856727be35822b3c5670725191688e87968acf145428686cd1b4111b61028b3d002a11b22b2cfd521320934787446d9022113c48e80cf0469081600a80bd06ba09542368205201e0a5448e81cf038e4f7c658420588da02f412a8015167a0812237c1171ffd081633d874304220b2c14a85c106ba37c448e820501020d241a08e03097a10843668d990a1a475429b8a1a88db00541c38255167a081221fc2110596154c7328720840b2044227891d019e08e200ac0bd089e00541028e6708520e4c12a8fc321a23aaa102c015089e08142ef80bd052a080c13f85c106ba3cfc21f8719099211b49ac87f50c7e137c2f68c9f1f6e13cc0ef92f327f111b62278205002a10fc22185ed1e7e02f42e08bd509d211bc23690a51f4d11b630485df040613241088af1068211b2237c0bd040a113c00a843f0bbe080c26484430c123cfc23782548abf077c7db446f84224344236c71f0bbe080c2e08cf317aa13a439385ed06ba12f41c6814d08da143c9798f37279e14dc0ef8c77186632ac634443f9e7e02f414a8445039e020470183930d864e841d74015889e177c05e8295040600543d7866b04aa4b44264855f0ace247200ac44f040a177c05e85b3052a11bc21f8e670852110436080150ace159496845679cce4e6c44983908acb10fc2278e67085211043608015040612f41c88d9908da2bb200ad39d1cce080c12a84bd0d2a1c3c256939b1d560e8c1908d5b0086089c00a44ad843e0884138814712d224bc341446f889e177c2d9829506ba3cfc23784ad214a3c742af891d0c123c0c1908fef1619157e10181cf0102380c8e182e10642010c44544ad889e3cfc1088af10596245c1a384ad123a2f549238f371a2112b60e780811d2e380a237cf3f0bbe0a541018255070e12f4237871f09922f5497193b30972005c325846d1c064bcc287446f84220b2c79f8295088a073c0e381d50102187c701858f0d86470c25c87c309ca24b2203c11f024a1a0a116cc751432317c1ce8c72840b177c05e85b304062f24102822d04aa0fd685289de845b113c2ef8295040608b40218c47065a245c0fb839107ea11bc203808111160b84701440784220b2c2278d71123a47d4203446f840613249d982e3279d101e10882cb0406)) (q (ReplayFast.packedGroup 6 0x1fdc6f54135889e08442d9822d065a0bb41c3835d13ee179c2e0833d08be21b41d182b50c1a3cfc047891f026a47ac96784510e56077c19682c7099e0fc419d85630a622afc6748c8f097604f40a1456390561ef465d433b822e0fe43eb87bd0676326a1f8c3f1097612ba19ecc351bfe06c4047891f1aaa4b8a0a1c33d0f7e20bc4098531028633ba257cceb022e34d21f8c99d07e233dc6788c93135214c21f8c8b5022e158c3eb8ae91a761c2440783f1095d0c0e11682ed070e27dc12a830320064b8c266889d80ee3a82181c255065a0e1c70088ad089e489411c80170032033c44e843112390bb6197822d93ee08b417680af060508b6497822d04b511de23b895b086124be4fb82ed04b60e341ae85e70b82338412a90d10d662c448ef85b3185517ee7f1908f051a3d7a083c107161916d66108beb1cfa308a1e1c87d18a60f0c5eb422d86ba08b215cc2b91d8d11de5e28d8708610bb61768477008227dc2f38e0f008202b403c81a717aa247223bc47707260dec18a8add171227d45c8839d171d11de17689f70bce17ec6c988ad0a6e31dc2da8a9d1c3e2c3428484768b6b142c2f0825b02ea0d740d681df0b6917ee6c988ad0bce0bbc17892a719c221b22f0c50b126916d663b84a508a212ec24c8c67153e320466392672645126608b8a9902a6318a1b7c5e114250bb64fb82ed06070e4c1bd90711e9e3afc56e8fd1051a2daa176c9f705da12644f5823b0bce4bcc2fc912105fa4f341c6835b043a49dc359807706062fe41b784891de50c0e23d8ef31e8a0c0c7e742ed893244744fb85e705da22b422b92a70b6a0e4c49745b593ee22b46e284570bce2f542da800f13fd16d648e8891011217ec2da449993ee179c17686d1115a142424c850b11aa27f450c92f3031601dc35e82fd0ee20e3235ec6bd18ed286645685e708ae371495389ff99c24bd24fec39306f63afc8399079210245847a7494796b20a0a486cbf115163b0c61346bd94f22f8408d8bd68bc32674606839d184d0bb6176838d05da0c544a3831506c627dc4e5890c85db27ec1c989fb05da1af410e85e08d7b27dc45685e725ea49dc00f92f31b3a0952176c9f713f6179c0d8850b1bfe30d403b92a705da087415e42ed93ee0d7445685c105da28045eb81ef080d0bb629b82ed0d7927ee18a825b128d27de00a89f384b627b656e89de93d72364116446384220b2c23149a7834608f44728236933b350408b8cfa929b477498c4407986630bc2038c668e471c3c3914619847e29cc7c58e77105a215430c894d0b2e25fe5498c3a929b298c5c1838316f9251e56e8940925f0dec56e892e92830dec764492f9d7e3b222f0d2d1089d0096111814900490f361e68f3c84d309a42f0415f82be2d2243ac8750c5a421a064c2f3019208e2490c22504ad244e98e8d2691df28d44f58a2d077227ca466d2fd24012286133829691333fe401448938642401a411c2b504611a0e10f868290330844165829727ca048423147f78746187a32ec65d0e6a34045478a8d0772292a3e3cfd725b6424230dc47b0c351e9e84c92db1fbd1dee2428fda8edf0fac175474fa13216fc7ef472d8e5a2332281c8230a0505de1f581768e4b0b6c72983ac8e433dac2308f828cbb197452d4711811a39040fd8dd31d66408a35ec38d1e222262348c78318691a0695a939a8cbb1c9456046459b323af478845e1843e00a22b3c9f513ee27ec4ff865d13f9157e4d287031ee514f653d8677097a4dc4709863b097114a65108e7d14810cde0f68336895b08d48524481868208d46bf8ca688ff14447b943a7a6d6247204ac0950a510d7e79884611ded05f60928b14828f0fb41c4412d835e46ec69f40bda12a427423f9096811f48947338f3e80c337e42408e1c802b051c04780bd04060a5400a812d00ea11ec0308dbf1b0216cc13f839127aa0e4c1af90a502f90d7e1c98a590b820d741d3849f0f2e2bdc64f417d8722395c198817c828f023c05e8203052a0054096807514b211ec0308d8104fe17041ae839107260bd474b8b4f1929023e05e801500c204b40a3826904ce080c14a807508f616cc13f93d50bc20e441988393011e0706852817d83260d7a047cd4b011d051e2ef8267052a07642d9820307222f4c34983931c2a001c35e8aed234904b603080bd052a0054101812d1aca1e9c1c9412d817a0a540a38515025a01842d9835d27aa20446d28235046634441a0891719f1051e03080bd052a00546c08203028e05f48008392828f01841c980bd002a0a5422485d100c23604101835d200248cc2798b1d177104b605e8267002a10e403085b304fe1704096851527aa2cbc1ae8b9d1cb62be459a8597128e2e12096c015017a0a5422485d10872296413380611b02080c2e0835d07220e4c5ff923309e62cd40968b851add04b66998b2910ca2ddc6f1853080eb360459b8d7680c3051c00a80bd052a112412a818700c216cc9ea8df1102201d46c081d901aa17041ae87430976009c52c81c1071a43441a4860f0d5e04b48bb8d16825b380c007801f025a14dc6e341c194b2174423d8255042208ec13f835d05ea0e1c11c80170032380c6b08ab31ee6042c29e81c10abe266439e84ac8abf32cc7f68fdc8a7b296418f84ad1cb5051e00a80bd089201842d993d500ea09542e0843904ce) (ReplayFast.packedGroup 6 0x12f4208919313ae4f5c38986c688230a5c00884bd029a049409a811f1cbe0fb407f84a703060bd413f8e032736020479b84110642106677385310ac5104612c8add0422111c59241df84fe327a07fc005026a0044092811f097a188c2ed85d50e460bd413f85c104aa111c12d8679042203fc1ae82cb052e09741348621084210fc357868d044e00a4477826d08320f540ef8c9f08d6353c233841119b62c3c72744119d5e20cc3ee8d7308223532233c96d08ee11b423344778a522782236c4f7147d11ae692846d095d119e5148ccb148d1066165810b09d23cdc09b821b01b60f0420c833503d22afa20cc419157e26ec64744199a9e22921e0c05103e2209455e86dd1589036e1e080db19ed0f0602888251585086e4b683350436353c1e08a4113c6288c5898a4687834cbc4f089e71c0a277210dca451492106451540118022086c1bd83930781004610d801106f60e4c09a827f04b2119c6da81218242118a233c21b00220dec1c984bb08ce06c40858add1595119e1bd839309d2127c18a8a3287830f64838433d87da188c3108522867706c4183c4e91465086e10d8135002211ec2ea85db04fe001412d825506ba0e3480790d107da1a4c1128223068e14dc346830703ee0cec14a833d094a119c32383ad272e059c783433d8a2226dc3e8433b852e010c752833b094a11ac4698028867714440bc8942860f004429b8005026a1a342ed85d50d26170418381b1129a13a424881df0c9a1b1c1e08c5e860f029c04f87b5005211ac084421b826a0954008825b10320a54002821b08e60cec1c6421b802204d412a825b1032111c2e88495093e08ec23d827f19c6434410d8205860e3f3c1028eba8437226c64f40118022086c1c9433b84aa188431185d50bb6089467089890d8e380a10dc135002200143118621097a09541c68211059608941a38ba2802304d412d837b0baa176c00286230c42111c56e8259097a084439182cb0842086c008833b062a24bc34b8b8c80230844165837b001a003c008842f067a08c447c82fd0046228c766421b8a1a24dc36285670436166c23b433b82664d3419d4931a156120c859492f98e631bc27b8c78878301441e049138442380a477c2b512a91a3e5c28e7f0d1e017c477451b9b5e146a487c90f1e76092c77b436d98a20db2451cb8717260eec5c4489985ce2262045c1b1223a047c04543c1990a319c62c83c111451db61f6876c8e4f174c39348eb91d613320a0c1d102810ffe10183fe8d23001434848bb9176244a3d7c2010f5d16e62e885b8885b17442164929810a2f320cac1750329249e0028e888f630a243d8482380aa208a2d7c5af18f924962838fb0903b073c40e491984062572483c8d9133523a6100893c8d4f0dc4353485983ea2d0a410c2011249204e6f789268fef026c49847bf87d624623b6c74113911c9e10089068283070c0a0404987da01221ffc08510b105761ff815c82ff05fc55946b9998242ba32ed0d721b6434c8b08f608c8b17bc2f88834851b0a347ea459b862a371417e42b987de050c38c82b91c66166a143c32d008624a2141c947050e0a0a30cc5630bc23a041268e751db114c617285651ea6424c03685308bc3158c168828da1060a347a945639fa63f547f18fdd1f9e1b64244862f154114c647d82e504121e2c3c987470ec6026476d8f6726a63da2267cef71df6122477a44ad979e045c5e8447791d231da1eac7b5035d0ef61ea887d077a2caa239c00f08e50cf625e833d22a110a61eb908e86df0dbc1ea83cb18110dbe58583c9167d0cf632284bc867703dc25c422d874623920b5c997104104d64fb836f015e05ac09a822d14b20cf46889057089e380421484ad067510a696892e5082e0b6c11b433d800a04d4116812b089e048c445836f13ee02bc0b585e720d6127c5ea891d067a10a4996818b11390cf652c8e010b82023c2188e670c32005c256833c86df113c0028135045a049408f888b025205ac4fb8e01115a179c2e084bd06de31ac22291d50bda1c9c5ea8d9909d206741c889a71f4d0dbe09488ad0bce0dbc284847713be159458e8489119d0cee2e092f50c320cea23bca6f146d0dbe09491d51cce366495383911bcd0bb62d98c2b24ed05ae227813513ee179c00282ed1b2602bc0d3804117aa383c0b542ed93ee08b4176844f026a3804267825b04aa0d741908211082e08e400b8d1125ea01dc1b74417811e35fc972436f859629640fb8435026a042c11689f70bce1704002812b0976127c091888b17aa111423b8d7f25ca105c1b78fad07e226ec32e44cf93ee08b422781350bce096c19092f325ca49dc44e44c794fe045c54343f197ce045c5f742ed870e096a140c391122e0fd209ac22d13ee04d4176844f05020cb41c8891705b64b4493b4281845a0cb44fb813505da0d742f38391122e429419e82811e3a3c442678c6a850327dc176835d026a08b41c88917214a0a0419ec0af06772eec03b8d18850311ec4fb8135045a0bb41c88917214a0cb416e8ee706ba0bd42f388ad0b8217846358dff23d6383c046872b005637548a5833b1c8e4154140908286773f5c776876d1fa90c0e6c980af254e0bca0a1c4c7084104d6181825513ee46b4116832d05da0e1c70088ad0bce113c09a80af03ee010c0a182b5043e4b9436186b88287))) (q (q (ReplayFast.packedGroup 6 0x2ea20e9c57d15b1063e00283910726074c0c785d30bb21db47ba8693122e16420c7c1d307220fb40c7857d0bd216b41a483f483a70e441f68393064204a448583471e05063e140839282bf063c0d88e248267074c099839107da002409a86f319a226cc0c781b10d32057c57d41d3826618841c9800905ea0e442ec85d30e820d7400283ed1eea1db4349894f0b220d040ef41c182d638e20c0c6eb093e39aa099c0090bce002422386230c4204cc0e08f19001237d43ac835d030206c488e913f101a0e4c0e982f503bf18646d8418186ba077c38181811771077e00485c1173a05ac4ed41c19bea1d640e0839303620e441f6912103060bd451283270642047c25e8f03094e1a6425c8421115612045278077083107061ae87971bea429458e82350466230400b834125ea35fc03b816b182906064608b1c82670e441c983ed026600246fa818107de3c640e08691227e377479b890883833ed44c38391122e0afa0c0c4e906ba216c1b290a5046a37741198055122e3cdc7da41338afa127456c41238362063c0b587d481eb16b430740dda44e08e2040c4fb147d0046020813280130024040825a8013002404080110afa2b74379827f01ba03d41bd8fd120f641cc96d847d08f61ab483c40f58ce61ebc76b40dd90e25032040c0090bba0052024c12127c9008e8418f8109164222004c02300120b4c0084023802212742508023001200442be93ef074e073c0e381ad0301008e00a80098092008c008867b004600240088081064a09642be84bd22a214f2040c0090046130c00840498012096a011c01100464bac004825904220b2c3ab40238022002413f800505ea19b4346802304a608944578dfc8047001400882f5093a1284249847b0012175422380810652008c16d887120fa3c2c83988df1fa1008e12c812319c60602004c01100120c9c90540098022008c024857d0cee188c310926b0011012602480110c4618849ad899e8093008c12a85d50022111c040800506460124249849d144a338c14a93f10245012600280110cda1a3401184bb0c46128c3578221088e0e1c191835d0c9e09fc2e084931b2e34bc0248d7f1182327a024ca5915f23a1402480dd10d62172024cdcb1555008e0088023064e19ec00884a100470e4c00883230afa0014011804927e232840b9911b052a16a41d781b10e2e127449b4049804600442ea857d000a188c31084470102012456c83ed07210126336868d0646124c24e8391272a338c09193288047004402483eb000a1d5c3468a7b009200441918d7f118214440fb8391000a188c008857d0baa18844c4869308f60c8c01183eb0eae111c6c48d7f08620bd413f84931d0a31c406983a91e5e118407a40498c42188c00882f50afa09fc0248515038242940c9826309fa3a3456c41c18092188431180110afa08441658ad880930044191835d0baa15f4002866d07221a4c63885d5002219b400286210afa188c4c486cf0d1a111c04082f504fe08ac10884931b2e138469f879700921a3a040d18b1601004600885dd0269012628d930715562be46dd8b34802302040088049065a0cbc09a85d50bb600141c88693067904ae46b8a3a810300440248e9f04aa020425d832d026a04ac22381c1160a11fa0e0c21105960014311862113a21ca4346801f07c2244a095c01104aa08441658e9f065a04d42ed80050256328434685a90442089c2c789030c46111c2109177074a3dcc2e5829682573a7c12a89a50a0e048e10882cb0baa188c31089d10d1a1b3c25140818022012409a800501020cb419785d50bb612f41c88723122e0b7c63840818022012419682c7065e0d7409a85d50bb609fc00282551d3e084425e87230102145452c812305c61a34113812b03820a54473899509723a1409b8ff50a5620ac3de8339164632341e98ca28383001414b826d050d04ae69c8d448247020400880491d3e0cb413f936d0a2a16145974081802212f412a80491d3e0cb409a85d50bb602045e18fef0c46128a040c5db0baa001439180810bb61754002872301ff221425c40819e9612e2024c01104fe03fc094812b02460204930807b00f24dfc0fb84bb030201241c883ed12ee42945e540498476012438887888303096c6cd408181fe00440948a5903ee048c24a812b093e04d42ea85db000a0a5c04083eb04ce09b499689ab088e06040e0832107221a4c77280d3045e0ea46ac41c187d60cac11682588303042c13f825504b6088c108835d193e22ec52b88bf278226ec5934081852e07dc23d8011026a175413f80050302366c1c8833107da397c7018d3f010225dc0e041818baa095412d821104d20e1c1658d3f2736187c27086231c9503fe07f818107c2408a0c0c13501fe145400885d50bb610440c0829704ce12f46888231064235fc27981de8463096470882308303104414b8005097a415c0fb87231cde380c0c083911b35060682b84bd029a10fc1908f03056a08ac0c08aec887f09646628aec8823145413f800504aa096c25e905706421c8c2088d7f09a9104614b851504fe00147018221056a09c44b484d481ff04d400885d50bb6001408f84bd0e46188c07f841107220cac12c863308c6188414b89cd0841104607f81350bb617540028011097a1c8c208863108b63e7a208c005026a176c0088125023e) (ReplayFast.packedGroup 6 0x23041db417f82fe06c427481bb878a0a320bfc16711820a32091c00b023a00841c68393097600ac223817f024602bc28384a524a211442e88255068214dc5548c9c82ff1d041cf412380420e3425d844702fe002c0108447005612ec0dd81230ba20a2c10d4123879a129447a81228377141c0d8417f9afe3b3c17382e90ba205fa069c0050ac2034c1ad402b801604748ed800b004200ac1c9811d04760e3425d84470c2211ec1ae80050822027c053856108020ccc25284191dde06ec7c3441982ea2494014893b0dc510061c9833999c20e32199cafd04a90a367c389070672346c51d8d2519b6349c0f486b512ad00ae005811d23b610440058021072604741c683ed12de09fc223861106661294015807f232e1374146402b800a002c13f802107260e34208937f0c22111c25d896f023a0ccc25288f5066211ec1db88c10e06258c0b3802b06110cce9bf83ed08f60014248833300fe135c146c28d04a90cce28884bf0476261c273816700563b9c12a83410a6e1d4c199840121d218bc85f441180160a821e6c4e9076f0f644838c73169a349466d8d8515990ce65668ad31da22b42140c335044a2afa0efca2f00a228ea09bcbe700a22fba010c3cd0016008409480af020b21fc7504021865a077c1c384bb088e0f34005835d0eca254c08e82550422104405784cd120604145548021026d04162e8881d1272157a010c32d058e29b497e84e9150204140f482811812309c5fd8bef00420eec1db42818a5620ac3de833917ce0a045f9441183be0954108800b070e0f3443f814285034d045f241df879a0bd41ae8281093e0c8409480af03bd0fee0f88fa0879b09fc17a861108f60f3411d8ee707f50cce723840d0fc21f8c40187491cf23fac199901088033fec86f90dd21ce161c20043cd80160f321fdc7a701b61f1c73c884110861fa43ca88810da63f521e6c9df05424a448528b1912110f063a28fd50ade42621d4cd8f1fbd0e9e7ef8e4721310de684e8e471fc50cf6379813485bf3d547ad89231ea50b4e176807684db3dc429b426393a638e2116c2ff1ef906ae2be822c82670874968400b84da098c0d5800b026600241c6825507da0d244d9428d99c2034a0d5c26304da0c9c0058133070e19ac37986e70dda15f40048005051a16cc227922505a606ac0d884cd12220952169c0af1c750a362ab84a304a909b6005813484d33ef47a942638016063a115ccd51a9a336a112c1f112d5086e60e8c1f17ee300c5048c191df20fea008cd93002107f693582ca83033e041bc8fd28017188409982550266002c0c089d50719074e3b788f88287050c54041818266002c3a085d90ba6184411d8009000a0bd41c381d304aa08441658621030212f439385ab0e461a5477385530b02088429286c124ee07f48ea8f4d0d460f34018820d0f1a1d242cc86b883fb0cb44ca8f4c8303084416585d90ba61d0437584a31b9e06044e841d382660e1c00587410bb2002400284bb0ce6095431081d30df219cc1c382f504761b0c16f89a483a70844165849f0dd6128c11541379406284c13489d88017188c00540dd84da425a06dcf951e1d002e099844700121d6411d86210016074c25e825504220b2c06d92eb11aa0e34739869919c24fcc6cc842125ea0afc8ea84d10e0601dc2a18f3281b704cc00481d304aa08440058621088e37d411d835d05ea0e1c1938321074a036c16982110596242c02084cd03aa019c06e40db8596002425e810b0c421704274851504c624dc0fe81a7084216bc03b85fb051a1abc25c825d026e036c10d83c10752120c32b83b7210d07f6004833d059612f431084e904c624dc4868421150216bc1128d4f03d212e44dd813703f9074e0058621001204cc3ac81d325d6095410882cb06ba12f41c690d11b321a6421084d11c3e14dc54e84ae83a7002c310800902660e1c12a821105960e9c0e9838704220d7470f833d07531cc445883d119a90e9e10882cb001237d42238621074a12f43ac8da30a1a098c8bb84210b5e2c347a642638e2e098a1d2cf190b624e0c217433d8b6a2a0a005c0090266111c1ae84bb0016042c2508255067a43441d28ea10e620f5c35943a598ee353c2378c72867b127c250823b05ea0b7e0948321015e0b4e2f08ea0857f02bc02088b2857331dc53c8bdd26622f820fed32f17dd002e3ac835d00164bac12a90d10a6e31dc15c845103fa129215cc49918e507f629b8306801718843ac8df5070e1a6c00581fc84db391c7ee41fd84aa084416585ad08422084252855f09b610aa0a1cc1d17d239f460c400b9bea1d641c3869b05ea11ec310823b093a1244773825504220b2c2108fa904da060c196814303fa3f547c1800b212907f62018e471dda3f7c7b58fd71fb23f6c7e480331102013407681fd0d3d09b66fa87590d36188410882cb084216b4057896f09b2010c472861f065a0ae444e42699cfa2842131ce270a2906ee77385270c6e3dbc0dd91ff1cf108ce244847d215908c65eb805117c108be50b8051143908b6456867c8457274434d8944844b28145088a07142a1554509418f8012179a099c009026602bc6c9818f0bce00244568e0106ba00141c8839307da04d432786f319a21b9c81c8673136649441a48699169608920c7c1330c42188c004818f015d0896852851300c2)) (q (ReplayFast.packedGroup 6 0x177c2eb85dd002a10e40ca8e0304b64bcc5b7892d01f63e5c8d8871f03a501d600480a5000a01d2064c37b019113f632092f289ef40544d044e78d5237b2270c0df27ce012226ed11d2725136e002888b088a3ab414c44d98e1e1bda237c1d1192d10ee0d382a085e3364c1784233871a1b8c1c940bd817a08cc49840f781ee263220fc0050f8a448201bc03726fa11ba05dc0ed005e161c3a388030c8a20d4710886f083e02ec21d41fd83fa01121b7d39706de23841e583c91611135e38a871d0df1010e092804289ab152c2a38db31b391346226802089870024150446d8a4211b225fc1bf24c512be0f58689070635aa24cc73b245e370a242c5b1247912060f6854d02b111fe00a82a088f3113460e8c1b15022dcc7cd8c1883b711e40ed8cda88f307cc6a444778916391a237c0370415110e0189388884f113400544079e920cb21ffd06f1e1209347e743bd9f1a093476f439f8e6e0cda184cf431db209347ad42dd888a105c75242619b7e039c0628760845338245b9414384c2050c02341af8b2e0c1a0a1c005028609840fa80450142038c04d81af0ac2263449c85210f6a1bf41148761122e2aa48528b7b16e108a61148b5c84c301141ae8143035e0984196834110fe0ef2130c1af0286011418482dd0dfa13a41ae832d05b60d049aa90a515520982184c2dd035e001c48b91a485bb0cb417a804501aa0e4448b82db04da42940c98fd31e1a376c81740c3818622220a1c143054106be0228390828700140228391065a0b741a08d94825f0c24841803d1f0103d60fa8d81035d0326226840708ee2a7c0f58c66808b050c097839f089a179c022838d019207d4670844d1b0236fc12a81af0b4e0d2437886eb01e9032609780c908e6050c1cf838d19c24bd4022889c873f01140a1810486bf16ec13c4143889a005402282a0825f03240028045025e047c09289c2825f04bc0648321008a11340a1827f0bce0d7c82b82d3000e2d9c91d8d81127d0d7e0a180c90642011417a849f0c31050e09783c3070e050c12a414183ea06bc08f8125088504be022887f05420e1c1ae839e808b011400280c90082038c0728ff30282077404d856107190116064804504aa03940718387089a0f0c40f88130bce38049f5861e808b032407180e5086e0c841c3800500820954022881f11ca00a468487890976415a022c25501c6039421b82f5000a010411d80d504fe02942f58299025e0114472821f044e3a9423d8e3707fe09b4835849f09be1bf446084271cb20d7a1f8d1c31afe14421d2cc7305c3045c62f428784ea05cc9aa418b98e6317c08d8a9a82ef151c2a5898e819305dc9dd80c882ef14dc06483f102ee08ec226825519c20d240c585e7089a1bac378846e83173b9c06a8e1f057103261c6825508f2001c196838707e205dc22688ad1c02032411c800d002e006497a91f505e635ec6c083b0819309542268e0108920e94456832d05ea0014062821f2476062c06482f300520a1c1d180a101ca263446e84b71dc212ec38184f3169610fa0c5c01f05c2062a23cc3f11dd605da23bc1ed03e62a62237c44901e90fc60bb83c3889a0052199ce07029a0ccc0ee439f889a0fc41838d33098e0cdc1cf81eb18110e7e1838d33066e1a9c60487d7198d0c1e6368c0c82f334b42e38d2882ef05e40bb838705ea0f0c07280e304760354136832d057211ec30d8b0d097a0e7c4e342b9874e036c6eb8e4700ca42420bfc6d522d505e61e1817701ca038c12a820102f2087c796417982ee0e1c1e180e501c609541008299065a35c40bf80570bd505de0bb83c304aa0d74226838d21a20ae467083490a6e2aa45ca87ab08421d0c18386fc82ef0a641e180a50146039412a820104760d74226838d21a24fcc6708223069214dc4c685eb02f205dc69f93cf0b7610843a186fd0a1e11ec052827f18be3aec08b850087870f0c1c38255054221fc0a1c21102850f0e150887f0573095486885370d79061e2248186850321f414082b9078511b6530835a88d712d44b244678db223fc85c445ba1621b5c859444ba5e62dd2221cb9b1e6d10fe58e80dd9bf20372218c57512662d52215c87f12b201da214c5d10531109e22190088833021422585bb11ed10460368426879b3e04843848521050f163bd8fd4877b429448a4087810e10ba1dbc90f15c90e7e0428d710746257a199c085074625c453042e98e4612e2173cf0d205e012c8418f0d23ee422a16fc4df11810ae65fa83bf160d0a362bb874a85030ef41e1426d91da360a112cc6900a2320a10dcd251b863412102d32d172e09ec36484de837717ac6df417f83ba35c449441238bd6039a037c3350449012619a828103d228c2015d089216642c483687b120b10086037802b00424e82015c06f005612ec010847b00920e341f6823b0216002c1ae93f3057e21fc10282b8809300ac010800b04aa0124150406f80420e4a015c021071a12ec015844700160474091817f015e100403787411be501be8cb8d9306ba06ec25288f508f2156432f8d5304da2aa403741bb899a02bc1f6835d09d2067c2e583430f7606ea0bfc00b023a00841c9823b005618441ae817f0e821bd4274850b1da6252416f417f8246002c08e802100560e4c11d835d02fe086c0b983af21a23a847c3873107ae10a432c85888437) (q (ReplayFast.packedGroup 6 0x9c23980c1018e46b411e40c7862a0322060c42d235a06e2013c5b3040607d40138075235a03044368ea904f249dc7638d7703ba003c00b92f32376127c46a8ee105b612dc0be40c1804e01d48d680c1025a142c45680c717c61f0a063c0c503ea080c38f8007056e11b40a4885901cd0306013842d0182031a096c0c5004e01d40fa842d0b66080c0b88bd5189e1fdc16140c79ada07d41018c4f0fee2f548d240c1804e01d48d6842d047a009c03a88ad0a1603148d6842d1ada313c05089391f32470c6be83910a4d009e01384390bcd009e0fa842d0b6621b47548027025a06a44088df10bce00549c9825b12a2031c28680c107d6344c22588451b8a03ec45e911e804f16cc754886d004d10b62be8e7b0b660d349ea43f796da50321a6c5dd13ed0ace39e87331a5506de0368b55036e168c148803709ea10c210ac2f5072505a6126804d0062110c105916d226a05a40f4878b0e6a377c7e3405784220b2c9bf805500ae24e20e5c44d0016096a059cb090166306203dc55d05d10086250849f092a01c40208e0f042a005c03e807900f612ec05781a10252008435f878907ee04d412c834d27e62b7417e8b8a804304a40d08079000a01c40058021056615fc0e5844e87ef1c3446c8e870a7e307a10ac0410159072e74d844482db072c233845a80571bf467180bd119600aa0a3c1a70df901c610a8e41028e01c473084831aae3942038cdd3028e398404680711c6208540d38e41007e0d949c58791109e05b43688fb4842b02340388e41028e0d946e9803f1cc238c472a848927161e44427816d0db238e20a3c2151c6a0c9c0a34215842a4b1c16543eda73209f21f2cfdd1eb20a44858435b9e6a0d6c0518dbe876f064426e4141808e36046df814086df117c4dc81a8853f456c036884c837301141c940878372021c14f41b983720c8404b84d7008a0704512839105b638ec2d98b97137212ec9198f7283733a840dc83e511a106e604b81c10da2289425d82f501aa11240dc8b0502d62d120dcc449144a296425d82f50b82113406a8eef0cba2d147dd81b919b50a7e0e08d81012e135c22688ad038212ec919802711ea129423984571b8a46f41f692f519c20a7c1db836f18a1021e04b85b10892021c76e8701085a11a48a443ed808a22e21f2c09709ae08f219bc44d066e29aa11ec04504b50706226823d1c0207040fe83f5077f0e441f68ddd136224aa11ec3c3038311ec06a825b15ba3b9c124818b85ea0ae204bc097093e305c4fd412f831631da04bc09704220b2c022812e83730f3c5ab88c916c104be10882cb025e38541c9412f86920e4204bc23d0a16025c128804507d6070204bc23d012e142c1c98391000e14b419883ed0f860d141a582ed0e4a11ec24f816b025d025e2858a59089a11ec2e080d50892025c11f8a7306f627047c5852d15aa2e0204bc09720ea41f478581b920e508f61df83c3282608f44a0849f06290efe226801504a10ee61c9935b008905f60be8ae2876b0ed41bf838519710ed655b8381155d0cde5d68bab174e07b44e042b38d7e01f41a18648837f4acc43b415b876a056c1dc81be82b72ac41df82b302b60e1c59091c107ca0cdc432415b965247040df8865076a0ee41f283bf06ba056c513844d16ee0fdc2248cbc82b7017c0ad819100a10f9639c81be877f096c56e8b28876b2ce45a691c10236294a159cf7b05662cb41da8b1685670ee41e58c54837f470459c8caf077e317c2948b5302d600140df85dd0e821b9431241bf90ca1cdc59c8caf077e317c2948b53037e0f940038ab9066e2c841598219186d0ace0df8b39195e0efc62f88650e6e05ac1f28ab9066e2c841c3852916a64f446f6882723220014224825119a6248410882b30fbe4fb21f2c1bf16ee2194517844f099630dc2fa8ab9016e2ce465783bf18be1cdc0b283e51bda0cdc69888271642335c8c88387259a22f2265cb39195e0efc62f873725a208745908337157106fe5bb88650e6e260459c8caf130a14a45a9899716523794295864f09962ae44688ded1bc620ac41385c10ae221a43fd88170dfa26d427486870d0a457c2d1925519b214145a38f77037e493c2248cd2899714ac3278de516ee219459c81e7195e05944c089850a522d4c0b58997145e002437e84e90a5e4ae48f988270e0e17bc2f88571102e457c316865309962d1c2828cd88a5737944328ab911a2139a294c529278a2ce2294c3d322fd149e197832b0082069c9214525899a172c05742499d7e2e2a106c57900620c4c124820c8a47367c73c8e2126a61ff46b441698ade09340b4451b8ade09340268442884f109c00a440b8ae6102a289c5690b32211c8ab431d863a23cc6f4439793460e5c3d087cf07bd074e56e81d304fe50320e9c1d311b1136e91b91a683a7074c194825b09b6142428581d3125a0cbc33586ef0dd2144c788851b09d208f45af8faa8a3718cc4bd8b9900324bbc17945139e2221c2288c005110a3d2a26dc25b09b513762458efe89b723440e9807507322b7478e9073184a3dfa21dcadd2819074e03a8125023e074c37e8e19064a0764052863104b2136c22741d980ea0a820e9c075087506560028b3080eb002405280470012029403a86f109b901d60028009166201d400480a503ea039c88e86eb1b0207646df88d5000a) (ReplayFast.packedGroup 6 0x38f4121804b005e18bc246856b0cca388c4304293940e1f5c758425f86e204f439b81ed23de1204415810b0f7a21a4152829314010626345837103da341c751825f14162c2450081290312283c27691ef10561ef4434829283130dc47518b0903da1a2c6838a0b02ea141c1dd84e308ca06242288a0d12f247ba1ddc6cd140a0eec6dd41899d462c24283817509c611942288a0d03124c8c36c94071029104e2098e4888c703f402093bf000a066c0d08d090cfe052c0ee4415808203f493084630159104e72184150ada11cc2094415882a1d1c3f08da71bed11ce3a387e11b4e215c6af4415882610546bc40f7834e127c07b44058aee10148cc87e30a762012237c03905a9105628f851d082911b68ce8bfd1c1511ae4c58c7488d3252c30541ef83de315a19cc0c1072107ce56b910f16b5062e0c58bb519aa062c19c81f3089a29bc06485191a1d0ce62268d0c83e707cc0f58ad6831730fc12d82550782087411d80d503160e3215ec6710cd609c2073c4670082039a0a9c0c5043a0e1c8d289af057902ee0f6813f0d121cd473b84b124da20ac413804d10d21fec09f868903da12c40a9873517da1f2c463926d0c5a165401780bb1bf50c36110830c80db0ce412d402780da009a07cc06d01f1119e0368972847b01b411e414180da050222ec06d0a49107e036841e84c301b4130414380da050a22dc06d08d5034e03680d2888701b42e5443b80da24e221cc06d16dd10de0368642886301b4530442d80da35c2210c06d1dd1102e03689d087fb01b44c643f780da264a1f7c06d0e4d0fae03688e487ab01b447543bf80da23a21d8c06d116d0eae03685ac873701b4454438980da1f0a1bec06d0d750d96036845c86c301b42c140ef80da03ba080c06d02010d7e03684c0869b01b421041dd80da077211bcadd066e096422684cd069a1d646fa8237046a180c3ce80ad00822b74838843b06fa273c6ec832e869b1d042ec85d320e210ec4e7807d189e21b415a8ccd0d86260a19bc337002e0fda19bd071122a273c73d857d02690cce4f8843a83cf3e048448181210611dc7e9419989f6079c443918f033105a67b58f851f1a3b7c88281688227044c7c0430d9e26249a17fc06d13650bde0f5926485df3c6c0aa8f8e85833f7c14790b484ef2c347d540f780da03da00fcfb31915003e007801f04ed0a4e661931f06d50a3633586710aad07260628005039109de34186fe84cb168c20542078036322a01ec44d00124cd201ac6ed0dde3c6c78680351e1e44341038f171dbe122c01e840d0fd61e547868f251dd900d678686ed1e36081c01a420997b62f8427c84eb161220e45ef4207851e3bb201ac6ef1e2e3c3c1038f0d0e1e3bb401a84a1041100d67768f0f0a96099478a80fd05ca3bb418582ff1e163c2401a93a91b3a0d0c12a8a9684cb3bb423e8fc125b60bfc11d8add214a46e478442098cfa313431f8f091e2a0bfc7e042079e1a1bb478d82f51dda0a3c1728f0e80031f343e791330f220824103853500020992131c06d03424e6c34082b5086e118a0fdcf931775074618582f7061a3db20e4c26705820af410f87191142359c1d841bf8bba13da0d4c2670756073c0df418da0fe0a2482840998c0636e2038c045098501b60c68e4107d60fbc71c8e1b27363934036927726ca09dc72e8d8b0b3a15cc14983eb06ca374c01b843107a631fa036c3ef07d64e6c7268e4104fe06a40388d8b007201b4146818301321d8c3c98e4106ca0bba0d4ce3907d6056c748846e831b0ccc12e81c903a207ec131808d03520a5c0c6433384ba3904038836504c6374c6c5839b00d61e4c3b1928f03060a320c6cb09031a36a2177c39b1ba50bae37486ef09450b9e5268af500be27a2165cfad00be245215fc4d1089d0ac624390ec852b1c2440d428d87d6056c71c42579e020b9a125c28d080906360c68e38840717d415841b98e6a18720dbcf0b20e641d483e93e91011064e1a080348107020c445842e81ef03dc81140ab81564a44057417d8a16142449640f9839a07140ea8d71068646f417540f781f203dc1f041718aea06da04bc6f3012d05ae03882be82cf01c4462406f86be496a024c06f0091019e0338017889a005a096c00504220b2c3a08d1e819345f466340c7800a0f52060c20315d902162be8f74808b11341508017052d009e0228388802f009c00b83ef085a08f2013c085069a031c04280c107ea009c21684491cf6360406491c302d61acc06140c98b82021c26a813115ba0c5419b8af516d60f3c06140c7810a03041fa8d81004e10b417a8e01018605ac8e18e97010e0e441978d11046d030e8418fd31e1a181c84540c1810a005c06283ef004e10b414a80e5115a030c7008807047a1314060852d214a070425e833305de0d8429b8ec881830fbc11e80c5046e313c0728295038212f41df8830810b005c2f3826704fe009c2168015010a145423d84911f4a059c8388fd3211e21d48454085804e179c00a8a59085a3afc00b826704fe03142e0808504b6030456e81928183420c7e98873211d0216773908920f6425c7ee81671b5a2ccc99083fd03f2134ca08878b0bda191412582c30c4e064c10e8de6802f005c4fb85e6802f0d34042842d0b6609e400b91ad1c0208e41fa804504ad02162e0842d24ee16cc13c80851d2e))))) (q (q (q (ReplayFast.packedGroup 6 0x1d400a80050c1a009406980e725e649ec06540e782fa386203ac055000a005404c80d3004a08ec03a825521a221fc0684075802a0154002809901a61824302866f0c1a0094979927b0516348403a40558132039c2a58055004a18345ca92a700b2001400a80d305e1039e00280150992190402ac005002a00943068b9501a6386455484e9034e348402a40d38cd619c426440998132096a068cd212819026604c80c1804a041204cc025002a016470c80f101322e5422e844f0eca03e40148aa917b101e601d89bf1fa900ee01f803b1f0501d6014820900ab08c4014c181020608b47b54025802a01d40e9802905420a6405384ff1cce18f48c380250ce20c9c19187051d4a3ab415e8338804b17440028393071a04cc9cd8ea5004a2262014c05503a60054014825519a101560e9801500520c9c1c68cd100ea4e9c150821d25e6048414c92bd059900a603a829903b2027c0538c6b03a6005402c800500f2034c014866b0ce219cc19192f300aa0e4453e834901820b342a8823500324b0c8d84055870e113c02a80d10579015646183ed00aa1112014c1d300f201d414c81d9013e029c00a800507260e34868806d04464bcc3da8029059a042424992bc81a7074c03a87651342434497988c280f3074c00a825507220b241c94055819e113a00ac01500aa096a033c1c71f860b0a02ac05500ce06c4069832d02fa142c03c84d91e9646c2069c05500ce01e4150887f06ba039a02ac14701a605bc02c80670a1604d426c9015065a05f4274835d097a46c40ea8511123e2aa402a416f80b204d437e40d382de001437e80d300fa067421d838d068615841a392f3014e1fe20cec0b502de1bf42748147011a019c1ae8059063a31dc699822f012a07bc63340d382de1bf4274806706ba0a6455480d282df016409a814780f213da033c079028e0a8403340cb85160622033c079028e041200ac16f00f2032c00a80671d7e2f62065c19d002a019c0658059048607540b581ac84ef066c0b9842a8487032c033801500b2090c02081a10042119a121c19d002a06b61bd89ca83470aec21c419d802a0e4a0b7c0150726032c0a3801500ce21fc37e84e906e63afc118413d856a0efa07ac53706820c52073c1b109d2034a065c01506f6039c033801501960e4c11b40e7802a0c7419d40cb8dfa13a43868067002a032c37e84e909ee0c7463b8941059e089475a859705823a52069c31d0461032e18e83730461019e00a839303a5005603381d300ce005400280cb0252034c3a084f723d612f42e985d910761c8c12c80e7224246c2073c7410346067437583890c0610e2069c059026a019c00a8add10fe2a2448a40cb865e019e03c806706420d7400a8059000a1bf4150887f202a068c0ce84f7098e24547d683ff214a0c2402f83eb1dda3c6c7868c5d2176113c06582dd1e0901e602c800a80cf0164005832d002a06c40be850b09d20d74150887f00ab2c34603401580b20054020832d065e002c37e817d161a13a4386835d1201005602c8079002a002c27b401580aa01e4069832d00ce016400a835d0a16039c14c809f02fa13a40028a7d0876208c852827681cf13a46c68aa90c36301a033c0d3065a01e402a80590dfa039c00ac01500ce22b418140e78bba1d046c9840681a701e402c813c80f3015402c832f034e047c0a3832b23ea1be43a0813480ab001407380f501a60cbc03c81a718ba17e402a878081a703d40738079038e073c02c800502de069c08f83210f0617e444580d282df039c0e381cf065a06b4284850b1e2103d607381d5038e073c020832d035a0cbc1a2817d0a1646c2073c0f501ce010419740e7800a039c07a87b5048605bc285852682df05340b79394848707740d0832e81eb016407a813d8016051a07ac059065a0d0c21d800b0df9039e02c814908761bf403a84cc80b307d407a80a5027a039c9ae8243111e48440ba8059065e19cc96180611e99016609e80e7048648440ba81f526ba01640fe867325860a4c030c0611d8237e2149c23b05ea035412fc3c10571016609e80e703ea4d74121921102ea0e4402c867325861dc202cc0f501c604f412180e7000a07d49ae8d09272a24ac02c424381ea039c0cd83fd03ea04f4071841f02df04a425e40e781ce097c25080e704be19a4121813d01ea038c04d80a103ea223c2188293071a0e4c15281dd02de00149518d0904463cd2152c13d27290a4e09e888f04b64e54073825f06f603d40528add01c607d43348431048604f495189f106ae004a12fc243027a1bf2121c0e701ea070407a80e303ea005c95380a5089a22b421880e7027a00140fa92a51a12113405280e304861b8c119837b15ba0cda121c44d090a0e341b1849305b1039e09e80f501c602940fa844d01ce449412188ad086206ac12f4243827a090c37e425f8a6e387c6374243800a04f40fa912501ea038c04d80a1048615840ee816f0f6a4a8c9b7823306a9090e07a813d03ea449405292bd071a0d8c22f853f1d4104f607a80e301360284285843b000a157425e40f5808e03d42858d6502820114062813d10fe06265ec8159950230646018375022d04f62268017115a1bac37988cd08ae0b4c5ec83b905f9012e4ec868b06e204f439b81ed140e062412f82930ef21ef443482a505ee0564661833f06d6) (ReplayFast.packedGroup 6 0x69c0cd802b0586118c04d836118ba3664013402b81fe0104449811f001604c40cd8275034e0104056816b00fe12d4015411f8082224c07f80050336068408f878303ba157403e8417244e113a08fd231071903fe05281a10336001444281dd008212ec449823301fe1a641c6811f007a222c2274233814a027c20a8e0704aa0e4207fc00501fd033e067823281531134054403f806600fc77642c98b92150444f42c58e6a39c2131c263172d0b0e0e282c4831f02940c740d98d96036214bc1d50585057e14b815e858b075420f42c3838a116a160c1fd07210af627d8120857705e460e42b9955a1e92152c82d11b50a4e197820912cd09ee924819884f30f3c5fe426f829e2ae408b8acc84c3337c55c8cd31f7230da129cbc722e1090e2df9098846f0c441858f80831f11340c742319fc642e484e8f5f119e145a117ce21213108b683f8f0b20e641dc2d186b08413010403840d984de0eb201cc03911f63bd40168f4680d301a406c41d981d63bfa0e9c0010241072e39c87351815071e1828ede83770b0484541ad9f023e7418882fb1fcd04c625083270262000433d41a385d629ea083c1070659067e17a813081f31a2407c4025804a42920cec32f065a10b41a182f2828b05140dd418f8002179a0c4c33d031d06068ea832c806f15d4148803682fb4d541304039807200cc01f8ed482df0a8494880a70dc1053e1ae825b11a1051e7f88a7707062ec2096c73f14e104ae31882a0824f1ba4377834c818f07d495280051a1206c409380c6824b1274268412194a62d445a6811b1671042639c81ee802711342ee8013015d03066a786aa8097284c501804b142102a600080ae8117040c390408182561e1c4f780811475021601080a9204501d639b805f070a12fc9824059864600d68688ee2804b128c11a40158b7e3f82008c2a3058a17fa000c00100220e4c009802500b20dec4f8808b1e15004e00880010726005437980350362000401284a10afa00441bd84bd189a2b744e5915125e6004a01ac0010022009401a837b046d00d600083930023016400a8001006a19cc00886e70ce219ac01284bd001608dc43888bd0d3204b417f4035800200543398025006a334419284bd22a221c44f8808480ab047437d403580020094060832900ea4a8c70c8011002a0bd408489f11552040c438823f00aa0b6c01a8add02aa29ac4468a6882132a2483d8fd11efe200483940c180ea38640008011002a19cc0128059072203048c384bd1b32364c1cd40c1802a0c8c03a800125e60d7470c802500b21d0401a87050116030455441039ed63e3c1478f8081170b2c26340758002004400a8673004a016437786e9034a067c266807506460e4470b8469087101d6008819f034a005437486ef000219cc25e8075011622f434c81a281170004438833280eb00543398025097a0ca400881a50dd21bbc338866b00b212dc0a6834d00ea0c0a008c0150ce6000401280110de606c46688325097a454443889cb010b2b7448a40118002005417a80250da2060c43f8a890022334419292f310fe3d3c7e8907f20e24194785802d072e45748288793172e1d8c9ba9076802306c42748025000221fc5b98c1d18060e8460c4001802a040c002801500221bcc2be81b12242048404292a7275204240128183028e0bd41938125000226f41a985b10446022a000c23b0da22584911905120e23f4400083de828f18ec2be84a10cf9048600a80110de64484090863f0cd246c2090c01500221b9c376834d07561bcc0d88085254e4ea4890857d000a155c2c6825326520c9c1c64085802a00443799121036215f402c80050109042600a80110afa1bcc02c8005021206c48908077010b16cc09086410f36246404286930b1a002c1ac4121802216cc00a857d0dce1bb4012800525e60bb413d8121069a17fc36f866b11a904862d9857d0e3e18ec186891882130054081c0110afa009402c8005020601047078109099a364c0b581d5029e048438f8723088a174c2274109802a040c0088059004a05ac090834b021104860e5842082130d441294103802a00442be86f3004a01643828103228a121448e41038396004202ad29f143d004602a8cdb00aa0054008867300b2012432784bb19be23646c88cd680ab01541ae825a80ab045c02a40f988262142078c41307cd039e2098c4a81a7104c3a840d188261e1204cc4130e15019e209883680ab0054008867300aa0164024837701921f5c434864f1a4a34cc5f6806706d612ec65240678b26345202ac0551341004602a89a101a2004404c8067155201f40d840679552034c0338025002a4af413d4067813201540128015254e4a7c892887f00fa4af413c806710960d8c4f8401181a6026402a8025002a235400880d1257a2aa413d827900ce4492068c02501a60622008c0d301a2009402c801110fd034601280d304760342069c0d3004a3a82069c25b01320054338805500b200943fa832725e62aa438280c1972e247204cc0c100aa005437786e9069a0264065c25b1f96095204cc0150dd206940cf80550a121bbc04c808f034e0d340658387069e0942065c3f704a9026602c80551342113a03ac025002a00145ca85b706de13f42ff4055804a005400280990c121834302866f01a6015403a88d504f2032a03ac0550132)) (q (ReplayFast.packedGroup 6 0x5c17a8045097a011c13f82a10146021c9488dab10f601ea023cdeb238630ac0e18d810aa21efa022c01d040208ec00b82f504420a34441815b1cd9007600b82f5003a09fc023823d04b60c8c02281a9010d011e4ef8047003a005c226808b0142026c67e8ac11682221c41587bd015a030465b82670352303c16382db04224ef464840c1854e09ec8aa409b81820284023809b015a36f2060c0a1003a022c00b844d1666001ca0440ad84761134539409b8142011c00b844d01360284045844d002e00744cc87f31666372c02340a18142011c00b80ad01ba4f0402840ad99be028611d88d10142165c00b8a59008e02b46f684e70c2e2a1436a8294815b2964224829d260e3a8c74185f31575028602380171fe2165c52c80a100a23a0c14a8ac481432aac08d93068117011c00b844d01161cec0508a590182032402887d910aa4f0408d80ad1f5e0b1436a8a9481831cec52c8aab243620ac416886910aa337c2cb80c10e1206e2050c047002e03745558017008e022c00e80dd14b21cec13f921b105a21540748a65070a25fc67f80a1018a0ed2074ca8f058a2b0a06ec38106fe31ec0b091e2818b17d41ca873b24363a0c41382452322205c1018efd055a06f412e84251d9e493466c40a1910e20a442f877d09f60f1c15381990d6e05943e480e92366171404681e122221eda04dc37f1c8a296a045c047089a08ec00b8a730116026c66e8ea302362d9204dccfd0236351a045c44d14b62bbc7518ac0808f336c00b8047011608fc52c88b50fb22154224821b1775022e045825b008b11343a1801d0476005c00581fd070e0014022829904aa026c2f58227030e03942f583eb04fe0df420c869b1b2e12ec1298b1e813700740fe804501460394071800b05320c8c12a9291064e0e1c11d827f002e0bd400c810104720fb48b78a7b07e211ec06e408b889a1d0c00e80170546031400281c91b5a096c00581fd064e011414c82551f02039415b821f024604041be82710cea1454129818b238a425a023c44d1a45007622680471a46112400b804707b6007452c8cdb0f4a17cc6824047802e0074023808b14b2026c0508279183d028600b8a59003a011c045809b14be046c5b4409b824213ec1e982b88117113418f8a591556486c26988290e0e17cc42f808b013619542248c048137112459d408b8892339a023c44d002e33742268c1b008e1134695404787a20af48f1401d8116005c5848047183e13ec00e8c028117011c226808a808f11348ce4017889a0654023809b002e0004137919d0452054c15d839f0236382c5f34017802e0284005819503ea05f45548ea08143005c0b981950282009c3dd832300c1026e00b800b008e0bd406a8fe11e36426c2bd8ca9009a428a00bc0010136005c0ca8ea0813706547754017828200040ca844d0136028400b819504de0bbc094881f02ce0ff40a584bc81432b848468001032a1134236409ba33a022e1378e0b023605e200bc195002e026c154808b031e063204dc141032a063c226800120fe467404586db1805022e000818f04ea41fa00bc25b002e06540238001057e41fa023c141032a011c5bc844d031e000483f919d022e382c601404783060bd400582c1008e11ec0308323201615941ff81d9011501860058142808f0b040308046812f047c8d8406184760b04030800501c6028404d8a7d087501860fa921126ba05d45a58061012d0b06013814084eb113413a42bf889a08a2157cfa507310a762268a5b14a21e7c52a428384de0a06086812084eb305413f846c83971cf40e58c0c84af10f43f88efc846700142f58044841315d410741e387e61f5c434836a8383069c020849f12cd06be2b7871b0a76198a088cd6308ea0caa01dc03b041d043e965810f02222c6a0d5c2090761066e00582a081bb048404580dd032232520c0d165041d04160f19284819f033c929804d020905ae005829c820b1ccc1f18f21266612bc344856b1cf2161c328883d0e921d1c41a8545107e17dc04c40ff84de3354685811719aa0e0c68740979a16335404b81168013001c00440cf83d63c7c027409795b62ed2043c15b1c9d002e0058007810e001c12d408793be2b74003c449002e03fc21380cf020a06041dc8097010e0cb424a81c1000e07f41ae844d0e02137c23c819b0505025e003816b01fe0ee40fe8097122e429470f8bb4812f11342138e0101fe07f40828d11019e05ac00b83b9097a0c8470393eb0469001e067816b01fe0ee4003809717c60e220c0c0ff03fa0e4c21380cf089a1bac360810501fe07f41ae801705ea060423d81c103360a0c60d8915035e32ca0cdc0b318022ee41d48597024234742778d228303033c0b58427089a1b0438b88ad01fe12f40a691b11e2206020b5c0ff0581047e5f18390820b000406740ff884e033c373844d0842005c02c83ad0002035407f81ab071a0a0423d834904ad03fe067844d0de610842be85e500020bd41938673097a12cc82084f3087d033e22683c30bcd01c60388104818f383460940ad8702165c2ad83f90e121a92024c8790f460aba015c0491f5a0c1c25680b709c21da441687d91d5e013c6044027804e00ac25e40278342069c9528005004e008423881290942033c15f4027825212840d3819b014a031c1ea8149004d00ae25d8131000a) (ReplayFast.packedGroup 6 0x322a00dc7370ff64644308934f1dfa10f4035858b00a6006c71e80d70a264a6c806405d81aa336c7578cde809301641378049186e336c06292d1026608446458e7d19bd016666d80d5174a09bc03a8cde8093337406a8cdb1302261413785f5016e0fa40f88e7701c20b5c7c58f270126209c419805b00ba46448d388790b4a01ac02c807300921d7a02cc0f101a625f402c8798809302dc0b28163009105f60be8c188087029c021415f8c22072a0adc0130541005e38f8016829b004c7ae4145909605060099208823b004c08e413d838a067209cc13d046904d60a28aa4810313a404040b384fe09da054c573076d000e247800281274edc9f3408b823e077200ec08b003901de7738fd5213a3c3c18986652696083200ec009012e002409a8013012600742be800b000219cc3798139123202bc03b815f06e6126c83d80a9016504e60098e00826b004c09a40938012025c09c8001001202bc0a0814d03a603fc27c91e91eb2024c06a414d80020024057813902fa002c5488f4e8283004c0c441398012002c12d8add16e5049e5db80511a4a195c69340d9856a09c2061c1e5000202bc06c812704fe030a06cc1270ce60c8c3358671238621ec06c81cd0301049e09386c3004a002c0008141027202bca048299072609540d483af1d4a073c0c386c3075e073438f8e19092e12e2093c00b035600040a0813926de06b40939291053209f42a8838b046a381a093c1ad035600040a0800b02b606d40058699029a049c08f8c3882b700040cc823b02724dbc0ad81e6836b4a4414c83ed04a906b61c6800102724dbc9168e068357000405741a9861e319200ac0152135012e0928514800f001c025409d800e0272055c0070155021600380848057001c0154189800e0622040c0070101066600393e482df001c0fd4005800a05ba0cbc0070829065600392e681070014041418f800e0b9a02bc00700ad00860038020831b001c0ef418b800e13820c3c0071239060600282e8826b001c09a417d800e2d8a0bdc007088505d600384cc82e7001c7d64167800e44e20b0c007120905560038d8c82a70014442414b800e1dca0a4c00724c105160038334828700143bf4141800e4dfa09dc005099104e600383e08253001c5d74123800a1572057c007015d047e00381f6821f001c4f24101800e2872079c00713cd03a60038a4281cb001c51d40e3800e292206ec007147903560038a2e819f001c50440cb800e291a062c007089d030e17a8086818309fc04340bb850a06040eb40b1a61a1392054d0410afa004c2f2403d802613da012c0b10152009400989a10c0200f41af8001089a0f843a0920900aa0014337850f00264a4414c825504b609f40c98d7e816306fc054402580261d049048001089a4dfc0588013023a0092058c013089a023402a84e90e8248242238bbb07f627e202ac01300a9014e1f4919110163bf43f88053112a4c8c3cc80d301e61d32056c37f240902960f5804f0fae21a440787790fba494c02f80ce8147010405840a18026268204ecd2514763124433409b85ea19ea04bc5e70027111c009409187821e9c2cc884110861fa43ca840d042e3f52009c0130117002c12d4071a15e425c78b80332142248c84b401380162b740048b7300162b7422689f900162b745dd808b05ea002c56e8bb300162b7430880130122053c038401383e209a495b80130ed20a945e0408b80162b74124800b0c46188412c837d07de4baa038d07520fa248c8394061835a07447bf831706023f9202cc13902761d32023c2b11f01005e38784b3086d001e00380470542016402380e3014a005c07281ab1f0209bc786815500e1016602380a5002e0f640458061093a124c02389f3002e04c40008393071a0164003809b068e088c15082330052038c0728365272e10fa030c061008e27cc00b8393071a022c22692bd0196025c23f409b93e6005c7714061808e27cc00b8393071a022c02c8005043208740308de0812f011c04e80a3011627cc02c8007000a01841ad83fd044605ec3f7407184de0484038810d05c1022e00b88d90892011c0038429002e0ee402386d104fe001c116407184de0a04639406182920512023c08b00c201c40238007012e026c0284097808e01840038097013713a437e4097808e0004038826f089a348c00b8c730e7a065c09040618c9e01c400b844d01161124750826f03b603243ed87d30fb21ffc8c8885500c2045c6398d251a0a086c1e484af03c62eec64d8ce104ae310a030c08b089a0182045c071002e476203dc10f03e501c666d826f002e317c2268cdd03da39dc41387fb232220ac3dc80710662300c00b80d511b2112466f89851302334c24c89c113be33841308c3705120a1477e843d036a02ec3f84071840e337a023c047002e2362023c04700e23e8c6d84071800e09d48464047802e0e92022c0330819007633485e2802f01c400e804700b219ac339801705ea011443d815b01850116038801d008e01143398423012d01c600e8047008a19cc25e84a711a206da030cd23022e3372023c061008e002c0384061803a011c00586fd01ee0184023c01d008a0cbc023800708921bf40e0887f08f1011e00e80170526001c157404584aa001c0228aa905323a82022c23d04b60e1c00e80590cd619cc003820110a6))) (q (q (ReplayFast.packedGroup 6 0x17c78640a7801e423c1478fe2814b040c0078e95051e486202ac05f00a9028613f887f02ce2aa204ece21013310d401b4095891e03fa02dc0f30b8e016a03fc01d10fe09fc0d54005800233fc0008369195a0dfc5df889706ba0074007807f000a30b2049c00101c5001674c800502560d3a044c31b030a1b5c12580d10c5618a404c4007800e031a042c0071835020e00382b28103001c31a407f800e05e203bc007032901d6003846a80e7001c0644071800e382a035c007233901a600391b480bb001c3a1405b800e043a02cc00715cd015600380e880a7001c06e404f800e2bba025c0071a85007e005900b214a082c3c587b325b609543d38f0f003e40c2024cf411fad01160248041014e011402582f50ce60e4475380c080970e4c022c0490082029c4ba808d008a29641bd8f7f0506001c9cb8c5f1d9231dc11285190191011600e85050dfa0e64249839306f64cb47858f7f26be0184764818f008a001c52c8c5f019201443ed8501163646240804049803a000405540458322314201ec007030d00de00380c4806303b4054402b90ae133c2044027801600e400ac027002a0c647a88027002a0c644ed8027002a003c18c85172105009e01382310262003c56e802b0a2e3c3a015c007001e2b7412d8bbd10fe23ec28b800f16aa1e343a4878f10921e4c3ad878b0fda12842ba90990c2600ac84985a3006e05c420885cf030645a484b402ba13241cc71f841d21221d1c0fc804d26a635a47108e2b027e055c05c80690a45009e43f88fb001e15d476c83090416340c7a94015801e009c78780310056425c36a801521264e041479082802b003c013802b212e1b547878031002a15c432780bb20aa00f47a98ba122ba492c3c5878f0a7215042d0859f0e8e2124330854f0e6a38fc2e884352122388402680f9083500f637e80ff017a03f402085bd011200e40a4815518f2020c08881a102a61484131402b804e3c3c007802b1ea64574016c78b0e8e001c0629091086a08ba015c031001e15c40d3814b010a424c13f85a3041e1e3c4248ff72105009e013802b034e021413f82e4805721fc1724027802a03fc013848907ca0b92013c03f002a003c2b8864f008200ac24480bd01fa005c013820f0f1e21240b686fd14ce429c03f8039032e41ec3c0825106cd009e013800e8057005407f4027851e422200ac47b093e125400a803f004e008413f8460804f003c2b8840d08c21f9c14883e5109e05fc7ab4015801e15c43278f0f212e425401886d50c5a01dc332907310c61e5410480251741003e007887f15fe0052007caff001e01047f0909b002a0b4413f802505ea008483f900705f10096013804104fe4c4c554400f801e42d200fc38f12f9003e7c78fe1001e426c7f0899105a1003e18b908c800f007c1ae8025000e349422380e5001e341405c802b029a006c6a788a704dd00ae07290a50422310c77e87ad23221dac3e9802b024205f4082402b803e30641ae80011a4e0ecc00d4007800e2eec00f835d004b045c00d400f801e056a00fc00713d9004e7f08fd30dae3f8a007c00f06ba0094003844704de006c08b8d2701ca34940b7872d1a09003e007847b0026184400f8f0b20e641fc83e90750ae601143f1874915ba39e200fc00711a1003e0128007029e3c2c007907b045609bc08b816e801f053c00384e910b6016413780ad0319001e12d800f003e009411d800704a602bc025827f163d001e009800f0072111c003870506ba023408e803d24a217440168aa9244e00aa01ec00f003e009411d861109e201c2003c00f04aa015c274844706ba0234009803d087605ec05a82b5028208740168aa90e56001c04a8049181100f60078447002600e400f8025023a07549f9838d097a12d4714918b0b721564644813c8073009c02080aa803f096c092825b001e0d74012811d0476184425d84d10926100c13780710036020408b8d25022e26b469380a51a29003e007844704b60d74009801f0ba20a2c6d8401f802621fc00f801b001e111c12d835d0072004c80581410e56053411d86111822033c60c8015183e02e40f7872f007a0a7c7ec400f888e00e400f86030476004c308827f001e0a6c135842f002a00f47ea82651fb100f62df8f5311fa424a00fc01f04b60d740098e8f088e17440b58db0803f096c00f80a100360154092803d01fe13a4000812106ba04c40a18a330796044a00fc61104b6047411d801f00a6016c0e181cf09a212ec09280ef05be01c200fc25b003e134425d812508aa06c200fc611023a08ec00f807124a213c200fc4e90026007c4e28611088e096c1ae801f01fe006c0c681db024e045c04e8d251886341402781350bfa1f4c123821280b71454129807080a734f427288c100e10126046802502124c940f7402d80260a6200fc02d04fe007a016c02d04b60d746d8402d802606ea00fc23b0e9d006e02c823b01aa01242238cd30172336c0f8801d1302261402e882b104e20b4434876922f24adc016826f00b6337c00d8c3700a6051400f4053809226144c0801d19b603540f8844719a602e411d805d104e20ac434882d0ed24adc8bc802d04de016c66f801b186e100402489851302007466d80d503e2111c66980b904760174413882b10d220b43b492b722f200b4137805b19be006c61b8e9d0f82) (ReplayFast.packedGroup 6 0xd401e8047005e07fc249849d0052013c0248033004a18e4440804d02ba248c08687e71cb216942e180410a05008607a8254802300ec00a804b0012003c02a856908f609fc01e802f03b600ac0108033009e08ec2c3840d04be009404887e10fd61f8c0a886130e8e1dd43a48e21017200e4008808d033500e601780530112010a00dc1210796006a012c055007a00cc6b487550e8e0272010c1db00360084039401f85ea007a00ec01d025d0036006812e8033006401c4013804a00e2003c0070025016e061812e806b0bd401a405980720bd4036405785ea196a02ac0071fbd014e0038dd080a30e1c097404f800e3f52025c0071ed501260038fdc808f001c7e74043800e3f4a01ec0071dd900ee0038fd0806f001c7f14033800e3f5a018c0071fb100b6151827c8053001c7ed4023864604ba010c9df022e04a428c805500b1007e03d816101020e74299401d83b602140af8307026e131c1cf86a72582302200bc033113e1b542a086b0802338849a98d9f01722fb43b3818a801b12740618514800f007400a8007001a008a003c017000e00540084007803e003c2ba8005002e001c006812f002a0cb485283ff13b60ef40758565007602a43c98b1d0fd212740d1803708de105c18481750469007e0078017000e003400a8011025e0a8414c9291065a030c85283ff13b60ef42b280eb01522c7402b849d1b2e29ec02181a50271005e00389de8023003400b83ff049a071a003c25b0016003c00a823b00220bd403c87a90f261fa46d380071e1d00666cb8037097a38b40d28f3f0882105c0a981dc800f001c11d801105ea01e43d487930fd2002c0234007a1320044006832d0c9e0064046823b05ea01e43d4878d0e921e4c3ad878b0e8e15d41ae80072121006611d8019003e145c76c401f803201e400882f50476340c3d440199e1e004411d82f500f200b43d44017801a3722008c12f002a00a4006c005002204bc00b835d001600643278131001a00844ed400d93be003400b800b0022006467081b30262193c1ae812f000a007c010c31702d1007e00283cd1d750066008801f025d005e00880050091004600882f5000a0b942b2401193be003412d825500160c8c110857f002e0b8c6e6801104e63a2c9454017801a01dc006825b0646002c2bf825506424a4414c92c51186036415a840b00ba1bf401884a90079003600b802113e6006400683f4803f005418e4019802a00140108017025e27cc03c831d003e116400c81928043005c4f9804b04aa003623d812f11c60d040bb92f1004203ec803800d0351012e00a80050476005c09792db009e0c5c7c1401793e6005c1c8834107e9005e4f9823b0642002c191826d05ea001401d87910f9e213c12a857f0422014c0288e95070e0014190832305ea2bcc586810711ce192c14b936d178638bc00b825d072a012c000805d006e04ec1a6404b83b6084401c811f01160fdc05a872b00ba0aac368804b07b90146028803880a700e423d8051809e0014230800f074e036c1bc9091035e29d435081150d3a18ac05f404f800a3ae2025c7ad232220bc3e9921b086601ca024c015025e08dc7bf831706d9011e16a800e807f19cc09740399886311461b811b04dd00ae6a78083025a33da013c0390541005600a8047000a2b7401580490b7e50347879135004e146a015c01515ba3bb47e8804707823f547eb8587009a114c03180278706006a00ac047002a0014085835d001604c4013800f04da3f8c7ee8dd124263bb47ea8fd7007e00ac24486b10b0e01343f087eb0fc617342a085a10b46167c3a3875d0e92185479c93510b2e1a748fb852300c6019c25581e90eed011e0028fdf004e2b741214015803a003c07b80151fae3f7c7768fd51e86013423787e10e8e026441f404189b63b12018c00505ea4ab40008086804b14140184023865201840974021848223cc02340079ad201940f48e631c424d4c73c80b90d1244c43b380de800b09fc03f809710fe09fc057800f00fe00142e3800710fe2aa413f802311220a1c32f93550f560e8c64480b10042040c0348493093a4224002800f051e0f5c0124023800e21fc554807d04fe0554020802301fe124c24e82050063023c01b40058062001c03f80a1026227c456e825b028e001453b40318206008c01882f50052012c188803513e1012e011810300620bd40148fd3006a23c2011c00710fe040c554800f00fe09fc025804f00460a3c7918fd4809f36dc2a4865f26f23cfc01b404b8206003c1e6828f078900c6003800f01fe12742498025051e420c4ed8e46804b3f4c7ea8fdd00623f6a003c87f04fe02bc0038021063a11ec00780250026171c13780ab00a50096012835d001e01fc13f804b09d201ac02880708097012c007807f00e1012e012835d001e01fc025805b15d60e74027404b80fe012c065811b0125012e0038021004a0d7403c831d08f6029c007807f00de012c02882c901563f52037c007004200941ae807903060c7423d800f073a02ac7ea8fdd0fca103a012c00700420c74007807f04fe0cbc03a402190fe09fc010400790fe2aa403e827f004a001c05180bd01fd0096003887f155201f413f80a100820094051934d01fa044405981a11472048c41d806f019a0772003c00f00fe09fc05280068157003c14790831c8e)) (q (ReplayFast.packedGroup 3 0xa6402180030046322402380eb0152012400c844b0059000e0c18037000e123c001866719da046c69b400d8096013c0088009001e006c011819b008e010c07580a9001a012200dc04b009e025401b40138136015c01b4011802200040098025003641c2012c6d1001209fc01f86fd0532141401240138022004c013813100020a0c0254027802a0044009891b00420852009c6d108f60024007827f0336011401f86fd047600dc14c8505004e0154027807904ba399c12a824b080a00c410880130c5618a435080e702310046008803a804b399c1164011802a004448d82150012003c02a85690042012c11d847b00b2) (q (ReplayFast.packedGroup 2 0xe4f9805100020054025800b001e0d74002804f0006008c021804701d602a400e40038002013c01e800b001e0d740028037002e0072000c14f0076000c10a891b0022001c0cf80010025001e02580210136000400f40038022000c00a819b00b6006a001c0150012402c0278011001e012c00682a1013e) (ReplayFast.packedGroup 1 0xf402a8003000a277c127800100be001a000c001098d001e000817280070004001800502b1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29985 : (runProg 6 (evenMask 217) (s29985,get4 s29985 0) p29985).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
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
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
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
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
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
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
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
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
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
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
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
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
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
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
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
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  intro h24 h38 h76 h82 h88 h94 h96 h100 h102 h104 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29985 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3688,(R (R Z7244 u82 82) u94 94),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4785,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5362,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u127 Z2837 127),Z6236,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z232 65),Z3881,(R (R Z7511 u24 24) u88 88),(R u65 Z232 65)⟩,⟨Z1081,(R (R (R Z4943 u38 38) u76 76) u102 102),Z1081,Z1081⟩,⟨Z2143,(R Z5573 u112 112),Z2143,Z2143⟩,⟨(R Z3017 u124 124),(R Z6450 u94 94),(R Z3017 u124 124),(R Z3017 u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4204,(R (R Z7763 u98 98) u116 116),(R u65 Z447 65)⟩,⟨Z1294,Z5072,Z1294,Z1294⟩,⟨(R Z2373 u38 38),(R (R Z5789 u38 38) u102 102),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3233 63),(R (R Z6768 u68 68) u94 94),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,(R (R (R Z4517 u38 38) u96 96) u102 102),Z669,Z669⟩,⟨Z1412,Z5214,Z1412,Z1412⟩,⟨Z2594,(R Z6028 u68 68),Z2594,Z2594⟩,⟨Z3458,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3745,(R (R Z7290 u82 82) u116 116),(R u65 Z29 65)⟩,⟨Z950,Z4831,Z950,Z950⟩,⟨Z1891,(R Z5399 u112 112),Z1891,Z1891⟩,⟨(R u104 Z2888 104),(R Z6310 u98 98),(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨Z284,(R Z4042 u124 124),(R (R (R Z7535 u24 24) u88 88) u99 99),Z284⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R Z4976 u76 76),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R u108 Z2178 108),Z5633,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3082,(R Z6562 u98 98),Z3082,Z3082⟩⟩,⟨⟨Z492,(R Z4270 u96 96),Z492,Z492⟩,⟨Z1317,(R (R Z5118 u38 38) u102 102),Z1317,Z1317⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5810 u38 38) u102 102),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3258 127),(R Z6817 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z708,(R (R Z4596 u38 38) u102 102),Z708,Z708⟩,⟨Z1471,(R Z5254 u112 112),Z1471,Z1471⟩,⟨(R u49 Z2705 49),Z6100,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3522,(R (R Z7119 u94 94) u99 99),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3799,(R Z7340 u116 116),(R u65 Z66 65)⟩,⟨Z974,(R Z4885 u112 112),Z974,Z974⟩,⟨(R u104 Z2007 104),(R (R Z5475 u38 38) u102 102),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u113 Z2947 113),(R (R (R Z6362 u24 24) u88 88) u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4106 u76 76) u112 112),(R Z7587 u94 94),(R u79 Z328 79)⟩,⟨(R Z1179 u88 88),(R (R Z5009 u76 76) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2300,(R (R (R Z5676 u38 38) u102 102) u112 112),Z2300,Z2300⟩,⟨(R u127 Z3153 127),Z6666,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4378 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1369,(R Z5145 u96 96),Z1369,Z1369⟩,⟨(R u49 Z2518 49),(R (R Z5869 u112 112) u124 124),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3292 127),(R (R Z6887 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4696 u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1507,(R (R Z5284 u38 38) u102 102),Z1507,Z1507⟩,⟨Z2753,(R Z6158 u116 116),Z2753,Z2753⟩,⟨Z3579,(R Z7176 u82 82),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3848,(R Z7449 u98 98),(R Z164 u36 36)⟩,⟨Z1045,(R Z4921 u76 76),Z1045,Z1045⟩,⟨Z2107,(R Z5535 u96 96),Z2107,Z2107⟩,⟨Z2987,(R (R Z6398 u24 24) u88 88),Z2987,Z2987⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4146 u96 96),(R (R Z7691 u94 94) u98 98),(R (R Z378 u24 24) u40 40)⟩,⟨Z1267,(R Z5048 u76 76),Z1267,Z1267⟩,⟨Z2343,(R (R (R Z5724 u38 38) u96 96) u102 102),Z2343,Z2343⟩,⟨Z3200,(R Z6735 u68 68),Z3200,Z3200⟩⟩,⟨⟨Z618,(R Z4456 u112 112),Z618,Z618⟩,⟨Z1396,(R Z5187 u112 112),Z1396,Z1396⟩,⟨(R u113 Z2538 113),(R (R Z5964 u68 68) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3375,Z6978,Z3375,Z3375⟩⟩,⟨⟨(R u15 Z759 15),(R Z4744 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1553,(R Z5336 u112 112),Z1553,Z1553⟩,⟨(R Z2800 u102 102),(R (R Z6192 u82 82) u94 94),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3632,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3704,(R (R Z7253 u82 82) u98 98),(R u1 Z12 1)⟩,⟨Z886,(R (R Z4790 u38 38) u102 102),Z886,Z886⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5369 u96 96) u112 112),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u127 Z2849 127),Z6248,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3902,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u65 Z239 65)⟩,⟨Z1085,(R Z4949 u76 76),Z1085,Z1085⟩,⟨Z2153,(R (R Z5589 u38 38) u102 102),Z2153,Z2153⟩,⟨(R u63 Z3024 63),(R Z6504 u94 94),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z455,(R Z4212 u96 96),Z7839,Z455⟩,⟨Z1298,(R (R Z5079 u38 38) u102 102),Z1298,Z1298⟩,⟨Z2384,(R (R Z5797 u38 38) u102 102),Z2384,Z2384⟩,⟨(R u63 Z3241 63),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z684,(R Z4530 u96 96),Z684,Z684⟩,⟨(R (R Z1441 u76 76) u96 96),(R Z5224 u96 96),(R (R Z1441 u76 76) u96 96),(R (R Z1441 u76 76) u96 96)⟩,⟨(R u49 Z2598 49),Z6042,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3467,(R (R Z7089 u24 24) u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3759,Z7299,(R u65 Z34 65)⟩,⟨Z960,(R Z4845 u112 112),Z960,Z960⟩,⟨Z1912,(R Z5414 u112 112),Z1912,Z1912⟩,⟨(R u49 Z2914 49),Z6342,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z294,(R Z4058 u76 76),(R (R (R Z7543 u24 24) u88 88) u116 116),Z294⟩,⟨Z1148,(R (R Z4987 u76 76) u112 112),Z1148,Z1148⟩,⟨Z2203,(R (R Z5648 u112 112) u124 124),Z2203,Z2203⟩,⟨(R Z3095 u44 44),(R Z6578 u99 99),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z504,Z4294,Z504,Z504⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5125 u124 124),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R (R Z5814 u38 38) u102 102) u124 124),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3263 127),(R (R (R Z6829 u68 68) u94 94) u98 98),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z4602 u38 38) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1493,(R Z5261 u96 96),Z1493,Z1493⟩,⟨(R u49 Z2717 49),(R (R Z6114 u24 24) u88 88),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3538,(R Z7127 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3813,Z7371,(R u1 Z90 1)⟩,⟨Z984,(R Z4903 u124 124),Z984,Z984⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z5484 u112 112),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u113 Z2956 113),(R (R (R Z6367 u24 24) u88 88) u99 99),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4116 u76 76) u124 124),(R Z7631 u116 116),(R u79 Z340 79)⟩,⟨Z1236,(R (R (R Z5023 u38 38) u76 76) u102 102),Z1236,Z1236⟩,⟨Z2314,(R Z5689 u112 112),Z2314,Z2314⟩,⟨(R u127 Z3164 127),Z6700,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4406 u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1376,(R (R Z5159 u38 38) u102 102),Z1376,Z1376⟩,⟨(R u113 Z2526 113),Z5882,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3320,(R Z6913 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),(R Z4712 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1511,Z5297,Z1511,Z1511⟩,⟨(R Z2774 u38 38),Z6168,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3595,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3860,(R (R (R Z7491 u24 24) u88 88) u98 98),(R u1 Z199 1)⟩,⟨Z1052,(R Z4925 u76 76),Z1052,Z1052⟩,⟨Z2116,(R Z5539 u96 96),Z2116,Z2116⟩,⟨Z2997,(R Z6408 u94 94),Z2997,Z2997⟩⟩,⟨⟨(R u1 Z411 1),Z4158,(R (R Z7696 u94 94) u98 98),(R u1 Z411 1)⟩,⟨Z1274,(R (R (R Z5052 u76 76) u112 112) u124 124),Z1274,Z1274⟩,⟨Z2348,(R (R Z5734 u96 96) u112 112),Z2348,Z2348⟩,⟨Z3209,(R (R Z6748 u68 68) u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z630 15),Z4466,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1400,(R Z5192 u124 124),Z1400,Z1400⟩,⟨(R u49 Z2542 49),(R Z5978 u68 68),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3395,(R (R Z6998 u98 98) u116 116),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z763 15),Z4754,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5343 u38 38) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2804 u102 102),(R (R Z6200 u82 82) u99 99),(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3639,(R (R Z7217 u82 82) u98 98),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3721,(R (R Z7259 u82 82) u99 99),(R u65 Z21 65)⟩,⟨Z917,(R Z4795 u112 112),Z917,Z917⟩,⟨Z1783,(R (R Z5382 u38 38) u102 102),Z1783,Z1783⟩,⟨Z2859,Z6264,Z2859,Z2859⟩⟩,⟨⟨Z259,Z3998,(R (R (R (R Z7522 u24 24) u88 88) u98 98) u99 99),Z259⟩,⟨Z1095,(R Z4963 u76 76),Z1095,Z1095⟩,⟨(R u108 Z2163 108),(R Z5605 u96 96),(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u127 Z3056 127),(R (R Z6522 u94 94) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z475,Z4234,Z475,Z475⟩,⟨Z1302,(R Z5091 u96 96),Z1302,Z1302⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z5801 u38 38) u102 102),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u127 Z3250 127),(R (R (R (R Z6797 u24 24) u68 68) u88 88) u99 99),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z690,(R (R Z4540 u96 96) u112 112),Z690,Z690⟩,⟨(R (R (R Z1445 u76 76) u96 96) u124 124),Z5232,(R (R (R Z1445 u76 76) u96 96) u124 124),(R (R (R Z1445 u76 76) u96 96) u124 124)⟩,⟨(R (R Z2645 u99 99) u116 116),(R Z6058 u94 94),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3493,(R (R Z7094 u24 24) u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R (R (R Z7310 u24 24) u88 88) u98 98),(R u1 Z38 1)⟩,⟨Z964,(R (R Z4855 u96 96) u112 112),Z964,Z964⟩,⟨(R Z1922 u102 102),Z5424,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2926 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4074 u76 76),(R (R Z7562 u24 24) u88 88),(R Z298 u102 102)⟩,⟨(R Z1154 u24 24),(R (R (R Z4993 u38 38) u76 76) u102 102),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2214 u44 44),(R Z5655 u96 96),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3125 63),(R Z6596 u99 99),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z508 u76 76),(R Z4306 u124 124),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1341,(R Z5134 u112 112),Z1341,Z1341⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z5828 u112 112),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3267 63),(R (R Z6844 u68 68) u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z722 u94 94),(R (R (R Z4608 u38 38) u102 102) u112 112),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1497 u94 94),(R Z5267 u96 96),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2732 113),(R Z6125 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,(R Z7136 u98 98),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3826,(R (R Z7399 u24 24) u88 88),(R u1 Z103 1)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z4910 u76 76) u96 96),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z2083,(R Z5519 u124 124),Z2083,Z2083⟩,⟨Z2966,(R (R Z6378 u24 24) u88 88),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z346 79),Z4124,(R Z7642 u94 94),(R u79 Z346 79)⟩,⟨Z1251,(R (R (R (R Z5027 u38 38) u76 76) u102 102) u124 124),Z1251,Z1251⟩,⟨Z2327,Z5706,Z2327,Z2327⟩,⟨Z3177,Z6712,Z3177,Z3177⟩⟩,⟨⟨Z567,Z4420,Z567,Z567⟩,⟨Z1387,(R (R (R Z5163 u38 38) u102 102) u124 124),Z1387,Z1387⟩,⟨(R u113 Z2530 113),(R (R Z5899 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z749 79),(R Z4724 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1515,(R Z5323 u112 112),Z1515,Z1515⟩,⟨(R Z2779 u38 38),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3613,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3866,(R (R (R Z7501 u24 24) u88 88) u94 94),(R u1 Z207 1)⟩,⟨Z1063,(R (R Z4933 u76 76) u112 112),Z1063,Z1063⟩,⟨Z2130,(R (R Z5554 u38 38) u102 102),Z2130,Z2130⟩,⟨Z3009,(R Z6416 u99 99),Z3009,Z3009⟩⟩,⟨⟨(R u1 Z423 1),Z4172,(R Z7729 u94 94),(R u1 Z423 1)⟩,⟨Z1286,(R (R Z5056 u76 76) u124 124),Z1286,Z1286⟩,⟨Z2354,(R (R Z5741 u96 96) u124 124),Z2354,Z2354⟩,⟨Z3217,(R (R Z6752 u68 68) u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z646 79),(R (R Z4480 u38 38) u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1404,(R Z5197 u96 96),Z1404,Z1404⟩,⟨(R u49 Z2546 49),(R (R Z5994 u68 68) u99 99),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3417,(R (R Z7044 u82 82) u99 99),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z767 15),Z4761,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1627 u24 24),(R Z5350 u124 124),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u63 Z2811 63),(R Z6212 u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3649,(R Z7226 u82 82),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3735,(R Z7279 u82 82),(R u65 Z25 65)⟩,⟨Z940,(R (R Z4817 u38 38) u102 102),Z940,Z940⟩,⟨(R Z1789 u36 36),(R (R (R Z5386 u38 38) u102 102) u112 112),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6292,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R Z272 u38 38),(R (R Z4016 u38 38) u102 102),(R (R (R (R Z7528 u24 24) u88 88) u98 98) u116 116),(R Z272 u38 38)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R Z4968 u76 76) u96 96),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2169,(R (R Z5619 u38 38) u102 102),Z2169,Z2169⟩,⟨(R u127 Z3063 127),(R Z6540 u98 98),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z483,Z4258,Z483,Z483⟩,⟨Z1306,Z5108,Z1306,Z1306⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5806 u38 38) u102 102),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3254 127),(R (R (R (R Z6803 u24 24) u68 68) u88 88) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z695,(R Z4550 u96 96),Z695,Z695⟩,⟨Z1457,Z5246,Z1457,Z1457⟩,⟨(R Z2670 u36 36),Z6078,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3505,(R Z7104 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3773,(R (R (R Z7317 u24 24) u88 88) u116 116),(R u1 Z42 1)⟩,⟨Z969,(R (R Z4871 u38 38) u102 102),Z969,Z969⟩,⟨Z1990,(R (R Z5460 u96 96) u112 112),Z1990,Z1990⟩,⟨(R u49 Z2932 49),(R (R (R Z6358 u24 24) u88 88) u94 94),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u15 Z309 15),(R (R (R Z4088 u38 38) u76 76) u102 102),(R (R Z7566 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1171,(R (R (R (R Z5003 u38 38) u76 76) u96 96) u102 102),Z1171,Z1171⟩,⟨(R Z2241 u99 99),(R (R Z5661 u96 96) u124 124),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨(R u63 Z3138 63),Z6622,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4336 u38 38) u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1362,(R (R (R Z5139 u38 38) u96 96) u102 102),Z1362,Z1362⟩,⟨(R u49 Z2514 49),(R Z5853 u112 112),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3271 63),(R Z6873 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4618 u38 38) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1503,(R (R Z5280 u38 38) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2743 113),(R Z6136 u99 99),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3566,Z7162,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z3831,(R (R Z7407 u24 24) u88 88),(R (R Z139 u68 68) u99 99)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R Z4917 u76 76) u112 112),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2095,(R Z5528 u112 112),Z2095,Z2095⟩,⟨Z2978,(R (R (R Z6390 u24 24) u88 88) u116 116),Z2978,Z2978⟩⟩,⟨⟨Z364,Z4138,(R Z7682 u116 116),Z364⟩,⟨Z1260,(R Z5039 u76 76),Z1260,Z1260⟩,⟨Z2331,(R (R (R Z5720 u38 38) u96 96) u102 102),Z2331,Z2331⟩,⟨Z3196,(R (R (R Z6717 u24 24) u68 68) u88 88),Z3196,Z3196⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4434 u38 38) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1392,Z5173,Z1392,Z1392⟩,⟨(R u113 Z2534 113),Z5938,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3353,(R (R Z6955 u24 24) u88 88),Z3353,Z3353⟩⟩,⟨⟨(R u79 Z754 79),(R Z4735 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1519,(R (R Z5331 u38 38) u102 102),Z1519,Z1519⟩,⟨Z2790,(R Z6184 u82 82),Z2790,Z2790⟩,⟨Z3617,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3875,(R (R Z7506 u24 24) u88 88),(R u65 Z221 65)⟩,⟨Z1072,(R Z4938 u76 76),Z1072,Z1072⟩,⟨Z2135,(R (R Z5558 u38 38) u102 102),Z2135,Z2135⟩,⟨(R Z3013 u124 124),(R Z6438 u116 116),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4184 u124 124),(R Z7747 u98 98),(R u65 Z437 65)⟩,⟨Z1290,(R Z5062 u96 96),Z1290,Z1290⟩,⟨Z2361,(R (R Z5749 u96 96) u112 112),Z2361,Z2361⟩,⟨(R Z3226 u94 94),(R (R (R Z6761 u68 68) u82 82) u116 116),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4506 u124 124),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1408,(R Z5206 u124 124),Z1408,Z1408⟩,⟨(R u49 Z2550 49),(R (R Z6019 u68 68) u116 116),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,(R Z7052 u82 82),Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z4775 u38 38) u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1631 u24 24),Z5356,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z2821 63),(R Z6226 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3668,(R Z7237 u82 82),Z3668,Z3668⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3697,(R (R (R Z7245 u82 82) u94 94) u116 116),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4786,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5364 u38 38) u96 96) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z2841 127),(R (R Z6238 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u65 Z233 65),Z3883,(R (R (R (R Z7512 u24 24) u88 88) u94 94) u98 98),(R u65 Z233 65)⟩,⟨Z1082,(R Z4945 u76 76),Z1082,Z1082⟩,⟨Z2144,(R Z5581 u112 112),Z2144,Z2144⟩,⟨Z3018,(R Z6460 u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z449 65),Z4206,(R Z7765 u98 98),(R u65 Z449 65)⟩,⟨Z1295,Z5074,Z1295,Z1295⟩,⟨(R Z2374 u38 38),(R (R Z5791 u38 38) u102 102),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨(R u63 Z3234 63),(R (R Z6776 u68 68) u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z671,(R (R (R Z4518 u38 38) u96 96) u102 102),Z671,Z671⟩,⟨Z1413,(R Z5220 u124 124),Z1413,Z1413⟩,⟨(R u49 Z2595 49),Z6030,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3460,(R (R (R Z7085 u24 24) u88 88) u98 98),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3746,(R (R Z7291 u82 82) u116 116),(R u65 Z30 65)⟩,⟨Z951,(R Z4834 u112 112),Z951,Z951⟩,⟨(R Z1893 u38 38),(R Z5401 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u104 Z2899 104),(R Z6316 u99 99),(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨Z285,(R Z4044 u124 124),(R (R (R Z7537 u24 24) u88 88) u99 99),Z285⟩,⟨Z1129,(R (R Z4977 u76 76) u124 124),Z1129,Z1129⟩,⟨Z2181,Z5637,Z2181,Z2181⟩,⟨Z3086,(R Z6566 u98 98),Z3086,Z3086⟩⟩,⟨⟨Z495,(R (R Z4278 u38 38) u102 102),Z495,Z495⟩,⟨Z1318,Z5120,Z1318,Z1318⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5811 u38 38) u102 102) u112 112),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3259 127),(R (R Z6818 u68 68) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z710,(R (R Z4597 u38 38) u102 102),Z710,Z710⟩,⟨Z1490,Z5257,Z1490,Z1490⟩,⟨(R u49 Z2706 49),(R Z6102 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3524,(R Z7120 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z3800,(R (R Z7343 u94 94) u98 98),(R (R (R Z87 u68 68) u82 82) u98 98)⟩,⟨Z978,(R Z4898 u112 112),Z978,Z978⟩,⟨(R u104 Z2013 104),(R (R (R Z5477 u38 38) u102 102) u112 112),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u113 Z2952 113),(R (R (R Z6363 u24 24) u88 88) u98 98),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4108 u76 76) u112 112),(R Z7593 u98 98),(R u79 Z331 79)⟩,⟨(R Z1180 u88 88),(R (R (R Z5010 u76 76) u96 96) u124 124),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2302,(R (R Z5677 u38 38) u102 102),Z2302,Z2302⟩,⟨(R u127 Z3154 127),Z6668,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4386 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1370,(R (R Z5146 u96 96) u124 124),Z1370,Z1370⟩,⟨(R u49 Z2520 49),(R Z5870 u112 112),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z6903 u24 24) u82 82) u88 88),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4704 u124 124),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1508,Z5292,Z1508,Z1508⟩,⟨Z2755,Z6162,Z2755,Z2755⟩,⟨Z3589,(R (R Z7177 u82 82) u94 94),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3849,(R Z7452 u98 98),(R Z165 u36 36)⟩,⟨Z1046,(R Z4922 u76 76),Z1046,Z1046⟩,⟨Z2108,(R Z5536 u96 96),Z2108,Z2108⟩,⟨Z2989,(R (R Z6400 u24 24) u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u104 Z383 104),(R Z4148 u96 96),(R (R Z7693 u94 94) u98 98),(R u104 Z383 104)⟩,⟨Z1268,(R (R Z5049 u76 76) u124 124),Z1268,Z1268⟩,⟨Z2344,(R (R Z5728 u96 96) u112 112),Z2344,Z2344⟩,⟨Z3201,(R (R Z6738 u68 68) u98 98),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z619 15),Z4458,(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1397,(R Z5189 u112 112),Z1397,Z1397⟩,⟨(R u113 Z2539 113),(R Z5970 u68 68),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3378,(R (R Z6982 u94 94) u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4747 u76 76) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5339,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2801,(R (R Z6194 u82 82) u98 98),Z2801,Z2801⟩,⟨Z3633,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,(R (R (R Z7254 u82 82) u98 98) u116 116),(R u1 Z18 1)⟩,⟨Z887,Z4792,Z887,Z887⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5370 u96 96),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2850 127),(R Z6252 u94 94),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z244,(R Z3974 u76 76),(R (R (R (R Z7519 u24 24) u88 88) u94 94) u116 116),Z244⟩,⟨Z1086,(R (R Z4950 u76 76) u124 124),Z1086,Z1086⟩,⟨Z2154,(R (R (R Z5599 u38 38) u96 96) u102 102),Z2154,Z2154⟩,⟨(R u63 Z3025 63),(R Z6512 u94 94),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z459,(R (R Z4218 u38 38) u102 102),(R Z7841 u116 116),Z459⟩,⟨Z1299,(R Z5084 u112 112),Z1299,Z1299⟩,⟨Z2393,(R (R (R Z5798 u38 38) u102 102) u112 112),Z2393,Z2393⟩,⟨(R u63 Z3247 63),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z686,(R Z4534 u96 96),Z686,Z686⟩,⟨(R (R Z1442 u96 96) u124 124),(R (R Z5226 u38 38) u102 102),(R (R Z1442 u96 96) u124 124),(R (R Z1442 u96 96) u124 124)⟩,⟨(R u49 Z2610 49),(R (R Z6046 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3488,(R (R Z7091 u24 24) u88 88),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z35,Z3760,(R (R Z7307 u24 24) u88 88),Z35⟩,⟨Z961,(R Z4847 u124 124),Z961,Z961⟩,⟨(R Z1918 u102 102),(R Z5415 u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u49 Z2917 49),Z6344,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4060 u76 76),(R (R Z7553 u24 24) u88 88),(R Z295 u102 102)⟩,⟨(R Z1150 u24 24),(R (R Z4989 u76 76) u124 124),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2204,(R Z5649 u112 112),Z2204,Z2204⟩,⟨(R Z3096 u44 44),(R Z6580 u99 99),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z505,(R Z4298 u112 112),Z505,Z505⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z5127 u96 96),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R Z2476 u40 40) u44 44),(R (R Z5815 u38 38) u102 102),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3264,(R (R Z6835 u68 68) u94 94),Z3264,Z3264⟩⟩,⟨⟨Z719,(R (R Z4604 u38 38) u102 102),Z719,Z719⟩,⟨(R Z1494 u94 94),(R (R Z5264 u96 96) u112 112),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u49 Z2719 49),(R (R Z6116 u24 24) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3540,(R Z7131 u98 98),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3816,Z7373,(R u1 Z91 1)⟩,⟨Z985,(R Z4906 u76 76),Z985,Z985⟩,⟨(R u104 Z2066 104),(R Z5503 u112 112),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u113 Z2958 113),(R (R (R Z6368 u24 24) u88 88) u99 99),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4118 u76 76),(R (R Z7633 u94 94) u98 98),(R u79 Z341 79)⟩,⟨Z1239,(R (R (R Z5024 u38 38) u76 76) u102 102),Z1239,Z1239⟩,⟨Z2318,Z5692,Z2318,Z2318⟩,⟨(R u127 Z3165 127),(R Z6702 u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4408 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1377,(R (R Z5160 u38 38) u102 102),Z1377,Z1377⟩,⟨(R u113 Z2527 113),(R Z5886 u82 82),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R (R Z6932 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4716 u112 112) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1512,(R (R Z5308 u112 112) u124 124),Z1512,Z1512⟩,⟨(R Z2776 u38 38),(R Z6172 u82 82),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3596,(R (R Z7191 u82 82) u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3861,(R (R (R Z7492 u24 24) u88 88) u99 99),(R u1 Z200 1)⟩,⟨Z1053,(R (R Z4926 u76 76) u96 96),Z1053,Z1053⟩,⟨Z2119,(R (R Z5540 u96 96) u124 124),Z2119,Z2119⟩,⟨Z2998,(R Z6410 u98 98),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z414 1),Z4160,(R Z7719 u94 94),(R u1 Z414 1)⟩,⟨Z1282,(R (R Z5053 u76 76) u112 112),Z1282,Z1282⟩,⟨Z2349,(R (R Z5736 u96 96) u124 124),Z2349,Z2349⟩,⟨Z3211,(R (R Z6749 u68 68) u82 82),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z632 15),Z4468,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1401,Z5194,Z1401,Z1401⟩,⟨(R u49 Z2543 49),(R Z5982 u68 68),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3397,Z3397⟩⟩,⟨⟨(R u15 Z764 15),Z4756,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5345,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2805 u102 102),(R Z6202 u82 82),(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3641,(R (R Z7218 u82 82) u99 99),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3722,(R (R Z7261 u82 82) u99 99),(R u65 Z22 65)⟩,⟨Z922,(R Z4797 u124 124),Z922,Z922⟩,⟨(R Z1786 u36 36),(R (R Z5383 u38 38) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2860,Z6272,Z2860,Z2860⟩⟩,⟨⟨Z261,Z4002,(R (R (R Z7523 u24 24) u88 88) u98 98),Z261⟩,⟨Z1096,(R (R Z4964 u76 76) u124 124),Z1096,Z1096⟩,⟨(R u108 Z2165 108),(R (R Z5606 u96 96) u124 124),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u127 Z3057 127),(R Z6530 u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z478,(R Z4240 u112 112),Z478,Z478⟩,⟨Z1303,Z5103,Z1303,Z1303⟩,⟨(R Z2399 u102 102),(R (R Z5802 u38 38) u102 102),(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3251 127),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z691,(R Z4542 u96 96),Z691,Z691⟩,⟨(R (R (R Z1446 u76 76) u96 96) u124 124),Z5234,(R (R (R Z1446 u76 76) u96 96) u124 124),(R (R (R Z1446 u76 76) u96 96) u124 124)⟩,⟨Z2656,(R Z6062 u98 98),Z2656,Z2656⟩,⟨Z3495,(R Z7096 u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3764,(R (R (R Z7311 u24 24) u88 88) u99 99),(R u1 Z39 1)⟩,⟨Z965,(R (R Z4857 u96 96) u124 124),Z965,Z965⟩,⟨Z1923,(R Z5427 u112 112),Z1923,Z1923⟩,⟨(R u49 Z2927 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z299 u102 102),(R (R Z4078 u76 76) u96 96),(R (R Z7563 u24 24) u88 88),(R Z299 u102 102)⟩,⟨Z1155,(R Z4995 u76 76),Z1155,Z1155⟩,⟨(R u108 Z2218 108),(R Z5656 u96 96),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3126 63),(R Z6600 u99 99),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z509 u76 76),(R Z4308 u124 124),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1343,Z5135,Z1343,Z1343⟩,⟨(R u49 Z2509 49),(R Z5832 u112 112),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),(R (R Z6847 u68 68) u98 98),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4612 u38 38) u102 102),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1499,(R (R Z5277 u38 38) u102 102),Z1499,Z1499⟩,⟨(R u113 Z2733 113),(R Z6126 u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3557,(R Z7144 u99 99),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3828,(R (R (R Z7400 u24 24) u88 88) u94 94),(R u1 Z104 1)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z4912 u38 38) u76 76) u102 102),(R (R (R Z1018 u82 82) u88 88) u116 116),(R (R (R Z1018 u82 82) u88 88) u116 116)⟩,⟨Z2084,(R Z5521 u96 96),Z2084,Z2084⟩,⟨Z2968,(R (R Z6380 u24 24) u88 88),Z2968,Z2968⟩⟩,⟨⟨Z349,Z4126,(R Z7648 u98 98),Z349⟩,⟨Z1254,(R (R (R Z5028 u38 38) u76 76) u102 102),Z1254,Z1254⟩,⟨Z2328,(R (R (R Z5717 u38 38) u96 96) u102 102),Z2328,Z2328⟩,⟨Z3189,(R Z6713 u68 68),Z3189,Z3189⟩⟩,⟨⟨Z576,Z4422,Z576,Z576⟩,⟨Z1388,(R (R Z5164 u38 38) u102 102),Z1388,Z1388⟩,⟨(R u113 Z2531 113),(R Z5915 u98 98),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,(R (R (R Z6949 u24 24) u88 88) u98 98),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z750 79),(R Z4730 u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1516,Z5327,Z1516,Z1516⟩,⟨Z2781,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2781,Z2781⟩,⟨Z3614,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3868,(R (R (R Z7502 u24 24) u88 88) u98 98),(R u1 Z211 1)⟩,⟨Z1064,(R Z4934 u76 76),Z1064,Z1064⟩,⟨Z2131,(R (R (R Z5555 u38 38) u102 102) u112 112),Z2131,Z2131⟩,⟨Z3010,Z6426,Z3010,Z3010⟩⟩,⟨⟨(R u1 Z424 1),(R Z4174 u112 112),(R (R Z7731 u94 94) u116 116),(R u1 Z424 1)⟩,⟨Z1287,Z5057,Z1287,Z1287⟩,⟨Z2355,(R (R Z5743 u96 96) u112 112),Z2355,Z2355⟩,⟨Z3220,(R (R (R Z6753 u68 68) u82 82) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z647 79),Z4492,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1405,(R (R Z5199 u38 38) u102 102),Z1405,Z1405⟩,⟨(R u49 Z2547 49),(R (R Z5996 u68 68) u99 99),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3418,(R Z7047 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z768 15),Z4767,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1628 u24 24),Z5351,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u63 Z2814 63),(R Z6220 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3651,(R (R Z7227 u82 82) u94 94),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3737,(R Z7282 u82 82),(R u65 Z26 65)⟩,⟨Z941,Z4819,Z941,Z941⟩,⟨Z1791,(R (R Z5387 u38 38) u102 102),Z1791,Z1791⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6294 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z275,Z4026,(R (R (R Z7529 u24 24) u88 88) u98 98),Z275⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R (R Z4970 u38 38) u76 76) u102 102),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2172,(R (R (R Z5621 u38 38) u102 102) u112 112),Z2172,Z2172⟩,⟨(R Z3068 u124 124),(R Z6548 u98 98),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z484,Z4262,Z484,Z484⟩,⟨Z1307,(R Z5111 u112 112),Z1307,Z1307⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5807 u38 38) u102 102) u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3255 127),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z702,(R (R Z4592 u38 38) u102 102),Z702,Z702⟩,⟨Z1464,(R Z5247 u96 96),Z1464,Z1464⟩,⟨(R Z2671 u36 36),Z6086,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3506,Z7106,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3774,(R (R Z7319 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z970,(R (R (R Z4872 u38 38) u102 102) u112 112),Z970,Z970⟩,⟨(R Z2001 u40 40),(R (R Z5462 u96 96) u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2940 113),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4098 u76 76),(R Z7567 u94 94),(R u15 Z315 15)⟩,⟨Z1174,(R (R Z5004 u76 76) u96 96),Z1174,Z1174⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5662 u96 96),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R u63 Z3140 63),Z6628,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z517 15),Z4348,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1363,(R Z5140 u96 96),Z1363,Z1363⟩,⟨(R u49 Z2515 49),(R (R Z5858 u112 112) u124 124),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3272 63),(R (R Z6878 u68 68) u116 116),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4620 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1504,(R (R (R Z5281 u38 38) u102 102) u112 112),Z1504,Z1504⟩,⟨(R u113 Z2744 113),Z6140,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3572,Z7169,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z146,Z3832,(R (R (R Z7408 u24 24) u88 88) u116 116),Z146⟩,⟨(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R Z4918 u76 76),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1022 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2096,Z5529,Z2096,Z2096⟩,⟨Z2981,(R (R (R Z6392 u24 24) u88 88) u116 116),Z2981,Z2981⟩⟩,⟨⟨(R Z374 u24 24),Z4140,Z7684,(R Z374 u24 24)⟩,⟨Z1262,(R (R Z5040 u76 76) u124 124),Z1262,Z1262⟩,⟨Z2338,(R (R (R (R Z5721 u38 38) u96 96) u102 102) u112 112),Z2338,Z2338⟩,⟨Z3197,(R (R Z6721 u68 68) u98 98),Z3197,Z3197⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4436 u38 38) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1393,(R Z5174 u112 112),Z1393,Z1393⟩,⟨(R u113 Z2535 113),(R Z5960 u68 68),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3357,(R (R (R Z6956 u24 24) u88 88) u116 116),Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),(R Z4737 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1520,Z5333,Z1520,Z1520⟩,⟨Z2792,(R Z6186 u82 82),Z2792,Z2792⟩,⟨Z3618,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3878,(R (R Z7508 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1074,(R Z4939 u76 76),Z1074,Z1074⟩,⟨Z2136,(R Z5568 u112 112),Z2136,Z2136⟩,⟨(R Z3014 u124 124),Z6442,(R Z3014 u124 124),(R Z3014 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4186,(R Z7755 u98 98),(R u65 Z440 65)⟩,⟨Z1291,(R (R Z5064 u38 38) u102 102),Z1291,Z1291⟩,⟨Z2364,(R (R Z5750 u96 96) u124 124),Z2364,Z2364⟩,⟨(R Z3227 u94 94),(R (R Z6763 u68 68) u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4508 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1409,Z5207,Z1409,Z1409⟩,⟨(R u49 Z2551 49),(R Z6022 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,(R (R Z7054 u24 24) u88 88),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4777,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1659,(R Z5359 u112 112),Z1659,Z1659⟩,⟨(R u63 Z2824 63),(R Z6228 u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3680,(R (R (R Z7238 u82 82) u94 94) u98 98),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3701,(R (R Z7247 u82 82) u94 94),(R u1 Z6 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4787,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5365 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z2846 127),(R (R Z6240 u24 24) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R (R (R (R Z7513 u24 24) u88 88) u94 94) u99 99),(R u65 Z237 65)⟩,⟨Z1083,(R Z4947 u76 76),Z1083,Z1083⟩,⟨Z2145,(R Z5583 u112 112),Z2145,Z2145⟩,⟨(R u63 Z3019 63),(R (R Z6494 u94 94) u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4208,(R (R Z7766 u98 98) u116 116),(R u65 Z450 65)⟩,⟨Z1296,Z5076,Z1296,Z1296⟩,⟨Z2380,(R (R (R Z5792 u38 38) u102 102) u112 112),Z2380,Z2380⟩,⟨(R u63 Z3237 63),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z677,(R (R (R Z4519 u38 38) u96 96) u102 102),Z677,Z677⟩,⟨Z1414,Z5222,Z1414,Z1414⟩,⟨(R u49 Z2596 49),(R Z6036 u82 82),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3463,(R (R (R Z7086 u24 24) u88 88) u99 99),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3756,(R (R Z7293 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z952,(R Z4838 u96 96),Z952,Z952⟩,⟨(R Z1894 u38 38),(R Z5412 u112 112),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2907 u88 88) u116 116),Z6326,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩⟩,⟨⟨Z287,(R Z4050 u76 76),(R (R (R Z7538 u24 24) u88 88) u99 99),Z287⟩,⟨Z1141,(R (R Z4980 u76 76) u96 96),Z1141,Z1141⟩,⟨(R Z2187 u98 98),(R Z5639 u112 112),(R Z2187 u98 98),(R Z2187 u98 98)⟩,⟨Z3093,(R Z6568 u98 98),Z3093,Z3093⟩⟩,⟨⟨Z502,(R (R Z4280 u38 38) u102 102),Z502,Z502⟩,⟨Z1324,Z5122,Z1324,Z1324⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R (R Z5812 u38 38) u102 102) u112 112) u124 124),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3260 127),(R Z6825 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z712,(R (R Z4598 u38 38) u102 102),Z712,Z712⟩,⟨Z1491,(R (R (R Z5259 u38 38) u96 96) u102 102),Z1491,Z1491⟩,⟨(R u49 Z2707 49),(R Z6104 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3525,(R Z7122 u94 94),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z88,Z3810,(R Z7349 u94 94),Z88⟩,⟨Z979,(R (R Z4899 u112 112) u124 124),Z979,Z979⟩,⟨(R Z2029 u99 99),(R (R (R Z5479 u38 38) u102 102) u124 124),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R u113 Z2953 113),(R (R (R Z6364 u24 24) u88 88) u98 98),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4110 u76 76),(R Z7596 u98 98),(R u79 Z334 79)⟩,⟨Z1181,(R (R Z5011 u76 76) u96 96),Z1181,Z1181⟩,⟨Z2303,(R (R (R Z5678 u38 38) u102 102) u124 124),Z2303,Z2303⟩,⟨(R u127 Z3162 127),Z6672,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4388 u38 38) u102 102),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1371,(R Z5147 u96 96),Z1371,Z1371⟩,⟨(R u49 Z2524 49),(R (R Z5871 u112 112) u124 124),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3317,(R (R Z6906 u82 82) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),Z4708,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1509,(R Z5294 u112 112),Z1509,Z1509⟩,⟨Z2764,Z6164,Z2764,Z2764⟩,⟨Z3591,(R Z7180 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3854,(R (R Z7489 u24 24) u88 88),(R Z167 u36 36)⟩,⟨Z1048,(R Z4923 u76 76),Z1048,Z1048⟩,⟨Z2110,(R Z5537 u96 96),Z2110,Z2110⟩,⟨Z2990,Z6402,Z2990,Z2990⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4154 u38 38) u102 102),(R (R (R Z7694 u94 94) u98 98) u116 116),(R u104 Z394 104)⟩,⟨Z1271,(R Z5050 u76 76),Z1271,Z1271⟩,⟨Z2345,(R (R Z5730 u96 96) u124 124),Z2345,Z2345⟩,⟨Z3203,(R Z6742 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z621 15),(R Z4462 u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1398,(R Z5190 u124 124),Z1398,Z1398⟩,⟨(R u113 Z2540 113),(R (R (R Z5974 u24 24) u68 68) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3380,(R Z6988 u94 94),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z761 15),(R Z4748 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5340,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2802 u102 102),(R (R Z6196 u82 82) u98 98),(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3635,(R Z7215 u82 82),Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3718,(R (R Z7255 u82 82) u98 98),(R u65 Z19 65)⟩,⟨Z888,Z4793,Z888,Z888⟩,⟨(R Z1736 u36 36),(R (R Z5371 u96 96) u124 124),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2852 127),(R Z6256 u98 98),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z247,Z3986,(R (R (R Z7520 u24 24) u88 88) u94 94),Z247⟩,⟨Z1093,(R Z4954 u76 76),Z1093,Z1093⟩,⟨Z2155,(R Z5601 u96 96),Z2155,Z2155⟩,⟨(R u63 Z3036 63),(R Z6518 u94 94),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z471,Z4225,Z471,Z471⟩,⟨Z1300,Z5085,Z1300,Z1300⟩,⟨(R (R Z2395 u102 102) u112 112),(R (R Z5799 u38 38) u102 102),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3248 127),(R (R (R (R Z6795 u24 24) u68 68) u88 88) u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z688,(R Z4536 u96 96),Z688,Z688⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),Z5228,(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2633 113),(R (R Z6048 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3489,(R (R (R Z7092 u24 24) u88 88) u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3761,(R (R Z7308 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z962,Z4848,Z962,Z962⟩,⟨(R Z1919 u102 102),(R Z5417 u124 124),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u49 Z2920 49),Z6346,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4068 u76 76),(R (R Z7556 u24 24) u88 88),(R Z296 u102 102)⟩,⟨(R Z1151 u24 24),(R Z4990 u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2210 u44 44),(R Z5652 u124 124),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3097 u44 44),(R Z6588 u99 99),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4300 u112 112),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5129 u38 38) u102 102),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2477 u44 44),(R (R (R Z5816 u38 38) u102 102) u124 124),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 Z3265 63),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z720 u94 94),(R (R (R Z4605 u38 38) u102 102) u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1495 u94 94),(R Z5265 u96 96),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2727 113),Z6118,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3542,(R Z7133 u98 98),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,Z7375,(R u1 Z92 1)⟩,⟨Z986,(R Z4907 u76 76),Z986,Z986⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5509,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2961,(R (R Z6370 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z343 79),(R Z4120 u76 76),(R (R Z7634 u94 94) u99 99),(R u79 Z343 79)⟩,⟨Z1242,(R (R (R (R Z5025 u38 38) u76 76) u102 102) u112 112),Z1242,Z1242⟩,⟨Z2319,(R Z5702 u112 112),Z2319,Z2319⟩,⟨(R u127 Z3166 127),(R Z6706 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4410,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1381,(R (R (R Z5161 u38 38) u102 102) u112 112),Z1381,Z1381⟩,⟨(R u113 Z2528 113),(R Z5887 u82 82),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,Z6942,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z747 79),(R Z4720 u112 112),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1513,(R Z5310 u124 124),Z1513,Z1513⟩,⟨(R Z2777 u38 38),(R Z6174 u82 82),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3598,(R Z7198 u82 82),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3863,(R (R Z7497 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1057,(R (R (R Z4928 u38 38) u76 76) u102 102),Z1057,Z1057⟩,⟨Z2121,(R Z5541 u96 96),Z2121,Z2121⟩,⟨Z3001,(R Z6412 u98 98),Z3001,Z3001⟩⟩,⟨⟨(R u1 Z415 1),Z4168,(R Z7722 u94 94),(R u1 Z415 1)⟩,⟨Z1283,(R (R Z5054 u76 76) u124 124),Z1283,Z1283⟩,⟨Z2351,(R Z5737 u96 96),Z2351,Z2351⟩,⟨Z3214,(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z634 15),(R Z4470 u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1402,Z5195,Z1402,Z1402⟩,⟨(R u49 Z2544 49),(R (R Z5988 u68 68) u94 94),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3399,(R Z7040 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z765 15),(R Z4757 u96 96),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5346,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨Z2806,(R Z6204 u82 82),Z2806,Z2806⟩,⟨Z3642,(R Z7223 u82 82),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3724,(R (R Z7264 u82 82) u99 99),(R u65 Z23 65)⟩,⟨Z934,Z4798,Z934,Z934⟩,⟨(R Z1787 u36 36),(R (R Z5384 u38 38) u102 102),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2870,Z6280,Z2870,Z2870⟩⟩,⟨⟨(R Z269 u38 38),(R Z4006 u96 96),(R (R (R Z7525 u24 24) u88 88) u98 98),(R Z269 u38 38)⟩,⟨Z1112,(R Z4965 u76 76),Z1112,Z1112⟩,⟨(R u108 Z2166 108),(R Z5607 u96 96),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u127 Z3061 127),(R Z6532 u94 94),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z481,Z4242,Z481,Z481⟩,⟨Z1304,(R Z5104 u96 96),Z1304,Z1304⟩,⟨(R (R Z2400 u102 102) u112 112),(R (R (R Z5803 u38 38) u102 102) u112 112),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨(R u127 Z3252 127),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z692,(R (R Z4546 u96 96) u124 124),Z692,Z692⟩,⟨Z1447,(R Z5236 u96 96),Z1447,Z1447⟩,⟨Z2658,(R Z6068 u99 99),Z2658,Z2658⟩,⟨Z3496,(R Z7097 u98 98),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3765,(R (R Z7312 u24 24) u88 88),(R u1 Z40 1)⟩,⟨Z966,(R Z4858 u96 96),Z966,Z966⟩,⟨Z1977,(R Z5443 u96 96),Z1977,Z1977⟩,⟨(R u49 Z2929 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z300,(R (R Z4080 u76 76) u96 96),(R (R (R Z7564 u24 24) u88 88) u116 116),Z300⟩,⟨Z1167,(R Z4999 u76 76),Z1167,Z1167⟩,⟨(R u108 Z2219 108),(R (R Z5659 u96 96) u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3127 63),Z6608,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z511 u76 76),Z4310,(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1355,(R Z5136 u124 124),Z1355,Z1355⟩,⟨(R u49 Z2510 49),(R (R Z5848 u112 112) u124 124),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3269 63),(R Z6859 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4614 u38 38) u102 102) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1501,(R (R Z5278 u38 38) u102 102),Z1501,Z1501⟩,⟨(R u113 Z2738 113),(R Z6128 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3559,Z7159,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3829,(R (R (R Z7401 u24 24) u88 88) u98 98),(R u65 Z126 65)⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R Z4913 u76 76),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116)⟩,⟨Z2086,(R (R Z5523 u38 38) u102 102),Z2086,Z2086⟩,⟨Z2976,(R (R Z6386 u24 24) u88 88),Z2976,Z2976⟩⟩,⟨⟨Z353,Z4134,(R Z7651 u98 98),Z353⟩,⟨Z1257,(R (R Z5034 u76 76) u124 124),Z1257,Z1257⟩,⟨Z2329,(R (R (R Z5718 u38 38) u96 96) u102 102),Z2329,Z2329⟩,⟨Z3194,(R (R Z6714 u68 68) u82 82),Z3194,Z3194⟩⟩,⟨⟨Z579,(R Z4426 u96 96),Z579,Z579⟩,⟨Z1389,Z5166,Z1389,Z1389⟩,⟨(R u113 Z2532 113),(R Z5918 u99 99),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3351,(R (R (R Z6950 u24 24) u88 88) u99 99),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),(R Z4732 u124 124),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1517,Z5328,Z1517,Z1517⟩,⟨Z2783,(R (R (R Z6180 u24 24) u82 82) u88 88),Z2783,Z2783⟩,⟨Z3615,(R (R (R (R Z7205 u24 24) u82 82) u88 88) u98 98),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3873,(R (R (R Z7503 u24 24) u88 88) u99 99),(R u1 Z212 1)⟩,⟨Z1070,(R (R Z4935 u76 76) u124 124),Z1070,Z1070⟩,⟨Z2133,(R (R Z5556 u38 38) u102 102),Z2133,Z2133⟩,⟨Z3011,Z6434,Z3011,Z3011⟩⟩,⟨⟨(R u1 Z426 1),(R Z4176 u112 112),(R (R Z7737 u98 98) u99 99),(R u1 Z426 1)⟩,⟨Z1288,Z5059,Z1288,Z1288⟩,⟨Z2358,(R (R Z5747 u96 96) u112 112),Z2358,Z2358⟩,⟨Z3224,(R (R (R Z6754 u68 68) u82 82) u98 98),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z648 79),(R Z4498 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1406,(R Z5204 u112 112),Z1406,Z1406⟩,⟨(R u49 Z2548 49),(R Z5998 u68 68),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3420,(R Z7049 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z786 79),Z4770,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1629,(R Z5352 u96 96),Z1629,Z1629⟩,⟨(R u63 Z2815 63),(R (R Z6222 u82 82) u116 116),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3661,(R Z7234 u82 82),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3739,(R (R Z7287 u82 82) u116 116),(R u65 Z27 65)⟩,⟨Z948,(R Z4822 u112 112),Z948,Z948⟩,⟨Z1871,(R (R (R Z5388 u38 38) u102 102) u124 124),Z1871,Z1871⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6296 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z276,Z4028,(R (R (R Z7530 u24 24) u88 88) u98 98),Z276⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z4972 u76 76),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨(R u108 Z2174 108),(R (R (R Z5623 u38 38) u102 102) u124 124),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3073,(R Z6556 u98 98),Z3073,Z3073⟩⟩,⟨⟨Z485,Z4264,Z485,Z485⟩,⟨Z1308,Z5112,Z1308,Z1308⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5808 u38 38) u102 102),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3256 127),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z704,(R (R Z4593 u38 38) u102 102),Z704,Z704⟩,⟨Z1465,(R (R Z5249 u38 38) u102 102),Z1465,Z1465⟩,⟨Z2700,Z6094,Z2700,Z2700⟩,⟨Z3517,(R Z7107 u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3793,(R Z7321 u94 94),(R u1 Z44 1)⟩,⟨Z972,(R (R Z4873 u38 38) u102 102),Z972,Z972⟩,⟨(R Z2002 u40 40),(R Z5463 u96 96),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2943 113),(R (R (R Z6360 u24 24) u88 88) u94 94),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4100 u76 76),Z7577,(R u15 Z318 15)⟩,⟨(R Z1176 u88 88),(R (R Z5005 u76 76) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124),(R (R Z5672 u38 38) u102 102),(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124),(R (R (R u108 (R Z2291 u76 76) 108) u112 112) u124 124)⟩,⟨(R u127 Z3151 127),Z6660,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4364 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1364,(R Z5141 u96 96),Z1364,Z1364⟩,⟨(R u49 Z2516 49),(R Z5863 u112 112),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u63 Z3273 63),(R Z6880 u68 68),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4676,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1505,(R (R Z5282 u38 38) u102 102),Z1505,Z1505⟩,⟨(R u113 Z2745 113),Z6148,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3575,(R Z7171 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z152,Z3842,(R (R Z7409 u24 24) u88 88),Z152⟩,⟨Z1023,(R (R Z4919 u76 76) u124 124),Z1023,Z1023⟩,⟨Z2104,Z5531,Z2104,Z2104⟩,⟨Z2984,(R (R Z6394 u24 24) u88 88),Z2984,Z2984⟩⟩,⟨⟨(R Z375 u40 40),Z4142,(R (R (R Z7688 u94 94) u98 98) u99 99),(R Z375 u40 40)⟩,⟨Z1264,(R Z5041 u76 76),Z1264,Z1264⟩,⟨Z2339,(R (R (R Z5722 u38 38) u96 96) u102 102),Z2339,Z2339⟩,⟨Z3198,(R (R Z6731 u68 68) u82 82),Z3198,Z3198⟩⟩,⟨⟨(R Z590 u44 44),Z4448,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1394,Z5175,Z1394,Z1394⟩,⟨(R u113 Z2536 113),(R (R Z5962 u68 68) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3359,(R (R Z6957 u24 24) u88 88),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),(R Z4738 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1522,Z5334,Z1522,Z1522⟩,⟨Z2794,(R Z6188 u82 82),Z2794,Z2794⟩,⟨Z3619,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3879,(R (R (R Z7509 u24 24) u88 88) u116 116),(R u65 Z226 65)⟩,⟨Z1075,(R Z4940 u76 76),Z1075,Z1075⟩,⟨Z2141,Z5569,Z2141,Z2141⟩,⟨(R Z3015 u124 124),Z6444,(R Z3015 u124 124),(R Z3015 u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4188,(R (R Z7756 u98 98) u116 116),(R u65 Z441 65)⟩,⟨Z1292,Z5066,Z1292,Z1292⟩,⟨Z2367,(R Z5751 u96 96),Z2367,Z2367⟩,⟨(R Z3228 u94 94),(R (R (R Z6765 u24 24) u68 68) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),Z4510,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1410,(R Z5211 u96 96),Z1410,Z1410⟩,⟨(R u113 Z2572 113),(R Z6024 u68 68),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R (R Z7082 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4780 u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5360,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u63 Z2826 63),(R Z6230 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3684,(R (R Z7240 u82 82) u94 94),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3703,(R (R Z7251 u82 82) u98 98),(R u1 Z9 1)⟩,⟨Z885,(R Z4788 u96 96),Z885,Z885⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5366 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z2847 127),Z6244,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3886,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u65 Z238 65)⟩,⟨Z1084,(R (R Z4948 u76 76) u112 112),Z1084,Z1084⟩,⟨Z2146,Z5585,Z2146,Z2146⟩,⟨(R u63 Z3023 63),(R (R Z6500 u94 94) u99 99),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4210 u96 96),(R (R Z7767 u98 98) u116 116),(R u65 Z452 65)⟩,⟨Z1297,(R Z5077 u96 96),Z1297,Z1297⟩,⟨Z2381,(R (R Z5796 u38 38) u102 102),Z2381,Z2381⟩,⟨(R u63 Z3238 63),(R Z6789 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z678,(R (R (R Z4520 u38 38) u96 96) u102 102),Z678,Z678⟩,⟨Z1422,Z5223,Z1422,Z1422⟩,⟨(R u49 Z2597 49),Z6040,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3465,(R (R Z7087 u24 24) u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3758,(R Z7296 u94 94),(R u65 Z32 65)⟩,⟨Z953,(R (R Z4840 u38 38) u102 102),Z953,Z953⟩,⟨(R Z1896 u38 38),(R (R Z5413 u112 112) u124 124),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2912,Z6334,Z2912,Z2912⟩⟩,⟨⟨Z290,(R Z4052 u76 76),(R (R Z7542 u24 24) u88 88),Z290⟩,⟨Z1142,(R (R (R Z4982 u38 38) u76 76) u102 102),Z1142,Z1142⟩,⟨Z2189,(R Z5647 u112 112),Z2189,Z2189⟩,⟨(R Z3094 u44 44),(R Z6572 u99 99),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z503,Z4290,Z503,Z503⟩,⟨Z1330,(R Z5123 u112 112),Z1330,Z1330⟩,⟨Z2470,(R (R (R Z5813 u38 38) u102 102) u112 112),Z2470,Z2470⟩,⟨(R u127 Z3261 127),(R (R Z6826 u68 68) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z715,(R (R Z4600 u38 38) u102 102),Z715,Z715⟩,⟨Z1492,(R Z5260 u96 96),Z1492,Z1492⟩,⟨(R u49 Z2712 49),Z6110,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3536,(R Z7124 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3811,(R (R Z7350 u94 94) u116 116),(R u1 Z89 1)⟩,⟨Z980,(R Z4900 u112 112),Z980,Z980⟩,⟨(R u104 (R u100 Z2062 100) 104),(R (R Z5480 u38 38) u102 102),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u113 Z2955 113),(R (R (R Z6366 u24 24) u88 88) u99 99),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4114 u76 76) u124 124),(R Z7604 u99 99),(R u79 Z335 79)⟩,⟨Z1235,(R (R (R Z5022 u38 38) u76 76) u102 102),Z1235,Z1235⟩,⟨Z2312,(R (R Z5679 u38 38) u102 102),Z2312,Z2312⟩,⟨(R u127 Z3163 127),Z6696,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4404,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1375,(R (R Z5158 u38 38) u102 102),Z1375,Z1375⟩,⟨(R u113 Z2525 113),(R Z5872 u124 124),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3318,(R (R Z6907 u82 82) u98 98),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),(R Z4710 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1510,(R Z5296 u124 124),Z1510,Z1510⟩,⟨Z2768,Z6166,Z2768,Z2768⟩,⟨Z3594,(R (R Z7185 u82 82) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z194,Z3858,(R (R (R Z7490 u24 24) u88 88) u94 94),Z194⟩,⟨Z1051,(R Z4924 u76 76),Z1051,Z1051⟩,⟨Z2115,(R (R Z5538 u96 96) u112 112),Z2115,Z2115⟩,⟨Z2991,(R Z6406 u94 94),Z2991,Z2991⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4156 u38 38) u102 102),(R (R Z7695 u94 94) u98 98),(R (R Z400 u68 68) u88 88)⟩,⟨Z1273,(R (R Z5051 u76 76) u112 112),Z1273,Z1273⟩,⟨Z2347,(R Z5731 u96 96),Z2347,Z2347⟩,⟨Z3208,(R Z6747 u68 68),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z622 15),(R Z4464 u124 124),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1399,Z5191,Z1399,Z1399⟩,⟨Z2541,(R (R (R Z5976 u24 24) u68 68) u88 88),Z2541,Z2541⟩,⟨Z3394,(R (R Z6992 u98 98) u99 99),Z3394,Z3394⟩⟩,⟨⟨(R u15 Z762 15),(R Z4750 u76 76),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5341 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2803 u102 102),(R (R Z6198 u82 82) u99 99),(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3637,(R (R Z7216 u82 82) u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3719,(R (R Z7256 u82 82) u98 98),(R u65 Z20 65)⟩,⟨Z889,Z4794,Z889,Z889⟩,⟨(R Z1737 u38 38),(R Z5372 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2855,(R Z6260 u99 99),Z2855,Z2855⟩⟩,⟨⟨Z250,Z3994,(R (R (R Z7521 u24 24) u88 88) u94 94),Z250⟩,⟨Z1094,(R (R Z4955 u76 76) u96 96),Z1094,Z1094⟩,⟨Z2156,(R (R Z5604 u96 96) u112 112),Z2156,Z2156⟩,⟨(R u63 Z3037 63),(R Z6520 u94 94),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z472,Z4227,Z472,Z472⟩,⟨Z1301,(R Z5086 u124 124),Z1301,Z1301⟩,⟨(R (R Z2396 u102 102) u112 112),(R (R (R Z5800 u38 38) u102 102) u124 124),(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3249 127),(R (R (R (R Z6796 u24 24) u68 68) u88 88) u98 98),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,(R (R Z4538 u96 96) u112 112),Z689,Z689⟩,⟨(R (R Z1444 u76 76) u124 124),(R Z5231 u112 112),(R (R Z1444 u76 76) u124 124),(R (R Z1444 u76 76) u124 124)⟩,⟨(R u113 Z2635 113),Z6050,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3491,(R (R Z7093 u24 24) u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u1 Z37 1)⟩,⟨Z963,(R (R (R Z4850 u38 38) u96 96) u102 102),Z963,Z963⟩,⟨(R Z1920 u102 102),(R Z5420 u96 96),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2921 49),Z6348,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4072 u76 76),(R (R (R Z7561 u24 24) u88 88) u116 116),(R Z297 u102 102)⟩,⟨(R Z1153 u24 24),(R (R Z4991 u76 76) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2212 u44 44),(R (R (R Z5654 u38 38) u96 96) u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3124,(R Z6594 u99 99),Z3124,Z3124⟩⟩,⟨⟨(R Z507 u76 76),Z4302,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R (R Z1340 u82 82) u94 94),Z5131,(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R Z2478 u40 40),(R Z5824 u112 112),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3266 63),(R (R Z6842 u68 68) u98 98),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z721 u94 94),(R (R (R Z4606 u38 38) u102 102) u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R Z1496 u94 94),(R (R Z5266 u96 96) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 Z2731 113),Z6120,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3543,(R (R Z7134 u98 98) u116 116),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3823,Z7376,(R u1 Z100 1)⟩,⟨Z990,(R Z4909 u76 76),Z990,Z990⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z5510 u96 96),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨Z2965,(R (R Z6372 u24 24) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z344 79),Z4122,(R (R Z7640 u94 94) u116 116),(R u79 Z344 79)⟩,⟨Z1248,(R (R (R Z5026 u38 38) u76 76) u102 102),Z1248,Z1248⟩,⟨Z2326,(R Z5704 u112 112),Z2326,Z2326⟩,⟨Z3175,Z6710,Z3175,Z3175⟩⟩,⟨⟨(R Z562 u76 76),Z4418,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1382,(R (R Z5162 u38 38) u102 102),Z1382,Z1382⟩,⟨(R u113 Z2529 113),Z5890,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,(R (R Z6947 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z748 79),(R Z4722 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1514,(R Z5316 u96 96),Z1514,Z1514⟩,⟨(R Z2778 u38 38),(R Z6176 u82 82),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3602,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3864,(R (R (R Z7498 u24 24) u88 88) u116 116),(R u1 Z206 1)⟩,⟨Z1058,(R Z4930 u76 76),Z1058,Z1058⟩,⟨Z2125,(R (R Z5552 u38 38) u102 102),Z2125,Z2125⟩,⟨Z3008,(R Z6414 u99 99),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z421 1),Z4170,(R (R Z7727 u94 94) u116 116),(R u1 Z421 1)⟩,⟨Z1285,(R Z5055 u76 76),Z1285,Z1285⟩,⟨Z2352,(R (R Z5739 u96 96) u112 112),Z2352,Z2352⟩,⟨Z3215,(R (R Z6751 u68 68) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4478 u38 38) u102 102),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1403,Z5196,Z1403,Z1403⟩,⟨(R u49 Z2545 49),(R (R Z5992 u68 68) u98 98),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3412,(R (R Z7043 u82 82) u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4759 u38 38) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5348 u112 112),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u63 Z2808 63),(R Z6210 u82 82),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3644,(R (R Z7224 u82 82) u116 116),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3733,(R Z7268 u82 82),(R u65 Z24 65)⟩,⟨Z935,(R Z4815 u96 96),Z935,Z935⟩,⟨(R Z1788 u36 36),(R (R Z5385 u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2880 u40 40),Z6288,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R Z270 u38 38),(R (R Z4014 u38 38) u102 102),(R (R (R Z7527 u24 24) u88 88) u98 98),(R Z270 u38 38)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z4966 u76 76),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2168,(R (R Z5618 u38 38) u102 102),Z2168,Z2168⟩,⟨(R u127 Z3062 127),(R (R Z6536 u98 98) u99 99),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z482,(R Z4248 u124 124),Z482,Z482⟩,⟨Z1305,(R (R Z5106 u38 38) u102 102),Z1305,Z1305⟩,⟨Z2401,(R (R Z5804 u38 38) u102 102),Z2401,Z2401⟩,⟨(R u127 Z3253 127),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z694,(R (R Z4548 u96 96) u124 124),Z694,Z694⟩,⟨Z1452,(R Z5245 u124 124),Z1452,Z1452⟩,⟨Z2665,Z6070,Z2665,Z2665⟩,⟨Z3498,(R Z7098 u99 99),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3767,(R (R Z7316 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z967,(R (R Z4869 u38 38) u102 102),Z967,Z967⟩,⟨Z1989,(R (R (R Z5455 u38 38) u96 96) u102 102),Z1989,Z1989⟩,⟨(R u49 Z2930 49),(R (R Z6356 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u15 Z308 15),(R (R (R Z4086 u38 38) u76 76) u102 102),(R (R (R Z7565 u24 24) u88 88) u116 116),(R u15 Z308 15)⟩,⟨Z1168,(R (R Z5000 u76 76) u124 124),Z1168,Z1168⟩,⟨(R u108 Z2225 108),(R Z5660 u96 96),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u63 Z3128 63),Z6616,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z512,(R (R Z4334 u38 38) u102 102),Z512,Z512⟩,⟨Z1356,Z5137,Z1356,Z1356⟩,⟨(R u49 Z2511 49),(R Z5849 u112 112),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3270 63),(R Z6870 u68 68),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4616 u38 38) u102 102) u124 124),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1502,(R (R Z5279 u38 38) u102 102),Z1502,Z1502⟩,⟨(R u113 Z2739 113),(R Z6132 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3560,(R Z7160 u116 116),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3830,(R (R (R Z7402 u24 24) u88 88) u99 99),(R u65 Z128 65)⟩,⟨(R (R (R Z1020 u68 68) u82 82) u116 116),(R Z4916 u76 76),(R (R (R Z1020 u68 68) u82 82) u116 116),(R (R (R Z1020 u68 68) u82 82) u116 116)⟩,⟨Z2089,Z5525,Z2089,Z2089⟩,⟨Z2977,(R (R Z6388 u24 24) u88 88),Z2977,Z2977⟩⟩,⟨⟨Z354,Z4136,Z7674,Z354⟩,⟨Z1259,(R (R Z5038 u76 76) u112 112),Z1259,Z1259⟩,⟨Z2330,(R (R (R Z5719 u38 38) u96 96) u102 102),Z2330,Z2330⟩,⟨Z3195,(R Z6716 u68 68),Z3195,Z3195⟩⟩,⟨⟨Z582,(R Z4428 u96 96),Z582,Z582⟩,⟨Z1390,(R Z5168 u112 112),Z1390,Z1390⟩,⟨(R u113 Z2533 113),Z5922,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3352,(R (R Z6953 u24 24) u88 88),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z753 79),(R Z4733 u76 76),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1518,(R Z5329 u96 96),Z1518,Z1518⟩,⟨Z2788,(R Z6182 u82 82),Z2788,Z2788⟩,⟨Z3616,(R (R (R (R Z7206 u24 24) u82 82) u88 88) u99 99),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3874,(R (R Z7504 u24 24) u88 88),(R u1 Z213 1)⟩,⟨Z1071,(R Z4936 u76 76),Z1071,Z1071⟩,⟨Z2134,(R (R (R Z5557 u38 38) u102 102) u124 124),Z2134,Z2134⟩,⟨(R Z3012 u124 124),Z6436,(R Z3012 u124 124),(R Z3012 u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4182 u124 124),(R Z7744 u98 98),(R u65 Z434 65)⟩,⟨Z1289,Z5061,Z1289,Z1289⟩,⟨Z2360,(R (R (R Z5748 u96 96) u112 112) u124 124),Z2360,Z2360⟩,⟨(R Z3225 u94 94),(R (R Z6760 u68 68) u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z656 79),Z4502,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1407,Z5205,Z1407,Z1407⟩,⟨(R u49 Z2549 49),(R Z6000 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R (R Z7050 u82 82) u116 116),Z3432,Z3432⟩⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z4772,(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R Z1630 u24 24),(R (R Z5354 u38 38) u102 102),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u63 Z2820 63),(R (R Z6223 u82 82) u116 116),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3665,(R (R Z7235 u82 82) u116 116),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3741,(R Z7289 u82 82),(R u65 Z28 65)⟩,⟨Z949,(R Z4827 u96 96),Z949,Z949⟩,⟨Z1885,(R (R Z5389 u38 38) u102 102),Z1885,Z1885⟩,⟨(R (R Z2885 u24 24) u40 40),Z6298,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z281,(R Z4034 u112 112),(R (R (R Z7533 u24 24) u88 88) u99 99),Z281⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4975 u76 76) u112 112),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨(R u108 Z2175 108),(R (R Z5624 u38 38) u102 102),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3080,(R (R Z6558 u98 98) u116 116),Z3080,Z3080⟩⟩,⟨⟨Z491,Z4266,Z491,Z491⟩,⟨Z1314,Z5114,Z1314,Z1314⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5809 u38 38) u102 102) u124 124),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3257 127),(R Z6814 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z706,(R (R Z4594 u38 38) u102 102),Z706,Z706⟩,⟨Z1470,Z5251,Z1470,Z1470⟩,⟨(R u49 Z2701 49),Z6098,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3521,Z7114,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3794,Z7324,(R u1 Z45 1)⟩,⟨Z973,(R (R Z4875 u38 38) u102 102),Z973,Z973⟩,⟨(R u104 Z2006 104),(R (R Z5474 u38 38) u102 102),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u113 Z2946 113),(R (R (R Z6361 u24 24) u88 88) u98 98),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4104 u76 76),(R (R Z7578 u94 94) u98 98),(R u15 Z320 15)⟩,⟨(R Z1177 u88 88),(R (R (R Z5008 u76 76) u96 96) u112 112),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2295,(R (R Z5673 u38 38) u102 102),Z2295,Z2295⟩,⟨(R u127 Z3152 127),(R Z6662 u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4374,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1366,(R (R Z5144 u96 96) u112 112),Z1366,Z1366⟩,⟨(R u49 Z2517 49),(R (R Z5864 u112 112) u124 124),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3274 63),(R Z6884 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4692,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1506,(R (R (R Z5283 u38 38) u102 102) u124 124),Z1506,Z1506⟩,⟨Z2750,Z6156,Z2750,Z2750⟩,⟨Z3578,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z158,Z3847,(R Z7440 u94 94),Z158⟩,⟨Z1025,(R Z4920 u76 76),Z1025,Z1025⟩,⟨Z2105,(R (R (R Z5533 u38 38) u96 96) u102 102),Z2105,Z2105⟩,⟨Z2986,(R (R Z6396 u24 24) u88 88),Z2986,Z2986⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4144,(R (R Z7689 u94 94) u98 98),(R (R Z377 u24 24) u40 40)⟩,⟨Z1265,(R (R Z5047 u76 76) u112 112),Z1265,Z1265⟩,⟨Z2342,(R (R (R (R Z5723 u38 38) u96 96) u102 102) u124 124),Z2342,Z2342⟩,⟨Z3199,(R (R (R Z6734 u24 24) u68 68) u88 88),Z3199,Z3199⟩⟩,⟨⟨(R Z591 u44 44),Z4450,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1395,Z5177,Z1395,Z1395⟩,⟨(R u113 Z2537 113),(R (R Z5963 u68 68) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3372,(R (R Z6958 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨Z758,(R (R Z4740 u76 76) u96 96),Z758,Z758⟩,⟨Z1525,Z5335,Z1525,Z1525⟩,⟨Z2797,(R (R Z6190 u82 82) u94 94),Z2797,Z2797⟩,⟨Z3620,(R (R (R (R Z7212 u24 24) u82 82) u88 88) u116 116),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3880,(R (R Z7510 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1076,(R (R Z4941 u76 76) u96 96),Z1076,Z1076⟩,⟨Z2142,Z5571,Z2142,Z2142⟩,⟨Z3016,Z6446,Z3016,Z3016⟩⟩,⟨⟨(R u65 Z446 65),Z4190,(R Z7758 u98 98),(R u65 Z446 65)⟩,⟨Z1293,(R Z5069 u112 112),Z1293,Z1293⟩,⟨(R Z2370 u38 38),(R (R Z5752 u96 96) u124 124),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R Z3229 u94 94),(R Z6767 u68 68),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),Z4512,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1411,(R (R Z5213 u38 38) u102 102),Z1411,Z1411⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),(R Z6026 u68 68),(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3456,(R (R Z7083 u24 24) u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4783,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5361 u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u127 Z2834 127),(R Z6232 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3686,(R (R Z7242 u82 82) u94 94),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29985 ok29985)
