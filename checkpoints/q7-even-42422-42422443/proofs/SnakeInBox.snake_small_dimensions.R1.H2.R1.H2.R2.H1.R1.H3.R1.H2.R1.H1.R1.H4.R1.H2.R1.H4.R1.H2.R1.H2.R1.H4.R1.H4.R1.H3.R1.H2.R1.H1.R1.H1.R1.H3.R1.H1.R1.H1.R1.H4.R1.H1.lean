import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s33152 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3506479) (lf 945870276460675108) (lf 57349)) (node (lf 31338833174537) (lf 1008911880586788928) (lf 31338833174537) (lf 31338833174537)) (node (lf 127557309112518) (lf 117661166649396) (lf 127557309112518) (lf 127557309112518)) (node (lf 13282160193960349040680) (lf 15839518828) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 24740957921293) (lf 3391835) (lf 120958225186866) (lf 24740957921293)) (node (lf 1071961176664260774) (lf 900814493138124816) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 63228026216531) (lf 1008923977697722454) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974385) (lf 1098986074036666436) (lf 1974385) (lf 1974385))) (node (node (lf 3691175955) (lf 774708755769425936) (lf 7305739413381651562546) (lf 3691175955)) (node (lf 1515703) (lf 8265123215508996046876) (lf 1515703) (lf 1515703)) (node (lf 189122443157588) (lf 129755190755336) (lf 189122443157588) (lf 189122443157588)) (node (lf 17248985321) (lf 846767993437601800) (lf 17248985321) (lf 17248985321))) (node (node (lf 1564833) (lf 864785697394393132) (lf 8117513262709334491216) (lf 1564833)) (node (lf 1564859) (lf 900815594528817196) (lf 1564859) (lf 1564859)) (node (lf 1153045214564843680) (lf 1004396186532397094) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 8658067553) (lf 8117459182130410602508) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1335435) (lf 3350935) (lf 8707628905994274553894) (lf 1335435)) (node (lf 58827831894059) (lf 14631329882) (lf 58827831894059) (lf 58827831894059)) (node (lf 1053962173196812426) (lf 123153624596532) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 15638012073) (lf 990896933328093234) (lf 15638012073) (lf 15638012073))) (node (node (lf 1171471) (lf 3195235) (lf 108864268189756) (lf 1171471)) (node (lf 1089971177395601554) (lf 116557896908816) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8043744303020015894674) (lf 14228095060) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1085498367919587536) (lf 936859779543466058) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3959660571) (lf 878294296783290396) (lf 9003056040948131495986) (lf 3959660571)) (node (lf 138001394393267) (lf 774711503206318120) (lf 138001394393267) (lf 138001394393267)) (node (lf 8191345281055680184474) (lf 882782499154460684) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255332411) (lf 14764703752) (lf 8255332411) (lf 8255332411))) (node (node (lf 6509830161) (lf 116561319460916) (lf 6509830161) (lf 6509830161)) (node (lf 1597507) (lf 105564659515436) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 14966669354) (lf 1990887) (lf 1990887)) (node (lf 3293443) (lf 990885382684229668) (lf 3293443) (lf 3293443)))) (node (node (node (lf 2617319431) (lf 3227975) (lf 7305757421183091310630) (lf 2617319431)) (node (lf 8633859947400709554314) (lf 116561319788628) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 131405532684431) (lf 117660227125306) (lf 131405532684431) (lf 131405532684431)) (node (lf 15772246187) (lf 1004411581171810364) (lf 15772246187) (lf 15772246187))) (node (node (lf 44531361882121) (lf 3375473) (lf 129755526299716) (lf 44531361882121)) (node (lf 31339772796967) (lf 7822194192156302082076) (lf 31339772796967) (lf 31339772796967)) (node (lf 134705007206611) (lf 8265123246295321624660) (lf 134705007206611) (lf 134705007206611)) (node (lf 16846315731) (lf 990907373118521426) (lf 16846315731) (lf 16846315731))) (node (node (lf 51129237069837) (lf 963877533110681628) (lf 7748515319844572790844) (lf 51129237069837)) (node (lf 35738222026781) (lf 900822191330246696) (lf 35738222026781) (lf 35738222026781)) (node (lf 105181121531399715726983196) (lf 1564708) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 68727329235005) (lf 990907372917112840) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 417827) (lf 954863187500105782) (lf 417827) (lf 417827)) (node (lf 117111478853765) (lf 7822347323339725979692) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 11946156082) (lf 7315693605) (lf 7315693605)) (node (lf 3457297) (lf 882803388063301668) (lf 3457297) (lf 3457297)))) (node (node (node (lf 5033271307) (lf 3244369) (lf 108863060230186) (lf 5033271307)) (node (lf 130303739125901) (lf 6198808649475800924176) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912858284177) (lf 1008911877969543232) (lf 114912858284177) (lf 114912858284177)) (node (lf 1957999) (lf 1004411581708681284) (lf 1957999) (lf 1957999))) (node (node (lf 1269907) (lf 3391869) (lf 129756331606096) (lf 1269907)) (node (lf 7010591510958326464662) (lf 105563585773596) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426915254295) (lf 105015708942344) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023543) (lf 1062977062656868447) (lf 2023543) (lf 2023543))) (node (node (lf 121508719763613) (lf 109964250382376) (lf 9002902928456405270596) (lf 121508719763613)) (node (lf 68723570745373) (lf 113260972589096) (lf 68723570745373) (lf 68723570745373)) (node (lf 778327) (lf 114355585286180) (lf 778327) (lf 778327)) (node (lf 2105591) (lf 103363488743436) (lf 2105591) (lf 2105591))) (node (node (lf 127005338443943) (lf 954870335869190202) (lf 127005338443943) (lf 127005338443943)) (node (lf 127008023060679) (lf 11677958190) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 13959299135) (lf 7449927751) (lf 7449927751)) (node (lf 3260709) (lf 1098981670956531748) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 155655) (lf 3424565) (lf 1098992666072973348) (lf 155655)) (node (lf 57728185999397) (lf 116561655914580) (lf 57728185999397) (lf 57728185999397)) (node (lf 50033081278475) (lf 13825065012) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175145191) (lf 860290894866645042) (lf 16175145191) (lf 16175145191))) (node (node (lf 95117487743115) (lf 3277149) (lf 103366441533496) (lf 95117487743115)) (node (lf 1466419) (lf 95667175669776) (lf 1466419) (lf 1466419)) (node (lf 102157552558725185994768402) (lf 1080987069293920352) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577312605488510992464) (lf 945864779774967878) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1499287) (lf 864780748316999696) (lf 9002839868166017318962) (lf 1499287)) (node (lf 1515689) (lf 774711498374479912) (lf 1515689) (lf 1515689)) (node (lf 51133398212635) (lf 76972189581324) (lf 51133398212635) (lf 51133398212635)) (node (lf 140753999134952) (lf 1098969576328445960) (lf 140753999134952) (lf 140753999134952))) (node (node (lf 1564827) (lf 981879287706239020) (lf 1098993765584666706) (lf 1564827)) (node (lf 11806208975238779568160) (lf 11543150636) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 876647) (lf 1004400584578973734) (lf 876647) (lf 876647)) (node (lf 8657838145) (lf 11140382756) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 7158066364012550996100) (lf 3473729) (lf 107763280150566) (lf 7158066364012550996100)) (node (lf 102816082665643) (lf 16107724912) (lf 102816082665643) (lf 102816082665643)) (node (lf 61028197556295) (lf 954873084379824182) (lf 61028197556295) (lf 61028197556295)) (node (lf 7315742763) (lf 1062972119552196658) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 3178857) (lf 12617187388) (lf 9731956875)) (node (lf 31339638579237) (lf 756690502795198492) (lf 31339638579237) (lf 31339638579237)) (node (lf 1744981) (lf 123159932829786) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 122609103208522) (lf 1990771) (lf 1990771))) (node (node (lf 6107389979) (lf 819744752848519196) (lf 9002857885863061717048) (lf 6107389979)) (node (lf 102816351084699) (lf 837761893560385576) (lf 102816351084699) (lf 102816351084699)) (node (lf 1810525) (lf 936825694683004940) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 828760191729549320) (lf 16846250203) (lf 16846250203))) (node (node (lf 12953329821) (lf 123158389325876) (lf 12953329821) (lf 12953329821)) (node (lf 680003) (lf 864785694777147436) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 882798991828877354) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 13153894436) (lf 3178761) (lf 3178761)))) (node (node (node (lf 13355835527) (lf 3162443) (lf 9002857875967457067046) (lf 13355835527)) (node (lf 33538124898341) (lf 1080981569252753494) (lf 33538124898341) (lf 33538124898341)) (node (lf 8781650092566125265038) (lf 8265105217603160948794) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727060930661) (lf 1004418178241675324) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 114909770817677) (lf 3506545) (lf 120959567364166) (lf 114909770817677)) (node (lf 30239992635415) (lf 837755296490618908) (lf 30239992635415) (lf 30239992635415)) (node (lf 16443416787) (lf 122608163479612) (lf 16443416787) (lf 16443416787)) (node (lf 2007157) (lf 1062964968028889170) (lf 2007157) (lf 2007157))) (node (node (lf 10478164998020239958042) (lf 1008913529384468508) (lf 7748524327043827548220) (lf 10478164998020239958042)) (node (lf 33539064438813) (lf 7600923341861002149928) (lf 33539064438813) (lf 33539064438813)) (node (lf 123709890977949) (lf 105015708942372) (lf 123709890977949) (lf 123709890977949)) (node (lf 114852675792889672121417788) (lf 1099005860212703240) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 29140078370853) (lf 981884785264377910) (lf 29140078370853) (lf 29140078370853)) (node (lf 8412670170696942895236) (lf 963864886579478572) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906709733) (lf 12819333180) (lf 15906709733) (lf 15906709733)) (node (lf 3375389) (lf 990889780730806308) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10403029131) (lf 3195219) (lf 127554758180906) (lf 10403029131)) (node (lf 129753983303820) (lf 8264843985735028801552) (lf 129753983303820) (lf 129753983303820)) (node (lf 132506252353737) (lf 14362935382) (lf 132506252353737) (lf 132506252353737)) (node (lf 7584210991) (lf 945863679390810175) (lf 7584210991) (lf 7584210991))) (node (node (lf 14161207443) (lf 3359103) (lf 129756465823826) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 13423050780) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804116164759) (lf 108864469516296) (lf 135804116164759) (lf 135804116164759)) (node (lf 2023667) (lf 882782497342062600) (lf 2023667) (lf 2023667))) (node (node (lf 121508719730829) (lf 927848736896958504) (lf 8117513256112264724548) (lf 121508719730829)) (node (lf 106115557073053) (lf 123156577386536) (lf 106115557073053) (lf 106115557073053)) (node (lf 1827031) (lf 12818513956) (lf 1827031) (lf 1827031)) (node (lf 2056439) (lf 9395961868) (lf 2056439) (lf 2056439))) (node (node (lf 127005875364007) (lf 1008908582051905594) (lf 127005875364007) (lf 127005875364007)) (node (lf 8486466157489772093634) (lf 864793387331960884) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040927463) (lf 14093639762) (lf 16040927463) (lf 16040927463)) (node (lf 3227943) (lf 107758045659172) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 120952453791780) (lf 1204357)) (node (lf 128105521160359) (lf 123158725681248) (lf 128105521160359) (lf 128105521160359)) (node (lf 12175328519691862294538) (lf 16107044916) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 128108608430249) (lf 882803389875388466) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 95118293082253) (lf 3375457) (lf 114361557975096) (lf 95118293082253)) (node (lf 63225878454323) (lf 954842291477315600) (lf 63225878454323) (lf 63225878454323)) (node (lf 120410953392339) (lf 119860592590926) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107241) (lf 990900776048754758) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12282159239) (lf 954852740864573456) (lf 8117450195821876772914) (lf 12282159239)) (node (lf 67624059232299) (lf 900814494748737576) (lf 67624059232299) (lf 67624059232299)) (node (lf 138003542139091) (lf 12818939916) (lf 138003542139091) (lf 138003542139091)) (node (lf 140753999036600) (lf 12348489736) (lf 140753999036600) (lf 140753999036600))) (node (node (lf 1826967) (lf 13087653934) (lf 9003074078436385194076) (lf 1826967)) (node (lf 11806492703664705568800) (lf 94566321913900) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 876579) (lf 1004413778718703654) (lf 876579) (lf 876579)) (node (lf 17248952545) (lf 936839987327189028) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630585349) (lf 3178821) (lf 120957419880486) (lf 4630585349)) (node (lf 129205167038635) (lf 981897979403911246) (lf 129205167038635) (lf 129205167038635)) (node (lf 114912858300615) (lf 900825491073138746) (lf 114912858300615) (lf 114912858300615)) (node (lf 16040960235) (lf 101161445818424) (lf 16040960235) (lf 16040960235))) (node (node (lf 11745222795) (lf 3342697) (lf 134153036005436) (lf 11745222795)) (node (lf 64324987412517) (lf 7822176177757792567324) (lf 64324987412517) (lf 64324987412517)) (node (lf 51132995625029) (lf 16107143280) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986896947) (lf 1062960569982378058) (lf 7986896947) (lf 7986896947))) (node (node (lf 14698127515) (lf 864780749122306076) (lf 9002893914660080746552) (lf 14698127515)) (node (lf 7010609527555859234970) (lf 954855485616848936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725718605909) (lf 122604942458892) (lf 68725718605909) (lf 68725718605909)) (node (lf 68727732084845) (lf 1044936275599491080) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 1843361) (lf 13087244340) (lf 1843361) (lf 1843361)) (node (lf 1728707) (lf 109962706518060) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 1004413778987139114) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326217) (lf 14093533220) (lf 3326217) (lf 3326217)))) (node (node (node (lf 891803995751956615) (lf 3293515) (lf 8707773021182350671910) (lf 891803995751956615)) (node (lf 59927477723179) (lf 1080983768276009050) (lf 59927477723179) (lf 59927477723179)) (node (lf 53331750412305) (lf 109964048695360) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057873069) (lf 990896933999181884) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 114359947894926) (lf 3277173) (lf 114362765934666) (lf 114359947894926)) (node (lf 93696104730989123407855638) (lf 981870486713958428) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16443416773) (lf 6375637000) (lf 16443416773) (lf 16443416773)) (node (lf 13724936101522781798484) (lf 122610311200856) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 14832345243) (lf 774711505823563816) (lf 8707809062073997606972) (lf 14832345243)) (node (lf 35738221977629) (lf 13423149096) (lf 35738221977629) (lf 35738221977629)) (node (lf 1008927827197329564) (lf 107758515421220) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056879) (lf 891789696731217932) (lf 1056879) (lf 1056879))) (node (node (lf 88255274378863047984037892) (lf 1080963977066709046) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12027736550504854511682) (lf 11677368366) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906676933) (lf 13154115652) (lf 15906676933) (lf 15906676933)) (node (lf 3522845) (lf 936849882931986468) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13624270987) (lf 3342675) (lf 8707709972986590625834) (lf 13624270987)) (node (lf 1433647) (lf 7084306408210998558736) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670280) (lf 1638524) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 16175194319) (lf 107758515585092) (lf 16175194319) (lf 16175194319))) (node (node (lf 1286291) (lf 3506559) (lf 16375513176) (lf 1286291)) (node (lf 35737953558569) (lf 116558702215196) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553951382) (lf 111057050353672) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577880279) (lf 101158828146696) (lf 16577880279) (lf 16577880279))) (node (node (lf 221199) (lf 1008913530189774888) (lf 9003002007648207601732) (lf 221199)) (node (lf 864795044787617948) (lf 8855364989270316662824) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 106390194929471084095471648) (lf 122610311200804) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023663) (lf 134149814779916) (lf 2023663) (lf 2023663))) (node (node (lf 8486322024707362447522) (lf 107214866972730) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8486466157489704943750) (lf 102262903357492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911047) (lf 14765514844) (lf 16040911047) (lf 16040911047)) (node (lf 3162411) (lf 1098986069003108388) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1204359) (lf 3391803) (lf 1062977062656868388) (lf 1204359)) (node (lf 127555698237606) (lf 14227767331) (lf 127555698237606) (lf 127555698237606)) (node (lf 129207314768011) (lf 981901273039798324) (lf 129207314768011) (lf 129207314768011)) (node (lf 128108474212521) (lf 1004413779524010034) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 774698310208405636) (lf 3490145) (lf 127555697705016) (lf 774698310208405636)) (node (lf 102816619585683) (lf 864770301614358544) (lf 102816619585683) (lf 102816619585683)) (node (lf 120410819158163) (lf 117661971955796) (lf 120410819158163) (lf 120410819158163)) (node (lf 132507057856721) (lf 1062958370959122502) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1515681) (lf 1008913528579162128) (lf 9002956961756329164850) (lf 1515681)) (node (lf 94905178124558541550665754) (lf 7895981175048344272936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139035) (lf 1004400582834143244) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615723) (lf 13556596744) (lf 8389615723) (lf 8389615723))) (node (node (lf 2214830097) (lf 105564055535668) (lf 2214830097) (lf 2214830097)) (node (lf 1153027620231151800) (lf 8264961094718503436332) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1990885) (lf 1062972118746890278) (lf 1990885) (lf 1990885)) (node (lf 3187075) (lf 11408850980) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1155205) (lf 3293509) (lf 6936777503711955402790) (lf 1155205)) (node (lf 129204361715851) (lf 113260637421646) (lf 129204361715851) (lf 129204361715851)) (node (lf 114912858267791) (lf 954873084648259642) (lf 114912858267791) (lf 114912858267791)) (node (lf 16040943819) (lf 882808887433527356) (lf 16040943819) (lf 16040943819))) (node (node (lf 13892968591) (lf 3260781) (lf 115461874925636) (lf 13892968591)) (node (lf 64325524299813) (lf 774704901304713244) (lf 64325524299813) (lf 64325524299813)) (node (lf 64327672078421) (lf 8265123242996786741326) (lf 64327672078421) (lf 64327672078421)) (node (lf 16443662547) (lf 990906273606893648) (lf 16443662547) (lf 16443662547))) (node (node (lf 14698373275) (lf 10469531676) (lf 9002956965054864048184) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 100066832859176) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 53332555767837) (lf 122606686879780) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558125) (lf 990899676335603720) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1335331) (lf 109963377926198) (lf 1335331) (lf 1335331)) (node (lf 1459221259480481796) (lf 119858310889516) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7047258181) (lf 1004423674591936554) (lf 7047258181) (lf 7047258181)) (node (lf 3293453) (lf 15838576676) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1188972292932182022) (lf 3457359) (lf 8707854085975643488294) (lf 1188972292932182022)) (node (lf 59926403915789) (lf 1080987068958376032) (lf 59926403915789) (lf 59926403915789)) (node (lf 1513262256791076880) (lf 119859653066816) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 1080994218402152620) (lf 1044938474623066172) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5570256915) (lf 3449251) (lf 115462680232016) (lf 5570256915)) (node (lf 101717107859607) (lf 7084387479601361141788) (lf 101717107859607) (lf 101717107859607)) (node (lf 65426915254355) (lf 1564680) (lf 65426915254355) (lf 65426915254355)) (node (lf 13724936101521842143284) (lf 129757338239064) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10805813389) (lf 878301994170105896) (lf 8707854098070271393852) (lf 10805813389)) (node (lf 68723839311901) (lf 981894681204572200) (lf 68723839311901) (lf 68723839311901)) (node (lf 123160135106716) (lf 122608834625572) (lf 123160135106716) (lf 123160135106716)) (node (lf 1007711) (lf 93467883945996) (lf 1007711) (lf 1007711))) (node (node (lf 30239724216359) (lf 109964250529850) (lf 30239724216359) (lf 30239724216359)) (node (lf 98531217821735768159698950) (lf 113261375242286) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7449944167) (lf 14966898758) (lf 7449944167) (lf 7449944167)) (node (lf 3490079) (lf 936852081955274788) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7453250302387237781643) (lf 3227993) (lf 103366038880306) (lf 7453250302387237781643)) (node (lf 96218744414351) (lf 8264898028930557345808) (lf 96218744414351) (lf 96218744414351)) (node (lf 8855446076609906933904) (lf 981901280421822548) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16040911055) (lf 1044942872669577284) (lf 16040911055) (lf 16040911055))) (node (node (lf 1745053) (lf 113260637044803) (lf 129757942218856) (lf 1745053)) (node (lf 12953526455) (lf 131951865233436) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054346977364) (lf 120952655151112) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577650871) (lf 120952453365768) (lf 16577650871) (lf 16577650871))) (node (node (lf 86441664369572614215221262) (lf 107213659013160) (lf 8117504250012521594950) (lf 86441664369572614215221262)) (node (lf 516155) (lf 8265123222106065813544) (lf 516155) (lf 516155)) (node (lf 1153045214564942032) (lf 129749620613156) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1958079) (lf 8117414146134136815628) (lf 1958079) (lf 1958079))) (node (node (lf 1384489) (lf 12885450816) (lf 1384489) (lf 1384489)) (node (lf 128107132035269) (lf 105561438289972) (lf 128107132035269) (lf 128107132035269)) (node (lf 15503777959) (lf 15570108511) (lf 15503777959) (lf 15503777959)) (node (lf 3359023) (lf 990900775847247908) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 90117) (lf 3522863) (lf 114355115524132) (lf 90117)) (node (lf 57728185999399) (lf 105564056027200) (lf 57728185999399) (lf 57728185999399)) (node (lf 127557309112516) (lf 123158724870196) (lf 127557309112516) (lf 127557309112516)) (node (lf 1621353597059760168) (lf 16376127604) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 9887652990688889487364) (lf 3490139) (lf 127555295051826) (lf 9887652990688889487364)) (node (lf 1071961176664260750) (lf 94567664025616) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 50033618214931) (lf 1080981571735781462) (lf 50033618214931) (lf 50033618214931)) (node (lf 62129856946281) (lf 1099000917779185732) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 5838921751) (lf 89619861766160) (lf 7674674294856513683506) (lf 5838921751)) (node (lf 12953526441) (lf 981870488995971100) (lf 12953526441) (lf 12953526441)) (node (lf 1794139) (lf 129749620613128) (lf 1794139) (lf 1794139)) (node (lf 17248985273) (lf 936839987327189000) (lf 17248985273) (lf 17248985273))) (node (node (lf 1826977) (lf 11544059948) (lf 990906273405534288) (lf 1826977)) (node (lf 1564855) (lf 819749693805723692) (lf 1564855) (lf 1564855)) (node (lf 843877) (lf 12819152934) (lf 843877) (lf 843877)) (node (lf 8658067521) (lf 9002902897670079692812) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1597579) (lf 3375425) (lf 97867675353126) (lf 1597579)) (node (lf 90068884532267570048622626) (lf 15033720928) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8634058124478159274122) (lf 102266795671606) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8855486620552901755048) (lf 1004423675128807474) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3154255887) (lf 3228003) (lf 111063291478076) (lf 3154255887)) (node (lf 1089973376418857106) (lf 123154966773776) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8929188018558074372242) (lf 119861129461846) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1153054011731837136) (lf 945866978798223434) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 6107144219) (lf 774708756574732316) (lf 7674692312553558081592) (lf 6107144219)) (node (lf 103916399583387) (lf 7084333443002902364200) (lf 103916399583387) (lf 103916399583387)) (node (lf 9224371956933029675162) (lf 891789698409218060) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255135803) (lf 15570108424) (lf 8255135803) (lf 8255135803))) (node (node (lf 6510092321) (lf 117658683621428) (lf 6510092321) (lf 6510092321)) (node (lf 565315) (lf 7600923344060025405484) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 860285396771553322) (lf 1892547) (lf 1892547)) (node (lf 3318163) (lf 11945787428) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4764803079) (lf 3260743) (lf 7748479278952925855782) (lf 4764803079)) (node (lf 8633913990596238000266) (lf 981902379597906006) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8781650092566125297862) (lf 123157785346106) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9224444023324234301610) (lf 1004413780195098684) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10035389081661512728588) (lf 3408241) (lf 134153572876356) (lf 10035389081661512728588)) (node (lf 31339772698647) (lf 774704906136551452) (lf 31339772698647) (lf 31339772698647)) (node (lf 14832804051) (lf 8265123247394833252438) (lf 14832804051) (lf 14832804051)) (node (lf 16846315699) (lf 1004423677276291154) (lf 16846315699) (lf 16846315699))) (node (node (lf 51131384569869) (lf 981874339434151964) (lf 882808886963765308) (lf 51131384569869)) (node (lf 68723839311931) (lf 102265856147496) (lf 68723839311931) (lf 68723839311931)) (node (lf 12839492374438441861148) (lf 778276) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 68726792364093) (lf 129749620555784) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1368227) (lf 954870335600754742) (lf 1368227) (lf 1368227)) (node (lf 1026937276696404162) (lf 8855364991469339918380) (lf 1026937276696404162) (lf 1026937276696404162)) (node (lf 7852564549) (lf 14966734898) (lf 7852564549) (lf 7852564549)) (node (lf 3490065) (lf 891810587452260388) (lf 3490065) (lf 3490065)))) (node (node (node (lf 2885902347) (lf 3260753) (lf 111062083518506) (lf 2885902347)) (node (lf 130304812884109) (lf 702640710196887568) (lf 130304812884109) (lf 130304812884109)) (node (lf 132506252353743) (lf 1080969472007602240) (lf 132506252353743) (lf 132506252353743)) (node (lf 7584211051) (lf 909834883244310596) (lf 7584211051) (lf 7584211051))) (node (node (lf 1466515) (lf 3416479) (lf 134154378182736) (lf 1466515)) (node (lf 9076653869361651925158) (lf 8043645193033766928412) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215052822) (lf 105015977410568) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 7986896983) (lf 1099005865245966440) (lf 7986896983) (lf 7986896983))) (node (node (lf 12684861581) (lf 11274616867) (lf 7748542345840383574084) (lf 12684861581)) (node (lf 106115557187757) (lf 116559507521576) (lf 106115557187757) (lf 106115557187757)) (node (lf 778319) (lf 115461539381284) (lf 778319) (lf 778319)) (node (lf 2105583) (lf 107761535320076) (lf 2105583) (lf 2105583))) (node (node (lf 100616656707719) (lf 963872585778118714) (lf 100616656707719) (lf 100616656707719)) (node (lf 118210990497927) (lf 8265105211006091182126) (lf 118210990497927) (lf 118210990497927)) (node (lf 7986798663) (lf 13960208464) (lf 7986798663) (lf 7986798663)) (node (lf 3309861) (lf 891820483057057828) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 115454627168292) (lf 77978150488493595035746308)) (node (lf 57727112224777) (lf 117661167542358) (lf 57727112224777) (lf 57727112224777)) (node (lf 12175328519692063694914) (lf 14227767348) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 132506789404873) (lf 846774592856358962) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 95118293049483) (lf 3293533) (lf 107764488110136) (lf 95118293049483)) (node (lf 32439284441139) (lf 864770297587728400) (lf 32439284441139) (lf 32439284441139)) (node (lf 102158438002440724053245970) (lf 123158725099616) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 13577380161132323242064) (lf 1004418178912763974) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1761431) (lf 10939924496) (lf 7674692309255023198258) (lf 1761431)) (node (lf 1531963) (lf 6715389554328785485864) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961242) (lf 122604942032908) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153056760913526968) (lf 11408850952) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 1826971) (lf 1008900885470511148) (lf 9003002015344788996178) (lf 1826971)) (node (lf 11806492703664705601592) (lf 954857684640104492) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 942183) (lf 1004406082137194534) (lf 942183) (lf 942183)) (node (lf 2105585) (lf 828753594659684388) (lf 2105585) (lf 2105585)))) (node (node (node (lf 1089541) (lf 3506497) (lf 108862791794726) (lf 1089541)) (node (lf 96218878664843) (lf 1335420) (lf 96218878664843) (lf 96218878664843)) (node (lf 43435743043599) (lf 116560447045686) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449960523) (lf 882810542673657912) (lf 7449960523) (lf 7449960523))) (node (node (lf 9731956871) (lf 3211625) (lf 120958896275516) (lf 9731956871)) (node (lf 64325255864371) (lf 7084306414808068325404) (lf 64325255864371) (lf 64325255864371)) (node (lf 51133264076883) (lf 14630748250) (lf 51133264076883) (lf 51133264076883)) (node (lf 7852679251) (lf 990902975072010314) (lf 7852679251) (lf 7852679251))) (node (node (lf 10537361555) (lf 878301993364799516) (lf 7748515317645549535288) (lf 10537361555)) (node (lf 138001260109995) (lf 864783491727261736) (lf 138001260109995) (lf 138001260109995)) (node (lf 53332555817045) (lf 945832893937762316) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846250171) (lf 990889780730806280) (lf 16846250171) (lf 16846250171))) (node (node (lf 15100813469) (lf 8321925155) (lf 15100813469) (lf 15100813469)) (node (lf 1614019) (lf 13423181868) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 1004410480452206634) (lf 1925283) (lf 1925283)) (node (lf 3211529) (lf 13288128548) (lf 3211529) (lf 3211529)))) (node (node (node (lf 11208417415) (lf 3195211) (lf 7748515307749944885286) (lf 11208417415)) (node (lf 24741897609229) (lf 117660831416406) (lf 24741897609229) (lf 24741897609229)) (node (lf 8781650092016033906830) (lf 13423345728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727060930605) (lf 105015977639996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 87970662170764) (lf 3539313) (lf 127556637229126) (lf 87970662170764)) (node (lf 65424633258023) (lf 864776894657495068) (lf 65424633258023) (lf 65424633258023)) (node (lf 134705007206597) (lf 12818571352) (lf 134705007206597) (lf 134705007206597)) (node (lf 68727329415221) (lf 1062972121699680338) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 85837127663781805736280076) (lf 1080953531236483100) (lf 9002902924058358759484) (lf 85837127663781805736280076)) (node (lf 68723570860077) (lf 7822284270745919422504) (lf 68723570860077) (lf 68723570860077)) (node (lf 121510733455517) (lf 105015977410596) (lf 121510733455517) (lf 121510733455517)) (node (lf 114852565098911132447113276) (lf 9395535884) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 29139809902597) (lf 981891933365026870) (lf 29139809902597) (lf 29139809902597)) (node (lf 1026937276495052932) (lf 981879285088993324) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443580645) (lf 12617244732) (lf 16443580645) (lf 16443580645)) (node (lf 3391773) (lf 1098976173398310948) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11476770955) (lf 3227987) (lf 129753781469226) (lf 11476770955)) (node (lf 1062952877763674252) (lf 8855139796094808195088) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 123709085524113) (lf 14631370842) (lf 123709085524113) (lf 123709085524113)) (node (lf 7449731119) (lf 945863686705791044) (lf 7449731119) (lf 7449731119))) (node (node (lf 12013756563) (lf 3383707) (lf 14764703832) (lf 12013756563)) (node (lf 1515577) (lf 1008916278163537948) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 108858027065352) (lf 135804116066455) (lf 135804116066455)) (node (lf 2023655) (lf 990868890009567240) (lf 2023655) (lf 2023655))) (node (node (lf 8117414157133615939724) (lf 963877533915988008) (lf 9002956971651933814852) (lf 8117414157133615939724)) (node (lf 864795044787617948) (lf 131952670539816) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1827023) (lf 6376063012) (lf 1827023) (lf 1827023)) (node (lf 2056431) (lf 120955675049996) (lf 2056431) (lf 2056431))) (node (node (lf 127005338427527) (lf 1008913531397734458) (lf 127005338427527) (lf 127005338427527)) (node (lf 7896134315035445444742) (lf 109963645501492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16577798375) (lf 14966997074) (lf 16577798375) (lf 16577798375)) (node (lf 3309863) (lf 990899676335603748) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1335429) (lf 3178809) (lf 1044956066809085988) (lf 1335429)) (node (lf 12349415590) (lf 13423370364) (lf 12349415590) (lf 12349415590)) (node (lf 99740291233317385788735498) (lf 1015860) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16175145189) (lf 1004410480989077554) (lf 16175145189) (lf 16175145189))) (node (node (lf 95118293049477) (lf 3408225) (lf 115461069619256) (lf 95118293049477)) (node (lf 63225610002451) (lf 79173159125008) (lf 63225610002451) (lf 63225610002451)) (node (lf 133605092925651) (lf 123159127523406) (lf 133605092925651) (lf 133605092925651)) (node (lf 132507192107217) (lf 1004423676470984774) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 14429642887) (lf 963859940119330832) (lf 8117459203021131530290) (lf 14429642887)) (node (lf 32439015923739) (lf 94569274638376) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733439131) (lf 9396019212) (lf 121510733439131) (lf 121510733439131)) (node (lf 140753864818872) (lf 12616957960) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 1564815) (lf 927848737299611694) (lf 1564815) (lf 1564815)) (node (lf 106115557171361) (lf 7084369473998944649260) (lf 106115557171361) (lf 106115557171361)) (node (lf 106994141370981130044981282) (lf 1004418176765280294) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17248952513) (lf 990883183660941348) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 2483134469) (lf 3195205) (lf 127554489745446) (lf 2483134469)) (node (lf 129204227498123) (lf 1008919577168183374) (lf 129204227498123) (lf 129204227498123)) (node (lf 131405666967755) (lf 105565599039546) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846266603) (lf 1044936275599810616) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706443) (lf 3178861) (lf 108864805060676) (lf 13892706443)) (node (lf 33538930286629) (lf 8043537106642709839900) (lf 33538930286629) (lf 33538930286629)) (node (lf 64327672045651) (lf 8265096221399022469198) (lf 64327672045651) (lf 64327672045651)) (node (lf 7718199347) (lf 1062972121162809418) (lf 7718199347) (lf 7718199347))) (node (node (lf 14698111123) (lf 109964250284060) (lf 9002902921859335503928) (lf 14698111123)) (node (lf 9224227824150620029098) (lf 1008898681950601256) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 51133398294557) (lf 990868890211549196) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732084829) (lf 1098979471933243400) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 12953329809) (lf 837769597188259894) (lf 12953329809) (lf 12953329809)) (node (lf 1613893) (lf 113261241024556) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 936842187357421610) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 720932) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188959098322862084) (lf 3342667) (lf 8560226090190170095654) (lf 1188959098322862084)) (node (lf 59926403964941) (lf 119857707188314) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843434513) (lf 113262583201856) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507057823917) (lf 990895278490615868) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 114359947894924) (lf 3309941) (lf 13556711498) (lf 114359947894924)) (node (lf 93696104730989123407757334) (lf 1008892084880834588) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1098999269653364932) (lf 14965571592) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 13724936101522781667380) (lf 127556167467096) (lf 13724936101522781667380) (lf 13724936101522781667380))) (node (node (lf 103914386186381) (lf 92369915904040) (lf 9002956967253887303740) (lf 103914386186381)) (node (lf 68723839311925) (lf 927851485676027944) (lf 68723839311925) (lf 68723839311925)) (node (lf 1008927827197329564) (lf 122608700391460) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056863) (lf 936825693676011532) (lf 1056863) (lf 1056863))) (node (node (lf 88255274414891845003001860) (lf 100066497888310) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12027664488512300269574) (lf 954858784151732270) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16443547845) (lf 14966882372) (lf 16443547845) (lf 16443547845)) (node (lf 3359007) (lf 1044936275599491108) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11476885643) (lf 3424599) (lf 882798991359115306) (lf 11476885643)) (node (lf 11142112669538808283150) (lf 900812294114836496) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1008921229322158224) (lf 954876384122667086) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 16175194287) (lf 990899676537126980) (lf 16175194287) (lf 16175194287))) (node (node (lf 1745043) (lf 3539327) (lf 127558113624156) (lf 1745043)) (node (lf 35737953542185) (lf 117658213859356) (lf 35737953542185) (lf 35737953542185)) (node (lf 1108007568553853078) (lf 114355585286152) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16577880247) (lf 103358119837704) (lf 16577880247) (lf 16577880247))) (node (node (lf 778267) (lf 1080956280485314600) (lf 8707908145663846449220) (lf 778267)) (node (lf 103916332482716) (lf 8265096200508301541416) (lf 103916332482716) (lf 103916332482716)) (node (lf 106390194929471083827036192) (lf 127556167467044) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2023647) (lf 7305757406889440149516) (lf 2023647) (lf 2023647))) (node (node (lf 8486285992611741450374) (lf 109964049014848) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 114912455614661) (lf 109964048203828) (lf 114912455614661) (lf 114912455614661)) (node (lf 16040911015) (lf 14764728412) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 909835981346619428) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1335431) (lf 3440955) (lf 1099008059235991588) (lf 1335431)) (node (lf 15570763945) (lf 14228676692) (lf 15570763945) (lf 15570763945)) (node (lf 1053962173398212802) (lf 1008922871206674484) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175145161) (lf 936846585403932722) (lf 16175145161) (lf 16175145161))) (node (node (lf 774704907479523466) (lf 3514795) (lf 129754720993336) (lf 774704907479523466)) (node (lf 133603213631667) (lf 13422952464) (lf 133603213631667) (lf 133603213631667)) (node (lf 133605361377491) (lf 119860995244116) (lf 133605361377491) (lf 133605361377491)) (node (lf 141303419347153) (lf 1062972120894373958) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 12349341846) (lf 1080953530431176720) (lf 990889780731117618) (lf 12349341846)) (node (lf 94905178124558541550600218) (lf 8043555127638289121320) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 860288693293219852) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 13959299080) (lf 8389615707) (lf 8389615707))) (node (node (lf 4362346525) (lf 13423370292) (lf 4362346525) (lf 4362346525)) (node (lf 9445602264933595545760) (lf 7084387488397454164012) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1876163) (lf 1099000915765919782) (lf 1876163) (lf 1876163)) (node (lf 3219847) (lf 846770192460890148) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 6936804525309719674918) (lf 13221601413)) (node (lf 129205167022219) (lf 963886881576763476) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405666967695) (lf 109963646042170) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040943787) (lf 1004410481660166204) (lf 16040943787) (lf 16040943787))) (node (node (lf 7600842263877932630150) (lf 3309933) (lf 13154058308) (lf 7600842263877932630150)) (node (lf 11363464596172608782372) (lf 7084324429206577840156) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 64327403610181) (lf 8855446074954330406990) (lf 64327403610181) (lf 64327403610181)) (node (lf 16443662515) (lf 1062963868517261392) (lf 16443662515) (lf 16443662515))) (node (node (lf 8043618171440365453450) (lf 13087506460) (lf 1098979471933505592) (lf 8043618171440365453450)) (node (lf 1548349) (lf 7822239234749645635624) (lf 1548349) (lf 1548349)) (node (lf 68725987057693) (lf 105014769303588) (lf 68725987057693) (lf 68725987057693)) (node (lf 70926889558109) (lf 1098986069003108360) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 303139) (lf 109964250497078) (lf 303139) (lf 303139)) (node (lf 11953940565910645915652) (lf 123156845821996) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258149) (lf 1062942977796333610) (lf 7047258149) (lf 7047258149)) (node (lf 3326221) (lf 16375513124) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188972292932182020) (lf 3490127) (lf 9003056034351061729318) (lf 1188972292932182020)) (node (lf 59927477723149) (lf 123156242071648) (lf 59927477723149) (lf 59927477723149)) (node (lf 1513271052884099088) (lf 123158187999296) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 131957302050988) (lf 1062952873400983612) (lf 131957302050988) (lf 131957302050988))) (node (node (lf 5570453523) (lf 3187075) (lf 13959364688) (lf 5570453523)) (node (lf 135802102669479) (lf 900822190524940316) (lf 135802102669479) (lf 135802102669479)) (node (lf 48934106587159) (lf 778248) (lf 48934106587159) (lf 48934106587159)) (node (lf 16443662549) (lf 1044956066809110620) (lf 16443662549) (lf 16443662549))) (node (node (lf 12684894365) (lf 837761900606865448) (lf 9003002003250161090620) (lf 12684894365)) (node (lf 33538661785629) (lf 1008916278968844328) (lf 33538661785629) (lf 33538661785629)) (node (lf 1826911) (lf 111063492804644) (lf 1826911) (lf 1826911)) (node (lf 909407) (lf 6936741460621285212172) (lf 909407) (lf 909407))) (node (node (lf 88859811120682653817520134) (lf 12483584058) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118211393167559) (lf 116559910174766) (lf 118211393167559) (lf 118211393167559)) (node (lf 7986815079) (lf 13557555274) (lf 7986815079) (lf 7986815079)) (node (lf 3178789) (lf 990895278289027108) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1155085) (lf 3277145) (lf 107764085456946) (lf 1155085)) (node (lf 131403384971431) (lf 8855193839290336739344) (lf 131403384971431) (lf 131403384971431)) (node (lf 1080987069898621072) (lf 1008922878186094676) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 16040911023) (lf 1062957277017636932) (lf 16040911023) (lf 16040911023))) (node (node (lf 1745029) (lf 734172510832263184) (lf 134155988795496) (lf 1745029)) (node (lf 12953526455) (lf 10469998620) (lf 12953526455) (lf 12953526455)) (node (lf 1549291054346977364) (lf 122610311200776) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16577896681) (lf 127550328438792) (lf 16577896681) (lf 16577896681))) (node (node (lf 1319067) (lf 94562496708652) (lf 9002956972751445442630) (lf 1319067)) (node (lf 516151) (lf 8855446054063609479208) (lf 516151) (lf 516151)) (node (lf 1013431976714698912) (lf 129757338239012) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9445859000902036996286) (lf 8707709956493916209164) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 31338833174565) (lf 13087801408) (lf 31338833174565) (lf 31338833174565)) (node (lf 1044949476249747652) (lf 1638452) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 9076870068535266164902) (lf 15571083368) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3408175) (lf 1098987168514752548) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155653) (lf 3162419) (lf 990906273405468708) (lf 155653)) (node (lf 57727112241161) (lf 1638563) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 131954818023476) (lf 1663051) (lf 1663051)) (node (lf 1621357445551800360) (lf 16375513183) (lf 1621357445551800360) (lf 1621357445551800360))) (node (node (lf 9887652997285959254020) (lf 3178845) (lf 129754318340146) (lf 9887652997285959254020)) (node (lf 1071961176664227982) (lf 7822194185559232315408) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 63227757748243) (lf 1008926176720978010) (lf 63227757748243) (lf 63227757748243)) (node (lf 62129722695761) (lf 909835982755938374) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1237139) (lf 819744752043212816) (lf 7748461271151486107698) (lf 1237139)) (node (lf 12953526441) (lf 1008892086760243228) (lf 12953526441) (lf 12953526441)) (node (lf 51133398278219) (lf 129757338238984) (lf 51133398278219) (lf 51133398278219)) (node (lf 16443580601) (lf 990883183660941320) (lf 16443580601) (lf 16443580601))) (node (node (lf 1269911) (lf 927836092177694764) (lf 1098992666073038928) (lf 1269911)) (node (lf 1564847) (lf 864785690750517292) (lf 1564847) (lf 1564847)) (node (lf 876645) (lf 11140849702) (lf 876645) (lf 876645)) (node (lf 8657969249) (lf 9002956940865608237068) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1335443) (lf 3408193) (lf 101166210285606) (lf 1335443)) (node (lf 90068884478223274941366282) (lf 15033983072) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1695823) (lf 105565330604086) (lf 1695823) (lf 1695823)) (node (lf 1925227) (lf 1044940128856637490) (lf 1925227) (lf 1925227))) (node (node (lf 5301739535) (lf 3309923) (lf 114361826410556) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 131951059927056) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8929206032956583854226) (lf 123159664394326) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1153054011731804368) (lf 1004418179181199434) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 3959644179) (lf 89620667072540) (lf 8117414170323392626744) (lf 3959644179)) (node (lf 138001394393259) (lf 900815594260381736) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029609626) (lf 1004411577950584844) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 15838576648) (lf 16846315739) (lf 16846315739))) (node (node (lf 1319069) (lf 117660831105076) (lf 1319069) (lf 1319069)) (node (lf 581699) (lf 7822284272944942678060) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 860288695306485802) (lf 1892515) (lf 1892515)) (node (lf 3326211) (lf 12348489764) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4765048839) (lf 3293511) (lf 846767995316830246) (lf 4765048839)) (node (lf 8633913991695749628042) (lf 1008923975214694486) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8191291231262545068174) (lf 12483264570) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1941613) (lf 936852082962071612) (lf 1941613) (lf 1941613))) (node (node (lf 10035389081661512728584) (lf 3457393) (lf 114362497499206) (lf 10035389081661512728584)) (node (lf 65424767508519) (lf 783712100559470620) (lf 65424767508519) (lf 65424767508519)) (node (lf 134704470319301) (lf 8855446079352376918102) (lf 134704470319301) (lf 134704470319301)) (node (lf 16309182643) (lf 1044950575089516626) (lf 16309182643) (lf 16309182643))) (node (node (lf 10478020867438799962124) (lf 981891931620196380) (lf 9002893916859104002108) (lf 10478020867438799962124)) (node (lf 33539064504349) (lf 900825489865179176) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492372788973043740) (lf 1826852) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658419804) (lf 1044956066809085960) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1400995) (lf 963870386754863158) (lf 1400995) (lf 1400995)) (node (lf 954873085387358340) (lf 8265096202707324796972) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 7852564517) (lf 12819300408) (lf 7852564517) (lf 7852564517)) (node (lf 3522833) (lf 936846584397053988) (lf 3522833) (lf 3522833)))) (node (node (node (lf 5033517067) (lf 3293521) (lf 114360618450986) (lf 5033517067)) (node (lf 103365704237196) (lf 7084252365015470014480) (lf 103365704237196) (lf 103365704237196)) (node (lf 123709085573265) (lf 13826064462) (lf 123709085573265) (lf 123709085573265)) (node (lf 7584211047) (lf 1004413780731969604) (lf 7584211047) (lf 7584211047))) (node (node (lf 1728659) (lf 3506557) (lf 14093582418) (lf 1728659)) (node (lf 9076653869361651925142) (lf 8265006121918684200988) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804116164807) (lf 107764957872136) (lf 135804116164807) (lf 135804116164807)) (node (lf 7986896951) (lf 1099008066416705644) (lf 7986896951) (lf 7986896951))) (node (node (lf 14832345229) (lf 11275624488) (lf 936856480538820676) (lf 14832345229)) (node (lf 106115557187741) (lf 117659019165736) (lf 106115557187741) (lf 106115557187741)) (node (lf 1843423) (lf 115455096930340) (lf 1843423) (lf 1843423)) (node (lf 2105567) (lf 108861046964236) (lf 2105567) (lf 2105567))) (node (node (lf 127005875314855) (lf 963877535123947578) (lf 127005875314855) (lf 127005875314855)) (node (lf 127007083520135) (lf 12214255668) (lf 127007083520135) (lf 127007083520135)) (node (lf 7986798631) (lf 13959422032) (lf 7986798631) (lf 7986798631)) (node (lf 3326245) (lf 909834881834975268) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 1106053) (lf 3424567) (lf 990907372917112868) (lf 1106053)) (node (lf 57728185999369) (lf 119860190797914) (lf 57728185999369) (lf 57728185999369)) (node (lf 12175256455500754599946) (lf 14630469684) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638257865) (lf 1004406082942500914) (lf 15638257865) (lf 15638257865))) (node (node (lf 86321394720901) (lf 3342685) (lf 108863999754296) (lf 86321394720901)) (node (lf 63225610018867) (lf 109960826880016) (lf 63225610018867) (lf 63225610018867)) (node (lf 102158438020455122562727954) (lf 116562057658446) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13577380161132323209296) (lf 108858027212870) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12282159251) (lf 13087408144) (lf 8117414167024857743410) (lf 12282159251)) (node (lf 33539064487979) (lf 6862963506918730334248) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357895706) (lf 1004393985764278284) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 140753999134904) (lf 93464394285064) (lf 140753999134904) (lf 140753999134904))) (node (node (lf 1237135) (lf 94568939749420) (lf 1098999263142838360) (lf 1237135)) (node (lf 96718788228421268288241696) (lf 1008900880973856812) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 843843) (lf 1004410480183771174) (lf 843843) (lf 843843)) (node (lf 2105569) (lf 846767993437601828) (lf 2105569) (lf 2105569)))) (node (node (node (lf 872488965) (lf 3522881) (lf 114360350015526) (lf 872488965)) (node (lf 129204361732267) (lf 1597564) (lf 129204361732267) (lf 129204361732267)) (node (lf 100949364644900102929465358) (lf 8265069186607118663734) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 8255266891) (lf 882806688410271800) (lf 8255266891) (lf 8255266891))) (node (node (lf 11745239183) (lf 3260777) (lf 127555966140476) (lf 11745239183)) (node (lf 33538661834789) (lf 900812294920142876) (lf 33538661834789) (lf 33538661834789)) (node (lf 48933972369477) (lf 131956428636256) (lf 48933972369477) (lf 48933972369477)) (node (lf 7852679219) (lf 1004423676739420234) (lf 7852679219) (lf 7852679219))) (node (node (lf 10537361547) (lf 837759151358033948) (lf 882806687940509752) (lf 10537361547)) (node (lf 138001260109979) (lf 109962437492776) (lf 138001260109979) (lf 138001260109979)) (node (lf 68725987057755) (lf 1004418175020449804) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846119099) (lf 1098976173398310920) (lf 16846119099) (lf 16846119099))) (node (node (lf 1319057) (lf 10939760692) (lf 1319057) (lf 1319057)) (node (lf 1630403) (lf 927851485944463404) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 891806191083634730) (lf 1990851) (lf 1990851)) (node (lf 3227913) (lf 13556596772) (lf 3227913) (lf 3227913)))) (node (node (node (lf 13355901063) (lf 3244363) (lf 8707745999584586399782) (lf 13355901063)) (node (lf 59926403964965) (lf 1008926174237950042) (lf 59926403964965) (lf 59926403964965)) (node (lf 1712209) (lf 954873085050912832) (lf 1712209) (lf 1712209)) (node (lf 13429734148749317144620) (lf 103360469073980) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 114358941237388) (lf 3178869) (lf 129755660517446) (lf 114358941237388)) (node (lf 65424633258007) (lf 109961632186396) (lf 65424633258007) (lf 65424633258007)) (node (lf 14832804037) (lf 76972189384712) (lf 14832804037) (lf 14832804037)) (node (lf 68727329300533) (lf 1098993765584617535) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 10537361549) (lf 89620667662364) (lf 7748542341442337062972) (lf 10537361549)) (node (lf 68723570860061) (lf 8265006128515753967656) (lf 68723570860061) (lf 68723570860061)) (node (lf 123709890928797) (lf 122608163455012) (lf 123709890928797) (lf 123709890928797)) (node (lf 114852675792886373586534460) (lf 846753699786424332) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 55528894308389) (lf 1008906383028650038) (lf 55528894308389) (lf 55528894308389)) (node (lf 1630279) (lf 8855446056262632734764) (lf 1630279) (lf 1630279)) (node (lf 15638241477) (lf 14966816828) (lf 15638241477) (lf 15638241477)) (node (lf 3473693) (lf 846777889042399268) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13624254603) (lf 3277139) (lf 134151828045866) (lf 13624254603)) (node (lf 1062952877763674252) (lf 702640715028725776) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 132505178546321) (lf 15034024032) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194347) (lf 945863680263340100) (lf 16175194347) (lf 16175194347))) (node (node (lf 14161240211) (lf 3408255) (lf 15570108504) (lf 14161240211)) (node (lf 35737953558581) (lf 109961632776220) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 122608834625544) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2023639) (lf 91262015537160) (lf 2023639) (lf 2023639))) (node (node (lf 270363) (lf 981877088682983464) (lf 990899676335767620) (lf 270363)) (node (lf 105565801365676) (lf 11275305000) (lf 105565801365676) (lf 105565801365676)) (node (lf 1843297) (lf 14965997604) (lf 1843297) (lf 1843297)) (node (lf 2056415) (lf 127552744914956) (lf 2056415) (lf 2056415))) (node (node (lf 127005875298439) (lf 1080966176089964602) (lf 127005875298439) (lf 127005875298439)) (node (lf 8486430125394151096454) (lf 12482723892) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638257863) (lf 1564760) (lf 15638257863) (lf 15638257863)) (node (lf 3326247) (lf 1044942872669356068) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3211577) (lf 1062970465587003428) (lf 1597573)) (node (lf 15570641062) (lf 13825761358) (lf 15570641062) (lf 15570641062)) (node (lf 129207314800843) (lf 1008919572671742004) (lf 129207314800843) (lf 129207314800843)) (node (lf 15638241481) (lf 891817741525762098) (lf 15638241481) (lf 15638241481))) (node (node (lf 6346382602072256233604) (lf 3440993) (lf 12348751928) (lf 6346382602072256233604)) (node (lf 63225878437907) (lf 105562780467216) (lf 63225878437907) (lf 63225878437907)) (node (lf 118211795902611) (lf 131955220676686) (lf 118211795902611) (lf 118211795902611)) (node (lf 132507192074449) (lf 1044943978019749958) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14429905047) (lf 981874338628845584) (lf 9002902918560800620594) (lf 14429905047)) (node (lf 67623924949035) (lf 7600833269868454576168) (lf 67623924949035) (lf 67623924949035)) (node (lf 138003542139083) (lf 14966423564) (lf 138003542139083) (lf 138003542139083)) (node (lf 2056315) (lf 13153894408) (lf 2056315) (lf 2056315))) (node (node (lf 1826959) (lf 1008913530592428078) (lf 1826959) (lf 1826959)) (node (lf 141300197728441) (lf 900819992575393836) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 122606687289382) (lf 1892581) (lf 1892581)) (node (lf 17248821441) (lf 1044926379994693668) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 4630618117) (lf 3227973) (lf 129753513033766) (lf 4630618117)) (node (lf 102816082649227) (lf 1008919579315667022) (lf 102816082649227) (lf 102816082649227)) (node (lf 114912858300559) (lf 864793391358541882) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906726091) (lf 1062950674377728056) (lf 15906726091) (lf 15906726091))) (node (node (lf 11745222791) (lf 3195245) (lf 111063828348996) (lf 11745222791)) (node (lf 64325524332597) (lf 8264898035527627112476) (lf 64325524332597) (lf 64325524332597)) (node (lf 64327135158341) (lf 8043744299713359953998) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577896691) (lf 945870277333106768) (lf 16577896691) (lf 16577896691))) (node (node (lf 12550627467) (lf 10469269532) (lf 945857082723811384) (lf 12550627467)) (node (lf 9224227824150620029082) (lf 92367298658344) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605853) (lf 1044912086343999500) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084797) (lf 1044938474622779400) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 15100813457) (lf 878304194132918326) (lf 15100813457) (lf 15100813457)) (node (lf 1459221260487139394) (lf 116559775957036) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315726437) (lf 1004418177033715754) (lf 7315726437) (lf 7315726437)) (node (lf 3195149) (lf 14764703780) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061023700435124228) (lf 3359055) (lf 8117513239619590307878) (lf 9740061023700435124228)) (node (lf 33538124849165) (lf 119859854671962) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192721) (lf 116561118134336) (lf 62128917192721) (lf 62128917192721)) (node (lf 131957302051044) (lf 1004423675799896124) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 1204243) (lf 3342709) (lf 120959835799626) (lf 1204243)) (node (lf 101717107957927) (lf 85770228891676) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 122606686879752) (lf 1761367) (lf 1761367)) (node (lf 13724904574675183108148) (lf 127550328922200) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 121506572230797) (lf 107213658423336) (lf 1062952873400926268) (lf 121506572230797)) (node (lf 35738221912093) (lf 954873083440300072) (lf 35738221912093) (lf 35738221912093)) (node (lf 123160135155868) (lf 108864469516324) (lf 123160135155868) (lf 123160135155868)) (node (lf 1007735) (lf 945832893064970252) (lf 1007735) (lf 1007735))) (node (node (lf 88255274414894044026257412) (lf 107214598537270) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12027736546106338197510) (lf 105564793733166) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1099008067021611204) (lf 13289119814) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408159) (lf 1062950674377408548) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13624369291) (lf 3178841) (lf 8707854088174666743850) (lf 13624369291)) (node (lf 11142328850567594852366) (lf 92368640737296) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1080978823360086160) (lf 963883583377424462) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16040943823) (lf 1004423676336767044) (lf 16040943823) (lf 16040943823))) (node (node (lf 14295474323) (lf 92369916026920) (lf 129757136912476) (lf 14295474323)) (node (lf 1405154423445291048) (lf 119857237147676) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 9076798001593970114710) (lf 115455096930312) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 107756703219720) (lf 16577781975) (lf 16577781975))) (node (node (lf 188431) (lf 1080971124227833896) (lf 9003074065242245660740) (lf 188431)) (node (lf 105565801250972) (lf 954855488301465640) (lf 105565801250972) (lf 105565801250972)) (node (lf 141302345474257) (lf 127550328922148) (lf 141302345474257) (lf 141302345474257)) (node (lf 2023615) (lf 7748479264659274694668) (lf 2023615) (lf 2023615))) (node (node (lf 8486322021408760414342) (lf 12885426211) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 128106595147973) (lf 12885426228) (lf 128106595147973) (lf 128106595147973)) (node (lf 16577781959) (lf 14967079004) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 936857579513495588) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1597575) (lf 3473723) (lf 93469628776486) (lf 1597575)) (node (lf 1400875) (lf 14362894422) (lf 1400875) (lf 1400875)) (node (lf 981897982089117834) (lf 1080980466318344244) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175145129) (lf 97862910935090) (lf 16175145129) (lf 16175145129))) (node (node (lf 774704907278172292) (lf 3539297) (lf 134152767569976) (lf 774704907278172292)) (node (lf 837769598262853778) (lf 954873081829687312) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 120410953375891) (lf 123159530176596) (lf 120410953375891) (lf 120410953375891)) (node (lf 9445818464107210014928) (lf 1098987173548294214) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 1269787) (lf 89619862355984) (lf 8560280139982768406578) (lf 1269787)) (node (lf 103916399648939) (lf 8264916056523206393896) (lf 103916399648939) (lf 103916399648939)) (node (lf 138003407855771) (lf 846753702135431180) (lf 138003407855771) (lf 138003407855771)) (node (lf 8389615675) (lf 14093533192) (lf 8389615675) (lf 8389615675))) (node (node (lf 6509830173) (lf 1335348) (lf 6509830173) (lf 6509830173)) (node (lf 1153027620231151776) (lf 102266124582956) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876131) (lf 12819185706) (lf 1876131) (lf 1876131)) (node (lf 3260675) (lf 882798990016725028) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1613957) (lf 3162439) (lf 8560118003799113007142) (lf 1613957)) (node (lf 6862972516324592599178) (lf 981901280086278228) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 131405532717255) (lf 113262180548666) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846250187) (lf 891816085010505788) (lf 16846250187) (lf 16846250187))) (node (node (lf 1187857) (lf 3342701) (lf 120959433146436) (lf 1187857)) (node (lf 11363716799950966136882) (lf 900814493943431196) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 64327672045637) (lf 1008919574550937678) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880275) (lf 115455096979538) (lf 16577880275) (lf 16577880275))) (node (node (lf 1286173) (lf 927831143905607708) (lf 9003074058645175894072) (lf 1286173)) (node (lf 35738222026805) (lf 8264961092519480180776) (lf 35738222026805) (lf 35738222026805)) (node (lf 68725718556701) (lf 122606955348004) (lf 68725718556701) (lf 68725718556701)) (node (lf 68727329366109) (lf 990906273405468680) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 319523) (lf 13087719478) (lf 319523) (lf 319523)) (node (lf 11953940565910645915652) (lf 131952938975276) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852630117) (lf 1062972119015325738) (lf 7852630117) (lf 7852630117)) (node (lf 3375377) (lf 828760191729549348) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1138699) (lf 3539279) (lf 101166478721066) (lf 1138699)) (node (lf 103915460059277) (lf 123158389555296) (lf 103915460059277) (lf 103915460059277)) (node (lf 123709085573321) (lf 131954281152576) (lf 123709085573321) (lf 123709085573321)) (node (lf 130307833233580) (lf 891820491177246788) (lf 130307833233580) (lf 130307833233580))) (node (node (lf 10109185075051814371347) (lf 3219847) (lf 120960238452816) (lf 10109185075051814371347)) (node (lf 100617327796375) (lf 837755300919853084) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426915254343) (lf 1826824) (lf 65426915254343) (lf 65426915254343)) (node (lf 16443547861) (lf 1062970465587028060) (lf 16443547861) (lf 16443547861))) (node (node (lf 14832378013) (lf 864783498371137576) (lf 7453376426261984362564) (lf 14832378013)) (node (lf 68723570810925) (lf 1080973873006903336) (lf 68723570810925) (lf 68723570810925)) (node (lf 794719) (lf 111057050353700) (lf 794719) (lf 794719)) (node (lf 115457138689183988937637950) (lf 7674611223571009454092) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 100617059377319) (lf 13087752250) (lf 100617059377319) (lf 100617059377319)) (node (lf 127007486189767) (lf 123156980039726) (lf 127007486189767) (lf 127007486189767)) (node (lf 7047274567) (lf 13556768842) (lf 7047274567) (lf 7047274567)) (node (lf 3195173) (lf 1044938474622779428) (lf 3195173) (lf 3195173)))) (node (node (node (lf 15944059559947) (lf 3293529) (lf 114361155321906) (lf 15944059559947)) (node (lf 131403384971407) (lf 774698304234946576) (lf 131403384971407) (lf 131403384971407)) (node (lf 1728595) (lf 116561655332948) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 1062957271447494724) (lf 16040714415) (lf 16040714415))) (node (node (lf 116558702723204) (lf 756694357259911184) (lf 134156257230956) (lf 116558702723204)) (node (lf 12416639145) (lf 8265069172313467502620) (lf 12416639145) (lf 12416639145)) (node (lf 189121973370964) (lf 127556167467016) (lf 189121973370964) (lf 189121973370964)) (node (lf 16577896633) (lf 11140382728) (lf 16577896633) (lf 16577896633))) (node (node (lf 1319063) (lf 819749701120606252) (lf 9003002008747719229510) (lf 1319063)) (node (lf 516143) (lf 1008898683830009896) (lf 516143) (lf 516143)) (node (lf 1153045214564941984) (lf 134153237332004) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 7305793435686459179020) (lf 2105473) (lf 2105473))) (node (node (lf 22542605918217) (lf 927847087293972544) (lf 22542605918217) (lf 22542605918217)) (node (lf 114362699792580) (lf 113263120072756) (lf 114362699792580) (lf 114362699792580)) (node (lf 1908841) (lf 15839256684) (lf 1908841) (lf 1908841)) (node (lf 3440943) (lf 945866977925742628) (lf 3440943) (lf 3440943)))))) (node (node (node (node (node (lf 90119) (lf 3391797) (lf 1044949469739221028) (lf 90119)) (node (lf 31338833158153) (lf 1638595) (lf 31338833158153) (lf 31338833158153)) (node (lf 58829979639883) (lf 13422788660) (lf 58829979639883) (lf 58829979639883)) (node (lf 1621357445551783976) (lf 16376389748) (lf 1621357445551783976) (lf 1621357445551783976))) (node (node (lf 86321394720907) (lf 3244381) (lf 134152364916786) (lf 86321394720907)) (node (lf 8781505959233624260750) (lf 8855211853688846254096) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 102158438020456222141603906) (lf 1080983770759037018) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 13577380161132323242088) (lf 1004413780866187334) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1237127) (lf 837759150552727568) (lf 8707691962986127622194) (lf 1237127)) (node (lf 1581241) (lf 6420241649148895789096) (lf 1581241) (lf 1581241)) (node (lf 67626206978123) (lf 134153237331976) (lf 67626206978123) (lf 67626206978123)) (node (lf 17248886969) (lf 1044926379994693640) (lf 17248886969) (lf 17248886969))) (node (node (lf 1269903) (lf 963864889196724268) (lf 990907372917162066) (lf 1269903)) (node (lf 1581121) (lf 109962705928236) (lf 1581121) (lf 1581121)) (node (lf 942181) (lf 14966636582) (lf 942181) (lf 942181)) (node (lf 8657969217) (lf 8560280119092047478796) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1597587) (lf 3440961) (lf 103365233573926) (lf 1597587)) (node (lf 90068884532266470469812234) (lf 16107462768) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 44535523139655) (lf 13423263798) (lf 44535523139655) (lf 44535523139655)) (node (lf 7315742795) (lf 1062947375842844722) (lf 7315742795) (lf 7315742795))) (node (node (lf 5301985295) (lf 3342691) (lf 115461338054716) (lf 5301985295)) (node (lf 33538930286643) (lf 6346436651858344083484) (lf 33538930286643) (lf 33538930286643)) (node (lf 8929206034056095482002) (lf 14362312790) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153054011597586640) (lf 111057050468426) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 6107127827) (lf 107212853116956) (lf 8560136028093227171896) (lf 6107127827)) (node (lf 138001394393243) (lf 95668786282536) (lf 138001394393243) (lf 138001394393243)) (node (lf 9224371956382669815962) (lf 909804096918732812) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 16375513096) (lf 16846315707) (lf 16846315707))) (node (node (lf 10805813393) (lf 123156241842228) (lf 10805813393) (lf 10805813393)) (node (lf 614467) (lf 8265006130714777223212) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 882810541734133802) (lf 1990891) (lf 1990891)) (node (lf 3350935) (lf 12616957988) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208351879) (lf 3342663) (lf 8560136018197622521894) (lf 11208351879)) (node (lf 1417261) (lf 1008923977362178134) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125297806) (lf 8265069188806141919290) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 68727060930667) (lf 945860937725395004) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 114908697059469) (lf 3482023) (lf 13288276038) (lf 114908697059469)) (node (lf 65424767508503) (lf 95667980976156) (lf 65424767508503) (lf 65424767508503)) (node (lf 14295916741) (lf 1008923972597448790) (lf 14295916741) (lf 14295916741)) (node (lf 9224480056519836713138) (lf 1044950569250971730) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10478164982626875817996) (lf 1008895937198424092) (lf 7453376421863937851452) (lf 10478164982626875817996)) (node (lf 68723570860085) (lf 105564391079976) (lf 68723570860085) (lf 68723570860085)) (node (lf 123709890978005) (lf 122607492284452) (lf 123709890978005) (lf 123709890978005)) (node (lf 114852675792889672658288700) (lf 1098999263142838280) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1466531) (lf 963877534855512118) (lf 1466531) (lf 1466531)) (node (lf 1026930679425286276) (lf 954857687324721196) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 6778560549) (lf 12348809272) (lf 6778560549) (lf 6778560549)) (node (lf 3391763) (lf 945853783786012708) (lf 3391763) (lf 3391763)))) (node (node (node (lf 9597722763) (lf 3162451) (lf 120957688315946) (lf 9597722763)) (node (lf 129754989961386) (lf 85771570872336) (lf 129754989961386) (lf 129754989961386)) (node (lf 132505178595473) (lf 14228717652) (lf 132505178595473) (lf 132505178595473)) (node (lf 7584211023) (lf 936856481008582724) (lf 7584211023) (lf 7584211023))) (node (node (lf 12013723795) (lf 3539325) (lf 127557442535506) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 864776898684125212) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 118211661586583) (lf 107758515421192) (lf 118211661586583) (lf 118211661586583)) (node (lf 7986667575) (lf 9395339272) (lf 7986667575) (lf 7986667575))) (node (node (lf 14832607389) (lf 11274838056) (lf 945863679793578052) (lf 14832607389)) (node (lf 103916399599773) (lf 119858042454056) (lf 103916399599773) (lf 103916399599773)) (node (lf 1827035) (lf 122609640030244) (lf 1827035) (lf 1827035)) (node (lf 2105535) (lf 114358605185036) (lf 2105535) (lf 2105535))) (node (node (lf 100617059360903) (lf 981886984287633466) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023109831) (lf 954863182198259764) (lf 127008023109831) (lf 127008023109831)) (node (lf 6912794663) (lf 14094426194) (lf 6912794663) (lf 6912794663)) (node (lf 3162407) (lf 945863679390810148) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3506487) (lf 1098993765584617508) (lf 1138821)) (node (lf 10920940896786378440740) (lf 123158725419104) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 12175328513094792527882) (lf 15033172020) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15638257833) (lf 882810542271004722) (lf 15638257833) (lf 15638257833))) (node (node (lf 95117487743109) (lf 3318163) (lf 111063023042616) (lf 95117487743109)) (node (lf 32439150206995) (lf 9664102416) (lf 32439150206995) (lf 32439150206995)) (node (lf 102158438020456222074355730) (lf 117661569302606) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13577380161132188991568) (lf 122608834773062) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14429642899) (lf 927831143100301328) (lf 9002857882564526833714) (lf 14429642899)) (node (lf 33539064422427) (lf 7084324435803647606824) (lf 33539064422427) (lf 33539064422427)) (node (lf 121510733439179) (lf 765688908842614796) (lf 121510733439179) (lf 121510733439179)) (node (lf 135256306679992) (lf 11945787400) (lf 135256306679992) (lf 135256306679992))) (node (node (lf 1564823) (lf 11678277678) (lf 9003056064037875679324) (lf 1564823)) (node (lf 11806492703664705601568) (lf 1080958476085526572) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 942187) (lf 1004411579695415334) (lf 942187) (lf 942187)) (node (lf 2105537) (lf 891803990382395428) (lf 2105537) (lf 2105537)))) (node (node (node (lf 2483101701) (lf 3547567) (lf 11140792358) (lf 2483101701)) (node (lf 102815948431499) (lf 963883580894396494) (lf 102815948431499) (lf 102815948431499)) (node (lf 100949364644900102929432590) (lf 8265105215404137693238) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7181262891) (lf 1004413779926663224) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892722831) (lf 3309929) (lf 129754989428796) (lf 13892722831)) (node (lf 64325524299827) (lf 92369446043676) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327403610195) (lf 15033401440) (lf 64327403610195) (lf 64327403610195)) (node (lf 7986896979) (lf 1044946171204460618) (lf 7986896979) (lf 7986896979))) (node (node (lf 12550643867) (lf 878304192388087836) (lf 8117450199120411656248) (lf 12550643867)) (node (lf 138001260044443) (lf 11274715176) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555816989) (lf 76972190007308) (lf 53332555816989) (lf 53332555816989)) (node (lf 1130536563082215610) (lf 846777889042399240) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 1581217) (lf 8322048052) (lf 1581217) (lf 1581217)) (node (lf 1663171) (lf 1008916279237279788) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 1004411579963850794) (lf 1990819) (lf 1990819)) (node (lf 3293449) (lf 13959299108) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3260747) (lf 9002893904764476096550) (lf 13356032135)) (node (lf 33538124898317) (lf 1008926176385433690) (lf 33538124898317) (lf 33538124898317)) (node (lf 62128917192783) (lf 981894682815184960) (lf 62128917192783) (lf 62128917192783)) (node (lf 13429788191944845590572) (lf 122608163684412) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 936836693155233932) (lf 3195253) (lf 134153707094086) (lf 936836693155233932)) (node (lf 65424633159703) (lf 10469408796) (lf 65424633159703) (lf 65424633159703)) (node (lf 16443482325) (lf 12818087944) (lf 16443482325) (lf 16443482325)) (node (lf 68727329169461) (lf 120952655151192) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12684861595) (lf 107212853706780) (lf 945859281747066940) (lf 12684861595)) (node (lf 35738221977645) (lf 864783495753891880) (lf 35738221977645) (lf 35738221977645)) (node (lf 123160135155924) (lf 107764957872164) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056891) (lf 882782497342259212) (lf 1056891) (lf 1056891))) (node (node (lf 88253503491431971867082756) (lf 1008913531129298998) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 47834057990151) (lf 1008900882853265452) (lf 47834057990151) (lf 47834057990151)) (node (lf 16443613413) (lf 13154902084) (lf 16443613413) (lf 16443613413)) (node (lf 3490077) (lf 882806686598234148) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11476787339) (lf 3293523) (lf 8117414162626811232298) (lf 11476787339)) (node (lf 129754989961356) (lf 6346436645261274316816) (lf 129754989961356) (lf 129754989961356)) (node (lf 132506252353681) (lf 16107765872) (lf 132506252353681) (lf 132506252353681)) (node (lf 16175194343) (lf 1004418178778546244) (lf 16175194343) (lf 16175194343))) (node (node (lf 14161436819) (lf 3473791) (lf 15838576728) (lf 14161436819)) (node (lf 31339772813353) (lf 113260167282716) (lf 31339772813353) (lf 31339772813353)) (node (lf 999917328870719638) (lf 111063492804616) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 2023607) (lf 294920) (lf 2023607) (lf 2023607))) (node (node (lf 778273) (lf 1008898686447255592) (lf 1098986069003272260) (lf 778273)) (node (lf 105565801365660) (lf 8265069178910537269288) (lf 105565801365660) (lf 105565801365660)) (node (lf 53332555800657) (lf 120952655151140) (lf 53332555800657) (lf 53332555800657)) (node (lf 2056383) (lf 129751768203276) (lf 2056383) (lf 2056383))) (node (node (lf 6715398561535624495238) (lf 102265521143866) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 8486466154191170060422) (lf 954865381221548084) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257831) (lf 778328) (lf 15638257831) (lf 15638257831)) (node (lf 3424553) (lf 1062957271447273508) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1138823) (lf 3359035) (lf 1098999263142838308) (lf 1138823)) (node (lf 127555698237606) (lf 13826023502) (lf 127555698237606) (lf 127555698237606)) (node (lf 120410416439435) (lf 963886874261880884) (lf 120410416439435) (lf 120410416439435)) (node (lf 15638241449) (lf 1004411580500721714) (lf 15638241449) (lf 15638241449))) (node (node (lf 702640716170477700) (lf 3473761) (lf 120958627840056) (lf 702640716170477700)) (node (lf 92487031319406406267060242) (lf 8265006115321614434320) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 133605361361107) (lf 13825441870) (lf 133605361361107) (lf 133605361361107)) (node (lf 141303419347177) (lf 1044943972181205062) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1515671) (lf 1008895936393117712) (lf 936846584934170674) (lf 1515671)) (node (lf 94905178124558541550665770) (lf 7822194198753371848744) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 121510733373595) (lf 801717705861644300) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615731) (lf 13288128520) (lf 8389615731) (lf 8389615731))) (node (node (lf 8191210140627507527822) (lf 102265520603188) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 869299194305118368) (lf 100067101294636) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1925349) (lf 1004423674323501094) (lf 1925349) (lf 1925349)) (node (lf 3162371) (lf 1062940778772611108) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3260741) (lf 134151559610406) (lf 4630814725)) (node (lf 129205167055019) (lf 1080977171206242382) (lf 129205167055019) (lf 129205167055019)) (node (lf 131405666967751) (lf 13423296570) (lf 131405666967751) (lf 131405666967751)) (node (lf 15906726059) (lf 882810542942093372) (lf 15906726059) (lf 15906726059))) (node (node (lf 13892706439) (lf 3244397) (lf 114362363281476) (lf 13892706439)) (node (lf 64325255864357) (lf 756690507627036700) (lf 64325255864357) (lf 64325255864357)) (node (lf 51133264076869) (lf 8265105228598277226574) (lf 51133264076869) (lf 51133264076869)) (node (lf 16846332147) (lf 114355585351760) (lf 16846332147) (lf 16846332147))) (node (node (lf 14698111115) (lf 10940022812) (lf 8117513249515194957880) (lf 14698111115)) (node (lf 9224227824150619963546) (lf 900819992306958376) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 68725987057749) (lf 1062926485121916940) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732019293) (lf 945863679390810120) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 15101075617) (lf 864791194952532022) (lf 15101075617) (lf 15101075617)) (node (lf 1459212463387459588) (lf 117659287601196) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 7852597349) (lf 122606955724842) (lf 7852597349) (lf 7852597349)) (node (lf 3244301) (lf 15570108452) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1188972292462395396) (lf 3408207) (lf 8560280133385698639910) (lf 1188972292462395396)) (node (lf 59927477723173) (lf 1080987066810892384) (lf 59927477723173) (lf 59927477723173)) (node (lf 1513271053890756686) (lf 117660629778496) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 1080994218402152620) (lf 1044940129527726140) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5570224147) (lf 3252619) (lf 129755928952906) (lf 5570224147)) (node (lf 135802102669491) (lf 100066027552796) (lf 135802102669491) (lf 135802102669491)) (node (lf 48934106587207) (lf 105014769303560) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434676543674628493180980) (lf 129749620613208) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 121508719730843) (lf 819747502097350696) (lf 1098981670956761148) (lf 121508719730843)) (node (lf 68723839311917) (lf 963880282695057448) (lf 68723839311917) (lf 68723839311917)) (node (lf 121510666338460) (lf 108858027065380) (lf 121510666338460) (lf 121510666338460)) (node (lf 1007727) (lf 990868890009763852) (lf 1007727) (lf 1007727))) (node (node (lf 1368103) (lf 864793393975787578) (lf 1368103) (lf 1368103)) (node (lf 12027736550504384708614) (lf 13423198254) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1892455) (lf 13288333382) (lf 1892455) (lf 1892455)) (node (lf 3473695) (lf 1098979471933243428) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13624500363) (lf 3211609) (lf 101167015591986) (lf 13624500363)) (node (lf 11142328850567594819598) (lf 7600815242275805528080) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 1080987069898670224) (lf 963886881912307796) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16040943791) (lf 1044942878508122180) (lf 16040943791) (lf 16040943791))) (node (node (lf 1286277) (lf 102265520676922) (lf 134155183489116) (lf 1286277)) (node (lf 106115288719529) (lf 123155772080156) (lf 106115288719529) (lf 106115288719529)) (node (lf 53332287348821) (lf 6376062984) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 114354578292744) (lf 16577781943) (lf 16577781943))) (node (node (lf 778255) (lf 92369916493864) (lf 9002920943954426413126) (lf 778255)) (node (lf 532543) (lf 8265105207707556298792) (lf 532543) (lf 532543)) (node (lf 123709890896033) (lf 129755190755364) (lf 123709890896033) (lf 123709890896033)) (node (lf 1958111) (lf 846753701665669132) (lf 1958111) (lf 1958111))) (node (node (lf 8486322024707295297670) (lf 12886237248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 128107132035271) (lf 1008911876090232884) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577781927) (lf 15570821224) (lf 16577781927) (lf 16577781927)) (node (lf 3326251) (lf 945864778902454308) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1204363) (lf 3506491) (lf 6936741474914936373286) (lf 1204363)) (node (lf 32438747504683) (lf 14631067738) (lf 32438747504683) (lf 32438747504683)) (node (lf 1053955576127045770) (lf 116556554731572) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132506789159081) (lf 122607492595762) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 774704907479523460) (lf 3162467) (lf 107764756545596) (lf 774704907479523460)) (node (lf 1089973376620322978) (lf 113259361976336) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 8929206034056162730178) (lf 131955623329876) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 1153054011731837160) (lf 1099000917913403462) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1946378259) (lf 756694358065217564) (lf 9003001997752602951730) (lf 1946378259)) (node (lf 103916399648923) (lf 8855211866882985787432) (lf 103916399648923) (lf 103916399648923)) (node (lf 9224371956933029675210) (lf 882810539720867852) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255332443) (lf 720904) (lf 8255332443) (lf 8255332443))) (node (node (lf 4362346513) (lf 1597492) (lf 4362346513) (lf 4362346513)) (node (lf 1153027620231119008) (lf 900825490133614636) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925351) (lf 11409285162) (lf 1925351) (lf 1925351)) (node (lf 3285391) (lf 936842186350477348) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3211591) (lf 7231970444888118886438) (lf 1105927)) (node (lf 8633913991695816810658) (lf 1008922875703066708) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 113813078204559) (lf 116560715481146) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846250155) (lf 891817742196850748) (lf 16846250155) (lf 16846250155))) (node (node (lf 18143082815497) (lf 3285391) (lf 127556503011396) (lf 18143082815497)) (node (lf 1499191) (lf 94568469331996) (lf 1499191) (lf 1499191)) (node (lf 121510330785989) (lf 8265105231896812109908) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880243) (lf 122609640079442) (lf 16577880243) (lf 16577880243))) (node (node (lf 33537051025421) (lf 954870333855924252) (lf 7305793462074738245692) (lf 33537051025421)) (node (lf 35738222026797) (lf 7084387486198430908456) (lf 35738222026797) (lf 35738222026797)) (node (lf 12839492374438441861204) (lf 516132) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 68727329366077) (lf 1044949469739221000) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 352291) (lf 927841589735833654) (lf 352291) (lf 352291)) (node (lf 125908377215173) (lf 11543740460) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 12819251250) (lf 7315693637) (lf 7315693637)) (node (lf 3408145) (lf 846774590507466788) (lf 3408145) (lf 3408145)))) (node (node (node (lf 2885787659) (lf 3211601) (lf 103365502009386) (lf 2885787659)) (node (lf 130304812884139) (lf 131952335093872) (lf 130304812884139) (lf 130304812884139)) (node (lf 132505178595529) (lf 12885917760) (lf 132505178595529) (lf 132505178595529)) (node (lf 131957302001836) (lf 891820484734795844) (lf 131957302001836) (lf 131957302001836))) (node (node (lf 1237139) (lf 3375485) (lf 127557308317776) (lf 1237139)) (node (lf 135801968418983) (lf 900825489059872796) (lf 135801968418983) (lf 135801968418983)) (node (lf 48934106488855) (lf 105015306240008) (lf 48934106488855) (lf 48934106488855)) (node (lf 134706416615636) (lf 1062972122370768988) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 121506840682637) (lf 109962438402088) (lf 7748524331441874059332) (lf 121506840682637)) (node (lf 68723570810909) (lf 109962438082600) (lf 68723570810909) (lf 68723570810909)) (node (lf 778331) (lf 122609103093796) (lf 778331) (lf 778331)) (node (lf 2105595) (lf 101164465455116) (lf 2105595) (lf 2105595))) (node (node (lf 96218610196615) (lf 927843788759089210) (lf 96218610196615) (lf 96218610196615)) (node (lf 113812943986823) (lf 131953073193006) (lf 113812943986823) (lf 113812943986823)) (node (lf 7047274535) (lf 14966931530) (lf 7047274535) (lf 7047274535)) (node (lf 3227941) (lf 1062952873400696868) (lf 3227941) (lf 3227941)))) (node (node (node (lf 15944059559941) (lf 3359067) (lf 11946098738) (lf 15944059559941)) (node (lf 855780147877691534) (lf 6715389541134645952528) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 50033618231379) (lf 981902379933450326) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 1062972120760156228) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1237015) (lf 878294295977984016) (lf 6936804531906789441586) (lf 1237015)) (node (lf 12416639145) (lf 8265105201110486532124) (lf 12416639145) (lf 12416639145)) (node (lf 189122443157590) (lf 127550328922120) (lf 189122443157590) (lf 189122443157590)) (node (lf 16577798329) (lf 828753594659684360) (lf 16577798329) (lf 16577798329))) (node (node (lf 1319055) (lf 837764099630121004) (lf 9002956974950468698186) (lf 1319055)) (node (lf 1581247) (lf 783720896652492844) (lf 1581247) (lf 1581247)) (node (lf 9445746397716005126304) (lf 134155384815652) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658067569) (lf 7748515293456293724172) (lf 8658067569) (lf 8658067569))) (node (node (lf 57727112241189) (lf 981890282822516800) (lf 57727112241189) (lf 57727112241189)) (node (lf 127556839325892) (lf 116561655005236) (lf 127556839325892) (lf 127556839325892)) (node (lf 1621357445551800420) (lf 15838576735) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3457327) (lf 990902974870536228) (lf 3457327) (lf 3457327)))))))
set_option maxRecDepth 524288 in
private def p33152 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xcd295ec1b10af90896314805f0b26089445387f790421fda95dc0e50949402e80584b109563fa2805d00b096e3f9a95ccd711ace12ac6b6449f8ace15a424f52b78bee17cc3bd52b584b63d2a959c3b101ca128a958c3b109454abe2ee80430c06015c956c8af0f5f223c3d752ab82120b9a954c1c30bde07c28e7c0a306f619a43c28455248e1a343fcd1cf0ff14a9e05182768d63179435882cb0b26076c3d388a6866f0e0419b52a5825e05aa951c64100ee090a142c38505094a861bf81a9072d4a7e7ac8f6104a23dba94ec5b90c054a6e14092998cf619dc2d844fd89ae13f21dbc3a3076d4a5e0df805f044d160623487910b014a5620183ff086e0fc2949ca9b15d202045d547f184a61fc21cfc795073d4a462dc83baa51f3c440608f5ea51b1da43af8710a5171dfc3a35289821613c2943c3810d6e1aec19c5285806a0ef2941c1bf00ca089a1dec5bf07791fc62df8629074606fc02f8035044e1fc41de4839911e20e28d5c17b030a046a451c1c7020e039c0fa85a105411fce2cf85a10e5d1fa62cb85990e5d1f4e2fc91aa8f830dfc3ca81b70735040622a81a10f0a1574334837d01460c2c448889711d6231c3e987f911d21f04462927f04ee030c062868b0d1a08742ef804100be00b431485b5044e1fd43f9888f11ae1e8445187e90016164c0ed81010dca05e43ae811d0e2a0cda940c795036e0e7293fc66906fa028c13a48c391c2238c461527d8cd2192c345527b8f060e3293cc55d0f0a11542b8527783660e728cec091011646740238028a4eb0e8c2df83b8a43316f40179218a4e7472c3ed5271875a15ac2b483f0a4df06d492951758f2a45d2402c6ff0e0e1dea069c8db10090336069817f019945d62b281b70b013fc67f885c50b8245d27f8cfef0b7a3fc2936cfa903fa40a2168c37b05a149ae01883b900a61eae3d58832a4730ddc91c526980620ee2933c3ad009202e41f8526585aa46aa931c455089e2a7a930c82324bf23ac3fc41478aba15c40a3889324bb238c3e5525b835e4966085811aa4af1e142ae8667085e1a3492ad1cf10a9494e05680d0813f3ebc81681fd1e35026e04d800f013d07ce0e181f2a4a301b420f51ab838646aa927c37f0f1e0bec1cf524d86fe0e7a925c1230a194926334868ca48f19a40ec8276888f15ac05c8446a48b01b421052438e4a125c29152418b9218d432c523f8aba068c91c8571247b20ac44cc89b113148ee1bd82f12473068c1c8417586f60764334827702ea0b4a91bc03923b200a291ac109035e0be408d52338e4604a418c523187021cac336877aa45f15942a6857ca45b159c1c0872d0ef548ae01e83c6a4531b1407782a0a41b164c906864ea44f16ec0e952258bce01141eb5223835a046a910c1fd243f3efc02a921d8fba1eae46e87aaa43719cc351521983761c4e15c825703a91c3e38987610e1d485e45b87dea42b082c7df52138e7a193a908c02d0182020a907c7991061483645988db113d482e0dd803304b20752904c6270c99481e0dd82b904920752902c095029a05640cb52038646065a900c3b90c9e47f641a88b791ae22da3f8d1fd0fe11e7e3cf88d10dad47fe37c811505c9212642491fd91b620c28fdc84911b61f6a0e8c035037e092c2e381d0a3f31a5c348877aa3ef1b0c39682a2a3eb1be408a84f0a3e705e444088e30fa947c6042884911b61eca8f7c6fb0e021dea8f6c03b078d47ae33886a2a3d305fc0be82850ee20b9a8f3c673050947960358094a3c715942c051db875e476a8f0c5ef04220b6402581f4a3bf0464353c117032d1a8635087630d4d4776313864ea3b7190403b841ea3b3038406f8196888f19f422351d7870a0a0a8eac56b0cfa112a8e9c2511f4146760a681590116065c06f81c3012e00a40a6815923393f660e38fd88fdb15ac22347a78f4e1fb2422c88f108947463ae868d11d2473e47588c0907b236c42447998f3220f28e6c83d11b622a2428c3ab10a1472e46d87f0a39320fc42551c78216065a436c79f10d947162ee83d49157180c3cdc79b1155470e301858b0da146ee2e691ba907f1e6c41f51c1909a235c43551bf8c9e212446d88b2a37b1dfc34651bb87560fe41e348518ba613441e5427f870a09fa3d1c7a310a11f9e46d87e690271f9c46d8812a373235c3f951b78bbe180a8dac8972367231c3e0465f821e044c014465b8cbe165c32d410d8222043401451b1820e0414014439d86fe0e728d7c0a3018946b635185c90d4946ae02781f4871f0ddc1c751a981c60a828d3cf5904b241aa8d2cf4b1f72094c7cc510f838609e411e510b84b23dc27f0cfe1095612dc8954fe1a25a12c489a4fd981c61aec1504fd7834a3f46084811a9f9705fc0c3816a9f7f06ec0e84fbd8386168414d81f6856b0ad47de8fd6854f3f447df82a705663f127dfd10b05523f627decfbf1fc20aa488742b59f7a0ad415382b31f9544a689482b505663eea8d1c3b122a6286c510847f1439448e3b3875f025e0cd27dfc2ab056e3efa884cfa7056241e27ebd1231f7b3f5c15782b91f793f5e7eb82ad221144a67d282b92139448e7e690ff056244a2881cc6f18da115454d4fd1a2063f441569122a3431d9c3b2919f808e46760258196a33700ec1e55199807203f28cbc25b04a23d628cac25104ae3e628c9c1a30719) (ReplayFast.packedGroup 6 0x4ce60cd93378f0e0e3a99ac7c310554cce05691d6a6631e241c7532f815a4c32996c789071e4cae91e8570a65302942165327918a1a32992c82d11954c8e0da857ca643425425d908aa63f11ac98ec1b523c54c6e9888572a63306ac2be5317815a032a98ac17106354c4e2b8931191322322987c0ad04524c3633991d6a61719f48eb53098cd609da983c5cd07854c160629303a5221a323e6d1b30f994c064368836a5ff1c6c28548c391861d2297ec8d111494bee3a492ef91a2224a974d27925c746d406252dd840a3eda1cfc37f073d4ad641c87c68faf1fdc3eb52ab8f421f1a953c17911414a6e061868b25231f14465527d8ce2112293dc5c325c549ae338869ca4d30f6c2795257814a0312925c673050148fe07786c5054548ee006801901f904061c08100a44f0e14974519d80724672902c039240908960df8224a443173c32a5201874648028e1c5b723850a0e0e18282a427070c977520787064aaa358c1bd0d6147a61c2929a828f06740a351c5874649aa8d7c02f2441464e0e192dc91e71dfc93e48f18b7a484a477c377247d23b6227925691d700c494848e984ae4ad2471c37d254d228e08488a291c30ddc93d43bd87460ef246ec3a324d1236e2af924a91b306048f448d7874a4712463c5c5240d226e0dd9226911f1e2491d41cf8376073a1c8c377072109d61be8274844706fc1114227837e089a209c3a70825220e0cf91ae8ae315742b843d1874a0f421ebc3a507ad0b4e1bd82d283b706f40ed427786fa09da139c37d04e5103e1d3840e862f0de418b41d38376074a0eac1bb03a90a5e0e08296905f0ddc8c9438d86ee0e321c5c37707150e261bb838887730e8c1dc43b587460ed2245c3a909150f4e1d283d287ab0e941ea43d9874a0f62243c3a9090d123e1d4848e89130ea4244450d8abe1432216c563085920b6417882c902320bc4084803905e200a3e2c82f0f8905e644d81788f9f226c3e7485b9136216a410c89b11051f0e44d87c28017208400547e590421f923ddc8210f751ec641087b08f43223c3d0488b911e222a43ec88f10f9219644788648f73223c3dc486f911e21ba462c8c71189216646388588fff231c3ff480991b22022439c8d910e5037647180dc91a3238c470488191c6220240cc8e31031201e4718806913f23ac44f487f91d621fa42ac8eb10a9205e4758816901723ac40548bf917e2342444c8bf111121ee45f887a910f235c443486191ae2182426c8d710991ede46b87b690ef237443b485f91ba217a40ac8dd10291f6646d87d88f2f236c3cb486791b6219a3aec8ef0eb9229e479875c914b23b43ae48a191e21d7244fc8e90eb9164e45085928fb3227c2c947d7914e164a3e3c8a50b2505e63ec81788f4b1f5c0bc40dd8f8e0372005c7a500151e863d0800a8f3b1e7400547978f2e002a3e5c19d0aba15c444988e30f964b1a389c1bb0b7a1c4a97cc03d099a0f2a18cc37906310c6e1bc831a8a17157c28544e38ac2138a217c563085d10361d3840c88230e9c208440b874e102a246c3a909194b661d592d88b0315942c0439f836e0e7a95ec5652579466e1d5919aa51315a494452bf838a4afa95dc3b1257549962fc9264a4f3068493c52f78f1248e2941c62f250549161d79244a4171704905522f835648ba8fbc1c723ed48ce1bc9232a4a30ebc9285225874a4892915c3ab245547b61d591eca487159c92151e7870a479a140c38505010a1e1c28286889715ac225423d838a08f2120c1c5048108fe0e2823e87930eac1e443c787560f1a28fc5670a3d0f161d583c487970eac1e543c387560f0a211c3af084510761d7841c88370ebc20d51a9838e46a2222c56b0889110e2b58442889315ac22442e387060b8a173c38305cd0ba61c182e886730e0419c433387020cca198c381066107d60e181f483e3070c0f841f7838607da121c1c50485443e037910e853b071c14e42a1838e0a82253c3b1094d12861d884a083df070c0f743ef875a0fba27ac56909e913ce2b484f289e315a427842e587060b92152c1c705490a7e0e3829e8547071c1514245838a09121f8c3ad07e10fb61d683ec87d30eb41f443eb875a0faa20fc3af083d10861d78420894b0ec425244ed8ad213b2277c56909dd0e661bf839887370dfc1cd439786fe0e5a2bec5650af9149e2b385268a47159c29145218ace1482292c5670a4915ee2b2857a8af315942bc457f8aca15fa969c3ad25a54b3618092cc893f0ec424f52a3838a4a8a8fac56923e948a60e39228a3ff0e0c8ff51bb807646ea8f0c1c323c14bd601e8850a5e719cc35252f181a2011c0f9428383de07d42f98282a5df1f4c0fa85ef07fd4bb67dd873d1f694bae07280fc8fab1f540bc52e981ca476494492668fdf23643f7480d91b22032973c6730d3d4b960d680d0a5c71b541dd92e19072234a96fc1af07394b7602392d103e54b6e2fb85ef0e154b662e883caa5af06c408d52d5809e0ffa969c04f0bf20fc2968c0b5016200a21ddc3a307754b3e2d1801d03e54b361c186ef02120b92251c3b109454b2e1c280ad23cd4b0608592c0a593066c1a092c782420522962c19d113a05243e8c82f0fa115ce2ae8572a58719bc33685b085c30e0c08482e089471b1425152c18ad21bd41f084f2894703bc25152bf875e19042d843358702)) (q (ReplayFast.packedGroup 6 0xf42a5fc50f248952f6032862f082152ee0308084a97305a41b854b78ba6132c8cd54b58c6a1952a59c803114d52c623380d0a9470e041c294a2a95f0e041c2938a97e31aec14f434186822fc2a56c8bd010952ae02f8084a9531fb41f854a782ca4662a52c6b90dbd2b265658ac906862b52a51c06b047952862ee804307ad527e3b387750e2152762ee929ca93717b41f754998d66036c245549781f20dbaa4ac1d529271b54a48c8bf0fc1523e35686d4a91b063c0c0811aa9171ae495d54898ece1dd438454878cd21a2a9c8c463272149f6233927ca90b0d4c470548386f21c7444f4c3198622fcc1a18bea98630d1c1a98c30a9030d0c08186e705160bb416888e11016208aa3fc78726af067c9ab547d959a301c1a68beaa8f74ddc7df5479838a070c14054778f16187434f53ad8d864eb29f7c02925a24fba0f0d1d7050a08b40f085b0a8eb06c4085857d0ec213ca237c1b508de4e42a39d1e302fe1fb2a38c6370ca94ec605393b0a8df0d7c61a546d8ec21dc434f52ef8a5a1c6c3c0819d27260d7c977546b835e0e5aa34c02f040e171415b946780ae48740e95465808200c402b87ab076d518e09c872d0a4551863c6870ca8bf02a40558028a8bb1534a2dc78d26314cd699a8390a8b3048438e8318a8af1e042968570a8ab1e3423a91e2a8a70da41ce53cf834211449e754518dce040c169544b860a512a5bac53b16e9513e1038fb6a89b171c1dd544b8f1e4932a24cf112132082c7d2523780d6071491b544780d60272a22cf5f04b23e927b4cfb321de09647b45443822a13d2a20c71b25f5442e7dd910b21f903a607680e9032d50fe24884eca87b003400b809ca8770e040978196a87304bc19b53bd9f7a4ef2a1bc67d01721122970d2e10da150d61258d40a8673e9c7b0824b20bd4ffe08193fea863503415a542f80d650b631b8240a857498413a533183464cc2a14c19f24fe1e1c92f88230721509e091853302914fce39193f2a777227c9dd5425814a06642289423a72646d68da80c2a7971e140d093caa84302d40f38284a83f03cc07d80288f4b1e94061541d892213c2a08d41102660a72a0dc04103b5500633e9400a83309fc0c682e8a82348a4a08829e8f2b1e542be54178c7e090aa0ac71b0e914fd69fa8148a8270ac479354118d86148a42cc859112d48ce1459232a81f0a2c18c540982065022a06c0e30539502e08a84f2a5df4bbc3a354098ac20de4373828b10230b4440888a6a5f71e0497d5407a5a20a12a02c3b1075e1482a01c28b20f1500605c8284a7e7087c93f93f306354ffe37382d0a7fb046c07d91b0a5371dfc0cc864b01024a6a9fdc1030dce4a9a9fcc1870fd94fae17b924d0ec21d8c9f553f78fa2052a9fac7cf103d4fce40c87faa3cb00e48f253f1807202523e5c53b0f954fbe11591d6a7db061c29245938f36164a3d1c42f085a17743d18410a7d70774142818d05cd4fa624891f4a7cf07641779024a7cb049418c538f86c64e3a985c0b926154f8e04193e18f7620ea9efc22700821e843fa53dd8f3620ca9edc1d70bfa08622bfc1ab0afd4f6601d92d8a75f0e049d75005830e034226dc82102461c6c0bc84db0a153cf63c48f3d200a23ba9ebc1310a9205aa79fd1b10235239e120823d0c82239a781c3db07f53bde79f8ef703fe3c0a802c20720094f560d2816a9103220444953d3871e052c9e8c7cf10554f3e05280c2a79b4ddc1dd53cb8cce029494d53c9a1c2095c7d753918f22478a9c7d39104520e740bd817f271d4f1e0d380caa78b22642b853c38f2649da9e0c09126c104ae095812d00514efe08584f2a77b0b7415047a5a3661e9242bc88110ad4eee460868aa7730f342fe83fea74b19a4051885d10aa1f1440188c127494ede33480a31122225c92f91b3118a4e9693f93a5018522f63dd88bca76b215421653b38de21dea9d8c66b08594ebe3938335275b1afc3bd53ab83524ea63c9839ca74f19ac13a53a584a61a2a9d1c60327431e6c3ee47a38f461f1a9cfc03501094e7631f8244a7371cac19b5399834a046a9cbc0a30cd24a6a9a3c359268d4d8e0cc9393069a4d8a9cac0a301854e4e29d87810ae14e46114875f0ec60cdc0c39350a493225c46291b31122497c05186692492238c10280c4a71f4d449c6c76b066d15fe3c8857ea71718dc11f51c78ad2471a9c4c783270f0e3c3a4938591a220929c1c0f701e200a29c0c21f06354dfe3ca934c8f6b0214301879b0f694cb60d1932ca6fb02b49b0531ba6361a2a9bdc03b07894d3e3c3934ea6f309fc142867704854dde3f2883aa6eb028c10f80c324fe4dce92f87bca6e3029c2175291a522030a9b7c79326994db63968526a69b06bc9a6536b823e05229b4c6530b614d9e047808900514d96293852509221562271c6e70206138a9b1c1210a764b129b0c1ad01954d7e22a932ca6bb042417253298cce4ca29adc0a326ad4d6601c8096a6af0e3c99a80c2a6ab02ac06853538cd24d3a9a8c22923ad4d3e99c93250d154d36181924c91cf04e429247d18fa2239a7aec2591eb94bee97d8570a69717bc0f953498ba20f0a9a3c783071d4d160d591e2a68704c429253418cce10b299fc5f907dd4cf690b864ea62b1c744798669043e230492f8817262a09d299dc8c90d191a3e09c872d0a491a2634787510d11) (ReplayFast.packedGroup 6 0xd4ca429569a70a1d1aab3c00d0b2a0f1aab2c4a9095a34b4ab1c5690ace558224fc6b9093d558607284a0aabf059c2a94d259a4a4b4c686555d8ace15acaadc635083555663c0874caaaf1cb409c8336a70f1e0c38d9386aaab06bc183924ca67f013c99f4ae38a5214b42918ae2aaa71e2c3884601876a4f7430055518406180aaa7c2d51f7a0a82aa6c6810ca9552e3118671100955262f7951caa8f07fc0ed4e5d80c23972aa2c58f0919550e34c86550c6618c44025541863a0b5414e553fa9d2121aa9dc47d0a5254eaa9ec2b904aa0752a9dc51f2a73141464d55378c6e097c32e55358c6e1962a99c5a103e954c631a841eaa5f1904210552da7423efaa95c061010554a62a785592a4f04c429354dd84161aac06d94dd29f1549618e82a2aa470184313840eaa4321bc3fa551f8c52094c94b551d85aa07d2a0dc5df2835546e2ee8602aa330b541505517821613baa21c6f9288554562cb859508620fb400b841eaa2700dc0ea51bf80c2189c8df840e9dd300cc0178ee8aa2308bc09a83309ca300e407e801f0139388672882ad1c41543e28792baa973098c1c0837f2971543600f8098a7a7066c9e9550b84ba528aa80c0db0d661232a79c5cf0dbd52962e794a4a9d722fc45c54d98c8a099aa68c0170131525e008801f012d519e0fe81d2a79b05a41b7521787763b8e980848a9da7007c14e4ec5852207f466c4e9d87020e0ca064e9587020e146774e818b4e0a7a73bc2591f7d39ae31488f09cbb14142084e57a42e1932725c0850a6a4772723c055255a180271fc5dd0c0138de04288bd23b938ae8e4840e9c4b1fd43dc94aa9b071ae495842919b0653ac1484e0f806e00c46674e098d7216c26eac163013937163d583ba9b4f0adc0e94da580620eec3d580549b4709bc1328637048935ce1c18385255208446e247c7908a1f1a3ebc62f0fae4a0a6b4c20d006253f26aac7b12a05353e2cf865c99fb0e041c18385047e534411e4291a9e60a44674cce90b7616e46a74ce99cee171c6b94291a9e60a446c14ce58b3e195266bd4870ff2238a600c63524a12fae09e855885230a443b3877517d652243888d551a9d2fae3b387750e120a4468d94d719ca2fac66b8ce9031e1dd427983ff1da6300426b8d631d8933a602180370416519a66bc0370746173c68d94d71d2a082c0e987e3107223ac2548e470b9e0e0c1c286df04362fc62d081f097d7535c67e8ce90d9233945f894d707020e0c1c28d6903f2368c0f781f1002e167c12283ff19ae0c345f54d69806e543c0e94ce5a9ae397473b8ce5041600bc68fc04328cd346ea6b838106fe375468d8e5d1a9e383c9e683a503760ab41548e811c6e368c71585cf1c7e0dbc1b68ce50992058c123825f005e010c7358d1f29b2369a68dcd1b1a8135562e78d549ac71ae407284c9256135566b494d71aaa333c02180311ae617747238e3f106213243cc8d6309ae0f5a68dc38106fe00dca868bf1055a0aa46d18e090b9e38941b6824704be098c7df87e30f7220e41c0837f06da091c1b7813d1c8e3694a558d1a9c8f38fc25483ba9c7f0e0c1c286df0b420c240f84e25806e535c71f8e4b19c6542c1dd84a9095a1b7c35c8e469c13368c01b94d71d3a54046834da387060e140fc81f10b2a16846d18ee30416341a6d1c38106fe368c72b94970dbd368e1058cd897e33754a6b8bf11c4a368c1058cde9b47368c01b950f1f7d368e1c0837f048e52bc6d1824906da3822a87c7dd0f365272a86cdd5056236fa9e6cd4f0562383a70ad3cd03a535de6bb81d285230a4470a55038086015a70acdbf1bab0e041c183851a770a7c14e85a11a0300640fb4bf187020e0c70a8bf11d390a461488df699df01ac12248d782d2099a149c05f01050a461498d3b19ca34041488cef006e37540fc88d70f3220c41dc4dd5aa0e00dc66b824d1ab735dc7df48d7a9ae0e0c1c281ef03e200fc00b859f19d233bc20f842511ad0a4601b83a32a06070420286271ab637541488c2398461f1aa81d4d70bba33a26adc76f07021de41c18385048e356c2cf864303ee005c11e4dd5806e07546bbc7e3184720e41dc429187020e0c148828d1845356e1c08385048e093411f8d9c9a77333c149d4d707020e0c1c28dd503f2082c0f781f11a9e35546bb803f002e167c2eb8031048a34ec1498d5b083e109446b8e7b8f3220c446e42938c520e8c0e08381070601941dc88310fb21e5c14a82931845375673d94d71ba9539601f80569cf739ec6a780312a0139ee021802f2a0639eca72838106fe226c7df82ad048e38dc1b5825902c6347aa85c02f008653f2a84c04329c9541e1c083852a0b190403b8244aa0700dca80c04329ff2374a7ec83b29f71ec402b54dda9ba122aa7cc02f0562226a2c9c5930c0553dea728fbea9eb1ebc02b54f3a9ce360ca75c18f03020e0c1c294eb255153c6317840ea9df00341e554ed8b3e107aa75c211023553a64368842a9cf1dd43b392f50e11539690e8056a9c716dc95754e18ac6029c0bc54df8fb61e6446b54d980be036ca6c8fbea9bb21bc3f154db8f2e1ea402b54d98f421f8aa6bc383070a53562fc804f03ed534e30d8708a9a3167c00b81f6a99f18d492254cd802e025aa65d3d102915326133809ca98f173497c54c580c21f8c3dc8084a9874f340ea54c18bba))) (q (q (ReplayFast.packedGroup 6 0x361a6bfc56718d535c63d888469aa712c4a9c4d3d8992558a66ec20b19b9330616a829e8fe317448f645538ace15ac03684228903058c1ba41d185420ce206bc0d72aba12040e880d72b0e37ec69e8dab1ae21fc46a9958b1ace4ae466085531afd33062da86ab1cd653ac6bd47f19ada34146bf80350c52094c02f85b50aca159c25b920107721fc4418883b0616219c3dd8ad1010a351c29a853b2a0233042648d669b57561c69e825300be16d46d58d53006a36c26d0c5df0bba2b8a6c8d3dd253935ee39e86d09a0b0e8c25e8e6b23fa4a125dbc02d255d154e268957e890335ec0e8c0d71bf607446d084811766154cac48eca976715a42b585df0bba36422a9cbb72b0e154c2dd81bb0ace15ac5d9862508352edeac3855300661f6c6cc8d0497670ea48e587d9252e1acc355830b1c522b447724483808246ba240cda10c52017c06b958703a2154c0198dfb0b7606ec03d82690ace15acac4841d083637ac00b859f24e237642ee83a90ad2159c2b58bb917662edc24183cf09024aaa149c83b0f760a4a6d5c4cd2afd368606b95871b41154e12c824b1b790746aae80d781ae35140e880331bf616ec0dd8ddf1c0209646db862700c2357c2a984a9099a133c6d54db79b3233720e8c0331bf616ecac68db71ba60ee441d87e51c1a373412a8db903a2381c1568d4d1b8538362b285672abd36e612a82b903a136de3b28773099e1c226dac4272b3136c62b285670a9e1554254813d07764f840424daf8da2192c3034dab874e1f6c3f18839077639bc741879d0d561f626cdc83d2a45154e2b285670fc61ee4042813d0aa536662dd92149b2f16ec7df4d919d364b4c6cc4d818c6e090a6afc4c32ac535662ef85dd1a724b4c6ac4d4d8d7633ee26794f299934f841dc4b038a7632aa3cec5690ad6177c2ee8d8d25a639820cac3a7032a036c3ce4b018a12141c9534ae38ad215ac6ca92d31d1d28662b4856b1b364b4c74f40d781ae122a3b6c03d25b1122e3b287730e110e762b4856b0bbe17746cb92d31d25035e06b92f509160e7473a80351bf616e424f8ec300c20e9c2b485670ad61db464c8c9b191a28641dd84810906101c41887970fb200fc1e78ae28edb127c76184ad1da10e76245876d16022c0c1ce849f096e3afa581c4b12a752c0624f876d0aca159c73785052a7632a429b8caa8917127c7528ead1cca12c41cec5650ace326c64e852d194107462dd803303a90656282950081af37ec25484d10992035c1ce805f037e06547688ec31d5a39d41d4862f0b7200d41dd88311076472c43381d115a2388c06d86b30916002c3ec84d7007e2b8e2eb92711d2507461859297049635c20cacdfb0952134426480d7073a017c0df807b0316065403c87650ee62b8c7528ea91cca16e401a83bb106220ec43387e51602163c5818d5f0e22074417581ff19f52c0e2648ea507523aa425480db0916002c26b803f1d0e49c41d685a5283d2c0643391cb0752017c0df8b0115a2386406d86b30916002c3ec84d7007e175c9388e8696030c2c94b824b1abd2b8e3178ae31cde141472e8853109e1fdc43695011c262b4418592970496354a571c62f0b7200d41dd8831107a39746f54ad18d761f9e07182a2873b15a42b58dab1b6236d46db8db90b7200d428283bb106220cc41e88670f3639742c4858f090e135c6d792d31a7a36040ff929c81af132426884a90eca1dcc06b839d0fce39bc7328e750a0a189c72e884f10da1c4418095011fb2384a3f3cdf507464a1441a88b710761eec418883d006a37ec2da8ddf00c2189c72e84110fce09646b347e780c2392a1cecdfb0eca1dcc7598edf1d9639fc28285b9006a0eec41888670e220c04a808fd91c51035e26484d1095201ec6fd81830316159c06b8d531ae2359c6af85b9006a0eec2828061106220ec41b88670f762224a808d470d76038c151831d02d635340a180850a8a0d7456840d78b9e37eca9b84a909a213243f3807b0eda1d942b281830316159c0b580d71cde399473a8e3b0a0a050c5808ad116060e741a98ae281af00cc2dd83bb006616ec418883b107a219c3dd87e52a263efc10481ff04163644030808519923954724850501ad364672182ad19f5035e364950101ae33ee6c88e2f1c32201e16a8fd881af5404030840d010a1044041858f0332029424680d701b2201c664c14319f5201e2ad8cc9057a201c3ea47e7806616ec2b4856b04aa567c71d8e551c9e39247218505077620c43f3883d10ce3974a8085890b1e383424684871fb2002426b82bf1c824b4caa38d8aab3f173ca9b559d8b8e544aa92c6bb2a49566e2c78410ab3301142f383d48f3b21b43ce5597909a548aacac13d0aa947c68f88410ab2715942b3854e8f3f1e7c41b4d4f8b2a353aac8cc0f159e14bc606558f8aca159c267854eab1b174497c558b898e558a735c2531cd556262b485670ad6107420d801f0b4e129aac3c5670ad601dc3208422ab0b1aec15155838aca159c2aa4429885610a49535581802e0252abfc5670ad6107420d800f2afb165c1e5547b806e51ec1dd557b814e4e9aabcd3110ae155de27d942b90ee20ca91cc7892472029c335942aaaeb1edc3d655738f0e199c0cf84532ae34c9c1c8556f8f0a115493c9311a6221a32ab6c78707154c9e9938828aad7068c3c4871b0a5a) (ReplayFast.packedGroup 6 0x130c0a880fca93b0bf40fb548585e65212a45c0bb032d51660ce8a64a8a711b4066544f8a6e2efa087c4f3021e13b2a20c06f048150be293818509e9506e38d8123282b1d1c3e8c7d102910c5e38e8316a817173c38442d1901a0b429a9c7630ee24d4aa04c11505d14b169628570a7ef2344aac53ef82f6148a087c10f09494f860c282e8a7bb00341f6532b8f124cac41753d78f0a15ca9e5c80d05a53b0e76181969d5b010c7568e3ea77b02bc23092e4a7271cc444f53798ec64d326adc0371ab54d7e1838ea8a6b7066c470c35911c14d4e36e8708a68f048c9fb9414a3f747ec2085315889a478a3e5c7810f954ae626194a6a5574b4c933827ea53b0fb405a827ea50b00041dc4a7794f629dc53cc44f14f149f602581f4a4e3172c386524d80da0262923c64b18e1485e09c8338a42b013c0f952018f56016a76cc04b1db146be3258b6c974f01045d34ec3830e3b0c13f519d8e3a5022774c7630ee21c42772c00d2b013b8e96a81f49dbf058c04d47eb8fd621149124ed985b207d20a9c06902a60272768c80d28a13b2e0d891e29d870c8c03993789d7f0104a7e4eb3831a032a756d2ad00a93aa60d9924c9d4b1d8c3b88708974f00c45d34bc388a22f0a5d3c0550f5623725d1cba7089e2e8a74fc0ad04fd065603081949d372efc5ce834317413a4e0bd818701953a3e1a38b9c9d17039c1504e8788664942741cb4f06c22aaa73fc27b047d07060e1919c832b07040ca47d7874e1f5a73bd47927dd078694c81e0844b094c1124e758b7e48026bdc5bd1af5346e6748d1a9cdf14b4a204cd78cd2335a732c04b2779398622993ca9cbb1e1c9a94e5586964c52727c19f26b51f2e1a387ca9c9712ec6c94d3d8bd234f2686c0eb1a19308e0d08c229c93171c50c439d8a5e0e72700c5bb1c01390e0198e769c8300d41dd4e3b86fa5382717c19f272938a60d0935e9c470df49234db98b8e36e2260c4c12949387e3c9924c83c704440f14e1986aa4ce26ccc02f1b31385e102941a9c2b00dc7744e13869a5162706c19b268d381e0d593d69bbf06749c94dd983624962417c789105d374e130942e9b9b1324a454dc3815e49f26dcc037077136be0e381c51b430db41ba812f067136562dc88dc9b27170c1dd4d8f8a1e10826c6c16701f9362e8ec80fc9b131be4a054d878352514a6afc54b1abd35b6035806723ad359e2b88859085d357e2488d469ab3007c00880c902be025a6a3c1310a4535163b8876b0d8e4b0a69ec6310b9216c269cc5f107d934c63bc87710ad2044c2798d2d8092065a0f1c1e305cd3496106944e9a33069c05581969a2b4adc8cf81f49a1b062c0c48d0ba75a0a8a676c56b015e065a66ec28b0579335633a85b099a71dac3f64c23814611548da927891df1e244774bb3814a114c333842e8f2b06dc3ca4ae380ea145c2104a19806e530a3cec06b04851dce3c79554873706a41cd45d78cce55ba1cec1230739154e0ce8148891706842289456873b06740a540d7a5ea035a0c1c2610131035e1ce83a5030617f46e985b901ae345469e848b0bae34c46b68ed91d7e387c0dd80370d66308c31286270aa63aa22ebc48b0bfa34f406b8dd30b720e742eb8d191a5a342cab286b301b6135c01b92168baf122c69e8dd3073a0e942eb8d471ace1e7426b86b301b612b477145d78b7200dc2eb88330f361dca475c4d72931175e2b28567077612a46af85d68f3b334c6b384ad11d51dcea4e8cdd1a89175e25684b71d85122e2458fd905aa1dcc2fe87650e21122e2458d948b1b1414aa28e5c89170e74245858d1b1a15a4ac58d9309ae31a22c6c39d03061d943b985fd0b7216342eb8d932ac6132438445d789ae12b41dd88310f320f5c0218cd48b1b00dc69c449f80020eea245c48b27720e72245c48b1a1a00ec24f87650ee617f41e585d30e11127e3b287730bfa1344384448b8bfa035a1cec5690ad637649698d868323038c07e41838bbe17746768183041635620c1c5d70bbe17746dc8d8f0306362457185830bfa035c6928d59005e0ab46c5849f048e1f8c7df41838322060c08d85dd0bbe160c2eb85fd01ae122c6928d59176600bc1ce8a191fb20b546c7849f0fc63efc12382571b15127e2eb87af1bbd0e762fe8d59005e2ecc2ef85dd1b42127c57185830b1616342eb8daf11d61e746e18fbf0fc222fc6bd839d099a564a6e1c2b9048e370a6d7c5830b1620ec41b88330fca22fc3cd8daf1f7d36262b4856b1b112b8e2ee85df1b9a2b8a700c20b03a537aea4881d29b9b177c2ee8deb1b9a28626f5d2f50f3a127c2ee85df0b0635646d8820b19d9357e0b28550893f17742ef84a91abe286424f8e011bd612b43ce4d5f8bba177c25784b91bd6357c1ce4e01895217742ef85fd093e37ac25580d7073a52dc6924d899c2e4b4c6c44deb8ad215ac6c992d31d15377ea72927099db15a42b58ced25a633526e6c6c90eca1dcc2fe87089b87035c6928dd91b1700e42b4856b25a649c46c580171ba936f610594f89b7315a42b592d30bba3762692c5690ad63492245cd15091536de2d385990cb936c601b8e149ab315a42b58d589a2b34546a24d7f80d6090268acd152b1e37d268ac0d71a2a36c46bf8567299e377a6d8cd3d1bd536ae0b191989aff4bd42828d7f1bf615a42b3856b07fe4b4c10a8b6703fe)) (q (ReplayFast.packedGroup 6 0x1da4384563d8ed61d7c3514dfbaaf64ec442d880081af035c6fd563b836258963c691e2ac371874aa5c78b0d493e6e319880498c7174432a4b7d875a3e6a59fcaab169e0d3459f4b798f0a1e046314ab596f22df429a8ab4956714e455950699eda092c8344e6581ce39927c5c6931f1540662e39018aa871914b0d54cf8de2533a9b8c66b26e139fe31d8e7e9c9700c47254e01805e3802721c5c11c8553863c6931ea52b1bc4a7052158bf24852743c6391d0d2c062af8b0089b7157c26d51a78b92550a2b5c56b2a954696b0292949a7310dc69c51978d2258927cdc5f10b613dee8fe83b485270a4c1dc4f4d9e9a3dea7add1a529e2469c1258f6e8bd317a42e686229e9b465c7cd8f4d049a3d6a7cdc2591f3558e67d78e49216d58de2e48658a923524436c560d830a148ab05c887106935de2e380371aed487662a835515e1415e90e8b6a9e63066c7ae4f059e0a3cc410581fd20ad4c4e2f981f09f1f1e14989868a9ebb3e3cb084f539ea609347ae4f539ea6094c7cf54f1a34a09348d35377a6ee43e27cdc25304b63e6a9bbcf2504163ee2992cb4711de2da290ecb69089e2d8281eceb3244519fe2f884370cfd3f4e7c793369f2b068c0ce8aaa9f2758346374f8fa64a582a7a2c06529e13c167828ef903fe3d12559c52b15653e2e2e895449e63404c1028f929e0f327c64e844f19193bfe02080431f1d3bf61038efc9df756749bb8db89ddb00bc029921d03a9080e7c58eff1df63bb41018ef09dff3bfc10481fb1e0d3bfe77f8f309f173e2c1068201040e3e527c5d03d1f1608147e9503d841607f481e50198b7e16e480c51738b7617042e39172ac6b17cc0f94eff83fe3bfab17c03124f51b5e35686d6a5bb40cc791962f1ddd40ce81992dd1f1140ce10581fd206558ce79182091ddd58c6418883d082158be10581ff1df9411e35586d69e03411c79a8ef303fe3c02823d0471fba08147c6504783fa082c8234f0b9e4a3bbc1268f0aac5b3c7c817962b83fa3ecab14d0e1049a4192b13cf1f21da081481756258bd2588e2e48622ac4341a485682491f6d55e6aaf900501a233b4add50539e3e3ecc10590eca00f1e14abc4ef79dee401c102820b1f21401e80381fd20a5587e13d95b8a40323740189200a057010c020902aa67b096499e55eb8d8a57aab0ec5c103a5586e2df8ff0a6733ebc12c8f66a32b465499c56199f6e41a412690f8a0c33eac1269060a32b465483582491f71585e31d867eac2b093c8cb906aa673417c857824d1f4d4c9e3c39327267141c62978c9a9fbf20743ff957a9ef73dec838824b1fbd584e00980210139044e3b885f10226571a4a5c94b0a5e2942b08c7870721583e85d8fb31ab7171c6ad560d889e3192b05c7870d154c6e3c2931aac13068c3c48573247a4cc2b03d325266d58161d683ab07fd1f461d683ab07f91d2638e81210fa21d22b01d41d0aa9577e0d887630ee2577ab00c80919b957fe0c2818d00f246c2ae5c6390866106a7e8c1b105fa3f423bbc7790eee18ec12295cb00de065aafec549263157ee1a38c32953307141324a8b95320d7c54548a58516229440c8e1283b701140ed55f9868a0d1c57355a5ab4a317aafbc169263157d63188654abe7068c2b955f1866e1f9a3a2c8d10e8957be1ed8d88abdb042496b55eb81de1292af4c36f04cd579e22a8c5cabcb1e046b34a6d94da0d4c1ac8a6294db29b41a88a92abc70a2c70955e188ba3b2aaefd3bf086e478aa9dc7712a763352aeec0e509a5576e0098021012d576623b83fc95b70d1c56d54cd801a5332a17c76b0ee250baaebc28b27e957561178078871b1e1c1c655cb80e6572aae9c6bb054157460578444ab9f02ac028521f805e487aae6c49509e1572e31d8244ab934c8c23855c78be20fa2759c17d1d6557062ca95c0ab8b1e1c9e84add867a0d441a98adcaabf05f4aaf55c3838a09a294ad2950be20ffa135c26b066a0912ac3c0e32b0d57062cb867eab0f5704a2f53d183360d44ac393d1028957062d682a0ab6b1de43b587770ec656d2adfc0af08e1569e0348067032d3b0e3bc877704f609f476152038ef21ddcad39441240556f6075831f053956ee02483ecab7318ec12055b780e6065a9eec7630ee24efc2be85f127b956d695b81f6ab67053404e55b1a5ca0634911500582f64012ad7c187067156b61ba8336ab5707140e389ff242e275aad4c0ff05d1569e31d823eab4b14d462c55a38c96304aad0c2eb042550660e281c3038e5062a13c351284d567e0ec9450ab331d8c3b894d2ab1f216c415558b8bd2188aac4c1c30429530e08482fd24454f769ee94c2ab0f066c1a8838cab03070c109557f834211442b9556588d21a82ab1c5a10b4e19fa171d3d90805044617282e3022207caaafc18d01a1505629e9414aabb041c91155598386071c17155558c7635faaa3d23f23e94fd6709834d02424fd2aa2c6310cb154ee1ed94ce99ab19e466a55378ec61dc4a9b5539802a008c04e4abb86be2aeaa9bc3090db61c329f5c3092a6d124e249811389e213b408983ec91b30ec41d684ec85ef0bdc9f581dd11b154de3b187712a27188438854fd8ec61dc408587090d7213c2a7cc1090602488aa75c1c503863a7aa72c2890d8d53862499288a99f124c276458183621602a61c77107d20fb494480191a62) (q (ReplayFast.packedGroup 6 0x13c294ac55d0ac628cc51a8561196e106494a85b0acc3598476a54cf8922533ca1f84ef0ed21bd40c2865f0b62106429356bf8aba31b2b5eccd50886112420a818d2cfa16c2517ca2f1ce1334e0c2818d19a6149ab5ac187087e149ab54c4ef09da06343b88448ad3f157c2ae856119861dc4944405b80b616c2651c5610abe328ab4ec44d2c76595298ec78d2639598625d8e78acab15742af8ca8aa9b063427a54dd888611143b581870a4d4fb622184450ed64fb29fcc51f0a421dac9fc536d82724db2a54d42f08851c9639287290b61387605784489997010cb5994e907a532e62e196b490cb15842ae8ca490c701d421045eb8bd61bc42d84457807601b404b415382a61a1443285630aba115c431887b1a11219667b8e0502a616dc4328d6a8007158c2af8002945f12e47394459a98233aa0a9d4a91bfe11643b681ab25f2054a430c0b70051054e25483ab0356381422681530bfe21d443396b3098e34ac430803d245632e4b308ccb07be0f6c1ee8a2f0b621c94921851f01c201d40144ccb9996494428f85210ed206142784ccb8ac615842ae9685196d32e6b428cb8945f158c2b0855d145e595452241539c0a34bc67b84c7199612a42db855b0ac23af4b5988710fca35ac01794dd1b32369c7008e1d048e38c415c81c701c6054c72648618f32219ca6096b31d111166a548dff035638142b1855d089a4be43b684a9098e5a74b30954d2d6633d475e80c10bfe11644308878acc318cc31a851eacb35aa4b5955398c6a16c2a54cdd11c0a16dcb5e4d1d806a5a8442483b89a2f158c2af80650c5e104a65cc5630abe15842ae8cc307b632e20a9c03902c6054ca9c91df28be026a662cd1d0fc522be205969f2d5d219610586850ac6157422b8865115e181a65dc5630aba102c22b8c8390be212a0d5d6bf0b9a174422686a10355150e3c5966083575b1c70296bf1a2e1a142a185cd0b2a158c2b0855d089a06ac6448cc52cb232ea0d5c03b0ac2320c2008ea529c258943c6817f03561c2404b94cd0dda01b4a544c8399065b2e3c69660ad931e64a608e8c9a3b21f427f4d178ba237fa684c5610aba13fa2ffc5610aba13e22a1c5d10a861a146ff45439a2e17442d985630aba115c43288af0a8635e4681820b0c0d150e2b1855d08ae218c444887b027a17fc2a196cc8bff15842ae8d090bfe5b22684cd092d960ae40b38d1c8a87157c2ae85ff0a8634cab66c55f0aba35e46b785438e7a150a68bc5d10ac6157468b8d790d0a115c431887b0ac21574b64c4ff1ad55a662b1855d2d31345e2e885b32d925b3401e8d16ad9b157c2b084a9077e5b3443396b31a5631a42488c6aad9b12a42b0855d10ea13e46974d179a6e1a1468b96cb999a00bc105961d0fba1e6c3034d17856203f40718d16ad9317442d98dff0bff158c2ae868504b2115c42f8865116a22bc32685890bfd5b1eb5f85cd1bf138e690c8e389b4f08246d356c5a37e1b3c90556bf9ba25afc70256c38ac615743428456ad8355dc1dd56bf8b665af6b5e8dee800721043cc884d1062103400183b8ad7b15842ae84bb2aee0ed2b50c5630abe5a82111c62904455aee25d84bd1d9d5ae6b578df2ad6f130c95d550f8986543ab57c55f0aba5abab5ac4b507764c04b59c55f0ac21aac24356b1895e39c2b56c55f0ac212d435596ad07795abe39e853ead5b4c0424356ab89f6010c43a879907a55aa64338874ad4f530427f96a590f6210ab51c06700da1fb2205c5630abe189c20554c18ac61584a6056a180c21032b4fc83d11095a762b1855f0ac215746548c91194648ac2bd83db02fa13bab4dc6ed25115a666378c6518da1e44935569780860f4aaa6c5630aba21a442f954d08ad59be2b1855d2cdd018e8e58063044e04943cb56958a26129425086f1277d5a4e313841080ab00b402a4d69808235a2b48c53b06b238a2b47c78d25795a363c28570a657068c995568b953631b42288c64ad130e0c377877aa6d319449b4561b8ce6586ab43c6370cb954be03b952eacff013cb3f5685836215eab41c6130c1216c2a86c0112a195a0600980210131467e8cf81f6acff17e41f65273a4e60752b3ec6f509e5505e1929416aceb19cc8f39675050152562e29494acf7005c05881f523cd1b0636086bd0ef559e6378877b0d8213d2b3bc5d1078d59d60588242acdf36e4b378456ace717bc0fa5671860e0e7ab37c861106959b635b86b50ef5052e0cc83610102052ab35ca472cd32914a0f56678f16486a984c0a72611599633581d911c54cd637586e90b6144ee33384530d1544d60cf9334a25b44d489d84b522594c160cf80a50f0e199c2299304acc70c0490356618dda1c22b2fc3db24d20634224565d8c36554a99ad3350189596e23186710f221a92b2cc3db0801595e3c281a108aa15ca02dc0210841016637684f28003016c0008058acab1e3422e8578aca743c487b84b7218559462fa877aac9330c4b24564f8ba20f22ae3d33f050a19f4ae3412d81ee03c41c292d1032e04b49c1428783860a1a5fecc05151a114c5fe564d833e3f4ab25c19f071d5926628833d187552ce2b1837d0cd652cc13b5647ac8e2fcc1ab8c06ac8f0d3c1ae8c50ab771684add56458b2a167c32b564388a651fa1e2c03d0789590631e841aaa8f1dac3af869ea3ff551c8ff563f8ebe) (ReplayFast.packedGroup 6 0x185c2d853a98b56167432e433f867e2efc1a18b9c867f0d5c19f8c44a74307147ad8982a7234c54ae148d991b213c40cb80e528bd4e160b3826ea62b16ac2ce86548b5316a42cd8654850f07141435295a3ea1f4a934c61d0f160bfc388523d8dde0b928f1d2c30d3d343612f94ae865b04241c1877b05d20cb4686504785e207648124f038c52193a6f5caf1194214ec64e4dd5a7c623726c2c4d72941357e2e28deb208d334e03580391ba9332e2e894b4998f16ec65dc20b1b324e84a8d4c89ac02206a643d657247a5842624cb6d0f022da43c19671168d30be36e86db0b6130b696186a495fb17b41f4410f889a58ec087449d826e127251fc3692751283e2d386de8a371c9424d8524821f043c1e0c5630aba324a087c10f0a3611341ee83c12d7d15ee0d983968ab706d42bd451b878221921fdd385071d0f063c6810e82a71d84944410f82a611341fd8afd021e1ae435a83c10a36334c278451b82a61ae42ad969f08310f060a9810f0d722bf42ad844d083210f4b54410f95fa0fec0a9855d089a043c2e985cb1e0631b2087c44d15fa30b428d83fb021e156c2ae83c1147e1244b5483db141d146e1d883af075a52a21e0ccd507825af439285b1082a1fb40c9851b0ef530b61fd965496fb124464e4b778e4a16c420a852495fb0fec4324a45a57e4c2a42fc56115e51a7635b86b91a8d15e62ac946289eb04e43968334821f15742b083fb021e32921fdc44d1d950f9e3769268821f0f9cb2a810f02fe4c521f3c10f02fe11348f1810f0326156c0a983e72cda157422684f50a36110c1d783fb14461a74b5e43fb821e0f9c27a885f089a146c22184150dea054c2ae85790ba6172c1fd485f87ce113408784f52d52146e3b484e52d6913d60c9818d0ab611343bd84f507b65afa27ac4f50a36110a1f3c10f031a1dc422084f2821f054c1f38c2d0ee2043c35c9288821f1dc446c86750952054c08783db087a217c2e983c900262df242fc67102a6157c5bb8cd50b9e172c522885f15fa321a616c3e7089a11241ed8be38abe31aa5bbc55f0aba11347658a4c95ff174c1e14a45895239f476b84ad25763b2224dc3af0b9e54e21f3c44d09361fb422483db0d3a0f9a20cd66d0d7229121f3c44d08920f9c1ed87ed082a0ebc0a9855b0aba15e450285b10832291635a818f09e121860d893908af30ebc35c850f0b6215e4511469d82a6157422685d30b9e172c34e8861148a39e43428ecb191129160a985d30b9e21842e5855d089a5a6463686850af23b5428784ad1d8d218673e8ed7095a12dc764850f1db9126e0a9855d089a218424d85d30b962914287843d0af20fec6364afd8d0a39e224dc153089a218435c877111b219d433c849b0b6129160a985d30b96291442f8e631cf21a1465d485f90be102c7578d5d0d0a59ba42fc83d1062212c42f96c31b7235d2522c1530b9e37fa430c7712d5213c421e8cd289371574226849b02fa478c511449b8ee249a450244198e4a1dec3f686f1082a16c21eec7630ec2597a1e0c5a10b4a0f9cb5e415382a61e342268ecb02a506ae30d86a482a75a740a98e05089a5afc20c83c1035612a4b3083dd10c20f6c25183db182a111c31092150c4215842ae8be316ee4b3461781d91b090f76702969d078206ac60a8419089a537420c96bf0ac215741ed8ca483570f0420c96bf2d3a06ac2b0855d089a126c43083ad07b60f7c1ee8a45197e1c9426996b50a52152c6638aff15fa105c2ae85612cd12bf62b0855d148a05bc9b687ed18921dc466a94e527e9218622696bf07820ff224dc3c12d7e11341fe83b108325afcb4e81ab0ac2157422683db07be0f745228cbf092e33542d884150fda02ccb3543c188325afcb4e81ab0ac2157422683ab15fa30b424d83db07be291465f8499092e0f040148cd5082e02cc3f6449b875615842ae849b148a32fc24c8497078212fc66a93ed0892105c430449b8936124451f96bc985b2bf420c96bf2d3a06ac70285630ac2113461683f51abe33dc75e8ccb1d19357e2b0855d089a1064b5f81ab2d3a2bf47028c2d07ea158c6af88692d6633d4b558e889abf15842ae8afd197b21dc27d4c2d875615842ae840107b60f7c1ee8a45197e1c94266803d27f2148c20b849c95fb06ac2548c468833158c2ae81ab2d3a5afc2b08cb7146628d457e8419185a311e01e83ca985b12441e094cf07c21c94266851e88332bf42b1855d146a28cc2b08cb72d7e5a740d58419196612441e094cf07c60f8439292f90a4601d424ec1330051106657e85630aba28d45198561196e5afcb4e815303563814226849d1daa100425783e307c21064763449d83562bf425485630aba28d45198561196e5afcb4e849d185a53bc20c4c2d8ac215742b192c1196d1276b5f8afd07ea158c2ae85612a2e32da20cc49d093616c420c803d0051305660a84bb097212bc739850f1cd9305673884b5097a3af42878ece95fb158c2ae8e0503565a74b5f844d08060ff42f68afd196632f43678c1495fb15742b18a33146a1c942b08cb702de4fa424884d31abe30b42948afd197a4a549b68c4727ea0a2c60a52958ac6157465e8a33146a1c942b08cb71abe2bf429493e9185a12440b791db0a2e4a5420f85a72d9a004460a82a10672575c62356cd8ac6157451a8a330ac232dc32f96c78dda))))) (q (q (q (ReplayFast.packedGroup 6 0x3dd27e1c37709b620ac7064a5586b20d444d849cb8a0656524b0c3ad075e0ec48a384d72299202e837880b12c1203e0fe8f0e90173f0c1808167060e27ec175833b0a52202c4a0819b101e26d692e88250711203e1d783b125923f1c4f2936d1485202e4fd833b0a520ebc1d8880b27fe24ac0cd838910561f3c9648fc7136a4db44e5480b93f60cec294880f10161f3c4118a551f8e253c3c1838a9f8f066c091814894ab0cec4fd8fc7148629544e593ff1016208c417935b149e15344a250e58e361e0c3a34fc7875e0ec49b6854b06dd3f0e2d68027075e0ec40b38fc305420a8c9b686ef099e51842aa4fc3933e0eb41d88a1d1f86133c86982b71f8d434e1d683b12232135c88a4fc7a202135c8824fc3875a0ec47e384d71f8540be1038db09b1b14a449d8a21145a066c09194cb1c19062e0c5877a9a3f3ecc0fd902e956b04bc1984a0985665672247c5610abe123a4ddcad913f50d0655a83408b3716b42cd945d0dbd266e8fb851e8203040422a924892c3009c00a8d8c92b300bc2e08e571f7d1f3637792688b533ecc2d48f1f07560eb44ac81f9217600c486383b121ca171c4b090951376510c50587cd21e20adc25a8db08f9b0ebc86983b121ca16b4013899b055241fc151830b0f9a141423f90eb099e28224ddc9bb2e160bb468f49618b523c7c4ac83af21a60ec487285ad0b36266c988896120fe0bf44dd828b0f9a141487584cf0dbd25862d6802712c14c464cd85ad004e43c4158907f12c30bf41504959803a168c4b08fb32c56082c103902f21da4254a8e870520fe43c4158899a8b530eac1d683ff0b523c7c7d983ab217600c40fc801d0b46081c0fe9095205e2564a8e907e92b30ec487286b3075642ec38290f1096a23fe158927a8b530eb41d583ff11fe16a44ac461f8b8e3efa2d4c61f0b5228b41d590bb1f6643bc3258d5aa59f19a43338991932245b450b4975a41e0eea4acc3ad07560ffc47f861f145125563b4875f0e1923fe1d683ab07fe1f4447f89690ee627ec4ba895905da25524bac7d129f2179cb31847722da4b3a4b4c3ad0756186c1ff48ff8c3617f44ba877313f625a447f9573033e321c22e897092d325d44fd8787089a47cc235896912e2199c98895f2aae725a4ab988fe8bcf042418092d683b7179c0ed54f180ca18bcb1853418c8a53c28f9c3ad075e1184ae84a0d89b2142a4ecc1a108aa3e3a270c8a109b213848f9850a91b7236c9a0894e8f9b0ebc1d889d926da28321cec7cd07395c2e3b989fa9b0f1e3c6c35341a6822972b84c75f0a3d4d062978a54a103420487b82b11f69236e46d85350a76293a46dc9490a5a251242bd34110ae236ab83c6cf2829474e2a49702a30f1884b02516d8cfa0eb41d780b9089541d68c3916d096a4632837c3ad0762545a80ad01522b241bc1268fdaa02b41d48e99014a0eb092412b9074ae0b19c4221570382625012b80d3cf26e655ea8eac0b923a90e6617d8398a49f0bec37782e502fa493a8f1c5950b4218248f145438c36150ab7fc7d328012b760d2943a956b0d64564434195922b741a0453d8a7a2bda3f4c51d0fd12ace5598ab4ac07580c2ac56fd84be0dd2b7dc5cf17855be60d9924eadef1b0425256f585f20b82aeac1352ba95bce2278b52a58b067429792c4819f02bc23380ce969314ec0ce92fa90b32c8c42c8b48a91718fc1928244a7ef1094207485990b24dc2470c53b11c20d649fb88249c130eb41f08e092d8d51ee31886330ef54a8629b8b6ca2e7569ca454ce58b2a33925e6c5c728f52f0e94c85b10c6e475a5bdc6310c6e4cca543ca8717862f321cad417072a1dea11cc2390cee4cca5b8cb7108a22dea80cc78d26893fbe1b7826e9fdb45cc80c8fef0b6a3fb2898c369254144ae89584af22615bc631f8334addf17d437683f0addb143c2aa56eb8f1630b2b74c78b2b321a92b66c5a72d995b9e05780a9083d5b96137806b04cd5b8e3b087710d4936c62e38db0adc31bb438856dfa1c6436c25d90b6adbb02b414256db833a14bc2b856d98bde5852b6bc63704c21e72b0ac10924f94a7e19d9615253d23a64748fb904aa3dbaa04c6f9281136466c88d949c4b3894a8f56d584625b4e3958338ad9b08b48f455518bbe5542242c0412d990ea602183a90f321e5c24294a0a52b4a54969553faa7e5282b68c2fd29a95b3e0d68476ad9b080402b56c38c264cd2b5fc071086a10726b8cd712a055af628a96408fab07d4954804723ad037606e87d4aa2b13341e254edaa2a10c41e3800d001e53b41f656b58d565252a84cd9904165422b4fc50f0949598e3779662ad3b14e447753478a6a4d1a56cc78f25bd283e2cb8a0e95932b2456e95f915b15a660308143010959be2e486990ca959ae25e8e40acd3143c6e6565f8e0a084a87fc28b21fd035e06b966ca76715a49d956438b32195251fc4531fa512660d48a3e826704cc24c8520ac03174c1e555d789d60fc2a9ec5c52a794f4e3c181230a6a4f4a440c0a52c8514362b888810a191e4e3c98ea8ab6f4c4c95486a4aa7316542d086dea78b1e149e2423d847a01bcadb502583f607f47884efd9dfa4092a77c6ef0e21539633494dd8f0a595c22a9310a99f1e14b2b8455276d52a62cf85a705460442747c35d1d1d4fe64fd89f700514fb631a8420a7d3187435053e38c1e) (ReplayFast.packedGroup 6 0x1b460e381c50e5a0ce2316c19b03322422315c9051212240c48e89072902244a2d6c5590a4116a63c395708b47172432a459b802a1b6c36e81e08b2311549cb4585860a008a2a9c78b25cd13863c5935e89b31e2ca69447fa44209a2206c0a508a24b8cabf43cf8102087c7ac43b1a04a3bf21d7c8150fb90eae3c6951285cf1bbc1734379806253fa168c4550d150526338869e827f41747d2824d213503760d094ce804f0d349634015802a16a200ec74511250056837801507560ec400e813f2d1e252406e84d30d9226a452e835f05a2296401388db149e05243e788e521ca5c2a0a4c1230f163f1c0a489fb03320c1c7548918804f04fc00a968f05a2296406e8a5d003a25244d4835f07620eac26986c90b5a009c1d7936d0a3e27ac15192cd139e0a2c709881b1012337417582ef251a18744b842d1827e0054b478a5d13520f3c00e894908fe15842d68027075e0ec41bc877f05a24db428f89eb05461c5496689cf0dce2292168c13f002a5a3c06e8a5d0efe0de400e894913520d7c1d883ab09a61b241e7847f0ac2236c52781230e364a2c47288df1042283444f42bd85de567a09fc47f09ee007400a83ab076204fc499893f230e134c49086c9124e253c168970b075e0ec40d1948505e6209cab58809128a0af49b68289125e4b34145892a85a30cec206413f85a20cec09f42d185a200541d883ab09b2134c3648a2d09b714bc0ce8781283513662c2847e85a3067426c82d10f125c2a26cc47f09ee15b400a83ab075e0ec42698a3d26da147c4f084d912aa0c1c18089fb134252044e142d188fe00541d783b114424db4a02851f09b62b4408e87150a764b3450989b113e227548c3828b02061b9c4bc831905de0b4440d44db8d920ebc1d8936d280a147c568811d0e2a4b342a987c90f9e205c4728747136227c4a0789d488ff007400a83ab075e0ec44a0847f1476134c36489a509b6291c0ce8a4b0a761e041af941b14864db44f28ad127ea4b3414589c689b70054b47447f8952037606e801d81f20054a2d801d1416461c5239703148628ec295847f138e25ac4d282ef09b60c1c4fd87d1089a23ba26dc01507560ec489b84ad225d11fe1808fd6803b0054a2d80f92e06286c00a83ab076213dc52789a9142211fc8c38971003a0c04b8582f31fc244da00ec971002a00742d183b103ea136c806905503fa3d0226dc3ab076212dc805904b03fa3cda06cc667147d008e30e8216802b281c26d8a2512d228a406c8023002a164409e809723e6285c22784e08b23059449d44e18f0a14a42c887d12c0a031c2fe877309c227ec34681a3278a23222c8c023002a059404b44e1a3e600742d186610cce19a44c9918729f207d414244db81b205943c680d90046005404b931f140d123689584bb095a44e2215c4cf0e1d0eb6137826906c609121d0c7870d190de63338669146a45b44ca40d986f20e8406c8a2509ee286c14492cd137a0eb407c8554875b0ebc1d8936d13ba0a2c4cf4379879e0e845038581145a036414483ad121a28a4967877f06f2288438d85910ac214a42158a1b0a9a24ec0cc812309b61382215c3a1140e160451680d905120eb44868a29259e1dfc1bc8a210e36158426a85290952155c21592cd091a26f419d86e725fa4a2a1bcc5910ac20ebc1d8936d23a6277449d837902421c740cc92cd27f626f22c8c0a5014626421e7c3772e150eb61d583ad079d163e9b6855481b341bc06c8a1c8853454c256914481b3202c06c906f0852163c07c893a8b1f28942c2c4f71435136652e84f7148110a651684291276123656c89fb143610ac8e9859b133e0d4c8d1442b8d9e267a214c54d1275103656c89fb06a6249a1e7c46b07f90e868378a1c85f33acc08d40d981b2202c09fca551375036606c880b027e151c4dd813d1b1904fe09e80dd9436009c00a84a901f9036609e8027002a03f48378529075e0ec44e580d9148e290c0ce936d13ca4fd452540d9939612a440583ad0762289406c8f7301ba04fc26b8f510572133c7c1413f9eaa0ae42678f8481bb0eac1d8813f09ae3d5406e8f7e827f0eac1d68f7d1ea2037672483552e15036625483ab075a0ebc1d880d901ba0be41d0813f22c6135c8ae43a1875a0ebc1d88ff309ae3ff217cc3af07620be426b8ffd0572133c8bf42f9875a0ebc7f982b9099e45da06ec0dd099e135c25483ab075a0be47f191610572095401996b485f301842d68027075a00d41db8831107620dc41e87e5117e10442c2858f0742434c7fd8255143228241a8913305420be44fd43a1a4f60d7c36840dd89520eac1d683b1099e03748bd8ff722be0ae409fc2551c910376030813f033a15841d884dd09be03743c0835f06c20e8401a8e49076e403c418927b107a566a1d0c06107560ec47f38e6922d600cc39a953d292a1f6c2c7883d0852104a06ec3ab076203747f3916b057200cc2e294912a790376030856107420ec401a83b7106220dc41e88bf082210342c2858f0b220f3c21586d10f2e3b3406e40d9833a12a429483ad076225840309105006a0edc4188837107a219c45f84112d2610342c2858f0c5618b406c9149084e4bec51640d9833a1584254852909ae13642468e3d01b205243e484cf113e452c3c086d0a20b0eac1d683b12282440626b913e9ee70eb41d88f7309ae)) (q (ReplayFast.packedGroup 6 0x575a512cec51a812886019953c943f170cb354a1d833e584250dc78916f128661f994ec942f043c6f24a13821e399a508c10f19e528360878eb89417043c70d4a09821e36ca503c10f1ac127ee0878d2893ef043c75d49f1821e3a824f6c10f1d6927ae0878eb693cb005413880a125a11d261a6874893c3577c9ee49dd8c76480a4eac1c72b0d124e2d084928faf06fc3eb49d3867a57e24e7c19b284d272e98592aa93930ec47c48fa504023bba4e3d6291f5d27160e19662825304a49f949c39446113c50a49bf815e1fb24decf5904923d2a4ddc44d2c750b3640087ff02f20b343ae496ba662498413b47f98aba02841be81c703861e24998882b104605e44b5889e85a319a43c2927f0ff20b4202dc05b048e07149d49194933326ec29d89989377250c2968946933314d452649918e2a1c6c38e95aa931f0cf44c7431b9046497c415837d0146067c47182cf02f1088618c82210635263e17690fe92f31e44765405b80b625de0e18309042524963c8922e868f043c722405b95b2016c4928a0313ae25dc1a3899892ef2b644bb895c924b259402d892512ef070c4b4d02712d23e9a4b5c6e12b512496515834313b50e2e8da857080b7016c4bb898f13a6071c0e28331025e253405081d915b2280c0e1902706a226b202dc1c7038a0cc40978ad90716016c4988353124924a601a94aa80b7028456c81c7038a0cc4097838b12d6263c49481d90da20d641af898113fe14d44bc82650da2070c02d90310b3a16ac32a855508de576a02dc6d1061616740e181c51f2e408482c805b20a24a0c8e587db25f25674826497995b20d644c081c529b1016e00a85af0b3a16ac2d2805a925326dc1ac892892d725741ac891e87172b640508979071607644b5895092f3071c0e28331025e0ccc38a898f0da226dc4be89c91252066c29a89788717070c7c681c72072071480f8331025e0ccc38a86d106162b641c5896b13220bbc158903b20921c14780496b838e0714198812f0da225744b6891f0f06066c4b54979a7a625e49c44991838e0714198812f124a07140e383330e2a2b644c889bb13ee066c9c449bb8da2269629a8a1e9323070c56c830b0da2071c0e283330e2a0cc4097901f20723e34a6c838b930225444c4892305e214d40cd93d307164e1c01982b10b8a49cca8f498f838e070c0e2833306621da49f049798c8a01ec13646b1838e070cb7a422184421ac24b4c1fd1e25246e03d89688143263c0e181c51d3e0282315c10b00b110b60e192dc862b1e143339303279d0b2626e8912814302844c7899112f226f423b40a1931e0c5405094eb134a271c22889bd1235028618a89bb131e02840e381c3038a53aca3c827f11fa1dc43b1876b030e0634a0c8339269a24240d1890505922474481862b05da4cac29685371222507448a42c99212241c1a1891c814326ec4c781c703860714a3c827f0ee21dac0c39419067202844ad89570592254a143c6571eb502864c780a128f21dc4a0c8763050e4d344db430d89e62712143c98f28f2070c0e280a1050e071c3b5827f030e0ce44eb899905930a2c83e4287a6f251e2050c3150aba26ec4c78991038607143c48287085a0c3499889c328f209fc3b886610142506416489be861b0a1c0e381c520fa0c34832442d938e26f44b9842d0686297a216c0a50342070c0e2947904fe1dc4330876b030e0634a0c89d12b421e241bb882f265620ac294885b085e10b41e6840509e614945248a510dce040c5804287931e0c5414381c703860714a3c924b04fe1dacad789ec938f26440e181c5249628da143c78913220a1c99693311386277c3688a310a5a28e24e1c829118a20ac42d866717661a341e685fd08022812143c991038a0cec14389df138625fc54c826700f6191473049c3838a270c730825104ae3e7a4e1c1c5049e09547cf431592f2263c4c88a33137625bc4de8a570cce158c0e381c3038a53aca3c827f122e26943b887630ed602840c39419067227344f482c9269a2802164c37b038e070c0e28787033e41f4832902d06260c5416482cb254d26f60e181c5249526ee4c781c3038a492c4c7899129d626ec4de89a51236114451b49bd8386027a4ddc98f29d625e40e18a57134a027a4d8c0a5226926964bc898f132226c44d28916936325e44c7899108aa114c51949a99c524cb44d2c44f121d268629d932c9297252c52b4287838e07141988333030e1dac14340d9833e03624cfc3432c95264605c867d050d25e64c781c3038a53aca3c924b0ec6264498c931512f22656ae193a09323263ca7581c3038a492c4c84993a5ba08544b24991abb64c549c893a092f3071446b968092e316ac2ce8659038a5a047ad496b838a099c132864500f64d1a4b4c6452b85258630d926a929f456c7ed82b122191b4609c86d08e9b005406692e501564d9a3a5c74d0e9e1d2a4a4c1a3089e199c2d44945815e52c24a0c165127f01b49ac493b8d261a6cb36493399162bac29a8c84925f177c2dd81ff0c0524ae60d84551521249e22a8a8292431bac2fd438b8f0655a41c5491986a62bea486c1ef11bd239696e896491bf4b745a848dba21242c2452c0150e4e1cacb41481b8562525240ac0311ce9202e25d84af22d11f4625c84b7095645aa3e4c6712a951d161a68bf88e6b06740cd8199152d) (q (ReplayFast.packedGroup 6 0x16c19d88fb122e241c3688915024624740b6c7812589049e36889150246016c19d836312121e24962412580160a3c09288fb024e245a092c1250016289c010801303b60b241c3857f02da46cc44b89371bbe28aa0b6c1a10142028c062821f039205b43e58a2a843f070c10f42c98616002c1b7805a843f40cc34c809e83b70a3c51141c992624dbc48f416da6c626b2093c9030f962472092c12500160a3c02d833b014223ec487891712020674090821f1bf655ec20288010ff6226442d8e3b10324dc49c0874f0e2a1c8c2b88573122a14a429c84df0a3e24442488912824b002c14780a1024a28cc4c58947043e0664040957b26e64e52092c0210016004c04a81250142071449e83cf130904964c180a1043e5c040408936801728ac02d812706ca0da4513828f01420cec0b6800b1466262c4f489a7043e55ec3fd8819062e0a2c35889cc8017016c1b28369027a02840e381c30016265c4bf812513c650244d9858512b607640e48f88824b016c1b28369027a002c4ef85af004a00842d584d503b6049438a871b13ce107c9a195270a964ac20edc6e70d6226ca092c0a10cd61e040d0855d06fa227c45388a111221ef4401885b09164f3c92b802d03b5002e50a871d0f021574050837d038e070c335800b10022284abd821f024a261ca04897d2cca16144a841258dce1ac44be400b814219ac38e878103421574051837d11321f0c42d848b2afe4f3c92b93b126e200b4021800b024a1374453880303b5049691283d70bc652ca005c3a700c2016c19d80a10372211c42087bb001621340428125297a3f7c9c0416d80b60cec050837d038e070c48789171202241c48185630cd61e0438e821f2af620043fd87ff1132216c40c875d26e20c5c9c0828b02da24142b994090591049e513828f00b60cec0508127121e245c48485630cd61e24b049331265a20ac411852910b64ec49b88405123a14dc2968911122a04c43688521120e12441649482824f0b345018a5b1472028402d833b0f12393c998882b0f86220c016882324be216c9969609027a19ac9d893712af64c2403081270a0e076e18981da824f010c1d3805b06764cc441687890342157405080a306fa06e445384dd244a211c420800b109a52f4093852b0ff20c6c07c89c0859b0b3451187a7138a26da3d3c781027a016c19d80a126624cb4727882b104614b43e1885b24be220c50a81db805a01ec05081c3038a4ec49b8957b26120194a5e88530f4e1eec0ed80852066027c34c8f5a859b016c19d80a1059a280451987832c96208c92f9665132625ba166c0a100b60cec3c082cd26624cb4727882b104614b43e1885b24be220c0168a1506274ec49b8957b2cca52f46aa8852859b068402d833b014227f416689d706ce1b444c089ff28ae39bc448889724be46ccabd8253279d0b36050866b13221e040d0855d01460df40e381c3038a264c4ae81d92cca407481183130599264e30e95888aff025cae1428f851e58ecaed85ab03862654b378992863308544a8428f9dfa289c485805b06d216ac0e1828f1e6e570c18c857f2cde08522bfc05b02ce15fa18cc5ab0386257418c92dc9e6f1e44afb805a851f0a3c5154319acde027a147c0a100b60cec3c18e4f2c9620ac41187c310b6497c40b8883005a285402d8367048e04f419d80a103724ec49b8957b26120e9c032862f008a276c4ce94ab0e3a1ecc0318797051e0c6277ed68127524e82766ce55120d3b16050939526ea1f0c4f788c911e53b0e2e586de9d7753cc3848c8b2c6d34b60268d2c9d73185430685b09d6f04e4396946309460cd275ac08126ad190603b864104811d460618751276a1ef2750c2a30569322664492329cef02dc0144e69810e0234520450d824606742864e6788aa06849744a7988a629e20c1c06b03051f1e3e383d49cc316942f785ed00a200a2722c613114a1c9409d4e3d864e0dba6b6c725065e04ea3b2c7650ec6075c1488197234204245208d6d03ed386e03495b29bcb1dc43b1870a9b67130c9594daf8a8e15f40be941c9b4f13dcb0447eb8fd6076a6c6c5ef0386172c38091ef2cda18fc2d84d71806235c4a5048b1a9f6211a303c0010f6222c4302c6070b0618122f8c5f12ca1005600a96ea978700545e14d61802a5bea6a2c01523c534f600a94069a530054b614cf3802a5b3266ec01527c530be00a8c2e8a37005428d4b77802a2dda392c0150e4917ae00a85ea893b005424e4c2d802a30b2095c0150255335600a9334825b00540964c8b802a5a0a643c01526d1321600a8f3e96f30054aff4b01802a54ea575c01519a92a6600a8d44952f005469e4a83802a39da52fc01528bd078600a81e094bb00549c14a59802a507a52ac015246d294600a9298949f00549b34a4b802a4ff2524c0152325291e00a92c2948700548f441c1802a0702086c0150219290600a91b08cbf005432f4029802a00a22d8c0150b610f7622e83dd2bc128fe00a91ef0c7e30ba40dc6ad103528f63d987b923961f8ca8f828b241525863c5896094771dac352418b8312062a4cfc783133d202e25c880a874319a41d04341870e0d022b4c35927a5035e14880d6883315a420c4a378346321a51ac5bb1b4d28c676189dc93c306c44f044938de2124a516cdaf00b5187e01b861e87331e3c1cc4a298bea) (ReplayFast.packedGroup 6 0xbb44ab41b7838e03fe84e8fa5056241da04ac1b70ee6071c0e18965085a1c1404a82e101fe26da04ac42d0e0a02520dbc1c32cbe0852061c1a1018505063c69472824f11544e640ff8142070c9f340dd92e623f422a896e812b070c1d882f31f49011677794131e1d00868118f89056240da005c021144e242c00580450b022812022ca1508a2288a010c00b1216114c50a400b8142002c0108045012a03740d080a30f0a19a442e8855274a200c3e288c124fe09dc06280c3290e1a34020802d0c5216d4102864f29ea22ea06ec00b008a025451c8021034202843c2855d0cd24ca45d9812701ba03fc7c7931b0a0e14240e440ff8142076c2038409074e028c0dc80ff24f2399c61185d7112200b402185b50bba21fc327920d11661c7c03183a90a1503fe05081db034214bc283850901fe4f3c0a091b3112e4f5a07fc3a70342028405187850aba19a402d833b06fa03fca7293d7081a16d44489249005a010c92f8817113e3894110827681ff0f343c2855d014219a41be81c70386087c34691d11192230437084dd1c76497c07f81b704ed087e2fe85b50bba10b48ee88ab1169076e20481a101461e14334927f2e02200492f88990f862304b6d80c5290e1a3401685b51c6d037601080950342002c3c2856d0aba1a0405081c501ba4edc2b885070a12050403d81c908ee3d4a0e4c3cd014219a41be81c70386335c34593bb11921b8426e8e3b01fe06de16782e9061905060d080a101461e142ae866906fa4f3c18a87a50f7a17f426f925f113e10b413b82cf0fd5049e04a800b008a28e499480210142028c3c28669024e2004464927f04ee521c34685df0bfa16d41434127814228e40d080a30f86030c0628785113215c4b2b855d06fa4ca45d98061024e137c27b817902821514442883d2d2652f41684127814619a409388c124be49fc13b94bd23924892093c669290e1a34b4991c92941025648e8045801600843c2855d014219a402d833b06fa011448780951352582499881a31fa614dc29687371056208c4888915113e216c3709371079a1374a1f8912812b028448481b711f6377c44b88c511e6240409389030f96241a022c00b00421e14050866900b60cec05181a1012a011434585911cde232446087c310b6497c062802d0ee602844fe89c5062626da022c0450c961914050853b184601ec334956f0bfa06843c28ddf2492070cae18318808b192c050866901461e140e481db2676028405186690342076c400827724fe191c324864b0f0a15740e185fd008a21743e280c501860814020821f042a23d2022c0a1014619a40ed880104ee49fc32386490c961e142ae837d03724ca45d983a700ca01141458205043e4f3c61187bd0a5a1cdc44f87a30dca1b8c3f5428b8142200493f9329014619a413b85df0bfa1924733852d050f10b4a5e88ab1095087e40f805b067602841be81b9005a081471294ab0e3a1ecc45080630441076e323864b034222643e1885b28ae0314061802d265201848f841c980b624f44fe836913090496324864b0cd20684051882b10461f0c92f80c5018649fc13b802d040a017c2ef87b4812b028400586690042028c3c2855d00b60cec1be96912c9a51fc4d4933112d6192c32487371056208c414889f0f86497c46285e5110649fc1d0802d040a017c3da40218016008409280951216009400d801302da4fe2092c00b13061a044b840958016049402d809506d20d944c180a1145639544ed40958d020254aed9390812b1a042ce80210b5607140098095050e248a0dbc05b01420da41b28ecd12010496050800b0cd204940e4890f122e241c053891d0efe076c05081b712061ac4482828b1c262074a2587ff1c4623f20edc1210142029c2b1805b0676071c0e1862d12120e3c41588231c76497ca4180ff04ee1b8416782e912090726092800b033207240408ec4839307244c1416d8142028c334805b067605b20e4c773004a006c010801327f2016c005833b0142028c334816dac9a246ca3f41259456002c36880a10cd204940b680a32536260a0b6c77f00b60cec050891512021c6c29a864b118623ca092c00b0efe1b4418580a10cd2016c19d837d048e0d8c3168125121e24544848563014e048c38d8535270e0e3c42b86491056208c410885b24be227c97f93712af6178c0b641258da22694185802500360084009812527f105b635787d6824b0284051877f0cd2016c19d81b92c9a51fcb25864700fa01fc41588230f9e1f0c42d925f26d6220c93f827700824a5c3fa87a1074a2ecc47c400b851e002c09281c903b6288c12380a10146016c19d81a1043e0b240b6836313be27bc335853b1bbe5794448889324be215492e93b126d65094984807d00fe23dc05081b9008a1e843fa92832af505b602d833b13ae1b444ff8a03024605b2164c05b06764cb429d852f0591087e02d833b125a1b441b1894d1262266499641db83920494005828f0142076c4c589e9128e02043688199272a293452d87bf024626640a5d25d0295076e010800b002602540e4812500b60cec0e281a103b6248c49686d1128625349a08e6e83b7068405081db043e02049ca91b3112e377c164c9ef0da2294a10fc97f0da226220edc05b0676048c0ed816d1319076e0d0805b06760284040839d27290726092800b051e)))) (q (q (ReplayFast.packedGroup 6 0x393a396c72d242d3a0e66a84d89cdf173c42a86de9ccb1fd404e4e558cda30bcacc4e4f864a08fa723c2152da20ffa722c1810326032a51dc75f147538fe8ff92d29c77399419c4e3785a20fba05dc01f0175388e08587f514b2466270ec6c503dd384e6ea8dfb8fea04ea6fac0af26c1340668082a09b1b33f40bf8d8c9bab032406381969b2b11ac2ad4d8da882167c3eb4d8b8de61ac26b4c76906420b926afc04703e9355605a8a589a73500423b42db87260b6a696c7d307fd3496339827101420e143c58d1999aa1ac268ac73703e9342e3198cab8e4e16c264dd3b30dea16c260bc53b159d2f2e2d3824296df11446294b0387fe100c22f92d295eb1e4423486a495bb06340bf811a95034ccc3b18ea894b71cac2d84a55870a17c49334a5381d24ac237bc5f107d91bce37b86f30b61293624e8524947f09c4050867b0cee30bc7524a398c7a1ac2519c303043528ae37e87030d61285631b85b0940711dc2004a0180e636024ffc323032d27f61c28a41120d27be0c0819301a127a603780ba93cf1d9c3bc869e93c73ba4a3b49df903a19724edc1d705221e9c16f881d0b61275e96983fe935316b42a8415f82be26a456f415f86ae0d54576415582be05540cb479f80b602b45e18673265e40143cf96d6939b01ac4e693f0925724ac60e49d1a61611da4e7ce8306aa0d5c55b49cd80d61d740ac804b0f4127160d291c69383038c49849b78ba2197248bce4b122e20ca4dac44b08ed26ce0d69578935b1fac2d849a986c231424d3c2d529a9269697a8402933b01042ef8e469333558c54b49978f163ba435249938fea02624c8d5530e1e173c66a498d8b9e19724c5c12b032d2626071802885331cf43a190b084770a6411d802892e325c45404987a67243824c2cfaf1ece0954852498380f200a24c0c7250a3d25fe3b087710d4525f6134832304dd25c64b88bac92ef4184866497188a22eba4b2d4452135256ea319504929b5a9427c494790f613e2327cc2f0c9d250e31391fa927b400c8c282b1222d24ee7b38faf04964192498c7a70541006e00c801b002e1824722451d8c7a108a0c5c51d031524b6392852492470e0445286b0923b0c1c3c7870c92371c3437482a0922f1e6c30249158b9252d2489c7b3287924463f880cc921f119c8f5490b870604240cb49098f1618749734137803e04dc8fb8526920f06b40568196920b2d745398b5b1c3a5bca481c235026a4e348eb4901863a48fa47ec4e50a22144c35882d11a7123ee21892d291f30ac4a3346c58096011c0cb40ef81de1b14a8c48f78986558218dc031063523d62db91b691e71ef40a6819691b3133ca5342db86fe0b6c16c8395118701cc0cb48c1975622d69238c6e91573eec87d820b1e4d228620f841d0c7a148a442c0c90f4121fe26494a485a30b44696485785a236322f8c2d10be12156168893a90430b4451f481f85a245ca40ec2d128f5206616896f6900b0b4456e439585a20e5211ec2d104791ffe16888d8865b0b4419647fb85a259e23fcc2d11a1504b6168812c8feb0b44ad346c185a21b023f5c2d12cd91f5e168919e8f8b0b447cd47bf85a25a223dec2d11b151ed61688d148f670b4468c47ab85a2469a3d3c2d127591e96168943a8f430b4452a40e985a203a23cfc2d1275d1dee16892268ebb0b44902473785a24ada0e0c2d103811c8e16888048e3f0b448f7471d85a247e2371c2d124611b5e16891de8d4f0b4435346d185a24762358c2d10ef5065e16881968d5f3494b19468b83360d444da89ce8c9f3354386462d85a234b41f645e586b24caa2f1c45516dd16462d085990c45163626b8c168b0b03048e245658fba1e6c71f42d18aca0b44ac98df48aff048c962456581f215922b3c5a70845159616895831be9152e017944d0f5614222a2c2591ab5142e2568bcc8a1300bc02081fd00ad141e108954889bf007c12144dd907a219c2c6448b805e081c6af442d849a3c0a206c23523ad10262f683f0880f135c1d494e929310f5e137826904620dba1e7c30706dd0ec62f786228753135c91243a78c6e097c32b439d8066525218dc0c11ba90c662e282b10dad0c5e4998aad0a762d7a189cd691b290c3629b852b17950b4616880f90aca159c174c2e9195232bc2988c9c85d30ba429b852b19550ba6650852d19350b462b28567059f0b346578ca90a6a2bda166c2cd15f614b457a42cd8a5e2c0a164c2c90a7241c2164caf50a562bc2160c5a70b321962147c5d10cb10a2e00694d0850f187410d421f8dd61ba43b88c8728ed076e05293a6839302cc05b8a588357170c25e873d0f3e0ef2092c4c70ed90376a788db8812b20a4462877f0cd21154b489487024a1a32005c00b1339008604094228017002c06e86710f16008422f81aa8043072404a81c7259a00844b280a103b226e20e4c99301b906de3d994aa824f1bb438640dd81ba025405081c7259a2414010812703b206dc18488fc824f00840e381268373071c0b6d07d21c60ac47d740dd92ee0372093c2c1210e0adc7d140dd812a1dcc01081c7259a02840b6844d2c7603740ec812713a105b605080a300b60cec0e481d9136e27440cf81b90cd205b4a148f5d28fe094c4be41c98142028c02d833b12ba25cc0cf81b90cd205b4a148f5d28fe094c4a84021838e070c01041b985e6) (ReplayFast.packedGroup 6 0xd044de401d8ada3e544bb9557059a00745b64b3f86822cfa5d4ce4526c21fac05480ab14b21b7a51dc015278202a40558a5c85c71e2c0d6856d05d600541718ba925e61a8451d86a51de6194c52394fd019a401496e826304c20cdc4bb4777802a3acc3bb82689e5f37ac29b853915f51e06a458268803b1e0400e8570975306b44a2401597520a1c00a4ef3a5e61a9467095b49cab0d4c5904dd38e4a291c3584c9b99361ac26dac78b1a8933860eb8291200a1b125d8c61b05c52ea6184801485c71e2c352866f0d42514c72a82e283b32e445d88b84802b076400a8b1295772b0c55d8ba8972b58540d686c5120e07ca5c0c1d7052206b48028db483b307e45c081d90c12585491181f9170207640eb8291035a0c04b3980ab0d8a386c9b041d98d5e2e040fc830103b22dee339931283b30c043c5869f03b207e45c080ad26c2353c0fa8ce1287907660fc8b8106022dec23681d897034b745ca80150c364b2cb31877317012e5696e861b2cc64b2c0ecc77308de06b44a2801505d607645cf4b81972a2e048238b9e883b01d420e4dc38d8a07ca046c08d1789368619087f89a3f347c84a4d8186b63a926a4c37521112dee3c581c32b6e4cbc339966716f64bcc8d68fc51f2d33860d3932f015a4b2cb3d927d0f4a36025d7c46d0c362eb6b71965c8dc71b8c6454b9b8c365ba2100c34d173507665d78b81172a2eb497b81d904012ec61ac8ab8957b2ec41ac8abc95870d4c1a88ac2841333841048fdd040e3cd2104c209041a3bca670d1271f9a082c7974ae78522338c0fe8d4a8f3f186c30483ed0e4618b40a6801a8403498498441fb85221e7c10081fb199d26ce35d8a46933b16fc7bd864c8f3f0a4467081fd1a91128ea3184a30e591cde0eb81f109030a4439b435b985e2bfa0d9c0f90ed90236a278bb4802b005424093c3036602344ce879f1ba6591c1ad479f8d2e172434c92cb0bde1e7a1adc481002a06cc4ce808d0d32429434080bd20be0d6c4f785ed1365267630d808c86b7370c8508c0108b6428a1a4c1fd204d023600a81b3011a0d6c6e98349259600542408681017a2b9c4de435b811a12049e189330d0202f499796212c8e26721a4c08d09020d6a046c015036611b4802955f13de02344838dd2811b11b44f7955f200a28ec00a84812786016c0d98933048e1a0405e932f2c420cdc4ce8349034e021c04687b31a9e251401484012dc60fc420185d12b9a0f2a4cecfa71e2626f42dd802f242a26748134b75884e428a5abcb5f16b614ec5564acb96ea2ac2270c25515960d5c56a448189c212024bbcb5f164a2cdc5a98b2d16822d6c5ab87810cd64672317d03121ba419c86a862f219112061238481002b091c0d98d4f12ee24cc00a846d26c202ac05681f311bd00564bb8247036636dc9d4878b002914ce1508da0802b5b8ca05801485930b246548c9d0a662bda800caaf1e1714e45ba46af8d5e51223fdcb511e162f5a1b8c7fb2cfa16c2095c079025604d41b84ff59f76092c836497783661a644f7955f0d22172412389770e46488a7e2ccd512453e465eb8b51208e309a7bfcfa921860ac483d4f738702065a303d26d1e2906ce0d986070d413d1601c87bc9c57013408583f0933b08144ce442380ea12742114c838072321237bc2b71b61181e30d878b048e181c0d986a32cce555437b4ba78b8e07f45d3445b884e116c6418f449b6b241c978462f8c5e01942138e2b1b693c2e0ec8c269c9f0e0c2d886f30f4e0442442cf911f8a3fd48049001095e101a3cecb4716d22d8491c8b268c0f03340d9d4f90f1624cc1238681017a06cc3ce92e70d3e55549898f0b2c324b74303479d8f3a06cc12391950d2a1e2c44286ff02c63dca442c79d0366091c8ca879309011e7634a81b3048e0714a5188850e4618fc452879c910b091ca5180c72aba22120d9c1b31eb527765968b4505da2cda0d9ce4f0f16091c4748eb325ce1a7c4ee81b3034e0dd2727c933048e18244748e4f1efd3ff65ab8b5509ee2d6a7fdc01703dd393ea0b967b1c9d3dfe34a8f7e9fef2da4b048b469fe734446fe82591a813e660f8956703dd3d366368c7115d214ec636932d18953ab694f8f4c86930d2456449bd9f4e42b4789820b137930d67d390ad04163c4a126cd9d1bfa09346a0434bacf608fa19fc247067e30cc1a58c5e86930d541b0834918692b9e123967f0ce2119c4a296a3034e00e404e49bd9f4e42b478990a10b7600bc756435ba786591a124cd9d0492350212ac34f06b60d74573424fa86626f412a824f1f313f8612394af1fc123a64748fa71ec2096485749778c661972499c61d0612086a489d46d2aa5243e16689328def091caaf900513de244cb1e89c7121e1a8c37b866d12ee4944632842720c6435c1268fac9fc33674a1a8d109fbf16e42da90c09c3f06bc70f4fc78de64d727cfc18d23c20a127cdc78b0dfe248c1b64f97848659d42f7967a9f1b02c452541a98352387a272c4e50d613e167aa82129f0701cc1214f7f9c8a1c8c81e4f7d8e561c9c75c4f73ac26248c1b94f5d8b86171caa1901a9eb301b42254f558bde1f5a70dc0391c353d4e13d82129ea31dc43b1870c9e831c9c3958cdc9e7f17b4b3e4f3787021ac4655c6e319553bf6393833893ff27fc11e4ecd99aa1c22762c5cf1d53207432b4e4f8c7e)) (q (ReplayFast.packedGroup 6 0x40866c785a72d3d3dce347923e81d7574c35d80eb01ce3dcc14f501f8c72108280ecf5b063a23a280dcd4706dd403e64687871361400e7d38bcd213d3f367e69002a01b1aec36f4aa58ee21d8c938958a93733da44dc4a39aac61faa31cc63914712a8e5528aa2992b143c2504aa5a4c62a942288c94a0172d845b5845314e9113e6048c11089e303a804c92f0b7654b2800ca0f24413f76a3882649a2b1efc68a4bf984520dba1b0c36106aa2fe27e6cd5b22c90a8e0f682a29f9318fc31d8a2a9f8707b4ac24f9787061bbc40e4bc198222a3c22a8c0e973f1c0c5e04abd957a2e7a6c5c3831b1538268458fa51c1239227c9d6ff286d33f61168cfc9f234c2c95191d49ac300dc6b04f7b8b3e165c3114bbd8d625b74a454905889a2412551caa31926114c6564927977a249c5dd4f3588e2112c797d52f09ea5412779c44917331dc43b586c715d529fe53f845517313ad67c98c6c9c9f12c48c44497892e2602712d1d508ed388664e8aa108aa327a6c6d6531b1a42ec25e90ea9c134c8484e4d8d897612e485e4b718b9229e6311859f2c6d29de3e296368bc729dc5b88a7714f2178a6b0c0351e9535165b58a7508aa2da269ed4211505347e7d38efb213d33f60f485b099e7488431b826498c3169cb214c51a42a17e44e54c4f90ce54025e0c6fd103a30ba542cbc5150a11445e049cd99fa273247cc02f11f1248e3c589228477071411d448b856e122a3f4c3551d691436297850c862b113c18a459b9702166a193c3270fd12f0e5c08bc298432e046b0412d834a04b255dd5a31711095612a8aba95870d3c5614bf784f236324ccc69113312fce31985a2885b17042164be9a8f234f25d8c59719e507865c081e094872e0452149038162240a483c385120d2ebe01b944c9753114c9944a29809a28a25c0d4eb00152dd628784bf0b2e108400f8599094912060eb8480960b14d47e14adf9c120162569c35f2e0d0e561bf839480c706fc03148e1833a2382129c2531c4903b607696948f8b18c43e24a99888e48524f9cfa9218209647b149b9a1763ecc68f8d5a8f3f2a6456f835306b22b4a00ec2b9055e3f2200ac01d002a4b323bbd0a116ea4292196cc5f0a762b82086c2e52ab204320d3c05b14b9033e5fd879f18d900564f981a7019e1e2c00e83830dde005404880c70112071c047810d0192065c0758a4f00360cb4075877680371e2c34a801b0d611dde37795850e11069e067878b13721a7c00a92e7003a5be413781ed0eee069c1b749b993e60074377878b019e071c1c180150d2a1ac43d38c8b0c7e09a2379c26903da0912196c31f0652099a0f6c269063a09ba067c01d002a033c0e386530ca21bcc1c1832d240e038c527874d03da1a6c34989b8865b005400e80cf0112071c047810d0ca6194437982d513e60e0c34d8693065a37524f9c015038e038c3a649d58d221a5c2f78e4e819f27540d680ce93ab007400a8653038e19443798383160a033434d86930f4e1ac464389d51702481c0f489f29703005400e8653160a033434d81c70ca21bcc1c186930d6227543d382d5259627ce4f9832b04c92c1600a801d0ca6071c32886f30706033434d86930f4e1ac419087e695bf2fdc1af8ae495332c146308351184127ce91f872f026e368a4ead5312ab6007c8fb446f8a4e36cc496401d803a40f400a801d08de56040d6808f011232124bbc6c109e11e4e075819688df00544ea809108de1e2c30486130f260e149978673261e4b2c54c96d70d4659cc93e89771a4926e635880c701920054047808901223cdc39289b88f271e4c4ea8adf019211bc00a861b011200744af8c82937329043688e128f2711bc00a89d515be032400e92a90c3602243c98c83014226e482389f295bf0074ad84a99802a08b499748bdaa5622f49044a3b859a4caa502c78b0e19257602d8a5e92af254c4ab82ed12b9074600f813503a11c2e3c5870a93fb19444c849e7965e0d4c5b649d59d66007491149d39f22312a1b8c10b277e1dd41b8446f803a11bc48949bda8da1c42237c46f002a194400e89910386080c4af446f803a2eba236c30506dd0076237801d14460074236846f18d911b62368bb092ef006c6ea47458e8a2fa24a2c9d328dd239632f84f0803b0c2400e479f98e230dc3e58ae88c5f01cc12244679e4240c40fe8fb4866715b4797401d803a0b8c30d8a0485c7070c472401d8ee61e2c0d68015003a1c1430986090dfe251451d82e30d2a1a6479b836f0666031c044808f1482099ca06862f14b203cc233838513fa35b43584467a81a1bfc304861b0ada4aa402883e90f3e5074b018a251a820b34233462f8ada15643de8a251a824004233ce21165d0cce137801485c728ec0d689450c12184c30d878b0ada00543a692e52abe033480289ef2af2004400f8019170229644ea80e50ab22a64450892d0d460b34130862e803b0b8c3c582eb003a351497381f125ba1e2c34f866d13ce51b46a2844d0ee606b400a8709147630bc8008333018e02240478a4111e50cce00a826f06764cac5a3401d85c60bac00a86510ca63354349864508da119c22687730f1615b434080bd1d9a1b2451d8ba904c609849978fd910fe5a6c00e87150d620ccc5128976803b007496e87d315be48b44de4adf859a23bc56f8c5117e64bbc62749bd9896) (q (ReplayFast.packedGroup 6 0x1c3c364851b00b60c5c58e8b0f0f12068c5908523154e0cdc1ac853b09b653e43a48b1b1fb213d45864337954e2c7458781a30f12016c946864516422e8c29d874913222c3431b83368a374a341ba80f9145a146a18bc965028626e41b5800b062e148c1ba431780160dac0a183170a4703e428dc70f29e6283c4c882c0862f26e40fd89cf21520c5c005836b028607ec8d591150e1e173c376969b2aa6373435c96450ab2146a18bc1430e1e4a344dc836b03f646ac25484c909a2133cb4d89cf0a463c4c7d390ab213e0c5c2a590271606196a4b2c01512c929be01e87bc9373387c4b2c65b06d7523456e81fb235626e46e98fd7138a03e43b98b3d0676058c4b2836b163a2c7c5878b19162e29bc22a8da692cb374c56e8b3d02c64d821b5c36b1ed2259459d84f716c9374e3b98375167b07ec02d875d16252cee59e8b4d05da2cca4b2cb3b16960bb4598475da32a1d74474436b92ca0dac09f4b8d9c560ffa3aecadd0eba0daa583c1af190926e60a1891291db02943f448cb82163624b3e81f48baf1724a9a414382862e3432d4315a2f2135c8c04143971a17f456e81fb235626e43b983152616374c9b08f5b163a2c7c5378b0f160e11540d08669074255bc46488cb0a521f0c4168e2f266e0cec0a193d5154d0c563b989b9171a17f456e81fb1ba64d847ad85e3163a2c7c5378b15161e0c543c281a10cce029498285d7005a1a3447688c91196216c4168ba9266e540caba96989ba71dcc4dc81fb1ba6488c4e68b1306ea46526e9c9b903f6026c0b1919516250c5658f8a6f062a2c524e6c16300b639a24dccb8d291a2b740fd91ab038a38244e6836b1ba63f5c0d280f901ee046c642810700ee59cc82c89b9154a2ae422549b98c2a0f2c4dc911596d22d9427b8b62a0b3374c07c8add139a0dac5c68e0903f6178c82c847907f2445282cc98720b2436a88ace091ba6069408d8107081227345c695d8a0b32c7458c84f7162d374e56e89cd06d61dcc5c681fb1ba53bc66c68b629dcb07144104e09971a523456e81fb2356042c92d89c5244647946e9d11717472c745878b1f14de2a9cb488b208dc70054005878b259a1bbc3868ad10d761b8a5c7c01500161e2c08592590dda5b1c09381810d72374c6e64b8d83f6186c5a84a7f802a11ca4eac375049d27360e28add26c21d76911803900d629021b5c1c5007201aca518a410eb908de1fb89b483f71abc1b581fb1392070c2f79615023605fc11b85c9232e188c3c58971261a1f547cb89d492e318dc5bf4237939217bcb0a811b034a46ac3b9836b046e164455286230b9625544b887d5259a0dd4af84971939217bc3b99615023606941ba89c906d608dc8d581fb0bde2e54b0a811b02fe273431185cb0ee6069482c4237939217bcb0a811b034a05fc0e1877323561e2c11b930d03e24b34377870d15a22294ad64237846e27242f79615023606943b98374846f27242f79615023606940bf8a7f235607ec5ca836b11d208dc34a867112e2441a11bc78b0386215c4aa870d0f7e34a4954823728622e1a5bfc78b0c1234a4410870c957317b471b4a878f0a15fa53fc0151dca2734986934a86d71abc30d865b222a46ac0fd89c90bde2e54778961502360694772801714fe079c966836b2356046c0d28a87259a1dac7a8961f2b5a2b42543d2cd0c36046c0d281c306ea2a1c82a8b8f16fe2e3455c8a7d170a2e4404a8e0c950f1c7c7be8ad086d723a480e836a94ff44548d581fb139217bc5ca861b2c2a046c0d28ef11dca006401f800d03864aa488c91290faa215c704912707f23e4c8838a87174629fc178909b1f4a3c4484e928f0b7a3bb2894cf510cee30bc07e4e098bde585408d81a503f61f5442b91271c122e0c1788b84a24f0dd482a5119939244548d581fb0bde2e5477896150236069477291169de327242f79615023606940bf91ab03f62e540e191152ce64d2c966861b0c2a3bc48eb953522313bc67788f50a233475c42b89cd06ea4166474905517222e3c5c68ab914fa5a445c25055a252415482c90b0a22f0dd44744821904241ba88ac6af035e046c08392352ce62722888c449221b02dc9a551079f5e3c6c1039090a20b4a3c84847d58bde1f521e4c03b079104ee00b813b0d8943fe08892a8a1d700c402950d58c6e093a75cceb90c7618fc38f46d9865204ea369c6d90b0e1b4a54cca9925a53f5689d925517653cce05295e49b23177c6c84f29a27a3f5415891a9220d3bc635d8a5093833bc479982b113823ca2869c6c5269541de9a58019295141c63e9927d00b141be38087eb1d8541b60a786c4a0cf132c1e15063a67e17de8fa87d309da13bc2fb927ca0c317b431142ab85563e8a82cc2b71f4d41568949088a0a346bc5b5504d95d6110a80dd5fb18bd311619e835318893faea31901a986331c4625835915d105860b083ee980f30c4b248c06978b41347f54ba5974a23bc5e2504da2e20ac4888504b98aa32841a98c0a95832b045fa8acf06b2304a824c5891339411e25d84af22812b0648c8c5f06be2b8248cc35112311fce90e8bc7174a0d6456041618fe617c20abc16102ae065a24ec557093a149a3c9cbcd1f49039e0738792a077005432d50398f1a53ba819c6ef0e1140c62dd93a31f7d2fe61348bf904dd40962d3841a977b3d6c4748a311779) (ReplayFast.packedGroup 6 0x27441324dd399ca1f5a4e8c36f0602318480091a92c7e0ce2476c30904ca4c544fe811905d60c044e88c0d25ba40044764c0d83ae07bc1488c0c93a3099419d8645261603644e8840281b3036423c910318373ebc86f820b1e3523b66a288ed02ce3bc2476c5591b1a23b2606d06d247527f607980fb01f2046461d83010612099419d836f147e374c23d89fd181a4b7460d4dd381f603cc61d840307fe11dc0e483df0862575452c4a3f947e369e4f291d69aab3ed46ad90bc93fb0e04a6a8ce508f607dc3eb8017008e04e49f6844513f9108e07980fb01f204641c2930b15da27940ef91d70d4e099452c8631084657541b74cfd9f6a43cc1058f20993703cc07d8aed13ca079c485813514b130ee52f93609747409c7899465213d2bb613f80b11aa9274698596cf262e2742573d51114b12b6e5738ba2868b51f41a28adb15d90d161af83451875322e1bf83810e8931e6557835f16d92e8e15c8f4903fa416a573c2b9041607fc7844ac995ce2e8a4a2c45d13ad1d163a28ac906822512639d21503de4c4c023844a98932d446188f0090b315c447788588e8b0d043a28ac8983729cc5ae845516b5303677b8b509807112c059c0b31ced2f9e6378c4b15d239745eb4ae3ab9211d253ccae314f12ec654684551805202e6c985c325c114462e4906082bb05740a8819689cb5adc28884e510152e8e6e78bcd1a952e3e8058b7e93070f7c21c843113052dfe5578b471e622daa5b9cc6108ee0f9c95946c3a81a46a4361943896e30ab415c8f2d041644825a1c0192a39202e36092b28fa3202c3e88b71097a2d0a5b8c7d11c9e45ba5a9cc0d0a56303a565cacb16e52d2e2968c78901741d44059171095a462a598c1310a41253e5f38c1b17a62cc460e91cf1521007600e894e8f8b1f142d1401d803a405c156911e8ee31da43b887751935218e31a8862968712cc8b34b3d8be216c259dcc311e9927f6b458f4c93a705644c949c1938219322ebc5950b3e16843f38fc6822304442eb8015001627f44e9414982921a822ebcaa702231e2c00a800b0c12175c08886910ca2321c694870d291a1faa2ebc61d0bad14f65b492a116c505260a48472804306840104333866614f46574b2383621e442be4a7196464e545384b1fa92e466258cd09b21163e942a28f5e962f0b440cb862d016600a257ec2d1032e01bc0144abd94820142461c06f118527fea2089fe95631fd49f847f981c61fe2553c2190285057e0af8abc95172bf41f78017016e4fb43f64a79886a065a1a7c34f161239545874a6d8fda413405b83ee89b70cac26d454f89ea153a532caaf010229d2529d0b1215e1cf48554a2d8c724912088c61d0221279e0338f5893ab05949ac49d3842604424e7ca6d151629924e0d1fd077126ce4f38b46933b01c40cb491387c2342c64d434f92262d3c1a78b3492ef50e4aab9640867f0cfc74d491386ba0d5c59541118222244a476cab116962dcc78588ee8dc72d8c5b48b472d3a2aba297cb69168e2abc5b3852f11dd190e3fa80968223182430986e30f2200540058143073e25dc0eb811105221a5432186fb10ae1fac49187d5133a23b40bf857d04d24f34133499d92ee044434a80150016050c30486430df6248c37181d70522215c3ea87910fd641dc6454977802a002c0a189770d2a26741c2924b17622dfa4cec6e3073e186cb3189d28f271e4c845497792f21b8a246c48d22591c4679f85b10bd625da0eac5c11cae0752371c14315ba523438885ef0dc604440f88695261a3b94321497f80723fba4b8c6731a7923b600a800b19fa4c32388c61b0c2648ac371861b1c3e1c444e489dc9043455c8a184b5229d1c4684a89c9002a002c6da8613171e1b8c30d878b1c3e52348d586810286091c7fe84a901f203cc32786250b4e19b415096d510421c445964821904257a23e5cb2f16862abc5b687cb16d104463098015001636d43c5966712fe1a8c954811113661c32321c78b002a002c4aa870d0f7e34a447681f0846701b4119864292b31cb42aa48ed845a1f523dac67317d11d7654e8c7b08a231ca3a4c18d2d8d1c4679489c1133a25647e745238ba248aa0a1c1430bae080e97a870e8287175c29187110bae148c0a1840307fe11746ec92d304062c4a388c6af1621175e0a1852323562b740d8811b1216041cb3989c91625148e0a1878d0a461d242eb870f0e221bac3da87f10eba23b4a2d932300160d6c1ba90d491db174483347b58286175c774852315ea196a3a4c1430a46175c3a486af16a11d260fd84028baf148c3da8b710d32050c29187b50e92465c1cf931d2c4a4064005818113aa25c42eb47498b921d2434c8a788e934c743a447b58a46186c32d475d8ba6419c3ca452382861e344e7928d293e40e43ae91ab15ba06c4b47811b0f6a041c1cf88ed0a4623a24e7c1430eba2b748d581b11216046c0839673137327245a848ed8f4209fc4e9475d82861e343ae870f0e221bac96b95e11c564bd41ff475d82865384005878d0c1a58ecb4792d72bc25854226877313921d740b38c49155e2d8453a88ed168d2596578808115411d2680c809a8a47059c1ba40d994e62d145a980d916b9146e2e683ca89d300f45bc44db8c7e1cba1b5c4e914a50cde34c8978862f059404d41fb88d2196a0a1d1ab03f6050c1b586451372)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc2406c84c701e600f4ac685d105d60c04b47963f19961954672851f0c6e28fc0f892dd1a8a14ba734ce6921e5388e3b680d8948755840988a42832b388c0ca4e9f8392112274dc1df150539de15890829cd33c847da8cc7219126d61f989b49c8f410426b9042880f40b4862907d080e43620cacf1b1f5e431486e907d21a23d9c86c802f00860652711d0e321ba12cc86c47778eee39a26d1c00b18c252d48268aa29a7754642d0951c9a5b3c048014c8b8326322c5658dc89a3702cc2244cfba17e2f347db4cd79f6a2f3485e4be787020a72565c36f07022f9a559cab3159509fe13f94d4993708441d841578aee15d40ab8be7832e38f435844a789a65774253427fa61609fa576d5c7016a02e41f5427f84fe59fc2ca929c81b3036438280d9048e1f146e78aed1bd92f0e7dd903703fa3c9a2f5c5eb277d2e3e1bf87c48f3f15bc3cf4b7f81823d2a576c9cb0976380a1a4cfa71e260d246704ac9ada60dba55ecf891f5251947774a738e8a400a4d9c9b31b9d295685290e305723eba4e8cabd0051272e6e78a2513672f346a0494585924372396c82d1439036618380d88c5f34b496e4423a42a4b72142c27f2429054e79c8e491df1036606c8153050a4c546d1428581b2054c02d8c5118c21d9c67d92bc82a70a1413180d902a62b2466b842313a2237a211c2fd0c5e08520a9c15308461cb446f8ce5060207c2396c153084603641428c6119ca098c0d8824703f20bf410a8e5d17f607dc68d800d00321b141508f7f029e358407e84a9179a3eec7db8eef29c63eaa211c15301b20a1412f930b1c8d054e06c82850c8a0bac20183ff08ba054c72e921525ba25141f1c16728b5054e0d883ff19ca100c22e8e2b18c2002c12f89cb07c604b41b7815308462bb464d9212884733944e5969b01ca1134630864505d61294396926505024b743308b7e82a70dbc12f826305fa108c8d4872d0aae4aec0a992bc850b03641428ac9048e26cc0488a5514e630c473b8f012162400c59686cf16bd29ce6308ce500b60a144d9808f0112290413080d9015a4ccc5e1876326a629ca214d047085129ce0d8948911e6031c7654a55850a26cc04880d91592091c17e821518622954a6a8e5694ab024461881d7052249bc0ef8e9e9367036414281b1019602ac05481a7019a11ac2268cd70c8a30c45f3428594aa0a1412392dd1366338252ac285042902ee91d87bd017603f2272c6c109c925165c78b6b0cd22c9a142c0d903620a140eb8291022e00e43688642850b0a1406c81b1128a48541ff8bfb03ae0a441758265043a29cc592885905aa0ca470e494581b20a140eb82910362091c17e94d507fe395c6728c071a7630c2142c9450612036446f83ff0f1a3a94384963f050a1bb452a4945870a016c06c8e2304c24c2c4a28e4788ea58ea4a2d2d51289388e1848df504ca08a46308c0719823c4c8568fa711b6082c5964df5a5aa0c0490949458362251436894971c45374e86390ed198e3c7a6d1cc5120020e04a2e836e9b233c4c8569027040a36424e8c1b5019602ac4e8462f836a075c148862e9a7704bc3eb4ce98f1a3b32670d09f2162400c25d90a88c5f3a4c6e9416b82d64a943174cd7836a4c5a564c46b080529c6985933323ae11d40bf9624928b251420142cda61654bc8ea40d985d60b340e2825f04c218dc06c80cd15924d8403780af08e24d840558a5926c202ac74981a71d66241c6d180cd089a0ffcb738a71242a1a3c5b8d2dd0a5d2b26166826101b203345648df508e12b2616680d91c8e09849be40d9859a08741758ac901b233845398cd725b92c9646d8b711f460abc7dd4a73968a2d7453994291649338656480d9042a335e0eb8645153631b46378c4b22062f5c3c48cd681b32b241668229061203625a5cb4b18f9036623d8645180e03641808f9295932b242014c499f5242fc1058f1495930c245648c49048e0b3412f83ff242a4b7425489b320053126123830915920ffc90a92dd2c1e0ffc23b83db22292b2669c83ff06120c043e94a71834e156250dc08b012600a2476c08b14b9216616a8d3a859b23b416680910116098c02d8859042a4b745a8840307fe11dc1ef8a5c90b323b416686d183ae0a4407881c0859b23b413186d1042a312447686d125ba0854131807b05d6100c1ff844d1d360f3456487450f3e555c50d8f95059a15c444b91b310b24ef44778a7090b33e5442c4ac984c6091c01c8119159202f40638ce90f7a12a48014c5199ca2e7c80046d191da1b4467282631862091c08c8ac918a2494c9788ce12939314612381d7052211c474f8425009e39a2368cce504c6016c20183ff25aa075c1488c5107b611dc0d680c70da2293a628cc511396527274fc05b048e045c5648dd501c2293a74dd30b1d3e11da73bd2151cad352e99f91f529a933a61488ce91a96120c6714e579f4e3c4c0178e569cd33e9c8568f132142366402194de9cbb5b4410a4e579f4e42b4789950921412b26a4b919926b2046408b84a915921fd2222c445088602dcb1a4a43a56655842d0892c84ff4c2cb3f8a432b7609fa72acf4b179a3d8a6c8d0ad1e26427c6c890269c9f3ebc6ad90b69c5f077410a42ff83ee0bfc0f94e0999163722644c6cf191127f6201843907fd274667281f291db23b49b080a9262a02ac52e8e9313fa) (ReplayFast.packedGroup 6 0x3722270c5b907690d861b084e089370d5c9c4406586120192152cbe7126107ee878907f05623eca0dec09b0072274a032c1fb0e0e1bfc382861b0b9201e4b1b82c11d5254d431a8f9707020a446e78ded037a0e8c7018cd91b3a376c0208e4b00620194418883b0f2e1f9406a82a51b7e1bd46a04447903a2cf20fdc0791b6e07ec2e786df03f60ffc03c800b088e0dfca6b849a888f353c5cf41fb80f207ec752954b0cb507ee03c865b00f20c1c752830107fe1f4c317849b03f611343c5845f088e3bc224dc4a901f20dd424d4281a61a357c14044e99e2a03047b14349849e0d2224dd2dd069e2e8a223c2eb0a525224272929525ba4c921b4c65b00f301e41f08079060a0da422387c50c42586c7858400888f0da403c83090c151116154907a86d30da403c862101b2086a1b4c0790016087c184965c846f5b7cb1c41b392b20dba092cef91e8e0ac479540d78aba15842b18cb680f301e4092963a80f308dc03c861b024a172422380d704c6168cafa8d450c6606cca46871f1f5e438c15b8b2e846f01e430d81250b92111c4e49107296a1114551412580f2111c06b825f0d3204941cf878d18c2168c7cb91ab2d1e059c8d48ac8824b01e434c85c9088e08da03cc369024a111c06b826304be002c8d58add0e1e3ba443f91d72d36126c2008403199600f426880790fda54e464283f102b648ea24dc70f251a46ac97a83ff242a598c7ec833906de069407880f701f2046c4c195391c550da622380d7024a098c12f800b035e0da408d8403199613a21b4c4470d5e035c1b48447073e0d8c22687ca8367441453a4125824a19443298447001606cc3854125888e2eb422380d71c3e0dbc2c086510ca6091c005870b2b1a04941f99463059e39a2223c4470d6a1c1424d46b58c36111e06b86b506d2111c06c87c5a5ea1952223c6b50016194c3288581088e269408b80f915be39bc6f68a2522291ad63e280d90ba224ac00595f518a20c1c37e870303021ad2495c7c5060e19523e2c447134a035c223865305d6002c34d8693060e1bf41b7922d0f8a3cda489cb2b14762cca3e2c5810f8a4bd41f247c5889a2dc2223c00b088d126e5c78654883312040fb43e18c42086a15ac4d10ed9035e06b82b520020ad406b841900161f1413086db28d6173c8d58ce5099e03e42d8849b2d1e24b49cd82cf07c11f1606b8cf305691ad60c78c8a8c170fe410d441981ae0ad406c84d12001035e06b92f50569035e06b82b5001604440eb829107ca321c35a86b710aa1c7420143e58c1617e41ff40d78612035a1f0c7452155035e15a92f50e0a0f84a79878b08061a4c2348e6f01ae10646f681d725ba44521f0c00b056a1944382887f185e03e41f092f5080611a4226800b06022c0c1ff92dd1fb20f9457387ca8383374c7d940f581ea0702385d48d02221c2c20183fd0c161a5c34887d313b63f1a385c1110d361a4c34c845f07fe2c0c3e989131c7d0ad60058447125658ec38587c5125617243068c61142a52d415a894f07ea368c58f47c586fe1f14a354b1f856a195425484c7099a424485290e31e363ebc86c8ecb0915253e132824701b212a401c894f01ea525a4a7c00b1dee4154551963892571c2c2d185c90c1a318450a95f50c420ad41fc80d928d624aca2e94610dde1f541238265069227249ac8b3f00d24e6a495c5c9046f3184a5a8add046d1c2e3878ad90ca90ad600582b5088f194c3288e82856b0ad406c93d9088d14de6078c0b0a6e304a15ace2500161c2c38789550b9218344a79685048e31843b694b5142a099458f934328724aec3f387d1056a24acb1c494f8e1e0fe430685c90bfa25546da8e2500161c2c63094b5142a099458f945b2872384c11b8b730fce41540c687d1247a253a712c00b0e1638927acc27913d11c2e32986510c3633543854e258e1e17246308ce5142a09940b28b1e96e7318411b818d16e5384e1fb8e2496532ca459a8343165531061a68c409b6b18843874da18c263d626b6c1c51ad925de8ed897691f31d7c6d046f58b8a23e21f0c6f507c12fde7f08ff294af061c5fb4a278b4a36d213ec63b04f926260e38988942b071450a49738016005452b47c7801600545134755801600544b9412b802e04aa110c755044104063c281008ecb070c3b2446f8e4a11ba064c0c91c250e961d287c68037062400d4f598f163f124edc1c713b523ce01c88f29adb01cc6b64b0583362c126d0c76b1b41275e4eb82188c2318442d84a43948616649594d0b9a1650e211bc00b152e08da27ac2cd09ea3e42275c4eb032d3d5e10884029e9b579c54a427d84fa51024cec863133a4fb25a9cb5318153d263f391a90212201279fc2af1f453ce64f28f3194a2475a0e0c1d705220702796cc1317ea0d0c5f64f29845632123b8c7610ee13c860d094589dd70ffc201845d07e12e367c08f871eae331c77544e589861392276cb8d0235039e073829c87c30f842764f1f812e01a403386d6980b56945704bb197623012785c6211cb9163e2c7836e9e1309ec9a549b5936a11ea639c7d323aa31ca223c5d11fb91116223921508893bde0598aeb0fd93b2e871874121b9378e5518de29c473c840608f6a9b130fcc6c446559c4603e432a4c0380160fcc60184768cab195437f8707022e046406c85d10f8a57d464546559c46)) (q (ReplayFast.packedGroup 6 0x16c0d68015003a320c06c82668447062409c805b035a0c5404483091905039e19480e6831304e402d8315003a12a40d6801503124964aae8add235652340a18c830f4207e42bd8223277a275c1098f550472240cb1b919514e5088e09c81890af6057c0d68189291a2b7418a955d0f4246ac0a1811b2abe04e402d8c8303f203ec00e801503b2084c2f78f550eca4c2c11c8ae32c6e133c8ca8ce083b3086c0a141b984aa07620c4c315027200740d6811701f63994512943d00b612a408b80fb14b2399403582911b9e35044d9854b0492338a09cc139062a007425481ad03720224131825d19061dccac081c31392255c0c441cd9826305c60741b982720c540d6837506fe557456e811b2356050c3d0934d1502084c3af8e3b06e5062609f87928273005400e813901b2196a09cc30701e6045c18a87cb011e091c00e83090272241c0a994e1277a06243178a2525521b5c6ea8a5f013e270c3e34189a77a53840798117062a007425480151366415c36b8dd514be100c4a987050371054e08b890701e60c5400e84a9035a00540a989cb1baa33b470e931d1d6a027a0a9c9b312be1b6209cc30901e60c543e5825d05d6007400a818703124014ade813929c24ef40d982230c5e17f4382861507ee054c0e68c1117ea30244a48c0e839b097425480bd008a073401883b710761ec4875803f05063bfa0e6c25d011e2f1430382cf092e4aa20a9c62f07ee09740478247095202f40e68e490c0e3fc49549213092e00fc1678eed02a5073612e84a9017a07340e58f7f077620ec3d8804521d600fc141902a84470c54a70811d05d601ec00a8b2f16d62abc5a38b690f0a4f4209cd5bd062a1f2c8028187061203cc08b825d011e0224123801d095206b400a80bd089e04e47bd86ff0e0e1c1473086230b66167452c803f064e15b4232968f06de2b2c92884c306165704089827117f6088c1818eef080f43ac0188dc486073f9c7f18fe909ae101a111cf7f175e20c441d883723961ec443d90eb0a023d0c1118f0c827306240c392dd147e1f4c0f893130c561684375836f1c7a2b2c09c8a2b0f1a0c0a227c11d06120bac18a807b002a2d145968aad2b8a2d72193c705002a3decade9005031211c40d9930b09a64aa419395cf083b19fc39144079fce3f947ce8fc125065484a4c4361824a48045e241d986c2076218ad03d060e0c5218fc51708390c5607980fb003a005461d81c500b60dd406c82688607155425342f999be341c40d8cce84ff173c38186fd1d51034610a81c3187501ce0d6801512560332028c7690ebe3b1200ec0f901a201cc0d6801d0236041c0828185002a293c2d5859d23da557c9de91bb08d64be492884c70a420142068c01d028601cc0d6801d0236557c8dd821a80e706b417c801d81f2134425481ad002a045c07d80f3099a131c00e855b019a034480289ef015202ac0578a5f1312070c2d5859d00b6494429083c71cca091c131805107ea545c039830308ce005405e827f089e0c544d143038386252c4e1840684ff070c0e2812512b2010c13f88851f423ffc4e1845a84ff487c13f85c1232101ce0399591089e460a039c93d129e270c4a5405180b60cec0e1821525ba25bc3aa891f20ae01ca00ec01d07f21344a44805084ff171490f405181f603cc13f805b1876297c00e83f307f24ef42668d95077e131c08b81ad0d4e1fd47328a59048e0144734805b002a0c0c2cf81eb063e5324167946319dd0c7e00a870a86070c0ca6482cf1ada476c28f430380b61c2a13fc01d07e60fe49de84cd1b2a113426380f301f6045c0d6833b04fe0c0c0638e9d063e1fd4a06898905aa0142181c33b098e00741f983f9277a13346ca844d01e603ec08b84d1035a09fca448e650efa0c0cac89463079d1df6183908107d20b3a24bcb8126663ce433d8e87092d0fa6a31836e84ff06b40658e93187602a445081c30a42085496e896f0eaa247c039ca8712d9007626384cd01e603ec08b81ad2cee09fc02d8c3b14be007474e807304ce399200ec0fb01e609fc02d8c3b09a21334184801d17f50c0e1238e68803b46ecb47801d164a2d5a13fc0fb099a045c26881ad002a25448dd83092912399412e827f165e4b74b4789d284ff03ec07984cd098e0c0c4a881ad022e13448dd827f23da16542ce83092912399412e87f514b2031c353811d00f60bac00a83e900a2274c3ca857d06de1df4a31898293a711c498589d287d3276c232969b07d1276e183963f1fd60b3a4c1cae927a230124a8c0f301f630ec2ce922a8607045c0d681c71d3a0c7c4c18c3b14be37ec353427f81f659dc26384cd01e6045c26881ad060647b48dd859504fe5224732824704ba2544232969b07d239a24a8c01508e24c2c840895113a70c047cc4951a5ba2cb213fc1ad298608540eb82911cca091c12e827f1cd10c0e61d81c50386570c7ad846706ea0c0c4a849a585aa4aa2385cce519961c2a18fc381038e0c7c36cca5f0dad01ce74e89830d4e01cc36c4983a8c61f9c2cc83c69303404c8c782b1223925668898ff9056245f24a7d11b231a0ac4808493183da3a04379492bab7e032a3e5c30706e91a0e341939289b3019430d84d88f8b311480d479792d22e8a296cb1b163a14b459044d9a8da1362385c981059d1bd68348fb68d6b1884201460b8492) (q (ReplayFast.packedGroup 6 0x3e6a10bc2170c1e3b92253c09f23d65a2a24bc01509b1120e7d1880f204511c634c963688c3116c492847488b729fc23842d385a6113e0eb9400884736d40a1441d9eb6407426f829c880f0a7414f801f1795089e314822687df00d4664939e8743581c1d04361802a29d20fdc3612c1e42ec7d9962d0e0a3bec8788fb31bda0ae40fd90a90a0e0b54ade80470dad0d86829960e869f151c2488daf0afa1da49f7434980663efa1a2c02f29ed0c360e28a41048609044f28804860731bc54d845318c90b8e03284728593420c787820b1f450a661668ffb08410a0e9ac89d5263106b67a58ee704163db20d3c44b09ea3cba0abd0511625034601e80d0824b18fc12040d18b9a0f1a056c5d101b102ae25f83ca8153324cabd8bdc81232ed45dc8531177d021e3a0829921f901ce87a873f21ed00963d384db0d6100760398e45010e0094078807306fe00740488dab144a0d3c6e4408780e60c24a46407380e6021c012408f829e1a9a039c015011e02b4039814314ee00949e380a90156265452e407380e60092057d1151fed02b60478025003a005406693c7015202ac0928a5d0b5656040569637132902b606c95c2811f009404780878122021c00e80f1139a386c6d587b3034d023e056802501e203dc0478c3b03864b744af40ad804a03c407b80d0811f009400e81ad02ae009400e81ad08c202b408b80af011e3752056c70f25ea13b42ca85a10159062e046830d177502be18480ae82af03dc07880cd139a23cc6d5895c815f009407880f705c630ea039c0f101ee01ca047c0911c3501ce012801501224e4461d402580e627bc1648157004a173400e8c46804b01cc0d6818b02ae01cc00e81ad002a00941848f7b263a0a0c04780fd0f7a039407080af2dce16b475a85511289009603983fd02ae01cc00e80cd0606023c01280fc860701cc0d693bd26aa1d3420480e52d350be62ea8ecc82af055c164c283003a3942141c07301990956a2096f1047908e62e0933d1c85055e03981ad02ae062eaaf811a82af0c240c58073200a06b49298156831701cc2018401003a06b4066955f200a4ef49aa808f188e16542ce83f10dda1ffa039c073031600747288e448317062c12380731bda063c00e81ad002a02f408d8e9d024a373c06c825502a60a0c25d82388507373c707829106060be212ac705023508e61488d07090635f20c5c073048e289411c818b07e60a0a11cce45035a063c08d82470522007405e823926f63fb46a0848319b1062ea7383fe8277230485740ad8dbe1c3a039c073035a2b7400e8f45207901ce00e8073015a04962e683f9078502b6056818b00e5031e2e987031f9226b2056c125003a01cc1848187015a031c3b68c470b2a165c5ca944125ba3d6c589412580e6049409d818b803a06b4537413b803a02a405680c70eda0954623412580e600740d68125030e29ba092c073024a007409d80c70eda09ba092c073024a04ee00e81ad032e4d840828107011e293c2ce83ca824b01cc18482eb003a06b405694f9181a4b741e2801d007a03f407280ab0152262406380af015a0cec123844d08d60fcc3b692f5188e09a41b085b323b6149c164855112262e344c08959176e0492065c8e91402093a039c01502760c240c594f9035a01cc3828f7b060e007491d9673068a3d140654345815a031ca20837502be0d22076d47501da545a197c5f107dd0ca662688ef18f50c9e2ca85a10dbe1c220c5c32700e606b408b818a864f0c240d68eb31d26241c09d815796a24b74a7c8e1c82770c1c0ab8309035a1134039846b022e00747288e93120e434c065801514ee0bac09d86072c5a02a4175801d035a1bfc3838bbd176a2e845dd84b711dd055e08b801d00e6394418482eb1d26241c1938307027711ac226801d0dc501ce00e81ad065e0ca400a80d9061206b498b8117068a0c1c37f807308ca5a3c09d872304de0d840ab4073865201ca1b0c0a90f010d160d6931706520c2400e923b29f22432194c01d035a0ca4197c0c71e890ca6183801501b209bc19d81ad262e032c0548269291611848ed80ab1d2611ac18482eb089a007405e94f9242624c419792dd06524d94297432f8c1a585c391432985d611341ff8fed234a4b741f88a2b0b3e168412292b30ab215e44898ab306c10c9e21183fe862b036413743038082101a141cdcf1ab6350212ac597075908e600e80150471092616a8bf12a3108e69a480d884473e1410d418b807239920c4d0a72156427c6a990a282a73d747f8413bab82562a09cc2f305de2e4a064caed0599007607c94f90272016c18a801d035a00540c48089011e29040648c8305d603640798a590e9a054c1fb95cf04ce08449548d730276241a0a9c0c9031204e402d83150112296400e824709524b540a9862f1a5a31e45974153862a0624044813900b6032452c801d25aa0852064c3150312022409c805b011e2904123801d035a005464180d901e629643a6822304723dec0a982670dfe3a5409d95cf03160914064941d15d9062e1978229083904ee38287070dfe4aa4114827b02761c8c0c5851909a508e611181890272016c0d68315011e0224079874d14be29041238239049230c41bf819716a2039c96e87d3002a49dc9408763068a4d4479a424996a24b743e98e5684730c540c480890272) (ReplayFast.packedGroup 6 0xd9e060921e866b18d42878d8f2b96007c25288190b321a6ca5a4331a85e549c22587692a990c5e04d8f60855f3a94aa5415583ae0a44a6680470096055214ad57b18c909ae87d8f71219e3eec7938ff50ac909360398b20813300e404c408780520b4432f8d3109e901ce529808700e508d63ea8673255106ae0c980391e3d064e6f6819304d635040d594b92a16373c11a824d1c06289425d8bcc84fb039495c426b8356059470441ab83263a746e78235144a35047018dbf1be212f41588db08327289400e8767030206ac0c9857d003a06ac2669497294d06ae11a837f04d6380c1c0838302c63724a068b29055e36fa0c9c1ab0ef2064c22b9359136a5a8c6f1426b846a1d9c3ba87090b9a18848f641ab835608d4a4441ab866e06ac512826a835708d47018d41002a1de43b386a31bfa46ec6e78e9d006e36fc35682b103560c5c6f8426b848e005411a87790ece1a8c8dd8dcf1a82054c30f87df116e09ac3408ddb241237f2135c93f2a0e058c1334235852208d46a08df719b224bc9568508846b1c14a46423189a22bfa0e8c68f273a4d0a0d3cfb51ed6096487a41958e420a549f2412b803a002c47640c780de0db2057c01d178101de01d924c80df04bc1c081a5003a002c07880f701f201dc1848301022e20144f28e1d015e01bc57e80590256031ca208641024a50b42cf85970b4e4b7423791a9066a058c0b3968f03a23da47fe8c4707fd031e0958077022e0e0407b801d00160694078812f015e2bf402c8309060220144f28e1d016603e41b38231032a0cd43b4876b0e4e58fc2fd94f3018e069c13741c1a4120184a5641a787fe091c07c801d02ca5a3cb45847325ba3ff47e64195848e045c02c8301061203e400e800b23523f6435f859919d21c243c592dd0382280c7fe412b80ee045c40280af00de03dc07889e5060e04bc1c0801d00161c140958367046206540b281a7066e2294379826a834f19541374195870201dc08b880501ee03c44f280af02560d9c1238705003a002c0d2812f15fa016405980f92d1e4a9475b8183094206544528f7d154611dc9838a55046d0656b4787070e0a0c2418083811c3a007419a87232352558c2cc861b0d2a0f2425387d116a904ae037827d024a1c8a057c1a500ee0c241808381025e03dc0788117100a279470e801d001602cc18380f9034e0d9c0b181672d1e02bc52e804900b2128c250812b235214ccb6987690ebe147475d8f5b03a21c140ca41d1a5ba14b2095c1a702ce128c1b38163025e002c2d385991dfa04ac96e81d10a5a1e2c32b841c82571c9c0b183670702002c11a8722815f01dc18081a702ce5a3c07b80f1022e20144f28309003a0c1c1b38163034a0e040978e1d001602cc07c801700e21a3c095969b015e1c143838409032a3bf43d38235aac6266430d82179eb62eaa0cac00b235214cc4528f7d220611e40ca40af8676002c057878b03a246a429996d30ed23aecaa341d18b4e16649438ecc82574aecaf58efc815f4b742f192dd015d01de10b81a5070204bc07b832b00ee03e400e800b15ba3f5c92c81a709460d941b38163028604ac11a8f4106624c2c81281d0846b1c3c946928703a1085e0d28381025e03dc19580f900de08d4117890b02860cc4774870f042e54e43eb43319f0a050a195c01d0016321203bcfd700ed069e09786c3066101de0b380f901ee03c40978381034a007400586a701661e944e28a4100ee153c19a8ab522465444af0876b251a2ae40d3407782ce1b0c03b832a8d4f002c09781670db225dc353832b0d851b663c586d9066a3f6448d46d9914a4a32353c12f0016153c19a9019251a3df423a432ba4523f64150832b0d7e5184a94452d8a5a39a234bd53925b513ae27586b0851f18d41474691806607fe0ff900889a748ac26943378c3a0cda221c2df04250cde30d8336868701e432e43378d4e1a6434b86910b92005400586e30ca21c2c3b483370bda321c39286c125122a2a19bc6a70dc6194438582470db21a6434885c9002a002c322833722ea1c5434b92de866f1b6437186a70ca21c2c19b871d0d321a4400a800b08865a2c8528c7118960d0c6d08c3688871a9c34c86910b92005400584428e3b091c35386990d22172400a800b0c8a1c5619d825f04c61c54221c449088605fc0c6899d0c121c9238ac7152d163d9c7d790b720ca171c02f8c7118da2d241f7470b802a002c694871c8dc7050c35386970b921bfc4ef46d98b9248aa353c61b0c3a0a441c183850ff519fe2e68c468c5f171401782b7040e074a307c0c1174d15962dd820b0aca36622f8c01d00f1175602f91b90f6e22dca8f8085069a3c0a2d6c1630232045c558459d9cba086a1a9c35306be0d64595435395520d4c555457b87fe10c420145798d763d222aac01d08ed15462df83ee8a633d3462d452f80f209ba049c0930795149e02081fd068904a65c58a9117a6306460e812917dd1496b0583ba81bf037c6ea4349806653141a44519806600bc77344f589e613bc3b087690a4a20621b9c3730cb50ca61948b4b18f50dce2e484ed03b106a61b981a906d913b600a85d100ca173c2e48595061213b426f88de89db2d448298a2518924b7476c88ab059212ec5fd82b1037a3d2c94980f918cd137e2cc85951686546226dd22928c6504226cc0150016)))) (q (q (ReplayFast.packedGroup 6 0x242431b876e9303247c766497fa3360ffa4bbc01d08e903b608581b1086210d4076819692df17f496e496d8426050a4b2cd8b054922060528ba9110201843d140df94ce2bbc2298af8810b021406f40e9810a03a23d0c0850f4118660428618866b021419a4087810a021a275c08509d5230e04288c2865f02141974255810a09524b0c08514ed023e042808e81cf0214073495f810a29ba4aec0851e8900960428024844702141114447810a111a4acc0851b85255e042899c8c87021432144e5810a13920aec08502b902ee04280ba92a7021453c47f9810a1fe2388c0850e2125460428a2c8e170214385494f810a2c5a1b5c08506d505860428160929702148374949810a2ae24a2c0851dc9250e042901e80a302140284639810a18e249ec085147124ae0428d14924b02145cf491f810a39ba48dc0851c6d244e0428a2a920f021470e4903810a271247ec08511f91b1604286c490af02144ef462d810a18b2168c08505a121560428856903f021442a481d810a207a40cc08510391fd60428818847b021411e47f1810a1fd2360c0850d811fae04287ea8f7b02143de47ab810a471a3d3c0850f5515ae042856a8e5702143d34723810a1c8a38fc0850e3d1b5e04286d68d6302143584197810a065a36ad41d092258322f9c0790fe10ebe042827b10ad0cf600e9358838b02140e28eb8857f02144618244853746545878b0d16122c2c19e940284774b3411d8ad111f22b6411d833f259a48fc1809055211242a48588fa7214e171425786ab0daa23543f2862f1e2508ee48183010e1e4b3414d8301003a002c11d8cdd028508ee48185f311f22b6403781b9259a0c0437782bf0e563d4423791ab03f2078c11d9055215e42247d3802b05ea0ebcb0e4903a59a0a6c47c9663060200740058913120e17bc48d85b10c76240a48dc0850bde296c38f423b84764e6a489c5cb120f0c040ec45f3a59a0a6cb318301003a002c48385f306fe18c42e785b0920f0c04483928d0f7e1e2c32d4907a59a0a6c47c96630602007400585ef0b9216c450a8903a3564e6a47cc773018e0dd2237c08508dd23d63b48caa868718dc00e834291e73ad400a968a905f10ec22080b3007a0ff2058c085048608fc7c180b10dad0e361c6882f195923b60cc819b11cf007454a48d9803a4d647f748c186e61972450c085034a262a442ce9b17d1203e97983372435179629d85e48fff03dc4bf432d865a316a064c0c908b5194e00a86530ca21e2c19b87fd80163b323efc085038634623ebc90b0e4d1f1634d865a84ff021406c827e8e97116c0c7844a8dbb1a845514691810a264a343c0850b921c0437d8ea88c1702142e58337244257d4319871e8a9f038c46c45458ce250dc888439d9b361f6a1c2c5cd0bda0fd43114241810a09021c0c829118a209446886490d0e16dc3a5437f952e3792148c9651769096e042803b0c8508e62e085bb21f1030e05180c28403007453a4193842a4b74589418f8dba11ea0c0c02f03fa4022042cd4103262fdc14880851bee064c3488d10810b021474e8dbf032634440c084a9098e13446f38e030d560ac41ce41818cfe02162a281811b9e0e041c28dc91b3a54146ed80852716528c11f8dfd1a2218942df825b07020dfc5128d41069208e41ac8200810b0e141c095051bb6373c12381931a2200d40308e09027a02143dc87e31b9e28940c74545843a06046e7837f032628943058d411a22187c02f87e30f724e7c09e87c4831f187c6a04181870a06040c785451bfa153c6ce81931a22373c6a085c7144a00d45fb8fbf0fc61ee4494813d07020dfc1b745459b9e350451281930a8a34423eac5ef21fd0836106951a8f973dbc06090e080ab010402a92ad0f8d0d861b08a7a8f8f081447a47c587021d146e447b7803a0c0c4bc968a8f670cdcaa547a5802a2a6a029c0c1005a1ec43dd8053000e48423d0c2d91c391e4e9e587fc84ef19a413b46858d0a31ba3c0c01d08f51df65ba84bf0796003c008902087ab038c0c887e702ce25dc0598f4882d3010c1ea40df82ca037c46c409d80d605a412e809c8ef3025cb72809a8eeb0074a6640df81c2037ca4b476f866e26423b3c19311e5128e2e084a28b5b064c2d644ed8ca613b20dec19303790dae0be836a824b0494473476588be25823aac0471eb11d363b788f8830700740c140ad8ca602b2393c1f50b42070c2ca8f3103dd1c860d1801d1e4104060d081008e3b2bac53647158b7e2702385c1c515f9175e0c98ab08b4b16942eb436b831a0daa383c7c51e591a8e35283370d451b8e2a392bc8dbb19c422d42419186090236cc3090e1d1a9e13781b88cbf12ecb1645858b0a001c18d4657813e393a30cc03902c6190a308c03d098e4baa284c509170d17ee4bc86710cda0054b45806500f226da2faca651625159630c861086a30d4c5a78b3506a22ada0f2cfbd0b620794150454f8c6e097c68689fe8a6b007454d44f1856635da1f6c4f109de17d41f6452d8dba1854387451d8a3a1e1c3c18cb08a3b31743bf8c5e8a132a340408acc89eb4b7410a8b1081d352fc28785a72d7e12946ac80e8894f490c5bb44a380c2390c4a1862704b20d2429a8238890b55449568484894308349574473840e0d12237c7230285107626b8c7688130aa484343c9886230021c1c01d00c9) (ReplayFast.packedGroup 6 0x39f41f983f91d323b8468194c10b6e1e64454951b041635e220dc6591c0a158c2b086f10f8237441fc8e971daa33fc02183d310862104436884d2a463abc20d84a9095e12e46238ec716ea3b6a20dc3f92d66106c76347c187e60fdc73c46f18cb21bc41f98dd08e9b10c460a90252a1d1bc670286591bde17f42b0855d0de2397c3a684f910ea219cb59841b1d111d36702855d095212bc25c8e891d22039497c85991aae4ac412c96cb17751bc66f785610aba5a9a360c2591b31108e21192748cb30cd470285c31a3a158c2af855d0cb212ecb5d8ea70a1e23dc64883dd1951196620d833488e30dfc681441b8ac215741b9845d2caa2df465243738ac6157c2b08c8f19221244646436b866a38142e18d1d06d638142b1855f09765aec753850f086232421b5ce050b86347401a81830ac6157c6c9841b106e3b5c75388892d5e10c4767850f19210cd6702803519721e4c75e428f86fe33d20c1c1831a26381419a836b051e11c40c186c10de218d43a683730cb11d362b1855d08be11a464946f19c0a0a3c23885c31a3a3772360c9fb006a1e4c4f5428f942e17441b583350aba3e2c1f983f90d821d3431a828f0d021a6c57a89731d991b061fc83f30ba215842ae86f11d1a1b0427c8875107a345c1a18dac8de3158c2b086f129821e9e1e9804319fd1bc6421887b1bde15842ae86f08e9b15842ae8eaf1d0a3a9ca60884310f61bc627c86c189521db2238c36b066a158c2b08a1306e611c41fb8ce71cbe010c1e98841109a284c34c953524821a5e6d48d171cc511c61b5847109c301943874471866a40ea1b5c4710a460cd40c18e0510220dcc1b58dd10b865aec3618d2f09c234d434c8697106220f468b874c89c315842ae84f9285613821b5c3351c0a060c291847110220dcc3e287c10ffa215c3788e710f4e12a42578e6d0d8236cc1b580588f4f15842ae96871b52345c4a3884e8de322d41b985c30f4e34bc25d86f10ac61584425883d107e20c424f83d2902327ec509881113d522d672f8e8d1a4620462e184bb0d851f062918dd1066a1f141b987fd1c0a060c23884e50f4e34bc3e08d2a8ffb1a4caa247c19c0a12ec0c196b310da20dc34b47a78b861b0c25d8dee88e3148c23881831c0a349c73180351d4e1e4e25d841b8ac2157420d474daa6a343a378cd172d0e343a238ca170c6a0cd423883730cb2005434d87fc8d875a844248e408d2f392c66644b5ad6239b2211d20f2981106eabb8d92866b00740c183351c090f263f2888c866b01e40058d131a8617140198a17048e0f246f985231ba20cd4510959d1b960adc1588dc71b8202b406c80e30e9a1944349869b12c90cd650b87db0fc620f441c96a10776377425484b5066a37a21e4c3c90a4637421e4ca17143e12f44188bcd1c92219c15b82b12d66371c6e08de90f4e03bc96e41839c0a060c20d8263142e367c6a18dcb19b600bc46387db0f3220f468b8ddd07920dfc6eb41278f1a049a20dc65b0306381400a8a170d32367c6fc84230136024420d44238be6098c6a18dd11b9600dc46387db0f3220f468b8ddd079253046eb441b8abe15746548183002a026c20d8dcb2756555c19f441b802a3b7a0c1c03903050f8e01a927486ff158c2b0969686634a249df81b10f1a5a3c47e963a86331e4c471428d851a1c5c40842558dde5972120cabb182108fe39e84b90631059609881a502161eac4a9843906610246b4781670121058650e958f1765024604881652d1d0246048801d02c216041b4826e820f007400589e504560dfa048c01d02c216041b481a501f2041c0de83e31c0e08fc3ca92a5067e23a404890aa847f179c07b80f1020e05744f2801d02a206f41f18e0701f205842c08369034a4b5c175823f04aa09042d391a8847f1b0c55a8ead17122ed45df8bb9173a2e5c7478c88820f058408b842301ee03c407c801d02c216041b481a500164bd43c68a0f2a72516c03785e72bc257f40b281672b0a106c6e68ad92d360cfc34b8107022e2de411f81431dd63d4c4a2469782ce059409e815d13ca09047ad905f20f23d8484f90af1f4e2e5c51e89288cab4b7414d455191ae09a22a6c7910d3d08fe00e800b083608fc5bc44ef8caa196a095c1a502560534168416182c25a3a1bfca41032d05862a6854909de01bc378838702c2301c1848c690bce22d40d2854911ee03c407b816702a2045c3e0815d13ca241c3fd8e4682c331a4b1d85e700de1e3448488b5034a15342a488f70de20e1c09e801d00162b7408d80f702ca059c1e281070d2e301c520816108ea01741bf8551095a44022a8d151228215447ba49098a9a31dc378854d003a2a740cf8c7d00de179c61c8c2929022ffa45ac6f1070e153407880f702ca059c0a883c5121222d408b815d13ca069403785e70612301c48387fb208922d637883870a9a069409e801d00162b7408d8fd7190a041c02e878d00de58ec34b8c0708ea450c7bb837f22aa154645a8550921305442a681a5003a002c48d89490b2a167ca9c8ce88de3312c18386f08f83069400e800b022e03c407b815102ba02cc16883ea8de3059c3e044ef89de042c00e800b034a057407880f702a20124059894f07da1684b5b44ef821613bc27986f125750dfe8008c6106fe1c3c48a844a8d2f063400e800b02221a5c0fb9615261a)) (q (ReplayFast.packedGroup 6 0x60e19a8d13003a285c1ce91bb0076060c702820d079206ec7708ed51aea12bcb5988710fca18bc90c8e331cb2058c04b811702321fc20ddc39d142e46ec10683c91c0a1aac0c185630abe15842db83c508263b5c6b58e8d0376010c2ee953f074a12cc3138ecf12823a9a209c47d095e1bc21e2c39d142e060c70283f3143254541e284a92d6621a443b85ff1d4e3b3c4578ed687933814355839d142e060c67f8cf71a0612bc20996b319d6219c1f988cd2a2a35ec67c420d942e0e748dd820d0f32106c25a83f30792116467f43c9873a285c1068799083612d4263803b079616649598d8907e646ec0c18e0506fe3a6474b80e50ac21574a608e8d1aae33141e4441b942e0e748dd81831c0a158467a8ec91d8e528474483f3143254541e28ea31d8212a4457420d8ac2157443a820d09fe3af2106c8751a1208321e4d2191b5639648d48dbd1c15083650b839d0076131c1e585b3096a0fcc45487db2376060c7028cf71dae3b546b58e8d243208346cc8e4d1c62091c2d6439d9c0a0e741e48a2f07920e74b5d8e048793149400e839d1c0a143c2e1803109f216bc20d849107920eec29f883b0fca18ba1e4c039030638142af855d249a24fc123813d02c6396c3a082b90a820f24ace441b873a143c292803109f200742d780390306381476e841b1d56493449f824702c6394c15c8e488a7f38142e183bb106e2224418883d0306157c2ae84910a7e3ac471a87411a2e396c6dd825d0b5916be0c18e051ade12446bc450f866a348470281831cfa0e7473988af1cc61cf400e855f0aba143c2a0813d127d143e70281831cfa0e7473988af1cc60cd46908525003a22343f2893f02c6143a292cce7073a3814b5d839d19f2060c6818e05092200dc668450f9c723542248c5c3092113e670285c3066a060c69b8d3309231494b5743dd80da01ac34b439d9ba20f741ce8cf70062381465c827d1d790e767028cdb09760e721eec33507ba34821cec5610aba0e7220dc40b10920ef21eec3351a5e0cd470285610aba12ec666839daaee392a1b5c5610aba0dac1b94347803a275219ac3351c0a060c4fb83dd141a281c4f5839d13da12e4b57888d1112222c3f288b911a62884735823f068e28244808a0a87bb0cd4702818313ee27ac2de83dd142600d425d83bb106e21ec25d85fe87bb0e744f6877d13e2281c2b1952310a61eec1ce89ed0066096420d94ba873b27ac25796b310d221dc2ff436b993a0f7464c43359c0a0dac24880352d5a37a4702836b073a124401a85bd077620dc44496af10f613e4702836b066a0e7424885bd0d8637742af850f18d513e62b0855d09f63b3a248c4911ba20cd425ac4c7078912466e884b5073a0dac19a8e0509223a8cb59886b110e5abca8a8eaa8923374419a85610aba286424883c509f2545c65244f9943213e4a1f8761069d13e619a856118d112466518a192a2d03b62b18561193203b464640d78ac6157406b8491196512d61ce8e0506d60cd425a8dd0897b157c2b0855d194a124465444b5aa2a158ca91884f11125ae220dc13d0c210e7619a8e050952106c1ce96bb078a39ca1cec4a906d60cd470284b5073a545407284bd1cc6543c3a68c950d7a4efa25ec5631aa2548c42987e50b7a0964b62439d895212ec07284bd006a0ecc2de856309f215d41ce91bf1d4e143cae587f4873b12a42b1873f0d9e39340b385571ad63054905839d1d4d13e625485630abe15746548c151d4e548c42987bb17d652ea25ec2591ad512d6a8a84b5006a12ecb568ebc8837381419a84b9097a12a41e28e7086d7060c76b818306d6340a209c5610aba2534a60436b83060cd41b58e7d0836104c74c84718ac615842ae96aa8837060c70284b92a2a3b72209c18306d639f450c8eb11a06060c1b58e7d066a01840c185630abe15842ae922b0b6617347708d79041613e443a887b107a22b420985890c050fbe26383c286d7060c01a8ed70f26381219ac1830836091c19a83ef1cfa00d41b58e991dae060c70284bb1b2620c43cc847087df060c1f983f91d323b846818cc71af10cd620d82471c0a158c2b0855d066a0fcc1fc8def0bd61bc41f784f910ea21e43cc883d110e5304a9196af0b5d0fbe2b185611d2e33fc02183d3108e210c42087e511122134a9196af07dd1bc62b185610cb2210c37887a71d2d1bc62b0855d298213e4b2c8e888cb315842ae89468bd712bc2f58e8919ea3b1c6638d648bd7158c25c86590bd63424a91884d10f119662b18ceb19fe33e4a60877d1082565c67845eb8ac615841f787db0f325a5c2d7ce850efa3a421f7c3ef1db61b046b743ef8efa3abc3608d5c866b38142b185610cb20fdc19a8e7119ce397c02183d31086210443d884d2a46398c2ff84a9095e12e460a8e6d1ce623dc95d85a70b3216bc2f543358cb20fdc70285bd0abe157401a833524ea347441b888907de3a3474284bb06e65abc22e8e910a1e32a21f7c03524ea20d445b88310f3238142de8d1d066a106c12385630ac20f4c1e8837f000e16246788cf707de23c425d813d19f20dcc22e96ec8cb338142de841b048e158c2af85610aba196473c8035066a0dac93a8d1d1d2e20c441a8eaf0f3222dc1e8858911e23b6cb30850f06e6117465446599c0a374401a836b24ea1e4cb648830883719640c18e050836) (q (ReplayFast.packedGroup 6 0x13d45968b5f06ba058c46d40518f16086c4958110809b013400a80290d321382026c0150ca600a434c809b00761c3c0d281170d2101263ae832880530cdc1574005980e342c61840039bde0014038818300060564014806d00d6007408c839d07ba35446738e2d1cc636a4429802f040e1fdc3f2809b048e4a0c0e7830b05522b44708402980e2056419e4003800a000c038801d001600a4024814d05a22972024c005003a01c49ac802980e2060c033806d00d2242c3d58fd91ac600a4a5b83dd1cda045470840298a42328a001c0030792060a002c0710306001435c84c9256601240d8804d00e200e40c184c9003a002c07283390051013603380690f550126038818309920394024804d02b24662024c0710306007400580e51b9a00e40018067016600a406b8049096e0d1c748404d80e2007401c804d00d2053404b404d8306132435c87ab256500260268019007205340ac894e800b03a401b800500e2060c0288ec7001212dc760801d1282182c75181731d9100262b0855d001101462b0855d095a0142074c5610aba35942568cd10062014627d855f0ac221d443d8867106e0d3424340058ac215740028cf5095a3344004d577175d00162dc85610aba00c4b608071030612b425b89ed010a3b02001c561000a000c0b2800919ea3b1c6b8820b1ac900260c186b909924acc1e6862a8007060c00180090d7201444fb833700b74c5408740518306002435c807101d20cdc028826300b6043e6728a970b9606ec2d840518b961ff4028871e81d3000c6ff4009800a37a2001c5fd001203a400184a9021e39c42388ce6821f12a407480050b7e043c1da88310f320a3c25e845d06e503a60048a13063e2842001c16502ee0014001831f19ea33dc07484b706d50c7e2df8e7b06fd05de2fe810e81d301c467a8cf901d233c20b7c02f03fa3efa087c07100f6043c3ad856302de05dc3a9855d18da3194231846518de2a6c948868c8007158c2b085bf0816000c41e83d310624a120b9c40b109236e20b2cdd10013060c2e9800500e2466c25484c502ca3af2002c18325ea00240028e70801300140388183001212ac0b9833506624bd40428e72801315842ae8009197a21a20b9c869107e00140c192f5078900262b1855f0ac2122424380090b160f6432c8842800b158c2af8561063e12b41a78489090e00140b9434f8ac61584434886d107e20dc1e883d30b06127a18fc07103060c7c25889eb010a3b3a198c0710306282c2a78a0c863f0cc44188799063d0cc62af8561066212242438005069b161c1dd433190d220fc18fc37f19ed05ce004858712ea0f4a0b2c47119e903b600e8a6880e303b42ae831f00e20e943478c43066232740c186c90eb205cc0b78753195e0d340c181650d720cc495980e501da158c2ae8c9314460c7c098834e874b060c0b286b906624acc07280ed0ac615746498a23063e144c2ac834f920603dc059416580e203b418f855d066232741a785631926219450b95290ab21ca40b2434fa6da157462181830d921d640b9816f0ea62cc4657834d869a2bda198c31f01da01c40c185610aba133c264851f0a421da40c2941d19490c7e2af855d01da32a208ad1c1066903b62b1855f01da3244076809100e2060c3ac856302e605bc3a9811515de323464b8ad31811045626784c92e121b8a076c0710306045418f84cf099203b218fc115142e11740388091063e1bb4198431f83061b243ac817302de1d4c2b08d631932217c653936d1882505208ac1831b9a5a6c65140ed8a3e04543af80ec80e30c7c038968e8673024491d431f8ac615746498a1708620e941d98183063e373420a855d144621940c193bf0ee2172c2bd8c6c863f285c218951710c904561a78761083503b63718ca280e3285c0c184cf2cd204542198431063e117423180ed082601c2076c183142e15d43f580ed1d1a108c7618ed481db0e9450b818301da12b45f18e890a2a108c38f8ec680e3060c50b811508660c7c2ba87eb2cd2133c0388ec307a90c7e2b0855d194a285c08a8431030659a4a8b411580e2060c2679669063e545c08a431f942e0454b5e831f078215dc2ba83392d7e572c275433983060c7c8ed96bd06721b243ac856302e605bc3a98549191a2bbc61e8c97069b0d34a0a43d59a260e9401a8ec91c4e3b5c7708335095a4c0410641158ac615846474071942e060c2b0855d038e3f6435d8ad1096a01c4b3483d5001e045422c843108ba510c6524459883e165c8064115830659a42b18561022a47d463a4115830659a42af85610aba10d4218944318fe320428b8577121501c650b81831fb22b442af856108fa01c4a31811508b231fa038c1831fb22b4425a807088fb060c50b8fd915a212d4248800f0d76123c95986f909e611f41e084f383063f6435d8a1715a212d424795ef2565123e2af85610aba518c08a843108ba123a25ac1830ac6157c2b0855d099e1324a3191f5198632d422e8c7e89232b440378190891f510c66141158ac6157c2b091f5196901c608a800f00e215e40c841158d763f6495986f9022a123c21884f2891f116c23ec41f0f1a18e222cc4312885108e68983a5006a108a20dc75f0da9104e2e794b487934bd472f43c586fe339a1d2cdd1073b4bd40c143358d66036c247420d8b720eea0ddc6330e3d) (ReplayFast.packedGroup 6 0x203492f945102ea063a0f4c77315c22abc17f96630412052457c809b0ada1dcc570815915e600745338455126e4bdc51b88ef09ee14a45748af10a5a2bec1678095158e07a48d584a681bf052457c8aef0cce026c53384550342040c37382f1111e16a406f8827040a4f2a104c09b0ada00740a4847714ce2be4557877315c2115417f90908293052470f83070291063e2278ac6829305245778ae902ab19c43b2845f0f650526570814902aa1f3456b82ed159d05560a48ae90f9a2b5c570809b25ee209c406861d0f1624dc184965d2dc2087c579945103ae2a9a0a4c01514ce026c2288ae10ada2abc57481550c362bcc0a492f711de209c4068acf1232063c1808ad704e251420c7c5290e1e358c16783e90411052617582f12cba1bbc56b409b81362bda06fca6715f21e1c57780df1361026e168809b059a05245798af90f0e0074533819f031e2abcb1d844d0cce179c56b82f12c2216a44d88827040a3b4217fc2f3159d0b463b98ae0831f063c166c58115d1063e0c78afa85070c24b1d801d08ea0eac3108db525ae4bd451483fe831f4dfc560828326fe2b8457c87871fa22b5c184818f15e61b9c00e8a67033e0decb4785290f1a0e3c411882511a20b340b987470cd2199c3648ac715de1b6438680b90c2e1ba40f042cd803a299c9bf8ae1033e2be43c3838f10522314415885b2c761134b478529126a24e43ab87170e361c6434683811102026e04d8aee85072be400e8a6726fe2b840cf963b089a5a3c2948abf15f6192c14183570eae3f4a141c64b093509c60eb92dc831f0e1c5748155a5822b8437681490a86186cb2e92f506120c0477192dd155d052600e8a6715f218ac1e68159036258ec0a4844d158e026c33480a315de055421741899582592a0acc10b003a299c31583cd15ee056457783e715d1056622a819f0f0e02943338bb31faa359c42e882d2c961d0c57d41498c560f3400e8a6715f206c40a48aef1766055692c885d05d61cb20a4d68f0f1a5a6c315867d09c9026e3c695e115d102661f08ae8812f038caa0408580f209b2035c01d1a8901a6383818880130024002861d13c60c24004c00500d21e2c34f8ee9000a1e2c034869f0cda51b4513855300120054005806b299a0bfc96e8709185e026c5a8406b800a1e2c034869f0cda51b45138009002a002c3848c2f01361e2c0348005002a02440a44069812e0024002878b002a002c30486130d2a186c03587230dfe2294392895100d2116c4f382cd08964e740bf818d0c32099a034c06b002a01a4a2e81aa80d701a430d86950c26182404b80050f160054005864f00d6116c230839f299a04449a5892b045a2294af4406b802a002c03486130c121e2c32785a70d2a0024042811080d31a543098609012e00143c58015001601a40aa81110e4622943928159013201ac14141598932155c3ca40998132099a0aac01500d205542f3967282ab0554a2d94cc81330dbc2a8931880d3186c34a86130c1200243c580150016116c4f3809900d20ca437480851a51026600486950c36116c04b940113ce184c30480050f16005400581110e461bfc452939d0652099c225817f031a186204bc009002a025c0ac818f0c36116c4f38098831f0cbc0acc09700120054005866d0cde1a54752818f185e026e1ff85d312fd025e00a809a810b01a431c863d086a4afc37791d70e6d01a622591d52219019e3778736809b019c0264009802a00e4004845f010a533404b96ef00ce01a436b965c810b002422f83f70f1600140ac814d04e20b44b2e811701090cbe3c5834a810b0054973881c80130054004861d0d2a0d340d580090c1205640a689490c5a10e43d540098f16005400480050e12554c04281ab28b60522004c00b0dd60cbc00494cc869b1e2c088834d009e1da4495434b800a1a7a197c7690dda0cba121c34b04850d36309861d0f160444386885505090cd66258c71153631a45748c6b18ca0294582433186de07b41ba43298d621c944a1409b8122026a18fc71b039d095e8708faf048e095c4c385ad21490c3625d910a85af0b5c22141f3890207ca157cd5b1f710a9600a800b148d09c616896ee814309c40508a50851f045c0a1428d822e04b2001c00305190a2e0018682839f000c95341bb80064eea0c1c003290505e6001817882ef000c45341738006227a0b2cf5b02c6465209cc44d0db904ae0d288c3061904364c4810c822b03dc450410f821e08ec09c8b0f05da2c2a065c14d025e032a089c15b011d043e5c28b0905e208ec5c140f5828618840ec40e987da0faa026c11702321d9a002c337000a01444cb400580a201342e7878b002a002c38280e9048e01e413082632a9630b43e486b91802044c3b9866f002a002c002877681d301343c586fd1032263206bc4ad214d01b63d086c5103901460268015001601b402893d90be6353c492814280a301b434c8693009a207c2e7878b002a002c02886fd103216c432e891f04c2098c25487730602035c07a94cd0e4e019c9ac40d7848e4b74490812b00e30d448014051802a002c02886510edd014602686990d26173c00a828b0cba18cc028406d802a002c036865106121dba036c04d0d321a4c10d898d0c66244a026c78b002a194c014869301361a64145950d009a1c3cb1f9033054a0c243c5892b25ba))))) (q (q (q (ReplayFast.packedGroup 6 0x3bc86c86ab046e234c6bd423781de43647d790e10e7a3c6c24590910d56436c422886f01a20fd4862804311d6135c1d4907d090e0f4c81680e30a0e140c28284252a32005c2b390d081df3ebc86d80ef21ba08dc870823f21220d1c19490e309721cf436988d50fca18bc78d434b808611ca1a3c2b721c60ca626486b91d8508fe11b80ef1f5e1c1487182ff1e3600bc86e90e10e7a436c25c90b7175e20ec41b88350fca22fc45b8713047e10b4852907d1202419211bc5c9066e08dc19483ef065f03644b0432985fe0e0a11bc23705ff131c33f4237a12203bc86e8faf21b642dc25b91070dee21fc87140ef9f5e0d1c87180ef0b92563419b801d0652424415b8237065e091c17f432fa1c642447d782b7046e26141d3893a86530cdcac685c900ca5b7c85b8faf19363c6c2a5902c81df0d1c87184c301ca3ebc86d90e10696531c85b96df006e0ca478d8e4b10761f9438990a51b562ffc4c3816d01de195a194cfaf216e00dcb6f90e121c62ebc41d87e50e2642946d583fd1ece0cbc4c3832902da195c0fc926486970d1c87184c31f5e42441a690b7260e3c6c1fa834b28d10d361a390e31f5e424415b90db0976441c6d843479f5e182c97a90b700bb59a486890e10c4e37342818db9106220f4208805d00c20d1c7b3434b80864312197cfaf216e261c77d41bb8bb2176c0dd432984b22f3218dcf1b2a06431218bc7ed0e921c7217fc0050cb50b4625492bb0fa107864759301175d074e0848e8a831b0c240c68773003a002cb42817d0c8a0bac0e986c90b9e07845968b5b168a2d7cab588e10f662d64556869d148d07860c681d3066e4b7440387b3259a2dea0e9c029031b05f432d80d9015a48aa0c2c3092c4505f600e806502930da497a8b9a827f1c8439a8ae4820b3ee4158908481d7585496b40a1811e4d2a025c0eb009647842f79615021607e40508f111f4a425484e802f0b8a074c3f187af107221f4725908b020a0fd4a81908c820b1734a4d930707de423425484fd2125028617f81e123c217bcb0a818502fa0424111861d03f20414085818d0e021bec1d780a10d0e05246c1813e83c30c5c8f085ef2c2a06140be8109044607840c68773020a3d4444293510ffd07868f085ef2c2a06140be81090446063430b81e10b4e18742d140eba3c203ac07f82d1062f4784b6c818502fa042411181050c3a012c0c681c30b9607841d780a10b4e11fc50d895c85a30bfc8f096d9030a05f40848223021618740fc8317075e1a1c1188d63027f04fc168431781d6478407f42ff8c425b62075d1e12db206140be8109044604140c681c305420a7417f80eb2a6e103452542ff82120414037829c81d75b648f082ff0c421dcc0848105054216640c6817d01d648a41e1848d0fe6352217fc109020a0a740c2817d044606349a88109031a05f40758f5085a33e9484a908b0a16424a050c5cb075e1b6c05091d6857b067c052875126ad0a061fc80d0845711ec23a94610f1a4c2c3778418836b13546b140e9887203a2066c1f325b902ae28f8d4708ad022615b8408807716041b4822b002a4c7c23581b50ec21d8c20084030ab617446658c63137e167c2d5865b019a4d5401d808907e202ac472422b866e082600e8368825b4cfc10940c99186369a047c61d02860cdc33980150ee62b748f3930d26a217bcb0a822b023606949ac81430bde585408d81a51fdd0096339801500161e2c10f861d066e182430996670012023c012864f04121efc31f82690285009610f86090c3a19cc39180252ce20bec140863f0191009610f86090c26005400586730e461c9437f89230e0a023c25483372cce00243c5812d09b20cfc4748f6121623e9c01280331036087483c924b0e563302012c8e91ec242c47d3905f0066206c0129078825b087c00a800b0ce61bfc49183372cce00247f7821f0ce61c8c04783372cce186c00a945d019218fc98584608193087c3048613002a002c33987230e4a3e7c19b96670c361e2c38880c8811f087c19b96670012182430e8673002a002c15e8f9f0dfe1c8c49182d1050218fc12187731fde069409680b5011e09ba168c301057b087c309878b0ce6082437787bf140a1adc36f4209843e184c304861d0ce600540058281128a2554692822d0411087e3c580cf8ce64b9c15e80cf0ce60054005878b25ce087c38787eb18420b360bf8f8c843f033c339878b25ce005400584ed124a40cc184821e819f1e2c97382d11a9e1e2c95e82cd0ce6552c22680df08b602e49a880ce85a31e2c00a800b0b3e16542678ecc859b03e43c592e70ce60af614c859f0c6e3e5c14083090f164b9c3398299141e1c3a14cc0150016552c3c5876f09da2602138c3591341016e630805a8497017c2e3824b0635093e6c291cd2a35087e3c5869f050218dc6178ecc84131e2c309860908de0a0447a863f0485057e048845a82770dd40af813b002a4a4c18b413b8cb604ea0f8c6ad006e23fa0f4c2b91e7d063e0fc861b144e4b9c0f892dc82eb0a646394159837a093a0a4c2310e19037e00a80790c36154a04dc01500f24fa204cc09905d6052457c809b0ada00741848301060e2abc56b8acf15c2223c0ac882715e62034a2882bd031e037a04cc0990136052457c856d155e1dcc570815915e608240f48ad70dce0bc444788271046) (ReplayFast.packedGroup 6 0x1bf4382802b01b2206448f82990bf600ca015c3090e0a1dcc5fc81c6802300e402d82690056086c10985ef04563d4c4a2802b002200741438237011209641cf823e84b300e402d81f3045508fe5d8847b006508ae008802b0436084c2f7800d259a07da008c02b042600e402d8011001e07b414e82a303ba0962015c03900b609a4006802b0d5e27247849673047e00ac357800d139200e402d934b03e703dc5fc402b801a004401c803d046e016c01581f304de2c64115823f01ee0cc496641f384d21d8c3b58de51f862c6411582e104f607ca115c77313b900ae01c805b04d208dc006802b1e120444552402b8072016c1378269046e091c01e802b002200340508f7b0b220a8c115871f1d860c9439784a909922c64596850304fe0a32115c08916590286050811080b708dc160822b066e588c37582df00b6518216fc22b058208dc19b85110b920ec44e48b5d232e17f45ad82e505be03dc55642e588aa241216fc6450d12232444c8ddf16bd08ae14382c1046e016c630822b235202245fd422b850e016c3779461003a1724143821317e651c402d800d04560b66881803285831abc10d8b51046f03dc07d8236856b18ec31f87228567120c1588bc28557426c788908b211e189c40a41c58db60712146cfa91f7216fc1dc8d5b10623e8c6278fb0846f17c401c8279007a004c008800f001a09a411b8117023200743b988d901fe0c9419186d713fa20bc39142378ee600f412382370ab200e413e8279002600345fc833107ae4b340f781f7043616842b2427d8426272429e8d5481ff09a413e836e811303fc04482ab1f7509fe6ad8444846f58ec01c826904f2003c22e846b036208dc7e8937f11b22fe413f8323022e088a11bc03908ba06c42358279046e045c3b9827f807209a4007800d11b209f65fc832313d2065a11bc1b1007209a401e800f001a0e7c96b88d9021208dc4e48b19165e2d1c1768b3884f30074297426385b209e40cb42598b4e1bca12bc7691ad21fe4172423f8f1e0e6492787bf06421fe211bc11b0286042411481ee846b48ec07188a31a76046a0e3c301121906ee19d86a6830b11043f586de8303358470a8ef5005a3d3a0becea50cea19e46174133833e04ca09cc01d027105b622691032e0a5a2a064cb8101f6296407980c882671e0c1fd90e4813f45647ed82591ef10276b548b01092a346a02ecb2d168a2cdc4c78b40807f04cc4cd4033813a00fcac690dd0c8a027c60d805d1f5e437c2dd8de125ea438c0be81810066027401f92f5013e29543878263016300742d64033813a00fc0b6907d25ea438cac690dd0c8a027c60d805d1f5e437c2dd8de102fa3ebc7b38033013a00fc97a90e3013e306c86f8a351136365c8488a55048e24ec31b831d016105f63f087dd117e1e6c8e186050c061cec39981ba82db027404f805d1f5e437c0c285bb0562071a01fc09f00ba3ebc86f85bb02fa438c01f907d02da071ea4788d50fca06067008f1a807f3c6c04f90df02fa438c02e90e1013a00fc26690dd098e43643558d7b119e1e6c46a87e51f5e1c3c90c8d990f8e42944e38097205900fe7d7809f02fa1c3c0e390df013a00f460d85bb0322007412b8f1b198e06041a290c5205a00fc14689a682fb4bd404ec09f183601747d790b7179a091c04e93c9138e261c66990a4813b02740c6805d1f5e42dc04f8c1b179a091c0ec409d80ba42dc7d7809f183636c45d7883b0fca00dc86f809d02fa424451a82a921c6353483e417d9f5e027c86f8c1b216e01745d788330f3600dc5e68247013a24bc8168db110761ec486d8f1b0806540c862817d21c605b448b80e32a321a04160417d898209fc0128d4a813b42dc02e8faf179a4f244e38987214a00e404e405d9f5e436c0be90b72dbe12dc25690dd21b201740be96df21b642dc25690d9096e130486e4185a5ea438a0becf1b013e437c7d790db041605f487184b9095e437486c877d21a256347d7809f21be16ec13e86111ece261c09e834882fb12a4077c03d2c01027e86d80ef21b2027c25684ab056642da04fc0ef21b23ebc04f909102fa438c355823682fb3ebc0be90dd013e42440c28235216e40bc78d423582fa437426785cb013e42447d7958d23360f0c1fa90e1130e431478d85c10695061615b82a921c641f42e584cf2019027e382809f056a42dc11f8f1b1f5e05b452a854b205a084416a809709be08d41d8409f856a08fc0be90dd01de0ff404f8f5705be4994267816c813f42dc7d78baf10761f942e38f1b205a027c020816f1b4a02f40c242df9eae17dc94a9265153210f44a5816c856b05f4159d4c721b908fe0be90dd01de436486d823f0b9a13341e183f5218a545c2c6423f81de436438290e30d563c6cb1790b6830b019412b417d830a1c140c285cb1f5e05f485b803721223c6c883902f175e2f3415482b30a9620ec83e90a5205a1ec40e380e30d763f64568952505be0c6c19096290e02111a0c2cfaf01de436487186ab030a424411bc23f1e35061687180ef21b2436c0be90b71e36392c41b88bf0d5606146bd90e0830b0cdc197417d81de43647d790db046e0cdc15a90e30d563c6c017823f212205f4816809f0082061486288b1075106162f683f5030908fe2e282b7292618ba0bec5cd02fa326a11bc03d046e21448714237a1c2)) (q (ReplayFast.packedGroup 6 0x45c02486d100ba08b407c8091034a00740098197022604c407f816d0e9631b46258c6718d62d442958f3c80270014037822d01e203dc0d2818713ca241c42c92cc800b017407880f7012200740058073000a021c0098111022608fc0c640138092004c034408780260124034822d01ee01cc02480f92c9e03644dc400580e6024400e800500ef11ec16c40058026012403480130092001413240738026012400e807900d3099c0b182688027012407880f70122069400e8069020e05340a782790f6a5004009406980ba01bc07c80f7034a01a40a7807300ee0f2c28d8597057e045c387407780ba01a40a792f500e701bc024824701f202440d28073141e0afc08b827c80e701bca82822d01f2024400e800b00e616842cc892d05d2119c778407380de541407880f90122069400e800b0fce01cc52184a50216230c0e840738a421f441749081181501a6037950500ba012407c8073011633bc0e885970b4e4aec049806880e70694024805d04de0196130863702d501760378049045a03c407b81a5003a05440b3806500f201cc03b8637020e0afc08b81091392503402e4077809203e40b380f1294e0992039c01d034a08b407b8151009203e40b380f1294e002c3628a5d04ca01b608388c30212241a032c04901e203e4a539384809b2a8c0194049845a0a3c024804d15ba2012026c04d0ee60db2026c22d051e069407880f7009a065c4f2823d00920194a35833f21120594087404d8092053ca358131029e0544024822d01f2024419f804d021e062c892404d8262053c0a6815100920194116828f01e203e407b80911d5a04ac2d38a0f1d422d4c04f404980ca08b414780f101ee0694024815102ce05744f2830700de08ec11e833f281a241c4b4829a80930c1c032822d051e03c407c80f701220694046819713ca01240b2806f04790126024804d01e203dc116828f034a024407c808d032e2794032806f04760db419f890712d20932026c01d001603c407b822d051e069404880f9011a065c05989e500ca54e43818a0f127a1c14037823b12b204ac3f392dd06da0a6a024c0f101ee08b414781a5012203e4046819713ca01940249539141e01bc11d8705048625641b695850ca9012607880f7045a0a3c0d2809101f202340cb89e500ca012402681652afa04aa026c0f101ee08b414781a5012203e4046819700ca0074063800b016627941268fcb00e601340368077179e2f1c043962d09ee2f22046c14f019604ba024c22d1b1a0bac032828f01e203e407b8091034a00740058197016601240468033150a1d740b2870b07f9023630d801d001603c407b822d051e06940cb80b302bd0126005819701661a84046816511861c2c09283ff00910236226808d1749019646080f90eda0192094d2dd0bc501960d4809101f208b40ac806502ce03c407b828f034a053c0cb89e5003a002c05982590b3e18d42cb892d141e169c19d82d104d60d943f38089025109ae0ac80c700c906a604880f9045a0564032816701e203dc14781a5029e065c00e800b0166096403781a884b300740c6876d05c50566116828f01e203dc31b812a80cb09640ac80f901ee007496c8065175504be0a8812f02620cfc0c590aa84b306941cb8159045a043c844806f067d0566116828f003a0562116c3090459094622d88f3006509161ff957d083d08b6116821a822b4cfc0858114847f02cc22d411581e203dc00e800b009e59fc0598114845b18841164237801602cc009422d845a1874048801d05b108b630e80910f0108ae1848db4806f00c401b8eee83d307a488441e1895a0782061c4550185079630e854481cf061c07341c38386079210fcc0308f507ce2dc860082f709442ea40e782f6039a0a5c75f0d4500860108ddf02e2052c44941c78d921dfc2fe828b0dc21c22014c02900c9064e01d956482830504140820282930ccc6f5414184060074028861b07ea00ccb1d8aa315ba4bd47a8844880a30344118870e8053148c0148209002a01e4340845f0d360fcc14085d100a2087c1a189b70c4a18cc40c8f970dc21bb40ec82eb0dfa09ac18480150e6e4b740c9896312ce2db45978b61164e2ce453a8b650dea1b2c366866b0206164c2ef83188053071c05e8033028207cc0148149220645d42774149838e02f40a441f38282071c05e800b0ba21c0c37e8705045607ca0a0c1c7017a002c2e8814103e61e2c19b96e304571a9461688190cde36dc03c835a83e7071c05e81f306d24d220f9c1c7017a002c01985d124421b6c262859f0c6218d41b48317060505060f981410cb607ce19b870e838f071c32d8141828217c448841418066174403c9103060657d46658140838f00540e380790f49071e2e8865d0c621eca07fc9572a5e09b202dcc5b0afe3162015cf15179a3bba009c47905b100460158011007a004c32980d8802700ac01e8039002609a402d822d01fe0be43c781f281ff016c012803904d208a4008826f046e003407b8bf908da0bec00e83932ce6500423a945505b1016e008803904de09a411b800f001a522c07b805b056a1c8c12283ad12fa007408b81190dae03fc21d867100665894881405b81ee004411b800d00b60bec182890c80b700e4008826f046e0dbc4be811906020c2448388de8057004407d80f7046e00f401c800d0e06) (q (ReplayFast.packedGroup 6 0x20c5cc8e9f0a3502d6b4780b3803a2a8a055c085007a0c24070968f003a002c11880b301564c1c1c280f308f6346c09d40ab810a038411880e700fe001418483072d1e0074b1f80e9015602d2074c02904de06ec4748c350499039e0428307000a038411880d12c7e01fc7f583092d1e02d65a8890f19f902ce2f48ea4810b080c028800501060384b478add07ea0fe42e6801d001601fc4af84d100663bcc5514083807a00140c8808301c21344263870f0b9a134c04184d11ea21c3c070968f003a002c1fc83f51d3e0132041c0e3000a00f4070968f003a002c18091a909b603f414e85a70252020c23b83f9016605f436b821f026a1082041c03d01c6001407e80ef02520c04070968f003a002c041812b006607245514083822e007400286432352169c071829d0052020c46180e713121b5c05a80e92881020e0429015010504a607183012352166401e800501fa48a4ae980e109a503be0708301000a136cb4782ce81c30074005813701de04a4070878b0052531c34f41298e06132c2e987eb141e54e42d840e1826e531cb1f8129003a002c01e80050232045c266951525f201fc07e923b07e6165c00f80e1029a1174122849c829b11dc4a989a8825300cca8a963b298e04dc1848301003a10043e98129026e5454a638401007a133400280fd01c201fcb1d81190f7a10fc4d440efa98e03bc7524145926209a41178ed282770c0c0194137a98e1c3c077c4cb01dd00d601a8292826300a40a14055840a0152053cbd718ca312c6348c7118d6029c582412f800a0f3a095c6d7060256f2089c0111311043e0518e66821700a4137808c81d300a40f640df803a002a06cc179100209da041c9270065017600e805c800f001c04140d7833e066c53540c3840e13c205ec6ef255102b60d0838a8137042c1f340818e9e1d5c346407f800a1842014c07f0102036405680292455020632d807f81d200a600e80288047008c184811280470204089802322620e7c65081490ab2026464e807f193e00745509279013622445ed881705ee4e3c6158c3f2bc6302a04dc669212e49e4ab780a311220504733925f217a0c4c13b407f817a008e0408c6700462f6c03f80df193d01fe62a904b021e20ac44c812b193a00745509279000a0522011cc5500460074550819f0226020463385f100fe327cb088829118a19a43c3809b0d1a113406b409b803a2a84089808118ce17c4011807f193e19a462a819f2c22208c92f93db11c501fe12381f90d0218740a090992136422c82481f28047319c0898c550102412c087882b104620a43e1925f118a01fc04d802308be075c9848c8c80ff31540958c9d0f12007455080a3193e38840028669018609dc44194870d1a026403f85b5090904ae63381130b0206c4b12845d0505043e00e8aa1033e319c9989337193a160464f4081803a02042268c670226043c64f861d025600a4350412b822602042268c6702821ad2087c01d0102113434080d7ac76388205ed36f022502060408c55035e512c0894081821e0e1c5da80bd0102327c0958099052248740cf8c670b0232743c480d7266104ae116811281032ed408a8787033e0202089cb6318ce04ac089877318aa0074550963b0bce113461582f1006611a422e900f193d04ae6338b63003a1dcc5508c55033e044c3c685812bc258ec2f38c9f191a1134615866705e258442d48827040a25bc40687d328a218ac64c41138ee6315400e8aa118ce2d8c64e8ca10226075c0958155004a32345ed80a50cd6412c4b5412b803a2a8464f8125ad22045600280988227327400e8aa125ba25bcb31861b1856327c71091cf006634e45ed410f803a2a82083c0e90d420054005845b01d21534336866f1b0103a61848b510ee6001419b8107089a1a6c074810f003a30c4328869309da002c96e8c3520a61f7cb7e836f06421da414281b3245a0dc4b2d8334821f4af459d40e9800a1dcc09d40e5a4761ef407e80e501d1041e0c68979000a1dcc09d80050ab2133c32940ff931247dc52684c3026d03de07882cd26a103c633b8f510cf630ba010c53b004102060408e1906aa035e3f4882b02e21f3c0a240cb8dd21b1a063c0050321027e30e921503c9024e00a800b0dfe248a046c3370c362eac4749195048e02346bf86731f3e00540de408d856a4652045c039288d021e0fc8bcc80f310a44104073a152035c84f406f93c21392036c8e327be09d2034c01d0232045c2eb406592b654ba02ec005035501260c283f080270a1c0a140058092361c024801d000a01e40364005834a03dc078822d00de0014009805d0092024400e811500d201b4328807300ca097c08389710262218ca06817502da116c1539107165d01ce02481a501ee03c4116806f000a004c039818713ca29242d2890680d303c407b8091003a08dc034806d8026012400286d1045a03c407b81a504d209bc0a7806d065501a607b80130092069400e800b00d23ca4002804900e71b44132822d034a053c36287d680d3012400286d100ba08b407c81a500ca09940a7890b1819019612f80648027012407c80f7003a004c03480792c9e0362034c049000a1b4407880f7003a01cc00580b30eaa01a2009c005045a03c407c80f70026021c5248595188e0f92043c01d009201e43688073822609ba009c005022a) (ReplayFast.packedGroup 6 0x2c540ba8b0f16122b0c15e4067822224cc0334083810600240058f5a8107091c012864080130174004808182221e2c499880f00ce184c95480bd0dde1c3435d808280df09c404c406d86ea06e47894059826a55ec098403b800a00ea025c0590096045c0d885e72c765a3c070830912ee01b408e8197016e02e40af81ef00462d4402892dc80db024404c804b060e23b402b968f0a520164175851d1582532c1c840598096045c3c88b2300da016403796c680db012c18485e7012202643b988ed00ae0bac6348c2718620e24413880d28a200943fd404b8096006e3c881b10122006cb1d404bac7625dc22681b10122046caf6809900da17f45fd8c6f184e31c429a835f03320e7c02b83a105da2f5c025940080db01b4215968e80db02440d88add0f7a00440ec40579896008601085810a3a317c62e8091013223b402b8c5711ce1e342f395e1184a314c1bd81030dce0294333806d0dc63164091831e80db00840d4802280af008402b968f09865a6a02bc021004602440d8878d2d1e58ec315969b035223f42ab402180ae2d1c010818d1895015e0108c4b27d603ba010c8e718b6312c0b580ed189602b402b80050041015e310818e8043312c04d8c5718b6239c0b58c5d0f0a06840108573112a203402b8bd501020c045fa8c25020601b2040c09900ae2f5405691d5080a316c4738c4b02d631743c281a1004215cc44b88c5112649744fa89f90282050c0c785fd0c2a1834a6e86890102198c332850d18b2105409b8c5f065a1aa40138649028e30cc0608225045241ca056cc4b0136315c02b8bd50cfa316c473816b18ba1e140d080210ae6225443983cd07be138c612823b0602016e377810c8043312c4738c5b02d603b4625805717aa316c62e878511ce05ac0d080b90136315c27b802317ea016c6128103023e15c444a880d00da00842cd822a80b7312c02b8bd518b631743c288e702d6598c96680f903ce038c560809901f6053402d841701fd01b65a386e705de0b4a010cba111ce316c625816b045a02640108c5e80c7018c0db80a300d9015e62e866911ce028c62d878502fe06844fa89f9024200141968571015a55bc4ec8891276e49242da925f102e49fc47185df0082015a090cc5d11ce316c087811f800a0cb2036c121023e01b202bc62900be00b402b94db0f521eb48e587d902f60654113416b96de05540b541a989521e34b4785812bc20a0c2f380e1168e0ce40d4967300a30144303865f178506a6b1d85e703520ce40d741a98c564b0483881a8835f03843c695e107fe3bacb77832683571174b1d41a987ee4b720d3c70512d904e63af813880d3001403441a580161a7a0b8c00b2a8d05760058a2682a3081475f40038dca000a09fc44d0f6d04e63b58256825b12b420e4127833e04e2076c555006503661be82c5058e036201dc15d0e4203b409f401d833e06940b88029011200ec0d38029034a049c00594610dd6588c09682130b92054431a86e9142a1bbc3c68f5112aa29c420c8047089600744bb8032834f0694014870e834b002c0cf900103621e34267857c82e305c407182a10d7e574c0149461033d05c601495ed033d051e0a381710159067e0cd819e803f005c00f81c2833f002c03b419b801608220c8d6e5022500fe7b9803e831f01341ff4019853a0a7c00c9532831b1e2c005818f06020952086c0111506007c08640ed833e03b206fcbcd01bd062eaa78858830f0abc86040df9e2a149c814409d81be027200ec01d17f9035e00e80d6830b00743bc40f181be03c20bfc01d0a6103fe06f80fe82fb037c58340f781be03da0bcc01d0a1105de00e8ede827f007409f4175803a17d20b6c01d06c105ae00e8f4c8177007405d4167803a24fa0b2c01d139d058e06f8f7c82bf037c0e4415d803a1cd20acc0df185d054606f8cd4829f037c575414d81be29620a5c01d1525052600e8a608277007453e413781be16c209ac01d151104c600e8a9e825700745474129803a298a050d08b1f52081c78a401b801626f4012800b144e1874088895901424aa4377801a813b0f6c04e40f380161532077c00b28ed01ce0399002817b02f43ea40c187464ad41f14007805e0304003836680cf1e2c0059553251a4b9c03340e98c3a15ac12840cd8016551c06640e78ee6312c18080e7006603a42318c6c81d3042496b825081cf15b41c380051675029e053809881970a545eb40b5801651b203bc01d00ed02ae00586a0810b002c32d4083854a1a8a03ac01d089a58ec8814015814605dc0e788030586238a005c0750052194400a800b0edd01d60988029066e086a032c76b0295014638289c8809b012408c805125ea012408c80e10e1e0fd41fc801d2d1e05fc7a8844900990126070968f003a002c04192cd010a00f4002811700fe02ac05a804907e6096c97a963f1d4a032c2aa80e701e60efc0e4821f0dae01d452c89d100ca07ac522406580520c1c184806501d209a429940e7800a00a4b478149034e39a2024c0b50156021403f969b000a00f420080e70ba6134438187bd247654e402440e7810a0c2404192cd016a02ac20087d300fe001418380e12d1e0074b1f803301ce3fac1678f051a89039e6a28f011e0a1e7cb1340b5815603841fc80e7016a00ca073c5cd003a002c042870501560fd41fc807f007a)))) (q (q (ReplayFast.packedGroup 6 0x140128117023200c401580e500222eaa015c0050e0a00ac008830703720c2411d83750fa63642015c005004a046438287bd01fa27f405d81190dfa54e43bd40258056132426884a900621c140148043008e100c00380330a6a418c012808709d1011e2688043030200ac2fc804f100e1c140148fed0992133c2548031000e01540fc9295242a3b6421b804680ab335c67d8e5500b23ec47d48fa3041a036c41884dd10ce3eb402a949880b32f347df87db10ce42e483d84a3293242d402ac4d511f5011e08c80c880871c1426884a90062010c0148fed25ba037a021d2dd157900ae382802909a23fb425480310302001c01e83bd106220ec3cc87e500563d947d58f170d82432a015c4d103f61c140148fed099212a4015803f19f6439c0218fb6805713440fd84c909521c147778f1d0056010e0f092dd100e0b2201fccbb1b0a3ec201ed0bf1f523c5465d90b28063001437e8117023200c201acd5b1ec500c601482471eb623a44618a31072a0dd2017c0090d09009600486851f6d008e474826f000a2afc1af8bbe80373dc47b082b91e9500661f18835116e20ec3dd8831239616f468280352a3e52ac78180bf27e9005e16a80188027002403b400f80121552005c1e911b60ab484340079e4a003c003821b21363ee411c802f21f2121425081d9206a433402787d3242a3ba402d4007802e3dbc0078fb9047200bc9bb90f90016004c6cc8cc703fe40c43ed87e3219a40d42c4883d0f72001c0198a1907e6435cb3f806127ed004e877800f21f2006c87e800b007a005c7b78fb904724ddc4748f5b00fe43a412790cd004628641f990d72a2a43d42828013210a025c063803f042a2d62011c01b21fa005c4748f5b001e43e47b787cb00aa009481a401ba5ea002e00b800f1f7200bc9bb90c1030e36e412388e91eb620ec3d89503219a002c81a801b0646008c018859d242900c6191811904c5008e52b86d680373ee4017800f218236e441d87b126ee540c866800b206a013c2fc8017030e3d6c474824706da443c73f82db146607d2005c00f26ee002c87c4017801e4ddc00b8187048e008c0ec401780ba0502007c0312136006c00b90c11f72081c0618d77001e061c85782a9056e4334123908521fa069c7ec86bb0b9659fc16e8139029e1c7a018c01b0e0a43f4018824700463dbc0218105000a05e2021c02311d23d6c123901d06da0bec20340318012005c8608fb91b7220ec3f2870502a643f400d861f2b3a05bc0fc8105206a137c64d401b802e006c1fb90cd001e00c484d805d002e430400d90ef07ee4334007803121363ee40fe90351b7220ec3f2870521fa12ec7b78a21215e010c7ad809703e24212021c0172182006c1fb90cd001e00c484d8fb91b7220ec3f2870521fa288485781fd206a5674082850705aa011cade86d68063081c7dc401b802e3ee400d909b040e061c12380f48037017400d4023800a00e412380b1288e465200dc017218200c400d84a9076e20ec3f280331ede1f2c011909b0e0a3ee487e824b0c1e28848359035215e009604b81050255008e7b78017218200c400d84a9076e20ec3f280331f7218bc12590fd038a41aa00dc033002e43bc1fe8009002e430401184ad097643a487e87051ac60f6c27392d70165005e2e680d125f20fe487a968507f20fd42e682ff001243bc019856f219a00f487484ab09ae005c059809d1949005e0048cbf2d523c1a009c4b31b7a036c26e87da801f430402183790b8e3ee2005c0411fbe0de486040098f160024009893300b206345894009801e004c0c980b502e21ac433880cf003624cc02c82eb0012002c7ad821d2b72005c06687730f39004e00780b502e21ac4338801b020e004a007c61b002617341e3800f12660164005800905020194012846f2b72085a009c0590036004c046877309b2004c30d808100361c1403380230ee6184c012815d0f161dac3388695054a03a4b428493268a151c0534013804a05743c58933015602d40d28709089a004c33086710cda05640c983ff079a485496e820116c22da429e8b6d03423cca009c0ab089a004c4998b5101ce4b745bd8c730159020602c800900163da45d54067801601640048bab061a27ca02cc24700360bac009800900161a043b9805704de016419d8f251e323b9c777862700c214642e081d50c9a070445e88b3117623b441e88390712103cb49882b084a029434587c3018a0ef422684271e2a02ac78b83f5027d016608a801b05d60024005826f06761dcc02b88ed0712208c92f813d04d208745fc806700b2055429a406780360bac19d805711da0e24411925f027a24cc033808116a200240658bd710c2028c1398b3b03fa2dfa040c01b05d60cec02b88ed0712208c92f813d002600240aa85810152179429d81271c461c1424b8559097e163a033cbe103b631c40aa8c968037006c30d80668037020400981111266006c128809318e5004e04d808300260554499808f016e027c04992a8816f020c088409b8106019a049c44d01cd020e009867101061e2c0d240838026055433880830012002c04980252a0a09a45d54013a3b6026c004800b04d2004a056c0f304a1026e00287730016476c004826901360dd4085409b8ee624cc00591db001209a404184050d0202ac226878b047606945bd92dd02da) (ReplayFast.packedGroup 6 0x54004803500d200ea01ac05d00b1007e00d80210052005400680090422007c0348023006a48a403c803c806b0bf4010401f8052099c11482fd2819006e00a8009003630d415c88aa8037002400a8021006a001400f806902ea006a00fc009002a00840148035000a038c0a98033001a01641339199045212a400b801e806b008401480150066003400481f91c5e085491481df032201a40118072804300540068009003a00840a1826704522b4482a402180120054006821303ba3f6482a400d802a008401480070b82002401a800d0952031c01c803b804600cc7898527204d00d601a80150042002401d8705134a00f601987970572430c5e18bcc8077005401a80210052001c2e080330012038c0128249003f007c15c8adb179a00ea00fcf131e022f3400f400d8952038c063800d031500ee79d8527209d00d618480218012008400a90550d76074c9cc40218012005401a905515a2050c00e802103d900d6004821b003a084c2f780350d76340416b81e3032208ea01ac00920aa0052010d6e50679007e293903e8013001401a801f0012503418e95bd01c600ec0088773004100ee4f286d6806b007c004940d063a3f6456e8f5123ad007e0028009003e503418e91a90d7e3f6401a891d004100d600f8009003a01740a2401f801256f48d48fd9006a088c0ad801e806b1c3c0078034803f00248d485990b4e1684a06801d042607dc00f800d02fa1dd41984009800a48d4004801d00ba0cc2004c03d01c6050c00880c7001203c469e4009807a48d4af6803b00ae0424013833b05ce485400485fd001e01941d0806680131abc0048b50807b001417e821303ba48d410d8617001e084c16e813905ae078c00e80e306ea0dbc1988113038657b4119867504a100c62e5800f006100be73b90fa805b017413c402b871255b403040278ee62f5c02b802b17c200b404c8e0d10522314415885b005e04d40d8802703562f62013c4531766009c1e685fd00920ffa016c091005700bc02b813517c204945ee40278cce46f2007c0150c4200ac0cd80070066183402685fd000a1dcc00180571392028417980eb0b7e00dc788803b005a09bc7af833b004e011c418883b10521e6402988c5220e0fdc007908d084a05a42c485e10e2a46f473a402d9f4a0044019807b030a059c12e908f0556417404c856901b900ae3108142804f0f8c46e8ee6802b0054013967117e9009e015803d005a00543c68027070e04ac0d885e70092578402a8ac117ca302404c8b2f0cce0bc499393b902c100b60258014804f024400ac12b0ee62fd4607802b002a5a446094015802a009c3b98bf5181e00ac3c28ac515aa02540c4401581f20052013c027039a03e429b8026802b00546054027981e00ac93c889d105a00f40138bf51c5223bc1758041133e0cec016819f04ce08a45f64041867600b400a8c1f01ee00140364027982600b46c38099005a4e3c607802b17da49e4449925d0342009a016c04f00dd0056019801500ea001455f4015800a01d43b98bf5181e00b401581291c520cec00a8ac5033e018a00ac015005b12a429b4015805601d401e8c0f00822fd40d188ef265a00540028128802b5a34448925f0cd23e3c80387851846043c924927f11c600b4129830f0622005417a88131c2d010603a8033008204ec6c38128808300ac3348c0f0f0a00f40d092791846043c92488912ade3e3c92f85fd0b6a238c0eb80411b0e01ac5544041805619a492f88e3008249fc31481bf102e00b4019878f181e1e1455f897b17222c24182825300be0e6c0c1833b044101d6607853900ea1dcc607819d005600f4b46813d00662fd49968271067605944d789ab02020d0203ac77317a22fd4607802b0a7204f40cf807502962fd4607819d005600f429c968d113a20b470640759c520cec0dc806380da08a4133405f91c6010402f802d00c501be0cf8006807b26ec01e40138096004a00ac66901460df406c801480db2b643a24033848e00140198085048e23a404591948067091c0bb803280d70c1410c4033848e23e400e88e8804300a40348f5b004a01b41ba81b920be42c40268fa70a323d84003909f1a3e0ac400c400396da000c0198005004201ac555402180de09c4010406f80062d34035c003000a00cc0378b68800758ec22e8b611bb258ecb47800500d6155c281844d0bce016c3bf866700420ddc1a980750c92191c100809912c6259c5978b3916ca0294b259357264e0bb4081882b00fa000c42d87a280eb016cb26934f029101aeb4785292c761174226878d000a151c5b0805b0cce0d4c0108b6706ee016c3bf82010132592cb268133264e071c41140098012063a033c00918dd0136004804c80cb002403a404980120122030c00901ad016e0048b6a80b3002418a405580120a0a027c0090481011e004838c808700240ab403f8012326a01ec009015d00d600485908067002403540318012188a017c00917bd00ae0048c10804b017497a802500621c140c0802b005e3d2c0d68034805f1c140148fed000a00f400383ff24760f8c418883b03f61e643f2802f0066319c77784ad1b2e3c740fc92dd1196358a019c6c11f5600fc0da94a0805f3edc8658d5b03f24b744658d63025a439a015c70500523fb40188007005600cc201802f1eda3c8c2c290be8057)) (q (ReplayFast.packedGroup 4 0x6c356880b0e721cc4004836f02e60c2c000802105960a5c06a80db01fa130c006400180b646f400084550a01002e391816306dd000e3b9800b0d5e086c001400b809a0c24012800b005e008c013801d0032005c01b81511c95002600492ec805f00247db4029801234fa013c0091f51008e0048fb280430024107401f80123e9a00ec0091ddd006e00482ba803300247dd401780123e22006c0091f61002e0268df4801300740058009009a006c00a4009801a00540058017001227240108088801b003400586af25ea00cc00a800b00310036005801500120222005c009001a005401288f9001500360118009002a00940058045003e082c006802706c604ba013c5ef00ba005c002811917f20dbc4be89588047001c00b80430ee6005c02d82eb00ae0174134821d040250a4013800517f100862f780308033356c00c401f80120aca00bc1f9002a005c026801b803200cc6ad4019801241ec154908a802f0134012801503f200cc0048d5b1efd00360178009809a0084012802100520054019800d00120a2400d801f006a072c01c8069000e00ec0118f6109be00fc00b8f132162427c00c81630e4609ec82f403b802a014401e40398052099c1148301281900d600f8021006600240028119006a08d456c84a900e100d6010802902a6) (q (ReplayFast.packedGroup 1 0xc38282eb009a17f42f886210016015c01480070046009c00e80190cc200ac01b8e4b0976209c4118829106220ec41b87ef1012231406987b110f6) (ReplayFast.packedGroup 0 0x1dcc00a8057000a246400f83750026000c0078307005a001400880150676)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33152 : (runProg 6 (evenMask 217) (s33152,get4 s33152 0) p33152).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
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
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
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
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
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
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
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
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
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
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4517 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6177 := (m.poolC false [17, 23] [30] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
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
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6239 := (m.poolC false [18, 23] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6351 := (m.poolC false [23, 24] [46] 0 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h24 h36 h38 h68 h74 h76 h82 h88 h90 h102 h108 h124 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33152 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3542,(R Z7272 u82 82),(R u1 Z3 1)⟩,⟨Z978,Z4538,Z978,Z978⟩,⟨(R (R Z1869 u68 68) u108 108),(R (R Z5545 u36 36) u90 90),(R (R Z1869 u68 68) u108 108),(R (R Z1869 u68 68) u108 108)⟩,⟨(R Z2670 u36 36),(R (R Z6396 u24 24) u88 88),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨Z261,Z3735,(R (R Z7497 u24 24) u88 88),Z261⟩,⟨(R Z1177 u88 88),(R Z4789 u36 36),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2095,(R Z5775 u36 36),Z2095,Z2095⟩,⟨Z2859,Z6566,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z524 15),Z3986,Z7569,(R u15 Z524 15)⟩,⟨(R u124 (R u76 Z1430 76) 124),Z5183,(R u124 (R u76 Z1430 76) 124),(R u124 (R u76 Z1430 76) 124)⟩,⟨(R (R (R Z2268 u12 12) u36 36) u60 60),(R Z6022 u68 68),(R (R (R Z2268 u12 12) u36 36) u60 60),(R (R (R Z2268 u12 12) u36 36) u60 60)⟩,⟨(R u124 Z3108 124),(R Z6768 u68 68),(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨(R u79 Z745 79),Z4270,Z7819,(R u79 Z745 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5317 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2505 u108 108),Z6236,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3267 63),Z7005,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3613,Z7305,(R u65 Z29 65)⟩,⟨Z1038,(R (R Z4604 u38 38) u102 102),Z1038,Z1038⟩,⟨(R Z1922 u102 102),(R (R Z5583 u90 90) u126 126),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u124 Z2693 124),Z6434,(R u124 Z2693 124),(R u124 Z2693 124)⟩⟩,⟨⟨Z300,Z3767,(R (R Z7513 u24 24) u88 88),Z300⟩,⟨(R Z1285 u90 90),(R (R Z4869 u38 38) u102 102),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2131,(R (R (R Z5801 u38 38) u102 102) u126 126),Z2131,Z2131⟩,⟨(R Z2908 u88 88),Z6603,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u15 Z621 15),Z4124,Z7631,(R u15 Z621 15)⟩,⟨Z1480,(R Z5207 u126 126),Z1480,Z1480⟩,⟨Z2343,Z6063,Z2343,Z2343⟩,⟨(R u63 Z3137 63),(R (R (R Z6802 u24 24) u68 68) u88 88),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4396 u90 90),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1659,(R (R Z5364 u38 38) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2531 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3325,(R Z7198 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3645,Z7344,(R u1 Z91 1)⟩,⟨Z1072,(R Z4672 u126 126),Z1072,Z1072⟩,⟨Z2022,(R (R Z5674 u38 38) u102 102),Z2022,Z2022⟩,⟨(R u113 Z2745 113),Z6500,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z366,Z3826,(R (R Z7529 u24 24) u88 88),Z366⟩,⟨Z1343,Z5081,Z1343,Z1343⟩,⟨Z2168,Z5843,Z2168,Z2168⟩,⟨(R u113 Z2955 113),Z6659,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z680,Z4168,Z7691,Z680⟩,⟨Z1503,(R Z5248 u36 36),Z1503,Z1503⟩,⟨Z2371,(R (R (R Z6178 u24 24) u82 82) u88 88),Z2371,Z2371⟩,⟨Z3196,(R Z6870 u68 68),Z3196,Z3196⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4442,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1753,Z5390,Z1753,Z1753⟩,⟨(R u49 Z2548 49),(R (R Z6351 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3395,(R Z7217 u82 82),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3691,(R (R Z7402 u24 24) u88 88),(R u1 Z201 1)⟩,⟨Z1112,Z4751,Z1112,Z1112⟩,⟨Z2063,(R Z5749 u126 126),Z2063,Z2063⟩,⟨Z2806,Z6536,Z2806,Z2806⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3874,(R (R Z7550 u24 24) u88 88),(R u74 (R u65 Z437 65) 74)⟩,⟨Z1388,(R (R Z5139 u38 38) u102 102),Z1388,Z1388⟩,⟨Z2199,(R Z5982 u68 68),Z2199,Z2199⟩,⟨Z3018,Z6703,Z3018,Z3018⟩⟩,⟨⟨Z713,(R Z4216 u36 36),Z7740,Z713⟩,⟨Z1520,(R (R Z5277 u38 38) u102 102),Z1520,Z1520⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6207 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z6948 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z950,Z4488,Z950,Z950⟩,⟨Z1799,(R (R (R Z5480 u38 38) u102 102) u126 126),Z1799,Z1799⟩,⟨(R u49 Z2606 49),(R (R Z6373 u24 24) u88 88),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3493,(R Z7247 u82 82),Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R Z7277 u82 82),(R u1 Z9 1)⟩,⟨Z985,(R Z4564 u36 36),Z985,Z985⟩,⟨Z1886,(R (R (R Z5551 u38 38) u90 90) u102 102),Z1886,Z1886⟩,⟨(R u124 Z2678 124),Z6406,(R u124 Z2678 124),(R u124 Z2678 124)⟩⟩,⟨⟨Z276,Z3746,(R (R Z7501 u24 24) u88 88),Z276⟩,⟨Z1235,(R (R Z4804 u38 38) u102 102),Z1235,Z1235⟩,⟨Z2105,(R Z5783 u36 36),Z2105,Z2105⟩,⟨(R Z2882 u24 24),Z6579,(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4006,Z7577,(R u79 (R u76 Z544 76) 79)⟩,⟨(R u124 (R u76 Z1440 76) 124),(R Z5194 u90 90),(R u124 (R u76 Z1440 76) 124),(R u124 (R u76 Z1440 76) 124)⟩,⟨Z2304,(R Z6035 u82 82),Z2304,Z2304⟩,⟨(R u124 (R Z3118 u108 108) 124),(R Z6778 u68 68),(R u124 (R Z3118 u108 108) 124),(R u124 (R Z3118 u108 108) 124)⟩⟩,⟨⟨(R u79 Z749 79),Z4294,(R Z7836 u108 108),(R u79 Z749 79)⟩,⟨(R Z1627 u24 24),(R (R (R Z5331 u38 38) u90 90) u102 102),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2514 49),Z6244,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z7174 u24 24) u82 82) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3617,(R (R Z7310 u24 24) u88 88),(R u65 Z34 65)⟩,⟨Z1051,(R (R Z4612 u38 38) u102 102),Z1051,Z1051⟩,⟨Z1989,(R Z5610 u36 36),Z1989,Z1989⟩,⟨(R u49 Z2707 49),Z6444,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u79 Z328 79),Z3793,(R (R (R Z7517 u24 24) u88 88) u108 108),(R u79 Z328 79)⟩,⟨Z1290,(R Z5059 u90 90),Z1290,Z1290⟩,⟨Z2136,(R (R Z5807 u38 38) u102 102),Z2136,Z2136⟩,⟨Z2912,(R Z6612 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z634 15),Z4138,Z7642,(R u15 Z634 15)⟩,⟨Z1490,(R Z5223 u90 90),Z1490,Z1490⟩,⟨Z2348,Z6075,Z2348,Z2348⟩,⟨(R u127 Z3164 127),(R Z6806 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z787 79),(R Z4408 u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5372 u126 126),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),Z6311,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3351,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3661,Z7352,(R u65 Z127 65)⟩,⟨Z1081,Z4682,Z1081,Z1081⟩,⟨Z2028,Z5694,Z2028,Z2028⟩,⟨Z2764,Z6512,Z2764,Z2764⟩⟩,⟨⟨Z394,Z3831,(R (R Z7535 u24 24) u88 88),Z394⟩,⟨Z1355,(R Z5103 u90 90),Z1355,Z1355⟩,⟨(R u74 Z2172 74),Z5910,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z2965,Z6667,Z2965,Z2965⟩⟩,⟨⟨(R Z694 u10 10),Z4176,Z7699,(R Z694 u10 10)⟩,⟨Z1508,Z5260,Z1508,Z1508⟩,⟨Z2378,(R Z6186 u82 82),Z2378,Z2378⟩,⟨Z3201,(R Z6882 u68 68),Z3201,Z3201⟩⟩,⟨⟨Z875,Z4450,Z875,Z875⟩,⟨Z1762,(R Z5407 u126 126),Z1762,Z1762⟩,⟨(R u113 Z2568 113),(R (R Z6358 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3451,(R Z7223 u82 82),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3699,(R (R Z7408 u24 24) u88 88),(R u65 Z225 65)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4764,(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2073,(R (R (R Z5755 u36 36) u38 38) u102 102),Z2073,Z2073⟩,⟨(R u63 Z2815 63),Z6545,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R (R Z7555 u24 24) u88 88),(R u65 Z447 65)⟩,⟨Z1393,(R (R (R Z5148 u36 36) u38 38) u102 102),Z1393,Z1393⟩,⟨Z2231,(R Z5994 u68 68),Z2231,Z2231⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6721 u68 68),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩⟩,⟨⟨Z717,Z4224,Z7755,Z717⟩,⟨Z1540,(R (R Z5281 u38 38) u102 102),Z1540,Z1540⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6214 u82 82) u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3253 127),(R (R (R Z6954 u24 24) u88 88) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z961,Z4498,Z961,Z961⟩,⟨Z1812,(R Z5521 u90 90),Z1812,Z1812⟩,⟨(R u113 Z2621 113),(R (R Z6379 u24 24) u88 88),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3501,(R (R Z7252 u82 82) u108 108),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R (R Z7283 u82 82) u108 108),(R u65 Z21 65)⟩,⟨Z1005,(R Z4576 u36 36),Z1005,Z1005⟩,⟨(R Z1896 u38 38),(R (R (R Z5556 u38 38) u90 90) u102 102),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2683,Z6411,Z2683,Z2683⟩⟩,⟨⟨Z287,Z3758,(R (R Z7505 u24 24) u88 88),Z287⟩,⟨Z1242,(R Z4819 u90 90),Z1242,Z1242⟩,⟨Z2110,(R (R Z5791 u38 38) u102 102),Z2110,Z2110⟩,⟨Z2886,Z6587,Z2886,Z2886⟩⟩,⟨⟨(R u79 Z555 79),Z4022,Z7593,(R u79 Z555 79)⟩,⟨Z1456,(R Z5198 u36 36),Z1456,Z1456⟩,⟨Z2327,(R (R Z6046 u24 24) u88 88),Z2327,Z2327⟩,⟨(R u124 (R Z3122 u108 108) 124),(R (R (R Z6794 u24 24) u68 68) u88 88),(R u124 (R Z3122 u108 108) 124),(R u124 (R Z3122 u108 108) 124)⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4336 u38 38) u102 102),Z7851,(R u79 Z753 79)⟩,⟨(R Z1631 u24 24),(R (R Z5339 u90 90) u126 126),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2520 49),Z6264,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3298 127),(R Z7181 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3632,(R (R Z7316 u24 24) u88 88),(R u1 Z39 1)⟩,⟨Z1058,Z4630,Z1058,Z1058⟩,⟨Z2004,(R Z5653 u36 36),Z2004,Z2004⟩,⟨(R u113 Z2727 113),(R Z6475 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u79 Z340 79),Z3800,(R (R Z7521 u24 24) u88 88),(R u79 Z340 79)⟩,⟨Z1297,Z5066,Z1297,Z1297⟩,⟨Z2141,(R (R (R Z5815 u38 38) u102 102) u126 126),Z2141,Z2141⟩,⟨(R u49 Z2927 49),Z6623,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z648 79),Z4146,Z7651,(R u79 Z648 79)⟩,⟨Z1494,(R Z5228 u90 90),Z1494,Z1494⟩,⟨Z2354,(R Z6084 u108 108),Z2354,Z2354⟩,⟨Z3182,(R Z6826 u68 68),Z3182,Z3182⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),(R (R Z4420 u90 90) u126 126),(R u79 (R u76 Z791 76) 79),(R u79 (R u76 Z791 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5381 u36 36) u126 126),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),Z6320,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3359,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3668,Z7375,(R Z139 u68 68)⟩,⟨Z1085,Z4698,Z1085,Z1085⟩,⟨Z2039,(R (R Z5716 u36 36) u126 126),Z2039,Z2039⟩,⟨Z2783,Z6518,Z2783,Z2783⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),Z3847,(R (R Z7539 u24 24) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨Z1364,(R Z5110 u90 90),Z1364,Z1364⟩,⟨(R u74 Z2182 74),(R (R Z5963 u68 68) u82 82),(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R Z2986 u60 60),(R Z6676 u108 108),(R Z2986 u60 60),(R Z2986 u60 60)⟩⟩,⟨⟨(R u74 Z704 74),Z4190,Z7721,(R u74 Z704 74)⟩,⟨Z1512,(R (R (R Z5268 u36 36) u38 38) u102 102),Z1512,Z1512⟩,⟨(R Z2396 u102 102),(R Z6195 u82 82),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3234 63),(R Z6908 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z887,Z4458,Z887,Z887⟩,⟨(R Z1786 u36 36),(R (R (R Z5422 u38 38) u90 90) u102 102),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2573 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3458,(R Z7231 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3706,Z7442,(R u65 Z233 65)⟩,⟨Z1129,Z4773,Z1129,Z1129⟩,⟨(R Z2077 u102 102),(R (R (R (R Z5760 u36 36) u38 38) u102 102) u126 126),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6551 u108 108),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u76 (R u74 Z486 74) 76),Z3885,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u76 (R u74 Z486 74) 76)⟩,⟨Z1399,(R (R Z5158 u38 38) u102 102),Z1399,Z1399⟩,⟨(R Z2238 u108 108),(R Z5999 u68 68),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3056 127),(R (R Z6752 u68 68) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4240,Z7765,(R u15 Z732 15)⟩,⟨(R Z1550 u126 126),Z5289,(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨Z2478,(R Z6220 u82 82),Z2478,Z2478⟩,⟨(R u127 Z3257 127),(R (R Z6958 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z965,(R Z4512 u126 126),Z965,Z965⟩,⟨Z1817,(R (R Z5531 u90 90) u126 126),Z1817,Z1817⟩,⟨(R u113 Z2632 113),(R (R Z6386 u24 24) u88 88),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3517,(R Z7256 u82 82),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3591,(R Z7290 u82 82),(R u65 Z25 65)⟩,⟨(R (R Z1021 u68 68) u88 88),(R (R Z4593 u38 38) u102 102),(R (R Z1021 u68 68) u88 88),(R (R Z1021 u68 68) u88 88)⟩,⟨Z1917,(R Z5567 u90 90),Z1917,Z1917⟩,⟨Z2689,Z6420,Z2689,Z2689⟩⟩,⟨⟨(R Z296 u102 102),Z3762,(R (R Z7509 u24 24) u88 88),(R Z296 u102 102)⟩,⟨Z1273,(R Z4858 u126 126),Z1273,Z1273⟩,⟨Z2116,(R (R Z5796 u38 38) u102 102),Z2116,Z2116⟩,⟨Z2897,Z6595,Z2897,Z2897⟩⟩,⟨⟨(R u76 (R u74 Z603 74) 76),Z4036,Z7622,(R u76 (R u74 Z603 74) 76)⟩,⟨Z1470,Z5202,Z1470,Z1470⟩,⟨Z2331,Z6052,Z2331,Z2331⟩,⟨(R u63 Z3126 63),(R (R (R Z6798 u24 24) u68 68) u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4378 u90 90),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1654 u88 88),Z5348,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2527 113),Z6288,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3318,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3639,Z7321,(R u74 (R u65 Z66 65) 74)⟩,⟨Z1065,(R Z4646 u126 126),Z1065,Z1065⟩,⟨Z2010,(R Z5665 u36 36),Z2010,Z2010⟩,⟨(R u113 Z2738 113),Z6495,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u79 Z346 79),Z3814,(R (R Z7525 u24 24) u88 88),(R u79 Z346 79)⟩,⟨Z1306,(R Z5074 u90 90),Z1306,Z1306⟩,⟨Z2148,Z5828,Z2148,Z2148⟩,⟨(R u113 Z2946 113),Z6639,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4155 u38 38) u102 102),Z7677,(R u79 Z660 79)⟩,⟨Z1499,(R (R Z5238 u38 38) u102 102),Z1499,Z1499⟩,⟨Z2361,(R Z6172 u82 82),Z2361,Z2361⟩,⟨Z3188,(R Z6844 u68 68),Z3188,Z3188⟩⟩,⟨⟨Z811,(R Z4430 u36 36),Z811,Z811⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5385 u38 38) u102 102),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2544 49),Z6336,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3378,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3684,Z7393,(R (R Z166 u12 12) u36 36)⟩,⟨Z1095,Z4712,Z1095,Z1095⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5720 u38 38) u102 102),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R Z2802 u102 102),Z6523,(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u1 Z424 1),Z3861,(R (R Z7546 u24 24) u88 88),(R u1 Z424 1)⟩,⟨Z1375,Z5127,Z1375,Z1375⟩,⟨Z2192,(R (R (R Z5974 u24 24) u68 68) u88 88),Z2192,Z2192⟩,⟨(R Z2991 u60 60),(R Z6684 u108 108),(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u74 Z708 74),Z4204,Z7728,(R u74 Z708 74)⟩,⟨Z1516,(R Z5272 u36 36),Z1516,Z1516⟩,⟨(R (R Z2400 u102 102) u126 126),(R Z6200 u82 82),(R (R Z2400 u102 102) u126 126),(R (R Z2400 u102 102) u126 126)⟩,⟨(R u63 Z3239 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z922,(R Z4476 u36 36),Z922,Z922⟩,⟨Z1791,(R (R Z5473 u38 38) u102 102),Z1791,Z1791⟩,⟨(R u49 Z2595 49),(R (R Z6368 u24 24) u88 88),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3465,(R Z7241 u82 82),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z244,Z3727,(R (R Z7490 u24 24) u88 88),Z244⟩,⟨Z1167,Z4780,Z1167,Z1167⟩,⟨Z2081,(R Z5769 u36 36),Z2081,Z2081⟩,⟨(R u127 Z2849 127),Z6559,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u76 (R u74 Z498 74) 76),Z3943,(R (R Z7564 u24 24) u88 88),(R u76 (R u74 Z498 74) 76)⟩,⟨(R u76 Z1426 76),(R (R Z5162 u38 38) u102 102),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R (R Z2263 u36 36) u60 60),(R Z6015 u68 68),(R (R Z2263 u36 36) u60 60),(R (R Z2263 u36 36) u60 60)⟩,⟨(R u127 Z3063 127),(R (R Z6760 u68 68) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z741 15),(R Z4252 u126 126),Z7778,(R u15 Z741 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5303,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2501 u108 108),(R Z6227 u82 82),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3261 127),Z6988,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z970,(R (R Z4519 u38 38) u102 102),Z970,Z970⟩,⟨Z1856,(R (R Z5541 u90 90) u126 126),Z1856,Z1856⟩,⟨(R u113 Z2636 113),(R (R Z6391 u24 24) u88 88),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3536,(R Z7261 u82 82),Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,(R (R Z7273 u82 82) u108 108),(R u1 Z4 1)⟩,⟨Z979,(R Z4550 u126 126),Z979,Z979⟩,⟨(R (R Z1870 u68 68) u108 108),(R (R Z5547 u36 36) u90 90),(R (R Z1870 u68 68) u108 108),(R (R Z1870 u68 68) u108 108)⟩,⟨(R (R Z2671 u36 36) u60 60),(R (R Z6398 u24 24) u88 88),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩⟩,⟨⟨(R Z270 u38 38),Z3739,(R (R Z7498 u24 24) u88 88),(R Z270 u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z4790 u38 38) u102 102),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2096,(R Z5776 u36 36),Z2096,Z2096⟩,⟨Z2860,Z6568,Z2860,Z2860⟩⟩,⟨⟨(R u15 Z531 15),(R Z3994 u90 90),Z7571,(R u15 Z531 15)⟩,⟨(R u76 Z1437 76),(R Z5186 u126 126),(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2295,(R Z6023 u68 68),Z2295,Z2295⟩,⟨(R u124 Z3110 124),(R Z6772 u68 68),(R u124 Z3110 124),(R u124 Z3110 124)⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4278 u38 38) u102 102),(R Z7823 u108 108),(R u79 Z746 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5327 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2509 49),(R (R Z6238 u24 24) u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3268 63),Z7008,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3614,(R (R Z7307 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z1045,(R (R Z4606 u38 38) u102 102),Z1045,Z1045⟩,⟨Z1923,(R (R Z5589 u38 38) u102 102),Z1923,Z1923⟩,⟨Z2696,Z6436,Z2696,Z2696⟩⟩,⟨⟨(R u15 Z308 15),Z3769,(R (R Z7514 u24 24) u88 88),(R u15 Z308 15)⟩,⟨(R Z1286 u90 90),(R (R Z4872 u38 38) u102 102),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2133,(R (R Z5802 u38 38) u102 102),Z2133,Z2133⟩,⟨(R Z2909 u88 88),Z6607,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z622 15),Z4126,Z7636,(R u15 Z622 15)⟩,⟨Z1481,Z5211,Z1481,Z1481⟩,⟨Z2344,Z6067,Z2344,Z2344⟩,⟨(R u63 Z3140 63),(R (R (R Z6803 u24 24) u68 68) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z768 15),(R Z4398 u90 90),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5365,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),Z6298,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3326,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3647,Z7347,(R u1 Z92 1)⟩,⟨Z1074,Z4676,Z1074,Z1074⟩,⟨Z2024,(R (R Z5676 u38 38) u102 102),Z2024,Z2024⟩,⟨Z2750,Z6504,Z2750,Z2750⟩⟩,⟨⟨(R Z377 u24 24),Z3827,(R (R Z7530 u24 24) u88 88),(R Z377 u24 24)⟩,⟨Z1349,(R Z5087 u126 126),Z1349,Z1349⟩,⟨(R u74 Z2169 74),Z5853,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u113 Z2956 113),Z6660,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z691,Z4170,(R Z7692 u108 108),Z691⟩,⟨Z1504,(R (R Z5249 u38 38) u102 102),Z1504,Z1504⟩,⟨(R Z2372 u38 38),(R (R (R Z6179 u24 24) u82 82) u88 88),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3197,(R (R Z6876 u68 68) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4444,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1759 u102 102),Z5394,(R Z1759 u102 102),(R Z1759 u102 102)⟩,⟨(R u49 Z2549 49),(R (R Z6352 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3397,(R Z7218 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3692,(R (R Z7403 u24 24) u88 88),(R u1 Z211 1)⟩,⟨Z1122,(R Z4754 u90 90),Z1122,Z1122⟩,⟨Z2064,(R Z5751 u126 126),Z2064,Z2064⟩,⟨(R u63 Z2808 63),Z6539,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z3875,(R (R Z7551 u24 24) u88 88),(R u74 (R u65 Z440 65) 74)⟩,⟨Z1389,Z5143,Z1389,Z1389⟩,⟨Z2214,(R Z5986 u68 68),Z2214,Z2214⟩,⟨(R u63 Z3030 63),Z6706,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u74 Z714 74),(R (R Z4217 u38 38) u102 102),Z7742,(R u74 Z714 74)⟩,⟨Z1528,(R (R Z5278 u38 38) u102 102),Z1528,Z1528⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6210 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3250 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z951,Z4490,Z951,Z951⟩,⟨Z1800,Z5495,Z1800,Z1800⟩,⟨(R u49 Z2608 49),(R (R Z6374 u24 24) u88 88),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3495,(R Z7248 u82 82),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,(R (R Z7278 u82 82) u108 108),(R u1 Z18 1)⟩,⟨Z986,(R Z4568 u36 36),Z986,Z986⟩,⟨(R Z1892 u38 38),(R (R (R Z5552 u38 38) u90 90) u102 102),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2679,Z6407,Z2679,Z2679⟩⟩,⟨⟨Z281,Z3747,(R (R Z7502 u24 24) u88 88),Z281⟩,⟨Z1236,(R Z4815 u90 90),Z1236,Z1236⟩,⟨Z2107,(R (R Z5785 u36 36) u126 126),Z2107,Z2107⟩,⟨(R Z2883 u24 24),Z6580,(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R (R Z4014 u38 38) u102 102),Z7581,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1447,Z5195,Z1447,Z1447⟩,⟨Z2318,(R Z6036 u82 82),Z2318,Z2318⟩,⟨(R u124 Z3119 124),(R (R (R Z6779 u24 24) u68 68) u88 88),(R u124 Z3119 124),(R u124 Z3119 124)⟩⟩,⟨⟨(R u79 Z750 79),Z4298,Z7839,(R u79 Z750 79)⟩,⟨(R Z1628 u24 24),(R Z5333 u90 90),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2515 49),Z6252,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 (R u124 Z3295 124) 127),(R Z7176 u82 82),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩⟩,⟨⟨⟨Z35,Z3618,(R (R Z7311 u24 24) u88 88),Z35⟩,⟨Z1052,(R (R (R Z4618 u38 38) u102 102) u126 126),Z1052,Z1052⟩,⟨Z1990,(R (R Z5618 u38 38) u102 102),Z1990,Z1990⟩,⟨(R u49 Z2712 49),Z6454,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z331 79),Z3794,(R (R Z7518 u24 24) u88 88),(R u79 Z331 79)⟩,⟨Z1292,Z5062,Z1292,Z1292⟩,⟨Z2137,(R (R (R Z5810 u38 38) u102 102) u126 126),Z2137,Z2137⟩,⟨(R u49 Z2920 49),Z6615,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z645 79),Z4140,Z7646,(R u79 Z645 79)⟩,⟨Z1491,(R Z5224 u90 90),Z1491,Z1491⟩,⟨Z2349,Z6079,Z2349,Z2349⟩,⟨(R u127 Z3165 127),(R Z6814 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4417 u90 90) u126 126),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5373 u36 36) u38 38) u102 102),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),Z6312,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3352,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3663,Z7356,(R u65 Z128 65)⟩,⟨Z1082,(R Z4692 u126 126),Z1082,Z1082⟩,⟨Z2029,(R (R (R Z5708 u36 36) u38 38) u102 102),Z2029,Z2029⟩,⟨Z2768,(R Z6514 u108 108),Z2768,Z2768⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z3832,(R (R Z7536 u24 24) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨Z1356,(R Z5104 u90 90),Z1356,Z1356⟩,⟨Z2179,(R Z5935 u108 108),Z2179,Z2179⟩,⟨Z2972,Z6668,Z2972,Z2972⟩⟩,⟨⟨Z695,Z4178,Z7704,Z695⟩,⟨Z1509,Z5261,Z1509,Z1509⟩,⟨Z2381,(R Z6190 u82 82),Z2381,Z2381⟩,⟨Z3202,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3202,Z3202⟩⟩,⟨⟨Z878,Z4452,Z878,Z878⟩,⟨(R Z1763 u102 102),(R Z5411 u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2569 113),(R (R Z6359 u24 24) u88 88),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3452,(R Z7226 u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3701,(R (R Z7409 u24 24) u88 88),(R u65 Z226 65)⟩,⟨(R Z1126 u88 88),Z4765,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2074,(R (R (R Z5756 u36 36) u38 38) u102 102),Z2074,Z2074⟩,⟨(R u63 Z2826 63),Z6546,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3881,(R (R (R Z7557 u24 24) u88 88) u108 108),(R u65 Z449 65)⟩,⟨Z1394,(R Z5153 u36 36),Z1394,Z1394⟩,⟨Z2235,(R Z5995 u68 68),Z2235,Z2235⟩,⟨(R u127 (R u124 Z3049 124) 127),(R Z6727 u68 68),(R u127 (R u124 Z3049 124) 127),(R u127 (R u124 Z3049 124) 127)⟩⟩,⟨⟨Z721,Z4232,Z7758,Z721⟩,⟨(R Z1547 u90 90),(R (R Z5282 u38 38) u102 102),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z6215 u82 82) u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3254 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z962,Z4500,Z962,Z962⟩,⟨Z1813,(R (R Z5522 u36 36) u90 90),Z1813,Z1813⟩,⟨(R u113 Z2622 113),(R (R Z6380 u24 24) u88 88),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3505,(R Z7253 u82 82),Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3581,(R Z7287 u82 82),(R u65 Z22 65)⟩,⟨(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R Z4588 u36 36) u126 126),(R (R (R Z1017 u68 68) u82 82) u88 88),(R (R (R Z1017 u68 68) u82 82) u88 88)⟩,⟨Z1897,(R (R (R (R Z5558 u38 38) u90 90) u102 102) u126 126),Z1897,Z1897⟩,⟨(R u124 Z2684 124),Z6412,(R u124 Z2684 124),(R u124 Z2684 124)⟩⟩,⟨⟨Z290,Z3759,(R (R Z7506 u24 24) u88 88),Z290⟩,⟨Z1251,(R (R Z4825 u90 90) u126 126),Z1251,Z1251⟩,⟨Z2112,(R (R Z5792 u38 38) u102 102),Z2112,Z2112⟩,⟨Z2888,Z6588,Z2888,Z2888⟩⟩,⟨⟨(R u79 Z556 79),Z4026,Z7601,(R u79 Z556 79)⟩,⟨Z1464,(R (R Z5199 u38 38) u102 102),Z1464,Z1464⟩,⟨Z2328,(R (R Z6047 u24 24) u88 88),Z2328,Z2328⟩,⟨(R u124 (R Z3123 u108 108) 124),(R (R (R Z6795 u24 24) u68 68) u88 88),(R u124 (R Z3123 u108 108) 124),(R u124 (R Z3123 u108 108) 124)⟩⟩,⟨⟨(R u79 Z754 79),Z4340,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1644,Z5341,Z1644,Z1644⟩,⟨(R u49 Z2524 49),Z6272,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3299 127),(R Z7184 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3633,(R (R Z7317 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z1059,Z4634,Z1059,Z1059⟩,⟨Z2006,(R (R Z5654 u38 38) u102 102),Z2006,Z2006⟩,⟨(R u113 Z2731 113),Z6483,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u79 Z341 79),Z3810,(R (R Z7522 u24 24) u88 88),(R u79 Z341 79)⟩,⟨Z1299,Z5068,Z1299,Z1299⟩,⟨Z2142,Z5819,Z2142,Z2142⟩,⟨(R u49 Z2932 49),Z6624,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4152 u36 36),Z7659,(R u79 Z657 79)⟩,⟨Z1495,(R Z5231 u90 90),Z1495,Z1495⟩,⟨Z2355,Z6087,Z2355,Z2355⟩,⟨Z3183,(R Z6828 u68 68),Z3183,Z3183⟩⟩,⟨⟨(R u79 Z792 79),Z4422,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1712,(R (R Z5382 u38 38) u102 102),Z1712,Z1712⟩,⟨Z2541,Z6323,Z2541,Z2541⟩,⟨Z3372,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3670,Z7380,(R (R Z163 u12 12) u36 36)⟩,⟨Z1086,(R Z4706 u126 126),Z1086,Z1086⟩,⟨Z2040,(R (R Z5717 u38 38) u102 102),Z2040,Z2040⟩,⟨Z2792,Z6519,Z2792,Z2792⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z3848,(R (R (R Z7541 u24 24) u88 88) u108 108),(R (R Z405 u68 68) u88 88)⟩,⟨Z1366,(R Z5111 u90 90),Z1366,Z1366⟩,⟨(R Z2183 u108 108),(R (R Z5964 u68 68) u82 82),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R Z2988 u60 60),(R Z6678 u108 108),(R Z2988 u60 60),(R Z2988 u60 60)⟩⟩,⟨⟨Z705,(R Z4198 u90 90),Z7722,Z705⟩,⟨Z1513,(R Z5269 u36 36),Z1513,Z1513⟩,⟨(R Z2397 u126 126),(R Z6196 u82 82),(R Z2397 u126 126),(R Z2397 u126 126)⟩,⟨(R u63 Z3235 63),(R Z6910 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z888,(R Z4466 u126 126),Z888,Z888⟩,⟨(R Z1787 u36 36),(R Z5424 u90 90),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2575 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3460,(R Z7235 u82 82),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3719,(R Z7448 u108 108),(R u65 Z237 65)⟩,⟨(R Z1150 u24 24),(R Z4774 u36 36),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2078 u102 102),(R Z5761 u36 36),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u127 Z2841 127),Z6555,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u76 (R u74 Z489 74) 76),Z3886,(R (R Z7561 u24 24) u88 88),(R u76 (R u74 Z489 74) 76)⟩,⟨Z1405,(R (R Z5159 u38 38) u102 102),Z1405,Z1405⟩,⟨(R Z2240 u108 108),(R Z6003 u68 68),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3057 127),(R (R Z6753 u68 68) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4242,Z7766,(R u15 Z734 15)⟩,⟨(R (R Z1551 u90 90) u126 126),Z5294,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨Z2479,(R Z6222 u82 82),Z2479,Z2479⟩,⟨(R u127 Z3258 127),Z6983,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z966,(R Z4514 u36 36),Z966,Z966⟩,⟨Z1845,(R (R Z5532 u36 36) u90 90),Z1845,Z1845⟩,⟨(R u113 Z2633 113),(R (R Z6387 u24 24) u88 88),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,(R Z7257 u82 82),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3593,(R Z7292 u82 82),(R u65 Z26 65)⟩,⟨(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R Z4596 u38 38) u102 102),(R (R (R Z1022 u68 68) u82 82) u88 88),(R (R (R Z1022 u68 68) u82 82) u88 88)⟩,⟨(R Z1918 u102 102),(R Z5568 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u124 Z2690 124),Z6423,(R u124 Z2690 124),(R u124 Z2690 124)⟩⟩,⟨⟨(R Z297 u102 102),Z3763,(R (R Z7510 u24 24) u88 88),(R Z297 u102 102)⟩,⟨Z1274,(R (R (R Z4859 u36 36) u38 38) u102 102),Z1274,Z1274⟩,⟨Z2121,(R (R Z5797 u38 38) u102 102),Z2121,Z2121⟩,⟨Z2899,Z6596,Z2899,Z2899⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u108 108),Z4038,(R Z7623 u108 108),(R (R u76 (R Z616 u68 68) 76) u108 108)⟩,⟨Z1471,Z5203,Z1471,Z1471⟩,⟨Z2338,Z6054,Z2338,Z2338⟩,⟨(R u63 Z3127 63),(R (R (R Z6799 u24 24) u68 68) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4384 u36 36) u90 90),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1655,Z5352,Z1655,Z1655⟩,⟨(R u113 Z2528 113),Z6292,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3320,(R Z7191 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,Z7332,(R u65 Z68 65)⟩,⟨Z1069,Z4652,Z1069,Z1069⟩,⟨Z2013,(R (R Z5671 u36 36) u126 126),Z2013,Z2013⟩,⟨(R u113 Z2739 113),Z6496,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z349,Z3816,(R (R (R Z7526 u24 24) u88 88) u108 108),Z349⟩,⟨(R Z1309 u10 10),Z5077,(R Z1309 u10 10),(R Z1309 u10 10)⟩,⟨Z2150,Z5832,Z2150,Z2150⟩,⟨(R u113 Z2947 113),Z6647,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z669,(R (R Z4156 u38 38) u102 102),(R Z7681 u108 108),Z669⟩,⟨Z1500,Z5240,Z1500,Z1500⟩,⟨Z2364,(R Z6174 u82 82),Z2364,Z2364⟩,⟨Z3189,(R Z6847 u68 68),Z3189,Z3189⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4432 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1736 u36 36),(R (R Z5386 u38 38) u102 102),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2545 49),Z6343,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3380,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3686,Z7396,(R (R Z167 u12 12) u36 36)⟩,⟨Z1096,(R Z4718 u126 126),Z1096,Z1096⟩,⟨(R (R Z2053 u36 36) u38 38),(R (R Z5721 u38 38) u102 102),(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R (R Z2803 u102 102) u126 126),Z6527,(R (R Z2803 u102 102) u126 126),(R (R Z2803 u102 102) u126 126)⟩⟩,⟨⟨(R u1 Z426 1),Z3866,(R (R (R Z7547 u24 24) u88 88) u108 108),(R u1 Z426 1)⟩,⟨Z1376,(R Z5128 u36 36),Z1376,Z1376⟩,⟨Z2193,(R (R (R Z5975 u24 24) u68 68) u88 88),Z2193,Z2193⟩,⟨(R u124 Z2994 124),Z6691,(R u124 Z2994 124),(R u124 Z2994 124)⟩⟩,⟨⟨(R u74 Z709 74),Z4206,Z7729,(R u74 Z709 74)⟩,⟨Z1517,(R Z5273 u36 36),Z1517,Z1517⟩,⟨Z2401,(R Z6202 u82 82),Z2401,Z2401⟩,⟨(R u63 Z3244 63),Z6935,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z941,(R (R Z4478 u38 38) u102 102),Z941,Z941⟩,⟨Z1796,(R (R Z5474 u38 38) u102 102),Z1796,Z1796⟩,⟨(R u49 Z2596 49),(R (R Z6370 u24 24) u88 88),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3488,(R Z7244 u82 82),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z247,Z3729,(R (R Z7491 u24 24) u88 88),Z247⟩,⟨Z1168,Z4781,Z1168,Z1168⟩,⟨(R Z2082 u102 102),(R Z5770 u36 36),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R u127 Z2850 127),Z6562,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u76 (R u74 Z500 74) 76),Z3978,(R (R Z7565 u24 24) u88 88),(R u76 (R u74 Z500 74) 76)⟩,⟨(R u124 Z1427 124),(R (R (R Z5164 u38 38) u102 102) u126 126),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z6016 u68 68),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u124 Z3099 124),(R (R Z6761 u68 68) u82 82),(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4259 u90 90),Z7786,(R u79 Z742 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5307,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2502 u108 108),(R Z6228 u82 82),(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3263 127),Z6990,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z972,(R (R Z4520 u38 38) u102 102),Z972,Z972⟩,⟨(R Z1865 u108 108),(R (R (R (R Z5542 u36 36) u38 38) u90 90) u102 102),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨Z2645,(R (R Z6392 u24 24) u88 88),Z2645,Z2645⟩,⟨Z3538,(R Z7264 u82 82),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3553,(R Z7274 u82 82),(R u1 Z5 1)⟩,⟨Z980,(R (R (R Z4554 u36 36) u38 38) u102 102),Z980,Z980⟩,⟨Z1871,(R (R Z5548 u36 36) u90 90),Z1871,Z1871⟩,⟨(R (R Z2672 u36 36) u60 60),(R (R Z6399 u24 24) u88 88),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩⟩,⟨⟨(R Z272 u38 38),Z3742,(R (R Z7499 u24 24) u88 88),(R Z272 u38 38)⟩,⟨(R Z1180 u88 88),Z4792,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2099,(R Z5779 u36 36),Z2099,Z2099⟩,⟨Z2871,Z6571,Z2871,Z2871⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3998,Z7572,(R u79 (R u76 Z539 76) 79)⟩,⟨(R u124 Z1438 124),(R Z5189 u126 126),(R u124 Z1438 124),(R u124 Z1438 124)⟩,⟨Z2300,(R Z6024 u68 68),Z2300,Z2300⟩,⟨(R u124 Z3112 124),(R Z6775 u68 68),(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R u79 Z747 79),Z4282,(R Z7826 u108 108),(R u79 Z747 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5329 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2510 49),(R (R Z6239 u24 24) u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3272 63),Z7026,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3615,(R (R Z7308 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z1046,(R (R Z4608 u38 38) u102 102),Z1046,Z1046⟩,⟨Z1977,(R (R Z5599 u38 38) u102 102),Z1977,Z1977⟩,⟨Z2700,Z6438,Z2700,Z2700⟩⟩,⟨⟨(R u15 Z309 15),Z3773,(R (R Z7515 u24 24) u88 88),(R u15 Z309 15)⟩,⟨Z1287,(R (R Z4873 u38 38) u102 102),Z1287,Z1287⟩,⟨Z2134,(R (R Z5803 u38 38) u102 102),Z2134,Z2134⟩,⟨(R Z2910 u88 88),Z6608,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4134 u90 90),Z7639,(R u15 Z630 15)⟩,⟨Z1482,(R Z5212 u36 36),Z1482,Z1482⟩,⟨Z2345,Z6068,Z2345,Z2345⟩,⟨(R u127 Z3162 127),(R (R (R Z6804 u24 24) u68 68) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R Z4400 u90 90),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5366,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),Z6302,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3327,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3649,(R Z7348 u108 108),(R u1 Z104 1)⟩,⟨Z1075,Z4678,Z1075,Z1075⟩,⟨Z2025,(R (R (R Z5679 u38 38) u102 102) u126 126),Z2025,Z2025⟩,⟨Z2753,Z6507,Z2753,Z2753⟩⟩,⟨⟨(R Z378 u24 24),Z3829,(R (R Z7532 u24 24) u88 88),(R Z378 u24 24)⟩,⟨Z1350,(R Z5088 u90 90),Z1350,Z1350⟩,⟨Z2170,Z5857,Z2170,Z2170⟩,⟨(R u113 Z2958 113),Z6662,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z692 u10 10),Z4172,Z7696,(R Z692 u10 10)⟩,⟨Z1506,(R Z5258 u36 36),Z1506,Z1506⟩,⟨(R Z2373 u38 38),(R (R (R Z6180 u24 24) u82 82) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3198,(R Z6878 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4446,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1760 u102 102),Z5399,(R Z1760 u102 102),(R Z1760 u102 102)⟩,⟨(R u49 Z2550 49),(R (R Z6354 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3399,(R Z7220 u82 82),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3694,(R (R Z7404 u24 24) u88 88),(R u1 Z213 1)⟩,⟨(R (R Z1123 u82 82) u88 88),Z4757,(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2065,(R (R (R Z5753 u36 36) u38 38) u102 102),Z2065,Z2065⟩,⟨(R u63 Z2811 63),Z6540,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3878,(R (R (R Z7552 u24 24) u88 88) u108 108),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1390,Z5144,Z1390,Z1390⟩,⟨Z2229,(R Z5990 u68 68),Z2229,Z2229⟩,⟨(R u63 Z3031 63),Z6712,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u74 Z715 74),(R (R Z4218 u38 38) u102 102),(R Z7749 u108 108),(R u74 Z715 74)⟩,⟨Z1529,(R (R Z5279 u38 38) u102 102),Z1529,Z1529⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6211 u82 82),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3251 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z952,Z4492,Z952,Z952⟩,⟨Z1801,(R (R (R Z5512 u38 38) u90 90) u102 102),Z1801,Z1801⟩,⟨(R u49 Z2609 49),(R (R Z6375 u24 24) u88 88),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3496,(R Z7249 u82 82),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3575,(R Z7279 u82 82),(R u65 Z19 65)⟩,⟨Z990,(R Z4572 u36 36),Z990,Z990⟩,⟨(R Z1893 u38 38),(R (R (R Z5554 u38 38) u90 90) u102 102),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u124 Z2681 124),Z6408,(R u124 Z2681 124),(R u124 Z2681 124)⟩⟩,⟨⟨Z284,Z3749,(R (R Z7503 u24 24) u88 88),Z284⟩,⟨Z1239,(R (R Z4816 u36 36) u90 90),Z1239,Z1239⟩,⟨Z2108,(R (R Z5789 u38 38) u102 102),Z2108,Z2108⟩,⟨(R Z2884 u24 24),(R Z6583 u108 108),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4016 u38 38) u102 102),Z7584,(R u79 Z550 79)⟩,⟨Z1452,Z5196,Z1452,Z1452⟩,⟨Z2319,Z6040,Z2319,Z2319⟩,⟨(R u124 (R Z3120 u108 108) 124),(R (R Z6788 u68 68) u108 108),(R u124 (R Z3120 u108 108) 124),(R u124 (R Z3120 u108 108) 124)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4310 u126 126),(R Z7845 u108 108),(R u79 Z751 79)⟩,⟨Z1629,(R Z5336 u90 90),Z1629,Z1629⟩,⟨(R u49 Z2516 49),Z6256,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7177 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3619,(R (R Z7313 u24 24) u88 88),(R u1 Z36 1)⟩,⟨Z1053,(R (R (R Z4620 u38 38) u102 102) u126 126),Z1053,Z1053⟩,⟨Z2001,Z5628,Z2001,Z2001⟩,⟨(R u49 Z2717 49),Z6455,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z334 79),Z3797,(R (R Z7519 u24 24) u88 88),(R u79 Z334 79)⟩,⟨Z1293,(R Z5063 u36 36),Z1293,Z1293⟩,⟨Z2138,(R (R Z5811 u38 38) u102 102),Z2138,Z2138⟩,⟨(R u49 Z2921 49),Z6616,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z646 79),Z4142,(R Z7647 u108 108),(R u79 Z646 79)⟩,⟨Z1492,(R (R Z5225 u36 36) u90 90),Z1492,Z1492⟩,⟨Z2351,Z6080,Z2351,Z2351⟩,⟨(R u127 Z3166 127),(R Z6817 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R (R Z4418 u90 90) u126 126),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5374 u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),Z6315,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3353,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3665,Z7360,(R u65 Z129 65)⟩,⟨Z1083,Z4694,Z1083,Z1083⟩,⟨Z2030,(R Z5710 u36 36),Z2030,Z2030⟩,⟨(R Z2776 u38 38),(R Z6515 u108 108),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),Z3842,(R (R Z7537 u24 24) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨Z1357,(R (R Z5105 u36 36) u90 90),Z1357,Z1357⟩,⟨(R u74 Z2180 74),(R Z5955 u68 68),(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z2983,Z6669,Z2983,Z2983⟩⟩,⟨⟨(R u74 Z702 74),(R Z4186 u126 126),Z7706,(R u74 Z702 74)⟩,⟨Z1510,Z5264,Z1510,Z1510⟩,⟨Z2387,(R Z6192 u82 82),Z2387,Z2387⟩,⟨Z3203,(R Z6906 u82 82),Z3203,Z3203⟩⟩,⟨⟨Z879,Z4454,Z879,Z879⟩,⟨Z1765,Z5412,Z1765,Z1765⟩,⟨(R u113 Z2570 113),(R (R Z6360 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3455,(R Z7227 u82 82),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3703,(R (R Z7410 u24 24) u88 88),(R u65 Z227 65)⟩,⟨(R Z1127 u82 82),(R Z4767 u126 126),(R Z1127 u82 82),(R Z1127 u82 82)⟩,⟨Z2075,(R (R (R Z5757 u36 36) u38 38) u102 102),Z2075,Z2075⟩,⟨(R u127 Z2834 127),Z6547,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z450 65),Z3882,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u65 Z450 65)⟩,⟨Z1395,(R (R Z5156 u36 36) u126 126),Z1395,Z1395⟩,⟨(R Z2236 u108 108),(R Z5996 u68 68),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u127 (R u124 Z3050 124) 127),(R (R Z6748 u68 68) u82 82),(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4234,(R Z7759 u108 108),(R u15 Z726 15)⟩,⟨(R (R Z1548 u90 90) u126 126),(R (R (R Z5284 u38 38) u102 102) u126 126),(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨Z2454,(R (R Z6216 u82 82) u108 108),Z2454,Z2454⟩,⟨(R u127 Z3255 127),(R (R Z6956 u24 24) u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z963,Z4502,Z963,Z963⟩,⟨Z1814,(R (R (R Z5523 u38 38) u90 90) u102 102),Z1814,Z1814⟩,⟨(R u113 Z2623 113),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3506,(R Z7254 u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3582,(R Z7288 u82 82),(R u65 Z23 65)⟩,⟨(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R Z4590 u38 38) u102 102),(R (R (R Z1019 u68 68) u82 82) u88 88),(R (R (R Z1019 u68 68) u82 82) u88 88)⟩,⟨Z1911,(R Z5562 u90 90),Z1911,Z1911⟩,⟨(R u124 Z2687 124),Z6414,(R u124 Z2687 124),(R u124 Z2687 124)⟩⟩,⟨⟨Z294,Z3760,(R (R (R Z7507 u24 24) u88 88) u108 108),Z294⟩,⟨Z1254,(R (R Z4850 u38 38) u102 102),Z1254,Z1254⟩,⟨Z2113,(R (R Z5793 u38 38) u102 102),Z2113,Z2113⟩,⟨Z2891,Z6590,Z2891,Z2891⟩⟩,⟨⟨(R u79 Z557 79),Z4030,Z7604,(R u79 Z557 79)⟩,⟨Z1465,Z5200,Z1465,Z1465⟩,⟨Z2329,(R (R Z6048 u24 24) u88 88),Z2329,Z2329⟩,⟨Z3124,(R (R (R Z6796 u24 24) u68 68) u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z755 79),Z4356,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1645,(R Z5342 u36 36),Z1645,Z1645⟩,⟨(R u113 Z2525 113),(R Z6276 u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3300 127),(R Z7185 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3635,(R (R Z7318 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z1063,Z4636,Z1063,Z1063⟩,⟨Z2007,(R Z5662 u126 126),Z2007,Z2007⟩,⟨(R u113 Z2732 113),Z6487,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u79 Z343 79),Z3811,(R (R Z7523 u24 24) u88 88),(R u79 Z343 79)⟩,⟨Z1301,Z5069,Z1301,Z1301⟩,⟨Z2144,Z5823,Z2144,Z2144⟩,⟨(R u113 Z2940 113),Z6631,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4153 u38 38) u102 102),(R Z7673 u108 108),(R u79 Z658 79)⟩,⟨Z1496,(R (R Z5234 u90 90) u126 126),Z1496,Z1496⟩,⟨Z2358,Z6091,Z2358,Z2358⟩,⟨Z3184,(R Z6836 u68 68),Z3184,Z3184⟩⟩,⟨⟨(R u79 Z793 79),Z4424,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R (R Z5383 u38 38) u102 102),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2542 49),Z6328,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3373,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3680,Z7384,(R Z164 u36 36)⟩,⟨Z1093,(R Z4708 u126 126),Z1093,Z1093⟩,⟨Z2050,(R (R Z5718 u38 38) u102 102),Z2050,Z2050⟩,⟨(R (R Z2800 u102 102) u126 126),Z6520,(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩⟩,⟨⟨Z406,Z3849,(R (R Z7542 u24 24) u88 88),Z406⟩,⟨Z1369,(R (R Z5114 u90 90) u126 126),Z1369,Z1369⟩,⟨Z2189,(R Z5968 u68 68),Z2189,Z2189⟩,⟨(R Z2989 u60 60),(R Z6679 u108 108),(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z706,(R Z4200 u90 90),(R Z7725 u108 108),Z706⟩,⟨Z1514,(R Z5270 u36 36),Z1514,Z1514⟩,⟨(R (R Z2398 u102 102) u126 126),(R Z6198 u82 82),(R (R Z2398 u102 102) u126 126),(R (R Z2398 u102 102) u126 126)⟩,⟨(R u63 Z3237 63),(R Z6911 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z889,(R Z4468 u126 126),Z889,Z889⟩,⟨(R Z1788 u36 36),(R (R Z5455 u38 38) u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2593 u82 82),(R (R Z6366 u24 24) u88 88),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3462,(R Z7236 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3725,Z7484,(R u65 Z238 65)⟩,⟨(R Z1153 u24 24),(R (R Z4775 u38 38) u102 102),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2079 u102 102),(R Z5762 u36 36),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u127 Z2846 127),Z6556,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u74 Z492 74),Z3907,(R (R Z7562 u24 24) u88 88),(R u74 Z492 74)⟩,⟨(R (R Z1418 u12 12) u60 60),(R (R Z5160 u38 38) u102 102),(R (R Z1418 u12 12) u60 60),(R (R Z1418 u12 12) u60 60)⟩,⟨Z2241,(R Z6007 u68 68),Z2241,Z2241⟩,⟨(R u127 Z3061 127),(R (R Z6754 u68 68) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4244,Z7768,(R u15 Z735 15)⟩,⟨(R (R Z1552 u90 90) u126 126),(R Z5297 u126 126),(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨Z2494,(R Z6223 u82 82),Z2494,Z2494⟩,⟨(R u127 Z3259 127),Z6986,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z967,(R (R Z4517 u38 38) u102 102),Z967,Z967⟩,⟨Z1847,(R (R (R Z5533 u38 38) u90 90) u102 102),Z1847,Z1847⟩,⟨(R u113 Z2634 113),(R (R Z6388 u24 24) u88 88),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,(R Z7258 u82 82),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3594,(R (R Z7293 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z1023,(R (R Z4600 u38 38) u102 102),Z1023,Z1023⟩,⟨(R Z1919 u102 102),(R Z5569 u90 90),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u124 Z2691 124),(R Z6431 u108 108),(R u124 Z2691 124),(R u124 Z2691 124)⟩⟩,⟨⟨(R Z298 u102 102),Z3764,(R (R Z7511 u24 24) u88 88),(R Z298 u102 102)⟩,⟨(R Z1282 u90 90),(R Z4861 u36 36),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2122,(R (R Z5798 u38 38) u102 102),Z2122,Z2122⟩,⟨Z2906,Z6598,Z2906,Z2906⟩⟩,⟨⟨Z618,(R Z4046 u126 126),Z7627,Z618⟩,⟨Z1478,Z5204,Z1478,Z1478⟩,⟨Z2340,Z6059,Z2340,Z2340⟩,⟨(R u63 Z3128 63),(R (R (R Z6800 u24 24) u68 68) u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4386 u38 38) u90 90) u102 102),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1656 u88 88),(R (R Z5354 u38 38) u102 102),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2529 113),(R (R Z6294 u24 24) u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3323,(R Z7192 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3642,Z7340,(R u74 (R u65 Z70 65) 74)⟩,⟨Z1070,Z4656,Z1070,Z1070⟩,⟨Z2015,(R (R Z5672 u38 38) u102 102),Z2015,Z2015⟩,⟨(R u113 Z2743 113),Z6497,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z353,Z3817,(R (R Z7527 u24 24) u88 88),Z353⟩,⟨(R Z1311 u10 10),(R Z5078 u36 36),(R Z1311 u10 10),(R Z1311 u10 10)⟩,⟨Z2153,(R Z5834 u126 126),Z2153,Z2153⟩,⟨(R u113 Z2952 113),(R Z6655 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z671,Z4158,Z7687,Z671⟩,⟨Z1501,Z5243,Z1501,Z1501⟩,⟨Z2367,(R Z6176 u82 82),Z2367,Z2367⟩,⟨Z3194,(R Z6865 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R Z4436 u38 38) u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1737 u38 38),(R (R Z5387 u38 38) u102 102),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2546 49),Z6344,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3392,(R Z7215 u82 82),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z194,Z3688,(R (R Z7399 u24 24) u88 88),Z194⟩,⟨Z1110,(R Z4720 u126 126),Z1110,Z1110⟩,⟨Z2061,(R (R Z5722 u38 38) u102 102),Z2061,Z2061⟩,⟨(R (R Z2804 u102 102) u126 126),Z6534,(R (R Z2804 u102 102) u126 126),(R (R Z2804 u102 102) u126 126)⟩⟩,⟨⟨(R Z429 u10 10),Z3868,(R (R Z7548 u24 24) u88 88),(R Z429 u10 10)⟩,⟨Z1381,(R Z5137 u126 126),Z1381,Z1381⟩,⟨Z2197,(R (R (R Z5976 u24 24) u68 68) u88 88),Z2197,Z2197⟩,⟨(R u124 Z3005 124),Z6695,(R u124 Z3005 124),(R u124 Z3005 124)⟩⟩,⟨⟨(R u74 Z710 74),Z4210,Z7733,(R u74 Z710 74)⟩,⟨Z1518,(R Z5274 u36 36),Z1518,Z1518⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6203 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3247 63),Z6939,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z948,(R (R Z4480 u38 38) u102 102),Z948,Z948⟩,⟨Z1797,(R (R Z5477 u38 38) u102 102),Z1797,Z1797⟩,⟨(R u49 Z2597 49),(R (R Z6371 u24 24) u88 88),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3489,(R Z7245 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z249,Z3730,(R (R Z7494 u24 24) u88 88),Z249⟩,⟨Z1171,(R Z4785 u90 90),Z1171,Z1171⟩,⟨Z2083,(R (R Z5773 u36 36) u126 126),Z2083,Z2083⟩,⟨(R u127 Z2852 127),Z6563,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R u74 Z510 74) u90 90),Z3982,(R (R Z7566 u24 24) u88 88),(R (R u74 Z510 74) u90 90)⟩,⟨(R u76 Z1428 76),Z5168,(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R (R (R Z2266 u12 12) u36 36) u60 60),(R Z6018 u68 68),(R (R (R Z2266 u12 12) u36 36) u60 60),(R (R (R Z2266 u12 12) u36 36) u60 60)⟩,⟨(R u124 Z3101 124),(R (R (R Z6765 u24 24) u68 68) u88 88),(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨(R u79 Z743 79),Z4262,Z7793,(R u79 Z743 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5309 u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2503 u108 108),(R Z6230 u82 82),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3264,Z6992,Z3264,Z3264⟩⟩,⟨⟨Z973,Z4522,Z973,Z973⟩,⟨(R (R Z1866 u68 68) u108 108),(R (R Z5543 u36 36) u90 90),(R (R Z1866 u68 68) u108 108),(R (R Z1866 u68 68) u108 108)⟩,⟨Z2647,(R (R Z6394 u24 24) u88 88),Z2647,Z2647⟩,⟨Z3539,(R Z7266 u82 82),Z3539,Z3539⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3564,(R Z7275 u82 82),(R u1 Z8 1)⟩,⟨Z984,(R (R (R Z4556 u36 36) u38 38) u102 102),Z984,Z984⟩,⟨Z1885,(R (R (R Z5550 u36 36) u90 90) u126 126),Z1885,Z1885⟩,⟨(R (R Z2673 u36 36) u60 60),(R (R Z6400 u24 24) u88 88),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩⟩,⟨⟨Z275,Z3745,(R (R Z7500 u24 24) u88 88),Z275⟩,⟨Z1181,Z4796,Z1181,Z1181⟩,⟨Z2104,(R Z5780 u36 36),Z2104,Z2104⟩,⟨(R Z2881 u24 24),Z6572,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4002,Z7576,(R u79 (R u76 Z543 76) 79)⟩,⟨(R u124 (R u76 Z1439 76) 124),Z5193,(R u124 (R u76 Z1439 76) 124),(R u124 (R u76 Z1439 76) 124)⟩,⟨Z2303,(R Z6026 u68 68),Z2303,Z2303⟩,⟨(R u124 Z3115 124),(R Z6776 u68 68),(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨(R u79 Z748 79),Z4290,(R Z7833 u108 108),(R u79 Z748 79)⟩,⟨Z1606,(R (R Z5330 u36 36) u90 90),Z1606,Z1606⟩,⟨(R u49 Z2511 49),(R (R Z6240 u24 24) u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3273 63),Z7031,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3616,(R (R Z7309 u24 24) u88 88),(R u65 Z32 65)⟩,⟨Z1048,(R (R Z4610 u38 38) u102 102),Z1048,Z1048⟩,⟨Z1978,(R (R (R Z5608 u36 36) u38 38) u102 102),Z1978,Z1978⟩,⟨(R u49 Z2706 49),Z6443,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3774,(R (R Z7516 u24 24) u88 88),(R u15 Z320 15)⟩,⟨Z1289,Z5057,Z1289,Z1289⟩,⟨Z2135,(R (R (R Z5806 u38 38) u102 102) u126 126),Z2135,Z2135⟩,⟨(R Z2911 u88 88),(R Z6611 u108 108),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4136 u90 90),Z7640,(R u15 Z631 15)⟩,⟨Z1483,(R (R Z5213 u38 38) u102 102),Z1483,Z1483⟩,⟨Z2347,Z6071,Z2347,Z2347⟩,⟨(R u127 Z3163 127),(R (R (R Z6805 u24 24) u68 68) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4406 u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5369,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),Z6310,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3328,(R (R (R Z7204 u24 24) u82 82) u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3651,Z7350,(R u65 Z126 65)⟩,⟨Z1076,Z4680,Z1076,Z1076⟩,⟨Z2027,Z5683,Z2027,Z2027⟩,⟨Z2755,Z6510,Z2755,Z2755⟩⟩,⟨⟨Z383,Z3830,(R (R (R Z7534 u24 24) u88 88) u108 108),Z383⟩,⟨Z1351,(R (R Z5093 u38 38) u102 102),Z1351,Z1351⟩,⟨(R u74 Z2171 74),(R Z5859 u126 126),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z2961,Z6663,Z2961,Z2961⟩⟩,⟨⟨(R Z693 u10 10),Z4174,Z7697,(R Z693 u10 10)⟩,⟨Z1507,(R (R Z5259 u38 38) u102 102),Z1507,Z1507⟩,⟨Z2375,(R Z6184 u82 82),Z2375,Z2375⟩,⟨Z3200,(R Z6880 u68 68),Z3200,Z3200⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4448,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1761 u102 102),(R Z5402 u126 126),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u49 Z2551 49),(R (R Z6355 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3403,(R Z7221 u82 82),Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3697,(R (R Z7407 u24 24) u88 88),(R u65 Z221 65)⟩,⟨(R (R Z1124 u82 82) u88 88),(R (R Z4759 u38 38) u102 102),(R (R Z1124 u82 82) u88 88),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2066,(R (R (R Z5754 u36 36) u38 38) u102 102),Z2066,Z2066⟩,⟨(R u63 Z2814 63),Z6543,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z446 65),Z3879,(R (R Z7554 u24 24) u88 88),(R u65 Z446 65)⟩,⟨Z1392,(R Z5147 u126 126),Z1392,Z1392⟩,⟨Z2230,(R Z5991 u68 68),Z2230,Z2230⟩,⟨(R u63 Z3037 63),(R (R (R Z6717 u24 24) u68 68) u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u74 Z716 74),(R (R Z4219 u38 38) u102 102),(R Z7754 u108 108),(R u74 Z716 74)⟩,⟨Z1534,(R (R Z5280 u38 38) u102 102),Z1534,Z1534⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6212 u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3252 127),(R (R Z6952 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z960,Z4494,Z960,Z960⟩,⟨Z1808,(R Z5514 u90 90),Z1808,Z1808⟩,⟨(R u49 Z2610 49),(R (R Z6378 u24 24) u88 88),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3498,(R Z7251 u82 82),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3578,(R Z7282 u82 82),(R u65 Z20 65)⟩,⟨(R Z992 u24 24),(R Z4574 u36 36),(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z1894 u38 38),(R (R (R Z5555 u38 38) u90 90) u102 102),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u124 Z2682 124),Z6410,(R u124 Z2682 124),(R u124 Z2682 124)⟩⟩,⟨⟨Z285,Z3756,(R (R Z7504 u24 24) u88 88),Z285⟩,⟨Z1241,(R (R (R Z4817 u38 38) u90 90) u102 102),Z1241,Z1241⟩,⟨Z2109,(R (R Z5790 u38 38) u102 102),Z2109,Z2109⟩,⟨(R Z2885 u24 24),(R Z6584 u108 108),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u79 Z551 79),Z4018,Z7587,(R u79 Z551 79)⟩,⟨Z1455,Z5197,Z1455,Z1455⟩,⟨Z2326,Z6043,Z2326,Z2326⟩,⟨(R u124 (R Z3121 u108 108) 124),(R (R (R Z6793 u24 24) u68 68) u88 88),(R u124 (R Z3121 u108 108) 124),(R u124 (R Z3121 u108 108) 124)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4334 u38 38) u102 102),Z7850,(R u79 Z752 79)⟩,⟨(R Z1630 u24 24),(R Z5337 u90 90),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2518 49),Z6260,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 (R u124 Z3297 124) 127),(R Z7179 u82 82),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3620,(R (R (R Z7315 u24 24) u88 88) u108 108),(R u1 Z38 1)⟩,⟨Z1057,Z4626,Z1057,Z1057⟩,⟨Z2002,Z5639,Z2002,Z2002⟩,⟨(R u49 Z2719 49),Z6464,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u79 Z335 79),Z3799,(R (R Z7520 u24 24) u88 88),(R u79 Z335 79)⟩,⟨Z1295,(R (R Z5064 u38 38) u102 102),Z1295,Z1295⟩,⟨Z2139,(R (R (R Z5813 u38 38) u102 102) u126 126),Z2139,Z2139⟩,⟨(R u49 Z2926 49),Z6619,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u79 Z647 79),Z4144,Z7648,(R u79 Z647 79)⟩,⟨Z1493,(R (R (R Z5226 u38 38) u90 90) u102 102),Z1493,Z1493⟩,⟨Z2352,(R Z6083 u108 108),Z2352,Z2352⟩,⟨(R Z3175 u126 126),(R Z6818 u68 68),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R (R Z4419 u90 90) u126 126),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5378 u36 36),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),Z6316,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3357,(R (R (R Z7208 u24 24) u82 82) u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3666,Z7361,(R u65 Z130 65)⟩,⟨Z1084,Z4696,Z1084,Z1084⟩,⟨Z2038,(R Z5712 u36 36),Z2038,Z2038⟩,⟨(R Z2778 u38 38),(R Z6516 u108 108),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z403 u88 88),Z3843,(R (R Z7538 u24 24) u88 88),(R Z403 u88 88)⟩,⟨Z1361,(R (R (R Z5106 u38 38) u90 90) u102 102),Z1361,Z1361⟩,⟨(R u74 Z2181 74),(R (R Z5962 u68 68) u82 82),(R u74 Z2181 74),(R u74 Z2181 74)⟩,⟨Z2984,(R Z6675 u108 108),Z2984,Z2984⟩⟩,⟨⟨(R u74 Z703 74),(R Z4188 u126 126),(R Z7718 u108 108),(R u74 Z703 74)⟩,⟨Z1511,(R Z5267 u126 126),Z1511,Z1511⟩,⟨(R (R Z2395 u102 102) u126 126),(R Z6194 u82 82),(R (R Z2395 u102 102) u126 126),(R (R Z2395 u102 102) u126 126)⟩,⟨(R u63 Z3232 63),(R Z6907 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z885,Z4456,Z885,Z885⟩,⟨Z1783,(R Z5414 u126 126),Z1783,Z1783⟩,⟨(R u113 Z2572 113),(R (R Z6362 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3456,(R Z7228 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3704,Z7440,(R u65 Z232 65)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4768,(R (R Z1128 u82 82) u88 88),(R (R Z1128 u82 82) u88 88)⟩,⟨Z2076,(R (R (R Z5758 u36 36) u38 38) u102 102),Z2076,Z2076⟩,⟨(R u127 Z2837 127),Z6548,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z452 65),Z3884,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u65 Z452 65)⟩,⟨Z1396,(R (R Z5157 u38 38) u102 102),Z1396,Z1396⟩,⟨(R Z2237 u108 108),(R Z5998 u68 68),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u127 (R u124 Z3051 124) 127),(R (R (R (R Z6750 u24 24) u68 68) u82 82) u88 88),(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩⟩,⟨⟨(R u15 Z730 15),Z4238,(R Z7762 u108 108),(R u15 Z730 15)⟩,⟨(R (R Z1549 u90 90) u126 126),Z5288,(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨Z2465,(R Z6219 u82 82),Z2465,Z2465⟩,⟨(R u127 Z3256 127),(R (R Z6957 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z964,(R Z4510 u126 126),Z964,Z964⟩,⟨Z1815,(R Z5525 u90 90),Z1815,Z1815⟩,⟨(R u113 Z2624 113),(R (R (R Z6383 u24 24) u88 88) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3510,(R Z7255 u82 82),Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3589,(R Z7289 u82 82),(R u65 Z24 65)⟩,⟨(R (R Z1020 u68 68) u82 82),(R (R Z4592 u38 38) u102 102),(R (R Z1020 u68 68) u82 82),(R (R Z1020 u68 68) u82 82)⟩,⟨Z1912,(R Z5566 u90 90),Z1912,Z1912⟩,⟨(R u124 Z2688 124),Z6416,(R u124 Z2688 124),(R u124 Z2688 124)⟩⟩,⟨⟨(R Z295 u102 102),Z3761,(R (R Z7508 u24 24) u88 88),(R Z295 u102 102)⟩,⟨Z1261,Z4855,Z1261,Z1261⟩,⟨Z2115,(R (R (R Z5795 u38 38) u102 102) u126 126),Z2115,Z2115⟩,⟨Z2896,Z6591,Z2896,Z2896⟩⟩,⟨⟨(R u76 (R u74 Z594 74) 76),Z4034,(R Z7613 u108 108),(R u76 (R u74 Z594 74) 76)⟩,⟨Z1469,Z5201,Z1469,Z1469⟩,⟨Z2330,Z6051,Z2330,Z2330⟩,⟨(R u63 Z3125 63),(R (R (R Z6797 u24 24) u68 68) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z757 79),(R Z4374 u90 90),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1653 u88 88),(R (R Z5343 u38 38) u102 102),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2526 113),Z6280,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3317,(R Z7186 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3637,(R (R Z7319 u24 24) u88 88),(R u1 Z45 1)⟩,⟨Z1064,Z4638,Z1064,Z1064⟩,⟨Z2009,(R (R (R Z5663 u36 36) u38 38) u102 102),Z2009,Z2009⟩,⟨(R u113 Z2733 113),Z6494,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u79 Z344 79),Z3813,(R (R Z7524 u24 24) u88 88),(R u79 Z344 79)⟩,⟨Z1303,(R Z5072 u126 126),Z1303,Z1303⟩,⟨Z2147,Z5824,Z2147,Z2147⟩,⟨(R u113 Z2943 113),(R Z6635 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4154 u38 38) u102 102),Z7674,(R u79 Z659 79)⟩,⟨Z1497,(R Z5237 u36 36),Z1497,Z1497⟩,⟨Z2360,Z6095,Z2360,Z2360⟩,⟨Z3185,(R Z6842 u68 68),Z3185,Z3185⟩⟩,⟨⟨(R u79 Z794 79),Z4426,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R (R Z5384 u38 38) u102 102),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2543 49),(R Z6332 u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3375,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3682,Z7392,(R (R Z165 u12 12) u36 36)⟩,⟨Z1094,Z4710,Z1094,Z1094⟩,⟨(R (R Z2051 u36 36) u38 38),(R (R Z5719 u38 38) u102 102),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R Z2801 u126 126),Z6522,(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨(R u1 Z421 1),Z3854,(R (R Z7544 u24 24) u88 88),(R u1 Z421 1)⟩,⟨Z1371,(R (R Z5118 u38 38) u102 102),Z1371,Z1371⟩,⟨Z2191,(R Z5970 u68 68),Z2191,Z2191⟩,⟨Z2990,(R Z6683 u108 108),Z2990,Z2990⟩⟩,⟨⟨Z707,Z4202,(R Z7726 u108 108),Z707⟩,⟨Z1515,(R Z5271 u36 36),Z1515,Z1515⟩,⟨(R (R Z2399 u102 102) u126 126),(R Z6199 u82 82),(R (R Z2399 u102 102) u126 126),(R (R Z2399 u102 102) u126 126)⟩,⟨(R u63 Z3238 63),(R Z6913 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z917,Z4470,Z917,Z917⟩,⟨(R Z1789 u36 36),(R (R (R Z5464 u36 36) u38 38) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2594,(R (R Z6367 u24 24) u88 88),Z2594,Z2594⟩,⟨Z3464,(R Z7237 u82 82),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3726,(R (R Z7489 u24 24) u88 88),(R u65 Z239 65)⟩,⟨(R Z1154 u24 24),Z4776,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2080 u102 102),(R Z5768 u36 36),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R u127 Z2847 127),Z6558,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u76 (R u74 Z496 74) 76),Z3927,(R (R Z7563 u24 24) u88 88),(R u76 (R u74 Z496 74) 76)⟩,⟨Z1425,(R (R Z5161 u38 38) u102 102),Z1425,Z1425⟩,⟨Z2243,(R (R Z6011 u68 68) u108 108),Z2243,Z2243⟩,⟨(R u127 Z3062 127),(R (R Z6757 u68 68) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4250 u126 126),Z7775,(R u15 Z739 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5299,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2495,(R Z6226 u82 82),Z2495,Z2495⟩,⟨(R u127 Z3260 127),(R Z6987 u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z969,(R (R Z4518 u38 38) u102 102),Z969,Z969⟩,⟨Z1850,(R Z5538 u90 90),Z1850,Z1850⟩,⟨(R u113 Z2635 113),(R (R Z6390 u24 24) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3525,(R Z7259 u82 82),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3595,Z7296,(R u65 Z28 65)⟩,⟨Z1025,(R (R Z4602 u38 38) u102 102),Z1025,Z1025⟩,⟨(R Z1920 u102 102),(R (R Z5571 u90 90) u126 126),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2692,(R Z6432 u108 108),Z2692,Z2692⟩⟩,⟨⟨(R Z299 u102 102),Z3765,(R (R Z7512 u24 24) u88 88),(R Z299 u102 102)⟩,⟨(R Z1283 u90 90),(R (R Z4868 u38 38) u102 102),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2130,(R (R Z5799 u38 38) u102 102),Z2130,Z2130⟩,⟨(R Z2907 u88 88),Z6600,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u15 Z619 15),Z4122,Z7629,(R u15 Z619 15)⟩,⟨Z1479,Z5205,Z1479,Z1479⟩,⟨Z2342,Z6062,Z2342,Z2342⟩,⟨(R u63 Z3136 63),(R (R (R (R Z6801 u24 24) u68 68) u88 88) u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u15 Z766 15),(R (R (R Z4388 u38 38) u90 90) u102 102),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1657 u88 88),(R Z5363 u36 36),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2530 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3324,(R Z7195 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3644,Z7343,Z88⟩,⟨Z1071,Z4658,Z1071,Z1071⟩,⟨Z2016,(R (R Z5673 u38 38) u102 102),Z2016,Z2016⟩,⟨(R u113 Z2744 113),Z6498,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z364,Z3823,(R (R Z7528 u24 24) u88 88),Z364⟩,⟨Z1341,(R (R Z5079 u38 38) u102 102),Z1341,Z1341⟩,⟨Z2167,Z5839,Z2167,Z2167⟩,⟨(R u113 Z2953 113),(R Z6656 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z679,Z4164,Z7688,Z679⟩,⟨Z1502,Z5247,Z1502,Z1502⟩,⟨(R Z2369 u38 38),(R (R (R Z6177 u24 24) u82 82) u88 88),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3195,(R Z6866 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4438,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1752,(R (R (R Z5389 u38 38) u102 102) u126 126),Z1752,Z1752⟩,⟨(R u49 Z2547 49),(R (R Z6350 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3393,(R Z7216 u82 82),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3690,(R (R Z7400 u24 24) u88 88),(R u1 Z200 1)⟩,⟨Z1111,(R Z4726 u126 126),Z1111,Z1111⟩,⟨Z2062,(R (R (R Z5724 u38 38) u102 102) u126 126),Z2062,Z2062⟩,⟨(R (R Z2805 u102 102) u126 126),Z6535,(R (R Z2805 u102 102) u126 126),(R (R Z2805 u102 102) u126 126)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3873,(R (R Z7549 u24 24) u88 88),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1382,(R Z5138 u36 36),Z1382,Z1382⟩,⟨Z2198,(R Z5978 u68 68),Z2198,Z2198⟩,⟨(R (R Z3016 u90 90) u126 126),Z6696,(R (R Z3016 u90 90) u126 126),(R (R Z3016 u90 90) u126 126)⟩⟩,⟨⟨Z712,(R Z4214 u36 36),Z7735,Z712⟩,⟨Z1519,(R (R Z5276 u36 36) u126 126),Z1519,Z1519⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6204 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3248 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z949,Z4482,Z949,Z949⟩,⟨Z1798,(R (R Z5478 u38 38) u102 102),Z1798,Z1798⟩,⟨(R u49 Z2598 49),(R (R Z6372 u24 24) u88 88),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3491,(R Z7246 u82 82),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z258,Z3733,(R (R (R Z7496 u24 24) u88 88) u108 108),Z258⟩,⟨(R Z1176 u88 88),Z4786,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2084,(R Z5774 u36 36),Z2084,Z2084⟩,⟨Z2855,Z6564,Z2855,Z2855⟩⟩,⟨⟨Z512,Z3984,Z7567,Z512⟩,⟨(R u124 Z1429 124),Z5179,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R (R (R Z2267 u12 12) u36 36) u60 60),(R Z6019 u68 68),(R (R (R Z2267 u12 12) u36 36) u60 60),(R (R (R Z2267 u12 12) u36 36) u60 60)⟩,⟨(R u124 Z3106 124),(R Z6767 u68 68),(R u124 Z3106 124),(R u124 Z3106 124)⟩⟩,⟨⟨(R u79 Z744 79),Z4266,Z7807,(R u79 Z744 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5313 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2504,(R Z6232 u82 82),Z2504,Z2504⟩,⟨(R u63 Z3266 63),Z6995,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z974,Z4534,Z974,Z974⟩,⟨(R (R Z1868 u68 68) u108 108),(R (R Z5544 u36 36) u90 90),(R (R Z1868 u68 68) u108 108),(R (R Z1868 u68 68) u108 108)⟩,⟨(R (R Z2668 u36 36) u60 60),(R (R Z6395 u24 24) u88 88),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3540,(R Z7268 u82 82),Z3540,Z3540⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33152 ok33152)
