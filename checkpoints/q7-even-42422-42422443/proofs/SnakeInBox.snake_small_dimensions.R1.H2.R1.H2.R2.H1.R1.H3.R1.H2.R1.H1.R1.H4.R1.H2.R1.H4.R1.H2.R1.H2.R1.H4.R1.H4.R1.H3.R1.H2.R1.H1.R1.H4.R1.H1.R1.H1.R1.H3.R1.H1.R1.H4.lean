import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s30372 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 13086752803) (lf 127555697705016) (lf 57349)) (node (lf 6509830161) (lf 774704900767711256) (lf 6509830161) (lf 6509830161)) (node (lf 7315480645) (lf 1135009369000935482) (lf 7315480645) (lf 7315480645)) (node (lf 1153054011731837160) (lf 8117315064743311228936) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 9731907717) (lf 1134996726765027356) (lf 945870283305795640) (lf 9731907717)) (node (lf 33538124898317) (lf 7600833263271384809500) (lf 33538124898317) (lf 33538124898317)) (node (lf 12618104422856248573974) (lf 882782499154460684) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 68727329235005) (lf 7453313345080875483148) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1224996691971768328) (lf 1135014320159031342) (lf 9003056058540317540434) (lf 1224996691971768328)) (node (lf 33538661720085) (lf 810740298346299432) (lf 33538661720085) (lf 33538661720085)) (node (lf 1990885) (lf 909820589593149482) (lf 1990885) (lf 1990885)) (node (lf 3490065) (lf 7748515297854340235284) (lf 3490065) (lf 3490065))) (node (node (lf 3959660571) (lf 138551552344160) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311917) (lf 6862999539014284247086) (lf 68723839311917) (lf 68723839311917)) (node (lf 1908905) (lf 1062972120760156228) (lf 1908905) (lf 1908905)) (node (lf 3162443) (lf 990899676335603748) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1597579) (lf 107212047908880) (lf 120959433146436) (lf 1597579)) (node (lf 1368103) (lf 810742494416699416) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 138546787385408) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16309182643) (lf 8560117987306438590472) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 107213658701864) (lf 990902974870536252) (lf 1155085)) (node (lf 129753983303820) (lf 8855247889082935050268) (lf 129753983303820) (lf 129753983303820)) (node (lf 53332555817045) (lf 1004410478975811604) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606975708) (lf 9002920912068589207564) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 5570224147) (lf 1135014320561684532) (lf 5570224147) (lf 5570224147)) (node (lf 101167016493206) (lf 9298086847040151207976) (lf 101167016493206) (lf 101167016493206)) (node (lf 7047258181) (lf 14966997074) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 8560235087493820203028) (lf 3473695) (lf 3473695))) (node (node (lf 33537050976269) (lf 702640713149677584) (lf 33537050976269) (lf 33537050976269)) (node (lf 581699) (lf 1080959575597252654) (lf 581699) (lf 581699)) (node (lf 7584194661) (lf 990902975072010314) (lf 7584194661) (lf 7584194661)) (node (lf 3424597) (lf 1099005860212703268) (lf 3424597) (lf 3424597)))) (node (node (node (lf 13221568645) (lf 107214061027352) (lf 16376266868) (lf 13221568645)) (node (lf 57727112241161) (lf 98962489376792) (lf 57727112241161) (lf 57727112241161)) (node (lf 16174948497) (lf 138546787385430) (lf 16174948497) (lf 16174948497)) (node (lf 139104664461493) (lf 8560280116893024223240) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 95118293082253) (lf 927836092177694764) (lf 945870284111102020) (lf 95118293082253)) (node (lf 1071952929991475342) (lf 85768350105628) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8389369941) (lf 101161445556260) (lf 8389369941) (lf 8389369941)) (node (lf 2056415) (lf 7231871355800711905300) (lf 2056415) (lf 2056415))) (node (node (lf 15944596496389) (lf 13086933056) (lf 15944596496389) (lf 15944596496389)) (node (lf 33539064487979) (lf 9297942734051098345516) (lf 33539064487979) (lf 33539064487979)) (node (lf 7449944167) (lf 1062972119552196658) (lf 7449944167) (lf 7449944167)) (node (lf 3309867) (lf 114360618139684) (lf 3309867) (lf 3309867))) (node (node (lf 990879889489084564) (lf 774698305040252944) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 12027736550504384708614) (lf 98961684168756) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1135037413930598572) (lf 1062970465587028060) (lf 1135037413930598572) (lf 1135037413930598572)) (node (lf 3539297) (lf 1044949473900167206) (lf 3539297) (lf 3539297)))) (node (node (node (lf 13356032135) (lf 138551552344088) (lf 9002920932959310135346) (lf 13356032135)) (node (lf 90068884532266470469812234) (lf 138546787385368) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089990970752647314) (lf 882780300131205128) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255135803) (lf 93467883945996) (lf 8255135803) (lf 8255135803))) (node (node (lf 9731956871) (lf 95661806960675) (lf 9003002008747719229510) (lf 9731956871)) (node (lf 33538930286643) (lf 774711501327269928) (lf 33538930286643) (lf 33538930286643)) (node (lf 778319) (lf 134155384815652) (lf 778319) (lf 778319)) (node (lf 3219847) (lf 801722101559345172) (lf 3219847) (lf 3219847))) (node (node (lf 1237015) (lf 119859854393428) (lf 1237015) (lf 1237015)) (node (lf 137451504222362) (lf 927836086473326636) (lf 137451504222362) (lf 137451504222362)) (node (lf 13282160193960349040680) (lf 111057050353724) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3375425) (lf 882803388063301668) (lf 3375425) (lf 3375425))) (node (node (lf 1826977) (lf 8855247882485865283600) (lf 1826977) (lf 1826977)) (node (lf 1712265) (lf 981883681256456244) (lf 1712265) (lf 1712265)) (node (lf 16040714415) (lf 8117233999950018412552) (lf 16040714415) (lf 16040714415)) (node (lf 3539313) (lf 945870282366271530) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 77978150488493595035746308) (lf 756694357259911184) (lf 13288128572) (lf 77978150488493595035746308)) (node (lf 319523) (lf 85767544340504) (lf 319523) (lf 319523)) (node (lf 7315480589) (lf 1135009369001033786) (lf 7315480589) (lf 7315480589)) (node (lf 1153054011597586640) (lf 6567806576947399835656) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 1812045835) (lf 783718705078321192) (lf 1098992670636671032) (lf 1812045835)) (node (lf 59927477723173) (lf 774704904257503260) (lf 59927477723173) (lf 59927477723173)) (node (lf 104576584825608357357895706) (lf 122609506287628) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 909804095509331980) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114908697043081) (lf 98966985769012) (lf 114908697043081) (lf 114908697043081)) (node (lf 101716973740181) (lf 837761895305265192) (lf 101716973740181) (lf 101716973740181)) (node (lf 1990887) (lf 14966734898) (lf 1990887) (lf 1990887)) (node (lf 3293461) (lf 9002893894868871446548) (lf 3293461) (lf 3293461))) (node (node (lf 6107127819) (lf 79169132363792) (lf 6107127819) (lf 6107127819)) (node (lf 68723570810909) (lf 8855247898978539700270) (lf 68723570810909) (lf 68723570810909)) (node (lf 7181262891) (lf 114362497622086) (lf 7181262891) (lf 7181262891)) (node (lf 3457357) (lf 990902974870536228) (lf 3457357) (lf 3457357)))) (node (node (node (lf 872488965) (lf 981891930814890000) (lf 13960265798) (lf 872488965)) (node (lf 11342766215) (lf 94564442800152) (lf 11342766215) (lf 11342766215)) (node (lf 131405666967751) (lf 1080977167783460942) (lf 131405666967751) (lf 131405666967751)) (node (lf 68727329300565) (lf 7453367386077380771848) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 24740957921293) (lf 1080956280485314600) (lf 120960238452796) (lf 24740957921293)) (node (lf 61026049810471) (lf 837755298235498524) (lf 61026049810471) (lf 61026049810471)) (node (lf 6241869909) (lf 1004413777510744084) (lf 6241869909) (lf 6241869909)) (node (lf 1056879) (lf 1098992667683880972) (lf 1056879) (lf 1056879))) (node (node (lf 10134659219) (lf 927848738104918074) (lf 10134659219) (lf 10134659219)) (node (lf 11946737814) (lf 1134999473396285480) (lf 11946737814) (lf 11946737814)) (node (lf 7315693605) (lf 15571083368) (lf 7315693605) (lf 7315693605)) (node (lf 3195173) (lf 9003001981259928535060) (lf 3195173) (lf 3195173))) (node (node (lf 85837127663781805736280076) (lf 6420223621556246741008) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1630403) (lf 1080959575597416494) (lf 1630403) (lf 1630403)) (node (lf 8389500973) (lf 122609641062482) (lf 8389500973) (lf 8389500973)) (node (lf 3391835) (lf 101166210285606) (lf 3391835) (lf 3391835)))) (node (node (node (lf 882786900221427845) (lf 10939269144) (lf 127558113624156) (lf 882786900221427845)) (node (lf 57728185999369) (lf 102260219002904) (lf 57728185999369) (lf 57728185999369)) (node (lf 63227757764691) (lf 122606687084582) (lf 63227757764691) (lf 63227757764691)) (node (lf 2007273) (lf 81373255860236) (lf 2007273) (lf 2007273))) (node (node (lf 774698310208405636) (lf 981879287706239020) (lf 8560235113882099269700) (lf 774698310208405636)) (node (lf 11289920812058490978322) (lf 981870487116922908) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 105181121531399715726983196) (lf 122608700391460) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 8658067569) (lf 936842190913880084) (lf 8658067569) (lf 8658067569))) (node (node (lf 46732801187861) (lf 13087014976) (lf 46732801187861) (lf 46732801187861)) (node (lf 32439015923739) (lf 810742496564248620) (lf 32439015923739) (lf 32439015923739)) (node (lf 7986798663) (lf 1004410481391730744) (lf 7986798663) (lf 7986798663)) (node (lf 3457325) (lf 491556) (lf 3457325) (lf 3457325))) (node (node (lf 270363) (lf 9297933711458680799248) (lf 270363) (lf 270363)) (node (lf 1035941177349128326) (lf 1080962874132135988) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 5460866824533992112136) (lf 7584211047) (lf 7584211047)) (node (lf 3309923) (lf 97867943788586) (lf 3309923) (lf 3309923)))) (node (node (node (lf 22541129293831) (lf 878296495806578716) (lf 990893079265771576) (lf 22541129293831)) (node (lf 102815948431499) (lf 6641584557038233780252) (lf 102815948431499) (lf 102815948431499)) (node (lf 64327135158341) (lf 945830694914506760) (lf 64327135158341) (lf 64327135158341)) (node (lf 16980598971) (lf 107761535320076) (lf 16980598971) (lf 16980598971))) (node (node (lf 13892706443) (lf 927837191689322542) (lf 8117513259410799607882) (lf 13892706443)) (node (lf 33538661834789) (lf 6862972514117985091624) (lf 33538661834789) (lf 33538661834789)) (node (lf 1585320401457348640) (lf 122606687060006) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 3326211) (lf 828743699323617300) (lf 3326211) (lf 3326211))) (node (node (lf 1237139) (lf 119857706909782) (lf 1237139) (lf 1237139)) (node (lf 35738222026781) (lf 94564442964012) (lf 35738222026781) (lf 35738222026781)) (node (lf 1621357445551783976) (lf 129749620613180) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3506497) (lf 114361557778468) (lf 3506497) (lf 3506497))) (node (node (lf 1237135) (lf 79170474868752) (lf 1237135) (lf 1237135)) (node (lf 1663051) (lf 1135006070466150452) (lf 1663051) (lf 1663051)) (node (lf 13577380161132323242088) (lf 801715503818375176) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3449251) (lf 107764085456946) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1335429) (lf 878297594512916496) (lf 14764703804) (lf 1335429)) (node (lf 1400995) (lf 810740295393411096) (lf 1400995) (lf 1400995)) (node (lf 7315628045) (lf 5772050496) (lf 7315628045) (lf 7315628045)) (node (lf 7852679219) (lf 107761266884616) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 837761900606865448) (lf 909834881834975292) (lf 10403029131)) (node (lf 11068532857727317475340) (lf 783712101364776988) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 121510733373595) (lf 1062972117002059788) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245789) (lf 7453367388276404027404) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 936828446616682632) (lf 107214464008244) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 101167217918100) (lf 927833887450071080) (lf 101167217918100) (lf 101167217918100)) (node (lf 1925315) (lf 14966882372) (lf 1925315) (lf 1925315)) (node (lf 3473689) (lf 7748542319452104507412) (lf 3473689) (lf 3473689))) (node (node (lf 12550643867) (lf 1134986279256260624) (lf 12550643867) (lf 12550643867)) (node (lf 516155) (lf 837765194645454894) (lf 516155) (lf 516155)) (node (lf 15906726059) (lf 990900776048754758) (lf 15906726059) (lf 15906726059)) (node (lf 3440975) (lf 127557308317732) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1409392645) (lf 1080971122617221136) (lf 120959835799626) (lf 1409392645)) (node (lf 15503515783) (lf 95661806960664) (lf 15503515783) (lf 15503515783)) (node (lf 8781650092566125297862) (lf 119853210615892) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 112434676543674628493180980) (lf 9002893888271801679880) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3020005381) (lf 1135014319756378152) (lf 1044956066809086012) (lf 3020005381)) (node (lf 91277957943849737030778894) (lf 927827290380304412) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6241869853) (lf 990873288258060308) (lf 6241869853) (lf 6241869853)) (node (lf 1007711) (lf 9932406804) (lf 1007711) (lf 1007711))) (node (node (lf 12013723795) (lf 102265520914490) (lf 12013723795) (lf 12013723795)) (node (lf 31339638497305) (lf 9298140890235679752232) (lf 31339638497305) (lf 31339638497305)) (node (lf 15906709733) (lf 1004403883919212594) (lf 15906709733) (lf 15906709733)) (node (lf 3162407) (lf 828753594659684388) (lf 3162407) (lf 3162407))) (node (node (lf 121506572230805) (lf 756683907872915472) (lf 121506572230805) (lf 121506572230805)) (node (lf 6778691653) (lf 1135002771931267118) (lf 6778691653) (lf 6778691653)) (node (lf 139104396091621) (lf 129757339058284) (lf 139104396091621) (lf 139104396091621)) (node (lf 3342685) (lf 129753513033766) (lf 3342685) (lf 3342685)))) (node (node (node (lf 4765048839) (lf 13086916632) (lf 134156257230956) (lf 4765048839)) (node (lf 127555698237606) (lf 5637668888) (lf 127555698237606) (lf 127555698237606)) (node (lf 102158438002440724053245970) (lf 666607518017028104) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 17248886969) (lf 8707529812508821061644) (lf 17248886969) (lf 17248886969))) (node (node (lf 1171471) (lf 1080958479508570156) (lf 9003002007648207601732) (lf 1171471)) (node (lf 16308936883) (lf 6420241649148895789096) (lf 16308936883) (lf 16308936883)) (node (lf 138553297944732) (lf 14966980644) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657969217) (lf 107762072190996) (lf 8657969217) (lf 8657969217))) (node (node (lf 99516339626131) (lf 138551552344128) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550600218) (lf 9297969755648862617644) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257831) (lf 122609506648120) (lf 15638257831) (lf 15638257831)) (node (lf 3162419) (lf 1703972) (lf 3162419) (lf 3162419))) (node (node (lf 221199) (lf 783705505637187600) (lf 221199) (lf 221199)) (node (lf 1908935) (lf 8855364995867386429492) (lf 1908935) (lf 1908935)) (node (lf 16175194347) (lf 7453115184498247565320) (lf 16175194347) (lf 16175194347)) (node (lf 3309929) (lf 108863060230186) (lf 3309929) (lf 3309929)))) (node (node (node (lf 9740061023700435124228) (lf 89620667170844) (lf 936856486981173304) (lf 9740061023700435124228)) (node (lf 8633913991695816810658) (lf 8043537106642709839900) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 51132995510293) (lf 1062924286098661384) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846250171) (lf 115458116829196) (lf 16846250171) (lf 16846250171))) (node (node (lf 7600842263877932630150) (lf 107214061355054) (lf 990907380701823058) (lf 7600842263877932630150)) (node (lf 64324987412517) (lf 783718700582027304) (lf 64324987412517) (lf 64324987412517)) (node (lf 843877) (lf 1004413778718703654) (lf 843877) (lf 843877)) (node (lf 3383707) (lf 936849887495389204) (lf 3383707) (lf 3383707))) (node (node (lf 31337759285257) (lf 131954482479190) (lf 31337759285257) (lf 31337759285257)) (node (lf 68723570860085) (lf 927836087681400876) (lf 68723570860085) (lf 68723570860085)) (node (lf 15638257833) (lf 1004411581708681284) (lf 15638257833) (lf 15638257833)) (node (lf 3195205) (lf 107756703416356) (lf 3195205) (lf 3195205))) (node (node (lf 2214830105) (lf 927820694518611984) (lf 2214830105) (lf 2214830105)) (node (lf 7181393995) (lf 981886979388473402) (lf 7181393995) (lf 7181393995)) (node (lf 1657395039200723048) (lf 114358336389128) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3391869) (lf 127555295051826) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 1335431) (lf 878304191582781456) (lf 108864805060676) (lf 1335431)) (node (lf 88255274414894044227608610) (lf 92365419511832) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1495254456089477132) (lf 138546787287104) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 16443662547) (lf 129751499767816) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624270987) (lf 927833887449874467) (lf 1098986069003108412) (lf 13624270987)) (node (lf 11611226252) (lf 6862999529118679597084) (lf 11611226252) (lf 11611226252)) (node (lf 9224371956933029675162) (lf 9932890132) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 9002893890470824935436) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1204243) (lf 107214464090164) (lf 1204243) (lf 1204243)) (node (lf 12416606375) (lf 1080956277062369320) (lf 12416606375) (lf 12416606375)) (node (lf 8929278100447367282850) (lf 14966931530) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3490077) (lf 945870280889876500) (lf 3490077) (lf 3490077))) (node (node (lf 12550627467) (lf 6641530507245635469328) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 95663149285422) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250155) (lf 1099000917913403462) (lf 16846250155) (lf 16846250155)) (node (lf 3195219) (lf 1044956066809085988) (lf 3195219) (lf 3195219)))) (node (node (node (lf 4630683653) (lf 107213658325016) (lf 14094565458) (lf 4630683653)) (node (lf 22542605918217) (lf 1135002771930857496) (lf 22542605918217) (lf 22542605918217)) (node (lf 8781650092016033906830) (lf 138546787385428) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104664576181) (lf 1044949471886901256) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 95117487743115) (lf 837764099630121004) (lf 936859786321412164) (lf 95117487743115)) (node (lf 96218677297294) (lf 1080949679992602652) (lf 96218677297294) (lf 96218677297294)) (node (lf 53332555767837) (lf 122606686879780) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105595) (lf 114359141695508) (lf 2105595) (lf 2105595))) (node (node (lf 14161436819) (lf 113260637044800) (lf 14161436819) (lf 14161436819)) (node (lf 1515701) (lf 6641611587432091074604) (lf 1515701) (lf 1515701)) (node (lf 15906676933) (lf 909824987639660594) (lf 15906676933) (lf 15906676933)) (node (lf 3162411) (lf 1044926379994693668) (lf 3162411) (lf 3162411))) (node (node (lf 121506840682637) (lf 9297915697060171284496) (lf 121506840682637) (lf 121506840682637)) (node (lf 56630687948871) (lf 837768493180338228) (lf 56630687948871) (lf 56630687948871)) (node (lf 1135039063399416036) (lf 1062964968028889170) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3440993) (lf 7748515307749944885286) (lf 3440993) (lf 3440993)))) (node (node (node (lf 11208351879) (lf 10939531288) (lf 909824986230259762) (lf 11208351879)) (node (lf 127555698237576) (lf 6443139096) (lf 127555698237576) (lf 127555698237576)) (node (lf 133055538421954) (lf 1004393985495842824) (lf 133055538421954) (lf 133055538421954)) (node (lf 2056315) (lf 909804095509135372) (lf 2056315) (lf 2056315))) (node (node (lf 5301739535) (lf 878300895061114926) (lf 945870284245319750) (lf 5301739535)) (node (lf 16308986035) (lf 7600833269868454576168) (lf 16308986035) (lf 16308986035)) (node (lf 1826911) (lf 122610311200804) (lf 1826911) (lf 1826911)) (node (lf 2105585) (lf 120956211920916) (lf 2105585) (lf 2105585))) (node (node (lf 98966516703378) (lf 113262784675918) (lf 98966516703378) (lf 98966516703378)) (node (lf 138001260109979) (lf 8043618180232095678508) (lf 138001260109979) (lf 138001260109979)) (node (lf 1071984270166769830) (lf 1062972119954849848) (lf 1071984270166769830) (lf 1071984270166769830)) (node (lf 3359035) (lf 15838576676) (lf 3359035) (lf 3359035))) (node (node (lf 86441664369572614215221262) (lf 6862999522521609830416) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638077637) (lf 1080962874132299828) (lf 15638077637) (lf 15638077637)) (node (lf 16040943823) (lf 6789068426640514777096) (lf 16040943823) (lf 16040943823)) (node (lf 3408241) (lf 127554758180906) (lf 3408241) (lf 3408241)))) (node (node (node (lf 92918464454791) (lf 89620667432988) (lf 8117459206319666413624) (lf 92918464454791)) (node (lf 1417261) (lf 6420241642551826022428) (lf 1417261) (lf 1417261)) (node (lf 12544308438262509764628) (lf 1004393985764278284) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 68727732084797) (lf 134149814779916) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 10035172900632860393480) (lf 107214061436974) (lf 1098999269317050460) (lf 10035172900632860393480)) (node (lf 64325524332597) (lf 810740296198815784) (lf 64325524332597) (lf 64325524332597)) (node (lf 843811) (lf 1062972118746890278) (lf 843811) (lf 843811)) (node (lf 3178765) (lf 1098959680723976212) (lf 3178765) (lf 3178765))) (node (node (lf 10330428900450345582600) (lf 1135026965952036954) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35738221977645) (lf 981879283209945132) (lf 35738221977645) (lf 35738221977645)) (node (lf 15638241449) (lf 1004418178778546244) (lf 15638241449) (lf 15638241449)) (node (lf 3162439) (lf 127550328635428) (lf 3162439) (lf 3162439))) (node (node (lf 2214797329) (lf 79171280355344) (lf 2214797329) (lf 2214797329)) (node (lf 1053955576127045770) (lf 927843784262795322) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507192074449) (lf 91268592222216) (lf 132507192074449) (lf 132507192074449)) (node (lf 3359103) (lf 111063023042616) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 155655) (lf 13087014947) (lf 129754720993336) (lf 155655)) (node (lf 6510092321) (lf 783712100156669976) (lf 6510092321) (lf 6510092321)) (node (lf 5033730061) (lf 102261024538682) (lf 5033730061) (lf 5033730061)) (node (lf 1085498367919587536) (lf 8560036922513145774088) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 11342520453) (lf 1135014318951071772) (lf 990906279579582520) (lf 11342520453)) (node (lf 59927477723179) (lf 774704903452196892) (lf 59927477723179) (lf 59927477723179)) (node (lf 1794139) (lf 1004410478438940684) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 8117396131735627300876) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 79724190736521) (lf 837768497676632116) (lf 8707908158857985982556) (lf 79724190736521)) (node (lf 64325524299813) (lf 8855247895680004816936) (lf 64325524299813) (lf 64325524299813)) (node (lf 1876163) (lf 114360618573866) (lf 1876163) (lf 1876163)) (node (lf 3522833) (lf 8117450179329202356244) (lf 3522833) (lf 3522833))) (node (node (lf 6107144219) (lf 702640708586242064) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 810743594733699118) (lf 68723839311901) (lf 68723839311901)) (node (lf 1925227) (lf 1099000917779185732) (lf 1925227) (lf 1925227)) (node (lf 3260747) (lf 1044942872669356068) (lf 3260747) (lf 3260747)))) (node (node (node (lf 1335443) (lf 927848735286345744) (lf 127556503011396) (lf 1335443)) (node (lf 88859811084653856798556166) (lf 94562295316504) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912858300615) (lf 1135039055815114816) (lf 114912858300615) (lf 114912858300615)) (node (lf 1126034063570387122) (lf 114358336585736) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 15944059559947) (lf 981891932425502760) (lf 1062960569982206012) (lf 15944059559947)) (node (lf 15839109260) (lf 9297969746852769595420) (lf 15839109260) (lf 15839109260)) (node (lf 6510321755) (lf 891794096455729172) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609606910172) (lf 945870280353005580) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 5570256915) (lf 102265520652346) (lf 5570256915) (lf 5570256915)) (node (lf 12349489318) (lf 981877083783987240) (lf 12349489318) (lf 12349489318)) (node (lf 7047258149) (lf 14764728412) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 9002956945263654748180) (lf 3490079) (lf 3490079))) (node (node (lf 85835946946058649289785356) (lf 8855139796094808195088) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 614467) (lf 1135002771931004974) (lf 614467) (lf 614467)) (node (lf 8389533805) (lf 1062960569982378058) (lf 8389533805) (lf 8389533805)) (node (lf 3359063) (lf 1099008059235991588) (lf 3359063) (lf 3359063)))) (node (node (node (lf 10000375941) (lf 107214463729688) (lf 120960372670546) (lf 10000375941)) (node (lf 31338833158153) (lf 1080962874132037656) (lf 31338833158153) (lf 31338833158153)) (node (lf 131955422773392) (lf 1080983764853325914) (lf 131955422773392) (lf 131955422773392)) (node (lf 1135041812513980596) (lf 8707854069482969071624) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 95118293049477) (lf 94568939421740) (lf 990906280384888900) (lf 95118293049477)) (node (lf 1466419) (lf 1080949679992766492) (lf 1466419) (lf 1466419)) (node (lf 6241820701) (lf 122607894986788) (lf 6241820701) (lf 6241820701)) (node (lf 1958111) (lf 7748380189865518874644) (lf 1958111) (lf 1958111))) (node (node (lf 29139004497941) (lf 119857706909760) (lf 29139004497941) (lf 29139004497941)) (node (lf 33539064487963) (lf 6862999537914772619308) (lf 33539064487963) (lf 33539064487963)) (node (lf 7986815079) (lf 1099000916571226162) (lf 7986815079) (lf 7986815079)) (node (lf 3326251) (lf 990885382684229668) (lf 3326251) (lf 3326251))) (node (node (lf 990879889489084556) (lf 7600833256674315042832) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 98531217821735768159698950) (lf 98961818386484) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1135039063399366828) (lf 1099000919389798492) (lf 1135039063399366828) (lf 1135039063399366828)) (node (lf 3162467) (lf 9002956955159259398182) (lf 3162467) (lf 3162467)))) (node (node (node (lf 7305658333200028598407) (lf 756694358065217564) (lf 9002956961756329164850) (lf 7305658333200028598407)) (node (lf 102816082665643) (lf 1135039055815114776) (lf 102816082665643) (lf 102816082665643)) (node (lf 51132995625029) (lf 1004410478170505224) (lf 51132995625029) (lf 51132995625029)) (node (lf 16980599027) (lf 8117333081340843999244) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745239183) (lf 95668450885678) (lf 945870284513755210) (lf 11745239183)) (node (lf 31339638579237) (lf 8855211866882985787432) (lf 31339638579237) (lf 31339638579237)) (node (lf 1827035) (lf 14966636582) (lf 1827035) (lf 1827035)) (node (lf 3260675) (lf 7231925398996240449556) (lf 3260675) (lf 3260675))) (node (node (lf 1677910035) (lf 10939531348) (lf 1677910035) (lf 1677910035)) (node (lf 1126002723126591642) (lf 94563637657644) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 13282160193960349040680) (lf 122609640030268) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408193) (lf 1044932977064558628) (lf 3408193) (lf 3408193))) (node (node (lf 1269911) (lf 9297969740255699828752) (lf 1269911) (lf 1269911)) (node (lf 15638077577) (lf 8855419039062914973748) (lf 15638077577) (lf 15638077577)) (node (lf 8855513644349823500462) (lf 9002677715489687502856) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3277173) (lf 990906278640058410) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1106053) (lf 878294295977984016) (lf 13556596796) (lf 1106053)) (node (lf 352291) (lf 85768349646872) (lf 352291) (lf 352291)) (node (lf 7315628101) (lf 9298239979323086733370) (lf 7315628101) (lf 7315628101)) (node (lf 1990771) (lf 97865662087176) (lf 1990771) (lf 1990771))) (node (node (lf 2885787659) (lf 878297596123529256) (lf 8117513249515194957880) (lf 2885787659)) (node (lf 59926403915789) (lf 8855211860285916020764) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510733439179) (lf 945832893937762316) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 990868890009960460) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 114909770817677) (lf 98960543318068) (lf 114909770817677) (lf 114909770817677)) (node (lf 134702591025331) (lf 837761896110571560) (lf 134702591025331) (lf 134702591025331)) (node (lf 1892547) (lf 14966784056) (lf 1892547) (lf 1892547)) (node (lf 3326229) (lf 7748524305053594992660) (lf 3326229) (lf 3326229))) (node (node (lf 6107389979) (lf 79170474541072) (lf 6107389979) (lf 6107389979)) (node (lf 68723570745373) (lf 9297969756748374245422) (lf 68723570745373) (lf 68723570745373)) (node (lf 16040960235) (lf 122609506762822) (lf 16040960235) (lf 16040960235)) (node (lf 3490125) (lf 1062960569982205988) (lf 3490125) (lf 3490125)))) (node (node (node (lf 1409359877) (lf 89619862126608) (lf 120959567364166) (lf 1409359877)) (node (lf 15503532199) (lf 1080958476085461016) (lf 15503532199) (lf 15503532199)) (node (lf 131405666967695) (lf 113256140816462) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727329169461) (lf 7748515291257270468616) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1946296333) (lf 1080971124227833896) (lf 127557308317756) (lf 1946296333)) (node (lf 11142112669538808283150) (lf 837755299040804892) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 68725718605909) (lf 114359142178836) (lf 68725718605909) (lf 68725718605909)) (node (lf 1056863) (lf 8560280119092047478796) (lf 1056863) (lf 1056863))) (node (node (lf 10403094675) (lf 102265520816186) (lf 10403094675) (lf 10403094675)) (node (lf 1515577) (lf 1080956277062549544) (lf 1515577) (lf 1515577)) (node (lf 7852564549) (lf 15838576735) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 9003056024455457079316) (lf 3260709) (lf 3260709))) (node (node (lf 85837127663780156267462668) (lf 6641584550441164013584) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1663171) (lf 1135002771931168814) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 120960238477404) (lf 139104396091627) (lf 139104396091627)) (node (lf 3473755) (lf 11140562982) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1105927) (lf 4496818200) (lf 129757136912476) (lf 1105927)) (node (lf 101716168335497) (lf 102261024309272) (lf 101716168335497) (lf 101716168335497)) (node (lf 47834460741651) (lf 122608834625599) (lf 47834460741651) (lf 47834460741651)) (node (lf 16443580601) (lf 7231790286609372577804) (lf 16443580601) (lf 16443580601))) (node (node (lf 774704907479523466) (lf 981891932693938220) (lf 9002956971651933814852) (lf 774704907479523466)) (node (lf 92487031319405306755432466) (lf 9298140883638609985564) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 139103053766813) (lf 122608834625572) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067553) (lf 97866467393556) (lf 8658067553) (lf 8658067553))) (node (node (lf 83417800140907063963435012) (lf 131952334995520) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 94902964506261946789871642) (lf 8043591158634331406380) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 7986798631) (lf 1004411580903374904) (lf 7986798631) (lf 7986798631)) (node (lf 3359023) (lf 13153894436) (lf 3359023) (lf 3359023))) (node (node (lf 270351) (lf 6641611572038928285712) (lf 270351) (lf 270351)) (node (lf 1630405) (lf 1135006070465888308) (lf 1630405) (lf 1630405)) (node (lf 7584211023) (lf 630578717038575624) (lf 7584211023) (lf 7584211023)) (node (lf 3342691) (lf 101166478721066) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13745036271621) (lf 783715955829489692) (lf 1044936275599523896) (lf 13745036271621)) (node (lf 129205167038635) (lf 6862945485923151052828) (lf 129205167038635) (lf 129205167038635)) (node (lf 46734814781461) (lf 1004418174752014344) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315739) (lf 108861046964236) (lf 16846315739) (lf 16846315739))) (node (node (lf 11745222791) (lf 927848737299611694) (lf 8560280153176907939914) (lf 11745222791)) (node (lf 33538661834773) (lf 783718698434543656) (lf 33538661834773) (lf 33538661834773)) (node (lf 12987084341976450695200) (lf 882796792805621798) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3350935) (lf 7231952420594004721684) (lf 3350935) (lf 3350935))) (node (node (lf 1237127) (lf 119859854393430) (lf 1237127) (lf 1237127)) (node (lf 68723839311931) (lf 1080958476085624876) (lf 68723839311931) (lf 68723839311931)) (node (lf 16175145191) (lf 129757338239036) (lf 16175145191) (lf 16175145191)) (node (lf 3522881) (lf 990893079265738788) (lf 3522881) (lf 3522881))) (node (node (lf 1826967) (lf 79171280175120) (lf 1826967) (lf 1826967)) (node (lf 6107553867) (lf 9298239976024551850036) (lf 6107553867) (lf 6107553867)) (node (lf 13577380161132323242088) (lf 828737101985251336) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3187075) (lf 111062620389426) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 810737552788455440) (lf 15570108476) (lf 1597573)) (node (lf 1466531) (lf 92363272028184) (lf 1466531) (lf 1466531)) (node (lf 1495254454881517580) (lf 119852807913536) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 7986896947) (lf 13959757832) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476770955) (lf 878304193193394216) (lf 114362363183164) (lf 11476770955)) (node (lf 11068532865973856059404) (lf 783712102706954268) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 138003542139035) (lf 1099000914021089292) (lf 138003542139035) (lf 138003542139035)) (node (lf 139105067180253) (lf 936856484028383244) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 936836693155233932) (lf 981883680853491747) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 134152768102578) (lf 92364614402088) (lf 134152768102578) (lf 134152768102578)) (node (lf 1925283) (lf 13288333382) (lf 1925283) (lf 1925283)) (node (lf 3490073) (lf 8117477200926966628372) (lf 3490073) (lf 3490073))) (node (node (lf 14698127515) (lf 6198808649475800924176) (lf 14698127515) (lf 14698127515)) (node (lf 516143) (lf 8855274920576303972398) (lf 516143) (lf 516143)) (node (lf 16040943819) (lf 1004423676470984774) (lf 16040943819) (lf 16040943819)) (node (lf 3457359) (lf 134154378182692) (lf 3457359) (lf 3457359)))) (node (node (node (lf 2483134469) (lf 1134996725959720976) (lf 127556905664586) (lf 2483134469)) (node (lf 8486285992611741450374) (lf 95663149137944) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8191291231262545068174) (lf 1080983764853276756) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13724936101521842143284) (lf 8707773004689676255240) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 3020136461) (lf 783720904101576748) (lf 1062970465587003452) (lf 3020136461)) (node (lf 96218744414351) (lf 85767544635420) (lf 96218744414351) (lf 96218744414351)) (node (lf 68725718605853) (lf 1062930883168428052) (lf 68725718605853) (lf 68725718605853)) (node (lf 974959) (lf 801722100888141844) (lf 974959) (lf 974959))) (node (node (lf 14161207443) (lf 107214866743354) (lf 14161207443) (lf 14161207443)) (node (lf 35737953443865) (lf 1080956277062631464) (lf 35737953443865) (lf 35737953443865)) (node (lf 16443580645) (lf 122607492366386) (lf 16443580645) (lf 16443580645)) (node (lf 3211559) (lf 91263491948580) (lf 3211559) (lf 3211559))) (node (node (lf 121506572230797) (lf 8043537100045640073232) (lf 121506572230797) (lf 121506572230797)) (node (lf 11953940565910645915652) (lf 9298239972726016966702) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 132507057823917) (lf 134155385569396) (lf 132507057823917) (lf 132507057823917)) (node (lf 3318163) (lf 8560118003799113007142) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9597689991) (lf 10939449368) (lf 828760191998033970) (lf 9597689991)) (node (lf 127554691580040) (lf 6442975256) (lf 127554691580040) (lf 127554691580040)) (node (lf 102158438020455122562727954) (lf 1004384089891045384) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 2105529) (lf 9395535884) (lf 2105529) (lf 2105529))) (node (node (lf 1140973579) (lf 1135001675037114412) (lf 8707908145663846449220) (lf 1140973579)) (node (lf 133603213615283) (lf 6641602578033813061672) (lf 133603213615283) (lf 133603213615283)) (node (lf 138553297944732) (lf 115455096930340) (lf 138553297944732) (lf 138553297944732)) (node (lf 8657838145) (lf 111060607123476) (lf 8657838145) (lf 8657838145))) (node (node (lf 99516339626117) (lf 113262784577614) (lf 99516339626117) (lf 99516339626117)) (node (lf 94905178124557991190806554) (lf 837764092986343468) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16040911047) (lf 1004418177973239864) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 14093533220) (lf 3277107) (lf 3277107))) (node (node (lf 188431) (lf 783705506442493968) (lf 188431) (lf 188431)) (node (lf 1630345) (lf 98961818550324) (lf 1630345) (lf 1630345)) (node (lf 16175194343) (lf 8707493781512778776584) (lf 16175194343) (lf 16175194343)) (node (lf 3342697) (lf 13960036394) (lf 3342697) (lf 3342697)))) (node (node (node (lf 9740061028098481635332) (lf 107212853215260) (lf 7748515317645549535288) (lf 9740061028098481635332)) (node (lf 8633859947400709554314) (lf 756690505747988508) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 64327672045589) (lf 1062972116733624328) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846119099) (lf 120955675049996) (lf 16846119099) (lf 16846119099))) (node (node (lf 1187857) (lf 981880387217866798) (lf 1044950576230367314) (lf 1187857)) (node (lf 64324987412501) (lf 8855220874082240544808) (lf 64324987412501) (lf 64324987412501)) (node (lf 942181) (lf 122609506500646) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 8117396136133673811988) (lf 3211529) (lf 3211529))) (node (node (lf 10330320810210796666888) (lf 138551552344150) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 33539064438813) (lf 94564443127852) (lf 33539064438813) (lf 33539064438813)) (node (lf 16175145189) (lf 909834883244310596) (lf 16175145189) (lf 16175145189)) (node (lf 3260741) (lf 111055640952868) (lf 3260741) (lf 3260741))) (node (node (lf 2214830097) (lf 981863889644453904) (lf 2214830097) (lf 2214830097)) (node (lf 99740291233317385788735498) (lf 102261024358458) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1657395039200706664) (lf 990866690986508296) (lf 1657395039200706664) (lf 1657395039200706664)) (node (lf 3416479) (lf 129754318340146) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 1597575) (lf 79169132453904) (lf 111063828348996) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 1080956277062172696) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1695823) (lf 1080983764853276736) (lf 1695823) (lf 1695823)) (node (lf 16443662515) (lf 9002812823478508863496) (lf 16443662515) (lf 16443662515))) (node (node (lf 11476885643) (lf 927833887450095656) (lf 114362497417276) (lf 11476885643)) (node (lf 15839109290) (lf 810733699129049116) (lf 15839109290) (lf 15839109290)) (node (lf 9224371956933029609626) (lf 14966489108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527069) (lf 936859782563315724) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3422724115) (lf 1080962877555081268) (lf 3422724115) (lf 3422724115)) (node (lf 12416606359) (lf 1134999473396121640) (lf 12416606359) (lf 12416606359)) (node (lf 1876069) (lf 1703999) (lf 1876069) (lf 1876069)) (node (lf 3522845) (lf 990906277163663380) (lf 3522845) (lf 3522845))) (node (node (lf 14698111115) (lf 6862891436130552741904) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 95663283503150) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15772246187) (lf 114362766057546) (lf 15772246187) (lf 15772246187)) (node (lf 3277139) (lf 1062970465587003428) (lf 3277139) (lf 3277139)))) (node (node (node (lf 4630814725) (lf 94568939094040) (lf 14765654108) (lf 4630814725)) (node (lf 57727112241189) (lf 837768490630152216) (lf 57727112241189) (lf 57727112241189)) (node (lf 16174948559) (lf 1135039055815114836) (lf 16174948559) (lf 16174948559)) (node (lf 16980549861) (lf 1098992667415445512) (lf 16980549861) (lf 16980549861))) (node (node (lf 95118293049483) (lf 878304193461829676) (lf 8117477227315245695044) (lf 95118293049483)) (node (lf 130853629149350) (lf 1134992876326354972) (lf 130853629149350) (lf 130853629149350)) (node (lf 8389402717) (lf 778276) (lf 8389402717) (lf 8389402717)) (node (lf 2105583) (lf 945837291111481364) (lf 2105583) (lf 2105583))) (node (node (lf 7748434236364146507923) (lf 113262784528448) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1515689) (lf 6862972516317008347180) (lf 1515689) (lf 1515689)) (node (lf 16443547845) (lf 1004413779524010034) (lf 16443547845) (lf 16443547845)) (node (lf 3195179) (lf 1062940778772611108) (lf 3195179) (lf 3195179))) (node (node (lf 121506572181645) (lf 6420241635954756255760) (lf 121506572181645) (lf 121506572181645)) (node (lf 12027736550504854511682) (lf 8855274923874838855732) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 9298240007368016167084) (lf 1062972121699680338) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3473761) (lf 9002893904764476096550) (lf 3473761) (lf 3473761)))) (node (node (node (lf 13355835527) (lf 13087014936) (lf 1098976173398392882) (lf 13355835527)) (node (lf 1400875) (lf 131948912214040) (lf 1400875) (lf 1400875)) (node (lf 119860928987282) (lf 9127583752) (lf 119860928987282) (lf 119860928987282)) (node (lf 8389615731) (lf 990868890009763852) (lf 8389615731) (lf 8389615731))) (node (node (lf 5301723147) (lf 837765192095219747) (lf 990906280519106630) (lf 5301723147)) (node (lf 16308920467) (lf 774711500521963560) (lf 16308920467) (lf 16308920467)) (node (lf 794719) (lf 127550328922148) (lf 794719) (lf 794719)) (node (lf 3162371) (lf 127553281785876) (lf 3162371) (lf 3162371))) (node (node (lf 98966046916740) (lf 1080977173353726030) (lf 98966046916740) (lf 98966046916740)) (node (lf 102816283967642) (lf 837764095133827116) (lf 102816283967642) (lf 102816283967642)) (node (lf 1908841) (lf 107758515421244) (lf 1908841) (lf 1908841)) (node (lf 3506491) (lf 16375513124) (lf 3506491) (lf 3506491))) (node (node (lf 1319067) (lf 810727102059282448) (lf 1319067) (lf 1319067)) (node (lf 1908933) (lf 1135006070466052148) (lf 1908933) (lf 1908933)) (node (lf 16040943791) (lf 7231790284410349322248) (lf 16040943791) (lf 16040943791)) (node (lf 3457393) (lf 129753781469226) (lf 3457393) (lf 3457393)))) (node (node (node (lf 9731907719) (lf 107212853477404) (lf 936859785516105784) (lf 9731907719)) (node (lf 33538124898341) (lf 6641602571436743295004) (lf 33538124898341) (lf 33538124898341)) (node (lf 65426781003847) (lf 9396019212) (lf 65426781003847) (lf 65426781003847)) (node (lf 70926889558077) (lf 801717703512834060) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 1224988445433233416) (lf 1080959579020197934) (lf 1099005866386817128) (lf 1224988445433233416)) (node (lf 31339638464533) (lf 7600869298665473605672) (lf 31339638464533) (lf 31339638464533)) (node (lf 106994141370981130044981282) (lf 1099000915765919782) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375377) (lf 7305793440084505690132) (lf 3375377) (lf 3375377))) (node (node (lf 1269787) (lf 131952334995552) (lf 1269787) (lf 1269787)) (node (lf 35738221977629) (lf 1080958476085887020) (lf 35738221977629) (lf 35738221977629)) (node (lf 1974505) (lf 990899676537126980) (lf 1974505) (lf 1974505)) (node (lf 3211591) (lf 134148203708452) (lf 3211591) (lf 3211591))) (node (node (lf 4362346521) (lf 981863890047156240) (lf 4362346521) (lf 4362346521)) (node (lf 1053962173196812426) (lf 9298086856935755857978) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 141303419347177) (lf 6789149491433807593480) (lf 141303419347177) (lf 141303419347177)) (node (lf 3383707) (lf 13960151096) (lf 3383707) (lf 3383707)))))) (node (node (node (node (node (lf 286727) (lf 107212047581200) (lf 134152767569976) (lf 286727)) (node (lf 10805813393) (lf 810733698323546136) (lf 10805813393) (lf 10805813393)) (node (lf 7315628107) (lf 9298140900131284402234) (lf 7315628107) (lf 7315628107)) (node (lf 1153054011731837136) (lf 8707610875103090622472) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11342585993) (lf 774711505823563816) (lf 1044949475108126776) (lf 11342585993)) (node (lf 59926403964941) (lf 774704903586414620) (lf 59926403964941) (lf 59926403964941)) (node (lf 51133398278219) (lf 891789698409218060) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 8707691942095406694412) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 114908697059469) (lf 878304193998700596) (lf 9003056064037875679324) (lf 114908697059469)) (node (lf 64325524299797) (lf 9297969753449839362088) (lf 64325524299797) (lf 64325524299797)) (node (lf 1876131) (lf 1062942977796333610) (lf 1876131) (lf 1876131)) (node (lf 3358995) (lf 8560172037099036901396) (lf 3358995) (lf 3358995))) (node (node (lf 3959644179) (lf 756683904919994384) (lf 3959644179) (lf 3959644179)) (node (lf 33538661785629) (lf 810743596075876398) (lf 33538661785629) (lf 33538661785629)) (node (lf 7315742795) (lf 909835982755938374) (lf 7315742795) (lf 7315742795)) (node (lf 3375437) (lf 1062957271447273508) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1597587) (lf 107212048072720) (lf 129755526299716) (lf 1597587)) (node (lf 10847144904496058220550) (lf 927836086473162776) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 131405666967755) (lf 981897974504915022) (lf 131405666967755) (lf 131405666967755)) (node (lf 2007157) (lf 990866690986704904) (lf 2007157) (lf 2007157))) (node (node (lf 1140957195) (lf 92369916264488) (lf 1098989367538040892) (lf 1140957195)) (node (lf 1433647) (lf 837755296893321244) (lf 1433647) (lf 1433647)) (node (lf 68725987057755) (lf 1004411578487455764) (lf 68725987057755) (lf 68725987057755)) (node (lf 1139548161054703836) (lf 990906276626792460) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 5570453523) (lf 107214866481210) (lf 5570453523) (lf 5570453523)) (node (lf 12349489302) (lf 92365419872296) (lf 12349489302) (lf 12349489302)) (node (lf 7852630117) (lf 14967079004) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 8560280123490093989908) (lf 3522847) (lf 3522847))) (node (node (lf 85837127537679366701088780) (lf 9297861653864642740240) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 680003) (lf 981880382318870574) (lf 680003) (lf 680003)) (node (lf 68727060930605) (lf 1099000918181838922) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424599) (lf 93469628776486) (lf 3424599) (lf 3424599)))) (node (node (node (lf 13221601413) (lf 107214866432024) (lf 129756465823826) (lf 13221601413)) (node (lf 57728185999397) (lf 1135006070465789976) (lf 57728185999397) (lf 57728185999397)) (node (lf 1728595) (lf 1135026961187078234) (lf 1728595) (lf 1728595)) (node (lf 17248985321) (lf 9003001974662858768392) (lf 17248985321) (lf 17248985321))) (node (node (lf 6346382602072256233604) (lf 107213927120940) (lf 1062963874422947908) (lf 6346382602072256233604)) (node (lf 32439150206995) (lf 1134992876326518812) (lf 32439150206995) (lf 32439150206995)) (node (lf 68725718556701) (lf 14965768228) (lf 68725718556701) (lf 68725718556701)) (node (lf 140754267521246) (lf 9002758786880050085908) (lf 140754267521246) (lf 140754267521246))) (node (node (lf 46731190542357) (lf 119859854393408) (lf 46731190542357) (lf 46731190542357)) (node (lf 67624059232307) (lf 810742495222071340) (lf 67624059232307) (lf 67624059232307)) (node (lf 7047274567) (lf 122607895019576) (lf 7047274567) (lf 7047274567)) (node (lf 3375405) (lf 11945787428) (lf 3375405) (lf 3375405))) (node (node (lf 990878240020267148) (lf 774698306382430224) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503843527) (lf 981883680853590068) (lf 15503843527) (lf 15503843527)) (node (lf 1957999) (lf 1062977062656868447) (lf 1957999) (lf 1957999)) (node (lf 3195235) (lf 8560280133385698639910) (lf 3195235) (lf 3195235)))) (node (node (node (lf 1122313) (lf 878294296783290396) (lf 9003056040948131495986) (lf 1122313)) (node (lf 96218878664843) (lf 6346436651858344083484) (lf 96218878664843) (lf 96218878664843)) (node (lf 64327672045651) (lf 1004411577682149384) (lf 64327672045651) (lf 64327672045651)) (node (lf 16980599019) (lf 101164465455116) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892722831) (lf 95662008434734) (lf 990906280787542090) (lf 13892722831)) (node (lf 31339638579221) (lf 9297933724652820332584) (lf 31339638579221) (lf 31339638579221)) (node (lf 1827023) (lf 1004400584578973734) (lf 1827023) (lf 1827023)) (node (lf 3285391) (lf 7748434233061047418900) (lf 3285391) (lf 3285391))) (node (node (lf 1677910023) (lf 13087014996) (lf 1677910023) (lf 1677910023)) (node (lf 35738222026805) (lf 94563771875372) (lf 35738222026805) (lf 35738222026805)) (node (lf 1621353597059760168) (lf 120952655151164) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3440961) (lf 1098976173398310948) (lf 3440961) (lf 3440961))) (node (node (lf 1269903) (lf 837748699823554576) (lf 1269903) (lf 1269903)) (node (lf 1908873) (lf 9298140896832749518900) (lf 1908873) (lf 1908873)) (node (lf 1974385) (lf 747672307484622856) (lf 1974385) (lf 1974385)) (node (lf 3309941) (lf 1062963872678117418) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1138821) (lf 774708755769425936) (lf 1703996) (lf 1138821)) (node (lf 417827) (lf 1080949679992307736) (lf 417827) (lf 417827)) (node (lf 6241689613) (lf 113255335444544) (lf 6241689613) (lf 6241689613)) (node (lf 7986913395) (lf 101164197019656) (lf 7986913395) (lf 7986913395))) (node (node (lf 5033517067) (lf 810740302842593320) (lf 8560280143281303289912) (lf 5033517067)) (node (lf 59927477723149) (lf 9297933718055750565916) (lf 59927477723149) (lf 59927477723149)) (node (lf 138003542139091) (lf 990868890211549196) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792886373586534460) (lf 1062926485121630220) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 720655664502898824) (lf 107214463828020) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134702322573461) (lf 8855274917277769089064) (lf 134702322573461) (lf 134702322573461)) (node (lf 1892515) (lf 778300) (lf 1892515) (lf 1892515)) (node (lf 3375385) (lf 8117459186528457113620) (lf 3375385) (lf 3375385))) (node (node (lf 10537361555) (lf 79171279847440) (lf 10537361555) (lf 10537361555)) (node (lf 95509714816837451367415836) (lf 837765192497971246) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 16846266603) (lf 945864779774967878) (lf 16846266603) (lf 16846266603)) (node (lf 3359055) (lf 115462680231972) (lf 3359055) (lf 3359055)))) (node (node (node (lf 2483101701) (lf 107212048171024) (lf 129755660517446) (lf 2483101701)) (node (lf 11745419399) (lf 1135001672419213336) (lf 11745419399) (lf 11745419399)) (node (lf 131405532717255) (lf 981897974907617358) (lf 131405532717255) (lf 131405532717255)) (node (lf 13724936101522781798452) (lf 8117450172732132589576) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 3020038157) (lf 1134999473395925027) (lf 134154378182716) (lf 3020038157)) (node (lf 11142328850567594852366) (lf 8855274910680699322396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51133398294557) (lf 122609506353172) (lf 51133398294557) (lf 51133398294557)) (node (lf 1007735) (lf 8707854071681992327180) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 981886984287633466) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542185) (lf 981877084186689576) (lf 35737953542185) (lf 35737953542185)) (node (lf 7852564517) (lf 15839518828) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 11140382756) (lf 3309861) (lf 3309861))) (node (node (lf 85837127663781805736230924) (lf 756683906530738192) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1728707) (lf 95663954772014) (lf 1728707) (lf 1728707)) (node (lf 132507057873069) (lf 122610312151132) (lf 132507057873069) (lf 132507057873069)) (node (lf 3490139) (lf 13960003622) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2617319431) (lf 13086752792) (lf 134155183489116) (lf 2617319431)) (node (lf 128105521160359) (lf 1135009369000722456) (lf 128105521160359) (lf 128105521160359)) (node (lf 63228026200147) (lf 630578720997998600) (lf 63228026200147) (lf 63228026200147)) (node (lf 2007225) (lf 7453151215494289850380) (lf 2007225) (lf 2007225))) (node (node (lf 774704907278172292) (lf 94568939520044) (lf 8560280149878373056580) (lf 774704907278172292)) (node (lf 12550840499) (lf 1134992876326617116) (lf 12550840499) (lf 12550840499)) (node (lf 16913244378) (lf 122609103093796) (lf 16913244378) (lf 16913244378)) (node (lf 8658067521) (lf 101165002326036) (lf 8658067521) (lf 8658067521))) (node (node (lf 83418980840614172431630340) (lf 131954482479168) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 94905178124558541550665770) (lf 810742497369554988) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6912794663) (lf 1004413779926663224) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 13288128548) (lf 3440943) (lf 3440943))) (node (node (lf 778273) (lf 6862972500923845558288) (lf 778273) (lf 778273)) (node (lf 1712327) (lf 927840484922605620) (lf 1712327) (lf 1712327)) (node (lf 7584210991) (lf 76974940848136) (lf 7584210991) (lf 7584210991)) (node (lf 3178857) (lf 11408998442) (lf 3178857) (lf 3178857)))) (node (node (node (lf 22541666164741) (lf 878300893853155356) (lf 1098979471933276216) (lf 22541666164741)) (node (lf 102816082649227) (lf 756690503600504860) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 990866691188293640) (lf 64327135158293) (lf 64327135158293)) (node (lf 16846315707) (lf 111060070252556) (lf 16846315707) (lf 16846315707))) (node (node (lf 13892706439) (lf 95668451049518) (lf 8707854105766852788298) (lf 13892706439)) (node (lf 64325524299827) (lf 7600842277067709333544) (lf 64325524299827) (lf 64325524299827)) (node (lf 12987084341976450695200) (lf 1004410480183771174) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3449251) (lf 7305739396888977145876) (lf 3449251) (lf 3449251))) (node (node (lf 31337759301641) (lf 10939531350) (lf 31337759301641) (lf 31337759301641)) (node (lf 33539064504365) (lf 1135001672419377196) (lf 33539064504365) (lf 33539064504365)) (node (lf 16175145191) (lf 134155384815676) (lf 16175145191) (lf 16175145191)) (node (lf 3547567) (lf 1044936275599491108) (lf 3547567) (lf 3547567))) (node (node (lf 999887088542466190) (lf 1080943082922835984) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 7181295691) (lf 927843783054721082) (lf 7181295691) (lf 7181295691)) (node (lf 1657386792662171752) (lf 74770817515528) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3219847) (lf 13960101938) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138823) (lf 878300893047848976) (lf 15838576700) (lf 1138823)) (node (lf 29140078370853) (lf 92364614205464) (lf 29140078370853) (lf 29140078370853)) (node (lf 1495254456089526284) (lf 6443139136) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7718199347) (lf 120955406614536) (lf 7718199347) (lf 7718199347))) (node (node (lf 13624254603) (lf 92369916002344) (lf 990899676335603772) (lf 13624254603)) (node (lf 11068532865973856010252) (lf 8855220867485170778140) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 9224371956933029675210) (lf 122605478903828) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 8117450174931155845132) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 936836693155233928) (lf 981891933230809140) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 134152566751380) (lf 981877083783823400) (lf 134152566751380) (lf 134152566751380)) (node (lf 1990851) (lf 14966898758) (lf 1990851) (lf 1990851)) (node (lf 3375389) (lf 8707773011286746021908) (lf 3375389) (lf 3375389))) (node (node (lf 12550627475) (lf 6346382602065745772560) (lf 12550627475) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 9297996778346138517550) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040943787) (lf 1062958370959122502) (lf 16040943787) (lf 16040943787)) (node (lf 3490127) (lf 990907372917112868) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630618117) (lf 1135014318145765392) (lf 129755928952906) (lf 4630618117)) (node (lf 1384489) (lf 95663954444312) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125297806) (lf 1135026961187029076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16980549875) (lf 945870280084570120) (lf 16980549875) (lf 16980549875))) (node (node (lf 80999653353768227677749252) (lf 810742501865848876) (lf 1098999263142838332) (lf 80999653353768227677749252)) (node (lf 131403384971431) (lf 981870486714056732) (lf 131403384971431) (lf 131403384971431)) (node (lf 6510321749) (lf 1062972117538930708) (lf 6510321749) (lf 6510321749)) (node (lf 909407) (lf 81367887282196) (lf 909407) (lf 909407))) (node (node (lf 12013756563) (lf 1080966176089964602) (lf 12013756563) (lf 12013756563)) (node (lf 1405154423310975000) (lf 1134999473396383784) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 15638241477) (lf 1004410480989077554) (lf 15638241477) (lf 15638241477)) (node (lf 3227943) (lf 114360349671460) (lf 3227943) (lf 3227943))) (node (node (lf 88521223348365) (lf 756683908678221840) (lf 88521223348365) (lf 88521223348365)) (node (lf 125357547602052) (lf 837768491032854580) (lf 125357547602052) (lf 125357547602052)) (node (lf 139104396091565) (lf 1004423677276291154) (lf 139104396091565) (lf 139104396091565)) (node (lf 3375457) (lf 1044926379994873894) (lf 3375457) (lf 3375457)))) (node (node (node (lf 10134560903) (lf 13086933016) (lf 9002839868166017318962) (lf 10134560903)) (node (lf 1044936279962468488) (lf 131948912050200) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 102158438020456222074355730) (lf 74773166325768) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1908921) (lf 76969840771084) (lf 1908921) (lf 1908921))) (node (node (lf 1140973575) (lf 1135014320024813612) (lf 9003056050843736145988) (lf 1140973575)) (node (lf 133602810945683) (lf 6862963506918730334248) (lf 133602810945683) (lf 133602810945683)) (node (lf 138553297944732) (lf 122609640030244) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105597) (lf 13959856148) (lf 2105597) (lf 2105597))) (node (node (lf 810733704834072708) (lf 981897981551394894) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 102816351084699) (lf 7600896322462261133356) (lf 102816351084699) (lf 102816351084699)) (node (lf 16040911015) (lf 990893079467360312) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 14764703780) (lf 3326259) (lf 3326259))) (node (node (lf 516111) (lf 8855220860888101011472) (lf 516111) (lf 516111)) (node (lf 15637995657) (lf 981883680853753908) (lf 15637995657) (lf 15637995657)) (node (lf 16175194319) (lf 666607514057605128) (lf 16175194319) (lf 16175194319)) (node (lf 3285391) (lf 115460130095146) (lf 3285391) (lf 3285391)))) (node (node (node (lf 9740061028098951421958) (lf 927848736091652124) (lf 8117450199120411656248) (lf 9740061028098951421958)) (node (lf 8633913990596238000266) (lf 8855193845887406506012) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 64327135043605) (lf 1099000913752653832) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298289549712696230074) (lf 127552744914956) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9346855575561) (lf 981891932828155950) (lf 1098993771758911570) (lf 9346855575561)) (node (lf 33538930286629) (lf 9297942731852075089960) (lf 33538930286629) (lf 33538930286629)) (node (lf 942183) (lf 1004418176765280294) (lf 942183) (lf 942183)) (node (lf 3293449) (lf 114359141892116) (lf 3293449) (lf 3293449))) (node (node (lf 10330428900450345598996) (lf 119857706958938) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860077) (lf 1080958476085788716) (lf 68723570860077) (lf 68723570860077)) (node (lf 16175145189) (lf 114362363404356) (lf 16175145189) (lf 16175145189)) (node (lf 3293509) (lf 13959135268) (lf 3293509) (lf 3293509))) (node (node (lf 4362346525) (lf 79171280338960) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 1080966172667019322) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 132507192107241) (lf 1044909887320260616) (lf 132507192107241) (lf 132507192107241)) (node (lf 3506557) (lf 12348522552) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 1204363) (lf 89619861864464) (lf 13960249412) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 1134999473395925016) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 43435743043599) (lf 1135026961187029056) (lf 43435743043599) (lf 43435743043599)) (node (lf 16846315731) (lf 828737102253850632) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624369291) (lf 927848736896958504) (lf 990900775847247932) (lf 13624369291)) (node (lf 129753983303820) (lf 810733700471226396) (lf 129753983303820) (lf 129753983303820)) (node (lf 9224371956382669815962) (lf 122605479100436) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 9445872513900345131228) (lf 8117477196528920117260) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 5570207763) (lf 1080971125033140276) (lf 5570207763) (lf 5570207763)) (node (lf 12416508055) (lf 927833887852838952) (lf 12416508055) (lf 12416508055)) (node (lf 7315726437) (lf 1704031) (lf 7315726437) (lf 7315726437)) (node (lf 3359007) (lf 1098992668220751892) (lf 3359007) (lf 3359007))) (node (node (lf 14698373275) (lf 702640711002193936) (lf 14698373275) (lf 14698373275)) (node (lf 1597507) (lf 981880382318706734) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 945866978798223434) (lf 1941613) (lf 1941613)) (node (lf 3293523) (lf 1098999263142838308) (lf 3293523) (lf 3293523)))) (node (node (node (lf 9463472261) (lf 107213926793240) (lf 15570960488) (lf 9463472261)) (node (lf 31338833174537) (lf 98960341893144) (lf 31338833174537) (lf 31338833174537)) (node (lf 14027448465) (lf 119853210615894) (lf 14027448465) (lf 14027448465)) (node (lf 16980549813) (lf 8117513223126915891208) (lf 16980549813) (lf 16980549813))) (node (node (lf 86321394720901) (lf 94568939257900) (lf 8707773037675025088580) (lf 86321394720901)) (node (lf 130853629149326) (lf 927827291588378652) (lf 130853629149326) (lf 130853629149326)) (node (lf 6510321693) (lf 1826852) (lf 6510321693) (lf 6510321693)) (node (lf 2105567) (lf 990873288056274964) (lf 2105567) (lf 2105567))) (node (node (lf 1220629) (lf 13086916672) (lf 1220629) (lf 1220629)) (node (lf 12416622761) (lf 783720897457799212) (lf 12416622761) (lf 12416622761)) (node (lf 1099008067021611204) (lf 1004418177570586674) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3244331) (lf 1098969576328445988) (lf 3244331) (lf 3244331))) (node (node (lf 720662262378037388) (lf 6641602564839673528336) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12027664488512300269574) (lf 9297996781644673400884) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1080994218402152620) (lf 1099000918718709842) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 3490145) (lf 8117459196424061763622) (lf 3490145) (lf 3490145)))) (node (node (node (lf 11208417415) (lf 131954482479128) (lf 9002893911361545863218) (lf 11208417415)) (node (lf 32438747504683) (lf 138546787287064) (lf 32438747504683) (lf 32438747504683)) (node (lf 133055068520594) (lf 14966390792) (lf 133055068520594) (lf 133055068520594)) (node (lf 8389615707) (lf 1062926485121433612) (lf 8389615707) (lf 8389615707))) (node (node (lf 5301985295) (lf 837765199141748782) (lf 1098992671576195142) (lf 5301985295)) (node (lf 8929061900174174208146) (lf 774711500656181288) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 778331) (lf 129749620613156) (lf 778331) (lf 778331)) (node (lf 3187075) (lf 129752305074196) (lf 3187075) (lf 3187075))) (node (node (lf 810733704834072708) (lf 1135020368882270286) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 137451504287914) (lf 8855274919476792344620) (lf 137451504287914) (lf 137451504287914)) (node (lf 62129454227497) (lf 122608700391484) (lf 62129454227497) (lf 62129454227497)) (node (lf 3277117) (lf 828760191729549348) (lf 3277117) (lf 3277117))) (node (node (lf 1319063) (lf 810727103401459728) (lf 1319063) (lf 1319063)) (node (lf 1613961) (lf 981883680853770292) (lf 1613961) (lf 1613961)) (node (lf 16040911055) (lf 936830095480487944) (lf 16040911055) (lf 16040911055)) (node (lf 3482023) (lf 134151828045866) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11342520455) (lf 1080953531236483100) (lf 8117477220718175928376) (lf 11342520455)) (node (lf 24741897609229) (lf 6862963500321660567580) (lf 24741897609229) (lf 24741897609229)) (node (lf 12617996332616565440534) (lf 14966423564) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 68727329366109) (lf 9002812825677532119052) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1224996691971784716) (lf 1080971124630487086) (lf 8560280157574954451026) (lf 1224996691971784716)) (node (lf 64325255864357) (lf 810740297540993064) (lf 64325255864357) (lf 64325255864357)) (node (lf 1892581) (lf 11409285162) (lf 1892581) (lf 1892581)) (node (lf 3408145) (lf 7453367392674450538516) (lf 3408145) (lf 3408145))) (node (node (lf 1946378259) (lf 131954482479200) (lf 1946378259) (lf 1946378259)) (node (lf 68723839311925) (lf 1135001672419639340) (lf 68723839311925) (lf 68723839311925)) (node (lf 16175145129) (lf 1044942872669577284) (lf 16175145129) (lf 16175145129)) (node (lf 3293511) (lf 909834881834975268) (lf 3293511) (lf 3293511))) (node (node (lf 6509830169) (lf 1134986279256850448) (lf 6509830169) (lf 6509830169)) (node (lf 8634058124478159274122) (lf 102261024522298) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057856721) (lf 747672308961034248) (lf 132507057856721) (lf 132507057856721)) (node (lf 94568939282476) (lf 115461069619256) (lf 94568939282476) (lf 94568939282476)))))) (node (node (node (node (node (lf 155659) (lf 878287698908119056) (lf 13153894460) (lf 155659)) (node (lf 303139) (lf 85766202163224) (lf 303139) (lf 303139)) (node (lf 6241738765) (lf 1080966172667281466) (lf 6241738765) (lf 6241738765)) (node (lf 1153054011731804368) (lf 93467615510536) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 756683911430455428) (lf 878296496611885096) (lf 1062963873617641528) (lf 756683911430455428)) (node (lf 33538124849165) (lf 8043555121041219354652) (lf 33538124849165) (lf 33538124849165)) (node (lf 104576584825608357357961242) (lf 1004411577950584844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 882782497342455820) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 88520417976457) (lf 98960341893155) (lf 9003074085033454960744) (lf 88520417976457)) (node (lf 64324987297813) (lf 837761893963087912) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925351) (lf 1062972119015325738) (lf 1925351) (lf 1925351)) (node (lf 3277077) (lf 8707745989688981749780) (lf 3277077) (lf 3277077))) (node (node (lf 6107127827) (lf 810727101253746704) (lf 6107127827) (lf 6107127827)) (node (lf 68723570810925) (lf 810743596881182766) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315742763) (lf 1004413780866187334) (lf 7315742763) (lf 7315742763)) (node (lf 3391821) (lf 1098986069003108388) (lf 3391821) (lf 3391821)))) (node (node (node (lf 7158066364012550996100) (lf 107212048089104) (lf 134153572876356) (lf 7158066364012550996100)) (node (lf 11745435815) (lf 94563637493784) (lf 11745435815) (lf 11745435815)) (node (lf 114912858300559) (lf 113256140800078) (lf 114912858300559) (lf 114912858300559)) (node (lf 68727329415253) (lf 1044909887320457224) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1140957189) (lf 107213658783784) (lf 115462680231996) (lf 1140957189)) (node (lf 25841409253391) (lf 7600896313666168111132) (lf 25841409253391) (lf 25841409253391)) (node (lf 53332555816989) (lf 909808494965243924) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609204256988) (lf 1062963870664851468) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 82814444134824463330082835) (lf 927843788759089210) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12349390998) (lf 1080956277062533160) (lf 12349390998) (lf 12349390998)) (node (lf 7315693637) (lf 15570108511) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 8707854076080038838292) (lf 3178789) (lf 3178789))) (node (node (lf 85837127663781805736280084) (lf 6346436645261274316816) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1614019) (lf 95663954755630) (lf 1614019) (lf 1614019)) (node (lf 7584194605) (lf 115462680338514) (lf 7584194605) (lf 7584194605)) (node (lf 3359067) (lf 97867675353126) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13221666949) (lf 4295254040) (lf 134154512400466) (lf 13221666949)) (node (lf 57727112224777) (lf 102258876825624) (lf 57727112224777) (lf 57727112224777)) (node (lf 50033618231379) (lf 1135039055815114848) (lf 50033618231379) (lf 50033618231379)) (node (lf 2105589) (lf 666609713080860684) (lf 2105589) (lf 2105589))) (node (node (lf 702640716170477700) (lf 107213927137324) (lf 8117513256112264724548) (lf 702640716170477700)) (node (lf 63225878454323) (lf 85768350122012) (lf 63225878454323) (lf 63225878454323)) (node (lf 8389369885) (lf 107758515421220) (lf 8389369885) (lf 8389369885)) (node (lf 2105473) (lf 93468420816916) (lf 2105473) (lf 2105473))) (node (node (lf 46732801155093) (lf 10939531328) (lf 46732801155093) (lf 46732801155093)) (node (lf 33539064422427) (lf 7600869300864496861228) (lf 33539064422427) (lf 33539064422427)) (node (lf 7047274535) (lf 882806688410271800) (lf 7047274535) (lf 7047274535)) (node (lf 3391789) (lf 12348489764) (lf 3391789) (lf 3391789))) (node (node (lf 990879889489035404) (lf 774698307187736592) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 13893165191) (lf 98962489475124) (lf 13893165191) (lf 13893165191)) (node (lf 7584211051) (lf 1099008066416705644) (lf 7584211051) (lf 7584211051)) (node (lf 3260771) (lf 8707908129171172032550) (lf 3260771) (lf 3260771)))) (node (node (node (lf 13745036271623) (lf 774708756574732316) (lf 114361557811256) (lf 13745036271623)) (node (lf 129204361732267) (lf 6420223628153316507676) (lf 129204361732267) (lf 129204361732267)) (node (lf 51132995624981) (lf 114358336872456) (lf 51132995624981) (lf 51132995624981)) (node (lf 16980599003) (lf 9395732492) (lf 16980599003) (lf 16980599003))) (node (node (lf 11745222795) (lf 107214061174830) (lf 1062963874825601098) (lf 11745222795)) (node (lf 64325255864371) (lf 6641611585233067819048) (lf 64325255864371) (lf 64325255864371)) (node (lf 1585337444088922204) (lf 1004403883113906214) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3293443) (lf 9002812830075578630164) (lf 3293443) (lf 3293443))) (node (node (lf 5838675991) (lf 131954482479188) (lf 5838675991) (lf 5838675991)) (node (lf 35738222026797) (lf 981879282807078956) (lf 35738222026797) (lf 35738222026797)) (node (lf 1621357445551800360) (lf 122610311200828) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3473729) (lf 101159096746020) (lf 3473729) (lf 3473729))) (node (node (lf 1826971) (lf 9297996761853464100880) (lf 1826971) (lf 1826971)) (node (lf 1044949476048404616) (lf 1080962874132398132) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 62129856946281) (lf 9127100424) (lf 62129856946281) (lf 62129856946281)) (node (lf 3252619) (lf 11945869362) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1204357) (lf 783715955024183312) (lf 14093533244) (lf 1204357)) (node (lf 1368227) (lf 774711497837576216) (lf 1368227) (lf 1368227)) (node (lf 7315431437) (lf 1135020364117164096) (lf 7315431437) (lf 7315431437)) (node (lf 7852679251) (lf 9127297032) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 878300894658461736) (lf 8707854095871248138296) (lf 9597722763)) (node (lf 11068532865973856059428) (lf 6641611578635998052380) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 138003542139083) (lf 1062926485121916940) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 1098955282677465100) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 7674566190327676371080) (lf 927848737702264884) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 134702591025301) (lf 9297996775047603634216) (lf 134702591025301) (lf 134702591025301)) (node (lf 1990891) (lf 13154115652) (lf 1990891) (lf 1990891)) (node (lf 3424537) (lf 9002902902068126203924) (lf 3424537) (lf 3424537))) (node (node (lf 10537361547) (lf 1080943082922508304) (lf 10537361547) (lf 10537361547)) (node (lf 532543) (lf 837765193840148526) (lf 532543) (lf 532543)) (node (lf 15906726091) (lf 1004418178912763974) (lf 15906726091) (lf 15906726091)) (node (lf 3408207) (lf 120960238452772) (lf 3408207) (lf 3408207)))) (node (node (node (lf 4630585349) (lf 1080953530431176720) (lf 13960298570) (lf 4630585349)) (node (lf 15503581351) (lf 810743593928343576) (lf 15503581351) (lf 15503581351)) (node (lf 113813078204559) (lf 6443155540) (lf 113813078204559) (lf 113813078204559)) (node (lf 13724904574675183108148) (lf 8707745983091911983112) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 24740957888517) (lf 1134999476013858856) (lf 990907372917112892) (lf 24740957888517)) (node (lf 11142328850567594819598) (lf 9297996768450533867548) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 8389369947) (lf 945837291984273428) (lf 8389369947) (lf 8389369947)) (node (lf 1007727) (lf 9003074034455920082956) (lf 1007727) (lf 1007727))) (node (node (lf 14161191059) (lf 102261024309283) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542169) (lf 8855419032465845207080) (lf 35737953542169) (lf 35737953542169)) (node (lf 6778560549) (lf 16375513183) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 801731996492808228) (lf 3326245) (lf 3326245))) (node (node (lf 86322065875085) (lf 7600815242275805528080) (lf 86322065875085) (lf 86322065875085)) (node (lf 1613893) (lf 1080959575597514798) (lf 1613893) (lf 1613893)) (node (lf 139104127639725) (lf 127557308317791) (lf 139104127639725) (lf 139104127639725)) (node (lf 3178845) (lf 127554489745446) (lf 3178845) (lf 3178845)))) (node (node (node (lf 4764803079) (lf 113262784528408) (lf 129757942218856) (lf 4764803079)) (node (lf 101166412513416) (lf 113254932676632) (lf 101166412513416) (lf 101166412513416)) (node (lf 102158438020456222141603906) (lf 1004379691844468744) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 2105577) (lf 8117234002149041668108) (lf 2105577) (lf 2105577))) (node (node (lf 774704907479523460) (lf 107213927219244) (lf 8707854102468317904964) (lf 774704907479523460)) (node (lf 12148170899) (lf 9298239962830412316700) (lf 12148170899) (lf 12148170899)) (node (lf 14832844956) (lf 13959421988) (lf 14832844956) (lf 14832844956)) (node (lf 8657969249) (lf 9932603412) (lf 8657969249) (lf 8657969249))) (node (node (lf 83418980840616371454885892) (lf 138549404860480) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 94905178124558541550665754) (lf 8855247897879028072492) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16040927463) (lf 114361558097976) (lf 16040927463) (lf 16040927463)) (node (lf 3506479) (lf 13556596772) (lf 3506479) (lf 3506479))) (node (node (lf 221207) (lf 783705504295010320) (lf 221207) (lf 221207)) (node (lf 14027382921) (lf 8043708256622689763380) (lf 14027382921) (lf 14027382921)) (node (lf 7449731119) (lf 7231754255613330292744) (lf 7449731119) (lf 7449731119)) (node (lf 3211625) (lf 107763548586026) (lf 3211625) (lf 3211625)))) (node (node (node (lf 22541666230281) (lf 837759151358033948) (lf 7453367412465659838520) (lf 22541666230281)) (node (lf 6862972516324592599178) (lf 756690504942682140) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045637) (lf 1044909887320743944) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250203) (lf 13959790604) (lf 16846250203) (lf 16846250203))) (node (node (lf 13892968591) (lf 107214061338670) (lf 9003074068540780544074) (lf 13892968591)) (node (lf 29140480991253) (lf 783718699776720936) (lf 29140480991253) (lf 29140480991253)) (node (lf 1585337444088922144) (lf 1004411579695415334) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3482023) (lf 7453313349478921994260) (lf 3482023) (lf 3482023))) (node (node (lf 18143619751945) (lf 13087014998) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064504349) (lf 927836086876094508) (lf 33539064504349) (lf 33539064504349)) (node (lf 1908967) (lf 891820484734795844) (lf 1908967) (lf 1908967)) (node (lf 3178821) (lf 1098979471933243428) (lf 3178821) (lf 3178821))) (node (node (lf 1318945) (lf 1134986279256588304) (lf 1318945) (lf 1318945)) (node (lf 5302214667) (lf 102260219052090) (lf 5302214667) (lf 5302214667)) (node (lf 1657395039200723052) (lf 882780298319003656) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3375485) (lf 120958225186866) (lf 3375485) (lf 3375485))))) (node (node (node (node (lf 1204359) (lf 837759150552727568) (lf 16375513148) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 981877083783626776) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12249124504285399777292) (lf 131948912214080) (lf 12249124504285399777292) (lf 12249124504285399777292)) (node (lf 16846332147) (lf 127552476479496) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 107213658521640) (lf 1062957271447273532) (lf 11476787339)) (node (lf 130303739125901) (lf 9297942725255005323292) (lf 130303739125901) (lf 130303739125901)) (node (lf 8191345281055680184474) (lf 1004393986301149204) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719069) (lf 8707745985290935238668) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 936836693155217544) (lf 98966986031156) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 134152768102548) (lf 92365419708456) (lf 134152768102548) (lf 134152768102548)) (node (lf 1990819) (lf 13556768842) (lf 1990819) (lf 1990819)) (node (lf 3391773) (lf 9002920916466635718676) (lf 3391773) (lf 3391773))) (node (node (lf 14698111123) (lf 6420169578360718196752) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 927837185984954414) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16846250187) (lf 1062972120894373958) (lf 16846250187) (lf 16846250187)) (node (lf 3162451) (lf 1098993765584617508) (lf 3162451) (lf 3162451)))) (node (node (node (lf 2483200005) (lf 107212852920344) (lf 134153975529546) (lf 2483200005)) (node (lf 31338833174565) (lf 1080959575597105176) (lf 31338833174565) (lf 31338833174565)) (node (lf 8781650092566125265038) (lf 131948912312404) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16443662517) (lf 990906276358357000) (lf 16443662517) (lf 16443662517))) (node (node (lf 86321394720907) (lf 878300894926897196) (lf 8117459212916736180292) (lf 86321394720907)) (node (lf 131403384971407) (lf 85768349941788) (lf 131403384971407) (lf 131403384971407)) (node (lf 68725987057749) (lf 1099000914557960212) (lf 68725987057749) (lf 68725987057749)) (node (lf 115457138689183988937637950) (lf 882786895388770324) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14161240211) (lf 1135009371618508858) (lf 14161240211) (lf 14161240211)) (node (lf 12416622761) (lf 9298239969427482083368) (lf 12416622761) (lf 12416622761)) (node (lf 16443613413) (lf 1004411580500721714) (lf 16443613413) (lf 16443613413)) (node (lf 3326247) (lf 990883183660941348) (lf 3326247) (lf 3326247))) (node (node (lf 121506840682645) (lf 8855193839290336739344) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630279) (lf 837768492375031860) (lf 1630279) (lf 1630279)) (node (lf 139104127590573) (lf 1044950569250971730) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408225) (lf 7453367402570055188518) (lf 3408225) (lf 3408225)))) (node (node (node (lf 11208302727) (lf 119859854393368) (lf 882803388063383602) (lf 11208302727)) (node (lf 1044936279962468488) (lf 138546787123224) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 133605361344659) (lf 122604673597448) (lf 133605361344659) (lf 133605361344659)) (node (lf 140753864818872) (lf 882782497342259212) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 3154255887) (lf 810743601377476654) (lf 9003074065242245660740) (lf 3154255887)) (node (lf 12550824083) (lf 774711499179786280) (lf 12550824083) (lf 12550824083)) (node (lf 16913244316) (lf 120952655151140) (lf 16913244316) (lf 16913244316)) (node (lf 17249050865) (lf 115458653700116) (lf 17249050865) (lf 17249050865))) (node (node (lf 85771907383428) (lf 113256140750883) (lf 85771907383428) (lf 85771907383428)) (node (lf 138001260109995) (lf 837764094328520748) (lf 138001260109995) (lf 138001260109995)) (node (lf 15503777959) (lf 1004423675531460664) (lf 15503777959) (lf 15503777959)) (node (lf 3178809) (lf 15570108452) (lf 3178809) (lf 3178809))) (node (node (lf 778255) (lf 9297942718657935556624) (lf 778255) (lf 778255)) (node (lf 1712325) (lf 98962489638964) (lf 1712325) (lf 1712325)) (node (lf 16175194287) (lf 81372987424776) (lf 16175194287) (lf 16175194287)) (node (lf 3375473) (lf 120957688315946) (lf 3375473) (lf 3375473)))) (node (node (node (lf 9740061028098951421956) (lf 981891931620196380) (lf 8707746009480191049784) (lf 9740061028098951421956)) (node (lf 8633913991695749628042) (lf 9297915703657241051164) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12544308438262509879316) (lf 122604942032908) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 2072701) (lf 129751768203276) (lf 2072701) (lf 2072701))) (node (node (lf 10035172900632860393480) (lf 95668451147822) (lf 1044956073788506204) (lf 10035172900632860393480)) (node (lf 33538930286613) (lf 6862999535715749363752) (lf 33538930286613) (lf 33538930286613)) (node (lf 843843) (lf 1004423674323501094) (lf 843843) (lf 843843)) (node (lf 3326217) (lf 990873288056471572) (lf 3326217) (lf 3326217))) (node (node (lf 10330428900450345598984) (lf 119859854442586) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723570860061) (lf 1135001672419541036) (lf 68723570860061) (lf 68723570860061)) (node (lf 1908965) (lf 945863680263340100) (lf 1908965) (lf 1908965)) (node (lf 3342661) (lf 120952453562404) (lf 3342661) (lf 3342661))) (node (node (lf 6509830173) (lf 1080943082922999824) (lf 6509830173) (lf 6509830173)) (node (lf 981897982089117834) (lf 1135009369000771642) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192107217) (lf 1098953083654012936) (lf 132507192107217) (lf 132507192107217)) (node (lf 3539325) (lf 107764488110136) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 1335435) (lf 79169334018064) (lf 115461874925636) (lf 1335435)) (node (lf 88255274414894044026257412) (lf 783720896249823256) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 12322920488879339945998) (lf 131948912312384) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16846315699) (lf 936849886690082824) (lf 16846315699) (lf 16846315699))) (node (node (lf 13624500363) (lf 107213658685480) (lf 114362765885500) (lf 13624500363)) (node (lf 129753983303820) (lf 810733701276532764) (lf 129753983303820) (lf 129753983303820)) (node (lf 1810525) (lf 882786897200971796) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975724) (lf 8707773006888699510796) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 3422740499) (lf 1135006070465789987) (lf 3422740499) (lf 3422740499)) (node (lf 12013854871) (lf 927833888658145320) (lf 12013854871) (lf 12013854871)) (node (lf 7852597349) (lf 1827024) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 8117513229723985657876) (lf 3440927) (lf 3440927))) (node (node (lf 1286173) (lf 702640712344371216) (lf 1286173) (lf 1286173)) (node (lf 565315) (lf 95663954591790) (lf 565315) (lf 565315)) (node (lf 7584194667) (lf 1004418179181199434) (lf 7584194667) (lf 7584194667)) (node (lf 3391829) (lf 1062977062656868388) (lf 3391829) (lf 3391829)))) (node (node (node (lf 10000343173) (lf 95668450738200) (lf 15839395948) (lf 10000343173)) (node (lf 57728185999399) (lf 98961684070424) (lf 57728185999399) (lf 57728185999399)) (node (lf 132505178595473) (lf 131948912312406) (lf 132505178595473) (lf 132505178595473)) (node (lf 16443547829) (lf 9002956938666584981512) (lf 16443547829) (lf 16443547829))) (node (node (lf 95117487743109) (lf 107213926957100) (lf 9002920942854914785348) (lf 95117487743109)) (node (lf 130853629116558) (lf 981870486714220572) (lf 130853629116558) (lf 130853629116558)) (node (lf 68725987057693) (lf 122607492284452) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 1098959680723779604) (lf 2056431) (lf 2056431))) (node (node (lf 15944596496403) (lf 10939449408) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 783720898799976492) (lf 1531963) (lf 1531963)) (node (lf 1892455) (lf 1062947375842844722) (lf 1892455) (lf 1892455)) (node (lf 3260715) (lf 11408850980) (lf 3260715) (lf 3260715))) (node (node (lf 8117288054694580748428) (lf 6862963493724590800912) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12027736546106338197510) (lf 927840484519837748) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 1135039063399415980) (lf 1044956066809110620) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3514795) (lf 8707755006783841157158) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355901063) (lf 138549404860440) (lf 9002902918560800620594) (lf 13355901063)) (node (lf 90068884478223274941366282) (lf 131948912312344) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1089990970752647314) (lf 828737104602660872) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8389615675) (lf 7305658327697637818380) (lf 8389615675) (lf 8389615675))) (node (node (lf 9731956875) (lf 837765192699297838) (lf 8117513257211776352326) (lf 9731956875)) (node (lf 1482805) (lf 8043555127638289121320) (lf 1482805) (lf 1482805)) (node (lf 778327) (lf 129757338239012) (lf 778327) (lf 778327)) (node (lf 3195139) (lf 134150351650836) (lf 3195139) (lf 3195139))) (node (node (lf 98966516703364) (lf 13086933076) (lf 98966516703364) (lf 98966516703364)) (node (lf 137451504287898) (lf 9297996777246626889772) (lf 137451504287898) (lf 137451504287898)) (node (lf 1621357445551800420) (lf 122608834625596) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3350935) (lf 97860561813540) (lf 3350935) (lf 3350935))) (node (node (lf 1319055) (lf 810727104206766096) (lf 1319055) (lf 1319055)) (node (lf 1908945) (lf 1080962874132316212) (lf 1908945) (lf 1908945)) (node (lf 16040911023) (lf 7748299118475156291592) (lf 16040911023) (lf 16040911023)) (node (lf 3506545) (lf 990885382684377130) (lf 3506545) (lf 3506545)))) (node (node (node (lf 92918464454789) (lf 1080971123422527516) (lf 8707773031077955321912) (lf 92918464454789)) (node (lf 59926403964965) (lf 774704902110019612) (lf 59926403964965) (lf 59926403964965)) (node (lf 12618104422856248672278) (lf 122604942229516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 68727329366077) (lf 7231952416195958210572) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1224996691971784712) (lf 1135002774548742190) (lf 9003002015344788996178) (lf 1224996691971784712)) (node (lf 64325255864341) (lf 8043591156435308150824) (lf 64325255864341) (lf 64325255864341)) (node (lf 1925349) (lf 14966669354) (lf 1925349) (lf 1925349)) (node (lf 3457297) (lf 936856484565254164) (lf 3457297) (lf 3457297))) (node (node (lf 1946378251) (lf 138549404860512) (lf 1946378251) (lf 1946378251)) (node (lf 35738221912093) (lf 9298239971626505338924) (lf 35738221912093) (lf 35738221912093)) (node (lf 16175145129) (lf 1062957271447494724) (lf 16175145129) (lf 16175145129)) (node (lf 3342663) (lf 945863679390810148) (lf 3342663) (lf 3342663))) (node (node (lf 4362346513) (lf 756690501989793816) (lf 4362346513) (lf 4362346513)) (node (lf 6241738821) (lf 1080966172667183162) (lf 6241738821) (lf 6241738821)) (node (lf 141303419347153) (lf 936839991085285384) (lf 141303419347153) (lf 141303419347153)) (node (lf 107214463729699) (lf 120958627840056) (lf 107214463729699) (lf 107214463729699)))))))
set_option maxRecDepth 524288 in
private def p30372 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1648fa8232a3f714e41da51f98b5616c428c51f780c2155c1e451f581d6039c01343b3873e0eca8f9c50b003608ca8f7c4db0da613aa8f5c6d3097205148ec919323d53ee61b491ee9d87199c26586a088bb0eb422e4ec19d823b0c23a8fb89d8311b42348ec0a3e30dfc8f7c4b923c147b6071815ea3d707d41b491e98302069a863c46d218d479e23a846d219147960cd80df03d9478e0fb87c1034e1c6e3b6871aa3c3080c8e951df831619842238486a3bb19a41ae51c1a3823dfc75b84671f0113be26d84eea3b7174c2e88518a3b3136c0fb84b909d543fe02b803f010d3a86200840f1d41434679490d108d643fa7e1c39f0072053472283b288bb188422e4fbb8dae16d434f4ec59d8a3f0c2358fbaa3af32dc6de846b1b0547568138edf08d6411a22ec13908b945d636b9175239214628e9c4db0da613ac8be91248e871d7c3a151d1825e117a8e7c0130036021a8e6c017010d472e2718458a393155436242c9841a0b228e3c28d1ca547161d6812f08b9470e334835ea383470475d84631d794706238846b1f2945d636b9174a37f0eb422e51bd8a8a013c2b2807322771f4437ac7b30de91d2e44e884f066624ea375d13b0e95184e06b82ae8a97152c30984fb044a1bac3e551bb8cd20d828dcc191038546de2cd809f04e93ab610280c102253a7629085649d2f177c2ed85189d2b082c04582609d233a4474b8e9508023ab274bce911d3a0ffc74b51b58a420eca74ec4051d233a7c74e840b1d21433e2038403219d46ce105808d04c11dd63d987748e131ecc3844e458eee1c2e3af870a9c7b38f472284691c5946c628385090ce91f9e27f85010ce91cf60a481a68e6b14c42a891888dff080436785cd0726035c19f87b50f761fec3ee874b0dfe1f6c8d782af01fa03fc2f785f10a8e0134045858704c21cf43f38735044946be2e6839301ae0ab28d6c7f10fe61f621ccc6cb071e080c1c08398a3571b341cb51a989b61b3c27646a7818202ec3538059004d45a6292802d22d1469e8c486d50d8946961d484e50791194632886c48ea31fac3a841178b4e168c5be4111822e077c08847a381ca043a3c8c7910a5a14a486b47919f0a14947c346f18a3218d42dc46ed89b61e8c3d286f10dda1ed43c884ed03961082230c13908c1468e3798770a2f70e3c8bd51a18752016c07783c8a33f009c89582db0649467604a83f6a337064c0c783f6a3331d848cbc7fb0e95465626d84ed034a464e3db91918fe61c5a8c7d13b0f19462633286630a31033e7a88fad0472384a065c0cb001a033a119c20f0465439e04a83f8a18b40fc200902e9d4f3a9c862918921713a9e873840308023a9a873d0e7081e3a6a8c6c66709961a8a8c5c1830911462620484011d25461e2e685f0886b13940778434a30b02541fd518389961a928c0c5310b1e16f28bfc0e3022145f63b487bd8f7e1ef28bdc203073545e60219141004d45de33891758ba21b120e3c4e30ce61b120e2c1c503b6071a8b9c2f308ea046c0a751718a4608728b7c23922db086c8b5c0710fdb1ca4379c7ed0de518162eb8604a2d3081c8b3c3030512087a8b2c7cd0ac9458e33486c4a2c3091c10d515f8dba1dba8aec20700660a2c10f515b840e0c0c13d821ea2b303140d781b503d91b9637287e30c611e063c087eb0e4d455e28a8501076945562fd85f50d89454e30f867305b94546236811d029d453e2968307043d45360fb81d909d61c743fd87b4a2971cac383c7d50e0d191632286c4a2930774193415f8bae0afa0acc15f001e05628a3c0930189451632786c48c130eac8a246038c061aec30451458b36027c1fc51438c2e1b128a0c12b025207b221ac5e10869443e27285e108711a9e0d781b5017607b4094910e8d4b1a9435c86a6a21f083c0638027035e06d4887473789ca10d2375c6eb0e6d1df63d9877ca27f44dc80d513d8d6e17c43fc913b8ff61f5a3bcc7eb0f011b7636e8778a2731de43f587cc8f131f743c45133874e44ca39cc7eb0e7144de20290208f371b943cd51358a8a0efa3e7c5650dc31b843e747538dca1d4a3bdc6e10ef51cce3f68732a26714ec1da47318fd61cc23abc7310fd61d5a898c1fd09b601bc276912f820244b63dd85c38fba1bfa2dfc5c309fe16fa895c16b02d2009a894c66703261262893c0d701fd07560ea81d10cbe0d4434587590ff61fba892c38f07311bbe2e686cf09ba035c10084ed0f6a1eec37886ef0f4e1bfc3ed848901fa10242f7407980f201fc01351239cc20a2c7ed4bf19ca63d641428f3e96b32fc41bc836516b22d6c2508b5697e3448c5f8836d16ce12845b44bf197e612845f8512396c644861b68beea23f07740f181c2a23b063c0c983faa237446c83f840f20dd446e204840320ed44662079090a22f077c0f281c2a227444c746840d2165444e207840b1d15086e103821a9edf3dbc88990549cf739ec72a82f11d1d444e8898f7b05c6416a7b7cf6f05f20b8417a8f64a223444417c82f51eb5445635c819106bd444e17382fd1ebd41b67a482f11fcd41568368f6f9ede0bb41818f5c9edf3dbc1749054a2233d1c1819004a0db3d9c82982f120d9443e02e81eca21b01141da4e47808605726e4d10d1b9200a40168e469b9344346ea80331b9144360158031006e372a885c28305123cfa884c203072d) (ReplayFast.packedGroup 6 0xffc73652c98f1a107a963c25d1f994b162019024a5870fac960c5cf083d4afe33686c4a57b173c15652bb850a17ba95cc565256f1b8439452b5a56a1034203901aa56b40842019030a567166413b52b18ce20d82957c0d70b9a1c0a956c26324de07948dd52ab83020da40d452a987061b3489252a7a45a03f293cc1f322de0ddc93c52a581ae03f2951c6cb09d54a8613186b90d760d840f2926ea30f1eec3e385c30f6a465c06b85cd230e184c12080fe86a3197c1a842718b2209c294fc2030da613ba94ec6cd224a4a6e34587c50ec54a660ff80ad24e54a5e113832703d2057a94ac4ef241e05da949c6cf23fa486a948c1d124e54a3e3978776a51b44b4277528ba32e1bea944c66107d61222943c71302ed4a168958326a507037421052818ce6127293fc57f0c0d49f62d98518a4f702fc05c8026a4f3060425f81f70f6e464405581a8a477172c91d527781ae49ca93ac043018d49ce892924701f949c6071926f84c60af23afc5a30d92131c0c1865d07d61a2c3af8488a4db1a2c935c71b0fed49a60428110a4cf15fc301526581ca0452931c18b0911498616b8320a4bf038c756525d80ae08ca1eac0e5086e181c1ea8114a4b71b2c25d85a9243d49662a88232a4af064c24d410f83ca043a92ac65d09111d7e3af87f4a46708042e587efa46617ba0eac65f0d1607543f791970559494e0ce8673093517ce0a281a68bdb17cc35485eca4a307dc275524f83ea4922926d24324971da43de84eea4931b4489252478e021da2922c0e30579490e3699124a4831ef43a7523f81c648a291ed17d09d548ee06c841ea473025406652378352464c27552358cce126a3f0c76b0fc10a5605985a7052948ce91784ee8e271c4c3b452318cba121e2238486a45f1ef43ef522d8f1a1bea915c0e304c648a62eb82bca44f178415e52258b9e0aba911c0a10b3a0a72910c79b0ee5487e27591fd8d1647963e287b6a3bf486c8e3d12d01fd46d61208f56a3571da43de91eea25f0804056912f09d5014e029805503d94656373871e8e0703f42f787030fc1462e2ea8436a2eb005404351738a5648023eac65d0fa945c606c80fea2df1b2c25f84eaa2cb11a4768515b8eb61b2c25f91598f7a13aa8a7c4410c0545363e385eea26b04e431082dca24f083c8ba46a780861a9a884c52b22c9433e02191588de314dc37846ef89b645322a5c4a30ddd0826104854a8ff707dc8ca47f9805a45ba3f9c20f23f91fc627191e48fd713748ef47e98812433a3f1c02f23691f7614491c68c270e4c3094735841e1cd23edc38f23551f5626e918a8f970e8489a47c9806e453a3dfc52d22b51ece103917087e700e48b94217840e085a1cdc38f07350ab61c982ac84c3082c130425f8416097a1d1c3a307e51eb60ff912687770e841dd43c187420f02112c2090449088e1048222855f0e4c15742ab87260aaa1a6c39106990ac61c982b0843b081c10e4219840e086210fc207043d0b2e10682ca8edb0e3c8844397871e0e5a1cac38f072911461d28450877b0e841de43bf87420efa1e1c3a10785113e1d2844e88ab0e9422a448989ba122220fc4e1083d1c5e3b687168ed71db43b547038eda1c0a0ecc7bf03b11c663df87188f171efc3c547958f7e1e523afc7bf0f591c063df87008e271efc38940098ebe0022397c75f0e5d1bde3af86f68eab1d7c3aa46e78f661b9a3cec7b30f391f1e3ee87da8f271f743c947498fba1d223d0c7e90f411e963f487a48f8b1fcc3f847a98fe61ea23cfc7f30f3d1e1e3f987868e8f1fcc3a346b78ff61ada374c7fb0dd1049e3fd81268f4f1fec3d3478d8ff61e323acc7fb0eb11f0e3ea87e28ebb1f543ae47238fd61c8a36dc7eb0db51e5e3f587968d6f1fe435b44fb8f8e13ea392c7c509f51c8e3e184fa8e431f2c27d471f8f9213ea0ecc72303b11c7639081d88e2f1c940ec47058e3e0762374c71d03b1049e382812680131ba400446e78dce0022371c6e300111b7e36f80088db71b6c00444ed83ee136c27687b70fe61c5c0c081a70fe2197c34487b50ff61d64179834ea2cf081c2929166a43b011c1da435387220d4a1a5c39106950d3e1c8834e86a30e441a8448789ba121a23fc4df08fd11f626f847c8903137c240442189c21082229c3a508a513ae26d84ea89cf136c27344e989b613a28fdc3a723f547be10191eea21b0e9c88651d1875a474290dc201235145ee369917aa36716248d9519b8756466a8cec3ab233911863108460a30b0eac8c2515d8a5245728a9c21322a5439e1d590e6a2af01148ab5129899644a221cc4e5087109be108826e84e708441394271842209c224ac4e309290ed61d383b487fb0eac1fe43f787560fda1fac3ab07e910ce272843288631394218443789ca10da22cc3ad08b109d6108827488b70eb422d42dd84260b7213bc21104ed0f261d483c887f30eac1fc43fb87560fea22fc3ad08bd1276271849c8933138c24c449789c6125a24dc4e3093544761d5911ca3ef0ea48fb51cb875a472a8dbc211236d48660239132a42f3d6c23a8f4aa42b175c3035213822a0164119521182ea483e3dc870f8fd21c3a906c4b723c1482e01c83b2a413053c72283b2a40f175c300520584c60d6a901c1910379480631787e587661dd43f24ec582363f0a760cec11d8947fe38487e4a3fb)) (q (ReplayFast.packedGroup 6 0x138c266544789c61394a22c09f0b360ff2a21c61b05b9510635484eaa87f138ca16543d808e056a8ffd1ff0c614af606e92bca87750dc2755439823a183c8ca5437a45e17c2971c7770dee4b8c9e7543589c650baa19c619239550c60de84cea85f04bc22d542d875a1182a15c30704394b8e3b886e10eee1bdc3b786dd0a8a503c027856300e2172c0fc92e2990f321c8fb8c78a853138c272858f07e94ba6365868ca523131c05581f30d920e0c94892e8a84f2b142528abea59719cc0ce8360a56b4ad49654e499c923b4c2018ed0a84b083c12851638dae458aa11d353237d043e0ed810e84470144111542187b60962a0fc667092950762c885bca837163c1fc54198a0e08caa0bc59b07f55056266819309ad504e26684d72823064c24e540f8a8a013c1df540d8b0e0a1474a540b8a8e0892a04c5450ac9501e320869ea80b00ec10f44f3806600b46e7426984d206641ad42cb806e0d0408d82610e7e1ce43a98727059613cc10f540380860574a00c01d0199474624591d0a7ff007406453fda5521ba43b053fb83ea4ba29fcc1250c2a114a9fbc69b27eb14dc32153f386d62d129f8c7e50c614fbe1958312a7db05c47e153eb802a03229f4c00f003a031a9f3c28b04354f96038913b0ac54f8e2a28562a7c318648df53df80764a3c10d51a3805e0ecc8d18070a7bb14ac17e93c780764f1a9edc2a30532164413b53d98a0e17029ebc6f5279d4f5628385b8a7a717942b153d18b1e439a762c4751d894f2601d93c904394f3e0278072a6f300dc0b8824326f14f3630c91c4a797002c00b815aa7931ca43708e9ca78f4a3c10e53c58bce08729e1c04f02e201ca953c09304ed1f2e283853f21ce106c1df45e7805e103c2008545009e1c9c39687290dba1bd437087cb00e601c42b181f901b2179c95353c18b36027c13b47258e4a15929dfc5870e454ef600783b4a777148c9dcd2b90f65152e0c586610a954ede27080dd03b14ed63bd86dea767163c8c253b1802a031a9d7c53524394eb62118608877715141dd53ab891646129d4c53b22194e9e2c785b8a74b10fc08a53a3829a47fc31753a186d22ef29cfc3410b0e3a529cec1bb1c8d4e6e29c8040a7332a6c54c836b15454e5e2a2804f07814e5601b814d2296087274ec5451d394e4e097815aa72314ec020c04107694e3e308862ea71b18648e8538b8b9a17ba8c5c43f23154e261c8865f0d6d4e1e368927383fe49ca9c2c211041e0aea967c6d9259d4e0e30f86c4a703197c345537f9de242241838f68a61b009c8fa930ca6fb02ac0f981a8a6f716442dc52c181ba4b02990c20101b24c84277537980e61fb410e537783fa4dd60ba870f0f7213ba9b9c19d0ce6126298ec6cb26394dc606f80e1004d491e923839a869f060432f834ea6df1b2c25284eaa6db128c1f590e4a5cb0804972536b897e06a29b4c4c724d94d9e25f8b28a6cb090c7ab53638a5e0eca9b0d1e50d1949b61bb926ca6bf383480082471e8d4d768958027059e0c928bcc093042245e29acc0930199045e9ac811716f54d6e1ef8258a6b3045c2d48c46a6af1694346535583fa05da876c18d037942ee74887e92176103c8765353826e04cc0f65351897612f42518acaa69f28b42d18a2aa69b16a42d38a62831f070c8dc818f04e94d2e25d84bd096a2b1294ac1fd25294d26005801501994d1e0fd837d0d9a0cbc1cb5345832207b27f2c0ed0baa3f929a1c19106c14d0611382c0a67f17840778436a67b3d24733827d1f994cee04987498b2209ca3a2c5cd06ce097414987450e92465c3b382ad03964922921c2032485498e3309262a67306448e1533783fe46bc36891970ec20e6a970c1f30d9202ac97047d78d6e1f5a99ac0ab03e645be8b79333a25a03f2998c19102c903ae075822d057d1c7638e80fca65f0804996d28d01fd08960268224a633178498c532b857207a41945329879a10e2993c14303e2069a992c1f722dd4c8e32e868a8dff461c37f5321883e4c7e3c987baa63b13ac8f2868883ab09740ea521f8d96487a98dc3ad0756125a98cc0ef057d4c5e12e91aea62b10d48db9226a5274a4c0bb5313832e07b2935d26b03514c462e682210c2549b60c0865f24da06a2949c70f0e0945362d286cb24364a4c3dd86af22994c3e12485f0a28f010c8a340c580860312276c4bf09d94c3613282bca6170e443ac86e9069e058416183248e4b1b843925307844e4c1c15c5309844e0afc983c1e9064d4c16131922781de489a981c6e70e814c0602291fa80a700fc0298026a5ff00fc97ec053010d4bee8f284eaa5f3079408a52f786fe4ba297ac12d02b54bce862901ca5e31e943dc52a7a54e107a7f2c3c7086d3d067a082891fc94bbe12d83609bff38e46f8823b1bfd06960a281a4a5db13ac89692a48f531ea43db52eb80de03fa974d12503524b9e38c8768a5cb036407e528fa51e0eca971c0d90e054b862d192aea5bf1b5c2da8604a5bb01941f346e3845a0b5c013416584c646ea0b1c16502c60b243a986e2a5b7096c1a8c18106a14b660c6818f004d4b5e2ce829aa5ab06540f6435186ee0d4238ec5c30e394b4e11083268f1f1ea43c747d78fae17ba968c191237505e6277920f02f14aee2e680d70f6a1eec8cb85c30f8e46bc95d80fca59f15fc30052cd8cd21a8a965ce731cd2) (ReplayFast.packedGroup 6 0x140ae8d4d05be010c0dd946d1a61057616f8043198633640dd8cc502ba0b840968cbe8783138c01d8cd90376134431e8158800b118c29083a101b6138c23084fb0dba11343918005040e08341e08cbf088e0c34489444d8a42138c224844d0c2a2f7418693c9197d13ee2718727043a316466c44618a42160c2c28e95279233321fec1eb0ab611846398c9b18f250d467a83fd0c5e33ec234846519da516467b43fd8ab6118464d8c7318f232e4382943519ea148c27d8cfb0c1e1b0467683fd24011b0667d943519ea1b0435e84e328b651649808cf119ee33e434e94548e0b1c146c98cfa8e0b07ac317c64d064d11862308cfb07e213ee26c84fb19da0ff429083b30ee21b843268e9d19ce091465c446187e213ec67683fd0a420ecc3b987c308c233d4307862f060a33a2230c46119da13ee1eb8cf288c3138c1d6846119ca0fc429083fd2866472c67d860b05e6480227cc61105910ff601d8cb887e313e438283f107fa0c046ae943308d6358a1fec3f128661c1429184d907fa11ac3268d53048a4f221fec3f10e0a00dc29184f90c9a3524122821d0e521b8429180db0ac90fc627c8d110e0a148c10384f9027a13641d080db09c6139423a91d7075a118422d91cb1a86046400e860b0a1e0bbc1fe8da505921d4c27d831507e11c1627c8705199211d467047058e0a50cc66a470589f211ac66444f989f214048e5853b0e0a14e4a2b44f98082136427184f9221a1df49de845a8efb1df4635846d23fe31d23bec13d1b921df45e6c3d719a11df62918247237a091c29180db028e4ee227cc4f907ae1df42338da88efb0f5c6d647058e0a370c2368db48e0b11cc2338dbc89f350cc1eb8dad08e636ca27bd40f0efa1cb227ac02b278513662728d1523ee338a228d3d30885036e06d85450a8e11446cc8ccb060643fc6af44518c9a15142a381eb09ca352c22891f7064d114606d854519960bd46af40db8a8a036ca23416f848e087206dc5450a8e321c06d847508d63664a198c9681b7321c01c85450a8e2f3c624854309e213d427b84f90a7e13642728c4b1b320ecc3b787770f2e1c2c67791f7234a0f4c0258c651a0e3394a1f830b192e047422984511f86053c36d818302ce12040b78bcd01b61c12677cc87007213c45e785450a8e0ecc3b7875109ea34dc6774d0780720ecc3b787511a0d34de18c8d369897321c01c8d709893139462591f7189135c627884f52401321e2a28547179e13c427a8c9b199650d4326803b192e3664234920098b306ec2674bcf8a8e15146a584f118b250fc6438c65179e325ca23811d08d64fb264bc4e519ea47dc6c74bcf979e326a643cc59287e15141e98d8f179e325c6c38c870a8e352c27883dd1ae24a3c64384f11996091410e4bcd89ca2f326c3c5450a8e11ac2368d7127223662643c03907ba35c262ccbcf192e316401b8cca98b3332c5e78c970a8e15146a584f10a7e1394122821d0e5a1bd46c391f707a631640b88c869b0f151c2a28d4b048a13c410e87270ea22f3c64b84f51a6f34dc683c11b0591321e8d2804b00e531962728c6523ee31625e7c5470a8a156c09e8ccb18e6321c9df8bcf1a0e15146c394479ae20f2c1eb8d8a9b0f138c2728401233a361a9dfc55b243b1af432b50ff89ca47dc6744d4b89ca352c8fb8ce6990f13946434d93860633a26b3c50f0a021702665c4e5199531f663e8cbc9aaf024c1394d4d9aae0bd46b34c7d979e326c6398c7d00860b7c326815b025a34c669882e305ea34ca698cd4505d234c237bc6f70efd2f3e64d8bcf243234425e7cc731a52138c63e93b3179e0914a248d2509c64ecc32683ff1a992f3e01d8523043a1ca437085651b0e51241ff8d9287e3138c27283f107da2f3a74ac4e309ca02541fe4dc78376138c2674d97841614749df4d419a3210146964cff87ae3222639d46b2852326c90e8cdf28d634a4a388cff28e632d46838c73289636ea683c4e50a8e15146cb4c7398e6511c6838523040e138c2728d410b060fd2639c08b288e341c019852309c6139437c8727043651848b0823504760b7c6398cf9007e43fc07980b5033e0fdc00e81549a830e9439c87231d2a1854307833f1a82517c6e35473a43a326a3fcc04d0ff14876a3584e309ca0fd427f840f243a344267fd46b288e33fa683c28b04fa341aa38d42928d551b60968154a8d751ac6968c9b289e51b4688546f87c20432a36c4031a3151ae2048d188abf157c3b851618a4645826cbcd9723ee33e2a34c59104e9332e2a38545197247dc66553f78c360c349fb51ab874a11a43f14ca584061b4c8d5839a992f13942a38545192e47dc6524d8789ca151c2a28cf123ee361aa33c521048e1592997c0d9265d35c627285470a8a33b48fb8d709b33139467d91f71b31519609682dc9b2713942a3854519ee47dc6c95463a45e17baa30c5230066087a9fcc48527f1157e370855ea8bf186c096945d861a0b72a02c52f2809516e27184e5233950c6271869b09a547fe9d481e103ce138c90c9430877f01442a683bea2a3183c8ff9150a8b301148fd94568e0b1e9438254578d821af4271869f09995156242867d1869514e28093bc8dcb1b943b953d989fa4f62a28c52b1f85512634d9448a89f14e490e544d83c2079c2719430a897138c27283f707ea0074287845ea893))) (q (q (ReplayFast.packedGroup 6 0x13a490781729d1b428c7469096a92f0e2453f548f866e089ca4754958086055aa49c2270676095aa48c6bf0d761a7aa47c2d10645523635d833d0c6e195aa45c213075a188428c5149844e452241dc83b107a1462467c8cd119e1462908c1fd028a48448ec54898672195aa43d1d31442289c0a48a00a9071b2ca4145838166160aa42c0f103d9520e25d84e6a903025c139547fa63e3452a3ed1bf09391e3e684878f1a2951ee0a38145151d51e60058015040a03321a6c65f06994bee97d93808d1b1304315868ca7a702cc9e9547786fa1db292ec273012e04322bac4410aea180a909d25d242548f636981fb097648f49a354758996495a8c9c143232551ce00e801701e151c6301946b87c209628c9c3892325518692e935707cd516697d92e8a6c312fc992838926c1515ea2c9457154151660a1814517b1515e0a38ac2a3a7515c8e98a7aa8af050c0a28b48a8ab019412951e3a3c613aaa29c22704a1512e0fe81f913691bde37b8070a893111c23f5447897e0e0c3b65431844e509e19b8250a8470b348e1540ba3861bce0f183288dbf01c437986dea80f126c24a8197237d4fe61bc9288a7e71b3c27753ed8d9e139a9f3c37b25114f4e0a181aaa79315149dd53c5809e49dc9f153c386aa07b288dc6d325293a0609a81ec8a9b446c7428e7f08023a021e1c54d07854efe0ce819508bd4ef60168cf9009e45aa9dcc03b04394ede35f86bb0d4503e689680f884471534111539f87061f6a0e4c18324d64c8a0d6c7a71a1106ae0d581c903594de635f86bb280d073e0e781a6a32712fc9929193035913b636584eca6d747dc8d082b89f1702540644e5d9f0a39742018f8aa6cb06741b151a5a34a3e2c7c283ff1f354d5e0308232a677015c02a8328a6270cbc56b530d8812107a8d1c04f23454bde0158deea587168c5a852ab82ea073c0d1528984064a220aad14102a94aa60f4810c8edb47bc8be876ca5131b4c925876ca4ef44ec03852398bc2110a904c0e5240310f408a51d7844e0c9a8e9c147150546f62128608a34b46947c084051ef94696200840b1f11467e2d18ae4a3172dac8b0c5a316d9454607182b8a2531eec3e385e8a1ff0ad42f14dc39b862d7e87f837d06ca2d7a87fcb5306e22db2877ce8908023a1a850d0a11efa102472b50a1881e100472c4e8d88063a32848c09301913f960ed81e502193abe86b90ef08063aba74ac361268606640664dc396a24fcc5a14dbd807a03226dac205037936b657185a9166d369621290e69b3300e423a861122e5364e0b392949b1f2c6c1c58a6c9b0f08140864d71823613e26b5cae514ca0e0c56b46a7841e1a9a6b1c46d22a1357ea19942285970bac1654d5da70a4c320bcc1fd02f11b8e10986e29ab314548cf462f894218ba2f3c5270bcd354e29093c89a9b0bec9bc4d4b8d924d5a6a4c1f726d534de0ff927689db0dc42764c798a9e31e2632c13518c91f3e10087ce82df148c0b74d3180664f9a1e0c037078134b6290920a9a430e4c9db428385064e7a68ac0dd258534260c592889a0f07fc9524ce38402474a142c28519c508a60b5822899f70dfc9274cf9805a458267bd3a928b133d6120940a89e700ec279434f86ee0d3a3f1c1f525511f261cf87e2840f081c3e4476d8da61db2679c297267533c6072918a99df10ec7f24ced89c644a2674c1db03ca044a673cce719d224dc1b4888099d30dac1c1886e99cf248c4a7837710e13396022923887fb11b41fe4ce38116161c12f4cdf89160fea66cc4a123dd332e01f815a9987153c3624cbd84c64b2a65cc093011e0af2210c4eb263e108264bc01d001e042c0dc80c6990f064c24c4c7d8d7e188c8ed4c798b1614c428c405b80b607b2114c229064d31d6124936498d7081407081ec98cb079c62cd38305b921560fd817490a7214c42a8518989f313c20584012141313e84a84052121312e6258c4f1782050c5284c4f8292051451e4c4b940e2a6c0a38ab298930d941b48a9e97bb166c04f84cb07f52f3e78d8f8f060e43e2489c5d90a311f3e06b933324351df60fb86d325ed1dc62d286c90bdd1d4e04e849107f51c2e04982748e0b138c98946c18946486a317c7eb0f5213a22c2c1f7034d160e0fa92aa89f71f043b5917a88c3514c22d43fd806e0c1c8a843f1852e0322002c00502bb34441eb8d1e8063509c56040058ab61484002815d089a0ff41228cc518ee31cc01881a107e2047417b920887fb11340ae800509b214842ad83fd18e631f427d8c7718fe3244230803b05ea4f121fec52107e200e408e83b30eee1c2c39783c1198a31dc17b83fc89f7156c63983e119111186290855b189e315c639803107820fc4947444d8c9a342a1fec1a1029d0f0617d821c800b00140aed4331a41001626c855b000a057463e864d19be3564122844d05ea35aa0aec0051a5a05741e0944919b10f0627193b307fe33320aec4e32766057401c852107e20ecc3bb870b0ede1e5c08e83fd048a0f040a7819f286234646928d0b27f20c6468443c1848a342c1fe83190781057601c852107e20572226c5210ab631f49e48cde800b193400243c185de3422002c0051a16091465e40058a4200141e08c9b00720ecc3bb872f197a087417d8d0a8783113420583c0889b14840aec0db07661f3c3b8400589b20fc42318c9b0782) (ReplayFast.packedGroup 6 0x90c6fc42d185aa0b442ba85d7294e174c2e8832b276e127ca4886392216233c65288bf29851b0eaab82d5088252d40ed85d70d865652168c2d50882175c2e9955703b652d43618e212b2a0e9c1684e21888252d42fa85d70ba6555ca3083e707520b42361c6c318d64d22168c32904260b448fc4dfb823a11ac7e142d58c7a46d416a86bf0d761a7c14b9151296237ea701c3172ab20c4a6fdc6bf0d761a7c06080b9017e55fc895832905a20b3ca94927b0aa653da16ad1b5018202e405f82d5004a37ea16ac555041e1afc35d869f05aa005c6fdc1571beb0ce418b4deb862e0c6418a4de59e6237ec6fa8de5047e37aa6fdcdfb048a08dc7014dfb9bf63882798cf31049208f41218f389e633ecc79882411ed93ece12382391f6546d631e91b49f3f149c2908f9eab2f148c294852f21a556562aa8232a36b46d4a485593a0a211d476e51b5a36a527a6fdc23b1bf5564601791729bc716dc9bc4ddbab22376c6ef84691bc55646ac8847508d638faac8ce3108da38aaac7c46b1f2d46d6ac793789f6b010ca894e17a36a385c7da8de6a36b56448da8f2cab23091c11c8faea347385c1228de69e9b3d348d18f4aab1f14c4ac1558bab164752ac6ced31db20ffc768558b88da11d480f5401801e50027dac247047637e2799d47d099d18c630786309bfb3ccc7138ded047637f2799cfb51ef209047994fb58472091c7da55899efe3adc2368f86ab0f40fc13f8fd2ab0b06748e155838672553aac0cfd9202609ec7ab557f8046084c0ab8314a8771904a1d51278d7e1b0c8f99126aad71afc35d869f26f250ee31c91da9f830da4ab54f358d9e50ea6ffcdff1f8209041238f349f833e4411c8fc0aafb0ad48ca516b805a45ac10e4e5f809e013472f557b807211d48b955798c1e18b2abbc0371bb555d62938790aae355c455b554983ee53faa84cf51051639ba885d50922163f6c13d8f58a9d35524a7455099f9a405413f8f48a96352c421e9508aae71b3ca1b531fa63e4b02ab8cbf306e62da2ab5c18127f553fe367956aa9d353fca7447458b4e1d12ab7c5290ff1552eaa58a8b06ce2ab2ab6c011003e0332ab5c5a70fdd55a6101956783f6216278fcf1f08d23c0aab2c6d10735558e25e8e72aac340bc80e83ff2075557e36885eea2cb459476b555da7da48be91785ecaab707ec0b955578b02555a925d24b22f555660968156aaaf1aec19e954caaab1b3c3f75553a8c613a2aa8c203249b1b4c9264b5b96b62aac1b38a888bd71b442f5554f8d76553631e8656aa970dfc1b48b5c96b70dfc1b48b5a833347740cc91c2aa9353fc0fd81f51415551eaa3836b07062aaaaa3cc0906d22b32169c26305a64772aa2c0a1053148de131829a85ab1afc01395290c720b5418a812f0c45456e27584150f0e1eda85ec263268542ee2c9842507e90d2e161834a9d23080491b435183ee456c1a847e99d2242ec3f48411081a42f2aa1cd15263e13a291bc0ab246d55061088298aa7f27bc1c489daaa570df4a9545f3898a17ca96dc75925b5266e4cd899d06ee2792a9ec5a3270154ee1b78371157554e601e80c6aa6f024c14d553584b20c74129499b86d60e0c4cd553386023c72a98c58b0b712ad62528ab4a0a72e8c5c1837117193ba6774905305de3d9aa97c20309dd54b698083e68563096c158552b86e22fd2a94c58b2a4f16dc28c55258f8a1a1207cc0f909d5548e9f48e46a9b31afc1e1c2cd29b20d7a028c051078526964d2837d070626624d2c9a506f6278a955c1f102864aaaa90c5a31745547e008801f018d4ec600593b0aa3b05440de551ba56e086297dc4bf25f5546629b85b8aa2f0c941258328aa130ea4a845515956e2fcc1bb8c20aa2704bc0ab55118aa60f22a87c4031e0d54363988cf4aa17168c90f5509875652c4a83c0e508655416a718bc917ea0dbc55c550381c2018aa80c6bf06be53ea10bc02d22d6085aa7fc20303ee07f450354fd84524d72a7dc59504ed53e610280c102194aa60ee92a8a9ef03840b58062a9cb13f4a7254f598462ae41bb8bf4a9e72aec2538c1ca9e318e47dd54ef84523562a76c2130a320b6c93d54eb86ca0dec1be8aaea96b0774a5a54e994a607c455b54e784220a72a72c4ff0bc5538ea718aa106d22eeaa71c37b06ca2ab2a58c50b296153862c983f88123024404781eca32b165413943b187624652a6fc33704b153762209266a5f3282c0a48a4083b7076c97c54db859a470ca6cc1e30649535e2c990e6a9ab010c06694d3803a055aa2ac55b28a952ce0ee94b2a9a30584194520181ca021490046ef894e060c3775237897a48daa67ca69028a2bf2a66c32b0645532e25e87faa9930cac12754a589725292995c211041e084c99554c780ca05caa62c7950ed1530e45e91daa98315fc12c54bf840213baa5ed2cb099d51de25b9476839f05140fd8383098a1f6c3b287690e1e1c640e754bb8d7e1aec35054b9a97229ec1b48b42a9730dec1b28a7ca96f0c94191816b046506660cc8272a96b07a408a54b383d2044aa58c5110bc51cf60c0836f0e7952be0c894ad859a0d7aa55c08504ad52a610782130645529e2ca8d56a94b07c427587b90f6e1c3c8c881cf839e05d2a51c02d22d633e2a50c62508ed527e2c585bc92271774489549d85a60d7aa4dca8b07062dfaa4cc4b9028a)) (q (ReplayFast.packedGroup 6 0xa1c73b5107a20e3e1aa0cc3fb2b365062b11c597091e0feaacdd417244e0fda9ebc099084e0fda82dc48f2b353be69eb872c9dc30bc418183071dc13b9e77382ef0602416a773cef905d23b9aa56c227057d4b6e85a8475212949b633994ac8e2b131c93696210b3a1c5496d829aa49f0da4927562183020ddc0d441c989660722b0fc4ff0a1e190a9dec24727794e669cc94eb2a762a929c6c48b27190a0e14182e90e721c9c8ae561d82b2567239ec4c30e79378e28085b885a7378c16947ab8a6e16f23c9c0b327f5072e1f586610316342424487ab03961e4c20f53a38c1e04749d1561b8b4e557a080c205038103ee07d81cb02011e7e27584790f3e1edab0cc6cd030612cc9fd538781b24e1a3d4c4a307d6122627587a9091144de2009136ac2f4ca421a549d8cda5272b0ac2f31eb554f6364953cac2713f42848642a45f48bc90d518fa31e34528acc6cf22b1584611b82391c1915d62ba8fa8a86f173436794372b494aee36792bb2b49583e2468458ac1b141c28782dd296d0b2609282c8ac1739bc80e8403205d08662918218ac13163c1fd56078ae215e428c56058a2614142e054e7ac02539a883cee320ba0bbc78445278a4e14842959106ac07169c2d48c3aac03144c28285b8abff144428185b89d0305a47408324abfb0b3c19055fba3b61802632d141199526360fd81ff13190d661ac8c64abf3549c34f54598d965162afbc539274d57d6291824719f24adca04517dab4a45f4ab247eb894233643d487eaabe712ac3f555f1a67206448dc81c100864bd2af7c2050182070aaf6d1db0c0d578e0cd95e2ab9300f4ae4526ba4d61a22af5c14317ad57a626b9372abcf0674339835eabcb36e42358d7eabc7065c01355e1840a1e8a94dd29b072d577e333849ca503067494055dd8cd619bc28c55db8cce1a82910c52b2441576604e83faa9a70034a6955d78b4635faaeac48b19be143c22c55d3808a025406343a389c2137404685890745574628385bcab9f06ec06655cd802e055a6add1691ab51e063c083a2ab970c1c0b74c2b89c2137c26d8c2aa44311a41d99221089f137426f860f089d572604a80268777138426f83ba878309141e055c7809e0ef2ae2c72f19f10b2630a82c8ab8700a4038516d805a0334063827901e645b2ae0c5470ede08963988224a5e34fcc9788480ab7f12fc1c18ce2ab7b18d431d8912a4fb16b493e5417813e505aaddc5730ad614629ffc00f27fd3d86008801f01913b8e7b0830705e23b8a7b0ceb705e63d82783cf271e0e0ffc78a40e78c12039c1fc55b98c3a1b127bfc4651efd56de2348f94ab6b506c30480e781ce0af2ad9c1f3071602a40d455b183fe56be1c09124ab5b07fc1b39124ab570d7c09d86730cda1162912c0dd2449562e369958aab531da43de94beab4f0cccad355278b5e549aa6fc58129bd47e636c91f90c6a195a923c1ff00de491c07f55a780de446a389c7132ac93ebe2b78faeab4b1b3ca5f4faf8aee462234ec6d50d39115e25a8ca487ab175421f86d7040a0f5203bc457093901d603b800100e908ee11d8faf048a08fc796510188c611bc8805385a70a009c8fa8057057d568e0ff8f38ab430dc41be8beea29707fc89246eb8b9a17bc37582ae829700dc10e914b0295567e86684672191448680e903b08e23b525abd1212b3e2d241b28b56ab3f0de41b38bb6a2432d8c8908bc09cab395486a559da51e408482684751db108ee800823b1e8d54760ef81e5018236d4a8e815326e1566e2cb83f4ab331afc35c8600ab1f4a9c14d558b8406492aac1c5730ad64622abfd2bd25821e543a74005800a34a2abac57d2ae71b6430353958a5e11ac08e93948ca31634328557186d629aaaabd4151b6a135aaa9c5390b71551e5368b1b06ee2c1a567c36b159d5456aa39514aa9f1b3c3658c22aa532cb459a84b314e529c625c8a70aa0311d418554f1a04639d4201903287fb14b41fe4fb38b2a3eca7cfc52f1f3d3ed60dd8fb4a9871674aba52838b9e4a0a0b7c02d02dd34c62948d30a8eb199ca3a53578aae4d5a6d2c5931b49448eab993f29f5f3ebc11b8f56847708ec7d442d185a20ce41f2954e9ee70f943014bf197e23dcc891827d1ced52c62c983f485a70b4c74b54639ea20c2c80e54618a6216f28eac0572b293a6e1ff8e9a9e5712c425e8c309d7707f4a7f4e55a20211ac7954e3f9c7e39523f2c7e52b1e3afa3f2c46908ea3aea319c52b007211d43f28632a2cb562c8b291d4a6f3103480e528fa51e3b7c2378ed0a51f11cc2389026a36b3d4481e823b1f5945467a4823b1f5544a62208110a24f0fac2238f109f8b1b3ca3193ec9c03038c0864df99c0237e412382391f8917ae2f59564a1ff1b3caa94f319e6255927e1c6cf225213aa7d9c55521fd3e66291804f22d53dce5f8827f22453db6729840f1e952d6e8278e19048e3d62214c5530852178a3f0cb5b2ae117ae3f085ea9e733cc49244f37a9ca527a798c7e12abd3906aa58b6a85a30b441ef95829c7f3dc42018f729c4311bc2318e3e9c0338046f9823b1c810b46168811094e312845384df99f32090479b46c384220a6a185d4050a5e00ec94742d58caa0f9a168d5570d7e0b542eb844105a216d4a788fbb26f2076ca5a912701720c9c185950105350b4616a8441296a1b0c16883268aeb) (q (ReplayFast.packedGroup 6 0x1ba200dc1a511ce181443983ab075a504435f83a9086224ec06e85cf127a4a0449280210a2209dc0c984e3129212ec36584db11060e4c00d80a1037206ec0ea80c110425214100816109d6487c3da87b70dd21e1c1a384191fc211ac76441d5924a06944a484bb0d96239c45f837503a9225e4a48897093e069447385cd1f89225e2f289490c0a21cc33b931b128a1294aff904a91070eac1d6865f2cd1181633b86052bfe0ea41d588830baa1d7e21d84308c0b0ea43af88830c0a33c44a64883929207dc36584c7034a239c1d583ad127613ac3da87b70f1a46443e28d152582251494089252c4210249c0475f929207dc36584c7033e19dc01083a700260eac1d68821018e1fa427584d30f6e4a048c8828d124918160d288e707520eac9708821035b10f4a8341a5912e069443989510c0a25340d6875f124a197c2d1963f12911d7e0d681a5112e2544302894d2cca24ec43983ab075a4a043af8944835b18140d68897034a2544439850306ee0e2c49288bf24e254c491b4605834a06b444b895110e618141bb838b124a48ac45f4605912e06b40d28873129207dc91f825b12a20eac1d68351124a4a049158945117e197492d41cb8c0a48cc44141a5835a008428883ab075a06940e58945250237ac4a6923f0b6a09d26f5c1cb128a1e241d583ad127a069434d849f2502249444b8873129207dc0d680e3004a004c8d487b723221cf448682d1057e055c6f541cbacca24ec0d683ab07d6072c4a68441205d072eb32893b07d6069444b88731292129c0fb859d0a0614442f285cb0d9e46a42de81cb0f6e24943c382632a8a1052666c08507cd069644b88732cca24ec0d68021074e004c1d5894903ee069445f80cd097a3a9c220894d0b96169c87f41a59292225c43984bd246e24940c081f7074e0eac66692df1d4e253405091a90f6e46440d2893c999b225c43984bd035a48dc492818103ee11044a691a90f6e464449e81f7054602840d2c1a51099225e0d68205112e030470083e124bd225eb32893b0a06144445f889712a217042d4967c912f140c28893c30b7a06b40718e89075651d44a288bf2cca24ec10280210a22175c8f6923f295a09d444b94af26720fac66653c3835a038c74483ab28ea251445f966512760814010851107d659fc2eb91ed247e52b413a8897295e4ce4666c90d27860854666567facca24ec45f894d0b4e0eaca3a894507d640d2b3ec8bf004214441d583ad221640d413a928107d62512b3dcee11dcd59e60fc92eaacef215c9408844aceb059c4b7567389721284403931b105152261d5895d12f24db44c05441a25a4b92a0fc2012aa948ce4c084a712f13a7e7f7904d05e23d52744c0210a221afc334827505791e261d583ad283d1e162e595548c0b181425984bf12ed181643d84a510ed06b60d685d7246506b60d68948851b02acb1041adace6127c4108201051a254436584eb0f6e1f141d683ab035a25149408925246615ec36c86050b3a481a302c65f0d161a141b8862529122432146c1ad128a138c91986d70cce1b120d6d673093e20841009665127648cc06c848307d606b42ce828d082a02b445f85b509990a363c287890f1a1eeca20841e835b599449d83eb2ce6127c410820124660eac0d6860509d61ed43dd96750b8622fc0568e9f051a3a22302c6c70c0959d6b32893b0f4e3424492967184c60a7a0d6c821040248cc01080130192031c0d68605ace21812b39d6651276008400983ab2cde031c98d894509460fac818567187be481a0d6c4a32cca24ec36386b909d642f43da81ad124959be1d383ab256959b698d8944acd70b34189428d851a4b92919c8212cca24ec4a683a70756252422186cf24661674979538186ee4e02b32c5e12cc959a6492865d2ccf4a044a2566587520eac0778438a1d30eac1d688a31142227422383eb21d1598e0f181dd03815986220857b07cd597e87e846b1e4959761d483ab0baa10e2b2dc5d508614c6e0c9931aacb31afc21c5657874e0eac3f45655a5ca4a2c95e565382ce257ab28c36b23c1443e077910eac9f0b34192564d89fa14242b595faaa53187422c50a18b4643fa72ed0a11cb94e861c19398a1134e64a7593a09ecb42247c982f521593afe75f83031dcd3afe7b28ebf05da3aca7b2c2eb060a3d92538ca712a51592e5dd8bc917d60dac3b656498d321a4c3625647840226b2b22d5b908bd590e36b93d8ac830dac9c04abf894612f425a8abeac7f12fc0fb921e891b123433a5107897612d45944ee39dc6441ab18c58b0b1a1b12210c0dd0b9e1082a42c09129094f5627e93d4a7bf14bc9ef55978bae58c2a2cc62b28b153d629b86190c854b5615992d528d151de74b85190b220af2a2cc4b728b14f0e18f93c2941b515c5068149148541ee96c820503da044c05b912a959f162c2c89244955b53d45678aad0706302a567c369159d0aee98c94e105753e7e200907a8577182415d4f85865e51da7c1d5971f3e3e1428e8f82ac7b18d431d8518ac77295c1b88a46ac734c64304563787122fda187c30f02b158d636c95ecac67039406f83f8ac631b5c303562f8176534aa9bd537054558b62da829aa78f14bc9e3562b8d364e9ab14c69b2a31589e07182beac4b03942ea843f0e6d566e2c882970e15485622086d90af648523eec7dd1eb2) (ReplayFast.packedGroup 6 0x2364488890f02ce2574156817b0dd21ed444e42ad92ba0ab40f483270442256a4aec6d31231256e4ae895b0e9d4796ad2891892bb0ea41d582af0b8a1734218843b12390ab61d483ab0872171435f895d0e9e4bbc156495dacba2474368895b8f7a2276a9789188e970ea41d5964f03d24a940fd874a8f3b0e3c0c193fc8e97536c4ae86cd11d60b3419182212c9e078c3a589588e9b111c25582cd06460884b2781e306b6096c155874d214a0c4c3d0813d29411d2e27787b5232e4aec15546edacca1bb220ec01b065e0ccc0fd832b0f3a599420e80d90ddb227448782270e3d11f604294de883b006c0fd8333065e1e74b32832b12b60b34a6d8323044e1d2c458880b0d9a48541d682cd0646089c45083ab2502228ca6d88b11156172c32e81d303a2229c44f84a50912111c20e86ed08f9256e00d81fb06660cbc3ce832b111e23f6113858104a11e76195895b11fa536c3ce88d892b703441d483ab01ae036446c92a511d523f61d681d101a20eac940832b12b623f4b2e91e525be48c406e889d199b15f42208ccca46323d447884a523de1ed43d3923111dd4b7e47c80d12cba4b7a8f2c81101ba208a47ec0d106560ea41d588fd23ca204440a92a525bd47968f288f925bf03744ac52bb84b60d6a8f2cd150d7e0f0c48c495b9202248441a80dd25be257247ec32b2576479448e88fd01ba256c96fd4d91a294aee06883a90756204440a80dd10464a96b2c83c2a3cb07441d683ab2502479447a84a523de1ed43d39255094a47bc3dd87c707d6168c475955f0b8a34528f2c5cd226f12ec85050f5a3e6224c16694cca1bf11a486f50bfa09644dc81850b3a12a11a48574eaf8b9653fa3c9c18309620dfc3c94ea1ac8247948f74e999d5e3a8485f84091d31243687a890d11d5428e48e85cb121d313e62790a3212e0ffc859525fa8de044a89cc1fb2ac933361d383a9199943d62e585cf11f911eeb328d1505a211ea24ac3ab075a1274a0a84949e3b44e4a044f0f874e0eb4860847521e93bfe78e84691dfd3bee1d383a91e1e11a477d525b875a3c62919c2d12c4d34561d483ab1a2948ae10280c11c01487e1c293d29f973f2c7a3827f200547a610092baa2e3038ca565159897e4782871c6cb2b5256c2852c2cd0621422626f84dd12d5252606c80d7129141861d583ad2ced3f861bb91e89d930b349024ea3aa4a1eda744c5cb1e7139f68ac87de9beb1b4c36689809bd710048014d1581ca10e24a8c6d10be125362e585cd12932564b3288f8928b100c852494187064c9c9739346927b0a1c185493b81a210ca492c5cd21fd24362e6895a8fab0fac3ea41a783ea060c0d348e7a0c239f4201905c917f079c36248978a5e4ee2441c32b10e70b0c1108322909b06441ad445589be137422a4821930212bc4bb4801a7424222314c62911551e7606b80dd102a06b4487475f85a2491239cc73923651c7e16683228d6f14bc10d46298b4622c2302c2010da613bc3dd85c304020ea41d3857f07ce01943d684210c0a565c8b888ea8c0b45c44ae45498b9a53fa23dc205004a0084288801325a209cc060815b2405048e251878e8037048c00d81ad87520eac0d6401b9292136c00d8951034a239c1c983ad1276037423d894519da1e242a48873093e05ec0fb84e90f6a1ba44a08167109911ee49d89490246069447384a307d634543c687b5127a11ec22093ed129911ee1d583ad21c6111c4a041239292006c4a886050f12251423d80a1034a048c4a688e71042128c3e7460588f60284091894d10420694473849f0f9e252223dc9490246253441081a511ce11ec24f87cf1042006c4a883ad0c52251467686048c53120c0d288e702462534410849f24361ed48cb91af04b6006c4a884cf0a964b444924605815621ca23dc821040206944738123129a1734b2b859d2aa9048e23d81228a930eac1d695de88f720844a482010c0a127c2a481a511ce18a423d9543128911ee00d89510b6a0694010851107560eb4940847a8c53208410081a511ce0eac1d688bf015a4a94b2a86fb04ba1e344928d152ccd1816b3785499042008400980c7127a0eac00d895128ea25140d288e71292080409181d58952550a091c1d51275048610080fc8037006c4a4860510e6127c252966c8037006c2ce89490d96181443981a511ce04844a486cb034a239c091882101ae080427587bb0b861524306c0a101f9048e09185498036167433b81a5004214441d583ad099a16a494088bf08f709dc14f41d58baa0eac1d4875e82434c6cb2b89450142048c41082010f9e13ac4a687b50f1a048423d41238036181443980c10b5222fa00dc949112e25343028873034a239c00d931b128a11ec09181d488f70eac210936d1275006e33b801b09061332210c3a90756596a0ead4831291048e3da878d0243345421d893a8037252425d86cb0c0a21cc44183ab075a2514940892500360484275921f0f6e0dd41b887c5117e24343428625024606ec6fa4123834a00849ed41219292225c4a682010882208200dc60510e6251449e83ab075a504435f8949110606944738801075210c449d801b024207f4426412181ba173c25d86cb09b60e4c1ce83a7075a13ac21087b50f6e1e3435b87c5083e152434283ed0c1a18a438f879d024243042018ea2824311ec22a81210246))))) (q (q (q (ReplayFast.packedGroup 6 0x17dc6f54421867e006c90a857b088247cc19381e323e61b6401083ab075a181c11d86bf113e229c24e8ca50942228a19fc01b067e11dc6668421105a0084652849f2ce62092210d297298207fc010806507c2108424a885b129223e44ac967502ee1c34388870f232e170c3b292bd01ee0a041ca4495884207fc01086d30c0a15d465284b712a511de00d885d03f600844be86d324950cfe19f885d12e2059c00d81fb004211dc03281770e1e25f43b2917a88ef0cfc42e897102ce006c0fd802112fa1b4c4b39375028e537c48e433f803600841d3833f29823fdc317857d046a145428183e10842180caba85b50d7e190c24a82df099a522423b84bb104111de01083a920f23dac6a9908c867f15f44638259107a059c0fd802100ca05dc38787650042145428185110a1645ec46741878b9a463caaf4021867e00840c380850036216c1018476867f061c0108805067e006c010885b040211de926802110a2144428585030a2a214c0128013075a537c421815b06ca0bdc83084471dad0cfe010885b100a080403283e110a2072c42e8421109e12d406c91c709d1072e10083a907561b3cad287bb0aea170c427893b01fd061e0c38021074e0ea40e5857b1072216c40291cf10a208041f3843b109e12d427487bb0b8603641d383ab01fa03fc050824929e1072e010883910b6201442e95a504021b3c3dd91870f8e2104b32884f0aea172c98741878036008419581ad1072216c0c3832d242a15ec42191f3083a1c7c4288861067e21120c3c0210656145428185110a1620e442d884f10ba0cb436982030b96210c9f9924d0f6a1eec8cb87c70be2156c11f841d244a2184420836b0702211441d94d924e1008600d832b0a2a061c012862905ba0c940f481cb004207ec1978919120a11dc92688b706d253e4436462f8db215f432b4629830e0eb437685810c52006c0fd83331142224c453889f0c5e47ac4518ced10c918a637685810c52006a376c1cb0656107400d94df0c5337d4199802103961b9c0c386291126229c45891071d411b9e1d383a92cc1072e01081870656006c199832f010a224c453888f07ca10740e5889e88ef0d9c926441d8daa5532158c58104ad008601081870656006c199832f034b006c1d681a529be224c450889f114e47ac3f58865114633b40e5c33f1161069628a802505ba223c19285812a69008600d8021030e144423b8277239e06941f083e50656145401283a907560ac411081cb084210cc21881e90d760c9432b82dd0c7a57fc14d42b18a2a009415841cb839620644088827105a20944118fb9244a1fac403874f10524c6c3de849f23dd072e1f091cf00ca107447c89590b9e072a20ec1fb0da615d44a9841d11d624340e5457581b24cb223bd1cf07ca061c195847688f73d446a9901c88ef145401282270563509c16e8322834b061c19580210a2209d40d291cf260e006c0d291cf0b020ac40c380210a2209d428a85030a160eb4197847708f622ec46388cf118a1fac7dc88cb10d24c6c676849f2ca2235223dc3e103f611ec4998f5104f6493223dc1fb06ce097492688f888ef0e9c1d48fd11f9e3cfc6a98fd8883b10843028929067f0dac90641a5865606942c08258834b0ac40c380210a2209d41d688931016221c450889f114e0cfc0d291f10fd6438c43288a319da22c219fc8930a2a00941d383ad23e6222c12e8fa51faa3f3c441846908d63f247ee945d1d8d0ac6199801a855b58442ba41cb8f5a4a2c30941898b463f120c3c41d00360cbc19981fb071e0eb41d592810656061c0c48815122a244444781670396589468a895d123a171448c84a30dde4284436847b1241072e47e890f075a0eac940891503f6236448c86d328fe13ba0c4c187083a006c19981fb071e0eb41d5928106560ea4b2782cd29b605840f181e90646062411381cb1bea536421c8823067e25544ac86ef10e9072e195801b03f60ccc20e818703120b3419182272c9e078ca6d83ad07564a041568979105225dc19f81cb10ee0e0c8f042ad859a0c8c11382212c9e078ca6d82ad106a204441684a50b9e47bc3da919705620d6a156d4db059a0c8c113964f03c605841d683ab250242240fd82ad13020cfc3ce887a867f0eb41d59281004214441ad8273099a57ba156d4db1bea54bc166964f02c207ec3dc870f214a0c4c324813d298e09620c4c32b059a593c0f194db075a0eac940833f21ea228c458865d114e1294902888706260e04312931c830f107400d832f066607ec19582ad030e0624b2782cd29b6078c19182271162229c8719205110d062620d888f252e247485186d103121f7c2f8855b2926019407f85c30e8106263de91e4830f0ab420e801b065e0cac0c382cd29b60c8c110818911e225cc91286cd0e9e1ef4a5f896e83130b34191822129b60eb41d592811bea0624a5f87b90f6a1e848cb922511ea240425290a5062604f431288ef088e11da0c4d4db075a0eac940897711f226043a68964830f23644ae83ad07564a04844891102ce24543a58183030e062443686e7257a1d3c3de86ec8dcf0cfc12d92d10dce1d063dd86ec8dcf24842e787ff073a170c48c932121c646cc3d6874100ce01ac373474b83f60e3c37487b50ddb52fc48c42ad883a006c197833306561bb41d683ab250242240fd838f0e96) (ReplayFast.packedGroup 6 0x140e38d85028ddb23dc376849f034e12ec25188ff11e61b5c2da86670d451bb637788dd034e238c10886e7101e07fc47b86d309d61edc3e2829b0b3a16d4b2088fe8a2b197c94e41a791ee238c0d3886b11f61bb428a883f03f608448be87408a2b084c28a41a7834e11dc46e86ed11c623ec368821303ea06043888369062a0c4c09e832b072e1da438c874e8e23238c0fa88fb0da2235c1bd874b072e1da43de88f709d612f447b41a78dda238c47f871310d60e0c0d388d70e221da43b087190eb21d3447982c711ba0d3c3c4850b827a0bcc285474d91c6060c2598941107d069e47f88e30e2621ac1c181f50dda084c3a6939f0ed21c6418a813d0f12237416388f30966069a3c4c8e3070607d40c0874f83460284aa0474d8dda084c9f747138dda084c3898515865614543a5c8e3065e20fa389c8ff0dde237432f88e306d623ec36885a3107e23b40fd87db0ec61f14260868a8ddb238c37688ff0e260e0c1b5886b0dde2372389c8fb0dda23fc31288e30da20844389886b0dde23742d1865f0d0e1fdc3b5873d0fb607fc3a0c80f01820a6239ec213041e5332389c8fb0dda23fc31288e30da207d439e88f3030612cc32e87128e7b238c0fa88fb0dda23fc31286d1058e23740c0865f098e1c4e93580a129cd1c464719347107d1bbe109821110991bb6377886b0dda238c47b870d897a4782377c8fb0dda238c36886e7101e452c3b487670e021f1c377820f04220a6c14c859d014217b4a2a80fa8ddf238c47d880f0da2452c3b387c7041e0844444829b22a216742f646ed91c6084c10891dd11ba0d9431e88d68dcf0304aa04605842258b228ac31311ad14461798f5e8a17084c7738f7a8a0707dc25f87c125450b1e0ce82c688ef084c10891dc85a7004c169444b8bc25382224c35f06b60fbe2cc8d5687db03949d243b98c8e1b121d8c1bb075b025493a43ab8bee17fc8a143a988e211ac84543a78a5e14847ab439da0da405a1b1c0130cda19c4add433f895a131425c8c4485ab0ddc5e542c784260844339836281f307dc25e80ab01f10b1625f868a835b547caa041a5893a125c33384d682f305e41be837b158905e65ed8383153905de5928a6f1626511c59440219cda406c2079034803714c42dc401388ee006c0bc81a50042145428185110a16233c42d967512ca07ec009882d035a2564ab287650ed21c3c42a8177027a0514032887b0182081470088f91a4205ec6da40138036216c0fd9675034a004c48c80212aca1d94387817700ca01bca6f88a682f3006c19f8178839707ec389885482f305e40d2894d0042006c0fd85a71e6105e623b885a82eb14ac1d9401382ea216c009802127f2006a0bac01b0026069401093f906f207ec4a680258b4e3ce2009c17505be0094009815b02f2072c162895e839705e4009802505be056c0ba816703962594162c14700420e9c1d68f191de2193477f41cb82f20b1424f81a505aa483c9f6417980260b140bc802505be056c28a8483093e05d40d285030a220e9c28583a91076216c9f682c70f6e0f9c8c880650396181440242d58026009416f815b02ea00841d383a926aa0b1c96e417982ea0b7c0128013075a05e44b7897712ca056c42d8147088e3c620bcc17505be008428a80250a0614441d3850b00260ea41d6815b058e0f9c032817910a2214c42b844724b642043268f0e858f05d401086490caa4dfa162c2c502ea0eb41d5878926364a0428a82df0a06190c010801b29d64a2485689650c562602162c17505be145401285030a22142c009815b058a25bc4af885312d612840a38f1a858b004c01282df02b605d401083a707520b144b2885112c2128c0bc908300ca0b52162c1a500420b14223897710ae1b3c2ba42c5874e0eb486090f108e23c620bac477034a00844b7896510b6059c0a382c5105a07e40ba870f0eca559400d42c592ca004c01282df02b6216c0a386ed12de0f7c1f088030a2a0e741d383a907560eb40d689590dce25dc94082dd12660fb41f783b91dca3c846ef8f0b1e020b1c1628545009e0ec21dcc6ed07de0fb44018021073a0e9c1d4844b08921bbc3268dd91dda3bac02783b907611bbe224844b075a0eac37389772502145416f802505ba200c1ce83a71bb63bec02783b91dc60ec601783b08ddb00841d383ab075a3c4477e8eef08d2193478b46e787560eb4893460590a2215c8308605106e18a60fb873c8c0b214416f81a50bca145428183a707560eb40608ced0c8657fc430862b1d3115d60b3814726ed05e60d286cf00424a540bc81472ca5125636c920688ef0cfc00d4421a4de0794902433f8042562a0d2c1a5092a0194326833b067211dc3738421067e2142210c013004a056c2104495834a19340d280130672006c010802502b61084428965322362592210c3a7075a459219fc89f00de20920d2c1a512e221740b3833f1156006c010896712fa1b4cad39211106221fc24a842100ca4a5224ac1e901c647cc1934421840a008408a83df26bd069619f80210a2a140c36c8421239e1254193822123e659942eb857b0cae481c00281a50d8912560f4965d03d6473c36c80210a2a140c24a86c50af6195c30081a58d1e190c16f935f239e0eb41d58839113e229c0d29107250213348744495a39e00841d483a71fee0eac7fc857b07ce)) (q (ReplayFast.packedGroup 6 0x1c4c45a471d846e23221a1c0190e8206b444a8237117a0db4389890880331c7449f84df0e7a08d40d3874f01ae1d041c980190022212404381f900de059c949821304220d1c1a18e088e3b084c10794cd0e9e069c38e917b0ed21c046528d07093e02840d4911f0426083c194471d835a1d041b3874f01ee1b5c0d488cd0b6a463438e818b12e91c763ce88cd03fe069c06b80f7072608442da82a101421c744b6816710b11d3e3a080f7035a084440e83672c5a20323a6c3eb2afd1d06109821101ee47740d68923046e22e41bc89030c7a0ce418946c39cc209ec729460d815a169c38141ad8e9e18340d68213042203dc8ee81a70d86205c49a890303fe17341bc874111721ea4ab246c38c1a06b40d3821106ce0d9448b8813116a246c3ef86c28c1b06b44a58213042203dc8ee892312120db445e881d128e08040d385cd01ae0844ad295550f7616742e1860d054106b60d687db0e9e1d3444a47db8e2606b4109821101ee47740d3874d101222a444881ff0b9a0d9c31e888506260a6c195859d1e611d3600c820f0022021c70b471381ee084c31e833d06251b0e1019541053602843a641ad842603dc31e8655062506a60d4821101ee1b0cb1681ac8d871b0c4a341ad83521b0c108829b0b3a06b2361c7db0426084407b91dd041e1c4c3fa87f70d8621f49f987c10ed653348bd46c38426084407b91dd0fb61c4c3fb86d30fea069c1b489350b9a1b0c2ce87ee8fef08dc0d447f5840607dc43847df8da61b3c4a547db835208443ed894710f208dc4bd86d12a8a084c10880f723ba24c47e084c312c51f6e0d481a7046e1b0c2ce81ad0406478425e887d0e23173479c41ad834e06b443846c38d8606a211bc60501ed06a60d48213042203dc8ee81a7041e08dc45c8867119a06040fb87111f560a9c0fa88bc8e23084c10880f723ba1c4445e41f589b6069c1c98213041e490c0fa8768846f06a4109821101ee47740d3825d10de08dc1bf8922846f55b416341a98fbe084c10880f723ba1f6c07b81a704220a6c2ce85b5035221c44a381ad929607dc3fa41a981ee084414d85b50b3a06a43fb81a7041e06b4401820306d221f443185cd1e7e3e9411b8f30835b1fdc10881ac83531fdc10881a9128e06b643c83691f9906a63ef87f7035a03dc0d38213041e08443ff9541053602842ce85b5100a21c44a5818103ee173436784bd23523f0c3fd87b70ab604f48c88253035204241b78fe312121a6c18a48058b3a069c107820310060da443e85cd0e363cc408494c8900708447e647ff8fbe084c10880f723ba1f6a0d6c213042203dc8ee81ad0fb71f6c45e47f78fbe084c10880f723ba22e4437893103ee084c10880f723ba069c14d859d0b6a24d43fac4bd12491f7e109821101ee47743fa87df12451fd610887f506e63f323fac2790426084407b91dd0fb621c23efc2790426084407b91dd0fb71c447e640f781ee09e4108960522151ea63b387c70ed21c040d382112abe488c683479d89be13744b440f78e9e03da3c4c1431d9d1d3e109820f06760c8a379c2131fcd1a2e109820f04223e941a08fa68b0b55a44a381fd10910b162028e2c81ef1bcc07b88bd11a622e4466836b09b6080c9218769034e0e4c109820f04223eac7e68fe7054e0d240fad4d103b103de37980f7058a07d44bf836b126107d616285850d161b4c67381a70dce12ec41980d703ea217a345c2c519ce084437382990da6080c0d380a10d160dac97688168d17069c97688328b0b22bc1b58890858b339c108894f128e1b2c25d858481ef0b1407b894f10e2251c25d894f0d9608442c2c299034e0284060881d0a17035c281c201266613aa07bc2c501ee22044bf954101421b4c0d380c11a6e20ca07bc2c5034e083c366850b0ed21d8c38087c50a061614aa080a10d16030425d882b01ae07fc07b8fab04723d22345c4bb10f1161625d88a48a17449492195668a071b3437982110a064b5c34545038cbe478449842c58de6067c673874f058a0604491915912610b16379819f19ce1d3c3ce850b0ed21fd43f189470a06084449189470cbe1b2c6a492230589142e38c86f3033e339c3a7879d0422142c4a395451a91142e38c879d042608443f187630f8a1e2449884bf1a921614050813d054216749748625062a240c770850b1ebd1e2626387888f3b084c45e88b9119a1b343f1865f030212fc3b487610ec61c643ac87c50b0a0d3c344813d05e6189418a88b48f131f8c3b187c50d9a0604108964124464fea3a7c6f3033e339c46989370e9e06044a7821112fe1b4caa293fa8e9f12f44bf46f38426083c10886f306b51d362ce92ae8e971b2c2774741865a0d94448471b842608447f683411fa5069e99581a68e2b1b34ad8471390f20da449847118e22219c1b488b88e230d9c1bf886e8ddf23444a5836712691bb60ff8e888cc30dac8a541f58666491a0e4c2031e71069e0fa81a71166084416381c922150b1e108933c8393069c2828513039216f20fac1a71166238c1b3838111ba11dc47f41c9834e238c109801f0a26072443596051ec206641ea88dd11ee23a41fc86d3040651d4479818b0cc21ea20e4c1a7033e55b20d3c8e304221bb443581f5034e23fc36683830532072405088f3058e1c5446e41a78c0a069a0e4c21105360a642ce80a10391) (ReplayFast.packedGroup 6 0xac63148c1918235b41748d4291830bc41818d329173183c30888b919a922ee2718d3b285a367a45cd43f197d22de305860f0c22472c69e48b58a1e14042de48ab915634641ff8d11116a22ac68c840707ae4c0464448b59a8222aea1488aa916714e42de44d9809a013c26c48b180164faa457c60f0c2235e4a1f8d349157138c272919d115622bc2088cfe915f22ac1eb8db0915722ac6c08411190522ae205840d1921229e25d8ca49147128c8d448a1801a45d244fc03d25f92276909947904651db625d876c912b18fc31b8518912755d42be948d0ff922469cb82491e39223e17f81712745222e297803b08d24fc2444c0a922dd221e20890249107175421d927e910312ec8f0487f8d92168c9c5487d99f25434393487b9fda41041788f5090f3168c798428d83e6131c14648779dbe3b2c1788eb090eb4644ad9405b80be016a2bbc5770ade1462438c6cf24a121be0ce926c90db0674339937308ba0d7a435c4bb23511bee04f859b04e51aa607e86a925921bea434c3672aa121961f480ef0bc2585a11bc43d046d00962e5802489f713ec66c45118a223dea431c0ed004d21861bf91e090bf02f46da485da692043242dc20123bd0fc604983f087ab025402280c919ca14e42c785c107aa16f2229c11d08a52166333869e90af439c94045698d92168c99145678d76195a278c56909e2159a429c5530d89214619693e68027004cb1a484f802651da424c01320f52116009963c9087004ca9348418026593241fc0132c0d20f600995c89077004cafc48398026577241bc0132bf520d600995e29067004caf6483180264e12417c01325b120b6009951c9057004c7d74829802647e2413c0132509209600995bc9047004cac14821802656ea40ec01324f92066009943a902f004cab54815802653f2409c01329d920460098912901f004c63e480d802631e2405c0131ab920260099370900f004c9ae4805802645e2401c0131d2d1b8e00986e280a7004c02947ff802649ea3f9c0130fe51ff600991da8d4f004c353473580261cd23fbc013234d1bc600986f08feb004c8c447ef802644aa03cc01300f1009e00980268a33004c28c47df82ce446a3edd6151e891f56204840f1f6d1ea6109820f06720c8a3cec62b096e1a223a7c6bf0c0d1d063668ea08a0b07dc282473d83fe0e6a330c6cd0cc11cde25787d48e3b17344a8471b8706586211ec23d2b811c4e101917c8e07145ca77434583fa0d12379c5171ab11ade01d86b68ddf0ce4b2746e78c3a583a1e0c52307811a2e101898c8c0b07fcab2419782d257f203bc19700ed17ce369954e8b3f004c15281a723e9144e0fb91e28a0b1b2c97d420d83e252620b1c20d02c50d260f885f2868b12d42744343848e528a165c1f123250b1e3659360855b18646af42a984f60b2a104c4c31e5507d61238f9883ab0d94a9d41a9a44e4daa07bc2ad1e5a3d1c11e8de6803f561c7a84019834e084400c81d5258e07d400c81a901ee007c1ea8209119a2034100924d1179082607b860503e9007e0fa80f7042258b407b81a90a26007c1fc94750032230446483eb201507d610481f503521b9c4688019117a233492187690f7a080c8d484b51185082610881f503521b9c28285130ddd07d610882090536167414c8019034e083c7e68fab055207d4417881d1e72080c41541f583ea08040ff8946854f403c231900683eb083c00c8fab04223f3437980a103ea0a9c36786d1128d0a9e4a586d312f507d60d382a703aa0aa41a480190e06252c0fa897a84130064379820903aa069c1c98213041e084440688d1117a035c0ff92491f9a34343b0834929a21ba2104c1d50032069c10892c683ab084c10880f723ba075410488b900323d84163420984220a6c109821101ee47740ea88170032069c2ce85b5126a1734ad1892283ab084c10880f723ba24c40d38213042203dc8ee81d5126a248c2e681a9040a0064289820323c23ce424f859d0b4e1c4c06088b883ab084c10880f723ba00640d4801f0a260f5449883f9124651d449684a323c100661a1871d0ffa084c10880f723ba22e40d381d50b9a179400c83930a0a144c10785bd0e361cdc1a283410e7a042445e86d10d16381c79f8cfd1fb6013411c85290b3e221410482530ab644f239ec3430426084407b91dd0e3a22e438d85130a0a07542f285bd03520064102873d034d1cde38d83430e3a144c28281d50bca16f4109821101ee477445c81a9003208140d387370e7b1c4c24f84cb11921e3c21e88c08e6f1c6c2898505068607542f285bd0426084407b91dd0e3a22e400c80f302123fcc7a2868b2ade382a38dc3430426084407b91dd0e3a1c6c45c471d83aa17941a185050a260844377c5bd221507561a180190352084c10880f723ba007c28986ef0e3a1cf41ea81d507f251d439b8923040624c239ec1a70a0a144c10889350b7a09747a041d58e3a06a407b8019042608448ee81a7003e144c1ea83f928ea1cdc4988927125a075449546ef80320d0c109821101ee477422086ee8e6f069c1b389471272048c4a1471d868600640d48213042203dc8ee81a7003e144c45c88d107aa233446083f928ea048c38e4713838a070c88e87e924321a921a1c0190dce06a211bc0e50e6d06b626595ee803306b43a0801906860d9c1b28237110a))) (q (q (ReplayFast.packedGroup 6 0x6fe10281be98c7042c08281e092cb0ce44b2494f817a253a62ed51107cd316619c841c98af1b540f54c538bae2fd636c81ea979b11c44774acf91de11d4868498d8b1a262e3368518931307f4a2c4987a62a47da4c1c1fd13112606422856692ff19c428c497d8d8a46fa4bdd50f1e2925e67258e510802393224dc835093525de2cb81ea92eb01fc0664973807a0fc24b8c5910a3125be04d946892db194c0f5496b95720dcc5fa49698b82198c28c49678db2259644a865692c727941ba89ee92c315643fa495f91a6233c2e0495d9fca36d24adc3df0221208e00c86d710461a7a4acd2e30f91205e00c86d7102e18022ddc4510b7525560d284ce9283250484949538c7a254636a869e929f20bc4a6c7ef03c1252e35c8656928f06e40d981e0909f00640718947109d22ae45581c70999251e2eb923f0d4e566a46bc93f159e22ca371c0bd0dc64ce2062c093128e0312418c5d7197200f441880190fde235a4a4cd8f06fe0e0453b4947812619140da805d0fed24de2d886d707561a3c49b4943a56e13c248cc9192159250685483ff213d24fe02280c8927701148484449809a151c9f2426f807a015c049844904dd24e604880c8926f139428c49358a6e1702224c019004e065416b8448924704b401346838cfa1a0c80b47db92461f6a499c933126a261c0a48982926b05140a389989267262c4ee8143133d24c617d82ff1eb524b617d8f509257542481f49299ea239bc143900c924f0b442284923860e3b9a13fcf551fae09fc82549218a5a00dca15491da6e64f0248dce6f1ea209f47e94919860e3bd248bc36b14f9245618182e920c5244e41c849a92230d8c0f5490fa26a494ca16490d86020c0c76f490985ea0b8c7f349058a624e9a481c8b72691240698f932491ff0dfc5e5419b803a066c8a9849c8a2359ec2888eb491f701bc0fc8333250e181247cc147065e1b4c1bd94a491ef017402c81e091eb11d401b81750ede1d446b847d1848e4f1a27ac24909e9136626c87d091e714ac90543f388ea0fcc722817491e300740ad4155807e0552477c8ef11e23c8c2378f0091e3118c2328f0891df3c7c79448ed860e540240ac337102923ae1fc83f70b2e1262474c10b0fed238e15a94fa91bb0784417815480b706741b0835f0c12522c9404005800a016a46cc00525f9227e002889e90a7001442943ab800a0eaa1dcc00507710556002815491af001496a48d5800a5212469c0052c6123460029644919f0014b244849800a2122465c005228923260028c64918f001474048c3800a3162048c0050121230600295b8917700148a14651800a194245bc00518d522be0028cc2915700148b1488b800a4e0a402c00526891fde00288048d8b00149a94053800a014a35ec00525fd1a9e00292be8c8b001486744e5800a4722271c0050d4d114600287f6889b001432243d5800a455211fc00522ed07b6002914083d7001436241e1800a07b20aecc752345036e04a83d5283500160ae80db03d60f840028da9286650d4a1f8db303c232b2002c0db07ca34a41e983e11b1605740f5844d1b6619340028d51047e354c668444d81b60f840ae81eb08d2183c8b9803b19a10c3e0dd830e847309149dd40db81b631720f0c8b72af5036e0f080db065608e41ed921c8473078406d832b0472113435e865707be36ca226c1eb01b6113412188970e561f0c29784e311563494266867703c20cac35e81e70cae0f7c316860b239636a211cc4e311563494266867703c2036c2268243005a07ac6c188af0a5a087439587c30c59079e307888a83c311340f088c9027a13943248d2918e6320c2288c8883c322ac69291ff11563494a1980db089a090c0f581e103ce138c11c852f099a133c34d819f037a516c46081711176052a11cc44d01b632843248171047122e65288a5d06d62922226cc5701b6230c0b88bcd03d633242268d290c92338445c957a9187315c0f58c95119e230c694864907b6338466488b908d25642461c55b027a31cc2728c7681b7231c4658cc907b6036c63b88c318e5232e06d88c718ee315c68581eb0caa19346398ce1117211d4ac848c798ba00b468581eb0caa232a461c13d1156513469240db81b6317226cc03b0eea4d8a06dcd0b09b234a406d88ab1a4a33dc0f584e51186326c4638cc903d622ac69284e3099a193433b863319c113964558dc71a4911360f58cc90a4237ec66a9433287e33842268cbe89b30f7c68f44518a5e07ac26c824722d603cc29781eb09ca036c123816f0e521b8422848cf99aa50d464a48cd805a4eea11cc1eb1a52001411c816e919734a406d88c7848e4eea45dc11b023a22ec2008dba918b183c6cb48c1994232a42008cb4889b14ac46242398fda01ca0f5c2390c9a07aa11cc23919c235b4180844d1a8632dc09681eb05be22ac692939d19261954639423983d6230432a88c680e700b4026823900e5231e6628307193a0b7c4558d2518e631fc0dd8158918322ac6928303060a32544608c7318ee06ec46348c18caa07ae0f58d0a889b230417481eb05da113467048c9915647fc69248c185862302463c2df02b1230646388c11989231e0f5864d1a8907ae46381eb0c9200120f5c32b03d64b4a463c8c719c20be466248c785fa0bd46b648c585e63b12461c8c3007200bc62948c39942) (ReplayFast.packedGroup 6 0x31fe36c80131926181ca598cd906512f362bd914e913b2274197832d14312276520833316012086205903a902730842608c148fe30c94a5487ee802711040098d588bf7119c5e690ca887f39bc80e840f207d0d66135829a80830054119401384de16b4009843f0baa1b642fd86068027004c13785ad0bf61b640208297247e02e410980bf0fde324c1938657113a186c0858105103a231c11887fe802709bc2d685fb0db2010405c8213017e1fbc19c8359002517ee36c82130bea31fa009c26f0082030418c93d1192616cc10985ad0b6a004c28482d9102601ec70b94f7161e135c1e5894086b317dc631835903d501060208cf1087e3762020c26f0b66084c02085fb1b52186c22080128bf709bc10985f50bf617f444594b3103a1544193404184de084c2d680411042187c1ea404186720c6418d832b04de16cc10985b519261104674801302221d3c310861b05b601ec04080411996555c3f891b51bbd37ae60c83891565377e0bb81cf220e2b3a6ecc3d30221324e19d8c929ba7471424e4827a952209a6e8cbbf25822e0a6e3d08720e2102c8414dbb880241f2688cd1103c104d609a81e09b672c245918b1d15de048c5924db1803220226d4c6d90cad037e06f82769b1f0f5c2a6482d905a53e2587cb0f1b1d367e30482989893367c6248bc706de2fca624cc4906f62ee26cfcab718922aaa587d54707060da45874d8f94ee55c45364d8b8986131c61c4d83978e29045f48bb903f60dac6c141cf966a28645928b17039e29ca6c1c6cd253521663528859099d0b5616a8bb49b03439486184031d4907560ea96368e6f2f2c39b8bc49adb35b471247f1803208140e187f10999357e25d8d5e9af335e46e884011ba535e620784031c6535c604d8276959f434456790c711dd35b68588f772bea42726afc6cb23fa520a6aec6cb1d4613aa6a8c4bb096a30626a1c32b2b151fc63f8807690530df4572426f8af6350c13786d70882453c30385d3003220a26a2c3e90fd109be2bd844104de083c6a186031ace341a44ec20f0db2180c3a78d0709ca195c30d94b684df350c44e826f088215ec6a28d509ab315ec3014d519a86227413794ab1a932b5c5078ae515a62b6c7c28ae09a8b1b643038449284a2212420c6d91081320e5a88c8316891f6e09e87da9207240ca4b8b6c8a0b0ddc2824d4386562274137833b1a832b5cac58ae0909f213c5a645638ac64adc35b4d3d899e558204ec09d07ed34ee47b82329a6f006468f4d35816e02f40134ce589ae5582650c8d30b81325625d8b6c926344447fa89311d9d22fe0c988be913b1b6411a84410af6485430385d3192a044444e8e16992b15ec22086d90c0e08d490a91d52369324600c884499070e0c53d4c738666562a635c4bb1459285e0a88153004d22fe45f819118d5240e1be837b151922de45b89031ef2090c7134903848a09246f648b7a0d63d9c1238e1c909f2d145a8944714f51f7624784cc889317442e988950acd0fb69b9845d18e50e2e5a6958b168909be50b838b0dae006413785f50ada1f72137c27904de1104a5a8d35142e0e2c0ed89030dae181c2ea930118b909be1378d371a6a0424648438b942e0e2c2fe85fb0a6234d42b6884f19e6324450b838b0bfa40321c5cd35142e0e2c90a8cf28717339422094b503b61d3c69a8a17190609e42f280f3247e56041b084490716081405e88b727b20fb464a91fb07cd32561e58ca088933d247078c950a4600b49ab84491f553396672826f9a6a041c50b827919e609bc8f64ce580f634d4084923f19ca34dc03d8d3502121d3c0818107007a006468f82791d2a0e2a69bcd350212403269ac441125134ce7bb8e25048e42c2140ce5b05023d0a13dc28704f6398a694d36714dd34966448a9b07022a8a690c3731535347e05b80bd1a292a661b3837f153109f67ef8e8b04fa3dda68cc67328f934563f7802703c204d41944077804e506c03b4d11906a5762685c8d312c9341e36c80130a6e195a67fc4b9096e29da67bc4bd096a29ba673c15d26bd339650b8c8304f2565444e96430c0d338695e8afa99b3175c8ea4aaf9e96409c1788fe8942f1104557860293ff0064422869e8e3727fc50e8a130e36285a66ac00518b92b2e2508aca88930904224488f8056223a557c3d119e20f6c22092f30c12442a1c5c38b155e2a941ba8aba99a300640134ccd8a32222ca5b4cc98b3207aa662c33919871ea465b4cbf9fea3d1c1449002995b32b48774cb78db2210430086570ba2225265acb352aa22c6a656c409223132a625e8ca4992b3d248098e0f048e3252557c36707022aba650c3c907cd0e2e1bf838b06e62fda64ec33b04b1320e2208c9d192202142bf825329ba320c1138cf2993b11048064c9b9d9e0c1c80b4c959e92404c70790090a4600b49e24c93810a5302418cd531cd509be418826e91ff0e2c47f4c919ea209ec7e94c8986f20e141c38aba8d874cf4361828705023cfa3eec5b10fea07aa145c7dd1e92399c1459014990702148944c7f9116208263ec5310b81280e04d8274829351ec5018149145d31e6295852f29863e8a63bc8d30b7931d60b8939493170ad4127466d8cda19c441f423f847e262a55ac4bf156931ce339936498d7234c33a4c658dae18021d5c5370756190a3a7c6b90e9d2836a2b8a0d14b5)) (q (ReplayFast.packedGroup 6 0x24645f81bc810f2ca458988811649020634a811280f7103474d405587ca015202bc835093901561ee809100aa020402b803d00f602e4413407b8122021c02a80810212015c01e807b019a0254191845d033634f203dc057012208ec02a807b002605540d38585110a22a42a488a482ab02040818109007a2122048c08701020154081810700f6015c0488d3702a9024602a80810206041c03d8057007a024405c8dd88123021c19580550102040c083807b0212004c02b803d0c9a00644248d150126024418d87db032a19dc78841958b7e442c427408780aa020404380b9007a01ec40380550102021c081810700f6065400c81ed0ffd065602a8081010e01ec3268103020e006441e87fe810f021c02a8081021200f406680950329021e040803d00aa01ec05b889f010e201a44fc15119a1021e0408055020e040c05b807b0c9a021c41ec1310629021e01e8cd080ab020401e8e5100aa23640ab4055907a015c040803d010e0154193483d959e0f841ee82790c9a3c2a382c4711ea904de589958b1649015e040803d00ae021c0818107041e04dc3ff83dd118e020401e8057010e041c081820f0ffe02e40608109063a1c14a0c8d3c826f0f7409b8081007a015c0438103020e0424009820f1092231c41e8ce50daa195c44f92f2832b31646724137810200f402b80870206041c326820f06720c6418e88dd012207843ed8027032a04dc8b28b571b313c7e78f8eb0826b009c098c1310269390600985be92d7552c4b58e409ef731dc2df48d9807a06bc0da88d89ef3208481f4f7391d655825e6cecf200e405c1f98fe6959f2f3404048ef83da056a46ec20f063a23722fdcacf11de11cc2fd4e938d1e1394378497b95ee3a4c580497992f225ec204840f1df93d8611785589e9f148c95c821a9e83164c1fa4f3f95f2562c5804f19968a28841998ad29db70e0caa8408187c202021fdc59307f525de1808976910f3b6c734888720413b6e76d840b081a39da76dd04b081e39ca665c331065a288a4bbc2ef1fcd008676d8020913f14dc2df949f02271a3c0f5408187ba0f947a8808112ee332c7378f19113e40f4122843f26f2163c81d963302260814b14904105fa056457c8b0114d23b540d0955092ef332c78c843f0b1e58cc08982051cde4de47a880811ff64074326815920823b5423a89769e5b0c647f64ccba03a02047288f2d07ca3d4481e824507a6332c814892d1aa53cb672888a11cde3c64040843f26f258247a88ffb0c9a332c8208f291daa25de1838f2a8b27164c4bb4f299e525672795cbd7194a2f022cbc5930b2e25b2794c48b22c93c8e245845a9d272c142828a68880f3a4c20390b89e3f0c147ad4a0fa626283a78ec45d12a924b64968ed49e330f74b054f1785fa410278ad16508ba1f6a788d01d1ea2410476a83070c653c3eb0f95189e1740747a8904111da3b52784d37b05313c0600c84509937326c7a44eff9e9e3fac17890369df718ec22848779daa0c1c82047db8fb621da77ace6f205e102481f408187ba0202778cab125822a42777c67312d93bae357929c9bbf1b5432b4ce98daa1a82649ce6f26f240ea040cedf07c23bac6ef889f06723bbc2c79633010233a475683e504f2324c31e8e029927163ca8c84d71926252ca69951309325822777c3e12c15377e1f08dde9ddb394c7a584031e9d377e77588a12c1658246ef88a12c16506c1e9933e9dd7227c1f085bf2c16460462c4ee7859a5612772c2bb1d693b6e76d92c51ced3b8e304829e9db7100476d4ee185a2233a76fc3e1087d3b6e2048e689cb3099c72c4ed7a44e46dc8874ec788d240e2762c1911ae13ad6a0b95e727813a9635f862310213a8e80b8ecf08ea401a750c36b16153a6674c8b1325122c9274ccb0916260dac5944e9796262ca41c18a6e9d2b191c46995189d17443c2214d99a00e405c7678d991fcd3a2614c8ac58b22006a554caa9158a0dac5594e8193d232944fa46518ca25182075c0eb101531de29b869518ed39b68d884e49cc7489c9ab4e61a03a3fb482083f31da9396e27e95d09cb308bc28c4de38a1e378a728c00f239939369ab81a98aae06a244fc3e1113d392e76d8f5705de3fc2722c319111637d22afd027206e100c73c43b38a42157c1d94e339c6639147c084071cad39161ff84031cb538ce72c8f7d081a3e22644cff91cca100c7fb49118db22442474c10511d1233612388cc911f11b4447479d8d961e7254cc5a7258515a62b494b892073224481456986f22a621f9c03907e511de257856885a711dc1694e2782d24982712c03b26c53876041807d19a138262d885ab003214626fdc1952b5519462c58650900f52a44034ded9d9a3fdc7a388ed200933be21a9356913f227c00988a11b7a37b244fc01311423dcc2d68ded007a031c0438cef07f24c04ab081b90366227a6fac5b3003220743fe85589bdb004c1ee86d90af6181c45085d529c2582a6efc86f27b5362e6c584c11599324e26b8c932b3a33669a58d8b1581324e8208ed9204223b47aa4c7f81e207825e6c03d27d6021a220cf9f210d09be0c093268027004c649857b179a110490a826f022252d419493572a5909be36c857b0882181c0098c9304de4cec0408c7f19b202e408381031bb3006468a4d59913a294c5e38331162d33c6196833114ad) (q (ReplayFast.packedGroup 6 0x383c80484f719f10d965c28365171d3dc6234900e94d70d94535451186321442076c433086203b4aca41a983520f9a489d1c5285e14244894c7f91ee0c7463f4f63a51212e425b8aba917301bc45c40778cc652ec03b84ce86bb05e40ea835d0bf53cbe26692b48a23144480b8ecf0c66401a311c8430fea188a73dc2691efd3096994844298270cec11949f383ca077c0de46ed984a27cc60986ed186526c65948b2513622c4cadf8a6e9c7f3d4481e82471c2537de7aa9049048e3852688c8f102b61fbc0968328949b37dc70d82ed1a223cbc1208f6285ab58ec1b2837d1499075616a939910020752711d0ab1c463dd4afa909a85ab200416a9398928b38fc73d8f710806251417890588c3b18740f5486381d2218a77bd4e9171b5414624958b2aaa17345c18b8d06de2a42747d0af1dee11ac84a4df79bfa386c6fb47538ea63ee24a2c9451d1d3b060db81b103c137fe6ff81368fbb0f3422185e1221e25b446787dc91e30034478487d9d8233146ed887d0475187627285e2891b1a4c30e848c9d5727745e08b8517b207fc7554fe79bc647127b8cf7120ae0bc484c4961803216dc4b04f7f8fde0ca24b0c6a10d7e2582203c4071cdb33647ed4e319cda08ca6f4cde91c61386e17483031c36091c8324de99bd23dfa7f1c24717a93f7e71e8e31048e38aa7eec8c123893f6e6998f7727be42527c0d1011f013e1e26184c114ed3dfe7bf8f869f03432423290d49c633e74adb8f809c574414866846921f9388685990b497ab388471584651c6112965ed84a517a930162518bd49803568460c836518012f965eb84bd1539128625084b717c922961b28c0490932294424837d06ca3022694cd291649065655f81949f9330547e4836525a22ff244fc89f18293f6660a8ac1070630e27ebca3b148a0dac51e48a5914a2f1a750cb351d422c5a1aed2cb285a0d727eac4b509862a7a1aec35d06b618749df4fd1a5b63bda755c5cd1e61342e8668eab080643aa564c4a909862b22315d3d50b3a284c58c8b1b096a07f47e286af1aba5574315855b15f2194c6854fcfa1e243e423490c29f9b064c24b4acd959a12ac5644fcb801657327e4cc1506f62b027e1cb25220e3e9a7e0c4b509522f827d0d42d259644d27cbc201230d3cf65818b0113562b9c2e6941e922b0ba448a830308c641726fbcdf71f42090479e4e5585d20c0c82f90652bea386a6f4c46f08c63e5a688cdf705da37a22ddc0ab01f51616221910f0b1e109c68843058b0a16ec7c983051d71376692092249b4b06d449c48d5837206cc46a4d6395ee29a41b48af89aaf2be44348b00998b39548f38f2108d23c1224ec839093926ce0158d6292032cf49418b60913b0d6c587488f938e02ac544488984022222353cbc717962a6c5df8901170509ae353826b0d4e376242bc12d11851c6e28f888e8ac70f7c21f427f8af61b6400c83230cae186c13f85631a0e0f346fa45638af609fc13c83230db2195c30d832703d207741568257002617943018601198a17442ea8fb71232339c151856301423e64a918da510ae227426b93510e3656340b88e1484ff0c8c36c86570c360c9c0f4815f03ba095c00c827f11a614dc3fe851901024f6213fc6d90cae186c15680130c0233142e885d51f6e246467388291a920a2c6ab88571f96133444e89b304fd3ee621381e09f6f00642e885d3130139fe58b837d166920a673f8ad310522b5a7d7c38124193eae5b6958b16f93ea6af384cc92231b6400c891111853e7e80b90150cfa40427a3ce131ea240f43e8901c8ac73fdc7d490011e8e0e9c2a385629dcb027c7724e879f3e4f8a742c1bb24e926961ef8ffa933b2694a9f899c932726b44c9838313713326664870a9d0712ec6ae4cb59382562c4e349b3996a12944d990e3162939fe7d58b1b06f22c124f3ce7f13ce1034207908e93cf3a142058e828823444c7439097082242524b1c963070227bc1b389e69f130dd41c08bec9b773ebc7c4840b1b753ebe83b908f07fe41fa7d5c38707022be27d3cb13194a2c927d2caf9160e0dc458d4aed89d244b409092e501ae2bb27d1ca6f162632a45924f9fab8a1f4a7ccc0c30176209a7c4d075080a41ba73fd07720ea104473f4f8588163ffa075c5d701d509ae13585189efb05442714441888241c278cd19f15c53c4605980ad133d3a6e1ff90349cfb15144664d3b89ca34ea728c1bb0195283e972912d297d1d365788b1f0e9a2cb246cd11111b2283c80b4e1f9ea2384c1218ffa9bd702cc05689929bb34ac428c4dada78e379a6cccf55048638526c0c1ed2929261e4c3935699df33bc8fb4d3da10a387c1238f689a6f0c0c8334d158b4e400a44ec89d162d0ede1db92f099cb39f42f64cd1944201bc4de4ccba4b2005cb064acf8ed60e62565c5cd2aa92aa60719480941f0bf47a4491982620b7246ecf191996283a46cd1111fe9231e2d38dac91532b0460a836917f90cfe19f84b7159522965dc836b17d105e60bc8deb1781227e1be8c38910b200c0664407880e2aa460c837717dd213e61184a5183521265f98371184120f600c826d004e1fbc6fd47e5abce116a2ddc3032a65161648c8f74880f2aa41c18369180108ee3f2958880f7360403d84068337234c00d419584122b020aacb63194a2dca089c5310ade16ea066cf6108a1) (ReplayFast.packedGroup 6 0x410480e846908de40e481d812f273a132c31582989bab08044ed498d931a3d9417c82fd1ee935c67c38cd89a6f01546734d2991b23cf24c6cf651a6e3da21b0c98d06c133fe1ed83dd04b12f565ea8e3c98933a2412c4a7184560942526c3e126b512c626384b08ddb29346fe4485a15242b484f90a708ca121437645dda68652f22cfc3fd2071112e03b853906aa16e42c88433a6020a621aac07726020d5453881c500ee1b5435083d70cce167a1aac077260201dc29c8f0900ee4c0403b85390b5e33b419c8a710b3a4e6c46783db05320ed4005833b001e003400c832b0796112c1aa89f3099610cc22d8fb320723b54820846d1bfd0d5600c844b093e133ca74835488971824225881104ee56542ee4355a01a312413b95950bba579c1aa8d1898931714131950521fe3122076c43526ae03b2676c3d700ed2abe557904897cb0c2497a4913a85e064c4894bd39f26437471d8b8dabea43ea55fce351f1a4364afa90f2955f38547aa95f5205529c6a27807780ee0cec02a49dd867a015221bc863086d25862358f52906b20d424e451184ca1442473c30305d2239a4a6c8c90379238e2ac8f008fcf021402a47df94e234a20f3d041203a079c81c44b18962311216cc2d91cf51d365e089dd17ae2f4c57e8a3f00de1f7a375d6092ac101de32a80768c47188c806462ba82e582a311d04106063d422eec2d92815167e0ca903a8abf33fc69445539faa2f92288c59f057113de716830b1be510b673390070806402a214c1c3237235c20efc1df05a7407c81384652041077e7e7846f081a3aa20e7c2d3255905de9139417221d025e01780391ba901de0bb829703be3f942c88077039e10a4af78d870b72133404b80e529ca3bbc9ed442982ee0a5c0ef8111039e135c21e86092569073e03b833b02ee0a5c0ef8fe504b6167419581cf2bde361c10284cb093e1a4c34c80e51a76385c4b685c50fba1d320e7c07702ee0a5c0ef811125523f942ce843d079a18240e781590ca6193421483291e3a2582214c64d0cee0cac7d9896d063219a45c68510839f05dc0ef8297022210f43048ee1256901de0bb826303be48ac19d829702223f942c88279065610f41e6860900ee135c2dc95190ca6073c70b82b5085225b43f281a50fcd01de0bb829703be04441e6843d04ca48ac95482110b6e19342168159110a033402482b52a0601da216c5b703be05dc14b8111087a18249158fe504220b7c4938ee10a7e48d40ca8df71a1638cc27993ba885309e4915826309ae05640ea840706321f6c74742ed873a386c7a282ed1eb5077e0bb8591052e09e42af81df0bba10b419d85910852096c108832b088646f420d862309ee385c7e183390dd639fcac5862a885b0f9c2a985e3085a582a3eed58b1f8a2c62311d595002a0c6447195e71e5d17760bb81df056a385c12985e104c6157c108832b0bba317474c800b002e19346f191bf067234448b245dda472077e0bb862303be4f04777941683bf077c2ee462383be05dc14b82650c4625b4b118c928c47077c21a83e70abe4f548fb91a1057d077e0bb81df282e188c77793c08c4705dc0ef93ad0abe09e413186230886106c19583390fba13dc424958b1f4a35446fb462382ee077c04f82270575077e2af81770c460a5c61281df012e4f6c95a84d7099a480c7f3928090fb3d2c81182471c211f9622e8fdd0629073e74c8b0f039e3d8c6b646eb96062be44d5933715cd188e1e68e8a8abf05dc14b855f07ce188cb05842d0c11188e0bb86eb0abe17760bb82972c15157e0bb887d0c9a110c1e68339129a443c20d8177052e09e42ce833b09ee177470b8f3d0abe0c0c77645dd8bba08cc18c8015002e53ec2db82110fca188a4a6d10f02ee0a5c21c809727b619a44b6487da37a1baea0b866712d916167608fca86bb505c61240278176030c0134177867205da0d4d3e9292905de14c801902ee030c0d482531a22385c05d832b0c9a1fbc77b832883530a640bb80c1018602ec0cf827906ba4f5478781a90b0a0c6473045858b3a3c3c19583cd0886106c91383190442006442687db10fa13dc24f81b9036621244a685f32b16592c06886eb20a506a606080c30032138c0da8129002e06a41e6858518250d7614c817706ba06a40608443244e0c6432680c10fb62abc0dc81b30d261a6419d8d3a955f1674195887dab3a3aaa1aec29902ee030406184e3037606d40978129025a005c676835d03530f9c0d4833b26ad0d7600c832b079a110c2c2841b0c9a4ecc2db801904f21674311822b09ee21f46f48e5506ba3cfa43eceab1dfe2abc1ff8e9e86bb3f046fb435b85d625dc7a24177865621f41ad82531c2e193426b815902ee0d747c38fd086b70a6443e8f0f157e075496584d306ba010c723946d02560d6a55fc31904f221f478781590fb6135c7478e6c90fb21f455f82530c9a385c19581591d7e3bde7d09165026d3afe8ee8ebf1ac52afe43e829906322afc8ee859d06563bda55fd2270352110c05c80bf157d2e363ed8c492b162e340fb8a9a90fb0a647dc80bf0172006413c832b1fb6094c70b864d0fde0ca40ac8fa110fa3e8a7edc67702b2144632685109d1f3f547e84abfa48a16dc00c88030c9a08b403b4195957e0652564ce8f1fb5065656481949f7309e48068443079a106c27bcf492026)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x16d41aa405b84f2006404f835f0b6616b42bd86d900aa017c980944f076a0f5c1e5829900160034419874f0c0e142462985d52b2a53ec70b805b099a374c0e287de80bf027c1af85b300321b642bd805500f610840cd81df10661d3c30383e718a6175462e93570016017c02a832b00320b641948e1708ba17ec74c41df8336108404f835f0db215ec03d85f7079a0ce40ef4281850241320efc0551c8a077a11dccd92021077e13c87db06b9066e04f835f0b66006436c857b00aa505426b819b03be20cc3a786070862527462985d518ba06e421b41df80f6066c16f835f0b66006436c857b282a133424f8421013e015419582790bee10ec45581df27a21f9424e853f04763a64740887d0616379c45c8f4883bf1b6400c88ab0bca0cac13c81df103a07ac29f905b091a0b7c02a8dc904763a64a7883b310f908ee6628ddb094a08ea0cdc35f0b5a16cc00c86d90af6135ca0a84cd013e01540cd88330e9e181c218850918a6175462e81b900b610de00a93da83370d7c36c857b00f6127c210832b0b3a17dc1e688ab03d6391432c848d03351086210833900f51086210809f06be006436c857b00aa01ec21b874f0c0e0f9c62985d518ba4d5c0058d10886f23c40ac80550b5a0cac13c859d0bee10ec1e68fdd07f239147e684a9086e0a5c4268e9905da112e153848e886f239c1538afd1a1638cc12384f6884301ec04f835f0032015426b84cd282a06ec0db8431067223c421044318db215ec30383e70baa3352210c5b30db215ec2fb83cd03d622ac41c8f6127b50d7e225807a86bb2abc153c2a717ae13045f442a7896a12ec5ed41df899a19ac4b6419b8fb6360c8b28964813f0cec03dc27900f614542b783db07be3c2c2db85af013e0b7c33b83132916079a04fc62b02b101ee1af83170842066c153809f06be01ec02a82790626339c22e81df0796374c7118bd3157e1a042328b2883bf0d7c189845d013e01ec1538313025a0154673835d292a077c4d8435d9296321c64993b32ac10a9e1af831308ba04b41ef8421013e01ec02a8ce70ace252c1e683d704f22abc1ae89b10abe0a9c1e1951486bb00640a98c8706ba4ecc71e844286bb0a6488b835c80f700642c094df1296159c5268251154a33fc1898083025a1174aac84e3086e321c14c944500f50d7e218835f013e121402a82791e164c041e583db038a38ac6e9448580aa0f5c1ef893119ce567457e443186be293413c8cff1e150d7e210835f0337193c0cd435f86be027c210894b11e205646f1944f238a321c375435f82b20d7c02a809f084209e41eb83cd07be252c6738de3238a321c25488d915f90d7ea278a4d0b02159c4a5809f084223c40ac859d1bc647146439609190e006412c8aa500fa020c218882f124612141af8f6f109212847e78964813f108404f448f92ca2f5a210c57b1b51027e266809f003214c49ea88391bc604ce40688ca813f09e404f842109ae50542668de3129651f4a08845d02660c92210c4cd2bee241418b89311e160f845268ce71e522bf204fc4d7282a13349ea8de30032027c21085311a3110864a591c52821027e26b944f0376378c2ce858f120a0a64304809f091e139c02a83e7085e0f1c210815316bd139e14c809f0c123124552812d267e3ad2247c4d703760a6404f8609036e00641f08a4d0ea6109c21081530fdd10866738567099a123c26b81eb0d8e1084a3292a11a5110860dd82991d6a108427347419a7a1d0471c82451be11d0612482431f2114564a58d1f19d112a62548c4489cf127c09e8ec128ca05847b785150e82139c3dc870f1476478445b8af8947708045f08a3b147a01bc0b94a3bab4e28ea5f0caf7160a0dac57c44a58a46546c2b244a1894a12845f484ab17c138ae0ac89310aa5374e86d8e371f1e57d487b4c459ba637a261ac4a3097630d2254c4b5095213046224dd397aa38acafa90b721be43823a0c9db13c61d044ec4d1f8d32195a28ac9df148207e45f48bc71772212428a496597b62edc3a08bc08f531ea44b249378b5624da258c4bd096106b60c981ac96bf0ce440349719cf62d7a246c58d0919210636695ae8a1b143442042b78b2a0ada491c2131245253e108897091eb08144a746ff8d9e1bfa179c2f311e9346641c8dd29a0f081468f46e3816e1b8a566cd070c0524de107893680b719cc02d483b803220ea4ffc6d513fd06760ce8d18867f3e04824403180620cfc56647238b8e172439144a5894a2f5a143c2871e95244e4898501238939b66068c170f0a30521f9c93128da3dba140d0211db20fcc7f7427da02e3dc4803427b84f60a0413e4287a00e0a1c7344aa587a639b21b6c3850ad20db45524e899c3a096273dc37906da0e1c5fb4e6d87a209620f3c1e71ea1398653f8a8915161c4c4ca4e559bd23f7c7f18f809c8f02ac4e241998b220664138417782ee579c76b4b1d9446562c514418795de2c8c5938b1d030e2c4a71ec8631849376e662823b048e376a71acf5b202e0a1c73c4e2d81961b0c5a28b4d195229ea690c569176a34845a24e1bac721bea15bc2b7290130167e08c0517ad2f3699c819f179a2d5cace91650996117a6ffc4b522b5251629c92b484f709ec13e48e7928a239c7194df38a1252da116c22d104d312670e8c48947729141b58a3a8c5709e44c694631e16) (ReplayFast.packedGroup 6 0x39d20bbc43902ee3ad23fcc5a90ff1204e4638f188f1f56747d140e181c22172091c12316162c7c578878f1659048eac58b0715d62c440918b14901b08147f281c280e301c489d94088fbf1f7c52081fb178d16662cc82728ea739e4207902682a708140e1815102a61d4a1f7c3ef19e62542405c205021e06f20facf5503ea40aa403c53900ed1fe62d38c228fd738147e38f3b03ea3efa3f2d03d1ea2384c0fa90288fbf07f41018a3c8e732a24aa88a7e8c0f127c0e2448f80264d32140c48f05023d349e381f5203115a639c87cc8a4f526c5b5437392d60dcc3c287e086e7149c1b98aa706ce2ac21b9c37306fe2fb21b6c56906da181c69047dd92320ca2341c6810d06414236fd04b0cfe41321d0c3a1009e1b7a3c8d2770ac91df699c8fa88ea736c4760474f894237e23a6c28b12de1b0a375ce5d0ff210266bc84088dcb1a6c68f46c79d9e403c23590068ceb25847a5464f95ae2b6c5708add15aa1fac56f4645a022401c1ff900a8c2f185c25c84b7151918ae87b8e3721b607d47c7461d98f21e4230bcb7d098a2a221b0c01906c1178e2f18f008b0b41d41d48ef28a4f2d84540836916a91496293858521aa149486945858a3a147c86b4485920612120efc1df0b09129e253877c890b12146414491ab1629fa04ec4910139181e5a9836f14fd16ce5e38b4d06fe2a7a2d8ccad1d1916b629586e486db0db46904585954612f45f4455f8ffe4aa2218c68b0861131e34584c703f227aa29fcb330b462cd228ac9b70b4626e227dcaf923c22c0227bcf410041139e3f78c7f0651131e345843114a512c655a94f289532d4c5b08d0916cd12761008aec858b38bc1628e288933102c2008f12881338bc71484091b9d0e9e1d38f4b0a46408a247cf57278e408a23dd03d08f640a2024c33b00910ba61748eca891b089c98c448591fe3492233cd511025112e6358a28884312ec21044318402260a03dd3ff00f510ae76789771e910e765a38b3916961e3c5a142819b5a3842066c0cb00863692043c8eb092d012632a864d00aa021c19c805b019a0f9c0248159073a0cac14086d51d86188c5808af909f62bfa1cece17130e0c6499c4049865601241408f1516022be49478ca485032bf456d8b2527f22c4a043c0550672033402d8087105240320e3c46f08c6411a043c339010e23c4066865307ce016c0e3427d968a32945a641c79c2e393467789872afa071ca0b4087819a016c19c83e7009220a47679007202e11d404340498092385a066c27d00b60ce4066832b07c20a0421581371e7e5874ace86d519d23b0c33186692a5251946f48e9f122a0e72215c32b1c2e0c6467482ed0cce54a472a874c85031674195849f119e0a0422185c5085610c479f87dd136a2c5c5998ae1143207e421bc3791e7110c672d88b50656385c18c831d046606641768585002e2f347164281a472233a13ec2db019b016c00c86d90bee10ec19c827d0b5616c4228895f079a25b44718667063254a41fa8431033e0334118831d050223c4078864525690a063ed8c05050110c602a8159032a1f6c2fd8df715f909f619c805b1ace17dc36c859d11a607ac02a832b08623f7421b844b105209f47e1444b9c2e37dc18c82ed054d10de47888ab04ea10da218c055086110de0ac8055037622ac361946507560bb46a44431865610c4ace8fc31c2e37dc18c87db054d10c624f88ab0dce45942258e9916ae0554203c2151e910eae5a28b4d114e2d421aec0d701ba270a1aad1651e55012618c935700c233bc7268987107a579c9d98048811f023c07842db80b616fa134cad115aa2b643c78ade84af119c8394251a082474476340eb91a6187204fd03d1ea209147fd40918bae565203dc04302b5016e02d807b0d2a1a3c2d7869b04f2006421b863d108a18d42b784e504a20154191832710a611740f181dd03d22abc24c89192be20652041cf51201a0c0476a407da00e3b3c238901080f701ec74a805a80f715ec21b805b00320244075807b243223c412b8e1d01060f4c04f407b80b614dc2d680eb27ea024436c88830c3610dc00c961329ea09645268cff06aa01f40418835099a1c0c218826900f5095e36c888304ae47dc1d583e681d7024421b805b0a6e00645268892812310dc02d809127ea185c30d8c531be5024621b805b00320244a2783d70622186c566409180aa10dc2d6805b0c4a167400c827f01220c3467386d90c6e11241dc8967159a19642ab843b01d6054c0a88f7d117e0b6c88f832485b7088424f81b7115623dc40582db162e2cd4750868b25390b6e242868b2c8d03ae02a827909ae0b6caf38031155d024602a84370b5a016c31280190db218dc22483b9159a196421d835d0622339c1aa845d080e0c4445f827f0442127c4558091017606e406188f7100d02462ce8049012207bc16780eb090a2c5c59a8ea1253912166ae84e91642376457a44079f9a0b3433a435d80aa09e41888ce708ba0b3426b8b0f06ba101a218c07d0862071221bc64d00b510c6b31882f017604ec70e4421894630721d9ce7f16010d7e6ea8bc6806312c4018435d9f0e2b221aad0e71b3d0b6e26b8d71161e404216cccd92696362a04fc7ef2a2e0b6c04f41df8976131c54f419b83d6156441c409f903a08ac6fa407b83aa250202fd04308d2413202dc05b00f6)) (q (ReplayFast.packedGroup 6 0x1a3c34a88af108926c6562853b8a6e14eca0e4995a99e284229dc995052e4aa42c89519042214ec1934995852e33b4088438d871a19424c3c56f124d2256100928d11291b169d5848b0a1e4f5c22f8c970d89261601e8f8a9307013c9da939685ab0b547eb4977a762016402e894692eb3a14b178e508dbf07a419244399d4a10e2341cf9f0d061b7a4b7c963139125a62058e9a92cf06ec352496588864bca4b0d3010091041e08381031b010896120822492bb2f9c00989de8a0f141c27e805b002616e20a9c95d1fca4aa40a9402381c6008a385c70b140606f21bac97106ea2f2c5a8836717790dd633b8dc306ea0e045da495f808a3e2a257c4a3095e2cd24adc0a101f52436009890d1425245e25a8fc4922b1304a9e490d96322c5c58881fd0f09240e4d58b0116061f3c57348f380b623ca47fc0a1054523ce31e85870839239e31e88d58daa216243cc3170626010c0dd9558907b14dc03383b8829722c446a80ca80cf16344b440038006019c0a5482d8f52154407b47ed88ea23ca3f5c24305f631d203ac247078205c403a421d8a5a00b417e8243043901d63f680748fab0a5cacd80cb267216fa3aec04f2b851cfe29182471d0d1bae009805a8bb320f403b45b18916505a1c4c5b107120e0c57c45b194d20df453644419936243478f438d80260f6c024431f8b2233cc92e42d38e7e1d741c642178932087c10b82d3063e279a169c6eb042e087c1698f851fed0b4e10f85b10182126410b84410d22006431d863507721ff416944419b8e11042658691230a46742ec83b88dd7126410b90028b63178c6ef431f853e2f742a642d39022110a117cc2525e5085e41684990bc6006436a86570c7618d410b86690cca1a443fa85b1045e0c7c47894650fe2030c16945b19f32447c193431fab1e071210bc5e30daa195c31a863b09324634416821f00321a8c0f587fd10062044a5888e7042e3ecc968831f064a510c00b829f0182235218fc31f10f20a8210bc2791f320c9c0f181dd03d205ac4a68c5d1f06379422180f31cba16c420486eb05ea085c3f587d51cbd239ea8888e3a3ee05ac19348c7aa6e3872416c5e30839203600c882c8a771b547498dde8933016c3f3805b0182126434c880c8933016c0608205021a445c3498fe52552178c2da821f00ee48ac12c8d3b064d087e10f944f043e016c06089f3273653e210fc21f054614ec24c48c5900653ea1fec61b2671087e15186a52306178c13c8677033e06ec24c91570a360f5c1e583dd060a116455f88c5043e37741fe8e3a843f00b410f872b0f8655e45c690dc918b3e4c6f889b31d7122fea488c6491730f7c753489581fa048426348798176030c3f8468b8d160e6a433c635107d203688b94f8900b1f9c4ad45e38bc6030402d86490b0f00642c345e38bc614c415147a38fce20322f1c2a300b60a8c2d7857b040a1f9c91588050a12178c1ef87a2900b16bc00c85768933030c1da42d3838a0a844788276838f3c1c24c8f03080a3bf202fc2d3038e017a094c12918c51f76a5d8c77276d00ce019802d1b991ea611a8d368f3f2da40598ab68e7b0dec1bc80848cdb1fbc63143a5874a231230bc05b0545173e40287dc890f060c243451d841e3bea23dc09f1ff624b423d44918bfa51821f5c1bb1b010d161f5923a810b021450041a584420aaa042c3450b9e0cec9848a8903fa06945458085132a4fcc3dd87c70b861ed48cb85cf046a124454686cb14f2173428e9436810b173c2c08085034a2a2c2488a8d151207f489b85cd292629e22e7c1a515162a242488a8d0d9607f45328a7f0f2a111e3b487bd10d5111633687a8834b2a1454481a514ca31cc53f41a59512124454686cb0afa06946c98065193906962be8a8909222a340fe86d90656069435686b30cae189454186171aba167439e8013132a2a242488a8d0d9610ec1eb80cb09ae2a046a29320834b069421d873c834b059c5448491151a1b2c0fe84ef0f721e9423f84450afa1ed436c8013132a136c1a28a8101b22a0c26b8447150e4dcc53e839127121ba42e7817b14f20694ada92068e7b0d14aba449195120d14433849114fe31cc532873d1cc20cbc43c8c568e7b12445448a7f253e1f043b586d3132a15f43cf873c90f329ec3318665107e3162248ca8903fa004c54586cf09de1f043b58a7f0f2a29942c084910f3f0cbc62c8a7a89231244544479586660e6a39cc5cb10f1174679887690e021e5498680fc868b0d14500451d8a3a4e2a1a2ca89150607f42e288670e722a2c00985d50ba2174c1a2899515022a3430b80d90d96140c997932100de299445c8625112a474c201879e8e7307f436786bf0b8a4fcc3dd87c70be2156c53f87392b160cac1978a7b083a0f0c48b8a8c8a3b14740fe80d70c2603fc2a382258aca08943e64345951207f443380130baa17442e989951502036442288b914ca01bc07f85c30f760d1245cc62f065612423d5c58f0f5522de934882b80aa0442011c05502290046008802302b5161e415895084c3161c13048ab92ea0152449c0610792016c21e811091071f9c932485d80261b6428686010ba221744dc89b50f5226ac4d6923d1309217636c86010ba21434acc89fe8497092c02a40c58566031241ec013009120d67f88e0b048e3d12419c3d7009120a67298dcd048e) (ReplayFast.packedGroup 6 0x7f40718bc10fce10f49158c0d1566056462584bd0b9646a43db87bb23221f1c0bd80a11fca09bc5f7926f02ca176c60c85f109ae0b1c2f48f270c4a156caa980770acd09be1b7826e82f70b2ca658c1902f62282459c013182e305436780e3178229447568ab318961f9c8bf81db01420b2ca658c19114306040b28bee8f1f2e643c788a1181a29440098c17182a07f475748a194a230540fe8013182e22842d393f30f761f1c2f6855b18b10ede1db933e9143004c60b8c190b4a489c03c843d207d1e3e60a8b9916c603ac559878f0bc2489c938825b17de22841a88c1891432284913478f97322d8c075878f11571d7c450c07911cd1e3e3c78c0c90ab169487f478f8026305c2e58c1914a230540fe91368573589c3c782b88def503c02786f6900f05bc0168ef8894f060c25347fd8f5235023fbc4cb19d11fc60d78a17036a00123f0c64904b11f567c48bfb06ce303a2e8c1ff0b9603642e886048fa738640b88edc81e34f2c07888ee8f2b164403c805b0b811e4645095388a230034288478f8fce262a39dc05b0535144600e85108e670564767400f801e0b5c3f843c3867a0f0a37fc6691991036e02d80da8df718fc70b46e3853e4f04010463f846a01521e1c0190e3e59ac1e1822b0c7e18dc4bf42e185ea0b8417b8eb28d6f29141c18a048d3b16d445f46179e22391c04245f19832168c60b42258a8e08922e7d03d0a8a40a22a6c1050a9a3d422d6c5290a46413a2a6c105207e0414144900c8a97175c91c42c589e21f4c39786b719f20b1229dc69b1d29141e0458982898f039c30b44c5809a00bc29085470f2112b629b87fd07710b9e173938e890f0924a04418f82e2063a240c0131435112642e89b68813103c80344079e460074aea43a18d9e140a157c5ad02e901c6027807083e31534204817112f106ae12d92ca82ff3fd446c8f4912120beca2f8ece815f292c057840708922fcc1978ff4815f2aac22480af177105f62e682ae815f2fcc24382350026301c67d87690e321d943d2870f149607c449780f3095a30245fe8c030b4a0514262834902ce556c94e81ab02fe05f435680af07421202243c013180e2fcc67d87650e1e292c585848702ce300a243c333090e2152256c013180e292c5fe8c03028a059c0e583331616123e2c08c58880f101c19c8bb8890f05145fe4407880e0cec5854407880e112613c87e0886340cc200902307ae40f2094c129292910b60639537019510a6265942c825705c45024129825604a49f443f1837225f21b9c48f00264d3a011c0232425084610888c4863f07ec3ca42ff80f21f5215ac4ad090d09de25a8c34813712dc04d4273821225ca138c431098d09ae1f88079802601e2132c6c10f6a465c8d784a30f9e1eec3e386cf2716152ca0685cd0be2184c39d873301ae33d442d41ef841e23d20f6c2010dfd044e2bd811283bf3f2444f4011802234420dec01904d506761088e58831f0bfca28410b908a1a72073c01301cd03ae00980c101cf0a8c03c829881c3074474840df8afa0cf4224409b83fa4a8a03fcdeb010a02ac4d340798fce01fc03c833b149901e603f80790a76026c1ef83d700ee377a04dc10b0b2201fc459807901c203ac04d82b501c604340f780df0a760f7c21e80e71fca16740c791c306e610b20c7c59d063205643d48931121a29a4569837f0859042e2c8807f116601e407080eb01360ad4071810d03de3f9406f859d087a039c216942306e503ae04d8079246601fc06f853b07ae0f7c70b8ddf0656056479f8f151f45038603f80790136038c06f853b0b220a5cacd80930216235c0848491116a0384a008c9d0fee03ac70d8e171bbe0cac0ce84cf0f1d03ae15a959b0cd2315a03fc09b00fe507445b80790136037c03f959b0126235c45581db0a0250040c78e1b01d655820c7c669056a315a03fc2970fce45fa03cc09b01be14ec2c885bf052e098c03c9553105645fc03f80771c060754806407981be135c06f85bf0b22554c03b94e90a76236404d8263052e038c2ce818f03be01e40de8b0f07be1ea20dece67081a401a03cc09b04ca14ec1088317062604b403c935a831f40447ff8f552a2a2ab487f955d0b8a091415f8227161d026e04d85bf01be026c26b809b0b22006c0f6809b19e606f402a92a9031e09e406f87a90dde0c9c13893571ae235b2138c38916362c141bd8a7683db026c0de859104ee005467980552552063c1938507046506f60c78a4d19e622da0c7c09b0b22201c2dc409b99e6063c3f3811119da33cc3f392a9013614eca5d8591037a33a435c866904ee00744618324837b14ec18982cd0a760c5c06f859129a609da0c7c09b0df633cc4a2941c81d71a4c799409b81be16440758273013609c4a1181590fce1644139801519e614ec2ce831f022207bc2488e5b193a08cc2208e1716062c045658ae681d71a643498cf30fce4aa408883d7087a01dc075832681bf164406f8499031e33cc762827304e236d499c82cd11e1063e06f8499031e22d446780e3040a084416882b50b9e05ac683925e831f038c06f8499040a14ec2c8818f2976566c37182be81bf037c2df80e3040a084414b94f904ca015403c81ed21d9037e102859119e63b143f38429037a378c2df94f92c66133406f877d250204b48df453b8fce14ec2c882111362))) (q (q (ReplayFast.packedGroup 6 0xef49108d1d088e09ec3628cae84f711d43f6827b08c21dba223cd2f077a00042278475088d118636e836518d1113e6598401194d111e68e80011a5e0bfc1ef84311b89105e0008d2f194636346ca847504f610046c243bd805e00e4628427b89ba136c2458c30839b31ec06dc0db1a39014627084df00a1036e06d83d71a1d036e0e683cd01b634bc20180350002103c6d18d9505fe11d42378cb31b8209ce0978f22839b00041ef840f1b89036e6978035244200042078db8800334bc06d8273088e105c68e81cd000200d42018497244236748c08db719a60f341f08d8d18d215141dd82470dba4422000c4e109be322c2349221089e00040178799189a1dec1e783bd1909073606d8c7b1a5e09cc223841701b6347429584e109ba136c2308497081a073403c843d185a2dc4245827a839b163c1f083cd0922137c02481cd091636fc6c88c6d1122355224bc4e109b6004c0eb843b015a27c2230c447082e100c68b4451a8c231f42b686d71c1217d446044479a5e0f5c1ed83dd079636bc6338d8907761dfc397944f1956572c66744179aea34bc27084df09b60f7c1e683e11afa35bc630851f1122351c419833b087a2c7c1238cc6876f396ca4f8f00874722dc02d439787c231b2139c27300b50bfe0ba8299a2be0eea14bc72f0f6109ce06d8272848b091462a824919b50916122824318dd09ce03c829881b734bc13980db1a3a33f465d8d0d052e042462d802d0f7e1c9c3bc83a31a2e0b049e8429780b6036e68e829727a210f406d4297a602343c06d82ff1a5e0a5c2df84e109ba136c21e8c2d184e51d423a94d519310bfe9808d9b1aea34bc17f846f08d211d46d58da71f6a32aa17fc2731a060e8c3bc876f0f061e6c697844f1b4e0ffc6d58fb50fda32aa06dc2970b7e032c0e694750996036c7c589852302348c68780490086316c693928f12620bfa14bc01300b6347400982730196343421d829685ff1f4465d429789c2137426d93d116e230b4a3a92cb0fa909ce69782ff1a3a01e414b8093127e09cc2fe826b1a1e316c65d8d270086326423a839685ff566c14b807901960bfc2df81cd06ae1fda1cbc3070fa1075e27084db002610ec02d8b70839b1ad426e81cd03ae1aac26d8b7913f61834621436589c2137cae342c1887a016a149c5bf1ef6377a0aeca99169e16a45f540f7865608d402a820502ba20b407b83df004508de02a82051141073e230845882cb30045e08bb706d62f6a06fc497084e021a036c02513a228cc0fc81a700da2e641998aef01be2ea40b2855b0ae215e40e78bab08a217148918ba6839f05942ad80df175200944e88b99146601b41998aef065e2e141e18b8f0cc21d9c3e385a30bd90596519806d17320cbc5c28c5917560ccc57783c3171e0dac5cc9551174d037e0368a3317320ccc577832f170a0cac0d3857d0c5e037c31b8165167e4b3c538881c82cb2e64519806d065e2e141998aef0afa31645d586cd0db2069c06f81eb0cb20cac3178625004a27441c087150ec61f142d4868680db2e64ac58ba6804b0594009802500da28cc1998ba922721da43de86d103f613bc5d34025804a0d940e782370ebe01e4071805529f2239a11bc02506ca01540b2806d01c653e411b829300da059401280e306ca0154a7c8c73046d0a4e0ac8ac117ae050c11dc37b1d9d08de52c8a3f10a228220f7ca592bd62b020e7c02501c60d9402a94f9039e33640b281ef14ba3b6c50441ef80da05941998ca4839f3f6411d406d804a0d940b28aef164a038c02a94f900da29bc50a81fb00262c9c36884bd23521edc3e087c50ed60e5c1978afd11562ca42d184770a0a2c8c4378b0880db29bc1bd8e9706d22bf40e78b08804b0d940b283b7004a01b459481ef06f20dfc1b38afd14de2c2433492d100f2254a0f7cb25142a07ec926406d964a28540fd8013164e111c4204025876e059442f85f1046e1d045d38c390702009452c833322721d8c3a38c390b4a0e0407187e7087a4cfc21a85e1078e0fa40368ac12bc2028405b81ef0526096c160406d94b20ccc89c87630f8a1da43c58719187216941c085f10026067c2df8cd909ae390c94e8d4b243e02cc036865b22e6105a3a0c237076e05943a083812aa11d066398a5c846f0edc42f85a702ca0d9442f83b70be21e3cab287670f8e1da43c588b31e6217b445185c50ab610f4415843d046e0fa43f380a1082a0654333896d0e8122ce0b283b710be1f9c10285a70f1e4824451478f86560cb41998a590f1e28fa451c5f10da2559479887690b961ef42778c269143044400985bf0a9a045242fc01302ca296c199958b186d1e3ea6d8869149117c610181fb14b10ede0b2836515b6004c5ba86d1144e0c7c3b487bd253e2dca15cc22705710d961b2822706760ae2012c025184d04d61028a1710be04d418a423b89ae08ea15cc0e305710d965d383b708fa28cc0b28b8506ca0cbc1bd837d194a2a4c5d5849f040a57c21dbc3b7167e059451981fb00262ea492487690f7a2e9c386886b11462a4c5d581ad17490ede1db8ba72aa205921dbc16507022eac2c0816506f22e1419e841c858f07ac3338f4084df1b249b4417b91de00fc021810c82cb1e3c5cc8c1502ca2d8c0098c170b4e29440fe8c1102ce3aec73686b3087a0eda0b2c8b30026305c60a86cf14a2) (ReplayFast.packedGroup 6 0x20d437d882900de23dc6f38e191c1e384c50b8283088603a470383cd02ed046608980db275e158a089c31501b60714214808d0cee067c08988330205044e18a80db038a10a424f832b0cee067c151828b020605541eb916482073d4476a859f2081036e00c8339042e21e435294bb0daa234c089841c811b040c04680db0c7a0c5a08ac3a70501036e19c8102811b036c00c808d016e02f40d7866c8213252c67441038206023406d810501820284102801302f657c40849301116a24647bd81148213040c08486a4822b004c3ed959d169200945ec8bc10e8a2eda084c01902060814af8808d01b6041405b80bd0182004c3f781e1031a20bc3ee94431efe08c428e4103811a036c073c0bd003202dc08287ef128d036e06d83d70119036e04687a309961f9c6c380e727ae038c072802100261a643498f3703d5023645b808d02324c043528109011a4c042a681031c26045496880e301b6030424f84cb221a14d47a8903d193a091c1344119811a02f4899408d81b602dc80e808d205e0fdca0d84cb1ef1023605b80db021202f400c880903ca045408181ad1fa6082c709901d03d21624046811902723fb47a88ed50552403208cced5005e0e7c08c9039027611ac7a88e250fd61dbc7fd86db063201347d641ad837604bc7b941158212030406d80791552182427f910d25e5042610287e70229036e102888280cf37ac033409d9ea240f4814873f1c25019e055808480a7006402980670c6a1a3c25640678dd6014c29b86d91941014e033801300a617f436c80490cad019e1eb8053a602014c00995730092159a029c5f5119600642b585310dd6019a000cd1d00020f346894051808604bc93a84e3019100060288d0f1a3a0f7c69380010ab614842a283bb0dba1f34248864d0aca0914660946718bd014600093a918f6014405980db081e02740298d1d021206b465981a11ad106b60d68000821331ec06d840300a6329c0d08d6080a3136c02884df158d02760288d1d18f60274009843b09c2136c55e80ab13e1027604e8279000204243d581d6813b347404e843d185502760288c7b09b6223c02d81d680a3014c0e281bf1a3a0004028869b0249014626e84df09b630f40df8d1d087610f404e84cb037e347421d849f18f6036c211848b081e014c06d83af0002189435a86b10d56136c6598d952bca014461b8c390bd246b434241bf80a6036c1d78c7b09c2137426d8c2d039a103c0df848b0996309c10395e51965081e68e8c7b052e00020dfcd1d09c2136c26e8c2d0326014c63d81d7037e125c22141cd9a3a036c63d80010806103c0848da3092e14ea029c0db18f6000427084db00a6100c20781091b464fdc29b869b1a72135c3be8d61039a2fe43ca83411a0107360298109000231ec06d8403081e368c34d8d1d024b10f421d82da8213036c63d8403081a368204ec0db18f60004201840f081a368c0e68da080a7081c68e8c7b0212000468e812508464e3404e80db18f6103c6ca8db91a7e014c3cc877b06ca113a092c001271a347404e8c7b01b600d41cf84e109be136c304827b12ae103c08483e107be36546dc8d3f1a0a371463881250a0d0a5e2c784972a3109ee1e68d1c813b3474000830d28be081c97a800d2c46027421283b8813b02741fc86092561081e68e8c7b0212075e06d8c7b081e10346e041cd8d360b6a06dc1cd18f6137c26d80db158e30ac21e80ab13f1036e0eb81cd01b6137426f84db187a30ac265843d0876310416d95d7187d036e0eb80db0c0e35ea0ebc3d7039b036c6ba80012722319c65583db0796333c6d78d890a46013c6a6864d1a9d06b629b81d72c55036e06d8d0e8213000429b858f092e3a542de82c100b60fd41fc81ad29a5036e90c800080a71854092845480a30a6469640019a3a0f5c68e80db000234bc0e6810900a6081c13d8c811afe35ec2398465193e35dc66380510e4e356a028c6dd00a210146b94051825e010c7c583ad079a138c6b7805119d509ee1038053039a34740008d2f08de370466b827b0e4e1b741b283bc84f745a46b2420782120734000820704f60bfc1cb83cf08160a5c1ff8da2852f010c0008d2f09ba136c7c583ad04f2067c6b486810606132414b9404879f0734103827b02120bfc1cb8043000234bc6e084011b423e2c13c8d6506060c2a17fc1cd040e014c697841705fd0e5e0008cd70816337217fc0011962102c65942078212073406d80011a5e137426d8c811afe35ec33e84051ae60bfc39387af0992067c1d680cb193e09e410342ff8dba34740298365079a35ba029c05309223182029c1cd1a3a34bc029846f072d014e2238109003207340008d2f08c2370463682ff1962335c2008da1012a0eb40d781b50d4a3594029867f060605445ed42ff839a34746978039079e364417f83e31b7d12461f08d1c88c33474000840b089f0f846384447839a09ea084c4470212036c3f38c4c8213042468e4447839a343c6978447089e11bc691444f805e3474697840b079a36441b2915f02e9111e0008d2a882f111c20b8d1d08160ef220bcd1d0002105a223c36522be1fb220bc3cd1b290ef61e68d908213042462d427b81b60004647840b1919081e1038cc6839b343c0e68d1d04f604a60dd812884f7073468e83e11a3a34bc1de922104f60f3420b427b9a5e)) (q (ReplayFast.packedGroup 6 0x1e442ea94d704f21794a4884d71ae2469416284312205016602986d90af618042ea94d72b32023c24a8013003202ec061805924ae50440c981b908ba139a02cc08f00aa1934029857b001a030c05d832b0db218042ea94d70a1a125410383cd002600641eb84cd0fde024400b93cb08b617ec0318059026d018e300801900c60c6429e880e8123003426680c30176304c01386fb1efe004416b8db3121e17ea047c053040e023c009864d065601ec0ec85d7294e442c220838a811f0f5c00983e1116209fc04886d900a6180400983e127fe081c36c80190ad615cc1ec85f9119609fc1b181e51222023c36f9228840f15ec19c80531985079600c823f1991023e6658ccc80b3016404741c5802616d40e280ca83b3014c36c86550c0105960b28c4e826f385c09b41d783d620e41fd41cd801a032a0e1c60905363e2a0c4c02d2aed05fe31d86351006315a09dcb010276003458284bb02fd04ee09d8aff16022c0c573888d14d212f443887b50f76465c3e38189160a199c36a8af91e7e13ec091871d0656156c0f592cb1bbe096c4128ce083132c0c5808ae70b9a29a40fb913682772c0c5808483094606240e18b050cba04ea0e1cb0115ce173436a84fb02463f14334859d099e1a8a0c4cb01094605fc0068b0482ff2c0c57385cd031104ee2d18a69071258fa091cd63024629b41b78b0682470dec53541138676093a046c4e5046500f606b8894801b00340e2813b011a006436a863b0c6a192441b803d0cd24b4496681eb17ba20944018443294e3bd201ec03d00aa00340e1864d0c92339c09d811315a6355c57b4113807a0154006864d0c92339c31a81c50daa023400c863b106e463409d817f16b2073434881eb104a200c2218113024507367aa82f51ffd0716006868f0276006431a84ad18ed06667588edd05123b3a01ec199001a00f409d805318ed070e31e800c8333003431a800d007a1a3c34a81eb11a61a6c0e2819925a2517c88f8537003214642aa83288333003401e869b223e071429b808d0332186c186812d129e0204a1e855500920c9a0ccc03d0b22003429b868f0d2a04ec00c9339033209d40f588030c7223c2000c0010fad06fe0009388836f000498541b1800207620d6c0010dd1052e0008716807b052c006803d06760064332886704b24e440d6403d801a00f41dc41ad949a057a0a5c03d001a036e34b869103d500f6006808d00321aec01e814b1032036c8c68f4108860f6c979414ba76e052c006803d0a6604ec35d808d093e132c7a080c903724ea40dd93ff035a4b44885944302ee4bcc2a5839c835b04ec0068019294e165438583fd100505ee00c8824807b00f40a5c019104a003206dc6390c82204201ec14b04b20f740a5825902f600f4046813b149a036a0bdc14b04b24edc006939102f5052e9db814b0d76132c7a080c882f7132c35d84f6829704ec35d800d011a4edc24f84cb061e4ea47a0817b294e052c9688965102e0c6c0bb910b073905ee2a592f282ef10ac1ad82e91d61057e81f8821203904ee10b864d001904667688ed308023b72089c2f51ea1036e9798f8b087d003606d800d01d316046ef40db86760032064c02107ae3bd2006c0e9001a036c08988dd022600344d287fc801b03a40648113001a023409d811903d203340f486c30b2252041598326827706bc0c8874c8233003406d8119008604e60da88ee823303a408c80c9027207741938ddf0e6a315a09cc8cf0385046606480db02260034046858b29763944a2781b70d860adc46488f127964654abe815f2632152ca308c5c81d30324006808d289e0122064c0c9065600344b380db02260a2c08c80e907150466a4880db001a1b544a8866910ad03a699c86a50996044c0068967051601542c382ed0c9d0326006896701b6044c14586a5093e237446c827c801b003408980db011a237406480a108822d144de8ad3169a28848bd806f0ed21c0407d40c98226003406d88dd038a127c09c400d8192044c006832b0daa377c46980e9038a1a4c1ea946081d30cac6ef86d511a6044c0299460801b003406d80c9088203a4980928f147e2bf45e08c7317ad03a60068113011a4ffc06d80c908824c0407481192b3a3caa08cc4cb08be014c45a40e9a60203a2006c11301b6032422081c50d8638d424f86930d322f7408c91fb0a720034a0e87490bae07aa08cc2871c9211d479540c9823204ec35284cb2922044c06d808d19724ffc064804502ee524436a895111a2198c33482dd0fb645945a44177a922442c36a86ff12a104ee352849f0226036c04681190142110409d83ef221504ee5a289bd169a2ce4369850a8233036c08986a5093e046209cc44104f90466145844111ba09f2089c08d043e178c34e84990d4a52444a886690cca046409c958f022504e624c89510232178c33286a52306524434e821f011a006409c80bb018606cc0dc91850fde078407789648273087c0468112823312644b382a2822727cc14f8bdd045d03a6220835481b703a410b80e9083a03a402a80db0dae0f6c189827f0aa2208c2fa888b1c11036e06d811307b6158a089c531076d03a60748499071a03a424c808d1066015419580db12523d44709903d048e3502074c11300aa0c2419580db011a006435282a3051652440db81b1023222fc58e8d41196a) (q (ReplayFast.packedGroup 6 0x1341d78257020e06a2030c04d013e40f47a8803b07a6173c7a889291e9d01361d78257013e3d447fd8259009a39bc0888c93087e582c160800d12524f7c122853b1bc60942026c04d013e0ebc12b903d1ea208f403083e6847b384c29783af1ff63eb413f823d0f920acc00681bb2076057c2378e9520810ace02194d322d90136709804d009e3eb4814806184b24d5c030820f075e095c15982b9057d0b061d1807e857f324cab0804327a209ac91342b9875e095c107806104b20acc04f8ffb0572044415f800d048a0b6a15fc20f00c20acc15c81111cde155c449807e857325d40dd8043201a076c03c81932ab22272159c3af218a10fc04a804312461fbc1924257813e3fec76a892d04ad0a062078049207d063e820903907ca40740c78f51060e11ac9e380cf05e63cb20c7d01d207211ac08e8e13031e3fea12bcf51203a225c396825700e740f47fd86f51ea204f4709825903b23d1c0b884f500e644848148fad080e33ba12bc13d07a611ea0e7cfed05ca0cac11a8e13005605c412c8f51039e407444b872d0dea0f449e79028839f0caca1041c1879640a20dcc0ab015a02120c9c69b03260f7c6ef41938dca1a4c0c985b7002600343f380190d321a6c457883b0b02261c0ac88b7017202fc0dc822d0de506e64988e1f0275064e00986930dca064c46541b18d36377c34c86930d3619dc45781b107b63eec2fa85ab1c120f94228860b111638347fb90051ffa41540178469055d06ce0ac8c4b1d9906c62ad8693119606c40d9805b032506ce2e2859d05a253a40ac8ecd189617ac50641b18a62178ca4f401f92564d6400f41a79eb20bc47f9418d83da56920c5cd972afd04de4a5866f0cd615da081c5850752095a063c1ff01b21aa493940978076025a01bc039006e4bda046d00b200e100480a40578572023402b8b4e811b2f240469308813b515c399408d854a069c2ef85db0b0226045f38bd91f5e2faa02bc9e1091a2f4406c8bc903fe4c1c1318bbb17be096c1138511011a00345f5836b00ae062c1918be3261244d435f82bb282102364f0848d17a203645e481ff260e098c5dd8bdf04b6089c55094e30302015e5e4838f1486059c0d883230eb60d2a022c12d061250f2011c08d0df5005e00883dd022100461ee80170022011489983db00460f5c04e80c700ae0ec409b40c7802e0f6c01183d72602180c008825919ce455c02291330502028400681bb07e20c5c49880d113562c042f9889480af015c2498955037604da02bc01900ae50449d8402380220f6c12c80170046257c13c95d3001a0f2c1eb801107b6339c1628dd28047005c00c80450206063401181cf0936495c9d8402387960f5c00b801107b6339c0229133004606cca6980c68367339c00682c505d243dc86d8f8f1cfa38da0c6c011284104de76a8ffb207a384c820871b2071040e022913300220f6c4a54023a6021a94162830c802f0f5c008804522660f6c1e580f31ff61f9478b8f5080230114899801101e60f6c1e5802307ae005c26b81bb08821f9200bc0452602005c899866712a1008e022913302060cec1ed83d71c7e0c6a00bc3d700220f2c1ed804522660cec011809d05be040c17f8e3f002d040e98086a4813b133c00684cc80474c041eb8045226600441ed83cb004600340ac84cf032a0272011c0110676004c08180230182204c81f4023879600440229133067644341ed84fd0046134c0ac809c82070f6c71f4023802e00c437d8205004502765e782fe80230cec0084017895e04dc5984011a21a13f49808281001a0afc1eb804522660f6c1e5809d037606bc0da80cd03c20a6c081801702a20044159823282071fcc194409da60244342808281008a02840dc893904f202740d9818d02050276301800d03c20704068849f060a38fc81f809d0fca0e8429f41b9850200340dc82dd04f20c1419c82c08207067c08142dda21a14049808281033e4ffc081c683237e040a15fc281001a07a40ee83d70032011489983db0142443498085010c060c741a083eb057e02543f742bf893e1bec0f481dd12fa0b74a0986bf060a0afc4814341801a0ca637d831b858a40ea187c27718710c3678d908321e238dc87b871b21f10bfe079862a85d321ec5f2898c85bb0c5c18d8314858b441c59a84c116490b061538dd2856f16f4221858f221d0aa6a7b816982d2157a14fc00d0b7d0a6600682da852f3b3c6fe8994850f14c412c4283929235aa140c0450196031c02d953684fb28742d18a1a81ff035c07f922d258107360e685be806b00d4017803b1b9509ee151953701862052134c1ff03f2288a122c00d04d2091428785010b82004c02d8268848b15ec00c832b159a51ac1224269865615eca388245865615ec00c82450c0632dc02c82a305162372122c01300b60cac36c857b001a234c49a8da8847f3df4151423182ce5122117c01300b615ec24a421f9896329454f420ba27e4092103c079248907960558a0683b33fec7098ed5203a1fac81c41938d76234ca30413789762cb202cc059012315fc1f08c9c811f21242508421094612ec4524063a33623aa02cc0530af6125410386d90026028430085d529ae01647db83d707c209fcaca89770f5221746dd8d59220e127202cc01300a61b642bd860107ae193404784950a1a01649d88c130df6) (ReplayFast.packedGroup 6 0x33c03d80110a7a02ec4b3865300862f9400c81bb02a21fc4002939311de04eca888087079203c44b69205236104ee00c83c5085e3a9407781bd048204ea0a8c1af036a1af43268655019e01ec008853d0176194c0218be5003206ec1f38443047a05447be886303ae3f74212891283af3a9421c855903ad08f603d8655035e06d435e801107ce110c05d8279019e19344b3804303764e4c47780df084e2abc322805f054e09dc44f413b9c6208f41628e9f027501ee19c807a819f033c4b0425180a60164301412f82a204bc1538fcf1e5509362a285471f7909064898fcc847b1bb43a7423797920dac5dd4223a68625c210ecb3b16820dac59e403b805e00ec6f340e9867603a2109c2410989033e06080ce831300ec0c4400f803a003a0f3c6d1063d000e034800283b307a415641cf839e3c9478284631e41073eacf84712cbd070600c93d9107906a67758f38831f222499281d110ea1eda0c5c3690e1905d636991d90f821dac34541578976542a0a7c7e307064b9c1a4413981863df409c414d83223b2208ec3d70001005e1eb80168237168c137411187c20002083c2fb05ea3b3a067c013053d03362b284a50f9a3e747cd8f95074a3d0a04fc75320a1020ea07902280ef0cbc5b64073ace2075201ac03509e637bc0148e5680c3056410288ee8083175c2e985d500825382026c6bf2566166429e81bc808f0aa4193404582ce072a015c2ef1bad007e7678ee905f60b947af4001808a011c1ed80010afe007c0158fb5087e582c482858f19be0034a694047808e000403083d119390116030801f1daa00040228ffb08ba073a022ced5009a062c7a8830707b60f2c022404d8caa3b5403080732082020c026804480e740747a8830708ea3d1a015d03b00020184015825904a6193418c904110f601141e5901d08de01da015c581000300ac00083db203a027c81d846f00e5027e04f801f1f6a0004066801f07b60e8cb05858f08a1033604f800107b6007c7da843e813f00041ed901d00563b5423a80738c924102000c02b00023b54023804d208211d41e5901c809b0184709903d1ea23b5400f845d1fda0bbc0b7872d0796193403940478002020c0224001a07a007c0308e13025e3d4471f802d00023fec026901d079640a406782fd2791000603080010086011c737811105024072000c64d208240f47a8852300c238fc00f8e131a364e4c5f282df201a3fb40b786110e561f0c316867f0cf619e40b787290dc2233427885410a860002022c0611c2640f47a8816f0e521b842918e3f281240a2015c02b1daa011481e801f025e01847a88e3f013e3fec06680cfa7c24102066c523003e0184709821d0e561f0c173845d1fd9027e0158ed5008a01dc023801f025e19348208157201a0034594867f23f640fa03bc0611e8e027c3268622808b01141ed8ffb203a01847a88e1f04464f74820404580c2384c0158ed507b64074017864b20823d4471287770e5e01148068623127a1efc9e3830b1cde3f4c067827919e601e4062404580c2384c80e802f207e459c806402b80c2384c01581711ff619540308e13207a3d4402285cf119a04f40d48876808b01147f680611ea20bbc1e58f46808b117400f402b80c2384c01580450e0e3d4409e807710ee053408d8fed142a033c18c8e1e80ef01843268e1f142901163b9872b00c2384c7a88045208201dc0d4816f020d01de712901c808b3d443b9872b00c2384c01589211c7e0f6c0ba901c803f40e40308e1303b241043078f51005a14b400f8ed510ee047423680450e4e1cb439587970e121f0c229814f0c62120c0cf84b30cee135481d4045803e3b547a881d920820184490818f1c7d007e0308e131ea2076400f903d008a188c0b74045803e40f40ec90412072018470987270e5a1dd402291ab203901163a88077207207640228fed10f60b2203bc1d9003e40f48208f510a5a01847098ffb009a087480e87290dc2121c0e0401f80c23d440ec904120720f6c80e846900ee21ec00f80cf278d007e030903903b241041ed8077047a0c74126901d08d221ec10980431ea2079c185867704f20e3400f8237019908f680e846904ae3d42109c3db203a01847a88111087e012412b4077a072076482083db203a11a4128855104d6084c1ed843f2c1614c42c785190c3e0f548c0890500ee19dc11e426b87b640747a8904100c2010c5f282579ff6387c9ee4251a0820f6c80e84691ea20184067825100862f949ee8ffa84a3018406783db203a3d44b0593df04f2386c48d423da072410430780611c2640740178469201a3fec17c82ae831f0f6c0c741d98c9a076476a864900c23d4470f8ffb207a013480e8047079608f481441d980c2384c7a8802d0c9a387c7fd813d02e207641ed903d07821cb437a93cf038108f60308e13005a4f2416f82e325ea3fb2111c64d0c92027a0d4c13d125a19347fd410787b640f2030c0610c7e3d441ee901d020e020c9e3410787ba407408380611daa11d40c5c64d2081041e1ee83e5013f013480e40618fce0f7480e83e500c24104326804c80c300fc1e9902907ca173c81e83dd203a0e7c02a8235009a44241258be500921b743988fad1fda40fc1df82230c2210040c5404d809a0ebc12b803f1ff6018404f800d037609140af85bf04d6030439d409f80c2))))) (q (q (q (ReplayFast.packedGroup 6 0x18f40258109107503760ba80f70032065c06e86d50c7a04240a8417581ee2b0c19e8bd902b2283411d40f794b630dc04789f703f2305c0ba8bd9001a305c61d874b01ee1f04567814881ef305c07b8192831f12ec897408f8336305c52d808f17b230dc0bad23d031d023e0478c170336003406ecc3b114e30da047cc170336081401280f7011e0524900817501ba30a20cdc19b182e296c197833317b211f4040419b982e2b0c6548c36832f05645068ecc8327229c0c7c00d1875061e06b80d900da1234614418393ee08d413c82df083a305c61d81ff03060f0c3668bff07360dac3b0906b1ece086429187290dc215842a18541037d060e4fb806d01ae07fc19580f71586107461d83830fc61d841e18bff0cbe06040db417594b60cbc5ec81fb065600640b2800d17fe30ec1b3825d10821d848cb8759055621cc1a6416183fe197c33081b70ec1053e00c832b06660204a189307291e099c41f40f7982e006452d83330102016c13d408f81ee023a0a6d4c50729011e08e8046824b005c14c412386da19a4242410f8b4a1f4a084c6650cc620fc4a540ed8b420892075c5a305a60982072c32f2555030e21d8000817f135c16c8e1481770274873888680b7005c02d409da17e25a41054081813a2c9c0408b0314362ccc04d87c10ed64d1c58c4081813a2c9c040814916663ebc58c4081964e02745998081241a2c62057c0c301762d7a040c08114ea02745938b1906d62c340a6886f059a2bcc597884d0956096c05789b701ae027450d8b271666026c65287b50656465c0d2871e8103286c593809d163202fc586814f0306020205fc09d14362c9c58c8181029d027658c8b37001a29d450d80bf16060dec04e40bf96322cdc0068a7514362c9c0578b3323d605d4586832b29b502e625f818e815f2c64047cb2716661b4c0578a7523b21ee43da87a50f4e023c59540af801a2cdc7d780eb15c5023e24088f923d6023c5818b0d010321bc597407999f61d9c3e387630e8e1da43c5870106fe02a49c386d10b4e1e4cb0d9299052a16ec2f685c701a61f440b787810825012e28b85010a12249c479400b80160054116404987be0002023c0170091006e44f8bd6802f004c0258f7b0096004c0408017079a1f9c74a86950d1e006400d884309ca011a00dc04b002618d474a4017802e012c00d87e700260f9c03c80191d2a1a5434785af10a6211203cc04b00263dea025c0810fce004c02583d7021214e4a988207003609649ea8079289e0ed4980880b12620c5c005810f04660d840ea82968097020405780bf00361f9c12c80b9002604246f193d504f203cc2ce85671296081ca5b823308ba012c00a941b2826501c07287a9030d039619f8bd5068637a205fc7e7010202fc1e680af00260424b008046817f006c3f380810172004c08493d507ce238c1e440b9821202e4092801b0fce004ca8395f707cd02e604080af02121f9c00d8259002658041e38081024a006c07687e701ca167475683a3296a1bec05f80b90ffe0c8449182d7032e24c44bd40ed824a006c3f38079002603b4afb8e6307cd0426040801b1bbd02be00d8081002616fc0c981088103048c00d80790c9a02040b0819b18b20caca748ce902b2127c2ee836d1d9e521c6258ca5072a02bc3b487190b062b0410f81471415066e0408013116a396c00c816102461f9c326833b0656006c34986690cce1fd429c819b06da11640ca8e211a663e9a0cdc123003631620b0c00d02470204720401b8036004c328801b010301e421985d88037066c00d80810326048c0b0800d06da19a467441618026006c40291810102064c98083df1281048e009801b0102064c34787dd08990206720801b8032006c287816080370204009801a810302040c985af0032004ca5d854f0de102063f383df00f220140ed91bb017202fc0c985af0bc6006413c819b01024c041f981590aa6048c381883e824740446f68d990245066e0cd82d10a6215bc780419b8a62004c00c85b91bc605862c68132829305840cf8b7b097a05220b0cb6b010a00345bf816109762dea0b0c08502c200345bf8019065628ac1998ae3065e2d3c0b28b5d06d647845bd41658e3e0b34a57822b222a19c4222416196f6329425a8b7482932dac0a491e082b71ae435d88ca82a31a7c0d886a082932dac39e8b4f12d6149ca1181e30ddd04eeb018b752c06168c5bb411b83e602ac08d4135829201b2078c0f1001a0b12097c673295d03c667b80f109862c92078ccf714e50386267808515c2127c56b91e1194a0da414188dd1dce2b5206fc6cb01c24cd2067c20d03a6216a066c1d30419023e15a86ad0461021e34884d080f746fc22e8dfa80c32474a0b404daa5608da002c0050caa0942002c0cf03760014008804d000a193400c80b7067606ec0d780cf12ce19540da8043027a0cac03081e1026a058402e86830df6287459b81cb16350136082815e800b033c326896700862f940dd832b0022001419e815b009a0f3443d812e809b06bc0dd80cf0c9a19544b3807b01760014021833d272606d4477808702b608d4008853d0c3a09e43298be50032037ca398ea512da066c2ac83fb037a01346278165011e0cfc74f824d0199037e98c844302bd021e008827904960f9c06f8aaf00be1a0c1874005835e06d435e864d0caa) (ReplayFast.packedGroup 6 0x5fc6258479030e100477840e380ba05646258ece817f003401740bd805e0034009804b016e07f455c84b909d21edc8c8921e816f004c0a481fd005e01749f987b90f6a1edc3d091970f1a464405b8b3d0b9a448c2ad80bd01c60cec56b86fb0442489405f40e3801a06ca05ec55b167a22f4195800d0662377c04286250c7618d40a18b63097211e43148b530cd2315c4088b6112024af496085691d3902de02e87e7016e0cac46e8227056102de009814903fa4fcc3da87a7005e1b543678017087a02dc62b82c70cce19a408084a8816f22f435f85db0bbe042c24f8b650aea055203bc48503220dd2017c01700ba004c073802f02ba400c02e8013005e05743ef80e700ee02dc5e58be917d629141998b05045202f42a48b8a817b005c3f380e3260e452407987d2816f01dc02e8013005e057407380170fce02dc07180bd070222046ac8a4117ce4c1c0059149021e03ce474810c817b00bc02e801302ba01dc05b80170fce2f1c5e48a3d02a612ec1028e01021e06ec82540b780ba1f7c00980f3016e2f1c5e48b830976173442a40b787022204097407780ba00bc3ef801302922d345a888dd226e17142e69171167100be0738017005e01dc05b85a9200502de03b802f01ce005c00980b70ff2400a05bc077005e004c05b93f9188d02de017807701ce005c68a4077805e004c03b8cf1017a0cbc1bc8373143a298453191e1039204c405b40bd99e2004c3fc8c211636308c52b81fd2aaa004c61185c50b9a45c45d1407780ba004c03b832f017a356460f81050b8a17348b88b9e820b01dc1978013017a307c364802f070e16a42f787d90f8a1a3460a40bd80ee00bc1c385a9097607f44c480bc80ef00bc1c385a9002601dc5298a55020a1abc6af410594a612ec2d48fc480ef00bc1c385a900ba004c36688811ab2297c03b87710fb21f143468a5880ef17142e69171146900be0098149020a01dc0178625022e060c5118a2908960df48f04183865e2da464a81fd02eb35743579136822f2db41978a2c80ef004c0a483730b4601da017c05d020a237411a801707ae1f9c0798581079a1494017410581ce005c082900281cf017419580e70756193421e80490026039c0a4832b0fce0cec08b86fb06320bb208bc1750305039e00980e7022e005c02e83d70fce03cc3268655067641440cb8b5b16020c640d340e79a86004c3fc81530326039c00b83d70fce361c01085972c65064e23380172095054e00987f9002e01742429014826317148b84105802605242d18faa82030f5c24f809c81cb169c672405d87be017205fc43d16c102f6009804b124a009205bc2030e2212ec51c405d83261f9c02e880d05b2135c1e68279155d017605f819b033a054c05b8105087a081410783d700ba285c05e405d80ba23dc4a3919b013902f60cd80bf02a602f40828205041e20bc69a8131062a040432680e482a71f9c0a940bf83260b7c3f380f3079a02fc16c84d703ea41220cec1931c81066e0c983d70fce004c07986fb04a6066c2df81968337004c4094197a09e38647d882132049064e00b800d11cd00be8278e19205a00bc812418795961e145cb41839636284c58b8b1115ae03c40fe85cb10a905d657280f1194a28640ba8b1e80e3412470a902b277a3d52017c02f00e105d60fd873882cf0674b134161801a0562075c08b01d5056e04593030509054602d88c6829f035c42d412f978e25743888b8682132adc0a18bc682074f3422e831281ef334456940e583760c42054c5a3097648ba047d2f9028a051c54f407982063b3201bc0371d6d006e02589f500362ff456088a900f202ac60a89f5249e2f5c3b48719030207fc0d1814314b101e660a804b00362ff44fa8ac1249e1da438c8079051a30e203ccc150096006c5fe89f51582493c3b48719030222a436a863d26fa127caed8208803727d460a804b00360b7c0478ac1015230e4334895300b601e2054cac113ea3054948804a811f006c52c89f5182a012c0068c3901520e045b9808f03ce0f0c592408f8ec2465c04782cd109902a600d800d187227d460a81ff009649243b187c508ee04bc618408f84b6098c8d7806c80372f5c02589f5182a1b4452c832f0d161d848cb801b00da46bc12d81df011e2b040ac8788811f012c4fa8c150da229645eb832f0d161d848cb801b00da46bc12d87670f8e4b4443f8c3880372f5c60a808f06f20dec00d8b7326622b02047c04b182a27d452c8bd7065e023c2e88c26811f296460a8bd7065e30bc0b3804b0da227d434587630e8e03bc2f088fb164a4d04113833b011e0c8c1ab81ea811f098c5b9826d04b6012c36a815b187216941478215164a089c19d8e271d1101e603c8b72809703dc5618c37097a305c61b804b0102023c5ec832d1949023e61b80f71586023c25e8c1723c22184652838316ea0cac4798c3a809703dc561808f13ee012c0a480a9186e305c1bf86d322961d943b4870f0e32042419e8a5b01ca2f62084c14f01ee065c0a78109187603dc561808f13ee012c0a480a9186e305c2538c330cce1b5431e8150829f305c0848c3b029e123c5ec414f865e296a084cc3701ee2b0c04789f7009602e40a440dd897a140a025cc1701ba0cac07b8ac3011e27dc00c8a5b065e061c5ec814f0786060c5ff857106d206040b08c3b0daa)) (q (ReplayFast.packedGroup 6 0x2140f98a2714521b3c3c28001159628941e68a1f221e0fa40dc8dfe804b009426b864d07be036c0bd8fb701f9009632383cd07be00c401280370c8607bc45d40378c6a06da012c04f07be0f341f083d70c9a191c0ac8031004a00dc35186670329013e1ef864d00e500de027803700e7004c02d8292809f075c0d8808f189604d427486d30f765544ac5803d0b860bdc0d0812b0f5900de7668f0d1e0637847928f27009e151429082490aca1f340e3840f0dba164c72787cb192100960ac864301ce186445d80252bd2034485d81c680630564323864d07ae0f841e683df0a0214dc31d803700e6039c767802502f221b401884591e1a025c792854500f1039e0d8808f189604d494f87bb2aa2562c2e182f70f5a05c435b407383ae0f5c1f083cd07be041c0478073045e0164073841080e7312c0d88a0d27e6554438987bb090a01cc17b85c301421adc0b880fa820f009408380e71d9d041e13c826307da00c47868de11e4a57d475e4079a38201e411c81ce817f0e4c06b814a812f025c05f8f6b05ee3dda05fc30105f641a204bcebd020e3b3201bc097031200da017c02f017d081e017842c81ef00bc07b4165805e36f200dc02f0035006600c8164826700640994137803204da102c02f056d070e01781c283ff00bca9140278032009a0fec01904f500f6017803c80a300bc02841f5805e223a0f8c02f0c2d01fe017807e83df00bc2a541eb805e11220f1c02f12e90786017896e83bf00bc61241db805e23ca0ebc02f04e10736017835c839700bc28a41c9805e0d7a0e2c02f075907060178992837f00bc4ce41bd805e32d20ddc02f228d06de00c8884836700bc7c541b1805e24ca0d7c02f12c5069e017893a834b00bc1d841a3805e4ffa0cec02f1335066e01793e8819700bc0654197805e263a0c9c02f13990646017881e830f00bc40d4183805e27620bfc02f13c505ae01789da82d300bc4e24167805e26f20b0c02f138d057601789c082ab00bc4df4153805e27920a1c02f132d04f601789ba826300bc4e5412f805e275a093c02f139d049601789d2824700bc4c84119805e267a08bc02f13d1045601789ec821f00bc4f0410d805e2662085c02f1371042601789a2820b00bc4d04101805e275207ec02f088503ce01789fc81d300bc4f740e7890a048c35140e39fee3d2c1218e1081a754845d040d180263a52062c013259d030602482508047004cacc8022817f3e2c04e40bd8b4e458202ec0432b9d005e009801700b902ee0098017039902de1f283e1011b004c30140878026499a033c00d1795014e00985be80770494009c0c3022204740008013008e17f412c401380b6011c00085f704fe004c49b81c0802700042fe804719ce016c2fb827f0442004c01d8ae115b2269c078820101b213a43da87bb232e170c912812115a2028403395b5048a322201dc001011a0b7c2fe804719ce17dc13f8221010e004c2f2803b022a26d44d784b500a613a43da87c1232e1dac91289a9016e56d401a8eed29e2250c3d940b7802607144dc83991359014e10189ac8077000404682df0bfa011c673801300762c7c05680d900a603f4a2581ff1425014e05680f10bfa021c2ce86fd0f0e106420a83e900a63bb44188e748077023416f80010bfa011c673805b0bee09fc009859d040202dc44d889901e202b4274849d0f6a1edc3dd87470f0e170c20c8121007603440e881d301a6035415e825b0522225c9e3872706260c5c36d82c3027a031409384691cf102de2fe804719ce02da046c0010bfa011c673805b0026023446c8ad313562bec58080b781e202b4100944109d1023602380010bfe17dc13f88bb126e4fd2043c3cd0001007e00f82e11d9a0c041758f5c80bb016c0e6402f802e0002012c1d51d9d005e017801707ae008421e8017004a3b8c017c05d004a030401784d7002e0f5c21e80ba80bb0094060805d005e005c1eb829b06b2166c0ea808c805f02dc32680b7010e009400b87e7002652a4412802f05363ecc1934087804a085c05b86350c761b5400b83d703d60a6c33286670cd2021c0b392a727821fa205bc017001a2352017c16b02d1009601280bf016e00bc00b805d001a1a9424f80bd23c203a46ac40bd82462542012c0bf005e005c02e83d701c602f4012800d2c3a023c2678f290231009607180b700ba004c2f88b7317ae012c073802481c7562c05b40bf816e00bc02e8013001a53a405f80e3194a115c25e804b004a021454e80e78b4e173421b40e3805e003402e815901c602da05fc02f001a01740ac80b7017e038e04780e31d9d02fe017800d016e02fc39e832f23c21c3425a8a08817f00bc006805d02b202dc00b83d70fce004c05f8aa1010a28142d387d2817f003400c832b02b21b5438684bd06da048c05f86a30bba07ac0bf91bd294e07c2071c73d0b6502fe51088611409023e04781ee816f02dc529805d017e04240098c1f16d2005c2d38edd016e2da40098c1f0b4e02fc3cf805d002e500c73b40bd80ba058401740b7816e288c0098a55017e281caa485cb087a293a05bc0b700ba02fc54d8b4500262f24aa485cb087a2efa05bc02f001a00bc36a805d002e02dc24f815918961a8c0918ece816f02f405b81fd005e005c02e91a90f721ed43d0878d01c6048c1c2801912a2315c5598625104a) (ReplayFast.packedGroup 6 0x27404a81c500c60aec0da829b006e3b9403084270c4225f200bc03103c6005cab0803b038900c600d8edf004100b6023802d07ba3b7c02380b0805b011c0588021805a00841818e67023a00b4010800306061022016c031005a047404f402d8c9a047400080030092339c69887270dba000c207802d1c2100c61458033000614a46e68049105239d410d800107ae39a42f383cd1cd5008600083d7000600840189021006a101480d4035804200c48108035110e02c402181b301c6018c12780f0806b057c018c0211c22000c0188e6922ba1c9c36e8001005b004c1e680fd2032106c1ef8082804300b40108031825206949794021805a00c42348003081e00841398e708063004c001804b0b4e0c2a016c88700061894021802d08de017c2009031012a02c40288826805b000c205830b05124042001c00320a2005470c804900aa1934011d46b0001000e00a8e1900fe005470c8055046a0f4c8168f59000641141ee90251d3a11a426c4003802a38640018055046a0f4c8168f59007e4e4c16f8d53010d005608e80131eb200b4024806516b6413c00a8e77087e0f3407e902d0836503c37b877f015a571200ac04900ca2d6c00180b103c60964078904a800b0014021827926b2442a001c11d204a000c76e80311c3201040118f5911da193482840039dba00c470c900302e23d6417d8049209e16b41e08075006a3534001902d033e0f2c0188e19204a00540cd807080630f9476e83dd07c2409401c8f590062389421f90c502be11ac04a806b0b624112018cf59209e015411a8edd0eee1cbc01887b2810f0f74812407f87ca413a00ac0130e4e1b7421f83cd002a03f2011c72d0dea019413c80231cee10fc2b180ad079a2d6c3ae902c804740940d1802300e31cb43ba8edd0f92564c23593e12089010676e8f59004605bc018c3012029008e024904e802b106ca07902c802700540608013004600c445c4023811a0f5c00a80c1015500560618015067200540248096802b012406286090182004c00a829d010e23746a04015802a02dc6734015809201c400a800d010e004c30480c1053a0cac06283e90bca2fd42e285d70082034437d822303d62b4456c8ad704d207340a6841e802b021c009860901820a7406283e90bca1b642c983f9002a026491480d10092008c0f58ad900fe2b5c39e80c681a3288459c8b4702ce03dc0fc80fe818b031400980c117e10316061860881733d647a4867f1eb502460f081af02aa0dac0ae4063812a01440e28063084e04e2043c091010d02c60028043040d02ae0098020814f0094242406b85360592033c12d1c3a015202cc067153605ac055806b00b22f2406c8bc70d9e037203cc33b28a501ae5df805917922f1c0e4806b1706173489b80b880d701e454d8067947a029c033816b168a02b402c8bc90b4e07245e3867710d602c425d913701c21edc037806b229a03942e4874727760dd40d58290814f07245e3801b00b22f240b582790172168c25d9137245e17240538235094a3d62053c1c9178e12ec02c8bc90b4605d40b5922f0a3e21ac3dd85c30f721e9438791370b92171c3598a3d0d9e241c4858af900de44c4b3c80a5014e074c06a8bc302e650e423f40b9804a2f2a03cc025178e01645e4816b179602e45a2811b01cd016606d8001018a2f1c0b58a3d03f2106c36c857b01a22f2c3a587b50f1a091403c8dd107d203bc02c80130676363a077c16b147a07e45e380d117961d2c3dd85c301b24bac57c40d1801a03160128a9b178e05ac5e580c50bae17545df932524f21a9c3da8bb507d21e9c26b92530e6d03165e38bcb0d9628f40b580c515f201bc06840e7a60a2ed2070cbc9178a05ac5e38265170603849139417086a03bc2f081de81c305ac5e28bc9177e0d143c687b50d822f1a068c16b153603e4068816b01b2036a068ca9b29d22f2406884bd235103463dd85c30b7605aa051c4bf24361edc3e291910f6a1d643e086cb07224e041a781812c42197c1a880a30d1218440b180bf01a206b206dc0c3177d034606a815a804b003401286d500362162012c63d001a009400040bb865e3292059d2eb010101ee8e2807a81631b2c0c740198676006204bc0131985023e00281fe80f3004c903407383ba0762038c0132b31013e8f4818c806f4f440e14035848e201a018c04907ae023200dc05b00a600c4006805b019600dc00d8035009e12e40598e72809f016c06581f12ac500d600d8037001a016c06580130062011c2ce804f009607c408c86cf23d2000403683d707be0f841e682051cd239d46e68e6b0a3600d46738958809f004c023859d096a3ffc73981b90162042448b80012aba172c1f083cd1c2a40ac12486f6803700dc006805b0196004c00d8ac1020a06e4739800107ae39a495a846f0f5639e200dc00d00b6032c01b8031016639cc00984c3003500de02d8013116a011c29d86930266377a018c00d00b6004c023859d02920214018816102d207dc25c800115960f7c1f083cd027a08141438ce701c201c2018c05b001a011c00080bb006207d41f083df1cca373473a8249149a2b82018c001079a003402d808503e6004c0a4859d2b4a1e1456587b70f0e00c45b7806d221e07c41f484bd082900c602d801302920034042859d0d9e00c40a284b903721fec0e885028063))) (q (q (ReplayFast.packedGroup 6 0x2745078041149e56943db87870976168c01d40598066012c074806f14ad002606b80d0800f014c0258007001200a604e803f01d22e8c7cb95a4801300cc00d80150012168c04640098066006c003801500a6012c0378041013a0804277918701a1001e00380330096015c03781e4800f00cc01480530096001400481d702ba03a465e81530cbe02340c38191033e520c2d184bb226e055c3da955d1d06171c2e483710eb2157408b86270e461c8437c8755016a001c044808b09f20d4a004c2a500520274100806f00d203d427787b50f761d643e38a570082211c4258a23197a291c1c8865f0b4644dc05285ed1d06171c2e4855d14a2189c39087430012097c0c281ad023e0d4a019c0530036001402b8033018a00fca4187bb0b8623fc07d403380a6015cad287bb0b8603ec050801b098e00ca02bc0e9009e0232029c0251842013c03a4033800a00cc001404383021b2425f84ed0085012e01a8025163500d600d80b3010100be1898f6f0015007e188801f0015007600e80250245007600d80b30131002e012800b006a006c00185a302fd002e00e802f0402002c01a806d0b9a009489b8bda8087012c09f8512803b00d402c801d005e010c389401d804a016400e802f2b1600bc02c84bb01e20ccc522401d80360074017803500b2338c90d87c10ed6014c012923700b200d45f081e705a9014e017805900863292027c01b0165012e90d87b72322080405181411fc100760028b49001700d4002802f00a6002c0b3921b0f821dac00e805911ba181200ec059005e014c01a80050016059c90d87c10ed61eec2e1804f1672012c0428ce30c0a0cac0128077044e475c0ee81e9056201944ad894c8017013c0058131004a05fc029802f006a016410191a90f6e1f1400d829b04c6060c1b5953c801700740128053005e00d402c820323521f043b5804f19c618140058b8b06d62e0451781e715ce006c195800f0452009c151400b80a600bc01a8059040646a43e0876b0c0a0cac47e8053005e00d402c820323521f043b5860519c60074012801b00162f8419982d480170cac131800f0016009c150401d809601640178053021a338c0278a8f00360072029c4b5005d013e01784b5006a012c002802f00b2080c65291e1009a00bc02c8203006a1734012913702fd01368d487b5232e1f042e690ff1e6a1b3c3e7814f230e46bc30980eb068e02fc0b683350eae33d2025c02f0972012c01781f7006a46a40cf800500b2478476d8025037e247c0f6880080970164025803502624a440128b8a8097016401784b9033e006c025804d004a05fa026c059005e07dc01a84b923521f043b587e28097338c053801da46e0072021c32b11f900d602c8083005e1b4c043820100fe13bc63987b90f6a1eec3e080810f4a465c2e1958b0ed61b4c043832b00ae02543d6914b00ca00942c08061009a012c0438057012a035c12a82210c260aac359825b04624b2c01a402f804a006c0178002807b2934000403b90ca105200ec02503a9001613c803b00a6000c2d4828b2216024c13c816500920074002803b00f2193465f87a904b200e450e401d807a001414580110332442c00182790086007403e82890e0a3d2a00ec0730c32024c00e84ff00f609d2021c19900061b1c1448674800b0a2c8858093000609e4021809100f2001402e8cbf0d06013c0d3805e809f00ec01c804e8123010c001803b0122459405b4043a2160a2c13c8043034e027a021c28b008600140819392813f000c01d8279018e06640018ea30512485a048c011051501e613c828b0376442a00ec0730c324f84373807b003a08441dc404f94ba1694025403d8006169c025403b8036003413c80cb051500e6048801b001a00e401d8c210da20ccc1978b3517d2160400c9431181207f45d88b7d2b5a466498b4039865602440068039007a01641988b1b007e0004ad287b5232e0f842c0803f29260ac49888ba2807b0034195803f013a07e400d8003007a2c6cad29187174602bc04f8032807b003401f801b000607f405e403986660cbc195809100721b4c00d8003001a013c48f8b050b02169c5a88079007a2e2a027c0910da6006c001804f0b4e0352027c01b001a07f445680af15ea00f6027803c815f002c05782a2807b0a9401e811d01421b8a06ac09103f21b4c27787bb0b861ed48cb95510036000c0068ae50b020064a18821d01ae50dc3d680ed02f900e600d800d0102018400c803903fa21a40624091801a03a4079958b001a03cc00d80e92aa20ccc197810b02fe07f400c809081a70cf40694045828e0cbc02240d3849e08fc3f083168167168c0014013802602ca068c01301a5012e009804a8103004c04040c7802604ea026c0130099031600981488187004c13e40578026015a060c013102502de00996028163004c29f40ad8026072a055c013109d027e00987f8813b004c2f940998026065a04bc013174102560098b88811f004c51b408d80260452043c013021d020e0098a4280ff004c5ef40758026307a038c013183501ae009810080c7004c5c9406180262faa02ac013175d01460098a948083004c52a403f8026308a01dc013188d00e60098c0a806f004c5d9403580262f8a019c013231500c616f808f088100be0098be90b462f9a00bc0310086078c00b802f02be) (ReplayFast.packedGroup 5 0x7ec012808105be03c400a80b1166a0ecc0d440158176001a007c0250036030c001400d803a00a433b8021001a005401683c3003228c40058019002e028433b8021001a00541658a91067608a4007802680430014010402d803600641518016805300640128ba2803b2e7c00cc06d003200740128029001600b451a8045175900b600c95510e260df41978a3880530094002800d002a00a45d883c3004100a6006801500da006400e83c300520dac33087630f8a245200ec025000a003400a812f024a008400e806d01361f043b593470786002a00cc019004a00da00cc02d00a2023c33b8005001a005402a802100da026c3e0876b268e0064005402d870601ac06f8054804300a4010812f006e2e8c0c58a97147200e4389402180520084016806b24f20142016d4e9005200b401788e111ca2a441bb8043146100be32f802e805b53a4014865f033a055a010c0290cbe00b40358127004200be1b58156805b00b404e80290066025c036836b0cbe12dc100801b001a00543a5876d0f6e0cac3e2879d0d12002c31280d3062e00bca9b806680670804014865f005a006c006801500da12dc90d87b50f6e1e9c3e2803500660cf40688d5d0c4a0c5c01d803f03c60a8a01fc1370206321a01dc06d00522e74af98b9a806b0dac67140338052197c00590530f3900b610e8b411102005a014c029004a2e52014c0631722064c10088df11b6003425d85a3226e02a40ba85c70b92147c03686270e4900861018126802f001459e400d846a001c00a800d002e0ccc0474017801a0154ac58006801b006c00185a3004a001c0068015002e0ccc51c40178e262ec2006c007000a0054035813d00b6000c2d1812f001a04940a18ca910a20cac0ed800a802b2bc4003803515ea003453380f123c232941b4837b06562ba4a6d800a80030444000801507ae005a00ac0490042339c12c801501e23d52010c015008e00b40018f5500020f5c2058f4a802b006c001811100020f5c09480211ed9004e0568002801303040014007804a015c029809d001253a400384b109d61eec2e1804b002a2aec60c8a5700de033c06680128013002400a80e880130024003805300960014ad287b50f761e343d385c3002a2db40148c1d08420d146078865040202749318bf7217a295c32c967903a2122200ac04f0013001c029809d007e01c4055800907d2014c046804b002a44c4020401580360284064400980a60234100936f0f76170c3da87a724aa07440098040800f00cc00d8059000e02342d18014800f001c0198053013a006c100803b002a13bc3dd85c30012048201dc033009601bc0298059000e)) (q (ReplayFast.packedGroup 3 0x379a00ac0091eb5004e0048e52801f0cf400340098002003c004801e801f004c0048001001e002c326831480270034003400f80920024088800f106a091c015400d807a0cdc006400f80120124725400d801600040bb80098092003c004800c801f003418c81110225002618c8008801b00f408880070092339a004c6fb000f005c00d800f000e07ec040802501e246a43da919723c200240098b0f03820a6c12d8263235e0032009c005001e001c0fd8017033e03c400c91e1002a0204009804d001a0cac005801b015d004e012801b0025006604080f123521f043b59565000d005e00d80250162000a00ac00f000e) (q (ReplayFast.packedGroup 2 0x1934018801b00b6003c0014001800200243d4801f000e009401081508013004402d800b004e21f400c864d0011004600884c680271ea40118006801f103c0094009802a0024319400b801e002a004c0090171009e4ee800a804b537c0054021859e002a00ec0091ead006e0048f4a8033002475840178012) (ReplayFast.packedGroup 1 0x92044400b801d001a00140038249000201bc001400180022c72001c1bd0003012400980110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30372 : (runProg 6 (evenMask 217) (s30372,get4 s30372 0) p30372).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1.H4 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3918 := (m.poolC true [25] [16, 32] 0 1 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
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
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h38 h40 h76 h82 h88 h91 h94 h96 h100 h102 h108 h112 h124
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u27 := (R u91 Z1341 91)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u124 (R u108 (R u100 Z2276 100) 108) 124)
  have u106 := (R u124 (R u108 (R u100 Z2282 100) 108) 124)
  have u49 := Z2507
  have u113 := Z2508
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u91 (R u79 Z1598 79) 91) 127)
  have u123 := (R u127 (R u124 (R u91 Z3051 91) 124) 127)
  have good : Claims4 f s30372 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z3930 u96 96),(R (R Z7509 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u15 Z767 15),(R Z4905 u76 76),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u38 Z1930 38),(R Z5692 u106 106),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R Z2907 u88 88),Z6775,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u100 Z180 100),Z4186,(R Z7667 u40 40),(R u100 Z180 100)⟩,⟨Z1084,Z5080,Z1084,Z1084⟩,⟨(R Z2214 u44 44),Z6063,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3196,Z6974,Z3196,Z3196⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z4368,Z7841,(R (R Z379 u24 24) u40 40)⟩,⟨Z1305,(R Z5231 u112 112),Z1305,Z1305⟩,⟨(R u113 Z2527 113),Z6319,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3397,Z7131,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z621 15),(R Z4720 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1515,Z5419,Z1515,Z1515⟩,⟨(R u124 (R u100 Z2693 100) 124),Z6564,(R u124 (R u100 Z2693 100) 124),(R u124 (R u100 Z2693 100) 124)⟩,⟨Z3661,(R Z7253 u82 82),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4008 u96 96),(R (R Z7527 u24 24) u88 88),(R u65 Z30 65)⟩,⟨Z917,(R Z4938 u76 76),Z917,Z917⟩,⟨(R Z2002 u40 40),(R (R Z5749 u96 96) u112 112),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2958 113),Z6826,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,(R Z4232 u107 107),(R Z7708 u94 94),Z247⟩,⟨(R (R Z1127 u82 82) u94 94),Z5112,(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2349,Z6132,Z2349,Z2349⟩,⟨(R Z3226 u94 94),Z7015,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u1 Z421 1),Z4420,(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R (R u91 Z1388 91) u95 95),Z5291,(R (R u91 Z1388 91) u95 95),(R (R u91 Z1388 91) u95 95)⟩,⟨(R u49 Z2544 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,Z7160,Z3464,Z3464⟩⟩,⟨⟨Z688,(R Z4764 u112 112),Z688,Z688⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5461 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u38 Z2765 38),Z6615,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3710,(R Z7291 u82 82),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4064 u76 76),(R (R (R Z7551 u24 24) u40 40) u88 88),(R u65 Z65 65)⟩,⟨Z980,(R (R Z4975 u76 76) u112 112),Z980,Z980⟩,⟨(R u100 Z2075 100),(R (R Z5859 u107 107) u112 112),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3009,Z6878,Z3009,Z3009⟩⟩,⟨⟨Z287,Z4282,(R Z7748 u40 40),Z287⟩,⟨(R Z1181 u95 95),(R (R Z5174 u106 106) u112 112),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R u38 Z2365 38),(R Z6187 u82 82),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3255 127),Z7058,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z470,(R (R Z4532 u96 96) u107 107),Z470,Z470⟩,⟨Z1452,Z5326,Z1452,Z1452⟩,⟨(R u49 Z2595 49),Z6444,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3524,(R (R Z7195 u40 40) u82 82),Z3524,Z3524⟩⟩,⟨⟨(R Z720 u94 94),(R Z4788 u96 96),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R Z1789 u36 36),(R (R Z5535 u96 96) u106 106),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R Z2804 u102 102),Z6695,(R Z2804 u102 102),(R Z2804 u102 102)⟩,⟨Z3764,(R Z7380 u40 40),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4120 u76 76),Z7611,(R u65 Z130 65)⟩,⟨Z1048,(R (R Z5053 u76 76) u112 112),Z1048,Z1048⟩,⟨(R Z2135 u107 107),Z5991,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨(R u63 Z3140 63),(R (R Z6932 u24 24) u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4325 u96 96),Z7793,(R u79 Z331 79)⟩,⟨Z1289,(R Z5204 u112 112),Z1289,Z1289⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6232 u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3320,(R Z7096 u94 94),Z3320,Z3320⟩⟩,⟨⟨Z512,(R Z4656 u106 106),Z512,Z512⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5365 u96 96),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨(R Z2669 u60 60),(R Z6503 u94 94),(R Z2669 u60 60),(R Z2669 u60 60)⟩,⟨Z3614,(R Z7217 u82 82),Z3614,Z3614⟩⟩,⟨⟨(R u79 Z746 79),Z4823,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u108 (R u100 Z1862 100) 108),(R Z5577 u112 112),(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R u127 Z2852 127),Z6744,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3832,(R Z7468 u40 40),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3982,(R (R (R Z7513 u24 24) u88 88) u94 94),(R u1 Z18 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4914 u76 76) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1934 38),(R Z5704 u112 112),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2911 u88 88),Z6780,(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u1 Z199 1),Z4194,(R Z7672 u40 40),(R u1 Z199 1)⟩,⟨Z1094,(R Z5084 u112 112),Z1094,Z1094⟩,⟨Z2319,(R Z6076 u40 40),Z2319,Z2319⟩,⟨Z3200,(R Z6984 u94 94),Z3200,Z3200⟩⟩,⟨⟨Z392,(R Z4378 u96 96),Z392,Z392⟩,⟨Z1317,(R Z5251 u106 106),Z1317,Z1317⟩,⟨(R u113 Z2531 113),(R (R Z6352 u24 24) u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3418,Z7136,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4740 u76 76) u96 96),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨Z1519,Z5428,Z1519,Z1519⟩,⟨(R u49 Z2719 49),(R Z6575 u40 40),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3675,(R Z7268 u82 82),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4032,(R (R (R Z7532 u24 24) u40 40) u88 88),(R u1 Z36 1)⟩,⟨(R u91 Z951 91),(R (R Z4948 u76 76) u112 112),(R u91 Z951 91),(R u91 Z951 91)⟩,⟨Z2009,(R Z5820 u106 106),Z2009,Z2009⟩,⟨Z2982,Z6840,Z2982,Z2982⟩⟩,⟨⟨Z261,Z4242,(R (R Z7714 u40 40) u94 94),Z261⟩,⟨Z1142,(R Z5131 u106 106),Z1142,Z1142⟩,⟨(R u38 Z2353 38),Z6140,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3234 63),(R Z7021 u40 40),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4484,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R (R u91 Z1393 91) u95 95) u123 123),(R Z5297 u106 106),(R (R (R u91 Z1393 91) u95 95) u123 123),(R (R (R u91 Z1393 91) u95 95) u123 123)⟩,⟨(R u49 Z2548 49),(R (R Z6392 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3489,Z7169,Z3489,Z3489⟩⟩,⟨⟨Z695,Z4769,Z695,Z695⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5491 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u38 Z2773 38),(R Z6632 u40 40),(R u38 Z2773 38),(R u38 Z2773 38)⟩,⟨Z3735,(R (R Z7308 u24 24) u88 88),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4078 u76 76) u96 96),(R (R Z7561 u24 24) u88 88),(R Z87 u82 82)⟩,⟨Z990,(R (R Z4995 u76 76) u106 106),Z990,Z990⟩,⟨Z2086,Z5890,Z2086,Z2086⟩,⟨(R u124 (R u108 Z3111 108) 124),(R (R Z6887 u24 24) u88 88),(R u124 (R u108 Z3111 108) 124),(R u124 (R u108 Z3111 108) 124)⟩⟩,⟨⟨(R Z296 u102 102),Z4294,Z7756,(R Z296 u102 102)⟩,⟨(R Z1259 u27 27),(R Z5183 u112 112),(R Z1259 u27 27),(R Z1259 u27 27)⟩,⟨Z2371,(R Z6196 u82 82),Z2371,Z2371⟩,⟨(R u63 Z3266 63),(R Z7075 u40 40),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z478,(R (R Z4540 u96 96) u112 112),Z478,Z478⟩,⟨Z1464,(R Z5333 u106 106),Z1464,Z1464⟩,⟨(R u49 Z2608 49),Z6456,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3531,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z726 15),Z4798,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1817 u107 107),(R Z5539 u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R u63 Z2811 63),Z6713,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3773,(R (R Z7398 u24 24) u88 88),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z147,Z4128,(R Z7639 u94 94),Z147⟩,⟨Z1057,Z5059,Z1057,Z1057⟩,⟨Z2144,Z6007,Z2144,Z2144⟩,⟨(R u127 Z3154 127),(R (R Z6949 u24 24) u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4338,Z7804,(R u79 Z341 79)⟩,⟨Z1293,Z5210,Z1293,Z1293⟩,⟨(R (R Z2476 u40 40) u44 44),(R Z6252 u94 94),(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3327,(R Z7107 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R Z4674 u107 107),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,⟨Z1503,(R (R Z5369 u96 96) u112 112),Z1503,Z1503⟩,⟨(R (R Z2673 u36 36) u60 60),(R Z6527 u94 94),(R (R Z2673 u36 36) u60 60),(R (R Z2673 u36 36) u60 60)⟩,⟨Z3618,(R (R Z7231 u40 40) u82 82),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4852 u96 96) u106 106),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1871,(R Z5583 u112 112),Z1871,Z1871⟩,⟨(R Z2880 u40 40),(R Z6751 u82 82),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3861,(R (R Z7491 u24 24) u88 88),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3992,(R (R (R Z7518 u24 24) u88 88) u94 94),(R u65 Z22 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4923 u76 76),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1944 38),(R (R (R Z5732 u96 96) u106 106) u107 107),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R u49 Z2921 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4206,(R Z7689 u94 94),(R u65 Z225 65)⟩,⟨(R Z1099 u24 24),(R Z5091 u96 96),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨Z2330,Z6096,Z2330,Z2330⟩,⟨Z3209,Z6993,Z3209,Z3209⟩⟩,⟨⟨(R Z402 u88 88),(R Z4400 u107 107),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R (R Z1335 u82 82) u94 94),(R Z5260 u96 96),(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R u113 Z2535 113),(R (R Z6364 u24 24) u88 88),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3436,Z7146,Z3436,Z3436⟩⟩,⟨⟨(R u79 Z647 79),(R Z4750 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5450 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2733 113),Z6587,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3683,(R (R Z7275 u40 40) u82 82),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4040,(R (R Z7542 u24 24) u88 88),(R u1 Z40 1)⟩,⟨(R u91 Z963 91),(R (R Z4955 u76 76) u96 96),(R u91 Z963 91),(R u91 Z963 91)⟩,⟨Z2024,(R (R Z5843 u106 106) u112 112),Z2024,Z2024⟩,⟨Z2990,Z6847,Z2990,Z2990⟩⟩,⟨⟨(R u38 Z266 38),Z4252,(R Z7727 u94 94),(R u38 Z266 38)⟩,⟨Z1155,(R Z5140 u96 96),Z1155,Z1155⟩,⟨(R u38 Z2357 38),Z6155,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3239 63),(R (R (R Z7039 u24 24) u82 82) u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4498 u112 112),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1408,Z5306,Z1408,Z1408⟩,⟨(R u113 Z2568 113),Z6404,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3498,(R Z7176 u82 82),Z3498,Z3498⟩⟩,⟨⟨Z704,(R Z4777 u106 106),Z704,Z704⟩,⟨(R u38 Z1729 38),(R Z5505 u112 112),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨Z2790,(R Z6648 u40 40),Z2790,Z2790⟩,⟨Z3749,(R (R Z7318 u24 24) u88 88),Z3749,Z3749⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4096 u76 76) u106 106),(R (R Z7566 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R (R Z1018 u82 82) u88 88),(R (R (R Z5005 u76 76) u96 96) u106 106),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2107,Z5959,Z2107,Z2107⟩,⟨(R u124 Z3115 124),Z6899,(R u124 Z3115 124),(R u124 Z3115 124)⟩⟩,⟨⟨Z300,Z4302,Z7765,Z300⟩,⟨(R u91 Z1265 91),Z5193,(R u91 Z1265 91),(R u91 Z1265 91)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R Z6208 u40 40) u82 82),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3273 63),(R (R Z7085 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z491,(R Z4552 u96 96),Z491,Z491⟩,⟨Z1471,Z5339,Z1471,Z1471⟩,⟨(R u113 Z2624 113),(R Z6468 u40 40),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3553,(R (R (R (R Z7208 u24 24) u40 40) u82 82) u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z732 15),(R Z4806 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u108 (R u100 Z1852 100) 108),Z5563,(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u127 Z2834 127),Z6723,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3799,(R (R Z7402 u24 24) u88 88),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4146 u96 96),(R Z7645 u40 40),(R Z164 u36 36)⟩,⟨Z1071,Z5068,Z1071,Z1071⟩,⟨Z2154,Z6023,Z2154,Z2154⟩,⟨(R u127 Z3165 127),(R (R Z6953 u24 24) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z349,(R Z4348 u107 107),(R Z7819 u40 40),Z349⟩,⟨Z1297,(R Z5218 u112 112),Z1297,Z1297⟩,⟨(R u49 Z2509 49),Z6264,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3341,(R Z7111 u40 40),Z3341,Z3341⟩⟩,⟨⟨Z579,(R Z4684 u107 107),Z579,Z579⟩,⟨Z1507,(R Z5393 u112 112),Z1507,Z1507⟩,⟨(R u124 Z2682 124),Z6536,(R u124 Z2682 124),(R u124 Z2682 124)⟩,⟨Z3633,(R (R Z7238 u82 82) u94 94),Z3633,Z3633⟩⟩,⟨⟨(R u15 Z759 15),(R Z4879 u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u38 Z1879 38),(R Z5658 u96 96),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6757 u40 40) u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3874,(R (R Z7498 u24 24) u88 88),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4004,(R (R Z7522 u24 24) u88 88),(R u65 Z26 65)⟩,⟨Z886,(R (R Z4933 u76 76) u112 112),Z886,Z886⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z5737 u96 96) u106 106),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u113 Z2946 113),(R (R Z6804 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4221,(R Z7696 u94 94),(R u65 Z233 65)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),Z5103,(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨Z2344,(R (R Z6115 u24 24) u88 88),Z2344,Z2344⟩,⟨Z3217,Z7000,Z3217,Z3217⟩⟩,⟨⟨Z406,(R Z4408 u112 112),Z406,Z406⟩,⟨(R u91 Z1369 91),(R Z5265 u96 96),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u113 Z2540 113),(R (R Z6372 u24 24) u88 88),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3456,(R Z7152 u40 40),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z658 79),Z4754,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),(R (R Z5457 u96 96) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2744 113),Z6600,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3699,(R Z7287 u82 82),Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4056 u76 76),(R (R (R Z7546 u24 24) u40 40) u88 88),(R u1 Z44 1)⟩,⟨Z973,(R Z4965 u76 76),Z973,Z973⟩,⟨Z2029,(R (R Z5849 u106 106) u112 112),Z2029,Z2029⟩,⟨Z2998,(R Z6866 u40 40),Z2998,Z2998⟩⟩,⟨⟨Z276,Z4266,(R Z7741 u40 40),Z276⟩,⟨(R (R Z1176 u88 88) u95 95),(R Z5145 u96 96),(R (R Z1176 u88 88) u95 95),(R (R Z1176 u88 88) u95 95)⟩,⟨Z2361,(R Z6172 u82 82),Z2361,Z2361⟩,⟨(R u127 Z3248 127),(R (R Z7046 u40 40) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4522 u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u124 (R u91 Z1424 91) 124),Z5313,(R u124 (R u91 Z1424 91) 124),(R u124 (R u91 Z1424 91) 124)⟩,⟨(R u113 Z2573 113),Z6419,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3517,(R Z7185 u82 82),Z3517,Z3517⟩⟩,⟨⟨Z712,Z4783,Z712,Z712⟩,⟨Z1782,(R Z5528 u112 112),Z1782,Z1782⟩,⟨(R Z2800 u102 102),Z6667,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3760,Z7356,Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4106 u76 76) u112 112),(R Z7580 u94 94),(R u65 Z126 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R (R Z5038 u76 76) u106 106) u112 112),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R (R Z2130 u106 106) u107 107),Z5968,(R (R Z2130 u106 106) u107 107),(R (R Z2130 u106 106) u107 107)⟩,⟨Z3124,(R Z6909 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u15 Z309 15),Z4316,(R Z7776 u40 40),(R u15 Z309 15)⟩,⟨(R u91 Z1274 91),Z5200,(R u91 Z1274 91),(R u91 Z1274 91)⟩,⟨Z2401,(R Z6220 u82 82),Z2401,Z2401⟩,⟨(R u127 (R u124 Z3295 124) 127),(R (R Z7091 u24 24) u88 88),(R u127 (R u124 Z3295 124) 127),(R u127 (R u124 Z3295 124) 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4636 u112 112),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1492,Z5358,Z1492,Z1492⟩,⟨(R Z2645 u123 123),Z6488,(R Z2645 u123 123),(R Z2645 u123 123)⟩,⟨Z3589,(R (R (R Z7213 u24 24) u82 82) u88 88),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z741 15),Z4814,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1856 100),(R Z5569 u106 106),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨(R u127 Z2846 127),Z6736,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3827,(R (R Z7408 u24 24) u88 88),Z3827,Z3827⟩⟩⟩,⟨⟨⟨Z173,(R Z4174 u112 112),Z7656,Z173⟩,⟨Z1076,Z5073,Z1076,Z1076⟩,⟨(R Z2162 u44 44),Z6040,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z3184,(R (R Z6958 u24 24) u88 88),Z3184,Z3184⟩⟩,⟨⟨(R Z375 u40 40),(R Z4356 u112 112),(R Z7829 u40 40),(R Z375 u40 40)⟩,⟨Z1301,(R Z5224 u96 96),Z1301,Z1301⟩,⟨(R u49 Z2517 49),Z6288,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3372,(R Z7127 u94 94),Z3372,Z3372⟩⟩,⟨⟨(R Z591 u44 44),Z4708,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1511,(R Z5408 u112 112),Z1511,Z1511⟩,⟨(R u124 Z2688 124),Z6548,(R u124 Z2688 124),(R u124 Z2688 124)⟩,⟨Z3642,(R (R Z7245 u82 82) u94 94),Z3642,Z3642⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z4890 u107 107) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1920 u102 102),(R Z5683 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2891,(R (R Z6765 u24 24) u88 88),Z2891,Z2891⟩,⟨Z3880,(R (R Z7504 u24 24) u88 88),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z3958 u112 112),(R (R Z7510 u24 24) u88 88),(R u1 Z9 1)⟩,⟨(R u15 Z768 15),(R Z4906 u76 76),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1931 38),(R (R Z5694 u107 107) u112 112),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R Z2908 u88 88),Z6776,(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨(R u100 Z183 100),Z4188,(R Z7669 u40 40),(R u100 Z183 100)⟩,⟨Z1085,(R Z5081 u106 106),Z1085,Z1085⟩,⟨Z2295,Z6064,Z2295,Z2295⟩,⟨Z3197,Z6978,Z3197,Z3197⟩⟩,⟨⟨Z380,Z4374,Z7849,Z380⟩,⟨Z1306,Z5232,Z1306,Z1306⟩,⟨(R u113 Z2528 113),(R Z6323 u40 40),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3399,Z7133,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z622 15),(R Z4733 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,(R Z5420 u96 96),Z1516,Z1516⟩,⟨Z2700,Z6568,Z2700,Z2700⟩,⟨Z3666,(R Z7254 u82 82),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4020,(R (R Z7528 u24 24) u88 88),(R u65 Z31 65)⟩,⟨Z940,(R (R Z4941 u76 76) u96 96),Z940,Z940⟩,⟨Z2004,(R Z5751 u96 96),Z2004,Z2004⟩,⟨(R Z2961 u123 123),(R (R Z6832 u40 40) u94 94),(R Z2961 u123 123),(R Z2961 u123 123)⟩⟩,⟨⟨Z249,Z4236,(R Z7710 u94 94),Z249⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),Z5114,(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨(R u38 Z2350 38),Z6135,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R Z3227 u94 94),(R Z7016 u40 40),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4470 u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),(R Z5293 u106 106),(R (R (R u91 Z1389 91) u95 95) u123 123),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨(R u49 Z2545 49),(R (R Z6387 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,Z7162,Z3465,Z3465⟩⟩,⟨⟨Z692,Z4765,Z692,Z692⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5463 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u38 Z2767 38),Z6623,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3716,(R Z7292 u82 82),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4068 u76 76),(R (R Z7553 u24 24) u88 88),(R u65 Z66 65)⟩,⟨Z984,(R Z4976 u76 76),Z984,Z984⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5863 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R Z3016 u106 106),Z6879,(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z290,(R Z4286 u106 106),(R Z7750 u40 40),Z290⟩,⟨Z1235,(R Z5175 u106 106),Z1235,Z1235⟩,⟨(R u38 Z2366 38),(R Z6188 u82 82),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3260 127),Z7062,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z471,(R Z4534 u96 96),Z471,Z471⟩,⟨Z1453,Z5328,Z1453,Z1453⟩,⟨(R u49 Z2596 49),Z6448,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3525,(R Z7198 u82 82),Z3525,Z3525⟩⟩,⟨⟨(R Z721 u94 94),Z4791,(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1791,(R (R Z5536 u96 96) u107 107),Z1791,Z1791⟩,⟨(R Z2805 u102 102),Z6700,(R Z2805 u102 102),(R Z2805 u102 102)⟩,⟨Z3765,Z7387,Z3765,Z3765⟩⟩⟩,⟨⟨⟨Z139,Z4122,Z7622,Z139⟩,⟨Z1051,(R Z5055 u76 76),Z1051,Z1051⟩,⟨Z2141,Z5992,Z2141,Z2141⟩,⟨(R u127 Z3151 127),Z6942,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4326 u96 96),(R Z7797 u40 40),(R u79 Z334 79)⟩,⟨Z1290,Z5205,Z1290,Z1290⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6240 u24 24) u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3323,Z7097,Z3323,Z3323⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4658 u106 106) u112 112),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1499 u95 95),(R (R Z5366 u96 96) u106 106),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R Z2670 u36 36),(R Z6512 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3615,(R Z7224 u82 82),Z3615,Z3615⟩⟩,⟨⟨(R u79 Z747 79),Z4825,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1863 100),Z5578,(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨Z2855,Z6747,Z2855,Z2855⟩,⟨Z3847,(R Z7470 u40 40),Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3984,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u65 Z19 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4917 u76 76) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1941 38),Z5706,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨Z2912,(R (R Z6793 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z200 1),Z4196,Z7674,(R u1 Z200 1)⟩,⟨Z1095,Z5085,Z1095,Z1095⟩,⟨Z2326,Z6079,Z2326,Z2326⟩,⟨Z3201,(R Z6988 u94 94),Z3201,Z3201⟩⟩,⟨⟨Z394,(R Z4379 u96 96),Z394,Z394⟩,⟨Z1318,(R Z5254 u112 112),Z1318,Z1318⟩,⟨(R u113 Z2532 113),(R (R Z6356 u24 24) u88 88),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3420,Z7139,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4744 u76 76) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1520,Z5430,Z1520,Z1520⟩,⟨(R u113 Z2727 113),(R Z6576 u40 40),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3677,(R Z7270 u82 82),Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4034 u112 112),(R (R Z7535 u24 24) u88 88),(R u1 Z37 1)⟩,⟨(R u91 Z952 91),(R Z4949 u76 76),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z2013,(R (R Z5824 u107 107) u112 112),Z2013,Z2013⟩,⟨Z2984,Z6842,Z2984,Z2984⟩⟩,⟨⟨(R u38 Z262 38),Z4244,(R (R Z7715 u40 40) u94 94),(R u38 Z262 38)⟩,⟨(R Z1150 u24 24),(R Z5134 u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2354,(R Z6143 u40 40),Z2354,Z2354⟩,⟨(R u63 Z3235 63),Z7031,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4486 u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1394,(R Z5300 u107 107),Z1394,Z1394⟩,⟨(R u49 Z2549 49),(R (R Z6395 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,Z7171,Z3493,Z3493⟩⟩,⟨⟨Z696,Z4770,Z696,Z696⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5493 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,(R Z6639 u40 40),Z2781,Z2781⟩,⟨Z3738,(R (R (R Z7309 u24 24) u88 88) u94 94),Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4079 u76 76) u96 96),(R (R Z7562 u24 24) u88 88),Z88⟩,⟨Z1004,(R (R Z4998 u76 76) u112 112),Z1004,Z1004⟩,⟨Z2087,Z5918,Z2087,Z2087⟩,⟨(R u124 Z3112 124),Z6891,(R u124 Z3112 124),(R u124 Z3112 124)⟩⟩,⟨⟨(R Z297 u102 102),Z4296,Z7758,(R Z297 u102 102)⟩,⟨Z1260,Z5186,Z1260,Z1260⟩,⟨Z2384,(R Z6200 u82 82),Z2384,Z2384⟩,⟨(R u63 Z3267 63),(R (R Z7082 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z480,(R Z4542 u96 96),Z480,Z480⟩,⟨Z1468,Z5335,Z1468,Z1468⟩,⟨(R u49 Z2609 49),Z6460,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3536,(R (R (R Z7205 u24 24) u82 82) u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z728 15),Z4799,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5541 u96 96),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u63 Z2814 63),(R Z6714 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3774,(R (R Z7399 u24 24) u88 88),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z152,Z4130,(R Z7640 u94 94),Z152⟩,⟨Z1058,Z5061,Z1058,Z1058⟩,⟨Z2145,Z6008,Z2145,Z2145⟩,⟨(R u127 Z3162 127),(R (R Z6950 u24 24) u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4340,Z7812,(R u79 Z343 79)⟩,⟨Z1294,(R Z5211 u96 96),Z1294,Z1294⟩,⟨(R Z2477 u44 44),Z6255,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3328,Z7108,Z3328,Z3328⟩⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R Z4676 u107 107),(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,⟨Z1504,(R Z5370 u96 96),Z1504,Z1504⟩,⟨(R u124 Z2678 124),(R Z6528 u94 94),(R u124 Z2678 124),(R u124 Z2678 124)⟩,⟨Z3619,(R Z7234 u82 82),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4855 u96 96) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z1873 38),Z5585,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R Z2881 u24 24),(R Z6752 u82 82),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3866,(R (R Z7493 u24 24) u88 88),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3994,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u65 Z23 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4926 u76 76) u96 96),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R u38 Z1947 38) u40 40),(R (R Z5733 u96 96) u106 106),(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u49 Z2927 49),(R (R (R Z6799 u24 24) u40 40) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4208,(R (R Z7690 u40 40) u94 94),(R u65 Z226 65)⟩,⟨(R Z1100 u24 24),(R Z5095 u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2331,Z6100,Z2331,Z2331⟩,⟨Z3211,(R Z6994 u40 40),Z3211,Z3211⟩⟩,⟨⟨(R Z403 u88 88),Z4401,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5261 u96 96) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R u113 Z2536 113),(R (R Z6367 u24 24) u88 88),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3437,Z7148,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z648 79),Z4751,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5451,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2738 113),Z6588,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3684,(R (R Z7277 u40 40) u82 82),Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4046,(R (R Z7543 u24 24) u88 88),(R u1 Z41 1)⟩,⟨Z966,(R (R Z4959 u76 76) u106 106),Z966,Z966⟩,⟨Z2025,(R Z5844 u106 106),Z2025,Z2025⟩,⟨(R Z2991 u60 60),Z6861,(R Z2991 u60 60),(R Z2991 u60 60)⟩⟩,⟨⟨(R u38 Z267 38),Z4254,(R Z7728 u94 94),(R u38 Z267 38)⟩,⟨Z1167,(R (R Z5141 u96 96) u106 106),Z1167,Z1167⟩,⟨Z2358,Z6163,Z2358,Z2358⟩,⟨(R u63 Z3241 63),(R Z7040 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4500 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1411,(R Z5307 u112 112),Z1411,Z1411⟩,⟨(R u113 Z2569 113),(R Z6408 u94 94),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3500,(R (R Z7177 u82 82) u94 94),Z3500,Z3500⟩⟩,⟨⟨Z706,Z4779,Z706,Z706⟩,⟨(R Z1736 u36 36),Z5507,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2792,(R Z6652 u40 40),Z2792,Z2792⟩,⟨Z3756,Z7340,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4098 u76 76) u107 107),(R Z7567 u94 94),(R u65 Z115 65)⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R (R Z5008 u76 76) u96 96) u112 112),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2108,Z5960,Z2108,Z2108⟩,⟨(R u124 (R u108 Z3116 108) 124),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u124 (R u108 Z3116 108) 124),(R u124 (R u108 Z3116 108) 124)⟩⟩,⟨⟨(R u15 Z302 15),Z4310,Z7766,(R u15 Z302 15)⟩,⟨Z1268,Z5194,Z1268,Z1268⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z6211 u82 82),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨(R u63 Z3274 63),(R (R Z7087 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z502,(R Z4624 u106 106),Z502,Z502⟩,⟨Z1473,(R Z5352 u96 96),Z1473,Z1473⟩,⟨(R u113 Z2632 113),Z6472,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3559,(R (R (R Z7209 u24 24) u82 82) u88 88),Z3559,Z3559⟩⟩,⟨⟨(R u15 Z735 15),(R Z4809 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R Z5566 u106 106) u107 107),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u127 Z2837 127),Z6729,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3800,(R (R (R Z7404 u24 24) u40 40) u88 88),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4148 u96 96),Z7646,(R Z165 u36 36)⟩,⟨Z1072,(R Z5069 u112 112),Z1072,Z1072⟩,⟨Z2155,Z6024,Z2155,Z2155⟩,⟨(R u127 Z3166 127),(R (R Z6955 u24 24) u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z353,Z4350,(R Z7820 u40 40),Z353⟩,⟨Z1298,Z5219,Z1298,Z1298⟩,⟨(R u49 Z2511 49),(R Z6268 u40 40),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,Z7114,Z3352,Z3352⟩⟩,⟨⟨(R Z587 u44 44),(R Z4692 u107 107),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1508,(R (R Z5399 u106 106) u112 112),Z1508,Z1508⟩,⟨(R u124 Z2684 124),Z6539,(R u124 Z2684 124),(R u124 Z2684 124)⟩,⟨Z3637,(R (R Z7240 u82 82) u94 94),Z3637,Z3637⟩⟩,⟨⟨(R u15 Z760 15),(R Z4884 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1897,(R (R Z5659 u96 96) u112 112),Z1897,Z1897⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6760 u82 82),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,⟨Z3875,(R (R Z7499 u24 24) u88 88),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4005 u96 96),(R (R Z7523 u24 24) u88 88),(R u65 Z27 65)⟩,⟨Z887,(R Z4934 u76 76),Z887,Z887⟩,⟨Z1977,(R Z5744 u96 96),Z1977,Z1977⟩,⟨(R u113 Z2947 113),Z6817,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4223,(R (R Z7698 u40 40) u94 94),(R u65 Z237 65)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z5104 u96 96),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨Z2345,(R (R Z6116 u24 24) u88 88),Z2345,Z2345⟩,⟨Z3220,(R Z7009 u40 40),Z3220,Z3220⟩⟩,⟨⟨(R u1 Z414 1),Z4410,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1370 91),(R Z5267 u96 96),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2541,(R (R (R Z6373 u24 24) u40 40) u88 88),Z2541,Z2541⟩,⟨Z3458,(R Z7154 u40 40),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z659 79),Z4756,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R (R Z5458 u96 96) u107 107),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2745 113),(R Z6603 u40 40),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3703,(R Z7288 u82 82),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4058 u76 76),(R (R (R Z7548 u24 24) u40 40) u88 88),(R u1 Z45 1)⟩,⟨Z974,(R Z4967 u76 76),Z974,Z974⟩,⟨(R u100 Z2062 100),(R Z5851 u106 106),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u124 Z3002 124),(R Z6868 u40 40),(R u124 Z3002 124),(R u124 Z3002 124)⟩⟩,⟨⟨Z281,Z4268,Z7744,Z281⟩,⟨(R (R Z1177 u88 88) u95 95),(R Z5147 u96 96),(R (R Z1177 u88 88) u95 95),(R (R Z1177 u88 88) u95 95)⟩,⟨(R u38 Z2362 38),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3250 127),(R Z7047 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z455,(R Z4524 u96 96),Z455,Z455⟩,⟨(R u124 (R u91 Z1429 91) 124),Z5315,(R u124 (R u91 Z1429 91) 124),(R u124 (R u91 Z1429 91) 124)⟩,⟨(R u113 Z2575 113),Z6420,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3519,(R Z7186 u82 82),Z3519,Z3519⟩⟩,⟨⟨Z715,Z4784,Z715,Z715⟩,⟨(R Z1786 u36 36),Z5529,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2801,Z6668,Z2801,Z2801⟩,⟨Z3761,Z7361,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4108 u76 76) u112 112),(R Z7587 u94 94),(R u65 Z127 65)⟩,⟨Z1023,(R (R Z5039 u76 76) u106 106),Z1023,Z1023⟩,⟨(R (R Z2131 u106 106) u107 107),(R (R Z5975 u24 24) u88 88),(R (R Z2131 u106 106) u107 107),(R (R Z2131 u106 106) u107 107)⟩,⟨(R u63 Z3125 63),(R Z6913 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4321,(R Z7778 u40 40),(R u15 Z315 15)⟩,⟨(R u91 Z1277 91),(R Z5201 u106 106),(R u91 Z1277 91),(R u91 Z1277 91)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6223 u82 82),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3317,(R (R Z7092 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4640,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R (R Z1494 u94 94) u95 95),(R Z5359 u112 112),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨Z2647,(R Z6495 u94 94),Z2647,Z2647⟩,⟨Z3595,(R (R (R Z7214 u24 24) u82 82) u88 88),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z742 79),(R Z4815 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5571 u106 106),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u127 Z2847 127),Z6738,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3829,(R (R Z7409 u24 24) u88 88),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4176 u112 112),(R Z7660 u40 40),(R u100 Z174 100)⟩,⟨Z1081,Z5074,Z1081,Z1081⟩,⟨Z2203,(R (R Z6047 u24 24) u88 88),Z2203,Z2203⟩,⟨Z3190,(R Z6960 u94 94),Z3190,Z3190⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4358,(R Z7831 u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1302,Z5227,Z1302,Z1302⟩,⟨(R u49 Z2524 49),Z6292,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3392,Z7128,Z3392,Z3392⟩⟩,⟨⟨Z618,(R Z4710 u112 112),Z618,Z618⟩,⟨Z1512,(R Z5412 u112 112),Z1512,Z1512⟩,⟨(R u124 (R u100 Z2690 100) 124),Z6555,(R u124 (R u100 Z2690 100) 124),(R u124 (R u100 Z2690 100) 124)⟩,⟨Z3644,(R (R Z7247 u82 82) u94 94),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z764 15),(R Z4894 u112 112),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1922 u102 102),Z5686,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2896,Z6767,Z2896,Z2896⟩,⟨Z3881,(R (R (R Z7505 u24 24) u40 40) u88 88),Z3881,Z3881⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z3976 u76 76),(R (R Z7511 u24 24) u88 88),(R u1 Z10 1)⟩,⟨(R u79 Z786 79),(R Z4907 u76 76),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1932 38),Z5701,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R Z2909 u88 88),Z6777,(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u100 Z186 100),Z4190,(R Z7670 u40 40),(R u100 Z186 100)⟩,⟨Z1086,(R Z5082 u107 107),Z1086,Z1086⟩,⟨Z2300,Z6067,Z2300,Z2300⟩,⟨Z3198,Z6980,Z3198,Z3198⟩⟩,⟨⟨Z383,Z4376,Z7850,Z383⟩,⟨Z1307,Z5234,Z1307,Z1307⟩,⟨(R u113 Z2529 113),Z6343,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3401,Z7134,Z3401,Z3401⟩⟩,⟨⟨(R u15 Z630 15),(R Z4734 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1517,(R Z5424 u106 106),Z1517,Z1517⟩,⟨(R u49 Z2706 49),Z6571,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3671,(R Z7255 u82 82),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4024 u106 106),(R (R Z7529 u24 24) u88 88),(R u65 Z32 65)⟩,⟨(R Z941 u27 27),(R Z4944 u76 76),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z2006,(R Z5818 u106 106),Z2006,Z2006⟩,⟨Z2965,(R Z6835 u94 94),Z2965,Z2965⟩⟩,⟨⟨(R u38 Z251 38),(R Z4238 u112 112),(R Z7711 u94 94),(R u38 Z251 38)⟩,⟨Z1129,(R Z5127 u96 96),Z1129,Z1129⟩,⟨Z2351,Z6136,Z2351,Z2351⟩,⟨(R Z3228 u94 94),(R Z7018 u40 40),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4472 u96 96),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R Z5294 u106 106) u112 112),(R (R (R u91 Z1390 91) u95 95) u123 123),(R (R (R u91 Z1390 91) u95 95) u123 123)⟩,⟨(R u49 Z2546 49),(R (R Z6388 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,Z7167,Z3467,Z3467⟩⟩,⟨⟨Z693,Z4767,Z693,Z693⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5489 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2768,Z6628,Z2768,Z2768⟩,⟨Z3719,(R (R Z7293 u24 24) u88 88),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4076 u76 76),(R (R Z7555 u24 24) u88 88),(R u65 Z68 65)⟩,⟨Z985,(R Z4978 u76 76),Z985,Z985⟩,⟨Z2083,(R Z5865 u112 112),Z2083,Z2083⟩,⟨(R u124 Z3108 124),Z6880,(R u124 Z3108 124),(R u124 Z3108 124)⟩⟩,⟨⟨Z294,(R Z4288 u106 106),(R Z7752 u40 40),Z294⟩,⟨Z1241,(R Z5177 u106 106),Z1241,Z1241⟩,⟨Z2367,(R (R Z6192 u82 82) u94 94),Z2367,Z2367⟩,⟨(R u127 (R (R Z3263 u95 95) u123 123) 127),Z7067,(R u127 (R (R Z3263 u95 95) u123 123) 127),(R u127 (R (R Z3263 u95 95) u123 123) 127)⟩⟩,⟨⟨Z472,(R Z4536 u96 96),Z472,Z472⟩,⟨Z1454,(R Z5329 u96 96),Z1454,Z1454⟩,⟨(R u49 Z2597 49),(R Z6452 u94 94),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3527,(R (R (R Z7202 u24 24) u82 82) u88 88),Z3527,Z3527⟩⟩,⟨⟨(R Z722 u94 94),(R Z4792 u106 106),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u100 Z1797 100),(R Z5537 u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2806,Z6703,Z2806,Z2806⟩,⟨Z3767,Z7392,Z3767,Z3767⟩⟩⟩,⟨⟨⟨Z141,Z4124,Z7631,Z141⟩,⟨Z1052,Z5057,Z1052,Z1052⟩,⟨Z2142,Z5996,Z2142,Z2142⟩,⟨(R u127 Z3152 127),(R (R Z6947 u24 24) u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4327 u96 96),(R Z7799 u40 40),(R u79 Z335 79)⟩,⟨Z1291,Z5207,Z1291,Z1291⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6244,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3324,Z7101,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4660 u106 106) u112 112),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1501,(R (R Z5367 u96 96) u107 107),Z1501,Z1501⟩,⟨(R (R Z2671 u36 36) u60 60),(R Z6519 u94 94),(R (R Z2671 u36 36) u60 60),(R (R Z2671 u36 36) u60 60)⟩,⟨Z3616,(R Z7226 u82 82),Z3616,Z3616⟩⟩,⟨⟨(R u79 Z748 79),(R Z4838 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1864 100) 108),Z5580,(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨Z2859,(R Z6748 u82 82),Z2859,Z2859⟩,⟨Z3848,(R Z7472 u40 40),Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3986,(R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4918 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1942 38),(R (R Z5725 u96 96) u106 106),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u49 Z2914 49),(R (R Z6794 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4198,Z7682,(R u1 Z213 1)⟩,⟨Z1096,Z5087,Z1096,Z1096⟩,⟨Z2327,Z6087,Z2327,Z2327⟩,⟨Z3203,(R Z6990 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R Z400 u88 88),(R Z4380 u96 96),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1324,Z5255,Z1324,Z1324⟩,⟨(R u113 Z2533 113),(R (R (R Z6359 u24 24) u88 88) u94 94),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3432,Z7141,Z3432,Z3432⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4747 u76 76) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1525,(R Z5443 u96 96),Z1525,Z1525⟩,⟨(R u113 Z2731 113),Z6579,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3680,(R (R Z7272 u40 40) u82 82),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4036 u112 112),(R (R Z7537 u24 24) u88 88),(R u1 Z38 1)⟩,⟨(R u91 Z960 91),(R Z4951 u76 76),(R u91 Z960 91),(R u91 Z960 91)⟩,⟨Z2015,(R Z5828 u112 112),Z2015,Z2015⟩,⟨(R Z2987 u60 60),Z6844,(R Z2987 u60 60),(R Z2987 u60 60)⟩⟩,⟨⟨(R u38 Z263 38),Z4249,(R (R Z7717 u40 40) u94 94),(R u38 Z263 38)⟩,⟨(R Z1153 u24 24),Z5135,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2355,(R Z6144 u40 40),Z2355,Z2355⟩,⟨(R u63 Z3237 63),Z7032,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u65 Z440 65),Z4494,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1405,(R Z5303 u112 112),Z1405,Z1405⟩,⟨(R u49 Z2550 49),(R (R Z6396 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R (R (R Z7174 u24 24) u82 82) u88 88),Z3495,Z3495⟩⟩,⟨⟨Z697,(R Z4773 u96 96),Z697,Z697⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5495 u107 107) u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2783,(R Z6640 u40 40),Z2783,Z2783⟩,⟨Z3739,(R (R (R Z7313 u24 24) u40 40) u88 88),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4080 u76 76) u96 96),(R (R Z7563 u24 24) u88 88),(R u1 Z91 1)⟩,⟨Z1005,(R Z5001 u76 76),Z1005,Z1005⟩,⟨Z2089,Z5955,Z2089,Z2089⟩,⟨(R u124 (R u108 Z3113 108) 124),Z6893,(R u124 (R u108 Z3113 108) 124),(R u124 (R u108 Z3113 108) 124)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4298 u112 112),Z7763,(R Z298 u102 102)⟩,⟨(R u91 Z1262 91),(R Z5189 u112 112),(R u91 Z1262 91),(R u91 Z1262 91)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6204 u82 82),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3268 63),(R (R Z7083 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z483,(R Z4544 u96 96),Z483,Z483⟩,⟨Z1469,(R Z5336 u112 112),Z1469,Z1469⟩,⟨(R u49 Z2610 49),Z6464,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3539,(R (R (R Z7206 u24 24) u82 82) u88 88),Z3539,Z3539⟩⟩,⟨⟨(R u15 Z730 15),Z4801,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u108 (R u100 Z1849 100) 108),(R Z5559 u106 106),(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u63 Z2815 63),(R (R Z6717 u24 24) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3793,(R (R (R Z7400 u24 24) u88 88) u94 94),Z3793,Z3793⟩⟩⟩,⟨⟨⟨Z155,Z4136,(R Z7642 u94 94),Z155⟩,⟨Z1063,(R Z5062 u96 96),Z1063,Z1063⟩,⟨Z2146,Z6015,Z2146,Z2146⟩,⟨(R u127 Z3163 127),(R (R Z6951 u24 24) u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4342 u106 106),Z7813,(R u79 Z344 79)⟩,⟨Z1295,Z5214,Z1295,Z1295⟩,⟨(R Z2478 u40 40),Z6256,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3333,Z7109,Z3333,Z3333⟩⟩,⟨⟨Z573,(R (R Z4678 u107 107) u112 112),Z573,Z573⟩,⟨Z1505,(R Z5372 u96 96),Z1505,Z1505⟩,⟨(R u100 Z2679 100),(R Z6532 u94 94),(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3620,(R Z7235 u82 82),Z3620,Z3620⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4856 u96 96),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u38 Z1874 38),(R Z5655 u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R Z6753 u82 82) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3868,(R (R (R Z7494 u24 24) u40 40) u88 88),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3996,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u65 Z24 65)⟩,⟨Z875,(R (R Z4930 u76 76) u106 106),Z875,Z875⟩,⟨(R (R u38 Z1948 38) u40 40),(R (R (R Z5734 u96 96) u106 106) u112 112),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u49 Z2932 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4210 u96 96),(R Z7693 u94 94),(R u65 Z227 65)⟩,⟨(R Z1102 u24 24),Z5099,(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨Z2342,(R Z6104 u82 82),Z2342,Z2342⟩,⟨Z3214,Z6997,Z3214,Z3214⟩⟩,⟨⟨(R Z404 u88 88),Z4404,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z5263 u96 96),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R u113 Z2537 113),(R (R Z6368 u24 24) u88 88),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3451,Z7150,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z656 79),Z4752,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),Z5453,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2739 113),Z6595,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3686,(R Z7279 u82 82),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4048,(R (R Z7544 u24 24) u88 88),(R u1 Z42 1)⟩,⟨Z970,(R (R Z4962 u76 76) u112 112),Z970,Z970⟩,⟨Z2027,(R Z5846 u106 106),Z2027,Z2027⟩,⟨(R u124 Z2992 124),(R Z6863 u40 40),(R u124 Z2992 124),(R u124 Z2992 124)⟩⟩,⟨⟨Z268,Z4258,(R Z7729 u94 94),Z268⟩,⟨Z1168,(R Z5143 u96 96),Z1168,Z1168⟩,⟨(R u38 Z2359 38),Z6164,(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u63 Z3244 63),(R (R Z7042 u82 82) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4502,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1418 u27 27) u60 60),(R Z5309 u112 112),(R (R Z1418 u27 27) u60 60),(R (R Z1418 u27 27) u60 60)⟩,⟨(R u113 Z2570 113),Z6412,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3501,(R (R Z7181 u40 40) u82 82),Z3501,Z3501⟩⟩,⟨⟨Z708,(R Z4780 u112 112),Z708,Z708⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5521 u96 96),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2794,Z6660,Z2794,Z2794⟩,⟨Z3758,(R Z7350 u94 94),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4100 u76 76) u107 107),Z7577,(R u65 Z116 65)⟩,⟨(R Z1020 u82 82),(R (R Z5009 u76 76) u96 96),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2109,(R Z5963 u82 82),Z2109,Z2109⟩,⟨(R u124 (R u108 Z3117 108) 124),(R (R Z6906 u82 82) u94 94),(R u124 (R u108 Z3117 108) 124),(R u124 (R u108 Z3117 108) 124)⟩⟩,⟨⟨(R u15 Z305 15),Z4312,Z7767,(R u15 Z305 15)⟩,⟨Z1271,Z5196,Z1271,Z1271⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6212 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 (R u124 Z3291 124) 127),(R (R (R Z7088 u24 24) u40 40) u88 88),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R Z506 u76 76),Z4632,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1490,Z5355,Z1490,Z1490⟩,⟨(R u113 Z2633 113),Z6479,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,(R (R (R Z7211 u24 24) u82 82) u88 88),Z3561,Z3561⟩⟩,⟨⟨(R u15 Z738 15),Z4810,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u100 Z1854 100),(R Z5567 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u127 Z2840 127),(R Z6731 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3823,(R (R Z7405 u24 24) u88 88),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4160,Z7648,(R Z166 u36 36)⟩,⟨Z1074,Z5070,Z1074,Z1074⟩,⟨Z2156,Z6028,Z2156,Z2156⟩,⟨Z3175,(R (R Z6956 u24 24) u88 88),Z3175,Z3175⟩⟩,⟨⟨Z354,Z4352,(R Z7822 u40 40),Z354⟩,⟨Z1299,Z5221,Z1299,Z1299⟩,⟨(R u49 Z2515 49),Z6272,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3357,(R (R Z7121 u40 40) u94 94),Z3357,Z3357⟩⟩,⟨⟨(R Z588 u44 44),(R Z4694 u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1509,(R Z5400 u106 106),Z1509,Z1509⟩,⟨(R u100 Z2685 100),(R Z6543 u40 40),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3639,(R (R (R Z7241 u40 40) u82 82) u94 94),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z4885 u106 106) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),(R Z5660 u96 96),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2886,(R Z6761 u82 82),Z2886,Z2886⟩,⟨Z3878,(R (R (R Z7501 u24 24) u88 88) u94 94),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4006 u96 96),(R (R (R Z7524 u24 24) u40 40) u88 88),(R u65 Z28 65)⟩,⟨Z888,(R Z4936 u76 76),Z888,Z888⟩,⟨Z1990,(R Z5746 u96 96),Z1990,Z1990⟩,⟨(R u113 Z2955 113),(R Z6818 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z238 65),Z4224,(R Z7701 u94 94),(R u65 Z238 65)⟩,⟨(R (R Z1125 u82 82) u88 88),(R Z5108 u106 106),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2347,(R Z6128 u94 94),Z2347,Z2347⟩,⟨Z3224,Z7012,Z3224,Z3224⟩⟩,⟨⟨(R u1 Z415 1),Z4412,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1375 91),(R Z5285 u106 106),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u49 Z2542 49),(R (R (R Z6375 u24 24) u40 40) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3460,(R Z7157 u40 40),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z660 79),(R Z4757 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1659,(R Z5459 u96 96),Z1659,Z1659⟩,⟨Z2753,Z6607,Z2753,Z2753⟩,⟨Z3704,(R Z7289 u82 82),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4060 u76 76),(R (R (R Z7549 u24 24) u40 40) u88 88),(R u65 Z62 65)⟩,⟨Z978,(R (R Z4968 u76 76) u96 96),Z978,Z978⟩,⟨(R u100 Z2063 100),(R (R Z5853 u107 107) u112 112),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u124 Z3004 124),Z6870,(R u124 Z3004 124),(R u124 Z3004 124)⟩⟩,⟨⟨Z284,(R Z4270 u96 96),Z7746,Z284⟩,⟨(R (R Z1179 u88 88) u95 95),(R Z5168 u112 112),(R (R Z1179 u88 88) u95 95),(R (R Z1179 u88 88) u95 95)⟩,⟨(R u38 Z2363 38),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3251 127),(R Z7049 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z459,(R (R Z4528 u96 96) u106 106),Z459,Z459⟩,⟨(R u124 Z1435 124),(R Z5316 u96 96),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2593 u82 82),Z6428,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3521,(R Z7187 u82 82),Z3521,Z3521⟩⟩,⟨⟨(R Z718 u94 94),Z4785,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R Z1787 u36 36),Z5531,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R Z2802 u102 102),Z6672,(R Z2802 u102 102),(R Z2802 u102 102)⟩,⟨Z3762,Z7366,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4112 u76 76),Z7596,(R u65 Z128 65)⟩,⟨Z1025,(R (R Z5041 u76 76) u106 106),Z1025,Z1025⟩,⟨(R (R Z2133 u106 106) u107 107),(R (R Z5976 u24 24) u88 88),(R (R Z2133 u106 106) u107 107),(R (R Z2133 u106 106) u107 107)⟩,⟨(R u63 Z3127 63),(R Z6915 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4322,(R Z7781 u40 40),(R u15 Z320 15)⟩,⟨Z1286,(R Z5202 u107 107),Z1286,Z1286⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6227 u82 82),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3318,(R (R Z7093 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R Z510 u106 106),Z4648,(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R (R Z1495 u94 94) u95 95),Z5360,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨Z2660,(R Z6496 u94 94),Z2660,Z2660⟩,⟨Z3602,(R Z7215 u82 82),Z3602,Z3602⟩⟩,⟨⟨(R u79 Z743 79),(R Z4819 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5572 u107 107),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u127 Z2849 127),(R Z6741 u40 40),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3830,(R (R Z7410 u24 24) u88 88),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z4178,Z7663,(R u100 Z177 100)⟩,⟨Z1082,Z5076,Z1082,Z1082⟩,⟨(R Z2211 u44 44),(R (R Z6048 u24 24) u88 88),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3194,Z6970,Z3194,Z3194⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4360,Z7837,(R (R Z377 u24 24) u40 40)⟩,⟨Z1303,(R Z5228 u106 106),Z1303,Z1303⟩,⟨(R u113 Z2525 113),(R (R Z6295 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3393,Z7129,Z3393,Z3393⟩⟩,⟨⟨(R u15 Z619 15),(R Z4712 u112 112),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1513,(R Z5414 u112 112),Z1513,Z1513⟩,⟨(R u124 Z2691 124),Z6559,(R u124 Z2691 124),(R u124 Z2691 124)⟩,⟨Z3649,(R Z7249 u82 82),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z765 15),(R Z4900 u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1923,(R (R Z5689 u106 106) u112 112),Z1923,Z1923⟩,⟨Z2897,(R Z6768 u94 94),Z2897,Z2897⟩,⟨Z3911,(R (R Z7506 u24 24) u88 88),Z3911,Z3911⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3980,(R (R (R Z7512 u24 24) u88 88) u94 94),(R u1 Z12 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z4910 u76 76) u96 96),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1933 38),(R Z5702 u112 112),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2910 u88 88),(R (R Z6779 u24 24) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R Z188 u76 76),Z4192,(R Z7671 u40 40),(R Z188 u76 76)⟩,⟨Z1093,Z5083,Z1093,Z1093⟩,⟨Z2318,Z6068,Z2318,Z2318⟩,⟨Z3199,(R Z6982 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z390,(R Z4377 u96 96),Z7852,Z390⟩,⟨Z1308,(R Z5247 u96 96),Z1308,Z1308⟩,⟨(R u113 Z2530 113),Z6344,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3417,Z7135,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z631 15),(R Z4737 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨Z1518,(R Z5427 u112 112),Z1518,Z1518⟩,⟨(R u49 Z2707 49),Z6572,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3672,(R Z7256 u82 82),Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4028 u107 107),(R (R Z7530 u24 24) u88 88),(R u65 Z34 65)⟩,⟨(R u91 Z948 91),(R (R Z4945 u76 76) u106 106),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z2007,(R (R Z5819 u106 106) u112 112),Z2007,Z2007⟩,⟨Z2971,(R Z6836 u94 94),Z2971,Z2971⟩⟩,⟨⟨(R u38 Z260 38),(R Z4240 u112 112),(R (R Z7712 u40 40) u94 94),(R u38 Z260 38)⟩,⟨Z1141,Z5130,Z1141,Z1141⟩,⟨Z2352,Z6139,Z2352,Z2352⟩,⟨(R Z3229 u94 94),(R Z7020 u40 40),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z429,Z4482,Z429,Z429⟩,⟨(R (R (R u91 Z1392 91) u95 95) u123 123),(R Z5295 u106 106),(R (R (R u91 Z1392 91) u95 95) u123 123),(R (R (R u91 Z1392 91) u95 95) u123 123)⟩,⟨(R u49 Z2547 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,Z7168,Z3488,Z3488⟩⟩,⟨⟨Z694,Z4768,Z694,Z694⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5490 u106 106) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u38 Z2769 38),(R Z6631 u40 40),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3733,(R (R Z7307 u24 24) u88 88),Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4077 u76 76) u96 96),(R (R Z7556 u24 24) u88 88),(R u65 Z70 65)⟩,⟨Z986,(R (R Z4991 u76 76) u96 96),Z986,Z986⟩,⟨Z2084,(R Z5870 u112 112),Z2084,Z2084⟩,⟨(R u124 (R u108 Z3109 108) 124),(R Z6884 u82 82),(R u124 (R u108 Z3109 108) 124),(R u124 (R u108 Z3109 108) 124)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4292 u107 107),Z7755,(R Z295 u102 102)⟩,⟨Z1242,(R (R Z5179 u107 107) u112 112),Z1242,Z1242⟩,⟨(R u38 Z2368 38),(R Z6195 u82 82),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3264,(R (R Z7068 u24 24) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z475,(R (R Z4538 u96 96) u112 112),Z475,Z475⟩,⟨Z1455,Z5332,Z1455,Z1455⟩,⟨(R u49 Z2598 49),Z6455,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3528,(R (R (R Z7203 u24 24) u82 82) u88 88),Z3528,Z3528⟩⟩,⟨⟨(R Z723 u94 94),(R Z4795 u112 112),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1798 100),(R (R Z5538 u96 96) u112 112),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z2808 63),Z6712,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3771,Z7395,Z3771,Z3771⟩⟩⟩,⟨⟨⟨Z146,Z4126,(R (R Z7636 u40 40) u94 94),Z146⟩,⟨Z1053,Z5058,Z1053,Z1053⟩,⟨Z2143,(R Z6003 u40 40),Z2143,Z2143⟩,⟨(R u127 Z3153 127),(R (R (R Z6948 u24 24) u88 88) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4328 u96 96),(R Z7801 u40 40),(R u79 Z340 79)⟩,⟨Z1292,Z5208,Z1292,Z1292⟩,⟨(R (R Z2475 u40 40) u44 44),Z6248,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3325,Z7106,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z519 15),(R Z4664 u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1502,(R Z5368 u96 96),Z1502,Z1502⟩,⟨(R (R Z2672 u36 36) u60 60),(R Z6520 u94 94),(R (R Z2672 u36 36) u60 60),(R (R Z2672 u36 36) u60 60)⟩,⟨Z3617,(R (R Z7227 u82 82) u94 94),Z3617,Z3617⟩⟩,⟨⟨(R u79 Z750 79),Z4848,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u100 Z1867 100),(R Z5581 u112 112),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨Z2860,(R (R (R Z6750 u24 24) u82 82) u88 88),Z2860,Z2860⟩,⟨Z3854,(R (R (R Z7490 u24 24) u88 88) u94 94),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3990,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u65 Z21 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4921 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1943 38),(R Z5731 u96 96),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u49 Z2920 49),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4200,Z7683,(R u65 Z221 65)⟩,⟨(R Z1098 u24 24),Z5088,(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2329,Z6095,Z2329,Z2329⟩,⟨Z3208,(R Z6991 u94 94),Z3208,Z3208⟩⟩,⟨⟨Z401,Z4392,Z401,Z401⟩,⟨Z1330,Z5257,Z1330,Z1330⟩,⟨(R u113 Z2534 113),(R (R Z6363 u24 24) u88 88),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3434,Z7144,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z646 79),(R Z4748 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5447 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2732 113),Z6580,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3682,(R (R Z7274 u40 40) u82 82),Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4038,(R (R (R Z7539 u24 24) u40 40) u88 88),(R u1 Z39 1)⟩,⟨(R u91 Z961 91),(R Z4952 u76 76),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z2016,(R (R (R Z5839 u106 106) u107 107) u112 112),Z2016,Z2016⟩,⟨(R Z2989 u60 60),Z6846,(R Z2989 u60 60),(R Z2989 u60 60)⟩⟩,⟨⟨Z264,Z4250,(R Z7719 u94 94),Z264⟩,⟨(R Z1154 u24 24),Z5137,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u38 Z2356 38),Z6147,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3238 63),Z7036,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4497 u112 112),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1406,Z5304,Z1406,Z1406⟩,⟨(R u49 Z2551 49),(R (R Z6399 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,(R Z7175 u82 82),Z3496,Z3496⟩⟩,⟨⟨Z702,Z4776,Z702,Z702⟩,⟨Z1712,(R Z5503 u112 112),Z1712,Z1712⟩,⟨Z2788,(R Z6643 u40 40),Z2788,Z2788⟩,⟨Z3742,(R (R Z7317 u24 24) u88 88),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4092 u76 76),(R (R Z7564 u24 24) u88 88),(R u1 Z92 1)⟩,⟨(R (R Z1017 u82 82) u88 88),(R (R Z5004 u76 76) u96 96),(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2104,Z5956,Z2104,Z2104⟩,⟨(R u124 (R u108 Z3114 108) 124),Z6897,(R u124 (R u108 Z3114 108) 124),(R u124 (R u108 Z3114 108) 124)⟩⟩,⟨⟨(R Z299 u102 102),(R Z4300 u112 112),Z7764,(R Z299 u102 102)⟩,⟨(R u91 Z1264 91),Z5191,(R u91 Z1264 91),(R u91 Z1264 91)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R Z6207 u40 40) u82 82),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨(R u63 Z3272 63),(R (R (R Z7084 u24 24) u88 88) u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z484,(R Z4550 u96 96),Z484,Z484⟩,⟨Z1470,Z5337,Z1470,Z1470⟩,⟨(R u113 Z2621 113),(R Z6467 u40 40),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3542,(R (R (R Z7207 u24 24) u82 82) u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z731 15),(R Z4802 u96 96),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u100 Z1851 100),Z5561,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u63 Z2826 63),Z6721,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3794,(R (R Z7401 u24 24) u88 88),Z3794,Z3794⟩⟩⟩,⟨⟨⟨Z158,Z4142,Z7644,Z158⟩,⟨Z1070,(R Z5066 u106 106),Z1070,Z1070⟩,⟨Z2153,Z6019,Z2153,Z2153⟩,⟨(R u127 Z3164 127),(R (R (R Z6952 u24 24) u40 40) u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4344 u106 106),Z7817,(R u79 Z346 79)⟩,⟨Z1296,(R Z5215 u106 106),Z1296,Z1296⟩,⟨(R (R Z2479 u40 40) u44 44),Z6260,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3335,Z7110,Z3335,Z3335⟩⟩,⟨⟨Z576,(R (R Z4680 u107 107) u112 112),Z576,Z576⟩,⟨Z1506,(R Z5390 u106 106),Z1506,Z1506⟩,⟨(R u124 (R u100 Z2681 100) 124),Z6535,(R u124 (R u100 Z2681 100) 124),(R u124 (R u100 Z2681 100) 124)⟩,⟨Z3632,(R Z7237 u82 82),Z3632,Z3632⟩⟩,⟨⟨Z758,(R Z4858 u96 96),Z758,Z758⟩,⟨(R u38 Z1875 38),(R (R Z5656 u96 96) u106 106),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6754 u82 82),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3873,(R (R Z7497 u24 24) u88 88),Z3873,Z3873⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4002,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u65 Z25 65)⟩,⟨Z885,(R Z4932 u76 76),Z885,Z885⟩,⟨(R u38 Z1949 38),(R (R Z5735 u96 96) u106 106),(R u38 Z1949 38),(R u38 Z1949 38)⟩,⟨(R u113 Z2943 113),(R (R Z6803 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4212 u96 96),(R Z7695 u94 94),(R u65 Z232 65)⟩,⟨Z1112,Z5101,Z1112,Z1112⟩,⟨Z2343,Z6108,Z2343,Z2343⟩,⟨Z3215,Z6999,Z3215,Z3215⟩⟩,⟨⟨(R Z405 u88 88),(R Z4406 u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R (R Z1340 u82 82) u94 94),(R (R Z5264 u96 96) u112 112),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u113 Z2538 113),(R (R Z6371 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3452,Z7151,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z657 79),Z4753,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1629,(R Z5456 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2743 113),Z6596,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3697,(R Z7282 u82 82),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4052 u76 76),(R (R Z7545 u24 24) u88 88),(R u1 Z43 1)⟩,⟨Z972,(R Z4963 u76 76),Z972,Z972⟩,⟨Z2028,(R (R Z5847 u106 106) u112 112),Z2028,Z2028⟩,⟨(R u124 Z2995 124),(R Z6865 u40 40),(R u124 Z2995 124),(R u124 Z2995 124)⟩⟩,⟨⟨Z275,Z4260,Z7737,Z275⟩,⟨Z1171,(R (R Z5144 u96 96) u112 112),Z1171,Z1171⟩,⟨Z2360,Z6168,Z2360,Z2360⟩,⟨(R u63 Z3247 63),(R Z7043 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4510,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1422 91),Z5311,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u113 Z2572 113),Z6416,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3506,(R Z7184 u82 82),Z3506,Z3506⟩⟩,⟨⟨Z710,Z4781,Z710,Z710⟩,⟨Z1765,(R Z5525 u106 106),Z1765,Z1765⟩,⟨Z2797,Z6663,Z2797,Z2797⟩,⟨Z3759,Z7354,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4104 u76 76),(R Z7578 u94 94),(R u65 Z117 65)⟩,⟨(R Z1021 u88 88),(R (R Z5011 u76 76) u96 96),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2128,(R Z5964 u82 82),Z2128,Z2128⟩,⟨(R u124 (R Z3119 u123 123) 124),(R Z6907 u82 82),(R u124 (R Z3119 u123 123) 124),(R u124 (R Z3119 u123 123) 124)⟩⟩,⟨⟨(R u15 Z308 15),Z4314,Z7768,(R u15 Z308 15)⟩,⟨(R u91 Z1273 91),(R Z5197 u96 96),(R u91 Z1273 91),(R u91 Z1273 91)⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R Z6219 u82 82),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨(R u127 Z3292 127),(R (R Z7089 u24 24) u88 88),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4633 u112 112),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1491,(R Z5356 u106 106),Z1491,Z1491⟩,⟨(R u113 Z2636 113),Z6480,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3581,(R (R (R Z7212 u24 24) u82 82) u88 88),Z3581,Z3581⟩⟩,⟨⟨(R u15 Z739 15),Z4812,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R (R Z5568 u106 106) u112 112),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨(R u127 Z2841 127),(R (R Z6734 u24 24) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3826,(R (R Z7407 u24 24) u88 88),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4172,Z7650,(R Z167 u36 36)⟩,⟨Z1075,Z5072,Z1075,Z1075⟩,⟨(R Z2159 u44 44),(R Z6036 u82 82),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3177,(R (R Z6957 u24 24) u88 88),Z3177,Z3177⟩⟩,⟨⟨(R Z374 u24 24),(R Z4354 u112 112),(R Z7827 u40 40),(R Z374 u24 24)⟩,⟨Z1300,Z5223,Z1300,Z1300⟩,⟨(R u49 Z2516 49),Z6280,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3359,(R Z7124 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R Z590 u44 44),(R Z4696 u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1510,(R Z5402 u106 106),Z1510,Z1510⟩,⟨(R u124 (R u100 Z2687 100) 124),Z6547,(R u124 (R u100 Z2687 100) 124),(R u124 (R u100 Z2687 100) 124)⟩,⟨Z3641,(R (R Z7244 u82 82) u94 94),Z3641,Z3641⟩⟩,⟨⟨(R u15 Z762 15),(R Z4886 u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1919 u102 102),(R Z5662 u96 96),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2888,(R Z6763 u82 82),Z2888,Z2888⟩,⟨Z3879,(R (R Z7502 u24 24) u88 88),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4007 u96 96),(R (R Z7525 u24 24) u88 88),(R u65 Z29 65)⟩,⟨Z889,(R Z4937 u76 76),Z889,Z889⟩,⟨(R Z2001 u40 40),(R (R Z5747 u96 96) u112 112),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u113 Z2956 113),(R Z6822 u40 40),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4228 u106 106),(R (R Z7705 u40 40) u94 94),(R u65 Z239 65)⟩,⟨(R (R Z1126 u88 88) u94 94),(R Z5111 u112 112),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2348,Z6131,Z2348,Z2348⟩,⟨(R Z3225 u94 94),Z7014,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u1 Z420 1),Z4417,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R u91 Z1381 91),(R Z5288 u112 112),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u49 Z2543 49),(R (R (R Z6376 u24 24) u40 40) u88 88),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,Z7159,Z3463,Z3463⟩⟩,⟨⟨Z671,(R Z4761 u106 106),Z671,Z671⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5460 u96 96) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u38 Z2756 38),Z6608,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3708,(R Z7290 u82 82),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4062 u76 76),(R (R (R Z7550 u24 24) u40 40) u88 88),(R u65 Z63 65)⟩,⟨Z979,(R (R Z4972 u76 76) u106 106),Z979,Z979⟩,⟨Z2066,(R (R Z5857 u107 107) u112 112),Z2066,Z2066⟩,⟨(R u124 Z3006 124),Z6873,(R u124 Z3006 124),(R u124 Z3006 124)⟩⟩,⟨⟨Z285,(R Z4272 u96 96),Z7747,Z285⟩,⟨(R (R Z1180 u88 88) u95 95),(R Z5173 u106 106),(R (R Z1180 u88 88) u95 95),(R (R Z1180 u88 88) u95 95)⟩,⟨Z2364,(R Z6184 u82 82),Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R Z7052 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z460,(R (R Z4530 u96 96) u107 107),Z460,Z460⟩,⟨Z1447,(R Z5320 u106 106),Z1447,Z1447⟩,⟨Z2594,Z6443,Z2594,Z2594⟩,⟨Z3522,(R (R (R Z7188 u24 24) u82 82) u88 88),Z3522,Z3522⟩⟩,⟨⟨Z719,Z4787,Z719,Z719⟩,⟨(R Z1788 u36 36),(R Z5534 u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2803 u102 102),Z6691,(R Z2803 u102 102),(R Z2803 u102 102)⟩,⟨Z3763,Z7368,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4118 u76 76),Z7604,(R u65 Z129 65)⟩,⟨Z1046,(R (R Z5051 u76 76) u112 112),Z1046,Z1046⟩,⟨(R Z2134 u106 106),Z5983,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3128 63),Z6923,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4323,Z7783,(R u79 Z328 79)⟩,⟨Z1288,Z5203,Z1288,Z1288⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6228 u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3319,(R (R Z7094 u24 24) u88 88),Z3319,Z3319⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4652 u106 106) u107 107),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R (R Z1496 u94 94) u95 95),Z5362,(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2668 u36 36) u60 60),(R Z6500 u94 94),(R (R Z2668 u36 36) u60 60),(R (R Z2668 u36 36) u60 60)⟩,⟨Z3613,(R (R Z7216 u82 82) u94 94),Z3613,Z3613⟩⟩,⟨⟨(R u79 Z744 79),(R Z4822 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u108 (R u100 Z1861 100) 108),(R Z5574 u107 107),(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨(R u127 Z2850 127),Z6742,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3831,(R Z7440 u94 94),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z179,Z4180,Z7665,Z179⟩,⟨Z1083,(R Z5077 u96 96),Z1083,Z1083⟩,⟨(R Z2212 u44 44),(R Z6060 u94 94),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3195,Z6972,Z3195,Z3195⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4366,Z7839,(R (R Z378 u24 24) u40 40)⟩,⟨Z1304,Z5230,Z1304,Z1304⟩,⟨(R u113 Z2526 113),(R (R Z6296 u24 24) u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3395,(R Z7130 u40 40),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z620 15),(R Z4718 u112 112),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1514,Z5416,Z1514,Z1514⟩,⟨(R u100 Z2692 100),Z6563,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3651,(R Z7251 u82 82),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z766 15),(R Z4904 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u38 Z1929 38),(R Z5690 u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨Z2899,(R Z6772 u40 40),Z2899,Z2899⟩,⟨Z3918,(R (R Z7508 u24 24) u88 88),Z3918,Z3918⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30372 ok30372)
