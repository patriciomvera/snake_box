import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1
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
private def s36418 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3440975) (lf 6789167521225479897124) (lf 57349)) (node (lf 319523) (lf 8043591143241168617488) (lf 972892975481421906) (lf 319523)) (node (lf 113813212455051) (lf 1008919578308886580) (lf 113813212455051) (lf 113813212455051)) (node (lf 131956832239816) (lf 666607517010395144) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 110510650499207) (lf 3506559) (lf 990882085223497764) (lf 110510650499207)) (node (lf 11142328850567594819598) (lf 98964099989528) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 62127843434513) (lf 927853681478058060) (lf 62127843434513) (lf 62127843434513)) (node (lf 9224480056519836713138) (lf 972852292208951304) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9731956877) (lf 10939727912) (lf 1098971775352274986) (lf 9731956877)) (node (lf 1098979476296319124) (lf 7896017197248293535772) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9076798001593970114710) (lf 990868890211549196) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105000128732) (lf 828739304498331660) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14698127515) (lf 981897981551394894) (lf 7248412732) (lf 14698127515)) (node (lf 614467) (lf 123157785034792) (lf 614467) (lf 614467)) (node (lf 9298167940976811278492) (lf 107759388057668) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3375389) (lf 801722102901522452) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335443) (lf 3539287) (lf 9002812838871671652388) (lf 1335443)) (node (lf 1368103) (lf 918813496874467344) (lf 1368103) (lf 1368103)) (node (lf 51132458688581) (lf 1080962874669400116) (lf 51132458688581) (lf 51132458688581)) (node (lf 15772246187) (lf 738665112927502344) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476770955) (lf 1135014318145765392) (lf 945847186716327974) (lf 11476770955)) (node (lf 32439284424723) (lf 109959216431128) (lf 32439284424723) (lf 32439284424723)) (node (lf 1089990970954113218) (lf 9298122896727891165262) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8121147479) (lf 7305577262904345001996) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013756563) (lf 918841538447507508) (lf 1098976173398786098) (lf 12013756563)) (node (lf 1107986675685179542) (lf 8043699236229295472668) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14564376776) (lf 1004423673115541524) (lf 14564376776) (lf 14564376776)) (node (lf 2105567) (lf 9002893890470824935436) (lf 2105567) (lf 2105567))) (node (node (lf 85837127663781805736280076) (lf 1135026963804553306) (lf 9002902928456405270596) (lf 85837127663781805736280076)) (node (lf 1026930679425286276) (lf 1135019264605519912) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1153045214564941984) (lf 990902975072010314) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3211559) (lf 909808493555843092) (lf 3211559) (lf 3211559)))) (node (node (node (lf 10000375941) (lf 3244397) (lf 972867685371576356) (lf 10000375941)) (node (lf 31338833158153) (lf 85764591550488) (lf 31338833158153) (lf 31338833158153)) (node (lf 100344827939109294114947084) (lf 8855355991966666555450) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16175194343) (lf 9002776794681489833992) (lf 16175194343) (lf 16175194343))) (node (node (lf 112710479093899) (lf 13087211544) (lf 1098969576328790054) (lf 112710479093899)) (node (lf 1482805) (lf 123159664312344) (lf 1482805) (lf 1482805)) (node (lf 7852499033) (lf 1135030265761988694) (lf 7852499033) (lf 7852499033)) (node (lf 2056315) (lf 7748371178268217606156) (lf 2056315) (lf 2056315))) (node (node (lf 98966046916740) (lf 1135014320695902262) (lf 909828285167910968) (lf 98966046916740)) (node (lf 33539064487979) (lf 123155772276764) (lf 33539064487979) (lf 33539064487979)) (node (lf 138003407855771) (lf 91266713640998) (lf 138003407855771) (lf 138003407855771)) (node (lf 2105569) (lf 972854492574449676) (lf 2105569) (lf 2105569))) (node (node (lf 270363) (lf 918813493921251344) (lf 9002983993249698086980) (lf 270363)) (node (lf 8486430125394151096454) (lf 15033368616) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925315) (lf 122609640243282) (lf 1925315) (lf 1925315)) (node (lf 3359031) (lf 7748524305053594992660) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208351879) (lf 3506553) (lf 909817290051633188) (lf 11208351879)) (node (lf 8633913991695749628042) (lf 119852807553048) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 100949364644900102929465358) (lf 1008919579651063880) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1657395039200706640) (lf 1098953083654209544) (lf 1657395039200706640) (lf 1657395039200706640))) (node (node (lf 9731956871) (lf 963877533110681628) (lf 990885382684377130) (lf 9731956871)) (node (lf 33538661720085) (lf 819740897712603164) (lf 33538661720085) (lf 33538661720085)) (node (lf 103367511432038939215151126) (lf 74773166686216) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727329366109) (lf 7748398199865981878284) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 48929945329673) (lf 109962102505544) (lf 107757508788284) (lf 48929945329673)) (node (lf 4094124061) (lf 927840484519739432) (lf 4094124061) (lf 4094124061)) (node (lf 8389369885) (lf 115455096930364) (lf 8389369885) (lf 8389369885)) (node (lf 3408145) (lf 9002749779680795328532) (lf 3408145) (lf 3408145))) (node (node (lf 1269911) (lf 9297861653864642740240) (lf 9002956974950468698186) (lf 1269911)) (node (lf 110514274869385) (lf 819754096281436212) (lf 110514274869385) (lf 110514274869385)) (node (lf 15369543845) (lf 6124949611188743929864) (lf 15369543845) (lf 15369543845)) (node (lf 3342661) (lf 9002956945263654748180) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1106053) (lf 3244369) (lf 765702101975515172) (lf 1106053)) (node (lf 1400995) (lf 9297969740255699828752) (lf 1098993765584830546) (lf 1400995)) (node (lf 120410416439435) (lf 8043744285419708792884) (lf 120410416439435) (lf 120410416439435)) (node (lf 16108011720) (lf 666607518889443336) (lf 16108011720) (lf 16108011720))) (node (node (lf 900799099506311300) (lf 734172510832263184) (lf 7969759143044550311974) (lf 900799099506311300)) (node (lf 11745419407) (lf 123157516566552) (lf 11745419407) (lf 11745419407)) (node (lf 62127843385361) (lf 963882478497087564) (lf 62127843385361) (lf 62127843385361)) (node (lf 68727597867061) (lf 9002956938666584981512) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 720655664502898824) (lf 819750800632234030) (lf 97861904072754) (lf 720655664502898824)) (node (lf 1499191) (lf 810733702887145500) (lf 1499191) (lf 1499191)) (node (lf 5973401625) (lf 738671709124853780) (lf 5973401625) (lf 5973401625)) (node (lf 1056879) (lf 945832893065166860) (lf 1056879) (lf 1056879))) (node (node (lf 14698111115) (lf 113262784872526) (lf 990910671452045372) (lf 14698111115)) (node (lf 1663171) (lf 927851479636181032) (lf 1663171) (lf 1663171)) (node (lf 778331) (lf 945864779774967878) (lf 778331) (lf 778331)) (node (lf 3490077) (lf 9002812830075578630164) (lf 3490077) (lf 3490077)))) (node (node (node (lf 872488965) (lf 3490139) (lf 7453313358275015016484) (lf 872488965)) (node (lf 56628540203047) (lf 1008923973939544080) (lf 56628540203047) (lf 56628540203047)) (node (lf 51132458688525) (lf 7600959378354602573878) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389533805) (lf 747672308961034248) (lf 8389533805) (lf 8389533805))) (node (node (lf 11476885643) (lf 98966985670680) (lf 7453367402570055188518) (lf 11476885643)) (node (lf 92487031301390908245950482) (lf 981896874993221656) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 8929206034056095482002) (lf 1080987069696573518) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 7969660049559096819724) (lf 16577880247) (lf 16577880247))) (node (node (lf 1220629) (lf 981891933230809140) (lf 990893079265771576) (lf 1220629)) (node (lf 31339772813337) (lf 9298077833243826683932) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398278219) (lf 891802892548751396) (lf 51133398278219) (lf 51133398278219)) (node (lf 2023663) (lf 7748542315054057996300) (lf 2023663) (lf 2023663))) (node (node (lf 121506572230805) (lf 15033720952) (lf 909834884116725828) (lf 121506572230805)) (node (lf 98530627489893313900199942) (lf 113257751363624) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 843811) (lf 115455096930384) (lf 843811) (lf 843811)) (node (lf 3457321) (lf 990873288056471572) (lf 3457321) (lf 3457321)))) (node (node (node (lf 13221666949) (lf 3441009) (lf 7305793448880598712356) (lf 13221666949)) (node (lf 1400875) (lf 927827290380009496) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 1008923976758116410) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 828737103596027912) (lf 16040911055) (lf 16040911055))) (node (node (lf 112710479093893) (lf 107212853018652) (lf 9003001991155533185062) (lf 112710479093893)) (node (lf 33538661834789) (lf 123159932780568) (lf 33538661834789) (lf 33538661834789)) (node (lf 7852466197) (lf 1135030266030424154) (lf 7852466197) (lf 7852466197)) (node (lf 16980599027) (lf 9002749775282748817420) (lf 16980599027) (lf 16980599027))) (node (node (lf 3691192343) (lf 963877535123947578) (lf 972878680488017976) (lf 3691192343)) (node (lf 102816351084699) (lf 1134992876326813724) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029675162) (lf 909820589593149482) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3227907) (lf 6272631656766815633428) (lf 3227907) (lf 3227907))) (node (node (lf 221207) (lf 123154966183952) (lf 9002920943954426413126) (lf 221207)) (node (lf 44535120453701) (lf 138546787581992) (lf 44535120453701) (lf 44535120453701)) (node (lf 1876069) (lf 990910671653404760) (lf 1876069) (lf 1876069)) (node (lf 3359035) (lf 7748542319452104507412) (lf 3359035) (lf 3359035)))) (node (node (node (lf 13356032135) (lf 3375485) (lf 9002920925262728740900) (lf 13356032135)) (node (lf 4093992973) (lf 138546786926616) (lf 4093992973) (lf 4093992973)) (node (lf 131405532717199) (lf 1008923977697640520) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 7748515291257270468616) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892706443) (lf 1080971123422527516) (lf 882798990822244394) (lf 13892706443)) (node (lf 101716973740197) (lf 927827290380107804) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441748119) (lf 74774039224328) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792889672658419804) (lf 9002776796880513089548) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 84628054144109948558278664) (lf 927853686511222860) (lf 107759387836476) (lf 84628054144109948558278664)) (node (lf 8389107765) (lf 1080962874132037672) (lf 8389107765) (lf 8389107765)) (node (lf 139103322218715) (lf 122610311200828) (lf 139103322218715) (lf 139103322218715)) (node (lf 3522833) (lf 747678907372978196) (lf 3522833) (lf 3522833))) (node (node (lf 999887088542466190) (lf 918813493921382416) (lf 9003002010946742485066) (lf 999887088542466190)) (node (lf 14564270277) (lf 1008916279773954100) (lf 14564270277) (lf 14564270277)) (node (lf 13208400242012120989734) (lf 7231754255613330292744) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3260743) (lf 990873289130475540) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 765702103854563364) (lf 1597573)) (node (lf 2751766533) (lf 1008908580776525840) (lf 2751766533) (lf 2751766533)) (node (lf 8634004080183119200394) (lf 9298122882434240004148) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8255283307) (lf 6567779555349635563528) (lf 8255283307) (lf 8255283307))) (node (node (lf 1138699) (lf 810737552788455440) (lf 7231952430489609371686) (lf 1138699)) (node (lf 1071952929991475342) (lf 123157785034776) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 12396716465226405969936) (lf 9298140910026889052236) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 112434676557187077582389300) (lf 1098953083654602760) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 5570453523) (lf 123158389964846) (lf 1098976173398392882) (lf 5570453523)) (node (lf 101717107957911) (lf 1008908581581832220) (lf 101717107957911) (lf 101717107957911)) (node (lf 8120901705) (lf 81370236289044) (lf 8120901705) (lf 8120901705)) (node (lf 1007711) (lf 1098955282677465100) (lf 1007711) (lf 1007711))) (node (node (lf 33537051025421) (lf 123159664943190) (lf 1098999263142838332) (lf 33537051025421)) (node (lf 6778626117) (lf 109959216431144) (lf 6778626117) (lf 6778626117)) (node (lf 1827035) (lf 990900776048754758) (lf 1827035) (lf 1827035)) (node (lf 3440927) (lf 7453313349478921994260) (lf 3440927) (lf 3440927)))) (node (node (node (lf 4630618117) (lf 3162467) (lf 8117396144929766834212) (lf 4630618117)) (node (lf 819750800901554310) (lf 1008926172962832400) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535388872717) (lf 918834387595395126) (lf 44535388872717) (lf 44535388872717)) (node (lf 1957999) (lf 747672312182259720) (lf 1957999) (lf 1957999))) (node (node (lf 1155085) (lf 112161125400600) (lf 882796793678037030) (lf 1155085)) (node (lf 102816485367955) (lf 1135019264605519896) (lf 102816485367955) (lf 102816485367955)) (node (lf 5973368853) (lf 9298239990318203011150) (lf 5973368853) (lf 5973368853)) (node (lf 1112522164304265398) (lf 6125057699778824273932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 3556974613) (lf 107214464286772) (lf 882806687403638840) (lf 3556974613)) (node (lf 66524279136281) (lf 8043744272225569259548) (lf 66524279136281) (lf 66524279136281)) (node (lf 121510733439179) (lf 1004421475165995044) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067577) (lf 945832893065330700) (lf 8658067577) (lf 8658067577))) (node (node (lf 121506840682637) (lf 131954482544752) (lf 107759387934788) (lf 121506840682637)) (node (lf 118211393167559) (lf 1080981565829988392) (lf 118211393167559) (lf 118211393167559)) (node (lf 1990885) (lf 7248535632) (lf 1990885) (lf 1990885)) (node (lf 3408175) (lf 7453367392674450538516) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617319431) (lf 3539313) (lf 7969876235535350530084) (lf 2617319431)) (node (lf 58827831894059) (lf 85769960259608) (lf 58827831894059) (lf 58827831894059)) (node (lf 112713499443340) (lf 1135030263882940474) (lf 112713499443340) (lf 112713499443340)) (node (lf 1974385) (lf 9002839845076273135624) (lf 1974385) (lf 1974385))) (node (node (lf 918820095555379338) (lf 878300893853155356) (lf 828755793951522858) (lf 918820095555379338)) (node (lf 64324987412517) (lf 131956428636184) (lf 64324987412517) (lf 64324987412517)) (node (lf 7852302357) (lf 138553498501240) (lf 7852302357) (lf 7852302357)) (node (lf 16846315739) (lf 7231871351402665394188) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429642899) (lf 102265521111098) (lf 9002956965054864048184) (lf 14429642899)) (node (lf 102816283967642) (lf 123156979630120) (lf 102816283967642) (lf 102816283967642)) (node (lf 6241869901) (lf 882803389875388466) (lf 6241869901) (lf 6241869901)) (node (lf 3350935) (lf 7231862348601457147924) (lf 3350935) (lf 3350935))) (node (node (lf 778263) (lf 702640709391581200) (lf 972886378411655238) (lf 778263)) (node (lf 44535120453641) (lf 9298059828740921819182) (lf 44535120453641) (lf 44535120453641)) (node (lf 7852564549) (lf 120953527591004) (lf 7852564549) (lf 7852564549)) (node (lf 3506491) (lf 945837291111841812) (lf 3506491) (lf 3506491)))) (node (node (node (lf 22541129293831) (lf 3473789) (lf 1098968476817162276) (lf 22541129293831)) (node (lf 7315365925) (lf 819754091852234776) (lf 7315365925) (lf 7315365925)) (node (lf 1071978770998050958) (lf 981894677983346760) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 9002893888271801679880) (lf 16846332147) (lf 16846332147))) (node (node (lf 7600842263877932630150) (lf 95668450738216) (lf 990885382684540970) (lf 7600842263877932630150)) (node (lf 134702322573477) (lf 1080949679992406044) (lf 134702322573477) (lf 134702322573477)) (node (lf 135804116164807) (lf 882782497342480396) (lf 135804116164807) (lf 135804116164807)) (node (lf 114852565098911132447113276) (lf 9002812825677532119052) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 84628054252200188107194376) (lf 123158993854540) (lf 108858899480636) (lf 84628054252200188107194376)) (node (lf 516151) (lf 918834384642424872) (lf 516151) (lf 516151)) (node (lf 139103053766813) (lf 891820484734795844) (lf 139103053766813) (lf 139103053766813)) (node (lf 3178773) (lf 9002758786880050085908) (lf 3178773) (lf 3178773))) (node (node (lf 10805813393) (lf 79172890591248) (lf 1098993765584617552) (lf 10805813393)) (node (lf 972888033719779464) (lf 7896125296833490157620) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1892519) (lf 9002641686692668473352) (lf 1892519) (lf 1892519)) (node (lf 3195211) (lf 747687702123823140) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 1597575) (lf 3359063) (lf 7231925407792333471780) (lf 1597575)) (node (lf 125356406513826) (lf 900799098364952592) (lf 125356406513826) (lf 125356406513826)) (node (lf 44535388921925) (lf 9298140896832749518900) (lf 44535388921925) (lf 44535388921925)) (node (lf 16040943819) (lf 7305649318299359805448) (lf 16040943819) (lf 16040943819))) (node (node (lf 5033517067) (lf 123156242235408) (lf 828753598149492774) (lf 5033517067)) (node (lf 1974417) (lf 927851479636181016) (lf 1974417) (lf 1974417)) (node (lf 133605361377491) (lf 1135019264605880396) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980596) (lf 6567707499954620760076) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 12013707411) (lf 1135002774548742190) (lf 9002956961756329164850) (lf 12013707411)) (node (lf 135802102669463) (lf 1008916278163341340) (lf 135802102669463) (lf 135802102669463)) (node (lf 123709622509769) (lf 81370236452884) (lf 123709622509769) (lf 123709622509769)) (node (lf 115457138689183988937637950) (lf 7748515293456293724172) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 51131384569869) (lf 1135024766928781398) (lf 7748524331441874059332) (lf 51131384569869)) (node (lf 112713432342661) (lf 981896874993221672) (lf 112713432342661) (lf 112713432342661)) (node (lf 123709890961569) (lf 122609103142986) (lf 123709890961569) (lf 123709890961569)) (node (lf 3195173) (lf 828743702544842772) (lf 3195173) (lf 3195173)))) (node (node (node (lf 9463472261) (lf 3424615) (lf 891802890870947876) (lf 9463472261)) (node (lf 8486322024707295297670) (lf 1135030261064368144) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 59929625468997) (lf 123157517107254) (lf 59929625468997) (lf 59929625468997)) (node (lf 7584210991) (lf 7231889363602151653384) (lf 7584210991) (lf 7584210991))) (node (node (lf 5167620109) (lf 117660831105048) (lf 909818391442309158) (lf 5167620109)) (node (lf 8929061901273753084066) (lf 1080977167783411736) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 7852417093) (lf 981902374564741206) (lf 7852417093) (lf 7852417093)) (node (lf 113643749955258445950812216) (lf 7231862344203410636812) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516339626117) (lf 963877534855512118) (lf 882806689282687032) (lf 99516339626117)) (node (lf 66524279021593) (lf 9298122869240100470812) (lf 66524279021593) (lf 66524279021593)) (node (lf 121510733373595) (lf 1098968476817285156) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249050849) (lf 1098955282677628940) (lf 17249050849) (lf 17249050849))) (node (node (lf 990879889489084564) (lf 702640708586242064) (lf 945863681135755332) (lf 990879889489084564)) (node (lf 118210990497927) (lf 1080983764853276712) (lf 118210990497927) (lf 118210990497927)) (node (lf 1990887) (lf 972892974609006674) (lf 1990887) (lf 1990887)) (node (lf 3195187) (lf 8117450179329202356244) (lf 3195187) (lf 3195187)))) (node (node (node (lf 9597689991) (lf 3408249) (lf 891802891542118436) (lf 9597689991)) (node (lf 837765199679471754) (lf 109955994943512) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1695823) (lf 1008918480139419720) (lf 1695823) (lf 1695823)) (node (lf 1657395039200723052) (lf 945830694041911304) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3154255887) (lf 878304192388087836) (lf 828755797172748330) (lf 3154255887)) (node (lf 64325524332597) (lf 1135039055815114776) (lf 64325524332597) (lf 64325524332597)) (node (lf 12544308438262711091220) (lf 747672311309844488) (lf 12544308438262711091220) (lf 12544308438262711091220)) (node (lf 16846119099) (lf 765688906493804556) (lf 16846119099) (lf 16846119099))) (node (node (lf 963870385950048390) (lf 927851487487967304) (lf 9003002001051137835064) (lf 963870385950048390)) (node (lf 1126002723126591642) (lf 819754091852234792) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 51133398229021) (lf 108858027065404) (lf 51133398229021) (lf 51133398229021)) (node (lf 3326217) (lf 7748371182666264117268) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 7895909104260166680592) (lf 990902974870585418) (lf 1319067)) (node (lf 48933166948361) (lf 1008926174976098350) (lf 48933166948361) (lf 48933166948361)) (node (lf 1876165) (lf 134148204101727) (lf 1876165) (lf 1876165)) (node (lf 3195205) (lf 1098959680724140052) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40134926082057) (lf 3383707) (lf 9002956954059747770404) (lf 40134926082057)) (node (lf 1433647) (lf 963869282075574296) (lf 1433647) (lf 1433647)) (node (lf 62127843434573) (lf 1135030264822464584) (lf 62127843434573) (lf 62127843434573)) (node (lf 16577880243) (lf 909801896888844296) (lf 16577880243) (lf 16577880243))) (node (node (lf 10035389073414974177288) (lf 112161125400616) (lf 8117540263416377835562) (lf 10035389073414974177288)) (node (lf 134702591025301) (lf 1008901984511967260) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002144061571270) (lf 909804096918732812) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1153060609606975708) (lf 7453313345080875483148) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 6107389979) (lf 112158239719491) (lf 111057922768956) (lf 6107389979)) (node (lf 17181376672) (lf 100063611633704) (lf 17181376672) (lf 17181376672)) (node (lf 139103053652125) (lf 945863680263340100) (lf 139103053652125) (lf 139103053652125)) (node (lf 3424537) (lf 7969759133148945661972) (lf 3424537) (lf 3424537))) (node (node (lf 15100813457) (lf 7379508356586416799760) (lf 120953527566416) (lf 15100813457)) (node (lf 99739700883462732043010058) (lf 918833288083767348) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16577781927) (lf 666607515668217864) (lf 16577781927) (lf 16577781927)) (node (lf 3490125) (lf 7969741127546529169444) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 90117) (lf 3490127) (lf 765702100633337892) (lf 90117)) (node (lf 417827) (lf 1008905282241593360) (lf 9002984000946279481426) (lf 417827)) (node (lf 129207314784459) (lf 8855364995867386429492) (lf 129207314784459) (lf 129207314784459)) (node (lf 16108011748) (lf 7748299118475156291592) (lf 16108011748) (lf 16108011748))) (node (node (lf 110510650499205) (lf 3539327) (lf 9003001990056021557284) (lf 110510650499205)) (node (lf 11745452199) (lf 1135006070465789976) (lf 11745452199) (lf 11745452199)) (node (lf 62127843418185) (lf 9298086866831360507980) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007157) (lf 74774039101448) (lf 2007157) (lf 2007157))) (node (node (lf 9731956873) (lf 138549404860456) (lf 828760191998033970) (lf 9731956873)) (node (lf 9002839869819446395028) (lf 8043591149838238384156) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777753) (lf 76973062479884) (lf 1777753) (lf 1777753)) (node (lf 140754468896988) (lf 882782497342455820) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 12550627475) (lf 123159128072270) (lf 134148203872316) (lf 12550627475)) (node (lf 680003) (lf 1080966172666970152) (lf 680003) (lf 680003)) (node (lf 1135028616763637916) (lf 122608700719172) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3391773) (lf 7748434233061047418900) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597587) (lf 3359067) (lf 828752495416639524) (lf 1597587)) (node (lf 30239724216359) (lf 9298077826646756917264) (lf 30239724216359) (lf 30239724216359)) (node (lf 59928551710789) (lf 9298239976024551850036) (lf 59928551710789) (lf 59928551710789)) (node (lf 1126030764498567338) (lf 9002749773083725561864) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13624254603) (lf 89620666875928) (lf 972868784883204134) (lf 13624254603)) (node (lf 63225878470707) (lf 1135017065582231576) (lf 63225878470707) (lf 63225878470707)) (node (lf 981902380672499858) (lf 1008926177123582030) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147447) (lf 7453151215494289850380) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161240211) (lf 963869287243235380) (lf 882806686598266936) (lf 14161240211)) (node (lf 1107986125593821334) (lf 1008918477186629660) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 123159866687688) (lf 81371108990996) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056439) (lf 891789699281633292) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663780156267462668) (lf 1135026965952036954) (lf 909834882237677636) (lf 85837127663780156267462668)) (node (lf 1026932878448541828) (lf 981897974504865832) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1153045214564909216) (lf 111057922941002) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309863) (lf 81369229656084) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3285391) (lf 990882084149493796) (lf 11074117765)) (node (lf 1333096278779019300) (lf 810733698323546136) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 100344827939109294114897932) (lf 918836586618650682) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16175194319) (lf 9002812823478508863496) (lf 16175194319) (lf 16175194319))) (node (node (lf 86321394720901) (lf 138549404860440) (lf 9002956955159259398182) (lf 86321394720901)) (node (lf 33538930286643) (lf 1080981565829988376) (lf 33538930286643) (lf 33538930286643)) (node (lf 6241853461) (lf 1135024762164019286) (lf 6241853461) (lf 6241853461)) (node (lf 8389615707) (lf 7969732107153134878732) (lf 8389615707) (lf 8389615707))) (node (node (lf 810733704834072708) (lf 900827140340645946) (lf 7969903268128231079992) (lf 810733704834072708)) (node (lf 67624059232307) (lf 1135030261869674524) (lf 67624059232307) (lf 67624059232307)) (node (lf 138003407790235) (lf 1098969576328912934) (lf 138003407790235) (lf 138003407790235)) (node (lf 3162371) (lf 9002983962463372509196) (lf 3162371) (lf 3162371))) (node (node (lf 270359) (lf 927820693310210064) (lf 990899677409542212) (lf 270359)) (node (lf 8486466154191170060422) (lf 138553498501160) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1990851) (lf 1098993765584617535) (lf 1990851) (lf 1990851)) (node (lf 3424567) (lf 891794097328144404) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13355835527) (lf 3539321) (lf 7969903257133114802212) (lf 13355835527)) (node (lf 4093992997) (lf 15032713240) (lf 4093992997) (lf 4093992997)) (node (lf 100949364644900102929432590) (lf 927851482454802504) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974511) (lf 7305793433487435923464) (lf 1974511) (lf 1974511))) (node (node (lf 11745239183) (lf 981891931620196380) (lf 93465736609834) (lf 11745239183)) (node (lf 64325524299813) (lf 837755296490520604) (lf 64325524299813) (lf 64325524299813)) (node (lf 103367511432038939215052822) (lf 945830694914506760) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727329366077) (lf 7969759128750899150860) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 48932092846101) (lf 109964249989192) (lf 945863679390810172) (lf 48932092846101)) (node (lf 8389107771) (lf 963869282075574312) (lf 8389107771) (lf 8389107771)) (node (lf 68725718491165) (lf 122609640030268) (lf 68725718491165) (lf 68725718491165)) (node (lf 3440913) (lf 6789149498030877360148) (lf 3440913) (lf 3440913))) (node (node (lf 1269903) (lf 810727101253877776) (lf 972888577434910794) (lf 1269903)) (node (lf 14564270279) (lf 1008908583192444980) (lf 14564270279) (lf 14564270279)) (node (lf 1892455) (lf 6272523563778688778248) (lf 1892455) (lf 1892455)) (node (lf 3162439) (lf 8117540251321749930004) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 7748398213060121411620) (lf 1138821)) (node (lf 1466531) (lf 1008906381753237520) (lf 9003002018643323879512) (lf 1466531)) (node (lf 129207314768011) (lf 1008923976355463220) (lf 129207314768011) (lf 129207314768011)) (node (lf 16107995336) (lf 9002677715489687502856) (lf 16107995336) (lf 16107995336))) (node (node (lf 109960357789828) (lf 878287698908119056) (lf 765703203366191142) (lf 109960357789828)) (node (lf 16040452263) (lf 100063611633688) (lf 16040452263) (lf 16040452263)) (node (lf 12396716465226540220488) (lf 9298122895628379537484) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 8121131109) (lf 972852293551194120) (lf 8121131109) (lf 8121131109))) (node (node (lf 1204243) (lf 837765199141748782) (lf 972875381952970802) (lf 1204243)) (node (lf 93696104730989123407855638) (lf 7527091322972686172188) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 66526426882121) (lf 747678908379611156) (lf 66526426882121) (lf 66526426882121)) (node (lf 1056863) (lf 972854491232043020) (lf 1056863) (lf 1056863))) (node (node (lf 14698373275) (lf 1135020368882270286) (lf 118754504278076) (lf 14698373275)) (node (lf 1728707) (lf 981894675969933352) (lf 1728707) (lf 1728707)) (node (lf 778327) (lf 1004418178912763974) (lf 778327) (lf 778327)) (node (lf 3522845) (lf 828743699323617300) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1409359877) (lf 3277149) (lf 828752496758816804) (lf 1409359877)) (node (lf 88859811084653856798556166) (lf 8855401004873196158992) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551710733) (lf 900819989085880374) (lf 59928551710733) (lf 59928551710733)) (node (lf 7584194637) (lf 747672310303211528) (lf 7584194637) (lf 7584194637))) (node (node (lf 13624369291) (lf 100066497314840) (lf 882796791798988838) (lf 13624369291)) (node (lf 92487031319405306755432466) (lf 123158993141784) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 6241853523) (lf 123159127720014) (lf 6241853523) (lf 6241853523)) (node (lf 16577781975) (lf 8117234002149041668108) (lf 16577781975) (lf 16577781975))) (node (node (lf 1677893651) (lf 123157383241780) (lf 101162318004280) (lf 1677893651)) (node (lf 66524279136309) (lf 7896134290838605381660) (lf 66524279136309) (lf 66524279136309)) (node (lf 104576584825608357357961290) (lf 909817291058266148) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2023647) (lf 8117477196528920117260) (lf 2023647) (lf 2023647))) (node (node (lf 121506572230797) (lf 15033983096) (lf 9002920942854914785348) (lf 121506572230797)) (node (lf 98531217785703672605851654) (lf 1135020364117164072) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 106994141370981130044981282) (lf 122609640030288) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522857) (lf 81371108704276) (lf 3522857) (lf 3522857)))) (node (node (node (lf 13221798021) (lf 3457393) (lf 7453367401470543560740) (lf 13221798021)) (node (lf 3959808043) (lf 963856087935844376) (lf 3959808043) (lf 3959808043)) (node (lf 121509793800333) (lf 1008926175781404730) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 7969822176946659196936) (lf 16040911023) (lf 16040911023))) (node (node (lf 702640716170477700) (lf 783715955829489692) (lf 1098969576329019430) (lf 702640716170477700)) (node (lf 33538661834773) (lf 1080983764853276696) (lf 33538661834773) (lf 33538661834773)) (node (lf 7852499013) (lf 1080983765390327898) (lf 7852499013) (lf 7852499013)) (node (lf 16980599019) (lf 6272640659568023879692) (lf 16980599019) (lf 16980599019))) (node (node (lf 5838675991) (lf 981891933633462330) (lf 990893079265935416) (lf 5838675991)) (node (lf 138001260109995) (lf 810743593928343592) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956933029609626) (lf 1004418177033715754) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3285391) (lf 6567779561946705330196) (lf 3285391) (lf 3285391))) (node (node (lf 221199) (lf 1080943082922508304) (lf 972886377069412422) (lf 221199)) (node (lf 48933166964805) (lf 1008905284254859310) (lf 48933166964805) (lf 48933166964805)) (node (lf 7852630117) (lf 118754504335448) (lf 7852630117) (lf 7852630117)) (node (lf 3391803) (lf 8117477200926966628372) (lf 3391803) (lf 3391803)))) (node (node (node (lf 7305658333200028598407) (lf 3391869) (lf 972867685371740196) (lf 7305658333200028598407)) (node (lf 7315365931) (lf 900815587817930776) (lf 7315365931) (lf 7315365931)) (node (lf 131405532684431) (lf 963880279473832008) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 7969876220142187741192) (lf 7852679219) (lf 7852679219))) (node (node (lf 11745222791) (lf 107212853674012) (lf 882798992701292586) (lf 11745222791)) (node (lf 101716973740181) (lf 963856087935942684) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804250415303) (lf 1098953083654496264) (lf 135804250415303) (lf 135804250415303)) (node (lf 114852675792889672658419772) (lf 801717703512834060) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 84628054252200188107210772) (lf 963882483530252364) (lf 1098986069003108412) (lf 84628054252200188107210772)) (node (lf 68723570810909) (lf 98964099989544) (lf 68723570810909) (lf 68723570810909)) (node (lf 123709890977949) (lf 7248535612) (lf 123709890977949) (lf 123709890977949)) (node (lf 3358995) (lf 7748380189865518874644) (lf 3358995) (lf 3358995))) (node (node (lf 2214830105) (lf 927820693310341136) (lf 1098989367538319434) (lf 2214830105)) (node (lf 119310502109321) (lf 900818889574252596) (lf 119310502109321) (lf 119310502109321)) (node (lf 1958119) (lf 630578719991365640) (lf 1958119) (lf 1958119)) (node (lf 3293511) (lf 9003001981259928535060) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1138823) (lf 3375445) (lf 9002776810074652622884) (lf 1138823)) (node (lf 6778331173) (lf 7527172381168909221904) (lf 6778331173) (lf 6778331173)) (node (lf 8634058123378647646346) (lf 1008926175378751540) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7315742795) (lf 6789140484234552836104) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033271307) (lf 819744752043212816) (lf 828753596270444582) (lf 5033271307)) (node (lf 1433745) (lf 102262634922008) (lf 1433745) (lf 1433745)) (node (lf 1728595) (lf 1080987069562355788) (lf 1728595) (lf 1728595)) (node (lf 139104664576181) (lf 6051198665889813790732) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 82814444134824463330082835) (lf 1080971124630487086) (lf 882803390747803698) (lf 82814444134824463330082835)) (node (lf 135802102669491) (lf 837755300651417628) (lf 135802102669491) (lf 135802102669491)) (node (lf 5973286937) (lf 882786897200971796) (lf 5973286937) (lf 5973286937)) (node (lf 974959) (lf 7305793435686459179020) (lf 974959) (lf 974959))) (node (node (lf 33537050976269) (lf 123159665205334) (lf 134148204101692) (lf 33537050976269)) (node (lf 5167947781) (lf 1135017065582231592) (lf 5167947781) (lf 5167947781)) (node (lf 1827031) (lf 108858899685446) (lf 1827031) (lf 1827031)) (node (lf 3490079) (lf 828743700665794580) (lf 3490079) (lf 3490079)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 828752498637864996) (lf 2483200005)) (node (lf 1035927981531652258) (lf 981863891657768976) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 59929625501773) (lf 1008919578443104310) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584211051) (lf 9002758780282980319240) (lf 7584211051) (lf 7584211051))) (node (node (lf 1946296333) (lf 112163272884248) (lf 9002893904764476096550) (lf 1946296333)) (node (lf 133603213615283) (lf 963883575726948376) (lf 133603213615283) (lf 133603213615283)) (node (lf 6241804357) (lf 1135020364117508174) (lf 6241804357) (lf 6241804357)) (node (lf 66528305946681) (lf 6272631652368769122316) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 3557007381) (lf 837769597188259894) (lf 7748515317645549535288) (lf 3557007381)) (node (lf 31339638497305) (lf 1008923974744850460) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003542139091) (lf 990882084351082532) (lf 138003542139091) (lf 138003542139091)) (node (lf 8658067569) (lf 972854491232206860) (lf 8658067569) (lf 8658067569))) (node (node (lf 121506572181645) (lf 1135039060579942512) (lf 1098986069003206724) (lf 121506572181645)) (node (lf 127007486189767) (lf 117655797940264) (lf 127007486189767) (lf 127007486189767)) (node (lf 1876163) (lf 14966161488) (lf 1876163) (lf 1876163)) (node (lf 3457327) (lf 882786896194338836) (lf 3457327) (lf 3457327)))) (node (node (node (lf 4764803079) (lf 3178869) (lf 8117450188125295378468) (lf 4764803079)) (node (lf 102816082649227) (lf 1134992876326060056) (lf 102816082649227) (lf 102816082649227)) (node (lf 120960038027404) (lf 9298239979323086733370) (lf 120960038027404) (lf 120960038027404)) (node (lf 62129856946257) (lf 882780298319200264) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 918820095354028164) (lf 819744752848519196) (lf 7231952432688632627242) (lf 918820095354028164)) (node (lf 64324987412501) (lf 15033368600) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544308438262711205956) (lf 630578720997998600) (lf 12544308438262711205956) (lf 12544308438262711205956)) (node (lf 16846315707) (lf 747674511205515276) (lf 16846315707) (lf 16846315707))) (node (node (lf 12282159239) (lf 107214866939962) (lf 972878681830260792) (lf 12282159239)) (node (lf 137451504287914) (lf 1080959575597105192) (lf 137451504287914) (lf 137451504287914)) (node (lf 8389369947) (lf 97862910869554) (lf 8389369947) (lf 8389369947)) (node (lf 3178761) (lf 7305649324896429572116) (lf 3178761) (lf 3178761))) (node (node (lf 516111) (lf 6641530507245635469328) (lf 9003002008747719229510) (lf 516111)) (node (lf 48933166964745) (lf 1008918478394589230) (lf 48933166964745) (lf 48933166964745)) (node (lf 7852564517) (lf 122610311331932) (lf 7852564517) (lf 7852564517)) (node (lf 3350935) (lf 972858889278717972) (lf 3350935) (lf 3350935)))) (node (node (node (lf 22541666230281) (lf 3506557) (lf 7969939285930133831716) (lf 22541666230281)) (node (lf 7315169293) (lf 900818886352863256) (lf 7315169293) (lf 7315169293)) (node (lf 1071978770998018190) (lf 9298140907827865796680) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 891787498379329544) (lf 16443662547) (lf 16443662547))) (node (node (lf 1187857) (lf 98966985670696) (lf 93465736773674) (lf 1187857)) (node (lf 134702322573461) (lf 85769960357916) (lf 134702322573461) (lf 134702322573461)) (node (lf 118211661586583) (lf 882782499154460684) (lf 118211661586583) (lf 118211661586583)) (node (lf 114852675792886373586534460) (lf 828739301277106188) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1269787) (lf 123158994116684) (lf 1098987168514752572) (lf 1269787)) (node (lf 516143) (lf 927841584031383592) (lf 516143) (lf 516143)) (node (lf 139103322218701) (lf 909834881834975295) (lf 139103322218701) (lf 139103322218701)) (node (lf 3326229) (lf 6789167512429386874900) (lf 3326229) (lf 3326229))) (node (node (lf 1319069) (lf 1134986279256391696) (lf 990910671452045392) (lf 1319069)) (node (lf 1663051) (lf 8043699249423435006004) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 6051198663690790535176) (lf 16040911047) (lf 16040911047)) (node (lf 3244363) (lf 7231871364596804927524) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 801730898994544676) (lf 1204363)) (node (lf 125355399856260) (lf 9298059812248247402512) (lf 125355399856260) (lf 125355399856260)) (node (lf 51132727140427) (lf 1080987067951743028) (lf 51132727140427) (lf 51132727140427)) (node (lf 16040943787) (lf 738665111048454152) (lf 16040943787) (lf 16040943787))) (node (node (lf 80396297311661228071944203) (lf 123158389719056) (lf 9002839861568947552294) (lf 80396297311661228071944203)) (node (lf 16107552912) (lf 963880277192015896) (lf 16107552912) (lf 16107552912)) (node (lf 120410953375891) (lf 8043744299713359953998) (lf 120410953375891) (lf 120410953375891)) (node (lf 138554908754100) (lf 6789068428839538032652) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 14161191059) (lf 1135014320159031342) (lf 972875383295377458) (lf 14161191059)) (node (lf 828762948696850582) (lf 900805695434719260) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 123159866687688) (lf 945837291984273428) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105595) (lf 7969876222341210996748) (lf 2105595) (lf 2105595))) (node (node (lf 85835946946058649289785356) (lf 123159933378650) (lf 7969885260326791331908) (lf 85835946946058649289785356)) (node (lf 1026932878649893058) (lf 123158993141800) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1153045214564942040) (lf 945866978798223434) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3309861) (lf 9002839851673342902292) (lf 3309861) (lf 3309861)))) (node (node (node (lf 10000343173) (lf 3506535) (lf 909817289648865316) (lf 10000343173)) (node (lf 31338833174565) (lf 1080943083460100112) (lf 31338833174565) (lf 31338833174565)) (node (lf 51132458639373) (lf 1135030263614505014) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960527) (lf 765686708812726280) (lf 7449960527) (lf 7449960527))) (node (node (lf 81000833945388945089052676) (lf 119859854393368) (lf 945847186716491814) (lf 81000833945388945089052676)) (node (lf 8929043885775664726162) (lf 113257751363608) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5570600981) (lf 9298140915524447191126) (lf 5570600981) (lf 5570600981)) (node (lf 13872496543863466033208) (lf 7305649320498383061004) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 810733704834072708) (lf 981891933365026870) (lf 9002893914660080746552) (lf 810733704834072708)) (node (lf 12416639157) (lf 1008926173768138780) (lf 12416639157) (lf 12416639157)) (node (lf 138003542139035) (lf 882796792805621798) (lf 138003542139035) (lf 138003542139035)) (node (lf 2105597) (lf 7969939272735994298380) (lf 2105597) (lf 2105597))) (node (node (lf 990879889489084556) (lf 810727101253746704) (lf 9002956971651933814852) (lf 990879889489084556)) (node (lf 127008023109831) (lf 119854821228584) (lf 127008023109831) (lf 127008023109831)) (node (lf 1892547) (lf 990907373118521426) (lf 1892547) (lf 1892547)) (node (lf 3277107) (lf 882786898073387028) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10134560903) (lf 3424633) (lf 7969885242734605287460) (lf 10134560903)) (node (lf 1053944579064422562) (lf 112155286634520) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 44535523139655) (lf 918844283200045128) (lf 44535523139655) (lf 44535523139655)) (node (lf 1657386792662171728) (lf 972852292208787464) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 5301739535) (lf 900827138327379996) (lf 882798990016872490) (lf 5301739535)) (node (lf 31339638464533) (lf 138546787581976) (lf 31339638464533) (lf 31339638464533)) (node (lf 1761367) (lf 882780300131205128) (lf 1761367) (lf 1761367)) (node (lf 9298289549712696230074) (lf 7231889365801174908940) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 13745439023113) (lf 981894683016511560) (lf 1098979471933669432) (lf 13745439023113)) (node (lf 4094124085) (lf 837768490630152232) (lf 4094124085) (lf 4094124085)) (node (lf 68725718605853) (lf 122609103093820) (lf 68725718605853) (lf 68725718605853)) (node (lf 3440907) (lf 7969732111551181389844) (lf 3440907) (lf 3440907))) (node (node (lf 1319063) (lf 1008892088101863440) (lf 111057922818122) (lf 1319063)) (node (lf 48933703852041) (lf 123156980236334) (lf 48933703852041) (lf 48933703852041)) (node (lf 1876133) (lf 134155384815724) (lf 1876133) (lf 1876133)) (node (lf 3227973) (lf 7969939277134040809492) (lf 3227973) (lf 3227973)))) (node (node (node (lf 79791760533807327459983364) (lf 3408255) (lf 8117540260117842952228) (lf 79791760533807327459983364)) (node (lf 11142112669538808283150) (lf 981883680853491736) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 44535523155985) (lf 1135017065582624840) (lf 44535523155985) (lf 44535523155985)) (node (lf 16846315731) (lf 909801898767892488) (lf 16846315731) (lf 16846315731))) (node (node (lf 10035389081661512728588) (lf 112163272884264) (lf 972870985248866346) (lf 10035389081661512728588)) (node (lf 134702322458773) (lf 7379508363183486566428) (lf 134702322458773) (lf 134702322458773)) (node (lf 8191327264458147414166) (lf 76972189941772) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140754468946164) (lf 828739302619283468) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 10537361555) (lf 112163273244748) (lf 1098989367538040892) (lf 10537361555)) (node (lf 1597507) (lf 1135007169977434152) (lf 1597507) (lf 1597507)) (node (lf 1135030266232520908) (lf 972885278027612228) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3473689) (lf 765693307761541140) (lf 3473689) (lf 3473689))) (node (node (lf 1843361) (lf 7527082309176361648144) (lf 1098999263142838352) (lf 1843361)) (node (lf 99740291179273090748661770) (lf 9298077846437966217268) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15503777959) (lf 7231790284410349322248) (lf 15503777959) (lf 15503777959)) (node (lf 3539277) (lf 8117315080136474017828) (lf 3539277) (lf 3539277)))))) (node (node (node (node (node (lf 90119) (lf 3178833) (lf 7231889378995314442276) (lf 90119)) (node (lf 1351843) (lf 8855247882485865283600) (lf 990907373990936658) (lf 1351843)) (node (lf 120410282221707) (lf 927840487338524724) (lf 120410282221707) (lf 120410282221707)) (node (lf 131956832239816) (lf 7969660047360073564168) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 79174032212100) (lf 95668450910254) (lf 1098968476817391652) (lf 79174032212100)) (node (lf 11745452175) (lf 900819985864507416) (lf 11745452175) (lf 11745452175)) (node (lf 44535388905489) (lf 8043744298613848326220) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121131123) (lf 1098953083654373384) (lf 8121131123) (lf 8121131123))) (node (node (lf 9731940489) (lf 810743601377476654) (lf 9002839868166017318962) (lf 9731940489)) (node (lf 1098977826827436180) (lf 1008905283046899740) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 5973401673) (lf 122604942622732) (lf 5973401673) (lf 5973401673)) (node (lf 1056891) (lf 909804095509331980) (lf 1056891) (lf 1056891))) (node (node (lf 14698111123) (lf 123159128334414) (lf 115455969345596) (lf 14698111123)) (node (lf 1614019) (lf 102262634922024) (lf 1614019) (lf 1614019)) (node (lf 1135030266232406172) (lf 1098986069003329604) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3440925) (lf 7969795161945964691476) (lf 3440925) (lf 3440925)))) (node (node (node (lf 7158066364012550996100) (lf 3391835) (lf 7231952429390097743908) (lf 7158066364012550996100)) (node (lf 30239321546759) (lf 1008919575892967440) (lf 30239321546759) (lf 30239321546759)) (node (lf 42336231399437) (lf 1135006070466347060) (lf 42336231399437) (lf 42336231399437)) (node (lf 7584194667) (lf 6272640657369000624136) (lf 7584194667) (lf 7584194667))) (node (node (lf 11476787339) (lf 107212852920344) (lf 91266713354278) (lf 11476787339)) (node (lf 92484965266054652776169490) (lf 927853678659469336) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1089988771729391762) (lf 981897976518230094) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986667575) (lf 666609716033650700) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 963877534721294388) (lf 101160438956088) (lf 14161436819)) (node (lf 1515577) (lf 8855355975473992138780) (lf 1515577) (lf 1515577)) (node (lf 15034163400) (lf 1098959680724262932) (lf 15034163400) (lf 15034163400)) (node (lf 2056431) (lf 9002902897670079692812) (lf 2056431) (lf 2056431))) (node (node (lf 85837127663781805736230924) (lf 131956429054064) (lf 7748542345840383574084) (lf 85837127663781805736230924)) (node (lf 1630279) (lf 123159127375912) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 122609103372362) (lf 843877) (lf 843877)) (node (lf 3326247) (lf 945837291111677972) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3375473) (lf 90167201726500) (lf 13221601413)) (node (lf 1333096278779019272) (lf 900805692213133336) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 121509793849541) (lf 1008919578711539770) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 828737102253850632) (lf 16040943823) (lf 16040943823))) (node (node (lf 112709673787525) (lf 138551552344088) (lf 972868786225610790) (lf 112709673787525)) (node (lf 31339638579237) (lf 117655797940248) (lf 31339638579237) (lf 31339638579237)) (node (lf 7852466245) (lf 1080987070501879898) (lf 7852466245) (lf 7852466245)) (node (lf 8389615675) (lf 8117306059743079727116) (lf 8389615675) (lf 8389615675))) (node (node (lf 98966516703364) (lf 918841538850160698) (lf 909828287046959160) (lf 98966516703364)) (node (lf 94905178124558541550665754) (lf 1080949680529866780) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 9224371956933029675210) (lf 882798991828877354) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3187075) (lf 990868891083964428) (lf 3187075) (lf 3187075))) (node (node (lf 270351) (lf 963849490866044944) (lf 9003002007648207601732) (lf 270351)) (node (lf 8486466157489704943750) (lf 131949449314344) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990819) (lf 1098993765584724050) (lf 1990819) (lf 1990819)) (node (lf 3506487) (lf 9002902902068126203924) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11208417415) (lf 3187075) (lf 8117477209723059650596) (lf 11208417415)) (node (lf 2885984269) (lf 131948911853592) (lf 2885984269) (lf 2885984269)) (node (lf 131405532717255) (lf 9298086864632337252424) (lf 131405532717255) (lf 131405532717255)) (node (lf 2105585) (lf 7453367386077380771848) (lf 2105585) (lf 2105585))) (node (node (lf 13892722831) (lf 123156242333724) (lf 1098971775351881770) (lf 13892722831)) (node (lf 64325524299797) (lf 900805692213231644) (lf 64325524299797) (lf 64325524299797)) (node (lf 119311441748167) (lf 972852292678778888) (lf 119311441748167) (lf 119311441748167)) (node (lf 68727329235005) (lf 8117333081340843999244) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 48932092846089) (lf 1135017068199903304) (lf 972885277557686332) (lf 48932092846089)) (node (lf 68723570860061) (lf 981883680853491752) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492372788972978204) (lf 118753631862844) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3457297) (lf 747678906030800916) (lf 3457297) (lf 3457297))) (node (node (lf 1826971) (lf 819734300642836496) (lf 9002983996548232970314) (lf 1826971)) (node (lf 119310502125705) (lf 837768494790950964) (lf 119310502125705) (lf 119310502125705)) (node (lf 7986798663) (lf 6789032397843495747592) (lf 7986798663) (lf 7986798663)) (node (lf 3211591) (lf 972858890620960788) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1204357) (lf 3227987) (lf 7969759141945038684196) (lf 1204357)) (node (lf 1351717) (lf 8855256889685120040976) (lf 1098997064119713880) (lf 1351717)) (node (lf 8634058124478226456770) (lf 8855401024664405458996) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1925227) (lf 6125057697579801018376) (lf 1925227) (lf 1925227))) (node (node (lf 109960827576454) (lf 89619861667856) (lf 801731997163995174) (lf 109960827576454)) (node (lf 96218744414351) (lf 1135007169977434136) (lf 96218744414351) (lf 96218744414351)) (node (lf 12396576851988690042896) (lf 1008926176989364300) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121131061) (lf 9002983960264349253640) (lf 8121131061) (lf 8121131061))) (node (node (lf 3422724115) (lf 918841538044854318) (lf 990889780730888242) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 7896026204447548293148) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106505241) (lf 801722103908155412) (lf 48934106505241) (lf 48934106505241)) (node (lf 1007735) (lf 990868890009960460) (lf 1007735) (lf 1007735))) (node (node (lf 8043618171440365453450) (lf 981902377450422358) (lf 1098997064119550012) (lf 8043618171440365453450)) (node (lf 1613893) (lf 123158724673576) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 972886377539240006) (lf 778319) (lf 778319)) (node (lf 3359007) (lf 7231952420594004721684) (lf 3359007) (lf 3359007)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 7748461263454904713252) (lf 2483101701)) (node (lf 88859811120682653817520134) (lf 963849493148254224) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 51132727140421) (lf 9298059833138968330294) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389501005) (lf 7969741112153366380552) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624500363) (lf 102265520603160) (lf 7748515307749944885286) (lf 13624500363)) (node (lf 102816619602099) (lf 1080976068271767576) (lf 102816619602099) (lf 102816619602099)) (node (lf 5973368901) (lf 1135030265225117774) (lf 5973368901) (lf 5973368901)) (node (lf 16577781943) (lf 666609717912698892) (lf 16577781943) (lf 16577781943))) (node (node (lf 29139004497941) (lf 123158390014004) (lf 1098979471933276216) (lf 29139004497941)) (node (lf 31339772715033) (lf 1008919576698273820) (lf 31339772715033) (lf 31339772715033)) (node (lf 104576584825608357357961242) (lf 945846088077295652) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1958111) (lf 909804097791148044) (lf 1958111) (lf 1958111))) (node (node (lf 88521223348365) (lf 138553498820732) (lf 972885277557784644) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 981902372551442472) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892581) (lf 118753631862864) (lf 1892581) (lf 1892581)) (node (lf 3391789) (lf 1098959680723976212) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7231862348606289805445) (lf 3482023) (lf 882795692287361060) (lf 7231862348606289805445)) (node (lf 3959775243) (lf 123155771523096) (lf 3959775243) (lf 3959775243)) (node (lf 120960038027460) (lf 1080987068354396218) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040714415) (lf 8117396129536604045320) (lf 16040714415) (lf 16040714415))) (node (node (lf 7526974222789667537028) (lf 878297595318222876) (lf 801734196187250730) (lf 7526974222789667537028)) (node (lf 64325524299827) (lf 119854821228568) (lf 64325524299827) (lf 64325524299827)) (node (lf 6241689621) (lf 131956428701808) (lf 6241689621) (lf 6241689621)) (node (lf 16980599003) (lf 6789149493632830849036) (lf 16980599003) (lf 16980599003))) (node (node (lf 5838921751) (lf 123157785894970) (lf 101162318168120) (lf 5838921751)) (node (lf 138001260109979) (lf 918829986595848232) (lf 138001260109979) (lf 138001260109979)) (node (lf 9224371956382669815962) (lf 93465736896554) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3293443) (lf 6789140490831622602772) (lf 3293443) (lf 3293443))) (node (node (lf 778267) (lf 79172890460176) (lf 1098987168514834502) (lf 778267)) (node (lf 40136939708425) (lf 810743598491795502) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693637) (lf 122610042896472) (lf 7315693637) (lf 7315693637)) (node (lf 3440955) (lf 909808495837659156) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1122313) (lf 3416479) (lf 990882084149657636) (lf 1122313)) (node (lf 7315218445) (lf 918829986595848216) (lf 7315218445) (lf 7315218445)) (node (lf 1071978770998051014) (lf 9298122893429356281928) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 8117450172732132589576) (lf 7718199347) (lf 7718199347))) (node (node (lf 13892706439) (lf 1134996726765027356) (lf 891806191956049962) (lf 13892706439)) (node (lf 134702591025331) (lf 981870486713860124) (lf 134702591025331) (lf 134702591025331)) (node (lf 119311441649815) (lf 666609717040283660) (lf 119311441649815) (lf 119311441649815)) (node (lf 114852675792889672658288700) (lf 7231925394598193938444) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 84628054252196339615170568) (lf 981896879892283468) (lf 108857020432444) (lf 84628054252196339615170568)) (node (lf 8389107741) (lf 1135006070465789992) (lf 8389107741) (lf 8389107741)) (node (lf 139103053766861) (lf 134148203995196) (lf 139103053766861) (lf 139103053766861)) (node (lf 3424531) (lf 7969741118750436147220) (lf 3424531) (lf 3424531))) (node (node (lf 2214830097) (lf 123154966315024) (lf 972892974139195472) (lf 2214830097)) (node (lf 13490495625) (lf 9298059832039456702516) (lf 13490495625) (lf 13490495625)) (node (lf 2023655) (lf 7969624018563054534664) (lf 2023655) (lf 2023655)) (node (lf 3342663) (lf 1098959680724369428) (lf 3342663) (lf 3342663))))) (node (node (node (node (lf 1204359) (lf 3391829) (lf 6789203550022498926628) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 8043681215233716191248) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8634058124478159274122) (lf 8855419039062914973748) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7315742763) (lf 738665109706276872) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033287691) (lf 837759150552727568) (lf 7969822193439333613606) (lf 5033287691)) (node (lf 1974447) (lf 1135009369000722456) (lf 1974447) (lf 1974447)) (node (lf 6107619411) (lf 123158993502284) (lf 6107619411) (lf 6107619411)) (node (lf 139104664461493) (lf 6124985642184786214924) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 10134659219) (lf 95668451344430) (lf 9002893911361545863218) (lf 10134659219)) (node (lf 101717107859607) (lf 7527172387765978988572) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 891794096455729172) (lf 8120901657) (lf 8120901657)) (node (lf 974943) (lf 7453367388276404027404) (lf 974943) (lf 974943))) (node (node (lf 51129237020685) (lf 117660831383638) (lf 7453376426261984362564) (lf 51129237020685)) (node (lf 97926681079912863791333380) (lf 927853678659469352) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1827023) (lf 1098987168514957382) (lf 1827023) (lf 1827023)) (node (lf 3522847) (lf 7748461254658811691028) (lf 3522847) (lf 3522847)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 9002839860469435924516) (lf 4630683653)) (node (lf 1035923583015338118) (lf 1080987065535823888) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 51132727140365) (lf 9298122883533751631926) (lf 51132727140365) (lf 51132727140365)) (node (lf 7584211047) (lf 6789167505832317108232) (lf 7584211047) (lf 7584211047))) (node (node (lf 42333143965709) (lf 113262784528408) (lf 891803991053746214) (lf 42333143965709)) (node (lf 102816619585683) (lf 981897974504865816) (lf 102816619585683) (lf 102816619585683)) (node (lf 7852499027) (lf 1008926177660452950) (lf 7852499027) (lf 7852499027)) (node (lf 13872528070710259515480) (lf 6789140486433576091660) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 83417800140907063963435012) (lf 918841538581725238) (lf 7969876246530466807864) (lf 83417800140907063963435012)) (node (lf 66524279119913) (lf 8855401011470265925660) (lf 66524279119913) (lf 66524279119913)) (node (lf 121510733439131) (lf 1004423674189283364) (lf 121510733439131) (lf 121510733439131)) (node (lf 8658034801) (lf 990868890010124300) (lf 8658034801) (lf 8658034801))) (node (node (lf 720662262378037388) (lf 138549404860536) (lf 7969939303522319876164) (lf 720662262378037388)) (node (lf 113812943986823) (lf 1135024762163740712) (lf 113812943986823) (lf 113812943986823)) (node (lf 1876131) (lf 134148203872319) (lf 1876131) (lf 1876131)) (node (lf 3522863) (lf 7748515297854340235284) (lf 3522863) (lf 3522863)))) (node (node (node (lf 4764852231) (lf 3252619) (lf 882795694166409252) (lf 4764852231)) (node (lf 129205167055019) (lf 98959536488472) (lf 129205167055019) (lf 129205167055019)) (node (lf 990904631520952460) (lf 1135009369001230394) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 70926084186193) (lf 891787497708158984) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 918820095555379332) (lf 878301993364799516) (lf 7305739408983605051434) (lf 918820095555379332)) (node (lf 33538930286629) (lf 138553498501144) (lf 33538930286629) (lf 33538930286629)) (node (lf 12544200349672228290580) (lf 666607518017028104) (lf 12544200349672228290580) (lf 12544200349672228290580)) (node (lf 16846250203) (lf 9002758782482003574796) (lf 16846250203) (lf 16846250203))) (node (node (lf 14429642887) (lf 1135014320964337722) (lf 9002983986652628320312) (lf 14429642887)) (node (lf 137451504287898) (lf 95665565057064) (lf 137451504287898) (lf 137451504287898)) (node (lf 6241869853) (lf 97863783407666) (lf 6241869853) (lf 6241869853)) (node (lf 3211529) (lf 7453223277486374420500) (lf 3211529) (lf 3211529))) (node (node (lf 778255) (lf 7379400270195359711248) (lf 1098987168515063878) (lf 778255)) (node (lf 48933703852101) (lf 1008919577906233390) (lf 48933703852101) (lf 48933703852101)) (node (lf 6778560549) (lf 1098999263142862940) (lf 6778560549) (lf 6778560549)) (node (lf 3547567) (lf 990873288056635412) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852274697) (lf 3539325) (lf 8117513238520078680100) (lf 40133852274697)) (node (lf 7315365901) (lf 918833285130780696) (lf 7315365901) (lf 7315365901)) (node (lf 8781650092016033906830) (lf 1080987069293920328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 7969885227341442498568) (lf 16443662515) (lf 16443662515))) (node (node (lf 44531361882121) (lf 107214463729704) (lf 945849387484594218) (lf 44531361882121)) (node (lf 101716973625493) (lf 1134992876326158364) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804116164759) (lf 1004410478438940684) (lf 135804116164759) (lf 135804116164759)) (node (lf 139105067245789) (lf 7231952416195958210572) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 3959660571) (lf 1080976073842098252) (lf 111056043720764) (lf 3959660571)) (node (lf 1515681) (lf 123157516566568) (lf 1515681) (lf 1515681)) (node (lf 123709890863261) (lf 909834883244310596) (lf 123709890863261) (lf 123709890863261)) (node (lf 3375385) (lf 765693304540315668) (lf 3375385) (lf 3375385))) (node (node (lf 15100813469) (lf 1008901983706660880) (lf 118754504278096) (lf 15100813469)) (node (lf 50033081294923) (lf 1008918478797242420) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 6272559592575707807752) (lf 16040911015) (lf 16040911015)) (node (lf 3342667) (lf 7305658340891777351716) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 7969795170742057713700) (lf 1335435)) (node (lf 1026919682161262724) (lf 7600977371862391160848) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59928820162635) (lf 123157382889524) (lf 59928820162635) (lf 59928820162635)) (node (lf 16846250187) (lf 7969732104954111623176) (lf 16846250187) (lf 16846250187))) (node (node (lf 9597722763) (lf 107212048367632) (lf 882796790993616934) (lf 9597722763)) (node (lf 1466419) (lf 981894675969933336) (lf 1466419) (lf 1466419)) (node (lf 133605092909203) (lf 1008923978100293710) (lf 133605092909203) (lf 133605092909203)) (node (lf 134706416615604) (lf 666609714691473420) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 12013723795) (lf 878301994975412276) (lf 9002983983354093436978) (lf 12013723795)) (node (lf 1107986675685277862) (lf 9298059818845317169180) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 123159866687688) (lf 972858889748545556) (lf 123159866687688) (lf 123159866687688)) (node (lf 2105591) (lf 8117450174931155845132) (lf 2105591) (lf 2105591))) (node (node (lf 85837127537679366701088780) (lf 123159933640794) (lf 8117459212916736180292) (lf 85837127537679366701088780)) (node (lf 918844288368394372) (lf 1080976068271767592) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976714764448) (lf 1004418179181199434) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3326245) (lf 882786895388966932) (lf 3326245) (lf 3326245)))) (node (node (node (lf 11074084997) (lf 3539303) (lf 90165322678308) (lf 11074084997)) (node (lf 22542605918217) (lf 9298239956233342550032) (lf 22542605918217) (lf 22542605918217)) (node (lf 59928551661581) (lf 1135007169977974838) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449731119) (lf 7969759126551875895304) (lf 7449731119) (lf 7449731119))) (node (node (lf 86321394720907) (lf 15033720856) (lf 972868784883367974) (lf 86321394720907)) (node (lf 8929061900174174208146) (lf 1135020364117164056) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 7852417045) (lf 1080987070233444438) (lf 7852417045) (lf 7852417045)) (node (lf 13872528070710259286072) (lf 7453223273088327909388) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 85771907383428) (lf 123157517459510) (lf 7969885253729721565240) (lf 85771907383428)) (node (lf 12416630964) (lf 981870488727535644) (lf 12416630964) (lf 12416630964)) (node (lf 138003407855819) (lf 91265841102886) (lf 138003407855819) (lf 138003407855819)) (node (lf 17248952545) (lf 945832894810177548) (lf 17248952545) (lf 17248952545))) (node (node (lf 990878240020267148) (lf 837748699420622864) (lf 8117540277710028996676) (lf 990878240020267148)) (node (lf 118211393151111) (lf 1135026961187029032) (lf 118211393151111) (lf 118211393151111)) (node (lf 1892515) (lf 1004423677276291154) (lf 1892515) (lf 1892515)) (node (lf 3309875) (lf 9002893894868871446548) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208302727) (lf 3449251) (lf 891802893421166628) (lf 11208302727)) (node (lf 1053937981793255562) (lf 113254932480024) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 61028331806795) (lf 7896134315027861192776) (lf 61028331806795) (lf 61028331806795)) (node (lf 13577380161132323242064) (lf 990866690986704904) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5301985295) (lf 918841536836894748) (lf 93463857561642) (lf 5301985295)) (node (lf 64325255864357) (lf 783712100156768284) (lf 64325255864357) (lf 64325255864357)) (node (lf 48934106587207) (lf 891787499385962504) (lf 48934106587207) (lf 48934106587207)) (node (lf 2072701) (lf 7305676342096147333132) (lf 2072701) (lf 2072701))) (node (node (lf 18143619751945) (lf 123158725419080) (lf 891820483057057852) (lf 18143619751945)) (node (lf 33539064504349) (lf 900818886352863272) (lf 33539064504349) (lf 33539064504349)) (node (lf 8389369933) (lf 6375997500) (lf 8389369933) (lf 8389369933)) (node (lf 3326221) (lf 8117306064141126238228) (lf 3326221) (lf 3326221))) (node (node (lf 1319055) (lf 8855139796094808195088) (lf 1098989367538090058) (lf 1319055)) (node (lf 119310502125765) (lf 1135030263077634094) (lf 119310502125765) (lf 119310502125765)) (node (lf 16443547845) (lf 5460866824533992112136) (lf 16443547845) (lf 16443547845)) (node (lf 3260741) (lf 8117513229723985657876) (lf 3260741) (lf 3260741)))) (node (node (node (lf 79791760605864921497911300) (lf 3441023) (lf 972867686713983012) (lf 79791760605864921497911300)) (node (lf 11142328850567594852390) (lf 123157382332440) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 62127843434569) (lf 8043708269816829296716) (lf 62127843434569) (lf 62127843434569)) (node (lf 16846315699) (lf 9002920909869565952008) (lf 16846315699) (lf 16846315699))) (node (node (lf 10035389081661512728584) (lf 119859854393384) (lf 990885383758381098) (lf 10035389081661512728584)) (node (lf 828761849185206420) (lf 7527082315773431414812) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 9076798002144061571222) (lf 945832893937762316) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1153060609606975708) (lf 7969822179145682452492) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10537361547) (lf 1135019269370642508) (lf 118753162035260) (lf 10537361547)) (node (lf 565315) (lf 918836583665713192) (lf 565315) (lf 565315)) (node (lf 1008927827197264028) (lf 990899676537126980) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3490073) (lf 801722101559345172) (lf 3490073) (lf 3490073))) (node (node (lf 1335331) (lf 7600869285471334072336) (lf 134148204101712) (lf 1335331)) (node (lf 120410416455883) (lf 7896134304032744914996) (lf 120410416455883) (lf 120410416455883)) (node (lf 16175128777) (lf 7305577260705321746440) (lf 16175128777) (lf 16175128777)) (node (lf 3359055) (lf 747687705345048612) (lf 3359055) (lf 3359055)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3211601) (lf 7305676355290286866468) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 810727105817378832) (lf 9003002015344788996178) (lf 1368227)) (node (lf 129207314800843) (lf 9298086853637220974644) (lf 129207314800843) (lf 129207314800843)) (node (lf 15436906696) (lf 8117233999950018412552) (lf 15436906696) (lf 15436906696))) (node (node (lf 900799099506311300) (lf 15033720899) (lf 765703200144965670) (lf 900799099506311300)) (node (lf 16040452267) (lf 918834384642424856) (lf 16040452267) (lf 16040452267)) (node (lf 62127843418129) (lf 1008923977966075980) (lf 62127843418129) (lf 62127843418129)) (node (lf 8389599349) (lf 8117513223126915891208) (lf 8389599349) (lf 8389599349))) (node (node (lf 10805715085) (lf 878300895061114926) (lf 882803388063383602) (lf 10805715085)) (node (lf 1098979476296204436) (lf 8855247889082935050268) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 8120901719) (lf 1098955282677751820) (lf 8120901719) (lf 8120901719)) (node (lf 1056887) (lf 76971183144972) (lf 1056887) (lf 1056887))) (node (node (lf 12550627467) (lf 113260637388878) (lf 1098993765584617532) (lf 12550627467)) (node (lf 1630403) (lf 918844280247222312) (lf 1630403) (lf 1630403)) (node (lf 1826911) (lf 108858027147334) (lf 1826911) (lf 1826911)) (node (lf 3473693) (lf 801722104780570644) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1089541) (lf 3440987) (lf 7305739405685070168100) (lf 1089541)) (node (lf 56628540153895) (lf 8043744265628499492880) (lf 56628540153895) (lf 56628540153895)) (node (lf 59929625469003) (lf 1008908583326662710) (lf 59929625469003) (lf 59929625469003)) (node (lf 68727060930637) (lf 6567788562548890320904) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624270987) (lf 95668450738200) (lf 1098969576328626214) (lf 13624270987)) (node (lf 92487031319406406334308386) (lf 963882476215304216) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1089990970752647314) (lf 9298140911126400680014) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 7748299120674179547148) (lf 16577880279) (lf 16577880279))) (node (node (lf 7748434236364146507923) (lf 981883685752750132) (lf 972878680487854136) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 918820093944234012) (lf 31339772813353) (lf 31339772813353)) (node (lf 1794139) (lf 882795693293994020) (lf 1794139) (lf 1794139)) (node (lf 2056415) (lf 909804095912099852) (lf 2056415) (lf 2056415))) (node (node (lf 86322065875085) (lf 131956429316208) (lf 8117477227315245695044) (lf 86322065875085)) (node (lf 98531217821735768226848834) (lf 1080977167783411752) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 876647) (lf 1098989367538212938) (lf 876647) (lf 876647)) (node (lf 3375401) (lf 972858889278554132) (lf 3375401) (lf 3375401)))) (node (node (node (lf 11074183301) (lf 3408241) (lf 1098968476816998436) (lf 11074183301)) (node (lf 1333096278779002888) (lf 918820090991050776) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 112713566560397) (lf 927843785873408058) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 7231952413996934955016) (lf 16040943791) (lf 16040943791))) (node (node (lf 112710479126669) (lf 89620666974236) (lf 9002983976757023670310) (lf 112710479126669)) (node (lf 64325255864371) (lf 1135024762163740696) (lf 64325255864371) (lf 64325255864371)) (node (lf 5973254165) (lf 123159933026394) (lf 5973254165) (lf 5973254165)) (node (lf 8255135803) (lf 738667311950757900) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 927848738104918074) (lf 945857082321141816) (lf 1237015)) (node (lf 94905178124558541550600218) (lf 9298239962830412316700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8191345281055680184474) (lf 891806191083634730) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3219847) (lf 1098955282677858316) (lf 3219847) (lf 3219847))) (node (node (lf 778273) (lf 981863889643962384) (lf 1098986069003436100) (lf 778273)) (node (lf 1646665) (lf 1135039055815114792) (lf 1646665) (lf 1646665)) (node (lf 8929278100447367282850) (lf 1099000918718709842) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522871) (lf 909808493958610964) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13355901063) (lf 3219847) (lf 909817291930681380) (lf 13355901063)) (node (lf 7315218469) (lf 8053391384) (lf 7315218469) (lf 7315218469)) (node (lf 113813078204559) (lf 8043744296414825070664) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 882780299124572168) (lf 1990771) (lf 1990771))) (node (node (lf 11745222795) (lf 123158389817372) (lf 7305793452179133595690) (lf 11745222795)) (node (lf 64324987297813) (lf 918820090991149084) (lf 64324987297813) (lf 64324987297813)) (node (lf 135804250415315) (lf 990866691188293640) (lf 135804250415315) (lf 135804250415315)) (node (lf 68726792364093) (lf 765688909715030028) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 84626873552489231146975240) (lf 1135017070347386952) (lf 990899676335603772) (lf 84626873552489231146975240)) (node (lf 4094074909) (lf 123157382332456) (lf 4094074909) (lf 4094074909)) (node (lf 123709890977997) (lf 122610042732604) (lf 123709890977997) (lf 123709890977997)) (node (lf 3490065) (lf 7231871355800711905300) (lf 3490065) (lf 3490065))) (node (node (lf 1237135) (lf 837748699420753936) (lf 990902975944425546) (lf 1237135)) (node (lf 13490512009) (lf 7600959377255090946100) (lf 13490512009) (lf 13490512009)) (node (lf 6912794663) (lf 630578718649188360) (lf 6912794663) (lf 6912794663)) (node (lf 3227975) (lf 9002983966861419020308) (lf 3227975) (lf 3227975))))) (node (node (node (node (lf 1335429) (lf 3277139) (lf 8117333094534983532580) (lf 1335429)) (node (lf 3557105701) (lf 819734305072136208) (lf 1098999263142969436) (lf 3557105701)) (node (lf 8043708269824413548682) (lf 963869284357554228) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449976939) (lf 6272631650169745866760) (lf 7449976939) (lf 7449976939))) (node (node (lf 109960827576452) (lf 783715955024183312) (lf 828753594928267302) (lf 109960827576452)) (node (lf 131403384971407) (lf 918836583665713176) (lf 131403384971407) (lf 131403384971407)) (node (lf 101553901283135817486237712) (lf 981896877006602316) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8389566517) (lf 9003001974662858768392) (lf 8389566517) (lf 8389566517))) (node (node (lf 5570207763) (lf 123156980588590) (lf 97863783120946) (lf 5570207763)) (node (lf 101717107957927) (lf 7527109337371195686940) (lf 101717107957927) (lf 101717107957927)) (node (lf 66526426882073) (lf 828743701672427540) (lf 66526426882073) (lf 66526426882073)) (node (lf 1007727) (lf 76973062193164) (lf 1007727) (lf 1007727))) (node (node (lf 1286173) (lf 981902379597906006) (lf 120953527566396) (lf 1286173)) (node (lf 5167980613) (lf 1080973869248479272) (lf 5167980613) (lf 5167980613)) (node (lf 1843423) (lf 1004421477447696454) (lf 1843423) (lf 1843423)) (node (lf 3408159) (lf 7305739396888977145876) (lf 3408159) (lf 3408159)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 7969822192339821985828) (lf 4630585349)) (node (lf 127005338427527) (lf 9298122862643030704144) (lf 127005338427527) (lf 127005338427527)) (node (lf 59928820162629) (lf 1008918478931460150) (lf 59928820162629) (lf 59928820162629)) (node (lf 110016824881924623630630988) (lf 8117315064743311228936) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7453250302387237781643) (lf 107214866432024) (lf 7969876236634862157862) (lf 7453250302387237781643)) (node (lf 133602945179827) (lf 112158239719448) (lf 133602945179827) (lf 133602945179827)) (node (lf 7852466259) (lf 1080977168320561230) (lf 7852466259) (lf 7852466259)) (node (lf 16577650871) (lf 9002677717688710758412) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946361877) (lf 98966986227764) (lf 7453367412465659838520) (lf 1946361877)) (node (lf 66524279136297) (lf 927827293198991388) (lf 66524279136297) (lf 66524279136297)) (node (lf 104576584825608357357895706) (lf 972867685841567780) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058960071049438) (lf 9002920912068589207564) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 121506840682645) (lf 138553499082876) (lf 990899676335702084) (lf 121506840682645)) (node (lf 98531217821735768159698950) (lf 123159664312360) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925349) (lf 120952655151184) (lf 1925349) (lf 1925349)) (node (lf 3359023) (lf 7305793440084505690132) (lf 3359023) (lf 3359023)))) (node (node (node (lf 1105927) (lf 3506545) (lf 7748515306650433257508) (lf 1105927)) (node (lf 7181131819) (lf 1080949679992307736) (lf 7181131819) (lf 7181131819)) (node (lf 990904631520952460) (lf 123157785542714) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8855513644349823500462) (lf 828737105475076104) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 918813498284261508) (lf 810737553593761820) (lf 801734199408476202) (lf 918813498284261508)) (node (lf 29140480991253) (lf 1135026961187029016) (lf 29140480991253) (lf 29140480991253)) (node (lf 7852498965) (lf 1135039062526099568) (lf 7852498965) (lf 7852498965)) (node (lf 16980598971) (lf 747674507984289804) (lf 16980598971) (lf 16980598971))) (node (node (lf 12282159251) (lf 123158390063162) (lf 1098979471933440056) (lf 12282159251)) (node (lf 138001260044443) (lf 927837185984806952) (lf 138001260044443) (lf 138001260044443)) (node (lf 1810525) (lf 1098971775352168490) (lf 1810525) (lf 1810525)) (node (lf 3326211) (lf 738671706776043540) (lf 3326211) (lf 3326211))) (node (node (lf 188431) (lf 1134986279256260624) (lf 9002956972751445442630) (lf 188431)) (node (lf 48933703852103) (lf 900815591039369262) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693605) (lf 1098997064119607384) (lf 7315693605) (lf 7315693605)) (node (lf 3473723) (lf 9002920916466635718676) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13745036271623) (lf 3441021) (lf 90167201890340) (lf 13745036271623)) (node (lf 4093943821) (lf 123156979630104) (lf 4093943821) (lf 4093943821)) (node (lf 999912930287337614) (lf 1008926176720928840) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 882780301003620360) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892968591) (lf 1135014318951071772) (lf 909820590465564714) (lf 13892968591)) (node (lf 99517816152213) (lf 123155771621404) (lf 99517816152213) (lf 99517816152213)) (node (lf 135804250415255) (lf 738667311078342668) (lf 135804250415255) (lf 135804250415255)) (node (lf 114852675792889672121417788) (lf 801717706734059532) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 84628054252200188107210760) (lf 981896882039767116) (lf 972886377069330492) (lf 84628054252200188107210760)) (node (lf 516155) (lf 900819985864507432) (lf 516155) (lf 516155)) (node (lf 121510733389981) (lf 134155384815676) (lf 121510733389981) (lf 121510733389981)) (node (lf 3490067) (lf 747678909252026388) (lf 3490067) (lf 3490067))) (node (node (lf 2214797329) (lf 1080943082922639376) (lf 115455969345616) (lf 2214797329)) (node (lf 14564270217) (lf 7600977391653600460852) (lf 14564270217) (lf 14564270217)) (node (lf 1892551) (lf 630578721870413832) (lf 1892551) (lf 1892551)) (node (lf 3162443) (lf 6272640672762163413028) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 801730897652367396) (lf 1335431)) (node (lf 98967120789636) (lf 1008916277358034960) (lf 98967120789636) (lf 98967120789636)) (node (lf 1679437) (lf 981883682867068980) (lf 1679437) (lf 1679437)) (node (lf 7181262891) (lf 7231862342004387381256) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033385995) (lf 918841536031588368) (lf 8117396146029278461990) (lf 5033385995)) (node (lf 16174669969) (lf 918844280247222296) (lf 16174669969) (lf 16174669969)) (node (lf 102158438020456222074355730) (lf 1135030265090900044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 138554908754148) (lf 6272559594774731063308) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10403094675) (lf 107214061633582) (lf 1098976173398556722) (lf 10403094675)) (node (lf 135802102669479) (lf 7600959364060951412764) (lf 135802102669479) (lf 135802102669479)) (node (lf 66526426767385) (lf 909808494965243924) (lf 66526426767385) (lf 66526426767385)) (node (lf 909407) (lf 882782498147827724) (lf 909407) (lf 909407))) (node (node (lf 51131384569877) (lf 1135024764781297750) (lf 891820483728162884) (lf 51131384569877)) (node (lf 125907840344261) (lf 963882476215304232) (lf 125907840344261) (lf 125907840344261)) (node (lf 141302345474265) (lf 111057050402890) (lf 141302345474265) (lf 141302345474265)) (node (lf 3178789) (lf 8117396136133673811988) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 882795691481989156) (lf 4630814725)) (node (lf 1035927981061849222) (lf 123154966970384) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 59928820162573) (lf 1008926175512969270) (lf 59928820162573) (lf 59928820162573)) (node (lf 7584211023) (lf 765686707470549000) (lf 7584211023) (lf 7584211023))) (node (node (lf 5167521805) (lf 117658683621400) (lf 909818389563260966) (lf 5167521805)) (node (lf 6863008549520194945170) (lf 123159127375896) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 6241804309) (lf 8855419057754612645974) (lf 6241804309) (lf 6241804309)) (node (lf 13872528070710259515448) (lf 738667308729532428) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 99516339626131) (lf 927848737836482614) (lf 8117450199120411656248) (lf 99516339626131)) (node (lf 66524279119897) (lf 963856090218020892) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003542139083) (lf 90167202013220) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249050865) (lf 76973062357004) (lf 17249050865) (lf 17249050865))) (node (node (lf 8117288054694580748428) (lf 138551552344184) (lf 8117513256112264724548) (lf 8117288054694580748428)) (node (lf 127008023060679) (lf 123159932780584) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925351) (lf 134148203995216) (lf 1925351) (lf 1925351)) (node (lf 3162419) (lf 7969876226739257507860) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4765048839) (lf 3375481) (lf 9002893903664964468772) (lf 4765048839)) (node (lf 129205167022219) (lf 100059182333976) (lf 129205167022219) (lf 129205167022219)) (node (lf 120960037978252) (lf 8043699260418551283784) (lf 120960037978252) (lf 120960037978252)) (node (lf 13577380161132323242064) (lf 74772159889416) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1171471) (lf 837759151358033948) (lf 8117396148228301717546) (lf 1171471)) (node (lf 33538930286613) (lf 131949449314328) (lf 33538930286613) (lf 33538930286613)) (node (lf 12544308438262711205908) (lf 738665112055087112) (lf 12544308438262711205908) (lf 12544308438262711205908)) (node (lf 16846250171) (lf 6789167508031340363788) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429905047) (lf 918844288233209928) (lf 990893080339775544) (lf 14429905047)) (node (lf 137451504222362) (lf 1135002771930857512) (lf 137451504222362) (lf 137451504222362)) (node (lf 68725718605901) (lf 107758515421244) (lf 68725718605901) (lf 68725718605901)) (node (lf 3293449) (lf 738671708118220820) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614215221262) (lf 7526974222785304559632) (lf 945866977925791818) (lf 86441664369572614215221262)) (node (lf 44535120437257) (lf 927837188803641390) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007269) (lf 1099000919389798492) (lf 2007269) (lf 2007269)) (node (lf 3178821) (lf 81371108868116) (lf 3178821) (lf 3178821)))) (node (node (node (lf 40134926016521) (lf 3359103) (lf 945846088949710884) (lf 40134926016521)) (node (lf 1351139264657915916) (lf 927840484519739416) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 44535523156041) (lf 123158725066824) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880275) (lf 9002902895471056437256) (lf 16577880275) (lf 16577880275))) (node (node (lf 10035172900632860393480) (lf 102265520603176) (lf 9002956957358282653738) (lf 10035172900632860393480)) (node (lf 134702591025317) (lf 7527055294175667142684) (lf 134702591025317) (lf 134702591025317)) (node (lf 135804116066455) (lf 891789698409218060) (lf 135804116066455) (lf 135804116066455)) (node (lf 141304224719069) (lf 7305739392490930634764) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6107144219) (lf 112161125761100) (lf 990902974870536252) (lf 6107144219)) (node (lf 2105529) (lf 1080963973643681832) (lf 2105529) (lf 2105529)) (node (lf 139103322218653) (lf 107758515519556) (lf 139103322218653) (lf 139103322218653)) (node (lf 3408153) (lf 765693305882492948) (lf 3408153) (lf 3408153))) (node (node (lf 1319057) (lf 783705508053106704) (lf 1098997064119550032) (lf 1319057)) (node (lf 99740291233317385855918146) (lf 8855355988668131672116) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16577781959) (lf 6789068426640514777096) (lf 16577781959) (lf 16577781959)) (node (lf 3391821) (lf 747687703466000420) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 8117369123332002562084) (lf 1597579)) (node (lf 1026919682161262724) (lf 1008918476381323280) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 44535388921869) (lf 1135030263480287284) (lf 44535388921869) (lf 44535388921869)) (node (lf 16846250155) (lf 8117306057544056471560) (lf 16846250155) (lf 16846250155))) (node (node (lf 10403029131) (lf 1134996725959720976) (lf 91264834306086) (lf 10403029131)) (node (lf 32439284441139) (lf 123158724673560) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361344659) (lf 963883578008715342) (lf 133605361344659) (lf 133605361344659)) (node (lf 138554908639412) (lf 7231790286609372577804) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 14161207443) (lf 837768497676632116) (lf 9003001997752602951730) (lf 14161207443)) (node (lf 1107986675685277846) (lf 7896125283639350624284) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 15034163414) (lf 990873288258060308) (lf 15034163414) (lf 15034163414)) (node (lf 2105583) (lf 882782500026875916) (lf 2105583) (lf 2105583))) (node (node (lf 85837127663781805736280084) (lf 119859854639194) (lf 891820485607211076) (lf 85837127663781805736280084)) (node (lf 8412634141899923931268) (lf 112158239719464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191840) (lf 972888576562495562) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3162407) (lf 891794094777925652) (lf 3162407) (lf 3162407)))) (node (node (node (lf 13221568645) (lf 3178861) (lf 945846087204700196) (lf 13221568645)) (node (lf 31338833174537) (lf 1134986279257047056) (lf 31338833174537) (lf 31338833174537)) (node (lf 59929625468941) (lf 1008916280176607290) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194347) (lf 765686710691774472) (lf 16175194347) (lf 16175194347))) (node (node (lf 112709673787531) (lf 15033983000) (lf 91266713518118) (lf 112709673787531)) (node (lf 8929061901273685835922) (lf 981902372551442456) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 6241853509) (lf 123159664590934) (lf 6241853509) (lf 6241853509)) (node (lf 13872528070710125068344) (lf 738667310071709708) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 98966516703378) (lf 123158390030390) (lf 891813888537444408) (lf 98966516703378)) (node (lf 1531963) (lf 1080987066341130268) (lf 1531963) (lf 1531963)) (node (lf 120410684874907) (lf 972868785353195558) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105585) (lf 9002956940865608237068) (lf 2105585) (lf 2105585))) (node (node (lf 990879889489035404) (lf 900799095143333904) (lf 972885278900027460) (lf 990879889489035404)) (node (lf 8486466157489772093634) (lf 131956428636200) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1990891) (lf 115455969452114) (lf 1990891) (lf 1990891)) (node (lf 3326259) (lf 891794095449096212) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355786375) (lf 3473785) (lf 9002902910864219226148) (lf 13355786375)) (node (lf 1053944578863022218) (lf 117653515862040) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 61028197556295) (lf 8043708267617806041160) (lf 61028197556295) (lf 61028197556295)) (node (lf 1657395039200723024) (lf 74774038937608) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 9731956875) (lf 927848736091652124) (lf 972870983906459690) (lf 9731956875)) (node (lf 64325255864341) (lf 810733698323644444) (lf 64325255864341) (lf 64325255864341)) (node (lf 103366625961301253300994070) (lf 909801897895477256) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 68727732084797) (lf 765688907835981836) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 31337759285257) (lf 123158725681224) (lf 909834881834975292) (lf 31337759285257)) (node (lf 68723570860085) (lf 918833285130780712) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241755165) (lf 14965932092) (lf 6241755165) (lf 6241755165)) (node (lf 3375377) (lf 738671709997269012) (lf 3375377) (lf 3375377))) (node (node (lf 1826977) (lf 702640714760290320) (lf 8117513259410799607882) (lf 1826977)) (node (lf 13490512069) (lf 1008906384169156660) (lf 13490512069) (lf 13490512069)) (node (lf 16443547813) (lf 6051162634893771505672) (lf 16443547813) (lf 16443547813)) (node (lf 3293509) (lf 945837292856688660) (lf 3293509) (lf 3293509)))) (node (node (node (lf 79791760605869319544422404) (lf 3473791) (lf 9002983975657512042532) (lf 79791760605869319544422404)) (node (lf 11142328850567594852366) (lf 1080962874132037656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 44535523123217) (lf 1008919579919499340) (lf 44535523123217) (lf 44535523123217)) (node (lf 16309182643) (lf 945830694042075144) (lf 16309182643) (lf 16309182643))) (node (node (lf 10035389081661512712200) (lf 15033720872) (lf 9003001993354556440618) (lf 10035389081661512712200)) (node (lf 1098979476296319140) (lf 7600869292068403839004) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798002144061472918) (lf 972854491702034444) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140754468946140) (lf 8117396131735627300876) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12550643867) (lf 963883583041880142) (lf 120952453726268) (lf 12550643867)) (node (lf 581699) (lf 927843783054671912) (lf 581699) (lf 581699)) (node (lf 1135030266232520860) (lf 1004423676336767044) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3522841) (lf 7231925398996240449556) (lf 3522841) (lf 3522841))) (node (node (lf 303139) (lf 7896017190651223769104) (lf 8117540285406610391122) (lf 303139)) (node (lf 129206509478091) (lf 8043708256622689763380) (lf 129206509478091) (lf 129206509478091)) (node (lf 16175112393) (lf 7453151213295266594824) (lf 16175112393) (lf 16175112393)) (node (lf 3408207) (lf 9002758795676143108132) (lf 3408207) (lf 3408207)))))))
set_option maxRecDepth 524288 in
private def p36418 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x175c30185b90d31207e417881e8f8721743e150c382fe06d27b5cf6b21854d5614c8a06a6a70a14052825ca6a34af43d350af80d217ec1e240e781d6039c01250ad802216cc10d4f6d9eda12bc26484c51f693db67b684bd09723eda7b6cfdb09a246d2252c38b09493d9e7b390af09a23db27b3c4c9098a3d9a7b5d3511ed613448565351897a12e47b3534f840a17c49198009046d4d3625e91b68f171f543c5534b82f21b1c24a852ca6931b3c1a9425584aa0d4a1d0c03f07414d1e2f88606a68b14542838ac08c7f190431f85c690b7217442d53438be2180a9a0c05d267f00ec042533d884610f479752f98bc24be299dcfbd238212c48dd53399fd6471425d9206894b19fc25253378b261aac1db84fea1873dc486184bb2165461e7d69187097645aa252c12509494cd61c486210b8d4cce020808ea6632b4c5e08073146d49b6022926c874711141d1532f80960e8a996c11b094d4cae008801901094ca601d813d264f005404253258b26163c28f4187857e0094129818706ad4c8e38f86fea643017411b531f8b22164c250531d8bf217d439742a984060aa298dc38b0236129298cc6cf06a94a6639b9298a62f1cec1bc5015871612923abc82d0ead1cae3959014a62b00ec0455313a34246ac22d91b2a47b081c2f882328f5f48f43d7531181b20a02987c1f10af24c2a986c6cf06ad4c2e0bf81ba8c971884056825e8c8f192c32385c68b471cf42d15309946e02cc5a05307967a02cc51953058a2e31a2286c50f0a1a31da981ca5101662732980d30126063c742118f44a6074c0498184211e3d4c0e21393019e5a3cac21c8f14a5ff10d4218841f234d4bf639986ec885310a421291c28fbf20b43ef421d8bc2012c10e52fb8cca198c39742178086085a3b9c7d30ee54be6025821aa5ef3a1c74784b91cd94bd62db85b90db54bce2d785b10db548a62fd9228a5e304cc0cf52ef83ce0a42117c725045e0a42238c58f01ca11c2976c74125d707ec1bc52e98e821682973c73b0dfd4b9631c837301b209fa971c86b10da211a970c6390c52197296cc20505f64b6296fc37d085e17341ca52dd886203d450f52d78e824b5a3dbc8650f6d4b6e314862b192d4b66023821ca5af163c0fd85a2a5ab03940845091a122090411f8ff2a123424411e9024a5a74b4c2e985cf238d4b4e82a85cb20ad4b4696791b10ba247f2967c5cb0b9a46ca966c12509510c2e1b8830aa59700bc1ca807b0eab1d543ec52c9805e0e5211ac20700d20a2c11a52c7861e48a2962d1ad087a3cca961c0a3081d4b060c0817d081d4afe2c9922f004a05ec0f452bd90f21eba3c1c86d0f054aee351929e8ffb48f43fe40d58d961b242e340d181a2002c06a52b9840e08d295bc0a3082148a610392289e4f3c9c8d892ad23453c9e793842508463cda793d1db087a3c9a95ac23d20dd39e67338e83084639e2959c5d70c054ac636685710dfd4abe0bb852ea55b10ac2118f16a55718e41118280a48f16540779246a553028c20952a7a54e46c421d8f36a54f10e421f8f16a54b3cd48fc843d235d4a8e2ed92a18086086a94fc371044618e414081cf06194a76020924b00494a6e36b92998c7e1cba94bc5910db21cba0dfc67f024a0aea0dec1bd03b206fa94ac5e700ae0eb2949c07d0f331e643aac8670ea94a468179153251f09c4893528d820a0212945d1270bb640bc1389152a5131b3c39752878e6e1be2942c6cd0df14a0e40c88790ee94a063a287d6a4ff00e408280cea4fb032c0d381ad03d1210642a8840a4f709e407992798ca20a6a93bc105019549d62da85af04b949ce3578157063d1fbe3f788650fad49c6009800b011149be2e185b124db112c1d1526b8d5e055c27e5269808a0e7a933c14b0d4249960b792638d7a49863be882f10c1497e1f7808ca4bb0dc40a486a3061a1af492dc7c110f2215a92cc6cd0a9105162ed8218827f0514006813e811f0284065408d811e002404652578b1e168a929c38924a54956925813aa4a718840568410a4a30e141f483a0a49f0284141825ca49b04ec00d924b020e032a925c117022a07a2924c4f70d61491e3268470a48b165432684748e0709ac807439d870a0e72380c7010e361c0a3d2c59508e11d463a887a4a4871e8c3f5c82d0fd54906141829aa47f1c6432f8877247b21e4422523b90ca1fba3f1c38507451d163a287e2a46f0e142f083a2901f0e1491b47e58e8e1fc23a5c74b101d1eee3a587ba8e8f1d1c3f25239840a0bd410b47b9870a0e823d0c7a110ce1ee291bc5dd074548d639a86b88437081410d479f90ca1e7a919c2050bb6086a10fc205043d48c610285db043d1d964268764a45f05440aa8024a45b054c0a78024a4571b340c08548a45301a411b41d383a6072c36283470dde1f2443c8868a44f02941428260a44b0bac08c82ba8d3f02cc07b469b8d3e16c434d522383b607840dd522182fa06042095103887a457a80ac1a9035e07a2163c1dd03c606ea162d15905c640c2161c2c322060b1c82382c522210b0e80a82d905860b54810521f92de487624a896aa4371c6c882c17f06a90b1e16382dd202d440e8819015a20a0b341719014a20b40d41649104a207408c88182d12259486623e8c7ea42f121423b8a24a42b120c23c8c60a423011490852138082050a908c4470745) (ReplayFast.packedGroup 6 0x3c3a972c24925c94f760ba86c5068d4f6e39e85a0a7b30e3c8d153d78bba1ee29eac24b068d4f4e03a80fca7a301141ce53cf8e7215cc9b753cd82de1de43b153cb8f3a1f829e4c6c707ea14ba9e3d22d0641118e06e846290a3214407d53c58db215329e1c12f02d54f06352814d09c54dde31b9376a77f010406653bd8f0a4eee3bc816aa773062c2a553b78f061e3a43ac6ef0f171e2c43a53b584e63b7a9d9cee304e643ea9d8c1790a5d4ebe06b80e504fe18f460253ad8be24eae02e92b8a6234c4454053a98be24ae29d3c14b02dd4d565f5848526a94e969b68168a74706042a553a18c6e11829cfc5fb07854e76314865aa737078c08453998d8614ba9cbc54f0ad6305c36184950dde14ac9cac7d310e54e4e9c786eea7230ff42a5538f8e1e19629c6c3fd248d4e2e362886b0c72092c9b3c845257a1f249b3827e83a71b1437781d310d24af413f538983ea15d42d053878d861ccc377887310e21f4c421852f0cb20fcc3188470a70b0ff49c1c18b0db2152a9c0c3b108dd4ab661281fb25ae2a042d092ad0a3207ac2b3937f181e305c3c0882326c94dfe2b38c1702ee1986097819e8cb71984384865aa6fb01cc540537b8ad616829bcc0d701c62f3431c824b04fd4dae2bb936aa6ef036c23053758bae181a9b9c17503414dc605180d2a6df07e42d0536d8f061dda9b5c1f50b414da6957808aa6cf072c1a3536582ee1b0c24a852ca6c718dc32f53618be24c829afc5ef0c0d4d6607e88510cbd4d2e361852ca6774b8c37753118296303a974c83d10714b860fa9256a597011c91852c988ae11441fe857ea577052c0b552af80b2016c0f452ad8a9e1682953c74d0f194a960eb8836a53303ec32e88518ed2214293ec64308e5499e01c80cb24bb004c042524f876213fa926c03d2461220e092867f0579061e105818691030104926487f808249f243ec20726b121ee1be92ca90f30cbc95d48778a1e499a436cf6d267521ae39992e090cf0cc492e4865a54e4a9234fc1ed0d3d21762c4934a885310ac21448558d964a621d1c389074521361b993109097163c974482f86fa4b22416c589255d20a620e92ac8fab082492742a584060a9213fc37304fd0e9e1bf83a6875b0dfc1d6430d86e20c32116c201045908ae100822a85030dcc140427b86e609ea1fdc38107f509f61b9827c842b07fc10a42ab84060aaa153c203054d0e561be839487530dfc1d443ab86fe0eaa1d7c37f075d125e1c184968a5f162429744618b1a1182295c5890a551dbe3ea876e8f8f1f543e347b58faa1ed23d5c7d50f551dfe3ea877e8ed31f543b441d7905e075a089c82f0225205e41788168f1320bc3c447f9905e1fe2401c82f10051f4e41788288ecf20bc3b3477d905e1df2003c7d3000d1e763e9879c8ebb1f4c3ae47598fa61d623dfc7d30f7d1d36416874c9087213442547b3909a1eca3d4c84d0f5120c642e88308eb721743ad481d90ba207241ec86d10d520964368824902b21b440a47f790da1fda3e5c86d0f951eb643687ac906721e4419476b90f21daa3a7c8790e9d208e43c8822903321e440c47c990f21f223e0c8790f8120ae421882a9013215440447f390aa1fca403c867100d1e4e43287928e8721943a1471990fe1c6241dc8830e3120e643d8718906f220438c483590fa1c62419c8770e3117a641e85e8906320e42f44795907617a22d5c8330b551e4e41885aa8f2320dc2d5478d906a16aa0ebc79303ad1dbe3ca81d68edb1e440eb476b8f1a075a089c76f02251d6e3b681128e9f1dac089409b8eb6026a003c74f000d1d363a680068e931d2400347438e86001a9a9c0490fc50d161b78344868f0dbc1a3452d8b1214b2270c58b09c1137e2c584de89c7162c27144638b1a118a90cc48324310fe61c083f887ef0e041fb533584124d4a1d0c385074149662c892588b47163c2d153238e4a4c8a990c207264149b61c2926ca65f0e14997532d84124cd2987c0c7261d4b1e1c5932c845f17ec9634217840a085a075c0eb045d4b061c492c0a5870e2496152cd8cfe4b32954c389255105161028144a56f0e2495b529586fe4a52937c04524dd49a61c29268a4a31764928522b8ae248aa91cc04724710866102821888eb165423a42598412096212ec20904b9096e104825aa4230e24908439f870a0e7a2a2c5910a890e6e1c2839a882b0e2420a440f8712103a206c38908194896105922488df1654237446d8b2a11b2239c59508e512861c584a0846f081c11b4233840e08ca11cc2070471097e104825ea44f082491342b784160ada15dc20b057512a61c584a889470e2c2514231840e08c21e1c387078514062c9850089ff164c27f44fd8b2613f215fc20b057d0ae610582b8857b082c15e4261841209821e2c38707890f061c383c0877f0e1c1df441187121042209c3890825129e1c584a689f3164c27c44fb8b2613ea2cfc58f0b3d15362c8854c8a9316442a445478b22151a2a5c5910a9548861c492208b3b163c2ce459b8b1e166a2d0c58f0b4142be1c390aea63f0e2c98f464b8412192a96cc5df25b10876102821ca4d7164c93541bf841606fa9aec049101d04ee01d932702754d6e2eb86988ef321743bc419b83da02cc34f81cb03354d662f88236846b17ec11a478f8f1e075a7b8cf671ee2431c26390b2a6af)) (q (ReplayFast.packedGroup 6 0x50fe06f80e10049500e39c9402a87b05d43628344a87707ec425543983ea167aa1bc1f924ad50d6352814d06194f761b6824b27b950ce0a586a109c121d61b28874a53b0284104929ca60b393c0b08f98a5b71a8c186450da5b6333c3168c928a1714345698a9f0a162b02286c50d260a32faa18c6290de550be0ab8500a85b1a8435c542b82f606d2a14d3010852469c21e91e6823f048c08f81e8a84f28dc23d8caaa84b05fc0f4540f81da190ca07542382fe0d5aa10c1810806152a9fbc07527ed4aae12e86452555507e6668a37090232aaa0ec64d01de11ca612c14d1849506e0248140a83328dc655847f18ed505e0bf9318a82b19d434e4c219842062c9dc83568c17078c99a83568c1318242d6860aa81700e406553fd80ea05ba9e6c6c30ddd4ef63be87c4a7774ef40d247d18fa2067a9d7c7230d521abc98d8548a72f053c18d539182ae13fa9c3c30b0f8e20ea0e9c24b03a54df61c583890a8d3096352830a984310140c4854a983b0ff46074c1797d605ba607c71b0e3e152c602c1e30f492fe63c581a08fa31e243e8487582ea1b1443a81a097d71de43b64be58f161bb25e6c04101952dae0bb852c9613078c2a54a8182964eda497c1bd058e06ec4978108940f07d49ed492f807602049fc43f387e62c2460e81f510950fce5b58a0705322c245b58a0703e24e1c5fc892f184211e460e8c050b1e4dac0728c2507e60d8c5f2829325da05fc0f4833d06220d541a887250dae11c4056825c87e724bc584938717f2308460e936b184a189c3998b6b140e11e460280e509062fac96b936b184a15ac60b86c30a9e1bbc437881d0a0614645408c0f092a052c9cb84df07e60e942374b6ba70e2fe4584892f090e12146108c1d17d607d42d185030a322a0460781ef029602dc14a92ed179a0c945b580d926fa4f3407b5387961215d460e537fa49605029bcc03b255e00929b6d18d1f4e13448b2535580764cee9578084a55b00fc1ce52ab8c421e925f0c6cd27212c26584892f17c207dc14c8c21255a02c460e92ed0e824b5c2d083250a06153c95593cf0ad22fe460b848302ee2fac28c8a81181e07ac097814b277a0672955cbe116124ab460e821716d6040408282930e8224bc0fb85a125ae4bb42c7829918423094955836d0c522fe472f9045090611e411e8beb180a42941f1923d062a160c237853903d14c4672f90a5047a4112956cbe1053230840fb8b09125e3074976874125ae168419285030a9e4ab49e7856917f2305c05c847902ee301496a8a8100da07ac097817126da0672956c299184230941b6862925562fe405c8f0ea5570a646108c250c520db43a0892f03ee16842a78567255a305c5f5817708fa4e1c6024be19612281c5f092ab18492f8660e81fb125e2f84610873f183a4b5c0f68295179a2dac1b980d90b4215a42b9937d182e2fe434f858902ee4d543af876b0a324c42955d2ab03f63072955cbe118421cfc95585a118394aae5f08c210e7e0a545e680d906da02cc5b58379064a07b42a78c1d25ae140c9be869f0ec61d8454087790f0605bc0e481a097c307b44978487091230745fc8beb03f64bb43a092d70b4215cc2b383250a0614642a78c25182e2a04607812f26ca052c9dd8826926300ec0a0492fa676502c9bf829918424cec49780c717f218ac10b810505262f3431c8b6b184a21ac741918120de2114131823d257a09f2497d33b28164dfc1498bcd0532308499d81f1184a21ac3998629108e20f44978109183a4ff43a08c170b421b0c2a786ef1e6e09bc926906e925f4dfc14c8c2105262f344358847107a211495e86290e660dcc5b5933b03e224c449780d703c60b1c06f80e126f24ebc95581b50a9e2f941248be106ae0d4415a86c1004a1bbc023826904c63afa9fec1810ad606ea99dcb0927fa2fe460e933b0e724dfca0a81070b4215a460b854f24ae040405c8299184218ac32d85031092213c40e87f9088611041c783f307ea2fac602851908de2a0460783a50296125426f5415a7fa2fe458480b9150204fc0978ea4a82716bc2df869ca823177c10c53b984ba096431093b8a7fb4dfc99d93cf183949d69188219001649d299dcb09184a4cec5fc8c2506da18b48c0533ba6762c241b693fca677153c584937f183a159c60b86c306da0a4c14c8bcd184218a4399933b10d5503e1da8472a81b099c86e54078d96097a9bfd37f280e502e9b58c1ca80f30949bf81f3280e30743a092d70b4215d40d9856b17f21a6c316926f9fae47f426884bd236247bc022926f073a502628c84a0a80f4dfc0f98c25140e30743a085a10aea2fe405b862d1e6d50162eb869ca80715cc2d0537fa6fe309439d8a07161202cc0f68b6b183a07ec2d0937d0a9e15a407f8c170ec205dc3c18a81280304bc0ce537f940e2c2405981ed06da3c1c068940118421cfc14a8bcd01b203ec3b08783183a07ec2d0854f26fe2a02a00c36d0c5246029ffc1f50aea4f6a07ec1ef00e603f29fec56122fd4dae39c936aa7f7030c95f52ab8c724aac3d7865ca7f305ec0be8024a7ef05240b753f5830206ea9f9c7690ff54fc6339931a8fff20943ff530d82fe4c329f7c5dd0d394fb638e87230dfd4fae353872ea7d30fd431e8460a7cf1b4c1aa86798cf21cba9f2c63d04fd4f8e0f9930aa7c31b5c1ab53df86da) (q (ReplayFast.packedGroup 6 0x4f320d1c1a3038206920e1c7250e3e533a0b8c6bf10c21df40b6c171038605b2ae6c0010729572e0328236ab93220c19155c7a0aa3b1c2129066ab8b29945e2850f1761570e2b686f8ab7756ec6665065a0ca419c82a84212101570603492b8ab7f18a43158ba0a4c71a8c93193f6ab7b01443aa55af9c3656bc82655bb8a2a2b42adcc06709da0f0aadbc00b0026022a952c6a302924a92adac05d00b60c8aa83c0092a0d56ce211882eab63388c1e6905eab5f0f3482c55ad80a61d52ad5c01b01954eee0f593ba8953047c25455a98d461af2832d06520a6109c8255065884610e48324755805e1d52ad3c3e700be53ba3aac07d0eaa20baad2c449256d5456a8a86bcab47216c4244f059e0a108c7814ebd9d7a412c2158eb89d7b10f42118ebcab431094787559f8142033a0a1c1b3028556768e391eb084a3d1aacdc039019d56660f881b4ab2f2e743168bc6ab2b017c1e055938cd60434155559184f208aaac7c10d2a81563641988570d71562e054825caa430e0ca9054a78a1e529aabfc6a72afd50c63999430a7ef07bc9fb4c218db230829c5c3632715555e9a29556ab130414a0553e981ba4fa29e4c17927914d962aa9364ab071754ac154518d4e5142a1ec36528794dee0fa937aa84315bca104be18ada2f8212ac6d704a9212e0fb884aab0f00f4919558581ca49f2915c5912455560e01b8394a6e301142239370ab0314c4209557f8b8a170c9178025077213fa497c1f1125d55f620080e908dd0f9602f83e526294e463579390aaf7175c1f79346aaf317ac2f6872eaaef19d4176869ca9c317c4a7054778bb251daabac6a3061555ce2b58a06aae306042a4556f83ea1672ab6c2db05be388a8cdc5bb0b66180273ace7507ae0f448cd4e759cea0f24735556b8c321052ab4c56f094d559e03181e8a42f485c50f847f18fd5596ab28a350906287aab2c489090a324aab1d5631f0a0b247ad556385c20b2c80e556183e203840f454d7a9ae0b3c1739116a9af535c7ec555f85d606e2aaec679057922e62ca80e503d122de45b88b90b8d556eaad8439084645daaadd167084e457aaacc58b197d555e5698509197d555631080ad0af215c420955538c8a171a60ec56707fa30742d081d903ba152c39287a4aaa318a4399865caa9f07ec2ce554d8cea1a5aaa5c0ab0a72104aaa4c0a104bd551e38f87250df155160f880c725a9550e0f98378a65f178499755418cd60aa2a9fc6750d3154f6a16881910ad544e23c8ba48bbf177ca89553b8bbe54caa9cc6fb0afd54de00d8414aa6b0f1c3dc5533807a086aa98c039020a0222a97c2f7043954b63ed88410c5d54ae1759502aa530bac08c952780820502a92c0a104b91e660288798a9ff53fc53e552380ba4a3601c928c9bb701143dc4d6f9bb6375c3738d6ea8e3010ca385521822219b43c8551f808e086aa8ec01b001604f2a8dc45b2a21546601d93270281545e058844eaa2b216c41a551385ee0862a88c0570bce0eaaa87c7f329a1015602a874290ef0ce443b550d8c26109c29483f6aa1716442ca9509815a188420a55078026032aa82c5910b2a103c206800b0b5e1f8aa81c119028154065268ac90ab62b529f2c0dd27c9043e0878669254d53fe2878c0aa9fb164c2c894faa63f19cc98f54fb8236128a966c38b259953e61738214a9ef1ce42bb9438a9eb1b640c58356a73f01a49cf52898e6e4a229cdc1d92735524ea498a36a9e7015c11554d58be253529c3c6a3270d53c61328e3ea9df17bc1e054ed8b7e097aa75c26f1cbd53a63668544a9cf1aac2e354e58b6e4ae2a71c6210825538614192b8a9bf002c12e54dd8af606042c254db8af61614a6cc1810a99535e1688f80a9a3024c30994d0a9ab0c3c11b54d38d9e1beaa68c42b07f5533e34a86faa85f1abca17541585e650520a1c0410286006c06954cd8a624b1a112c201044a089c9535491a92220daa44c44929111e4615587bf0f21532e02094c9823604f2a63c5af298b16fc34b54c38bae1a5a3a8c7510fc1530620b80d2a97f1e7c11554bd87de1482a5dc00d0036033aa5cc013019d52de006801b019952d62d885b90c0d20863b78821286552ce2f092a0a9631f941fd54af80121ee2a56c67320294f2e10a93cb072952ae2df8260a9531fac3c654a7829650b4a52d26102d5528e29884a0a943014c03f549f8b7e1a62a4ec621015a0982a4dc81f106d525ea4b8c86a933185c1fd5497992a143c555549580121f8aa49c50f145152462c680dd03ad523e90b8c6108f6285a1f0c3e10741523600980cca91717649a954898a624aa2a43c05f078552161f48608a9071774936548187d20e6aa3fc6730d2d51f61f4947b8bb20e6aa3cc1250cfe0afaa3bc3ed007e0e7a934c5d907d249a2a3ac5d928e701143f152518092494213ec63904fa1ed63da883aa8e3177c10d546f84b60964a36c5af0016086aa35c047246551a63399404a8cf06cc909546581420962a31c05307595186272931aa8bf13941f185ef0785517608d8140a8b71774a2cc3eb0741515e1f685d90741515633992c6a867143ca19545386de1b144195451893a140233cc67d0cf1513e36286eea89b1cf49b7544b83f2168aa24c1dd0f49511e06381f10375511601682410ba60b743ccc07f0f320852a21d26302d551060c586d90a91) (ReplayFast.packedGroup 6 0x12bc7ee5715a00a09a475c4ecb84de098c7654de384c6378a805d013200a12e48054e89899612cc744509b83ee4c5a7ffc241047a426a396c23f1ffd070e0e187250e5a1ca497d4ff580a2014c7fa57139f1a3e6c25c8f94ad9b0c1cb6682fe8387070cb254e7b9cf210642178e7aa173106485c57118bea4ae2b87d06f08464182b86c5f505164ae2b85c7452a355c26b8484d109764542b84d13b097a44ca953c057040202649534e0bae1237ec70184b91c155c26b8484d109763a22b84ce71097a39a2b83d51b1ea95c1625d9078a52708f49495703885e5a42b80d04f1ea212f482b56ff892a04bc7e856ed847a5bb25c4cb87171e11e45c456fdacf64a2ab7dce4b205e08f484a56f988fa2e92b69d6d318b15bde4b884831349424e740906b047a42f2724ce491c57424c7158e1aa12708fc1208ff69c93424c815823d1c915bd632292a92d3d38ae11d8e2aade711f45ca56f194c6145c5e056ef9bc6099c6ef54f19bde53c4710529380a24a4a9d9c26727655bb602885cf25255bae7ad815f205d4a4e016929304295ba682a90eb04c645a2b73c2632315482690491bf238e12bc8dc5209adce12b42629208adcf483425c9200ad6719fcb5956e58b9e0852b71c5cd25a5434e02896909c6b38d41338e12a16b434c133902498b7014c02890b495372a5c28a8c5a8a0b141454d56e18e4a1c7c37d81c30d26554ab6fcf01083e4512b6ec3312ca91f3eb6e8c948f671f3c3d993e4adbb145455556db9e1e438c1329044adb33cdc8c0826921e55b5e08f84a2adab003c00e80d295372a6c28a850918d55b4e90a8c74ada33f7425c8fb8acf759ec54f851115a55b3e27f850a8fef1fdc42356cd823204f2b65c1eb2801568ead18658ad93210c32c56c787fa11bab62c0bf018a48b2b4dc1db03ce04228bbd177085a106c8af5177a2ee10648b3561d870e0e141f854298d8a05d4b0e86eea6031cb430d82612d3602940f44345aaea07241a24429a60250a4214843f087646a2b61c57308ad4fde28b93f6845b015c11646618ac21982a27c627289d5b0608b813cad7f4cdc2e356bd877214025eac0db01b22f52b5dc5512cad5ae623d8ca8ad6f0b847ec56b5907a1ba2b59c125094d5ac62b486f8ad5f46cc8e683cd1d0959fe156967f06a9573eae79256abb7015caed56ad8072021ab55c1d90b4159ee28a967aad5338741e8905aad4f003c00e80cca91b0024a4656218e4a1ca4b10569b81525a6ab52d117059241c2b51d03d22120b448c156a1999a2b442878cbcad3f039423740e181c201aab4ec0652d092a6e54d85071541141628985110a0a2b12b4dc61b04c139d673a8e81235a0f348e556998bae5922b4bcfc71fae108c7d95623ac462aaab16d6372c595a564c4896308ee25ea8f6d1ad23da12cc8f956938ac6156c64656918b9a1d52b42c7250e5a1c7cb42568f813e02740f4568d808a032ab45c009001603c2b44c61b04b95a1e05481e8ad0b4c7411c5683834e034ab40ca4d026629f2b3fc1e1063d59f6004801301a559ee2898c76acf3034c00d813cacd70cc4b3556618e4a1ca424c9660acb7596c3ba567781a23cdab3ac38b2882268ab39c61b04b559c6097855f277558ee0a586a10a2a0cdcb1d566f8d42052ca21566b8e6259aab36c6290c562feab35c1eb0a2a04bc3439654acd307ac9e156678d364832b32c043011d598e392871f0df50ace1599104acc30acc340565f8232519ab2ec4990d014f6623b93d8acb705dc3b556598b7216fc32756578b1a4f24363964cacab052435194a482a70c7c18e81532571562e1a9958b06a952460a486a32921594e0ba835d25e15946103820b0639593e30d9524ac9b209441c564b8bd6180aa1ec5610fa350f41b281750fa159262f58600aaa71924aa9564785660d52b22c7310d0e1ae2ad0d1792b4245a2b21cfdf095a3eeab20c011003e034ab1fc57526dd58f6396924b027958ee098868d294958e6020813c8f431e84155563787160e1c27c56358356034ab19c2af063d58c6172907eac5f0b4c80e417182621cd428a868d02e158b691784fe8d7f0a7434046bb8d7e1c1c35d562b8d0e1bb2b14c0f103d1589e1118f6aabe313fcaf884f898f7029412e4bed98f61a345f6562599321a345fd562398b2145c64a53e9a7921ffc9f456218a9a0784280561f8d8605dc376961d8f16067ab0dc68f07e54ba697493cc8f971f2c3c756198d0e5762aefc7310d0e577ab0bc0b906da04bcb045615907a4f32b09c55d08870e3c2215611892a47c2b07c5790dfd583609781a2ac1715c49d154a5a94a1ae25e9cbd308f62f52b04c62d0ac6068c3c586f2ac0f006c00a80f0a70f05249c3560583f6580e28c85a2ac03055c19155ff83f6500aafec14d09c12c1e0978131160d57ee0f789eca9af535c8388f5705a6406aafcc1d90a9157de24a84e0abeb07c445c55f382e60a7498c55dd82920cc4aee95a8abe3054425355ef855a4c62220c3f5088157b60a49574a6e70d849b955eb907a2162af4c14902d5579e2b4854aabcb1f0c18655e3a4960562af0c6a306621af2aefc55d0de52fae5f5816aabbb49840b755db8bce0ebaaecc16f24c21ae2aebc1570641575601b8214aba7216c35a55d1802a021aa79c5e729e5573e0ed84fea99f076c92b41c1823e129a0d2c17717f2)))) (q (q (ReplayFast.packedGroup 6 0x159c63343a78b1a162c1d385e30c0937662c4858718ae316429985972ebd369e04983f88acb050c6928405006a1f72202c1431a4a0f1c2028d8507ae0f541e48ceb1b9e36542f7948709ca12ec6e24405878e17643dc80450096341c69c82731bb1050e6ec81431b0a17642028da70aca01242c685890b16184c1fb87f10e8e54d4a2b97af0f7157e61ef97a8aa6b050c6c285d9009254d2202c1431b0a1014222948a880b050c6c28049080a16762ec87e2880b37540a18d8500920e142c6858b2f66101420183fd0b3a260c64e922f2f6a373c2558dc509325d941cbc385072e5afa2cec1431b0a0124928859b2ade167438d94c92bf15ece6ea81431b0a0124bd997b51b9e55bca6484ab1b895ed60a192511b095ece6ea81431b0a16342c4858b196a328c20092510092373c2558dc502364b1c2d8957f0f715ec639e859aaf5f0f7cbd6cceb2f533654a60c05307511596a6085651b4d530620e8dd88acb353c2b28d069a9f10dc6ec4565814615940d98dd5086637622b2c1431b0a0124a6041438b1a162c2b28d390baa353c67597a90286365402983a90e8a1f5c6b6882eaf071634bc141439ada050cbd68dce8287159469c8d4f19d6050c6a18069070e081cbd4858d0b12560c3eb87d92476201c24680f51a0e0104bd780250122028c1fc8da6af5f046c2568dc4af5b159469c8d4f19d65ea41f18d6d10565eae32886089a9f353c6b6803b0aca34e42c695830fae1f643a28807091a03cc042858d0b16013c02f83a91b295e0eac1977faefe12326b6c42f1bb120ae2c697828acb20ac2b24d4f87aa0f246e783e51b2920ae415958719d520ae01884310b1a5ea407a848d100e1f643eed2df1bb115969518d06828708f40a180f301ea341cbd487dd0aca4f2a3eec417085a5eac06845658baa00bc2c483950fba20ac6b6836704c60da46a7856526665eae0d98dd482871754bd4823d00a24a4c3aa82c1082e10c42168d0702863752bd4c3d707b636149288dce855319b415457a787be1114b4f57a589023002a47d48f18b15e8e2b4943aab53088cad482432f431eac431579f841e18a481952638a2e498a43bc1ef00e621dabcec5172bc1538e05694e2af2b01a4bca579b8e7a190c2d081dd08e55e3e007801d019d3dfebc782e705a23dfabccc9e300ea2952bcbca7300e627e2bcac5fb07815e4e03c807713755e4635584feaf1f3d441699018af1b16dc2d7860697db586c5f6578b95ca01cc522561b8d0e586abc4c67b0cee1cbabc3c6a70e5e19ec2805785896a413a83ac4b920e93d7626584d11eb95e0eac1977f09152e1e0f581ed1381284e54b8a1300e62e1abc0c4912eff20243ed577d8ce219bc397577b83da0db405981a0aef31b3c1ac46d7a5521b5c3108356aeef1b0c2a986e8909b18f4111884ca50704bc284816b25061382bbac3a528395dce31b84810cb94d6631b848126b15dc61d8924f03ce11cababc0ef0c9a5d5c92353fd83de4ff2bb7c3b128395ad639a87412eda1964389870f0d6a168442c854f2d695db6424885b0d765dae19292ecaed3127c2a65767808a5d962ec87b8aec704e406481bcaec317dc397575faaf21802baed2f50e5d5d663469758aeb717843dc575987e61a3c5e44be7891212045f357578c960a42baac5752add5d4e31c865f8e6a197aba8c389070a1132ba7c67309415d362ba943aae970efc1e180630f49022602f8088ae9307b41b680b303495d1e30e840cab9317f42ff80d48caf055c9c8926b2b825722297c5ef07ce1812230c3f50c6e1ccc31385570d86195c42787d3100614bc0e5c1cb08c15d165db8bc30ab62bbaa65c1b32995579e36695e6ac671aa4b1955ed866257b2231c63d08c50ace36982b2ac171b34b0555d78d5e575aae0c5fb2b8151460a89450a8431b54a10479184061e4213ec37304f95d0e392871f0bd61becba0c6950c0d3cb621b841d1df13c9e793882990523cb2b9fd73f2e8210bc21b8ef4ae833bec21e9130ae7f453489c84311e015cc61399000a25f10748975721887610b477d408b801a005404556db9d665b6a9dad3b52e623cdc132906e9db33b64139826d20093b6676d82671d713ace7598ed89e5b3cb420f843123513cb678f84191e593ace13a826b04e23aca76cd7211d6e099c76c572184e65c82b9ec0a9069204840c6573b8bd6193a3d4c7a90ef55ce61d89390ae6f21b47b684c7095a3f8290cd2192016324ab8ac483177d402e90c847719513b86b8a8ee1201609a476084b91d913b8613782631dc212e477453cb8baa00dc9e55735897a3c62b99ceb104d23fbab8ad71504c609bc76d571f95ce0d845be5705ae3e5c147b0571f897213447ac5513977e544c5cd56f1ade22e329d9d3b32e3d5cc69da90f2ae5f07e496a572d87ea12547e445f58bea08ca851d0a31cb608f4820572ba11e391411e9022ae530c8415f50c79ece431a9dad72904ce4ed2b94cebf04da4022b93c26f1dcd5c962ed964aa133426481997251c41426684c9725047638c284cce4f047a4262b92c241047e3ff2b91d0331e02099486c572184da09d480156efae425bba9d9d3b3201a09b476152b5a17e4ad4741572184da09cc7074829905210dc2178f14ae3f43ec7a0826520f95c7623c8caaae37038c084549981325262b8cc4b10986481ab8bc4c90982) (ReplayFast.packedGroup 6 0x15b41fe8cad097236fc3718d6083fb050c2c681fd088a159c2b683fd1b0232b43718d5686b355e42e341fd8a6e14c467483890002050c2c394811af212f468981fd0a32165c2b5975f2a3a1044321872f0eb609460078021027907f6298814303fa0d641288d0686b307f40008531290233a41c483590a4919a6b7b895c87470e243ad922f0a0217bc300435987620f1c00081430b1a16242c58d791ae20fbc3348cdb00a60ea43f4874b092e04446a8820b0eb614040f3964b08e5094667483890002163495b8983195248542438a2507de0f8c3ad8229ad3614020fecce90a0600040a1852503fa342468341fd878e14e429b853107121c2c2c583b1285e507493e81e70a021a9c355932d0b8e003c0fe820b1352221c45e890f127a0e8c1ac868b0d0a219c6a28d71129a08a494a825129513426000841100160e8c95b8cf319f310dc6c04cef8c86161cabc872f0d4e13ac2e39585113133a630e861919de14c4201840719f2050c68384370a9e33a428181430b1a161c0e681c70e1632ac3438cad24562cb455b94010f0a216caf08c330d5e1cec3974d078b1a31fc2b48c8399061a1c6404cf98002050c6df948109723602677c1431a0e33bc00094811b02050c6748589191a15f421884d11a0606cc6914cef8286341c2db8cf919dd341e2c6858907fe328c2b98ca7994a1a1c6534cf98ca2000467c85190c0133e62c4862b191933be30e858d0b1233a46628ca307fe15ec675c7370df533a628c978c99bf0a0cae04cd78086032a001c58d0b12000a669d55308da11cc05180ed004920c667284c919a920ae68f84c91b91202626084cf1a391f7640487e68f9b00c400287ef0729044e67c8da10226366a177c2ef2a051f1e2c685890b1632d41d88ca28f2b1ce4a1b475b8d4e539a000c5d900011d3e1df959519ca139467145e9900e1fc22e4c0a324fd122e00a813c87f3002c042422f81e603d466d808d07de13046bd4001800233aa0ffc0411a25075605180ce80071f9c3a287f30fae0fe400183948227532c68b409b8a324b5a038c03b299100162c685891b4d00060a187dd0b5e00042ed8d090fae341c91d800519d2335c21783a70972337c671948904e6334a002c54f0fb2201c3eb923b0f3e16bc2c684b9000a10bc1d3848d091603d40388cef1a5a5224695407181e61f5c91d83a7097216c42d7809b00e24f2c13382e7022633f46868cec8227044c68b94891a35026e268858b0fae1d142c683a901e648ec1d3802f09721f843ac85b10eb61d3ca22807f047a026c3358267045e343c089cd11014602846a4409b8f9a162c3a2858d075209c40ff87b706fa172438b87150e2207340e8809b04ce18941a38793105617a43e3830c8137162c3a2858d075248ec1d385c909720df40ff87170e2a07340e881d504ce189404d87930e86044c3ca474f83fe48ec1d3802f09720df40e681c703a2075403993cb04ce0b74168809b0e861d3c3ba88308eb703cc0e381d10ef21d6c03993cb05ba20c6262816a8eb7162c3a2858d075207fc91d83a70b9200bc25c875906fa16c438b8715039a0744a22807f047a20c431287930cd61d6c0038091045e3444687ccfd1a1b533467c422f9a2a343c686822f1a1534460d98bcc905719ac16882a6800b16bc38b858d0b1207543858d251a5e5e0c41580f51a0634dc32c83f907ee211400280990b4e4af46a6827f0faa350411e822a9a131724684802f105e12e496f8d2e9a1333a466b803725bd341e68384cb19cd341e3eb87450b6216342c584b9098a132c2688dc91b76347ca3094c11b2100060a187dd0002017c02785db1a7216342c584cb09a212e468487d70e8a0ea46938d071b113426217958325be34cc6848d2d0062532c677400180024cfc2ed8d1109a234226a1c2790535344669c827109a2344269cc06d0e2e071c0ea870b1a4a12e4697978310561964427876701ee09bc6b54d2f885a34e2693c5db1a51000607985b10b1a162c26284cb09a212e4693842f2f06123440288070e8a1f6496f80010752176c6948d091a5a51846974d2781e617242c68d271a725dfc1ca4d39886210642d78d379ba2340c6d194891b7d349e01b8d258bb634da3eec7dd19d736042ed8d2704e2355a3eec5db078e0f5c1ea83c90fba33ac69782711ac933ae2d885ad19d6337425c8ce309ca0f0c00a901499d7176c6758d291a0e12e46c44d079a0e09cc67b4d07899613446c894cb1a2933ae2ed85ad290e139425c8d2d0b5a521c272805f2a6209cc67e47dd8b5a364c6748dcb290e13942b2c4b91b7d050e0a185651ada36122b2c143082e51d46a78d06880b027405187a4874f16342c4861307ed050e1d38d850bb2050c692856519d600ac202858d0fba1fb43f387591012122c246865101ea18249a18d0707d20f7c6a192a11b9e365469c8161047a52823eec56519d60e9c6c284050b1a162cafc83a71b0a1764202858b268e181c6a185ef252a36522b2c3a728ae36121d3c1431a4a0e9c2638dce874f050c6928035080a1f741d384050b1a162c3eb874507c60fbcbd643a78286349401a84050b1a15946e783a70b920e543ec88072f56122a2b2c143098e34921d3c1431a4a0e9c2668dd4874f050c6928405097637142c685890b1615943eb87d90e8a201c24586511bb20e9c6ca84e518d2)) (q (ReplayFast.packedGroup 6 0x7fe6338a2706b2048c1c48001028635f41178cf303fe12d46bc41ff8b1a31fc2c48c8d12e2139424d849919a632840ff422f8286048c1ac8a2718ce163463f8d7d1b021b8425a8c971af2551c272847301ca08bc50f4c6786b2319c2168433086a340c9348d8098cf0d6400094810246319a513c3590246162c6358c87144e0fa45d7cbaf18cf35f42178dd0975f10b42198d80944f31ac28d44658b16119419c8bae88cb162c38a870b0d7a342442f884308ca28a44c3c073175d119638b870b0b160a6465e862b0cb10d6651383fd0b160d642c68123287632721acca2707fa048c00081430b1a322c686851918ce318c6598359099612d426786e108ca36021accc8b0b1a289c1fe8d0d130e146420181230002050c2c38ce91b760d64687c73d0c1134366458a2707fa16346554cf99b7633a625c84bd1afa494468f4359871214f424c83589917289c1fe81230a06050c2c68c6b19160fa455b8ca118ba335619c8ba4994313442678d7c9917289c2c683fd18d6048c0a18687195a1b34943860898db1cdc3974c6b824650ea633c7392509289e091943b144d317638a81c703a21c2ca214c5780f231aa513c589198e266c091838902861a1c664852507c6289c39b95c90df1289e2c4858d1946507439d86fd0e4a11cc072829a8acb0394239448d8b1231bc2c68ca318ae3312232d45924a2335468d83d109ca34520fec0490f71048e0a185890b16048c0fe8465196a15cc65d8687197111962c6858b0ace0ff464e41fd8246050c0fe8565144e0f8c62e95850a3e153c281858b0ad215ac246846518ce1a1c5da8ac700e631ae19c8d0898cf07340e381d10b162cdc5628bb3025e02d40ce8073274931762c6858b193a15a4516cc9f0d0e3282513c565000214dc09185870c0655e42cb851e8acb07f409181430b1a16242c58c85193632e4343868d197630242b28cb7090e289c07281c307c611ca2b2c1230b1616240a181fd19721a1c65d83e30b1616242c68c9b196a165c93e80a70826187437d41fd824616342c4858b03fa1a142b28c851936319c2418485196e561451346858b1a162c6438c9d18d2120c2428cbd2b0a28a22b2c5390a6207f40918001028616342c3858b0b3215a41cd84650aca31741c78d711af20f4425e8cdb1a264abc98a4565824607f429880010736050c2b4856b08ca166434284690aca10bc21b8d7919e612f468980412c7915962b28d808d0b162c23980e5091a1214636868718d512365178687145911962c583bf99161a1c64441fd824616242c581fd190e0efc64241fd824607f428d83bf8a72048c2c385990746119c2f795b903d10e8e2f783be83fb048c2c4858b18ce1214513978d0b1616242c68c9b196a4aa4b9785ef290d048e00081430b12161c67481fd02460e8c23292a9081a104c00580a7091a0e7c6798d0d08e61a142cc8cf9191934362c3871f19df1c94321975e891b162428c83b10af6331c239868d0386304a232c1230b1a162c20b8445089233cc23283c707c60fbc6b88cdb01ea014c24687dd07511196232860898af122451880e518ad1196091844503fa33a400081430b1214942b988870c0e17bc6b883d119b656dc046958508290e8e09181fd19d200040f180ab0826105422284490746315c321846508e5315eb2486010bde11ca1d1ccf30b1214641f78cdb273633ba091c1fd19d2000462b83a303c602ac20a81230a32219c0fe81230a3233a462b83a301561054639c00108cb0eec303412383fa33a462b83a30156104c2248417028617442c685890b162b24091806d07ae20bc9cd8c6f0fae28c43e3874500de0ea463941238b1207f45648c57074607842818143038e074438584650246129c26881690efa2184663868d1a12578460983252c6630da232c1fd19d2315c1d180ab082a078c0f0846498af07f42c6858903b607742cc8ca318ae119623284730f8e1492684c715038e0744385926488cb1ca4232850098af07f42c685890b32328c0ee84e508e6050c392871f0b121664663868711731bec66443a383fa33a42c383a309d222e420a80a703d122e60fe83a32d6613a46748503028616242c381c703a207a445c80a708d203b4ac08c5709a22b246638687199234240b58325066249cc61b4d098e2a1c2c3be88610d7a33de192931698e733dc1f780f519b9315e27285890b0e14642cb85732f12129c0068087110e0f241eb8cdc910f31cc3438c70874707f4674814307464aa420684b90b12161c67e86850862362464683c90a32315a1d1c3a303fa33a41c48001028616342c48587089212e467e88871336328c3ad84010d0a1404917803b2d36338c677c0f51461221e1c485190aea547412884150eb61a1428081e710cf11cc3f4c6432c911a16276846703d108a62688d1a83fb33a4298853703fa1fa411485190b2e15ac1c480010b0e0e8c128875b2ebe190c39743a38286134425c8d1a84531fa42048143000233a40fe86850a6e14c41c484d10972346c6df842f12e208a40d980410b0a033443380f307461cdc6774229871210bc4b8875b0b0e4bec67e838912e21d6c4438d0907620fbc1144d0992e20e8c62c803b07ae338a443d56525ba31641f78ce290cf03941d8813f038611ca3f4c14319d207f434292b71a0e10bc3a5c4311a051a16298858d0ace) (q (ReplayFast.packedGroup 6 0x394bc884ff14621ca4353848508da171c1ff8c8c833f16242c68ca30f8e50745ec81230b1632d49c88c370002050c0cf8c8d036e33142438a312d3e039423987290c3213fc209969d00161f8c5db82231a7e131469d41b78f8e16342c48ca30b1632d4321927d08da079c0538413198e493c30e86870e3a22e20cfc5890b1a328c3e3941d17b2162c65a9391186e266c1c5957d033e079c917815508e60e64b4283f100762edc1118f66833f5e4492787290d4e11b41ff85c6824716342c4858b02460d640cf8cb51946491c0db84e508da5a7c321829a836f048c1ac858d0b12067c651899b0b1632d44ce80010286161c4bb84eb0f8e0eec637848d0f4a078c0ee80e5146212142448c8d198a06dc63580d518d906de2c48c8304521ee402281b70af233243438cc6845314bc1148d788a5f12e42974c838b1228c46379251159201d40468ce30972336a246c58906b2067c091858b196a163465189770f8e190c000848c98d7162459d8cc90afe158467c497788da11bc394851d83ce14020cfc12312ee067c28e83e318cf11b4237872518c7078c2a6451d92ee048c631846d024625dc6318b092d3e0e2c1ac80010c8614742b68c290932554c4d28899090e25c2614c58b185232f2631c3e3033d30a62c5969f16122566514856d090e321a28ec97706b200040a1858b0a3a19a666086872ab114761c584992aa626a434389ac833f25dc1ac81230002162c0cf851d071630a43348cc1135a2562334c97702460d640cf851d1852190c1c5800118c62c242b686850cd22562631c12312ee0d640cf851d1852190c32480010b16139463483c3197a002424187b9190e30fe2b6844c9853162c3d2846d03c603942728a29198231a42428be1190d14760cf897706b2048c000851d18ce0e1c61487a518c6078c4d686cd0a9930a64bb868180021fa2297c4bd1a251476602858b198231a4366856d0a9a321c0f184830f4a190c65e419f86b214740918c83077e00041ac89771852140c63383870a5e1e9463180e5001e25744a688990f72121445e8971033e15bc472452f824625dc6418c6709d60e1c1df83590002071c39294d90a5e257458c8c3f2aa61a0454f829d025e50f2297c00106b225dc0918c290a9e320c1df8c67070e13ac39294d918d61b742c2854d0c860ef42818489191614bc007894d11ca1ee40cf88bc8a5f06140c481d9070e0094062852f25a931ae3218725038e26946268b3f2aa631ac5684c8b8e4a071c44c89db1422554c4e48c6b8d0204bc6354c838002048c1ac897707161474272849908da5a7c321955312ba226424489a498fb11b4b4f86431452122465e4c29980a2c24272851c961311b42378725161130162a285470e4a30124bbc359028616344bb8c0f995a2cf63438caa945b17bc280419f8ac204bc0cf43bf83164f120cfc1cd038e07441b2819f077e4e924bbc58d06b2048c00081432c161b344bb856d18fe28b42a69481030a044e2c68b2d156e044c0978d751a26107c09e804119e528b62c683590286000409189770ada31fcb058b2d0d9a162c64e84e7093228b41f48ab7022604bc6ba8d13083e532c6794a2d8b1a31fc4c289830b0e318480587370c7e1cba4bbc58d2c162cb4366854b03b216342818ab7025e32ac67b8c5c92db162462b8bb692c3578492d95ec92b31264aa943bf87ae355a1acc3590a06050c2c4858b077e32e455f868719764dac39c8b31025e3174443c32525d50efe1ac81230286162c4ac8961183a221c1df49618b1a162c51649598e72303a443c1230002050c089948112b10d66a1d89610286140c091851906b257fc2c4854f0ace15d4443896d08e225dc2c481cd038e07445668b3d146604bc03a81690eee1e0c983819c92c3000428c896092ef050c2c48687159e315c5de496d8b1a162465349618cc659221acc519024600040a1839b06b21ce44b0897712da303e2b496ab2bcd25b62c685890b0e25bc63e896d08da13ac1dd80d50e5d25de2c685892c92190caa38d0718f92586091814312b2044e21684b908621064268811292b3048c4ac4359800214641cd8123028616341ac89610e3e165c39e86010bde11b46418483071e32c42ae8d7c92c30d6409185030002050c2c68589038e2584607937b18523204557897712f62c9c64c812f2c36158463187290e4a554cb3084990d02310c635c29d0fa1318e23687a509ca0eec0f18a270a9930a63438ab118ae2e82607cc8f0d0e32424b0c359000214641cd8123071e25666ba841d1b010d6628c8123028616342c4888718c625646078359289216824acc1430a3216244438bed0b2e15ac2c6814318c6048c4ac8961000230a41ac8c6b08da1b541dd85c698c7318c3438c6498d7048c2c3835908da13ac397495987160e1c4ac8c67ac4211b2614c58d0b0e126435386d10d021cbc15783591852318c54c8c652cd62c5a4b0c9650d0e2582513c6d10daa171a1acc0010b0e33ba0ffc6430f49048e091943b03fd08be3138dd083ff0d64000948100020e24513835918ce048c0a181ff18d608bc2c6835918fe1624646840912e2289c09183890002050c2c384e5093614fc24c95531942132c2398d1f1a02077407292dd26f2339a635c58d18fe16246468971045e139424d849919a6328426580411a3d08be25c84cb1b75) (ReplayFast.packedGroup 6 0x1a164f68487177d19a6af586b4893f15845f28660893300042c38465aefa530a1cdc5dd07350e860d4813c833f067c11483a10001102e1c486730a62171c2cd8970874311cc1d883bb0b0e5df434e97410d2d08a62eb8000836f36046e584ad097e36fc2988dd0828700042ee81431b4610646c0419f8c8619249598000828710742178d7482471c7c38e977082271cf430040058b7216f41dd8c6a800306dc0cf81230286162c1d0800502261fa424c83b100021e9465f86870d1a33040e18c0a800300142c583a109320ec4560955900020014074858b074212641d8899104520e2c1da811b004a01040a18123033e044c3f483c70d1614546bd8d9f19fe11943e640018002048c0cf83a1000a08a41c580e5081612641d8814307ce162c41889871581126600281430246067c08987e90742162c236846f0e52190c0f3924f185219a2114c1430246067c08987e9000a319c0a18123033e044c3f48005180a153c1148129074200042c5838707620ed41d983e71322289c233854d29b21e940c481851666190c0128499197a0104660939b12b112662c58991038e0efc3d28c490e52554c35f87d082270e8424c83ed022512660a180010246067c0028685070a0e841ef846d2d3e11bc394840b03ce03a4076924f000a190c1c283a1033e00042c589912aa632f424f8025090e0e64643440b8b16226451483b1093231aa089c1430002048c0cf80050d0a0e842c5840b180a49b49a981130f8e12bc3a78ce28f8f00141d081230b1633943a7c3df2f4e03d44cd8a288d0b0ff43f18049101220ac298840b8816132425e8db8881734742578d1a822733f42578cfe800b0e840cf81230002050c2c6858b193a1d3c089840b000a1f1c99b8b3d03c249b42a5400582260e841ef858d0002048c0cf858b193a260c4c2874f08160f1c2c48a2717b212642e3860d000a36346728d9f00a60ea43f387f307ee10746e540058002067c0a1812302261d3c260800510621a1467340058b1a0004091819f0742162c64e8983130a044c2058143099213045138bd90932171c30683df078e16240028da11b2220ac02983a900921f9c3f187f3082e0fda002c58d0002162c0cf81430742044c20583df078e49b43428ced1a2a345c20f800500a61f941d446858b1a4d4c2b6868519592f662a681e107be13ea24dc1850049102e000811324221d3c2c689851306162c64e83a1033e048c0a1849b09322cf42e3840b0806525259ec58b0b1a327499b969b156e32ac5d28a250a2a01cc672449b828600040cf83a102260f7c908874f0b1a26144c1858b193a048c27d84f92d361d6c55b8a251956100c9a98515106203d467f440b8936126429885c70816009402488091055044e0cf81230286044c3f4c7e9098a13042578d7d0a6235e23f4cd7b0972132c6dc85311b91044e2c681430226303a342c58d1679044e2c5858d193a067c342849b130626141d081230e9e0fc42f780010932171c0a1960b0782044a342c58d02860004091819f0e9e0e841f885ef1306261451385450a9a0614342474f82860004091819f07420fb42c689851306162c64e85872b4e1f1c3a784fb09f208a40f081db02a21d6c2a6840b26f11d3e0a183a10b1a048c1f6858b193a4e446198ab70e9e3284655833109191f1e2c686cd181d1d3e2c5858d193a050c0cf83a107da126c2988685981e067c0a1858d0ada15c4089c11318fd0f062018c3e8743048c000858d0d0a31841e08c6907421d3c1e783db19b91d3e6c683d119c90f062f7858d0d0a3184091800102860f04004874f1956163463087b90a2236e425c8d7a8e9f0f0400495950246000424987b917b21d3c1eb8d7a8d0b067c091800102861f1c1c5868509321fa44ae955318d613c41dd85c7080e1e940f180e5142e31cc63a848718b22f846364c77a57a4b92639c58710aa31b663c868718ed31aeaa9846d08e6101c0f397910b8d1fa63e3819f0d0a12641c5812300021fa4634839b0f720ff4007955308d931a66348d7b07923632634c3cf07aa35c23f4cc730d0b067c091858b18d21a141fe8c6b0fd217bca438c5c8fd3162c634819f0d0a0ff43f48c6b8b1631f23f4c0010bde52bc1e146858b161a1463447c7833e162c3e38c690fd20ff4342c6850bde048c00083c3290e00241cf8c5d97b235ec1eb8ce497b30f6c1ea8cda8fd3067c0008bd90a9a078c3f487a497b3067c2c587c71322264c0008725144e17bc23647c7824631cc4cd446783c6119c2a6419f836e1624091819f0b1632d42c68ca313361f1c639499b89f613e40f3872908e522e60f892d490cf0cc49314681991e1214519452f8762181a246c51518b90d6609780b519d9067e0cf81b782464b5a0cfc001028616342c4858b196a328c0cf8c6f036e0ef41dd84f106b214bc07280e9146212246628681001a123425346818b12266c2c58cb50716161c012849d024a046c2e3885519921a3c6099233060914be1ac8589033e31bc0918001028614bc6468483198a12341c792c7073635ec2648d12891b1624246452f8b1a162465183590f4a162c65a81b70776067c4cd838b0002050c1ff85c70c0a123666385890b0e1a1c66487372f110d662c4819f0b1a1a0465141b78b12067c637858d19460e2c00088670b12266c2c68ca30b1632d4091800103ce))))) (q (q (q (ReplayFast.packedGroup 6 0x1bb2089d5650fa100fe01f811300021ceca614113807e1d0408980010ce617142e185b1007e1c7c38e85890b1632d424c83b118de102415484fd03c2076c0f3815115921e9420084670b0e144c6dc8ce507c24de428e44678b1201b403a8c5d14624844b4d42a98226162401f871d0e3e0004339858b196a0aa424c44098226162401f871d0e3e0004339858b196a12641d88c6f191a120c3328cc482270004339803f0e3e1c6c38e858b08ce0ff408985492ae20784204866f093e13f43f28b330abe36ec25884ad1a3e4d746be449f8cde00fc38d871f000219cc23383fd022615240f18473093e2eba337c409007e1c6c38f80010ce6119c1fe81130a9207840f184730e3a162c64382a909f9127e1ee839a822700fc00086f70e361c7c339846707fa044c204873f0a3e127a233c46d08ce1e9224fc58b197a33043398c8729ba189c0db854c88131d0401f41b7836e372c6df935d0962348a089c03f000219cc2e285c30b6216e438f871b0e3a12641d884670f4a10241fe849f09fa48bc089800107361bdc2c286730d3659ec09c8db90a3b35ec25d8d1c893f165c15444998a3a11ca154c3b10a4907361f1935e833f0ec44cd403f8b12162c0cf803f039a4dac15497a316610aa601f943b055200fc0e6936b033e16242c585690ae6263c4c68c852dc21ee4604435987c61482154c229039a00fc0cf80010b12161c2c5943b2f465df42b9869d190a4bb417c8abf025e1d3a0e6c58b039a067c01f858919764dec59c835900021a0c38a81c703a21c2c563851508d50736000835904521a5c33786730ce2199caa6869b058200fc0cf86830e2a1c442c4870b0b1612649bd849f039a15743408643166a189c24386e91b7e35544ec886f022250dc42d84970a06292c35c881106621efc15446818b0e1cba24fc00104521a5c33786710b0e1cbc01f92d7093e140c01f864306b2067c00086830e2e1c540e381d10e16162c2358ac30c4e5db432c449f8a0600fc24c8c1d06b2067c00086830e2a071c0e8870b0b1611ac553449980020d641148697007e067c34185890b0e162c0fd92570a065df43218cb70c525ad2235c12f2ed65292232c33b25d907362c4858b1662307458f403f833e00042c4858b196a11ac01f81cd166608bc34b85dd175e321c1fe844c845f19c43399570839b162c66085870ac211942c58cc10b1232d438881cd038e32f424c822f190d1266660868307fa4e146028c490ce60d9434b84990bba545a01fc0010bae00fa205c18b077e1294205449997f24bf201fc00108d6067c2c58cc10b1232d43418711039a071c38586970ce600fc64383fd0ade0efc5998c4906ca127c560403f800211ac34b86730ce216242c5819f196a161c20b858529b2126490887e3007e22e45148487197a190cbbe44998b12162c0cf8cb5000219cc33894d908d6330424c8643197a189c28f81b688d716242c5819f196a00042c386cd08d615c42b68c870d02050c3e387a508da0394233977d202a0034a5b87e31e4d1f1e2c58589196a15b464381430ae22ccc00086cd1322264caa996e10ce6302c2a68133030a1d3ca33935d1e4d1a0600085d70d011ee6099813f0e9d1a062c4858b033e32d4000846b0a7215b4643857116661b34340874f26ba50541aa8c490f72302c1ae8d57085e35aa3dcc5890b1632d420386cd1322264c00086930f72171a340c5890b16067c65a846b0ae21a0459947b98b0e55e23a7c0011a4610dc2178ced2906344a235c5890b1611ac65a4681825e2b02235c6cd0dfd11a60c5840b8db20d521acc19f06b255621ddc04507661ee21acc19f000216242c58cb9158a30749bd8c89166e157c09783590ad2168468f81d927e249621acc58b166e2b14341870b2c2e330a0cfc0010b12161c0cf81dd01ca0d641dd840b24ae14642d08c7114661a0424485731996119632184648817162466343bb86b216241dd840b0a2a2b22205c589033e0d641dd840b18de0ec40728a3100021a0c38a8589038e07443858ac908d630dc198846888d71a0ca1796b324e60c94234d5d900e62eda205c359077614442c4896d15910eee0cf81dd0002495c28c85a10776102c2ee839b088a15cca3f897688170eec0cf81dd24ae140c28c835901ca102c234846b0792023466e446b811a336a234c3d707a235c2205c0010d061c542c481c703a21c2c54e8a15110e57640398b8a8777067c0ee92570b4200042c3846b09d65df439786f529850d660cf81dd0002161c234977d06b216842b494c286b3067c23487c707760d6427387cd08da14c420386ab0b0e0004bbe874f0bae102a3a7c7e50fd20e24000874f18d51fa64d4851511791f960008dc9085a10d46bd8cff0bba48421acc469033e1f1c1dd87cd08da101c1c486ab0b0e0004bbe80e504521a5c2e3922b12e2226445e88e504a25a9c1ac47d198b2285c2438c748f9b1c8c2788466877703940f385870e5e1f441c383bb076200043e685d7144d1f46280853d08d91f364b8895d090a22623e3c469033e078c5f0849888d31ca40cf81e708d61404000867303c611a45f094c288d31ca40cf81e708d614040008673071613fc234864301ca1f1c28c96988f8f191432480010f8e190c0a19553134a121c44c47c792e2175c2e3474f8bba2eba35fc1db03691a2e2da85c50d2d) (ReplayFast.packedGroup 6 0x32c6321846c995703bc9224ca7852a19c2652c35706a21c6caaf954299430b8c80e4c9f82f604dc0dc4c9b8d0e1454b2a4c9983e606e2648cebd2b8d323e2b08b229917453c83882d52305322664482e3158132266448f61059a3d2a644c2cb05ca4082643c72f0a7a2cc2642cbe90a2e29f2641d1ad23ee13447e94c81a36631f67ec84bb23e11c5e7bf871698eb5a3cb144bb7a9ea2eda4f5c48708f227aa639cfe71eb60b447c24c7185ba0b548c64a7f960e293c0998a7e98db14c42bf4c6b836655ba634cc6720aa10648334c67885e10748254c618846450262fd05120e612ec7ad4c5d8ce6129a62bd36d18ae3e742628fac98af131c264916a89fb054427e4c498d5e0cf261fc73b29a530de89984af227530a67de84c11f71303e6078fe5098a3fb2607c4c709a2483238ac7151e7612e47a14c0984ba0964602c61f06a92fe6218803107292f9623d8ba497c300d41ca449d81ca037c20843b7870e0edc0a8849c97a72f4c4fa4bd98cd60aaa24ec4fd093a171a2cdc7390ae6166a5d7d03d0482395a230c47908c12e2e35796008e2f1c5c82b4b6b8a625aca59ec3b10ac92ce630e853708252cde056862104b92cc6bc484a6965f14dcba34b2b8ce62c5e29884a6958b0b4417182e71ef92b0656082cf05c24442560cfad05923e22559c2c12eb1292e28386bc834b156c0d243bd8c860ef42394a498e76583a519c5af293d28a62df84a6942b164c9f549d98cf20afa4d4c2892571264627b83c4838b07c40dc40ff850653943ea40f981f2071407f476f86e205243b7498d95a22aac23c8ab6930f1b4cb2349838a064b5a4b8c54f287525b636792e692b325649e6495d8e66513a4acd6c910e123ee1d8969e91f3464c13690e4853f0d7c14f41c181de5e240e048bd8af21c02459c259014a5a1a3f4c33b2bad1d3e29984a082075c24b89405f8e82017caa140838a32182202fc05f25ae1d04b1f87e905261d3c9b581f50b1e0a640828103067a182428c808301025b5c45e8549071216cc2e186970fa208c4459890d2c4e24d245ec20504161a2c18248b391f223ec2a4489997421a1c5cf405f8e82017caa148878d0e2db2418c83107e60ce45af483186660cdc5cf482bac36589240dd6b3285d1fa61f592ac80bf4b5c02f936b06761a6c3a082930e9e07d42c78299020a493440d405f8102017c29087e9285e5accada481bab3205f40bf825903c250ac40d882b0d521abc3f484a107d63b84b6d482b86465c34bae93aa903705fc15e88118b7216c43014809916622c401247e98d5e14823f2d1772ab646023e8c3851e4d1f3621a84331e3d1d3e96b83ef0e9d1f1eaf181e88e9f07d43a785a1035200ec2c793688f733b1c1318ee68e9f1d3ca5e92d68e9f4b5c28c8d0e893f10bc24f474b84ea3ad238bc20d1efe44541678fbc8e2b12b42628f3e8e234b1421b842f1e351c1e3838c890a122aba383c5070a2a2a9a340c5b70b5e180a338c5bb0b66180a337c5bd0b6a180a2f0d3912b82575a2c3c5d90bde0f7c3034549a7f206d228eced921d641541328f1e89af012c2f0839e893f0e344328431085a3d12246c48d1fca46fc25d9200891b590c26384b1237111ae2358d350bb6127c6bf848d0431127e23592f91a6912362358d35091a375c17d931f1a4212ec6de449b80965d6a24cc5930b2a0f7c1d143f980260fe2246c4d109723484a7e8dbc88d735a41388dd2868b0d147c484b91f050d1626884bb22310a7e195829f0d461b143988689068a215c35b43458f821f241a24467a71e1baa204c18103ea15ac0dc439b8aa62172117c55516d5074624a868f0aa6135c42e88231025071e3838705092a138429681b7904a206a01fd65b02d500062c68001007e162411781b70b16326c28c8c5f0a06329455a8c57174500060db80010287159ca1d4001800250ec0db4001800206dc2c5870b03a2071c2c687150d0600fc117856b0812140c0a18b1714922cbc62b8ae8828706dc2b58569036e08bc000858b0e1607440e3858d0e2a1a0c01f84090736165c281858708d6050c34b977d091a119a235caa508d63202233c0d108cd123614982992cb11026281851916562acc2358c9e828716bc01f81432b4a119a117d2d7036d08a62b49258836f00fc000858d045206dc204849907c62adc2c68b2d0b1a32ac2c58c9d0d061c540e381d10e1604bc2468515064a08bc68e8c33282a49ca233c4670e9636020c4c18909351266204822926bd123609785152949102601f858d036e2cb400086830e2a071c0e8870b0812140c6558ab7025e3354a524409807e16340db858b193a4e446198ab7045e163455b8b2d025e1234655422f865a2e920dbc1b70b72127a0dbc51d093210242c6803f0b12328c117856f18fe08a44c289830002289c2e3867329b24adc23381b68a3b00fc2c68589194608bc2b88229298a000224fc58d007e00042c48ca3045e15c411486968933140c204858d007e1624651822f0ade31fc2b88cad0a9e08a42c58c9d00021a0c38a87110e161a5c655954d156e16fc338867329b24adc23386e910de216c35c8325066249cc6194467886e10bc6794409807e16342c48ca3045e15bc2b8822900021f8c00586970b7e19c4339841129b108be000803f0b1a16246518229045e1a5c36692e687c30bc41aa42a997f2)) (q (ReplayFast.packedGroup 6 0x4ffc4758d1313121604011838500220e24460813d025e34ac48b851912c626dc5408fb308b63ec2540c4b907923f624dbc385070e3f1425c8fae913b26c41c7897b27fe23ac6898989092a227448b812f1181245e1c3838907163f247e8845b1f8122764d8838f12f64ffc6a8438f9362344c4c485c30b660e241c5889d289a512c540838f12c614644ca891719a64dac4cf869707ea12548eb91e10862254e2688f2903663f2248bc9b1113a512c540838f12c614644ca88c11a262624011801107120e2c475813d025e245c687972d133d245e4d88a81071e258c46088eb03d62274a26841707120e2c4db8583077e254c1b28175122d2a06696899f19a6362248bc9b11a26262414b891701ba0dcca25858d0a3223044ca8a810cc134b64d8889d2896105c6898989070a0e241c583f523464694b4a84951b4522764d88d131312227423d8417003e00441c4838b1b2a35ac8eb83f5084a267c6968f309b2b26c46898989113a11ec20b801f070a00441c491a307ea267c66988eb019a02d478b4d6b9362170c01185b300220e3c25c84bb12c635ac28c8995092a267c68795730d2e35fe09e8fd89363007c1c28011071235fc4bd8d95136e4dac4d880cd1e4d36e625c8f38936336544db8d0f133e1ce46bf897b13620e141c3838907165a7ca1b898908f20fd48d191d7071e12544b18da38a3226526cacd7f12f626c42e185b3070a0e1c1c4838b0dba189c34b8d952d3e262423c91fd236212e48f74d958b8616cc36e8697071635fc1c2897b1362189c90487d11b46007c008889d019a121c66981b324dd35fe6d184170ae635fc4db836d1b4615cc4db8567133e365420b8d7f13620e141c4862908a202c40d281eb1181368eba88da29b4f007c008936b279e032a6d1c9b1003e00444bd8da30e72343c9b5936f133e23ac066889d0aa202d42438f349b47170c2d9869712f626c41c2838b136e15743139205238612e49074d93870e0e246c94da183d607bc4454d61870e0e2c3508d609b230e241c5883328a61b0c6c84d9f86660ce41f94d9b9a26236a680c73f2a85200e1c3838b0d421a8c68041cb90061f4c23c83f503964e626cac7330e6226c24c7c58b0b12263a6b8c0db01b235c2457c389071622ba6c4c4171a2b0e141c48d149b0b0cec156830091fb0ce447e4937870e0e2c49b942f12fd348e1c3838b029605246914d618d46348a676c38707161a843518cec92bf1c6c1bc493b8b020e1c1c594a72caa167e4c7942f1275160628183870716257c27d81db0b0258dc38e859f1ac135a614c889a8b0316044afcd691b0916062c085030b8616cc1c2838b12be06cc6b094f70d2e346a4afc503070e0e2c27d81db2c6e1c742c0801f070a004492b895f24ee0fc24afcd8912bd30de61b84c5095a45426c9c0e508e936361b98d8c9b2326746bec3bf129d35d631b86391ae3261466589108b0335a42c04d2f81b603646974d6b870a0e1ca258d749ad3141c6be45819b0a35a42c08d611ae235fa6b0c9ab0a2a22fa2c0c3870a0658dc1c4838b09f60784391854d031e35846b585809b1b329c4884d618046006400f80111b1a15cc6b088089ad3361420b8d690a060e1c1c584fb03c20e24b1b87230a9a36426b4c5031ad236126b0c503070e0e2c27d81e1071258dc391854d1ac2160a6c8c57b1b1b358445f4d89917e145c4d54d858b8616cc2e085bb116e14544ca4d8191ce15e44b94d7f91d615d44bd4d7d8a1223026bcc4b1098e458a6bad32b07e135c628a8d6d8046006400f8011114a15d44044d6b8a0635a6b1b871d070e0e2c6b2d4cf09f535861c38503071613ec0f383892c6e1ca423a81e10e46153438e8023002214544cf8989135653dc2b99437027a23ac4bd889d025e02d41fa8ea29aaf0a64b144d5589f61c74a674d518046004409e4d4f83ca1cba6a6c273208135261398efc9a8b1754aea47ef8792116c5fc87ef29a102560bf835080ab025402a44978b16162424b4d35870a0e2469a91c09a830b8c1708fe69a7f0efc2c14d3ba5ae15fa69cd61d0b6616ec3034d378b9a56ca69acf43084a4792699c6390c6e34be4868ccb12d134b666980cc845b179c1164d2b870a0e2c7b691c11a4f3f9c25d92029a4b1c8c37d4d23928250bc4cc4d2184ba4c3268fc56d197134761c383892d3d346e281973683a70d8c0e94d178aea5d4268ad6411e4d344e1c383891961344646c88ef053e2352687c56919712b161b392f095832b145604d0d8e6a036c9ac4d099e4e25ca4adc317046d22ee3449046915f22ec1df88ae92870e241c58943077e256a683c36d034916061c2838908a21602681c387071605240a58d01927e50bc4c94cffa85e24d23e8c3890fa133f60ec837899f326ac39a89a699ef07cc98b4cef88464762676c8d5285e2382674cde71bc6377a673c73510ed32e61c4838b29d1236e23d8984905b32e446d47ffa7421ffc4164ce3940e033266ec6872eed33569ff801f070a00441c480cb089d334e2b58cb6999719341c3838901de11d2661c1e103b606e265fd1ff237a12e49054cbd8e06463c870826720851c0e65e8703210132f6131827121f932e645283c700320e14008888b010e01d465c8cbb1cda12ec7034cbb896e12cc6fd4cb9870a0e2c7018e87099a39a265bc18126f932d62ae85511345) (q (ReplayFast.packedGroup 6 0x4e64411886923ba10bc3744471884610648fe429f83a21dfc2ae838f0d0e170c2d9822f0d2e0e141c4829f23d24714211920e853f0e1c1c5942f0efe0e3c34381d1082e1cc42e185b3045e1a5c2c083850b0615ec3e881b31a56461c2cb835f2a860cec492829f12510e6e34387310b02215cbb5942c853f1574362838507120e2c24a839b23764784411842310d21ba20e8c38f0efe1cc42c0838707161bb40e88cd3106e25bc343829f285e25ac350839b2ba6209a14fc8370efe1bb40e88cd30b86170419f822f0db6071c2d98697071e24d44688897053e5134338429f8b02334c4b789350d4620ec4b588d1112e0a7c490833f0046170c15f85890e621b141b783891ada0cc4b228857106618c469984710e5625d2468ccd312de05e42a985890d0e1cc42c08385071634bc46893391ada1a8c0f783310ede218cb2248d18b02008c00c801f002204a440481ef2db920de3768d1703a31bb40e388dd0046004409e81c7194e23342e185b3045e1a5c00c83850b760e2c0e888d504723dac11188c883a3071c45285c30b6608bc34b81d1071e0e141c5833b02060ce446441d18efe0e3c0e3822f067e16041c3838b11a23444a1788e1114a04c40e8943b0ace238a376c6ed038e239a376c77f106e32dc4ce85530dd920de4b9854f0ade1bb2395c5930032007c653873f05321cbc99590ad01e234e418284ef0e551bb63bf838f0d0e20dc36285c30b6608bc34b836f070e200c4ce893f0b1205e437693991226269c6898985133e117c22e91cc933f1cc4362836f0b0220d442d964512830c94680491390061cc42c08d75106a216cb228331117d1bb634387310d8a208c43483630dd920ee41281b7073520de1c3838b285e263c1c7877f0e621b142e185b3045e1a5c1b783890d0e264c401899d073612543e991e1239e20dc22f8d75130a344c4d3477f838e08bc477877f107625f23bfc22f070e0e2c3bf942f1332071c477838f0f92244c4d1885d092a209c40e94331189244e11781c711de334c4d747c98a9e32dc65a477f838e08bc47789af19a6267c4be8cb5045e071c47789af19a6268c1c7836f0f9225043bf898b133e25f41fa81f51ac216041c283892792209c40e88251332244c4d9960327b2259a489c36f0e6a244a4cfc22f038e23bc41dcd17135d1dfe2c48d610b020e1c1c4838b1996344c48d89b30efe1cd441b881f104a25dc4cc47c987120e2c36086c729b2268a0e3c22f19f2071c4d7477f8c7a18e4385c98b1a2626ca0e3c38f06de08bc3e48cf919fe05d40c7833f0b02008c00f83870716163c41d877f0e161cd44d98ca71a2623ac48d81fb1316159c06e818d1346071c4cc942f128223141988d2303d604bc5f541c78b02006400f81c7028e355a41dc38907161b0436389a30ace15123bfc38f06de08bc3e48cf919fe35841c3838907161dfc4c58ccb1a26307448d89b312ee263c4d18639133e26623bfc38f045e1f2467c8cff1ac21dfc4d988eb0ace268c41d8ca7123520ee2c6817506de0e1c1c5863d01ba20ec41b87d310ba2664a178941118a07ac3b7477f8b1a0e3c1b7822f0f9233e467f8d610b020e1c1c58637107620dc3bf87d32ea2159c4d1885d133250bc4a088c50662348cb344cff87120e2c2a78555134626bc9be854503b21c6c2d04cf986ca0e3c0c785c30b6608bc34b8023070a00441c58687027a461a66ac9771315241e28c89988f9308bc3e486c5120e25f23e4c22f0f9224762af856112f91f26117838f120e25f439883650d0e1bb443487c9194e4f744864907831e3622117c22f1a1e347c1c5922b2c820e141c48d0891b7236c44d48f5920e247411188f4994b1a844cfd64d10b920e639a8866868f0e141c4838b234e477c25d8fca845f08bca1d822f26d6113c41c81790d8e267c652897511ba344c4b48ca7121a0d8412587b3068d329611789b7889e4dac68a499f871e1cd42a7822f089e4dac41c86c70b120dbc1c383890716267c46e8ced136220dcb2b87d311be21744bb88e093630e1c1c486310c6e11b446f499f845e113c9b58839071e0e141c48ca72c823c9c4cf49ab9e2e36e4798499f8e6a153c22781790d8e16241b780230032007c008838707120e2c699890d132a1f4c42e896b285e25dc404893512d207aca4849958e6a0e1c1c58d33106e1a84351898999fe25aa489c6372cad20e6117801f070a00441c4936b089e25bc0698f26889f0e141c485731b4e113a117c22f13391c667659732845f1c6411789730aa2329c4888d13130a4fa46cd8d688e3308bc1c48385089a15e4228801f00220a64065422f934e1c644ce8cf906de0e3c1c3838b0b121b1c4018d75106e1f4c41c893f285e264c24a822e9073162467c8d75071e200c41987750b0220e445f8331029259a2117c22f1073105c6c09750904b1254afe4719931225cc4d38913130a332c67c836f071e26742c486c7100624446ba889b0e3220e42a880d9090e1d9442188250cba4ec421580fb03de22fa4c4cd1d130a25cc489cca7131218dc31e8912931333e44c4899c8b3f0e1c1c586a10d46167a4c4c36f071e200cb5d438f871e26aa4bdc1f302fe32924b1c45b136d23060d98450913b3f6425c8fb2871f170c2d989b1071e25ec47585730ace1a5c4cf88c1113a2652475d44d19a923064d8838f12f6) (ReplayFast.packedGroup 6 0xdec2ba81d10b8616cc34b8581070e0e241c5845d2406473c22d851f12ee261222ec18f052e0dec2ba822f03a2170c2d98697097611742cf84950ce111761c283870712116c4608fc486f7074400085c30b661a5c066838f0b020e1c1c4838b12fa15ec4b787310d0e1b0c1bd849512d650bc4bb893512d235b41b886a306621174ac6437b800203341c7838707120e2c8e78dc308b625a4689897712ea25ac6b68995103e50ca14bc0cd038e0e241c5837a845f03340e3838907160a5c26c837b09b20a5c066838f0dda1a1c117897c8ddb136414b85c30b661a5c0668385070e0e241c593132376167c24a86ed12d225dc4b546ed8b8616cc34b8385071646ec14b84d907120e1c989859f092a15d4338c985070e0e241c589771325167e066896f0aea267226cc29703a2170c2d98697019a0e141c58cb708e247148dd85292ea225ba238c0cd071e1a1cba8897c852f07442e185b30d2e0e3c1c2838707120e2c14b847109b2167c34388ef2cea15548db919d092a116c66a89988b3f0e141c591c5237614a447185612ce913662e185b30d2e071c1c7838512aa252c3438553238911c62e185b30d2e071c1c78385070e0e241c583bf161225544a3868726250a5e06681c707120e2c14b83919a7e251214bc5c30b661a5c1c78023070a00441c5829723761a1c477813d118a04bc7da4297838e0e241c58297068f35f42bf4297870a170c2d98697052e0e241c39313038e0e3c01180110ace0bec1c8849511c604f41a388ae87230e142e180230b6617042dd801111c204f445b8347825e3ef217dc38707120e2c26d8977126e262c46f966b11690a5e0e885c30b661a5c0e3838f004600441c3838907161a1c25e8955077e268c24a899912ee262c09e896283a3170c2d98697019a0e3c011838500220e241c581d1234a46ac34384b5097a25f417d8fb1045e04f20e8c5c30b661a5c06681c707120e2c0e8829723c212cc17d834706f715bc1df8944868f170c2d9869707160e2414b91e109660bec1c391c9079216048f281d1019a0d1c2ba896f12ae125428c896a868f170c2d9869707120a5c0e8838b23c212cc17d84bb1f9e06cc1c284510af50a5e0e885c30b661a5c066838f0d0e132c4be82fb045f15d44d741d1804600441c4838b03a212e4268813d1f9107462e185b30d2e008c0088389071607448f040cd838e0e3c2e180230b660e14008838707120e2c338822f1a260a5c34b8347019a0efc6698955128e1a1c989841906f6074625d813d1f9d0336338822f0b8616cc14b869703a20d1c066873d1a26105c1c783890716160c970839109b210c42cf91e108e23cba2cfc389071612e44a944d9870a0e241c591a523561a1c4c589a308ee1254483896687230a5c338822f0b8616cc34b8d13071e0e1420c841d09b21a1c8e340cd882e007c1c2801107124bfc17d944d140e10640668f1c868f0a5c0e885c30b661a5c1178417038e0e3c1c283890716253c1df857b135e0bec343841923890a5e338822f1a26105c0e3838907160d1c4db894f077e15f498688db003e170414b825c868f167c1178671082e007c1c2801107124bfc1a3936b289a033479584191e390d1e3388d131972167c0e380230b6600444a78391068e0beca0a94170279167e2a7855112e232e44ce4471897606cc7e742fb870a0e241c591a723be12e48f4422f845e170c2d9838507120e2c8d191d708e212ec8ee8fc70d3a0bec830917504e2476a238c38507120e2c8d184b923ad10961c491dc845f071c1c785c3004616cc1c2801107120e2c212822f077e343c669869712aa1a1c14fd1b323e212ec6bf422f884a19c46898417071e170c2d984710d2e1364343822f003e004414f944d19c50a7e1c2838b0b0606cc640422f870a0a7c11744d993460fd44c54471936e10960e38389071635f43388d13072326741fa898486f70e241c591e1083247c214fc425236508be1c2838b1355074620b891d0aba1f2447741c783a21dfc2e185b3045e1a5c19f838f0046006400f85c106f60e142dd838707120e2c343855d038e0afc653826104720e441c7877f03a2071c14f8ca7067e008c2e182bf0d0e105c2d9822f0d2e161423885b3070a0e241c992a103660c12238c1d1045e071c3bf838f0d0e170c2d9869709b10e4eace933d235610ac790429f871e08bc3bf81d1038e3624669833f0046170c15f855d0d0e16cc34b8019003e17041bd83850b760e1c1c4838b08e20a7c6538261047213641c8d1e9240e47148e9911f21fe4324336811107220e4c2f38617254d13661c283891e4e00642dd823900460e141c59467230e3dac1af88f488e3157434387310d8a0e141c3838907161a84351859f127205e4238931312ee24da14fc33f0046170c15f855d0d0e1cc436285810b660e141c487412a860c94b22886110b2205c41e86e91e4e4a8418281290366136421191e8838f07443bf855d071e1a1c2e185b3045e1a5c011838500220e2c14f81c7196e0e6e09e9338838f1bb414f8387071650bc3bf838f0e621b140e3836f0e56334c470858b073620cc3188387071211b44d888df11d218f446682971116229443b88c88e570e1c1c5942f03a21dfc1c78687082e170c2d9822f0d2e161428f85811a6a06cc69546ed853e0e3c0e38ced19a6200a238c38908e2)))) (q (q (ReplayFast.packedGroup 6 0x4d22238c6f30e0a1bc222fc33b2a851176125863926ce1962227c7230e3a33f41aa442580224e6c06193f8873717541eb9292872313949cf438f86aa0d441c5c61f2a490e267b6886d1a36349a1c2ce75068f0e141a383d5079639ca1c3c903113e01dc4b24385868e398c1e78e66868f0f4c1ed83d9232d0c2e26284af236d0a7e26084bf095646ea14bc5550ac2332211ccf0722fe06547d1422f890e11e44e141d1a73606d20e3d0272052116c81540cd83b60de2043ce351c9d008e3528824803f5bbca78401981b24edcbbd4011803200440e880cd038e0e3c2c08973129e36346818d1f133a008c44d81ef1ae21cec00f803f064a0cc419b8379127e24b40ec95ee803f329c0e38011129e074400f85c11a42239a01fc589007d008e00881d1019a25cc68f899d038e253c98788e702ee006409781eb1a3a26142c48d031b1a160465389110e7607dc06e8379064a2faa00cc8bf0023074406680230032007c0088087089e2022043c387071608bc0e887390472021c28c8d6484730e1c1c5822f285e074406681c7071e16042d993cf128a0d1c49a86cf052e16241b886a302920cc446e81eb025e05dc0b58beb0eea1f04185829d06aa078428087291b2625a406e8ca71219021e1c3838b045e50bc0e880cd071e160404385730aee0d1c49a88971b4223742c4837102920cc4697803f825e00fa043c1d1019a021c2278956810f006400880870472074406681c7004616cc1c2919b11d6251444b829700ea04f414f8cbb025e381a11cc1d1089e08e214fc023002204f441642978d9e1ce42bb941703ea05fc37e9415037108e611781d1019a0e1c1c4838b26d625dc14b422f83a20334227936b045e08e414bc969019a23740118019003e0044404813d025e245a11cc1d1089e0d1c066936b11ba05dc117896b1a1e263c1c780230032007c00883870712332cb4f846f121a225c06b837303da20240a58820845f033490e834683a308bc11c88ef052e07442e185b30d2e008c1c28011118a04f4097889d122d08e611789af019a345c4be422f838e11741178561073608e41a3845d045e158468b88e2845f08e422e838f0d0e07442e185b30d2e1604117423984720e3c3438731052e16340e885c30b661a5c066838707161b0cbbb8425072236d4434845f10661a843518989071e170c2d9869703a21a1c2a991fb071e170c2d9869703a21a1c22e8023070a00441c58575053d117611c838f0d0e1cc414b858d03a2170c2d98697038e0e1c1c4838b129e363440183bf133a5ddc8e688691b22117c8ee439b87120e2c1df8cd311b108be117839b0a3247da1cdc34703a2170c2d98697038e250c1c88023070a00441c591fb236647c42ba84bb027a2a021c8c387239908e61c786870e620a5c2c681d10b8616cc34b8581070e0e241c882391b1a200c49f88bf0662591442b91dd239a117c6c84239871e1a1c1c880190b76329c11c92ed0b8616cc34b81d1084a184c0e38023070a00441c3838b236647348f892cf218212ec10085e71fb2050417582c12a42445a1c8c391070e0e2ca17822e87230e1c1c5942f071e1a1c0e885c30b661a5c0e38389129e264c1df961113390d1e06681c707120e2c4a283bf12dd0bee24a81c989c207249a54297852e07442e185b30d2e071c2c0838507120e2c17d8347236647c48fb84b3097647ec44e8391128e0efc460857e87230e1c1c4838b06f725dc28f4347852e13641c742fb819a25ca14bc0cd071e0e1c1c4838b045e25dc17d89690aea167a117c1d1019a071c1c7802300220e241c5822f0d0e25544be8999118a0efc68b89a3027a5bfc477422f83a2170c2d98697019a008c1c28011071646cc8f884bb096622748fd813d052e15d490f41d18b8616cc34b838f03a208bc1bd839b0a9e11c41c8845d09760d1c2b3867108b60bec37687350e621c2a376c1c7071e0e1c1c486ed130222bcb4f8da111fa24ea376c023002204f42e185b30d2e071c1c785c10b760e1c1c48495133225244bf88e1116e5a7cb358da11272587c6c2836b124919c625d802300220e1c338434787360dec0e3838907160d1a338c13d1f8911761cd837b038e0e241c58347071e1174117838708e2170c2d986970716473c0e8845b06f60e6c1c882fb0ce10e4606681c707120e2c1c846718716008c008813d1fc200d41c78731070e473c1e4845b1b86153c06681c70b820e141c485670dda1b0c338852d104621a4bbb92df08a21f5c3a2923b2a2252647b587d521ed1bb6471812f115d19c63988001070e0e240bb86c311be229467688e108da50cc318949a88bb0e1c23885c30b661a5c1c591cf03a2116c1bd81c7071e0e244aa88ef077e268c0bb845c88e30dec1c7868711de0e2c1c481c712aa0efc4d18177045e134425c80230022117409e891688bb23bc000838707120bec4c5899919965a7c237891b1142035c1b981ed118a348c410439b86f608bc2e185b30d2e008c1c280110716117423884b3073511c601180110716481c266813d1fc1117601180110716132c25c84d1027a3f721bdc22f03a2170c2d98697070e0e241c5837b08ba11c40fa85a10e3e11b42cf845b239e12cc8e9459f819a5d444b44471819a0dec1c28389089a25ca22ec47106f7063c1c7829706f615d422e84d98d0e26ba22ec18f052e) (q (ReplayFast.packedGroup 6 0x4adc2d79210915752a41d548a99d1646fc1eb91f4914f16f42f885ef00d60092452c6cd0df5228e04f968291435104ad283be8397155c31b81ca8fef02fc084465d8c56110c3fb865c8be717ccbb0489fa48653ca008c011144d001600880048eb700443ad4189802206222a4c0110a91227600893fa913700449fc489780224f1a44ac0112b91224e00896c491230044aa9488f802224ba446c011287d222e008929c8c8f0044323488980224de231fc0110c7d061e0088186910b004495f40d58022035243bc011245921b6008922e804b004401245c78022171a425c557109521a638986b4909718dc31387330d86072c43986e8804353fc1f9400f8042003c0a0483b87c6181241bc567109520ce758826d1fdd1e46086866b0f21075e0eb84508b830db42e0430b89820c2a3f7c5cd0fdd20b690b948e904f17dc4c8474f8cf61d3a1dec0ed077906160c29768904b000468c4821800235da40bc00119c1200e0008dae8fff000469e47d1800233ea3e4c0011b611dfe0008d968e3300046d446f3800236da330c0011b0d059e0008dac81cf004413c816701cd170e1b892a486cb0d94a1445c1817258222ddc38d1cf516d690c96d28b3f5bd42b2458183d619820b8c33902e11366264971885470cc49fb41d788ae15bc20a416f8b9a18ba00ec167002e003c15181d7049600743ff84d90b81007600e859f02dd0a8e2c082a2870f03943d242a383ae05bc4018737003a059c00b8205040e082400782a3111a092c1ad889108be021444982231fde0e1c2da42a382de0074151859fa6d623fa151c01d02de200c39b92b119ee075c0b38205040e0824151822304961bca151c35b02ce092c00b82050412003c04282a308be22ac03985ba8547059c06c832506e6082c103833d124e0fcc4548b8b0b1205e40f780731246143c0a58c1683af0074105820902de4d249b5894c832301cc07b401d8b020644105820902de4d2400e859e832305bc3e88191279e075a0c8c20504125b54b6d401d803a2224105820902de4d2446b87d102ce081c23282a311a6228c40b88c6803b1f440b7801d279e5b540c8820b04124d240b38205040e3acc3bf85c30b3e1c64111846512651dfe0b3820904960d8487141918fa2082c104816f2692081400e93cf2daa1dfc47b401d8322082c104816f26920074007889501961f220c8c0f30322075e007801d0196170a0c8c16f041608249a4859f0fa24bb419281ed02ce0364079820b041205bc9a48373002e081c0078465010a0d8449988f712a222b4351822300e605241868cd90f8a1d9c0eb819101ed205e1118073102e0d04713481782ce081c104822300e63892404c0011aa5200e6a181668fa31f44105820902de4d240b3824b12991ffe104820509b238dc08296da8fa316041048205003a003c0658eb30b860814104972720211f2610282090eff0d84b6d472b80023572385c3e30ac91bf639989588de7422c1388fee82df16040b746f186c61bb612590e28ce307cc9fa45c1810a08141048e371c2a099c72f45b5840a081c1048e0d04c638920b7c16f0b69136610282070412421c11e9002870f081c104826304e208f4845416f82ce09e4102801d0412003c97681fb064a1704481889f05360a8c0b7838709b24ffc06588ed016633a226cd78f09b105be0b380d92c06168c4cb88c3136a140c0a5807303de05bc3ba877b10321d94a19869f092a23b4ab989a08b83059c13c829b0b82081410496db0ce24ffcbc74671801e007406585c10b87081410496da8b83059c102801d040e082400785c10b86032c1b683690e32233c111846511a5170e2e0816704f20a6c10580170412003c9ff80952f1e02141b18895115a01cc26c45c1841608241b6836311ee025446345b5935a16d4105820906da0d8c4a6809511c916d647f8205003a082400785b5134a1cfc2e080cb2db517060b3820b040a081c1048095129a092c84390030446083c49e845f125516d60b3827924f116ce11f8ff88b3f167c1ad836711ad167e48f8361119d059e0b382950cdd15de8fc906d04ce43c226cc2050412007a1afcb8b0a410c761f492d68637159c20a42a3802e003c04242a18b6a16f4303424f9d9a3ad411e8de4849b18a48fe422587ea1ffa109c12d02db01cc0b64211a322410c168910c82cf23c44538167002e081400782110cde0a642cf888e8423059c00b82070412003c1089087047a38dc2c0808484230844109888509b2242c0b3831b1212093c1268267063a0d7c15182a104490d7e105910e863b229c0b38017040e003c2c0888f010a01cc714431b86360cec48288f1041e059c2c085b28637082c103831d0636094638e80cc82cf1364485816706b624120b3c4d91216059c1b088ca82cf16041af891904a20cec4848915064a136448581670252243c2bb95ff2f1e06f21afc4d906c6242a128c20b040a0d7c48282ff05fa1a2c67b825086bf1364485835d06be232c67b891882cf229c0a488f1002e0814104800f111e021403981670eea1f04af683410b77383c1388e3e82cf07bc03981668b6723c44478017040a003c453859f810a01cc70a4581853219ba0cdc7770ef61e0c3b2819a89b3082c104809511960d441a988a7040e078439183231212136448c966b122913868539047047a398226cc20b0412) (ReplayFast.packedGroup 6 0x343e18b872e915f06fc4574d099a12414c26790569a13133426890829a0b13344a14d039286134499c4cff8da6171a639ca150d56171a4b9cc7312e658bc83f4cfd8086567a653c5b7194d28865108e0902c63a2a67dc0112cb933e6298950899eb12ec2688f3e99db2474674c11f2029338e74f8eaf09723a9a670d41d2a1131b62c28c6d08a1336666c84cd099e44ea66cd13709a2456266ac4cb1f2d334e26884cf2379332e26384c909864712354c6ad0d52171a660d4931391152e00881890a9532ee12f85bf057d32e630e872e996f1454b224cb5981e46fa653c5bf0d61321e2d79548990b1ac43974c818036056263ad43b0a3d318e33c9224989713bc0ac4c17aa4a16bc95049ad935a305c72a83c91ca5305e1e883d722b92cc609b888c9583494c7934a8181420e3c12c4a27813e032a511c01d0e6e225437d495b8bf2256a510c16502be3f924ecc09f2c69274e11b889b10ee07a24dbd78d04bd26d60f181dd037126ce0d881ab03d1169601780510b49228605086210c96228420a45a580fa1d543a985a5297d1f763ee848e936328843438a2287f740ec4d58093083e0fea4d7d12d05ce3e2a4c7c98f230526b68b68e57079a45824d5d03b08b640e24d3c2df208d269648f80ce934710649e549a1820e04040f442a982ee1b0c154499f933e26ec09989b8933f04bc09889d2933b035437c49998562247c0124997856a095c0124995990a0fca2a2c0110a89264e08e81588dcf1b9c37291fc8ba7174c01994f8932321b427d498f85ce3e8a4c5c2e72319262633c82ba930b150c4c0496f92de2614791826521d9261613382731db9260630e84148a8315046a7497f995a11fc51c497d8022152a130c34f04c125de138897584de3d024b9cc7305ce0b3c88e496f9d764174136900692d7403c762826d210125a6133902692cf27b423f8ba492cb22340844963a9ea5aca462cac1118a3d3a4acc75b2c59255e20386d518c611d2066c2ad01992556996845092a705dc399836d0ab64f349ca934a92a3094ca7a439187ba0e42481c561120511c6343856108e11b7e398870d0dbe1ada4a7c0e7052125361418b3680cb019403081e89297078c96092210c8a11ca040c05b0102016443f494985a6563a4a3c907128b069c0f44943928625147f084cb1f69251625984b51f79250eb688fea927f14549e1493d815207a249dc3390d7524e60f990c291b7236c49bc93702ca05847a649379c26058c6f948dbadd638720efc1df11b523360ef88cc926b077c99d48df83be237a2f9c1df0be524ce0ef8c74925f077c643492d83be2cc23e3c1df0f8d24ae0ef937e9167077c459492983be2762493c1df2dad24960ef97869247077caae492183be5d7a48fc1df2d1d24760ef97889237077cbbe491983be558248bc1df2af124560ef92fa9227077c944467983be19e2488c1df2849222e0ef888a823f077c08f488983be2222487c1df26a924360ef93e690ff077c43f485583be2152485c1df263924260ef929a920f077c92a490583be492a440c1df11011cbe0ef872e83d3077c0f449038e6258aa254c1df2f1212a247ed2472555169e2d383fa91d7509c64a47d5807204143ccd25d019d1c9e2dc85b10c091c862f387928b27546c22d950f0fcd077e99281de8b231a043ea41df8b26077c6988dcd04e2359a2c7c3f10bde180a235c44b27a1106e016823d0f31077e0ef88ea83cb003491941dfa546051417b923903be07940da841b08d61c9c390858f0b2254e247bc5b90d3923d602e94d491e30b0419e48ef8036097a476c2c1028923ae39081df06f1164e2c785932aad23a6198832f2941239e2f783c48f4317c430244dd89ba4a5220dc7a10836163c2c8829711ce154c5a148e78b22163c14b8b3a8f97036c31b862925311656005801b028112662ec84568837106c6af87a109321f2c2a781df03ca06e41b483630aa61c9c390858f03ca16446098c4b08be550c159922506a9126620d854f03be07940dc94fd1b55106e3d0854f03be07940dc94fd11ce358c20d87210b1e164466483690dca304c4748dc68837163c2ca8553195a23ac6ce845b1b16106c2a78499089923aea858d4b04d63702473c58f0b2616442ca88e71946125464e48e78f4207942a7841b03be06ec06088e7037123a617c954291cf1f2c25584b511d2239c22d841b0a9e113424c92511b1d23a62a785910b2a1054a638d6e91cf356c3738da48f97163c2c9859119821254664441b8f42106a21fc7cb27a9106e20d858f0b2210fc64647a18a9e1c9c39086fe887f154c64b443b801252e220dc43b083610cc2138d988837369420d8db2887716442ca92c32a0a10ec6c1843f19e910ee21c843b1a091a963528c25063e138c33687a129e507063268595038123962b4936e91c721cc3e9886f103a0bea18fc6a52bf9033619d844f2cfe0c7c38d80cc91c33d1c132910091bf00e499d48dd94c614545e048db8e7e5e2246cd4f5057d22be457815109f5235e2eb953e91ab062c36c94f506aa2cdc469c1bf077d234636695c2919f09b484247b384961ecc9ee48cd80ce559a465c55b2e912326209861d0dfd231e866901704ce443a462d04705a6405a461c0ed004923060619598917f031cacc48b7ab82491cbca48b5890227b2457c4f927221a9c15d48ad888e))) (q (ReplayFast.packedGroup 6 0x104a5bcc32715150ca66cf832916f13f167e295829d0f1cec7434cb9acb2246a30cc6191971402e4488564a0135bcc5ce4c0396d211e45b049fd9806121c23c89fc9807281423d8c02a00f2e545ce848113d13ff660d97a514053fbe16682e320353f56237846d283a07740f3930094e30cbc5384f2b886e10747954fc99f922cda23bc48308ee2e9a79ad17f1e6a064c7ea4ac1a83a2b027f5d5f12aad3f9e1a494ab057d3f862db85af0b7e25527eecad31fa70cb461c4fcf8b6e16bc3024fcb9022530a7e4d41d24a53c1630f8f0504bd324e50f8c7f0902324a7e3cc6d08ad3f16940951099f3114467c84569f83329c397431b8636115a7dec4b3240531162408c44916b2efc45a8ba49f732244239436583d604bc2b083649f6f4bd44854fb5801a4c9a4cbc209132d0206009808091c7154c471405586fe015264dc7311935152600e85489f5f07ac7d74d278bee4922669c4c919a51fde06f87f6800b16b400249578e6a349a322c64512ad239639c88e491af0bb446b4dd189024dda413c67d1ba11b460338826830b1b440c2401983da006201fc1eb007d3ec619795a899370cc464d4faf82964a0a7cac73526c5195e3578656911f00744474c9d88f6509c55b850f19393e262ae8b429a430b841718f9a9583105c56047118e2246fc7a0843123e93186690842f18c134868a284192299332e25f8d2098533e246658c289f1346f48e084cf1f6d3cee86291e323a247d404c90fa9e533ca479d431b863611426c9d00d1b2641aa7c2d04b1fe64124826809920093e0e7b390b29a5f00746974d21898a34827bfc4ad098e3e526d2cda508a13db617182cd203d341625b8d0523753ca6794842d086644e244bd651112d3ca68a691310872452a21acdc11e5210d477a4f3f8a065b3a79dd157226e10bc8a54f2d803a2232794cdc1226d3c8e15883509e1b558c7d39041059e442a783c701114a15f2782c34b06093b9e2df861f1a961cba697c63f1a5d3b96452818c94971a845254d03a672340c9a689429dc3047c4964edf8c7e1cba639cc730e5d367639b86cf19d61bfc1768d9d26313b7639b86fe9db3427c81e823d1cad0bbe02382ee9daf02ac2074ecd9a3e0afa765c06525713b1e2ff85c69d8b02f406180249ccb10747324ec38a6615ea75ec15511393aee48d94049d4f1b3c6754e878d9a1cba49fc1eb127d39ee09b8139004939d60f880c7021139cea2380c72735398e7318241047e3fc2731ce15047638a272ad1811e0e10f48b04e4789a212f48b14e3f9bf23d9411e8f4e91531c8c4544e37885e10dc78143cf9c6e0f3c1ed83d122dd38de72b917d07a645b271ac3d1209138b68488e469c4f090411d8e2c9c4b242c1194e0f97165704a174e038b6e16fc35889089a2f17cc68b4dfb802224526f1c1f9021106260c485469bb309bc1318ee49baf226c3e34425803a10940dc4dd5860a374e25283889ba30d3409082be9b9f438478682652085373618290c3057d346e9cd92d51a35372e537822315113726482813c991b32342aa8b229b8f2e6c2af8aee9b8b246c34b4dc3a7fe14926e0d721229610c477f4dbf9cc2394c2688df89b4336847104d899b123ff26c6cd8d04ce09c48434da19b4238fa6ded0d12046099c8954dbb8b5a16dca6f821a9b732fe421897809b6f555c9d94db59b6a383c1358e149b6b099c1388e369b672414b1c47b9adb61ee4134826f202136c679b906f04de46024bbcec312ee3c2a6d7cebf1b5b09c47834dab886e17a26d4ced704d63bca6d3c5ad0b721a5a6d2c4150a72115a6c2cd8520b241ac1e98e1a9b470f5c2ea4da184c6397a1e7ce55079e396a6cbcd97217d36760c5857c8bab175411e95bc9b375b9c87d4d99a1e6098c8c045d38ba63f5a6cbd0b921613656804826b2079364e7fc905b0132418a6c8d03b013240e26c7c4170fc51f76a8d845b0fb9185e8558423216d026630b80989b1b3fbc1358ff08133026422d94b12a35362e86c82632255362684582632149361e874904d04ce46c26c2d6a907b60f3c70c4d838c3e096a6c0c26b1db535fe6bf827504d63b7a6bfcf0704da43726bec4111e4d35de2f095569067354c00f8241047e20cc84c4d758c3e1cba2f4c45b29a217a42474975a31625d483e4d71a0d647d41398f329adf3a0c120906e9adb3cb4b6f4d6b84de3c026b4c27104e63bca6b3c273227135968158efb04e645326b1c42b1e09358612c8c81116510ae21591029abf357c13a826921b1357e895826d21a135762be88a50b09356e10c92310b5e002c2084d57881a51b42074d53ae46354c13697309aa73ad41338ed69a93454c6a4902e9aa300249d44d4b8bda1ac26a1c06b113534fe48d8679060934f670583d71c160f448d08faf097a466269cc9f100ea2e4269ac4570ace5422699c331066e2f7a698c4f10e5d34be31185c69a5b02a412f43b7aafe0edca284d2b922e4aca4e9c5f100ca274a35ec7350d79349e3988cce9a4717442ea96e321091a662eb891b0d3134866658fea9147010445149538c52254a68fc72f19ff242467f48a98c461d6a1eac8a91a3e39bc1ea8e829a3f0f641ed91b09a3b1c8c68e489d817a227268ec6230d5132060098c809a3723341e24d19923a4052200c4010f49345e46683c29a2b01941184d1386261cba688c90b046d) (q (ReplayFast.packedGroup 6 0x16fc310861f1ada245435788cb049e0f7c4aa87ce8bd300743ad9556849f093c724909904e610dc7099029204e03d42f44df58afe11340684563a11e0f6c8864251852a08ca0b2c4f904a213ea0b1c16502c6158c6fa826b1bf117ce39785f30d613c06009818d00c9122e004848a9b17362c1834de1a132398c6f082751bbe08fc758415382a648f26f0c23b048209cc6f048cf9d92233c8094e2fa83a0a6a70fcf011c3e08ec7174f01848208fc7fd4eb584d609c48004da9898a131c7cd4d5f9abe36a47804d8b80825b326bbd6392a3a045c08a89a1179935ae6c590329ad345348928d0d84e240aa3a5c74b21ba35ac81945e1808217840474cad82420afa545c2932b820fc2069c0a101a5232e141923c8d6701cc0f78d0c800b18240028397a5f2176c2c7432b865e2a22002c0051f9600142eb86030bde17b440895572be21b3439d8916800b23741cb8ad115a6232c0028ad50c520cac3598e9104824212538c28321ed0e5e46e88cb000a555cadd89370c520e5c0b28e91098a39ba49bc51519a11d2e86e8d690e950e5e84c912b206643dc141826321b1001633788110d02182446e85d907be180c9a185ed2132392428683992aae56ecaf8962d072e18a400281db0fee32b2465c681038e0c1c17f811919ee30fca8e963904be1ee227fd5cb09fd178608381011b65158e51093048787090482a433786da1ccc31480b90ac6068c3c38789108621cc9c9432ba2b6131489c43278c521ccc46541c7866e418419581c7066a29f20e3d12d126e071c193829507860cd453885e100410f0eaab8b670bc20ca2193c337038e0fcc5338327151624dc14a8d76838f418419b89370786051446e85ff053229f44e4820f1c2640ac07a86631d6a40cc0e38aab085e107481292112051071e81589c91c2603d475a90d107be111c23681c7156d434653e90250d1a12b481a94692059418619b8ad294af0b8c892433794ae367c830833716cd418652b8d9f1781407e1ff844c94af44b449b8a571b3e555c5b38329052a178252bc51511ba24dc0a2829907e6083c9988e12926f24dc53e81450656367c52b928b26865bea52bc9370a2a0fca49bc32b126e295c6cf833515ad295e49b832b041e56ec52b4937865624dc19a8d9f15a524de0a2832b041e295c49b9061203e3d3467b813314994186195820f20c24d5c3469034a0c30cac1078a57126e41848688cf714a2083c0998f4ca1a3407c830d79f15b5295e9458219205d22060808880926f0cac107893714ae407e67b813e94af1a6c28a8a56926f051449b4a578656083c668862914ae4b2c9824a5799a21a3c81a432b96ce446446e912c86530ca4533832b14ad0ca619b8328a01b0284713c2872d113706806826b208116ce71385b298e339444cacfff20690f3e03293a887870f3c5b383cf2de20f0c4ca8dc10c120a6480f4995879e5bc41e1928b043243b21e7c3cf132a0fcc879833914f90f3e1e1967b21e243ca1e1c3c316ce0f0cb7883cf22324a2c30494b526b6181c33290608787504487e8c71132a440c14c83c298e3367c6389411066a083cb3d8d4d21a23872899c62916d944b69458219252144665318337178131c66388d9f15420cd453943cf879e4456a5a9404a21b0a6450b8e12a11f3614138823d211d440e88691031c4d443670e823f1ff2440e2eb87a0a1ff4b8c32d50fdacf643ca87bc5e10462570411981552f2143ce9458219268e5bea50bca9f00e6285a878cd4d1b3e0cd46e08aa121a301dc4e6501f94c60cdc69c4dc19d1a0b7416f8e1d25963812638d01f172116ce2d98e1c8d5b038c63d43cf879e1ab4b7e82188d5b0f3c356899525211ab61e7967b21d90f3e6a68dc121e231c44ca860907871cfc1bc81dd03b62d6414a85e11a025e344ba88812a4a541c9d4832121a21ab46da8d8d078608fc1e78b5c98e331c4b788d9f041e0cd44e68aa100ee388c16c8e149b0b384c72282711c9d0f3e1e782711b0943c697c821708ad31c6638904105b241fa4d7c9af204543b6817912705c645526e0cdc11a9a0344aa1873f0c11438609082bca1bb3bcc81182732255434684c8a2114a94326adf95969b8305146a68dc096f3367c19a8b789b83370414d873f06f207743318daf0f7220b459b87a49b830a543044435886a370489850bf890e280a85cc89108d942de21891689997332c6144953892a254a6a6c2990c1125de22b84510a6e26024bac9751a9a25da856c59b298536460eb8fc69a6b34d4228498fa00636447f842cfa2120b3c7d1486585c65ada3e6c98f2079127e432849f0f9942ae24396b8a13f13448384c9d993a33023e6c7cd238610dc78e4d03ae0a5c022c1c5971a06160a848cccf195b28e42408caca11700ec0d781a912693ace28a8a5e9b6311e46004d4d84ea35326d7cdb11b5e09cc13a903c8f733acc3dc40999eea3d947cf80991f413c660998131148d32262578f18918b32244625087a9c6491a840c3b307fe171a35fc1e10d7d1e6601c8798a0e712547d7506782424e5a68ec7291a392d661f98a7107e62d641988a54a0c7206c28f4d058b0650ea61ec32d1879340e008872e9287340c4a184cf1a09418637a8916a0bb1b3c48b505b9062296a538c33914e1407e5ae833714b1407630c840ca02315047704121824204740f4500f8c32) (ReplayFast.packedGroup 6 0x2bbc1b68bc2906320c482d8a75066a2aba765cf031d6b436c13691689c97139c1df4df5829200fa17eca2105fa147c3f1d5d70fc62de65318b7917811f8e3f183391fa536f60f689c898ab215c35a4b7986622dd25acc36118a92c4e1b6836316250ca61948b7916b135ae83b84bb1ebd2f965f28b9a998f156c663492586da2b7a17ec2fd2546199433182951442147ca3585ff07c617f41bc81db124a357c00e85c706f2076410c8a2128de187c68f83e109ce040a1e0d0b522710bf6510851f14420f8c33283790cc6076c4929543052a575c2ff82990e9635dc17e869d11aa519461f83c091ab35ac75a8dbc87832cdca3288d51be90bf614c874b01a2105c2fe85ff003a171c30683c70ca20b0417e830729861b7444a92e70782215422496b31152023c0138e4b1d963b8c812827122713b8e9e5902d09763d32765d0232796448a725d0991c5a392471ec5cd2a5a4b7a70ec1e103c601aa27ec2bf28f213f2231cae908c62b726fdce5105ce37da6e0c91d094136ee48d94c286530ca45ac44ffa72213fa5f2cbe513d936a61f9851514f931866309139225e44c26cdc01d1a3e1c8c697867906a5364e07889049b17005478042bd857a23126c2c26f1bdd35c65568d49938212045524c59865e2a1a61bc61f0db530c6b358b909517242c7654a7183f25c6a510d2d70009264e0d980d08577048415d49559eea3a741368faa92130ee403548fd8e5e245c32748dba02207a2465c47301da4ea23f1cd6d15a51e6e6d48f8d099244ea2f4c9170b8d16ce8a985b31dfa09d489345b3a5464a3c817432b8bb24d0a127c0b9016e27420e3c06710da264a002c24f0c120e5c12781c70bb24d0c2c3866f10221a04002832b276635c499a8fb91a9216cc45a81f702110cae12781c70bb24d0c2c38681000a4a4419585e90ac50cae00285b3049e0a6ca0e88b520d647d4138917c838f00144ba824f0c120f1c3408005038e0b04948832b01e617a43cd8a8b0fc63a2c86291bf073647d23f1c26721125bb471e479b81e618241e38e1d20a241f4835842f0f3616cc8698ff88f372a2c30445e985265492195c1c7000a093c948879b0bd218241e38811058249042d9832b2796105cacf80d1008233dca61830686570cac8df479b849e0014948879b0ac50d1e32683468f371a0492093350b660284828860920d60fc43428b9b116a17bc47e86030892175c83d84cb20fd113e08682a485e30cc45b8424f800a093c95185db05e2181c14a8dbb07890bc6002824f25460bc41e2c3c5089e43ec134918a889f09d413690de878b3b8c7a0826b1e150bc612792f907e248cc005946b0cc619940e3829504ba51bc06689091dce13c422782f10711093e00281c7049e142c9d983c5049d158e2b185e99b3609c413390de8ac7370483e43c585321cfc14a95432a0e4ea2127c005049e25d21a3c0ef0521093e1279767038e001412782c105321cfcaa180d1082e0d1c2d986632a860f141c28b8c878b541c2f794ef0c0e10142eb8bcd060d0d1e725902f2df644d49e583d72291093e00281c70582093c14c8665068e161c1e2800512e90f16aa18045078e007416093712a0e023c06884171b263cec3f182670b9e3de48448e3d02be106a1a3c005038e0b0412785b3068e25d43328c36868f0fc42fe85ff0cc6199414c801d000a246c2e383470ac6550c0689507078a0ffc3d281dd06f10d1e2fe85ff0cca198c002891b068e158e38893b312aa2e6a1a3c3f107720a6400e8665000a071caa183c70582034420b87e314c6236c51093cb065709c48b2424f9c9640bc84a96fb005a4a2c1e39153229209ccb728efd0f2e1e6c3a287df25be44d42c39211227a546c8a14163865a30c2002c24f246600240028163052a4ea20b1d557000a093c919800d28d6176c97c95d702c659ec2fe83f10712198c332801d125a13c46fd4163849e51ac95183471abe058c569832b14c50d1e002824f038e158c332923300164a8c97c85fd0bde245c6dd941d068e2b044bb8c588ac71994331891b05e2176c00e85c70c3e245414a844f889e51ba127c24f2aad142e14194e11196004c181c0cd04b1093e00286650606198c48d85d7003a29c428585fd0b8e23742f4824e8a1729c400283030bae5bc428593471c9242642b18d8494e3001433283030cc6246c2eb801d2cf637142fe88950b8e24543578d8b14e248a4311921107e1362e002801d2cf6198c33283030bae371444a89150d5e23740028299038e550c6bb80d127da0bf4225856d2d66362c7bf8e2c9bc301cc50f4d8ba132398c6b6827111b62b4a6b6c3390655327664e949686070c0c0028665038e30deaa18d8a8607001418188dd0bd2555a285c0052de2142c2f4c5e914e237822f4c833052a43da181c005003a071c33286632cf6555c2ff85fd060631cc2e3867d05fd0c0eb3d80050cc619940e385bf06061cbc36a8feb07be0c1c9638c3686070014b3d85ff2aae23742f48663053200740e387230d5e0c0c1f883b92452392484c8e2d085e1f3c18387e3808235dc09b80c100490c0e2df801d0b0e011490887e30c460284047899128424b1cb5983028bd300143318665003a354c6b2967b2aae17fc2fe824f0bd231cc2e38d1f0cf6192c27c8d6d07be11443e7424facf617f42ff83c72aae23746b28d530ca2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2cdc3dc512f84ce3ba25acd297062611a25a4c6650c312c4e33b8914941f2c4c5ac8b4893eb282c4fa89ec93ef283c89789f6a263073c07b4f0f84ce436a6bfcd7f2db138de71b8f0ea25f088c4f850b7a16e09a413a84d121d542de2688d819b023c7a732ce651cdd3c3e85b8f0ea25b3cdc7eb8193230100c60188ddc915f4e444574f2b81a206c44d24d099a123d42065c01d004a3cac065505b81a2010482d5129813a03c2814c6a1205144761b3836915e9421e24a8bbaa0a70d9c4324ae386ce0d6c5714c738d0e424233dc75b0cf631ca816d02d178531166228c4c9eb312b47ac4c978e621ba259dcda728fe15324d7cc9716462d0c2ab8b3a91cf239c1f842d98e6a1ccc5a442c5858a26bc16c82d521050ece1d98fb8a06b029c7dc4d93aa3a364c09e4fe7983e154c6094f2b9136049a3e5c7330f950f261e495ae9997140c66543a1822e0e82773c0a91fcd34862198f2a84630184118428f8c360a3a4c2c0ab130910a62a784288d4b053435249d3840e274a32ec4830cb90ede2d883b691570dfc455401986e60062454c7291151331e30d8ee6884b07c421242a98ab60aa24ccc20b1331251e02089468f9712043e548c9814623223c8c2d30f2118d61eb97028c6718cc31a87928d53389c6a1428d851a16c498d4647998e2d02157c2af0d520c8432392ee876b0ed488f416d867205b24b5cd2112d53cd60f081e720a506666e78199032e3a6a6ecce19242508e611c8f349b9f3e2c89481951de513de27b81e89b9b50ac6e64d4386961cba1a3d087068d350656f836116b50a3e1478c7a9a4337646e74c8b858e488c6a181ba935f410c16e9190934f26bc16bc2db05ae269c7a742d785b20b5c7b049af935e348481a82e51e99295e52b8c8b05b20b7481e4a579916295c81542c5858a44a216dc2db05aa0b747d64cbf997e4bda15bc121056d262e4c58d412c623d6a759ceb3176614245334eb38a0e3aca64bd693192d4426541850918213c260f68487016a4a626a4ce5901ea3c22117c22f1a913ea67d4904305ce4642324c3b30c9211b24c5cfa713164102448d11d17d103b692395c101d91e9644887a489c7143c350814b2a7a138a6aacd5509f108e68848238a1fb3f8c90584bd23fd0a36a7d818121f908c61468230a24f046c4c85123801a574246dc4e909ce236a876d0ed1ff919ee33d84f8a23f230c239511d983612245014401804a230c200511983ea06d288bc1dd24ad362e6c592b89993141c4e24c97992e156466448d38d4241d215cc8d305713f56a4e8fd4a213065c0cc8ea49f0304e443681ae859f0b3c17082c91f0115260f985489fb33f647d1918305a64422663ccc719a128c651c85531461375e09c8dd6a21b12841c44d31923a34c201ac02f006a37ca885c5951189440e0d7848a81db11bc23680ed2e2143f698d94fb0b7225f2855ca6f00e62d427eccfd91f020b9488b4fd985960b347ec4c93a156324a87dc1e303ba06d287bc595028221dc08c83229d130c441898e891a9e07a2879c2cb1ead43c64e48ab709022b424fac22313e942ae8558a2508f228d2876d0910d12507a342c6851735193e327872e918703a446150df9d0a08f486050dd824224a2847c6390c6e2d3a0c2c185056d3fbe7f796a2835f06bc0d481e89edb2e2c7b6926aa0f32e2c7b6942e8c9f242c3274d31a58e14cc6988a58a0eb1cd4ad186bca0a702bc4364fbd860a258c1c44a798a0e145453c4fb7a3e647dc26591ac9d1307a41a690e09cd321dc191418d90da0634012850100c607a2618cfb725712e4e73490791d112dbe75b80f52079296648e931a86172dbc5c98ae51862296214fc29f06153a26bc290569cd3420c83a9052997f3a2473484b51ce10a7e14f8cbf0996423a65fc29f1f7a4702646d26b2aad0c2e65f830b238a12b49034551991a15442af8b3aa1b306042a350d39686154c59d45f9ab8208cc68a85f50bf207840f190110a013db6b5994f5110508467b68210904f08cc68a8827121541e626584b320f1384671182cd1c21434605a80f8a17f1284b2c8dc0a16b596469f4fef9fde5a927b6cf6d21060b2488f4ca1a16a42fc1668ca0a17f4474164907ea16b463488582d12081425659f89db09022cb2498d41d24520d1a045c08b1261423e25a91b492c7258ca3c5089a1122fd2432d0431e9e065475b47cd90ca1f32844d0bf18352196432907105ca3d5a830c1570d5e236ca17505b835a2692477c1b1035624ca1a5c61f069623bc494454d80221532819cab3110e0fca671cce319eb33d4b9a8f20a05f10bc20e915ea05b158457742fd85fa2e6a814c8e32eed409e50f80b31645323e6478c96a04700d40178df8a02723340f480a500493dde2f79374927b029449e4e3584ce3dda70cc00d2b550f261e48e351c2d0f261e483d71c31400648f8bcc9ff7046449142f1973e0bc452d4fd3886247bc25d8fd68a23144c2888aae9f373e8c2178faa925f139c4974f7f879237f2002d2ed000930de1a58c369ef311a42bd424f849e2b9c05989e89b4336d46d04f41a2c245d421191809e770f2473b4e059c0a13447464f0b801648ca66cc1b3277d227e44f951099ab33647c68cd51f3535d66ba95489e03029c20942fd890a27b2002c2fd0a4a00124b3c96717193bf6574836d175524964928b6c9dc7) (ReplayFast.packedGroup 6 0x2dec1988bc8987b478c61e8adaa3c70ce41978a8ca1171cf4a1c4f35a65200ec89a808d010a020401d913507f23ed49a0908b1e6a4f8c8f1825e9e6b550c680871f1e69478e2df85af19ee1a5a845d1352115478660d82991405251689196ad0a4a58e402d805903ea2512696c8af0949317eaa48d2d0369048e0918c5ea3bf11b4147846ea3bb46e48e384bd1f7513de27b872ea34700844ba514f83ee0de28a3c925234542960e18d3e9da715fc28c8d3a9baf375c6e445c383d6170a15dc67905753b3e769827304e23b3a769d0a504de3b4a72ad14f1f2612f48a346c5825e04c456f445d8e6618a41b186c508b938de2b5943a9ba318e431481d28d8f0dbc3634ca59c6e3952640c299016e278a485cc8112790676391871d121606724c4c71d062626223fed0cb047a42121fac3f51ba21ff47ca46c78d8e162465251d9822e1c1a477c43b11de03428ebc2e9042d474e21e96908c03175c30051d188964cba8e7c609268e00128e6c33b2641368e21880f51b45022689a83e70111472689a912187ce0232888c37503d1408616088c51bb322046ec4ef1a2423bc481082712221470e89a925ea3574be4002513f87d2126a778d11125463bc413a9120839b176c0e65117a26a0232441c88317154436032887ca1df175c2f494c280630e5441780309a4b1c7469250d58dee1bd4853c9170c0517a637b86f5123617a271ec42f1c794236af8910c9ed7382c681823d1ed5413e0f1817b114d3de6046800492d343544b4913e93d301d44f44f598d9e1bfa68bc4eb1a2d1c0e8328e430e06098c138842121dd3cd64a7829a9e5b30dc0f44c8b803a322a75ec01d1d7a488a168d0a71fe20b448464dcd88be3732744c71f2a850aee74482ba8247048c2638f588247413c2588f50822f045c09148df820a237a602d53b144122160d98db287d714cc77042c7853202320d4c741123650ec2eb8dc50d3a17f437a872f08ca1ac2091c5190762048c88b8472827b3a142688e00822f0ec438f87290a32573a08ac04703ee045c49540afa26a011c00e80af03ee045405e8964822b011c00e80af111a0ddc14981f7053222140a0833b0bf2038430440af852604dc08d81191c1e0cf202fc0af00be04540808117858e04fa08ad1ab015f02bc6bb8115015e007417a829305d6017c02381f718ea547409e886d120a045c602411580be553c46e81f7008e02bc09e89050202470a057c01d05ea0a4c175805f008e04dc0578ec5017a069c48c8c0910da3acc63a8562815f02bca1d888f0a4902beaa788dd12e9017e023811505ea00748e481370366223402f88dd12ea47240238115026e3cb417a81b3003a223402f851f09d221b429281a905260be417580af0e76070ca0b85790df62cf46c18b2f1e6902be14980af1cea0fac8e68450815f3de48e680af1b06536a8e6c0ad0f71017e0fb856b00be04228e4c0472d82045414982eb2a3a302408a8d7705ea1ee28e2d45d24d60cf28e1d23912e9045602381f7074204fca9581410366241408a82932472301660287b8a35f06cc6bb51ab808e07dc495434f91660d3c054861b2b153bd68a5872e808f0104149800b05321a0412e80470f71359e8128d671de944d6a2b810523563c9c1499587226946ae8d791ab237a561c8d5810512e946f696b87ce91fb186447e51bbab0e0c1a8dbc99b2aad46bea2b81052b0e46ba8dacb370ac546be14991ada26a11428d5c29907de18228d3c01d0049468e56f8a5516c62d9409784951f49109e8d891a3084e46ba677c43919dd10fe1b780d9087d46960468a20a0bb171c82e9548a3370b4cac951918506142c93a518f8af206f28c5c05901e108ce15193bd2bd9049e0f18126833b0c5c11940b583da02d40ce44558c961152354c6a9181146262248386a2ef031c6bb510584ba096430f9104a297187c12e46d383e206ec09b81391e590ade15b82bb02fe1b4c8a58356a2eb112c380516f81424aaa8b6c0c703a103861dc80e083a307c40e851639c164a4c7b5406780ce056235fc6bf11661afc4885139862244e28adcb8b02ae44e689c81e89f8332047138fc104b9038643680e0986f13a467448d18cf230dc39746f991a2260437c467789e217dc33b86b0a1e72044a024f79a82e3de2796cf2d035d31ee38686b6980b31ec60288b299131ce437d47158e2a32226a7d70f20993336b8e8ccc910f43cc5cd45438d1a221a130c0ab0a86353a054c0a91a9e187c13051558c3e1b3c9135153a38e3a441e691d4a2a3040c7b5823b1a05206e40d9272a297549454085bf0575452643d83c09a47348c96950d787d25d9a6a0d0d72062099c8ab4ae395c635028a2d4f5187e15fa8a1c5dd03f932ee13a8e148a87150c20948f78b5a23da1a4c0a902420d2465d514182420d24494513d99c625548c384d11d693b9661f8ee49a1f0a2c687513981520d24a7690e0a26f048489b4ee79dce0c127dfc3cd1f7d390e131827121d5384670882c905c6390a89bc2bb2cb2262287cc5b70b7e1ac430c4ed7853243e26b1c5391dad32466b1839305c632426b1cd632b4143e696a85b49b632fd46d88c1aa0f743e48c4826320f543ceb8a8b8ca0371074a4c4ee783d2048477342cf859e406c879903c824f079c09388c29ff757ec5314dbd83d636f268fcd1f1ff504ee845813aa26b)) (q (ReplayFast.packedGroup 6 0xc2a0c6d43b0a9e0a4c14c8b69180644cc5b68b6116962d7c39993e5106e15d43d88b65124a58520c2c2c1030a1a6c46241858532061406f828f22961cbc189833c830b44e489b4083807e017c1bb829303ee063404191350aa22d9c0c281092c9e549415d8a331189061659b81e30202037c99a828f181222fc228914b146640b488e8d130309154689a837701060634149803f166e017c0fb8299067642d446e855103c6079c08080df117e1aa4459845312ea15fc725851e8aa30074084964f2a4a0e2c05080c50b6e16bc39786b11b8a21b47734425a1f61afa041c18d05262c24847803f04920a64a898ba516a21ebc5e1403f80be0a643dc8101020a109473a803f031a2efc531808308c718a45e1408395de3b8c0978faa807f1ee40808105084a39d46a681f725ae500c41b851908c600fc5208a6114d2254c52f403f81e60a4c3dc81051b423534212943b0896105c2a8863508c620dc0fb9403020239d4058803f15e62f240418bba807f118c01f82a8884b0aa421284631002296c01f8b9e88c70aa414c8a6508c62f12212c299031a109231ace350c6a15de2bb82711e1d15de802826b206d15461e38da11b32361c71a9690884b4324a898d98831b017c1bb829303ee0a645bf93230dfe25b49f686cd1b061ee408081051dc235340c695130aee15442128cc3169a5af428f418d85260ddc5bf86ff12da360c3dc86cd03ee4c8c0808ee1020a4fb45a7801d1ce602fc0628b4d145a063428f4b7f969e0ddc14c8b738dea34aa5a7c01d06ee0a4c0fb86fb2cc61c0461f8d830f7204041f58b4f1aba02f406189b3169a21b428f4b4f85260ddc37d8c3f1b061ee46a68d25003a02fc0628b4d0a3e21b41f18500969b23742b14a2d83ee040408f812106ee0a6414980c5279e007428f886d1c1e0cf434a90d5003a4fb451690128ddb3c2c97c8377114a30fc37d829313024a8c7938977169a2df4b8f86ec85530aa45a78bab26d62e925a7c2a905262d3c1b98299174e423c52e83250c521ccc3e48b9706d20d8c5b08b7f0676508c04a8ba916e61b0414e9386972f0a645d3862905520a4c8478b4f00be07dc871824b16fe53d40bf8ba30372153c37e42a985262d3c1b98299174e423c52e805f15d20aa477e8bab0e5618a439990e31f56092c0968b7f16c253d419d8ba317522dcc2ad86c30d464ba2154c293169e297402f8b971732438c7d5824b025a0aa25ccc299174e07dc3158ba528062e525cbc36106ce0aa65bf8b61187e0bb49a4408383d60db439981a4807f1cd43dc92d7053200fc4008083016207dc5cb80c7280620dc5758bb5175a07ac1b686870551118e01f837705322ec423180831611118e14c9437177d00fe19284db0a1e1a840a58563007e1de442d84630532147c49f8cb715e24dac5e34463807e1a84287885b064a1af201fc50f0ac6136c28f814b0d420c941498299007e4f3c9b597a3242a118c400c4790c563662231cae720e62e6201fc7b90a1e158c26d8521078e147c63a886f1002052c0828da100be0c94149829908c600fc90b92090ad6486439a8479174233745cc5219978e2ee434387312eed482614982991a0a53d490c8479241148665738b4d17421ecc5be52178f72143c2b184db0a3e052c350832505260a640638837242a423c83a403f85260a6486480c7106e48543148b57177a00fc57a521596a62bc45dc803f86e6037401f4e35809e01449d48d8c88c70a6471a812f1b32432490a80c700a6118a6cccd9920dd485614c80f32192105c22596911b0d38d67eb8e351ead00ce0198f570056386a909d2bd0f8221e2904cb5315e22f1c3d98b829b0b32ec9048d85262148261388e2184e6379a65dcddf19763882903d54300be24e2902cc090f711d8e05e81a70ebf21dc4d042818292088c06c80730d3e1d8c3af87c3257a0c343898280a3cf0cb41118244a1ef1abc42a4c7b8e0a31ea809c0d50dfd404602983d307553e5e20494089e4706c461b89b2876b16fc1da4cef885e33ba199c017066533ee2e28cfa86971c6c1a54c05a2964ee24c4c7391f2d1ca639489889353177c602406180c226a20c1c1831e451fde89a87f69dbf007439b8ede8b07160c2c246a58d4a50d26c8c31b1b210abe10582ae9fd7140c7f5400f801e43da497c92f1a313f4e21e8fd284130824809489d83b240421dbc1f111390ed62e283b6866700241da42138666084a67dc5b919f540d62f7974a86971c941a5452d8c861cf423684732f36077407485a3123a403c27394a2836f14b40db94329fdb171c2018d2e9f2f1b34b584eff927a0972209c525234910362099035081938ee217842d0832479a6e8cd03110a2e4a6e7ce632e551ebeaa887af27c906660cc8dcf1dfe064c7cb4c858e72146464242d585aa4f2a662c7331ba1328eb7c8b0985322efa132cdeb1c76099470d4033805a00cc70043bb83020ff4226897d08a60eec5844a31a122154c5188ca3090233127d6c4d921f91d461e694f30ea220ba7b0c3e914413abe7f68fad04ea3abc95182711ec12d265a486809f53176493642b9820a02320dfc03903a9061610e8fa9118a16142bf8445037e0ae41df818499f71a9c67d51ff940611fc60051f1a6d61a6a2d3d23b0e8a014c22d85a7075547a61319100a3cb54cc00251e383661c0261ecc3d14d2) (q (ReplayFast.packedGroup 6 0xbdc19f8341044e39020f2c2f72b0e0bd40258e0a817702ac997849b01760ba488392a303c9126e01882e905ee134477843858a62538a05dc2e905ee3bc405580310176446c1cf84d122250c66589881081770ba405580bb265e444a05dc4c70061012e02580ab246d01be3b9875d026a001c03780ba83cb09d477640ab8156176c2f7860701560f7c17b81e5144607342ed82f506764b5c950845707121cfc63686770b8643ec331889c840b09d479041e5815617bc2ed86028157176c95092f90bb60ba405585a503ca0f1cbc694b50c0e0814b61873d08ae11442b3891706321b6a0f2c49b070a0bd417b80310b4a18ec26c851b08ae0bd417b80310c76063c2288c6d19d61b240f2451b870a146422b8451296a07960f28b1689b318ec0c784d90a36288c7e3463b99c6064c31ace47230d136622884570e7a159c14a8b370cc6370467181932279126e1c285030b4a08149ff96c308ae11442b3849b0a321cf401882f705ea0a5459b86631b821364671449b853208341928b1b15ca2c7434386bb10c61eac24d8246840b0e1410282f505ee0ba42ed80ab0b4a149451185fd0a3e115c22886350b8615fa31ac40319f6171a1c2c2f50062561c05585a507e2170c1c292d716320a645c6967b142e396c0c98dec8c4b1d3c1c445a58bb6180c2f6958708a2086c00585a5052607dc96a837712ee23f22e1c1f3036916961bb829b122e50744bb4319877e0d42055c3190156114218cc1e30bb60c642dc85bf1b4a11cc32186028633176c0f182051f7211446d2868105ee176c22b85392ad654240f181d900620bd439f821b1dc2003418c84d9a27a09a485b8275220112de7d684d9099e12dc901453f9852334c66584cd241505ee0bd853f145248822a8c10507f1021689a80848a0b18ac31289790f25127673084d11ca5126ebc589d489233d0c0e68f2488fb1b947f4439793b226847954227990e4a82018c2f5044e12447e185db072e4d1c7b780570c0e178c0188fe509363eec1e582f71d5e17447eb847d17f21f5c3a283ad09b6141224dc397093512461cb85db26bd0e5e17b82f5044e00c41cb8fc30b0e1242247c309269d0e5e17b8397044e0bd40188eaf09220f1c2ed804b28ae38246c78fd70ca23f9424784c11fd1123e99791d1088a3ab47e680f50126116c2d38805091d0e5e17a822700620bdc1cb8e0928ae12466078fba872f00c403683968063089c17a8031082e0e7c7dd8fd7086211f21cfc5db00960fa41cf403185ea089c018913f1f7500c60e691c305ea00c423cc47907ae3efa018c2f5044e0bdc0e685db05d211f48e18eaf0ba202c401887d9100e1f5c3a2838d0a060c947048f871f863f5c07a82030cd6154440893430d02180c7b782a92a36544494a863b1f9a1164248837506ee042448b80df12ee1272248c4db1fae382407a85d1016200c43ec88070922234c99884b91fbe528ca1d45518ca2124223ed2a31d5911e67bf8e0088ef0eb421ec4db29450efe3258b3708d233821c5d4e308d2192a18ac0f51f450aa61bf8720854f4be47ce422785ee0bd475782e905820aa418a8f7d23224be47b28f9d2b0e4a8c91985db1bf2408c74e800b087a0e2c12f825d067e09e47d1843d0cd60df410185cb01ea0f5c96f85a50fae1edc15382270f2618946dc438b9d3a3abc2db86070c060a645118fa31fc203d44d8431585ea09d497c831525463a7a18ac27505ee0bd475782e9062a19ac1c5431585ea09d4174831507174a8c74c4315a5460bdc17a8eaf062a132c10182a923224be413a85cb1d2a3aac91980510012002c0068e27098a338c18c8ea928be14c47508ea31d4a0f442f3831b88b6184c455431999c624b4253866510210c5613a82f52b0e4a8c6ee42a985ea0636951895504d609d474b41859ca609ac71c41759c123a44041c4d11cdd00fe18a8d148003353401f92a3007e05140fb91350212037c06b939b00be0744149803f01064be41bb833b05d20d446bf82a9000205d40c28b5115de2e043d98bc2830b114496b831b0a3243e20bac2992412544a000c29306ee00fc97c85df1afe000414c86fb114a1bb4360898112ee3c9c5be8b9d14b62e7c5738b7102ea423c32a85c28107305c93a810927360ba406f8c08807f017c1bb829303ee00fc59b808325ae50ec0c68477030a353428c8daf020254941c594650b6e16fc67483bf0632593c39743198d62119418c89b3228d11de041803f1a9a00741bb829303ee11e20c6c083007e00741bb829303ee0a640c693cf08ee2e2423cd13508f2119423e800b003602844b2447d84ba452ca0986fa88f34b5c28c829303ee0a646b0890b187e1b3c12e85b71c4e32e4642447788ee40220c6c083287600fc124805f003a0ddc14981f7030a063419d8479084a030c0d58101071602840f4886d1f8111e614c8551219200fc124808303ee0a4c1bb805f25ae06140c6833b166e11e43548bc688f311f477e847917420db45734551807e092404181f705260ddc02f92d7287606140c6833b0002140c59b8325106e15d42a886a9211e1ccc31a8efd06da2b745768af315c20dcc9f286c30d461ed2354c29914ca2bc45e2966b16ed18d6314847c8aa329a45d58af516ae2dec5de837301ba37d223ecfab22f2411423e8a5d025e2ba223ec47d08b6268c8b8916907ba) (ReplayFast.packedGroup 6 0x834036807d1f560a6c141828706ee3d9471f82731d3a0bd416093cb02ba18ac28a8bc485eb0e3400e8c570bae4d5c48d868120b90aae1548fa707b208340368fab0cc619947d18a21085e099c7ba82e91eca38fc6d193cb1d3a0b041558c491d650aae050872f052a452a154c20d00da3eac7d183d70552198c33282ab048238fc7c5822505d353841418013033a3bd2155c6650cc63e6c7d593cb04e60b041338e9d1eea028475d8eaf1566288c75389b685533eac7cd82a904ce3dd42e6807d0536490413c8f650ea23e7c1f1860885530834036807d1f5638fc14d828304490a3e2658eae84df0f5c7d142278bb217bc1ef860480fb3eac03e84171f4610dc2178e9d28ea3e7203ecfa301e6353489a8df9078e089c7a7807d1f3a17547b282a9051d01f61478d4d226a37e41138f4f005a0f1c07983e907be3e9c7cf805305563d9471f85e700fa1d4c3a290112a3609ba155c227051e3d3c154c2991f561644112428f9f56089c7a782731d39089e6a691351bf20f1c0798fab25f23e749518e9d04da3dd48c88f6500a2089c8e9426f88b222b47d04227847e00ac7c5422584ce3dd20d1c1a3044a411c1399192844b09bc13a908483473b247a382711e2106160c2910104d23d1a0b4c1ed03461e143c387790eca44c40b4420581662bc20f2cc7b0dd5073619c9074832b15641124193800e085a0bdc28f1de905d6520813314a905762e7841a82a713941d1413583c6060425440bb8be2054a055c05d012f44d499f4091812209c41318f7a81233d7c1358f48810715dcb74407b800e0872037c8c308dd01561ba89348097001c9264031942601dc03c89c080570514003c0ab265e025c02a804b00de01ec0188083005602ec086820301560ba49518f1f01220e2c8c891a921620e040498051000e13243f691bf039a467ca8d91b0812f02ac1e384d700aa012c041958723620f541e881cd233d024687582692546360202ac17500dd012e03780310096134405d807b006201bc04888530f6e466c1a189490bb60154328826b0b961324267866b040602ac19280970c06178c28240978ca21cd430188210bde056c3198383026902461608031017601ec03785db00aa194413580830b961b8c264802b099e19ac086820301560c9425e869109a21cd499786090c061a049a183c70bc617bc09a8821012e024430786530c6e316c4559196812f172c1a186110f21024609a85cb0cd6080c0ad95410f7616ac309809700a6080c0ad95410f7a1fac3a683ab28c6024422c86a1082235cca8a415b86e21a8ca8a413586fe0e0404bc09721cd015603d826b006201bc02584d100f6064c13a8054812f46748ca83852331015616082f505ee00c405d807b00de020c2e586e309924a8c0f281cd0056133c08683251e3a33cc6788f13032a014c0c78ce302f63c543098205026a05740ad8055107e3c9c317405586fe19ac08682030f6e1d0c02a87930552252404b876d0bca5792102c5cb0cd6080c3b887b7055225242478ed083cb09d478d4195a54601ec037803101560bdc37181e5070a06547938b29025e2ac20f2c27519e906566929663032a3a1c2be4195acc616642cb856919124554770419380f64a8c13a8eda82f702ac17a817b0b85034e14c8a6480df01ec17b819525463d1c0378269220101be0ca82f70156034c1cf91c706fa07348ea958722a600c403d92a31e8e064c041802b0176043410182e905820e2c8f583930126464403791fd21961fb4a8d4195a546079417480ab07160bdc0ca41e58096034c281807b0062020c01582f7254607948c8820504ea3ce47978ed507ae4b7c3eb970b0921079617b92a3032b01ec0c2c26b04ea3ba2069c18501a601ec05582f7265e4a8c102418581a602ac17b932f238d034e17b82f5181e00c426382f700f64a8c13a8f4280f70bdc03d9193009645ac05582e905ea4a8c7888c57039a45cc8c1826d0fde43941c5917a80f7561c025807b135a01ec018804b09a20e94069916080f700c405581850096134403d82e907163ad203dc2c1006202ec041818500960794268807b00560434101842b22be0e04049806f0fea53440ca915d08b645820cac04b05ee0bd40e68c5680f700c409782f505ee00c402581850162020c01580bb0c76315c05581e509a206548b3810d040607348ae837f00a6458407a807b04da1d4c86d8743070a024c8af41e5809600c42689168830b02ac997817525463c0a0bac4d10061034e04180ab078e0f6c26b9165039a4572041c0310156561c17b817509ae1274ac382f7006202ac0ba808301a6136426b84d10309034e055817509ae00c4ac382f701a6079426884cf1cd9079673884cd1d1d034e041958705ee034c951849a81a7020c055817509ae561c01882f705ea13242688e0b1cd60aac0698227254233f415985af0d5a3c8a041c2f72b0e3a4401880ab02ea135c0414175ab0e079405582f705ea4cbc0ba41e581564cbc17b958703ca127401841e58156561c01881e509a24a8c99782ab84ea37a2069c0d3030907960f28031017602acac382e905ee126c1a094b3055513661358e4081a7010c06942ab9ce2173402183c7021a0b0426684c71d1e3a3426c8be10fae1edc155866704d627647208a81072e0a140ed8c3689b310bc742449b84ea37c21a0c0bb2b0e)))) (q (q (ReplayFast.packedGroup 6 0xe9e30785cf0ce64c6c1d383a903c2027c43f43a98c1e173c339931b2546000c0f4815509e6222c6948d4704c635621d3c11b0082532400e81a7035a3b14446815503d10bce256871880070bcc20783a70c1e20840b387c90796000c3bf8449097e200a179c7c905e6103c1d3882102ce0f2c001877f0b92183a179c3a9081e0e9c17985cf1042059c38c88170b9a000c33985b50efe1d143eb882f098e10e441294cd10050ea620783a7075235ec1e98cda8753103c1e683cb19c9000e2c6858b0b9a108c2d5800324760ea43eb95cc881f173c2eb840f102e19043f387f3092e0e9c410860f226a1f242d584b0881f125c25585cf05e61c641d38821074a183c2c4802f079a16d43a287d728fe1f242e68d37072a1dfc21c80a310061bd437b8531124231bc296840e892f0e9c41084b3102e00bc1e685b50e8a1f5c24b44b38c821f9c3f983a71042183c2f288250f9213342d5880308921dfa255c3ef095512c60df877e89570f1c2e782f30e3219cc1d388210c1e205c01785b50e8a51fc3eb84970f92173469b83950efe10e405188030a621844a514497882e0e542e687c8874f0e9c2e785dd1bb6183a1d3c3c707da183c02285cf0bba205c302880f24221f9c3e48417074e1dfa179c2f302ce183c24b80450b9e516c9eb85d5102e0f1c3f887470c09125e259882085e712ac25888250caa125c17945d58b9e183ca4188030bba163490885d50f91195640687f30966183c2e7858d1042520c2ee87c9100648442ead50d0efd12ce2568167096612ec32a849710161d1c2ea4655904a0bce30785cf1012200c179965e8bcb183c1f79135128917562f2860f0b9e17541f7957b226a251468546418bca173cabd87fe8c77139c397460f8c1e1f42319c82107be450a24bc66d0222125a1d3c7f3074d184627386f7201d18162c6858b2981173e30786f30fa2181431987190c22208426885ce8c6712e425e8821104a011422581b32cf11846302860f1f521f42302c8030de6132c26084cf0c0a2082307c7c904ea1caa302c82524a2059a2f2c58d0b16576a29ac5351e5917562da88168b9f532c41245b58b1a162c02983cd075116ae21183a68b4f5e34a5a801d2986175ca0297430bd10c868e192d682c7058c19c8c5882c7058c55740bba26a0c8405d969b27360ca4291c6d30b850c8605d81f105320c941498a2102124b54b4d939b01be0f3c19094850d021c740eb845f08223c9c41840bb803a07c41928101018602f451080bb0b4e21dcaeb889720ce26cc38e80250b4201ac1f185228b4f4a8c05d8e63064a031c14c909b229e0a4c61e871b0d02549484c8363284618b43148c408b4b59b45fb862d184502ee19280bd0186031c08081f1053248cc2f889d302fe228c05d92b3060d02ee14c8325229e0a4c38e881121c202ea2bbd5b120ad107e049841f0b4d146e0bf81b88a0b0f8c1f4809907de001226ec8951db913660f88e7b11820aac0908024896f0f8c2b143938a3250da150c5d92a5e515caff82a10af2111437a86f7122e34ac14c84d90d2634bc28584b715de276c1c98a4c896f142c4ba82992aee14149848bc1146e12dc1c984dc8a0b25d414c95770a2a272405984b709bb2374aab8b8b052a372a25bcecf1d610a862ec82a107be54bc25b44d98cc6135a25bc4532aee12da26bd0f30e6e3aea25bc3bf0f710a86a9785d92f1a181c30482a10c8217b42f489130f72192c22944a9895212dcb8b8eae895312dc87e8eaf096a3f6a24ec1e31ac6552c2df8fb889374fb4991846d1d0e403a248c2852d15123e0d38e7b035a233222ad4b529850a5e14b90d286f34b2c0038378851f1334147442ba02a1086b2c891c8837552422a43d983de4f4a1eac99727c10b360af807c85970b2c1668eae875b1c8c67f43ab8b6a0a6441643a38d460e7c93086bc873f07acaf4439380e636121c2c2eb02321ca41ba839306ee0e121c9c311227224f499a828502f619943404385a44a318c331881087070d9c1bec12d00f90d0e34986950b8d0d063418c3e862b063c09f830510561a6c7574305831e04bc78c8a74860342043d242f7898a131c75742f599de476c21091f885570c140038300854f507459b91de8133190ca0e88ca80fb06347ce85d9054e376c0c68f9d054e3e8c1558fa10132176403e83ed07d20f7c6fc8f9f08b603b417a844b05ee5ec49a142f7944a2e940398ab685eb06347ce82ab01323e8c7d58fa1083a0fb46fc80ed07be3e7c22d807d172a28740398aa4855706347ce82a70553176490841d59bc22e6a04cc18d1f3a0a9c022807d0132111c0ea4099831a3e74a2b826f1c7e0a9c7d180451f5601f47d0841d05520f1c1f483df1f3e026422d959f011e477cbaa8ba4855306347ce9767054f3a747d5826f04e63d3a137c2a7031b3eac0c68df904de0174a708f7504da548c74e426f831a37e4ac38f6505523e7c2f3805704de3d3c15587d70e8a0eb426d8fa32a363e8417a818d238637e217acfa709ba3e942528fab04ce0efc7ba42ab806e0aac7d542a9831a37e403e912084df06346fc8225878e445a0c6c26f044a3d3c7d582a923220632155d2df1f450aa61128f4f1eca00ac154823f1f150aa67b28051044a3d3c7d592a31d3a0c548e942259f560aa4155822485530aa40368a2085570aac1548fa707b2) (q (ReplayFast.packedGroup 6 0x4fc03e4545af265e62113c299044d13e6a17851e85e70b0417989a688f739f422d8e7687db15745e1418985c20b8c7574025804a5d9c1f485d924da51cc90883df22ee11ea032d09722ae40c4b768e4c804b5d9c1f485d924da0194aa7802480cb1764a399211003a5d9c1f483df008a4e44032968d014222a427c951d12c60aaa032c0c112b226442df94212d664b1c1554025a5461764a39917524da484400e86112ece0fb41f483df008a0624060955703e6327c012806519861512032c1f32aae288400e80b105d60a340d390d900ca151c14a8a810ac5151eaab8547212228c4a0f86872415151e84985ce8a8b288495182ab136a158c175801d0a1601ac44d8c9883134a8c2ec947322ea49b4908801d2ece0fb41ef80450a8a062414b808f19791516a648632831315142a381890be238722a2c54b0a8a122c319c4a5055511ee15584a9024a5acc33f84a527064e4415f422f9ae208bc55c847b13951846bb383df0bb20aa4307c6491962180a302d41d1fa91746000914e88fb01f4371847c88634604370917e883f0d5cb9443e1800e48c2112c84d26a2479a0dfcf93037e3e341128e9b28ae435c51042259f3218140df92f91f1906fe7cc842f037e37dc1eb85cd105e1f5c3a283e10ca20e342188f4d24664a8c2ed85e500123a6c2ee826d1f1e3dcc20f94e1054e3e447b18fc9252a34d426d851e837f0f842178651226a0894ac3829b1e9a560c3eb87452476174474d803901123e3ca0e81bf1f22546c22d8f6320360a0c7b941bf8ca206fc0518449281650ec67b862921211746ac3860487c30f8474d8f9925463d34218c2711f150f861f08f7304da3e621f0c60f0c2237dc07a83d708620e342ed9191144208647b180050bba3e3c15387dd1f22192ca84818b0db20f8475785d11b711846ac3860f9f3218161398f4c8a3707cc28d460185821a6c559813f1d5d17762f7883a8ab3156416d8dfa8ab3384cab68df2826717740998a448a2f15641eb8f3a89270f8c3004199833201e2233d1f90dc647ea21fc2990bfe17647bc440f94420fa4002417982f210fa1e6caa900462a9a151c14b2bed091e0d580c3017a1d7a119c3b101de193483042298e6e4ac20e7c295166d01e65918b27039e08cc14c89d7148e07bc03c8b1f0a1e2b9c03993a70ef21dd440c943309261df4430814b0d420a5457b837301b2103cb22849502e62ca41148b20846701e458f8b270a0e2c9c5738b2500f22c7c11989d719ce291a119cb25039e2c9c03c8b1f0d421af4430881f148e50cc5918b27039e01e458f86a10526125457b8b210c72239483a86291651073e3028b2680f308cc5858611162a2c9c0e789d705322c943028a470c1e218c3d58ae700f2091c12282210fd2083c57e41cf964e181459180f30c222c545938a470a2e01d41518b250912183c430877d0ece2b9c9fe81cf01f90a8e30882331616055c04680d1052a07ecbc68eff003e11940a242338c22291c5938b1504662c9441c89d708ce2c54593833104662c9428b86a30d7a215c3e092bd10f22b9a119cb2702920dc414c89d7054607bc1198775053a4af431987090e622ca414a8af701b209fc1e68249049605ccbbc8b0e8c672c9c14c886713ad184604d8b2288cf0a4c57b41e58e66119c42d81e50d6e21c438996c888cf1ccc424886f08cd183e59185170e6a5e7435d8b0b0d1a119457e4605948e0ce457345e5ab0e2882099c12f026629ca2eec12f02622bea0a7c4a3259a370400a814f2e220c8a29bc0ed0a6e14e454545d580b2016c88145cf93da298c5d28bc3177e57ec3e541758d8a05d22e4c1ad128d171e00e863f1d9917066f78ddf04e2379a2dacf5b09a241fa288c5111535100600e84008b5716fc33d4559a36646841e88e708a8324bc68c892d12fa139c2a0442785ea109a2a1c89b126512ce8ff8be8824312cc491801b0a7e04821a9c0a128150ade3678353050e1cba0e9d36b16da0adc5b4862d03a6278c14a8b4b01b2320452a81fb140e168c2a7856b16ca0f645ae85ab07e50f6624283d927e6584a15bd36b16da189c0e989e3090e0fcc34d854323f9074e3a081fb082e23cc14c8b690ab24dac5b690c90e660a4c5a5943b0c72153c0e98b5b240e05fc06180bd020226841c78877056d15662da874111ca156428194368ab30a645b48b6505262d2c2ac873507e5156656f81770ab202e452a81eb05322da43a0863921360c94362865d2d962d743c283930ef24aec5b145b595be2db414c8b690e662954362961b0b810f4e3c183d28b57140c36186dd0a322d8c2a186a111c6325a2c6d071043a46ca131c09104c612ec87a458b9b1a36222c4c9a1276514fe14282588987175c261452d8a063232261d57719ed0ede08083b689670a1cb39415b9eb235d2001c00302b512c60019514887f000c21f401980060062256c00317d512ae001923e892f000c3b744398006514a13ec00304f9108e0018834881f000c3b643d380061e3a1e6c0030ed50f2e08c872887534dac29243a7999630a429f828f1fc50bce15d88c482cf175c48d85c680070bcc0b3800307c63ddc2e742f385e6131c41082f30c1e173ca4184c310050bce41282f3000618cc2e7400380061982179c2f3104a183c02083a9074e06b4a6443a98c1e007408d80410006027401280630cc1) (ReplayFast.packedGroup 6 0x18ac57980b903f61d045dd80d71752070408b82231e61035e243863701b606543828f0880cf2f043a0837301f627c4a1d91350726299c2a78bb31d66052c0338bc926d657fcbd18af3173e2eec05c81eb02ee125413796cb01ae03743c28de3175220742cf83a509bd019e5e0874101f627c41c98bb305322f140338b9f271220dc57989531775019e5e080fb13e250ec2a78299178a33145c286dd14ce09e4480841700ce15ac579812f066d019e3a08393287634140bf9207134217440808247071e1b5c08e806708dd03ee1b98279178207ec3a080d924f62f1496b9603043a140c5d98a67173e50ec0a581ef016e153c1378bc90c5a09f4579957317761b0c24a80fb170a0d8c0bc40fb816e140c0799543064a03ec094813112720fcc21d94bb24d20cec0038159094641dc8dc8e031dfe05ae131918481f707bc0b587750eee1dec41188150eca14ac26a841901f509f65e480b714ce2f041b6976b2ce109be5e0943b0a9e4dacbd18af307a62eea133c5671775090e4f88d3921a1088e24a8bb2843b4ffc00cc97115e600640bb81431775006600c95ff179100665798a67025e0a644f881fb052a4b5c5aa850301660db400c8169029634e4b018bb2838f29944f78075171d06362a2979716b900c60188aaa829b02f406180e503ee53d448880950b3e21dc0e34031aed600c2090c14d00f100c610e8079022a0c545578121154e1a84558868700622ab43998707285a215c43087d326ca2aa40c687c1257a207c2328a5b150e4a7c9e0977514d906360188aad022a2ac43998aa50c6e10e454794f524a6102a090c1210319087608a8ab100622ab43148121152e1d0439992d701364dec5578503154e2aa4343902882430f1c0188608822b296c55781210229063604d8a96824300c45568735072e0c9439d833b150e1a8c090829314da18e490982230f4e211442b82430cb21adc133868304fa1b0437d4121843a00c41cb833b150e01e455597a3155205dc2aa818d024218220c6c079170e00c455689c10d461cd41cb83250e761a0c35b88610f1202cc0d08361151e1b3c6954121864a00c45568aaf0e02153c39d86fb0d8222945548c3f151e0dbc10e80790e6a3c1c090818d23b208bc5528637095504865c380310d4204845538117045d06361b78031155a1cd425886bd0c6e218455287d3022e2174553412180622ab438986a30cbe2a1c42784650f12594c53a411594ea296c107818d0242099423f821d00f20d9c75b80b3022a2702132d4110e0108769b58aaa82430634132873b14ea0e5c1ba812106ce0d6c03c8a8f0d9e505c86183cb0e5d04861cb8375031a0874132873b02425044965923104de1bec00583cd1d961b1487d83eb09a2461a090ca75072e0dd40c6873b09ae14a436787b9079a048488545298e761bec26bc03116e50e5e9768aaa831b1cec018818d16e6063410b82650e7629d452d820f1a4a30fc5478d7506b6400c1258a6d052652ec4c989231189063610b821d04ca1cec53a93ed12da0e5c5478d7500820d6c0418cbd099a06321cbc3bd06ea085c132873b14ea296c10793ed12da3a1c5478d75155223241ad9003197a40ec125852914da40fc149945d01a2330c4d2421d84ca1cec53a84d7077a01141ba821d101e1c0210ec045043a203c1cb81e705760bcc0d9902089af0874132873b14ea1ee426b8c3f079a006c491948b118911fe0de905300f10f3639d8c3f280e1bea132c73b04ca598a1dec73b2a86426c06842658e4a00c4695414d827e1b6a018c14d14ea296c10783bd116200c41ad8367151e099403c4031828a198c14c80311c2a445c1fc91c3112a49fc96b904110622454a4b8c490e9500c639f829900623aec51143bd829a29d439f8ab114b60da41078663028a1a6445d8aae829b0534555430d9b3a099675384c3282d05363ae829514da296c1329605155e2a9c35092ed08ca0c94543814d04460c343e287c1103e215c1e696452f462ac2132c29913822a5c1de8aa508fe152c04682952f1a1d7c0048013087648cc12e8264877b4b5c29083bd0ebf4b5c29082990a96023452d829514da51f49d480050fd2001c54382231c1a38c41388e288ebb140c96b8aaa8ea738bc64947518756159408946bf837a1afa3a6c0a12d1917062e08cbb04e653aa3a1c01b0142253a395cd991b2a09c4a064721820a0342263c5b3098e06fa16fc2df05ba3d7a38cc55f1f111bfe2fe8ec68de71e6c2d946ed996a303c7dd84c9238d1bae33181668db70c1403e46d3a26a4b52366c5db214d1b1603c813f060a09ba35fc23900f1108621084a68d63044c658882c8d5b032402646a9801a24b2348c1f50aea06e229bc19d01da14dc224900e89bb007426e434f927a0d3c604467fa39a0fca33dcfc90f7119d685c846f0ce619d4093461187fe42e22eac5d50109018ea3085b90c22517c03191028cef13941f1945f002a52d480a466d87d251ec9ba8da72bfe1492333c5ef0c21005e0048017002a59f44b24661841a398c12086611cbe08346d082730b22379a330c2411cbe083473183250532368413994e11bce197668095068cab26ac81e43d382ee0f4cb654649868e0a0c49846418d36586c757463f8bb64d0a308c3e32b71173ea2b8f60806b00dc01a454b942600c44f48a5a8a2f145cb574547960e))) (q (ReplayFast.packedGroup 6 0x59ac351833115e22efc35c81c710b22ee43a0883d0aa61b0c9c490c90dd1071e03a80d313de29940f78c9b025210245df414d8a32071a05ac5610166583203acbc7016a2bc403a8bbe816b4dac5df40758032034c4f7807506c20d9c1b692ed17062da45e3832508ca57fc5bb8a65173a0524097893f02b61dd43bb87c10f0657b4af980b480eb01d45328bc700320534b35846516ed01d60c780d313de0814aff8b9d02b64b5c2818075171e14645328bb1025e052cbb593ba80eb056c06989ef14ca04bc2898074829b2da4096818f0c01034e5df8281178e0534578836d01a64bb402f812f00f905360a692ed177d053689a805f05022f1c00e829306ee17445a9916d03a20394864916f029a1bc45c1428185022efa196c09100f90a061408b6901a64dac57883670a8d0a060e1909b0526123c0008d4d000e04042b28b3d22de571425b4213865a0a020cdc07306ce084c096819a84df5374137857a8a83175c86a8fca8a7f570404c452b80de2f32294c9752a92158a15cd329144109ce4678273225d020601d808501020ae2279cdf309a2388a276cbc316a233145c044df9d8618ea26bc1eb1a0d0c061808fb8863f44d4aa288fb0762252cafa4111984a0c7c08886a48853006c00581f7226a259220cc719191d0fb6ac38169a5f200146a8923280eb02cc03a816883773d048179179083245a20adc54f082e135c1f68cf70e7607cc9f684df02b601bc0dd817d201e10a49ae870082b7153c26b83ed19ee137c9f6873b26d6105c0de88c90e024c8c27685df02b649a45a644eda7da1c0499187e50bbe056c38143ed92e20fb226fc1f3030219c403781b889af157c4b88aee891f426c0fb86d30001108e42d8422886300742a1439d9fb2475c3e6428d8d42238a108c73b0df1082e17581190e52082a0edc4312305046e8fb906b05c645f207dc073044901be26f804103b631ac00e81b3034e06b407d811b28ba0be410880bd0182028c48f828d09e601bc649839391be12acb3d839d1f6d084602080fb28ba0be408d84df03b600740d381ad091e2224255860881f7137c30480fb042206b40d388df06760be400384df0082076c635801d0956123c466809d0182028c05083932702135a108c1ad034e237c17c81db003a02f46a6848f095503ee0d68041125613b408081db18d60cf429681ad008224ac951859509be54ac00e81b3034e08449f680fb1cd113b619e81ad034e010449585952a5600740d993af1cd20a241e742118d3632847f391f3042203bc540907a89bf076c02084df238a0be426f829925460104a9581db18d600740d981a7035a0a54540890f09d212ac247891f09e6009414f44e9acf6158a26fc1a725460104a9581db18d60a5454084b1aaae158a255c02507e1076e0ed81b318e9084651882111ff9076e00e8041095621b405184ed096232ac0d980c103b6028423f9239052a135e649872a896301040d984ab03b654ac00e886d0142025427480a321b2030493481512a4e0be40aa933f03ce11fc91c91e306ee30c414d81ff0e562f945c98cbf047a162a255c47f0a4a069c4d0801d035a07a402084ab0236039c0d9829b06ee17f433185ff0a8112ae02081a7134254ac82d81ad123e07a423f9239003a06cc25585010a4a1c8c355835500c20f2c25882f9026e222416083c7082e0fa45c98cbf09ab162c041823d279512c62558c490a0112ae23f849387c6149223fc1b32875110e00d912685a726641c742cb85960b4c03e426b9ebe3d24135807c8873176c01592f9239d102e06480e68803112c93442b78e760ada151c50905450fae321840082f702940bd413583b204d21d6c71b07590bd60aa890884cf38ec17a403f83c200fa11cc71b04cd088e3918238843b078411141db83b608720e0c1e30381098630c826087b3041493341958b5a06521dac6a707690f4e00587428797029429f43bb8bde124a1d9c02b0bc904760f1811c8667005419943a5a5b20be409f869b26d6147c62484c3067a055c191873b25625154a178cdf11ee01842e487b8872f508c0bf867d06a10e4e6eb892a86df07cc6e6435b803a3fb21a4c73b1dc9082e1058d1e866f122c6c942fd8ade0eea070c00901c109f6281871484df1a2c59d42678e4a0faa121c5d70bd108e638e8d16844705f4827421d83ce3af20e0c1d9228106562dc83b282f3236c676411d83b20d2207dc289053503761fe80ec81af08e424f8078811b0bf45c64067995a0aaa00cca6700322e7c0468bc50c56019c5c8848301ae2bcc05c855f08861fec3b48d4d0485023606b8af3053227c400c8b9f0172019c5c8848501a2299c0468d391bd5035e00c8b9f00ce2e445e0936b14ce2f2431680d7178a0a6414a89f116aa02dc06c83d881af019cbd5401997821d0400c938915e500665e0818f01ae00645e240d7978257fc5e487330c520db4a1d854f0ace2eec0bb93cd10e61e242c08a6680cf2f043a0806716aa0a545e2829313e2035c5e480dd173e4e24579943b064e099a06ecbc100ce2d5414a8bc501ae2f24314829313e207ec3a080b7090e03745798a6703de1f2c5d480ef0c9a045c676937b1766421c8f740dd81ae019c5aa8295082e0a4c4f88bc5090e02dc5e48629031e59da06bcbc12f462f04aff8b9f00ce2d5414a8bc5052627c4243936b01a2) (q (ReplayFast.packedGroup 6 0x8b613589f5139208b44ed426b97aa099c35d886110ae21643b392bd0f5a064434f8277215609ec9f2823d1749099e00c8ad317b630e41098b40845b04bc7b7416f864a007404c841702de17a20ccd1c30bae19b48e793750132065cbc68609003a17aca5a90ef0332235c7bb83bf089906662f585ed1226106a0cbc19907c6045404c85d7045a15049598fcb0bda113422b80a3032d08b60cc822d0cc619946dd801d0bfa0df4365809904ce43dcaff851e84cf470c00282951c4908b633186651b7600742fe837d10aa1b2c31180990bbe4fb40e2c4490f7106660cc8454835343c419c941e8323276c57c8aef032229320ccd1c30132175c2c091ce832f00740b58895122905aeb258681053650740b3ce870829045614c83bb0132175c6a683e90a824accb25868108ae11342f68565017e10547438da681d310d40cc409981324dd42f585bd2f1a16e4877943b0a4a02661f1801d035203a40cb81c5013216142be86f50dee14c4322891702ce0d0c32190f2813303a404c94c71b4e00741be854081330f8c08a801d01d2175c0e2849d032e02641f486f72aaa07cc67b802b0a820e9432181b5123652ec58b832d0e56020c217816b097641da0b5c4bb02d507161f18197035200742eb90b90ce60dea0cbc0e9032e150407481a90bae09bc04c811507d23c9c06886f50dee245c00e81ab0986198c1be8623052a2a020cbc3e3038a065c9618d570cf507160748541022a0fbc1f180d10cf6177c14a8168832f03a42a085fd003a15c40cb407f98b601fa074c0e91f9617f40e280e989ba06a408a809907d2175c39d92b32c9603a424f85ed084e3a1c051900e83531464a1d85410cc606a20cac495036d057e733815f1f65045614c809907c60fa42eb964b0d0215042b2849f256e099c14987e525464194a928e42813309ac04c909b05aa0454135822d09ba03a639d801d07c64acc649819501d2126a16ad43b022b09ac04c822d07de150428292ed053223ac5f28295022a0ef40b483390e9509ae7e5825b8bfa071600e8197a98e0df204cc0991f96026495985ed0a82204434085d72c964d0c00e85df074a08b41f783e3078e50ec16a85652a263a1c4b68293081a096c65e87b91b42162c11e898f04d6065c03c80c3043a071204cc01d0bbe0e9411683ef07c60fa41e385030d06198c33285fd02ce246ca09863b1b76026428c81a881330b0414c8325061a02644758be50d76215c95e8299052a0cec5e98c7f143e213461740998dba183433182990ca211cc2368099080e18140ee81e70afa43eca5d89a5162e009c0418da11c7a13546b5463b8cc617f400e866502ce175c6e285cda7da2152266c29517a506460f7819085ab324c2368e87081908b61f783e3099a0b5431d86410cb200cc39583c70b9a0e543f087590fae1e7c41882c10a1638ac31b8ff70032386c82c88e90459196631d85d7282a1cac6d788a30142010460482932b3d190631d82d507d2180231dc4cd064a0fbc1f492a325b21afc2a08005232235fa16ac4cd07de0fa41e38e832362460416a906f25464b6435f912d0a82250403c42d584820b52266c5e9099a449468692a304ea3bea266c01d02de175c1e383ef074a4d0c2a086bf25460fa430090f3058218dc7ab84cd20d918de9e5861984e23b620b7c3e90ca2198c33285fd02ce18342ef816f0c034134138916082df17341d283ef078e00cc1ca87db108205bc36e8dba8bd30fbc1f483c7229a46c401583a520de3f5cac187e10f3a17a43318665005641bc8c082e127961cac17492b48bd300ac83785d726864ad48c082e11a89174670982711c89172619d923c8b77004c4bb458186ea500c292455f9cf216ec73240678676019a2a9c29928f63de20c2c295030911e626884788a8f329495481ba8397072c4279772832303640c8454582662fb4757454385ee320a0bad03302ea3aba29ec30f104d144e497853d2a6d12de037813e811b023414c8886895b1b74320437d8cca1baa1b5c36b06f911d63d98bda863f02f4061886d063d06160158da1091e1702056c0070b81029605280ad08e9044e08981851e2109a686782691ddd123ebc69524881320ac0d143e18bae3b7c9a1439384e2098a190c29524790a064d9940a840b14cc48a4113830a23e2082c10506a5035e4548d1d1a9500f619087d5239200f489a94771e4e035c7e792711c5e104206bc03d28ee0fbc388849f1e4e44d434083f92b0246dc208403da26a044c01e913507f23ed406b85d72386022400e947710221a043e7869712b24354a5691ec81af44d414083f9007a021406b820523860224340839307c244d41fc8089003a525c5cd939112b2058c2ed874a87c3470c79991f504ea45f21c9d48d19b2069c0d683928503035c01e913507c24cfc6d7806f2919035e102803d28ee44d4140833b10223ed402a82ab057e05fc61f87210b0a035a140d1bb040b493401e91c3011251dc89a951917ea535c4578dd2807b00f401c8dae8227044c1f3875283a709643dc41c7829212b20a6c1f30a3601bc98540d383a62d7a03ac0d3038e29945b4813100ea1a3c36e869b1d5e54644f781ef00321cc4b1d8bb10a2a08145df918d029a3982102c075038e0da45b441c7838e11945df41c7838e00620e8c06f2665071e5bb80750dba299439886870a2a) (ReplayFast.packedGroup 6 0xac95191b11e2e09b487491912b0e46aa0ccc2f71ea2132482b415387ba054a0cbcc830a8646cc2648fb282bf1c5c17b897280ff0514013d587005618fc2ed92a328d648cc155868110225c94301800d0bda009c03f829b229e4e6cb4d871b083d01fe1578291057e07744af860a804f176c30185ed0bc61824ac3802b144248cc013800b0bba5c9497c868128d64a8c976863f266a097412f82a7052624e461f8ac1045208b403f85850d7d01fe62d92d104f20f1c3408d91033239540cb822b0f461d5c3ef807f105e057a116d41f192642548488d9106da31cc8c342298452324c6c88e0a8453395c74182751bd5089614b8cbc843b1cb44ca41d387c60a9a0e2cd830f7106a61438d428333288472485db0bba5074919800b01ae0514a3582ab25f24a8c1488fe104be03346a1873b1b2239540cb823f1d0a380425e8e7e832f3da485d84bd218105f64488ffd07c650720bac13f02e905ce66489cc82bb425c8ab815d206105ae2f7852e82cf06a445a40858e5654946d740138026002c042416587e218220b1cc6101465cfa067c045019d035e06b866f032e035c035808f144200f489a83f90bae180c2f785ed0c12173c340964b0cde090c0b5844c81af023c332866301ae058c14c806b02ce28841fc81731282502c1f3891b215a007437f80590c420ecc22b8fb5165605946db4173811e0ecc00e86650cc6246c0b386ff01ae01ac510816300b7016431088d480b30a641fc844d08a24a3402d80590501058e0b980d703323c9c332866312360a6400e85d702ce023c0358a2107ce42e47da86ff076607140b181d3198e05f20b1c21d02c60bc210ecb9b00620a640368d65185e287c63f82250999074e2d18d5503b251fcaf38c5c838b023c1d9817301ae0664793816700d628841f3939102fa1d2c14c83f910620a54181417d811e0ecc0b981990cca198c48d8299003a175c0b3806b14420f9c85c92d702f9066604783b3003a1994331891b02ce1bfc31081730f7105f69d98c9d276905ce047806b14420a643cc40d781ae059e14c806b011e4692098cad500e628e2093d681025e04c45824123a22e288206bc5cf00d7023c96b802b00d60a4c03582990d02049c04780cb8ac654944ba406b824e035c00e806b064a023c2eb868301960bb417c81670bfa0df40be833b052a06842b189750322520c70c8a8106a611a40b98c5d02463fec00c86bb10c62dd45318b5113da036424b4123a14606640918271047a3a2a0cccff904e243120c8c56328ca25d20bec5bf0b9a1a5a0b3c5d70c06369c1bb8d2b0d02049c04786cf0a51049e04781270d36531c0cc4127811e4b5c2eb81670d3a001c093841700d6064434082991b3a0a5406887b91b5e073c12c8829001616720b3c6730d26059c04792d6824f023c093817d0d020662093c66501ae17f400e837d024e05f4176833b1c06198c04785d7075a0d540ec81e303c211a417c80071dc213ec1ef8123091a09c46bc807c83430cec1904127834216fc2db817d000e049c06b801d011e175c3408295032e035426e81c51a5e519415091ac838b16fc2db932d038906c65268a9115aa1ecc53741a182fa023c0ccd2d7032300742eb81972aae0d0c349875b0bde17ac7438fea82fb049c04794050d3619cc2cd81678a5a0cf2093c08f2379045606885c081af175c3038da70bae181c04780d7222a001c2f585ed022a14442cd967a822b5e3429489130c11035e20b947b01ae175c30385ed00d6182420b829901a224547938b2f093d035e304911505da001c2eb86070bde17b42dc978d003a023c7dc82a703c607740f383510b463cfc294406b80d6032e2eb90f311ee1a74a0985c506f901ae03585a7019601acbc682f9000e023c84581f30a36317c27440cb8c1201ae17c806b037a150403582f9000e170c49c817d052a074a035c06b05f2023c2eb80cb007a180c2c780452906087464c40cb8bfa0a64035801d011e175c1be86650cc616fc12d88950b9a08a442a94750faa10ec0d581b107e2032c96186d101ae26cc142893281970ec422f85f280d70be4093806b022a00740cb80c10af24fb4991844d1692059a035c01d05f20bb404785d707be0e64a2b916d0322112c90880c1198626d40cb869327da582caf8974f0196005403588a701aa0f820cbc5d71b4e531c1be860283230be4093d18f1b4e531c959801d06f9045600e82f90bae049c08a83df073219d422284470379049e17c913507ce507414d83e7281e49f494690fa822b00742eb82fd011e0be417680070d5a0fc41d8858f0c86175c332891b06025d3c09340999ffa4254848836b21e1023e08a80990bae19b40cb819907c6023ca3f82a719f2064422685790ada386462e41918cda065c0cc8099022a00742eb808f28fe0f8c1538cf9014219cc310932d0dfe17b40b5408f83320f8c33681970132023c2a0844d08ae05be15388a0811f06642fe801d011e16fc1be408f833217f432883e3078e19b40cb82492386045400e80990a06175c34186ff265a18343088fe1089a02c4951854f280a1a5c36e88550af215cc047850b2666009c248840f064a0dd428f84f909de0a540f4817302de08b471e826b17aa099c35d886110ae1e243b392bd03221a7c6de90ab034209fc9f282710e122e947d88c3284d727d47f982712139))))) (q (q (q (ReplayFast.packedGroup 6 0xa6439580ff1a020d4a07fc243087e035c07f8005081e2884235804524d245d401281db043d090e150828f0e560a6432e94e081ff0a3c3958daf02820e3414c824304b6001412c827101fe40ac4a0950684870a3c3958daf05320d4c4a08d6883b7090c0ed42e1a0e21b8c81e42c780de35da150cdaf051f00ac14a83ec809336bc150804928d61344752403b80761752054d2ed0a4901260548f3300923a9406b84c91e71012678b8daf009248ca054cf17015244fc75f40a99b5a3cda01fc03f015207a2131c69b0a8908ee2b3845284733bdc22d8ef8846b507c28a90f082f325fc63c41659fc2075a0afc4d109723f420a7cd030312049209ec38906ee04940a791c30279053e092829506ea006419e815f029e05945b6903306c62d6c0bf90c3071e4a8c1898d0304d609c48f44165a6d62d9a0a7c68d029d057e5718ea702e9053e0928eaf05c2340c10b9275022504f60a286631a063dac13882e904c64772092c63500f901a61bb837502f1017638e84e71a3100d601b80351ee201a402e8125247a0a0c7de4125874e0c5c9c88625122a059202ec5f100c20e241d3812506ee04f418b939100ba0a2cb86814f002a14c4237842a827b0ddc1c4923d10fa0a2c00a805d18923462092c5f10cca198c02e831704a101a61bb85fb00c208d4034895b07120e9c3978375047100de01a91c3006d01761c483a7123a1cbc299908c80af0e241608d2d02bd00de1d39135006e0bdc8e490c70be24eb447a91cd024a057c02e895b00ae00f201bcf8311ea057c8e48f83006e04961d3805d0be2256c9b093ad09fe18943328d0e806f44d41d3803d006e3d9c02e85f112b64eb48e68057902250740cb908d0ace3ff201bd0b3238201742f8895b239a19fc27f8a78806b00d401b82c7047a470c73782711ca500de01a823d044200dc1e38057222e049202bd1c31ed619dc23c8516806f04f401a8037051e08f4110823b058e470c3048f6b10220f8c02b423b8cc6199411d82c78dda099e1388c56847700dc147823d0442470c7b5891d0cee015e11d84d11c12381c6fe842f25be179c02b8fc50fae116c3a284771bfd08ee01b8e771d223a3c2f38057085e4b7c7e287d708f61d1423b413d806a08f40858196824b0bdc702410ba38604f201ac2211a0606648e1830d024a0f1c0858035213e099a01ad1c3006a0b1c96f87d70e8a19dc11d42c79ebe1344842423b84760b1c26897071ea50b1e82f951b20d108ee14782c7210608ec82f42c789a23d747a9823b8a62179ca3184db09421d3c18c410b824a0f1c0cc91c3061a01446918d030402415c68490550cee007482482290bce08ec3408811058e136ca3187ed0fce1efc3f982fd29122c5c2988b6b1d72042c00d8717203209b420a8bd9200a0cfc30242fda096319c309845b06360fdc33585272d66406211dd0490bce08a482a83c7040208843318665123a1bfc11d84e7058f1294a519019209619ac18d423b8452415448a8b490c3e319c7c241258332470c18680511a46340c100812520ae342482a86770c124124a5a822907920dfc2f3852109b6139ca3189150fda1fac29987bf2d66129c38b901902162f64335833f0f1a0c6c30a904b0c964012092c19923860c34681828f006a049484290830cee15dc82f94b520e24b7c2f387d70e8a546ca31843d20d104960cc91c3006a0c340288d231a0608042688f5d1ebe19dc3048f53064252d41e48f570bce049496f8f4b0fae19ac3a2831b28c610f47aa420585fa001414c9151058e08ec0cc83ef22460c841028d0886430a3c190820521050c867ae82058cc6199468c892d09ce08120ccc1990b6a4142163c2fd000a0b1c1f78f70858f0b1c002430d89e6385a181c23b1c650bf68a8860910220c3417e83030de60fbc71642fda2a20c3418181bf09a20bf2186d5d7094a4e5c80a4303860e0ca217ec6f3132a0fbc72842f1837e44d471684d118e10b5608389a110ee3452150c0d71e710a06a3582aa84ff234415542238a6a129a0fac0d71a45003e249800f2876199c0d7400f83ce078c0fa83e525da01bc11180af1172346c2918047215e0cf42fb800e84474bb4037874103ea0de4111829b050a1ee2111d2ed00de1d040f181f506f20a541f1822302f61ee210fc21f14ae2db20e8c72b03a236ba121c6e708cd08fe2ec9346845717643034141845608a40a08243047e0684195423f848601ec09f806f1b5d0506115822924a2090c035945700f64ad476c909304fe08fc3718281003a494402495032eca05047f783df08864422140d48b117a04fa13fc24300f601ac150427ba26a5462135c0a104f5090ea2b9251144108ae11492f90452515c115822904d6035c8388295290a090c835426b845608a41358619256909be1bb83751a860a1419d913884d7176414a934284cf38047ab823d1ed108ae00e82290456099c97c826b04de09fc1f4909305020abe340825d85360974a92842885034be404280d707d24b5c97c87cd0c3e245414082a1804a36ba140cc49004109fe135819d06ea0ddc116803f069d09ee806914b06ee1cba137c26f00165d92137d78d04b909ae97c8e490bb2173c9a3426784524be4395425b975e449212ccd6f2299090e2648f56847f437c2c6422d861e0dd41bb88268457515c114d1b10c0208a406b807e8453) (ReplayFast.packedGroup 6 0xb6c2ac87551ea103a614980e925da426c0668152810f014c0329135020239d420b92ed010e2bbc05d9177226a28846a683e30b9e0f1c04792ed01e63abc0818b6705b6156416f8f511fea5a42081d1351442023c18340bba26a4bb45318a21011e04a4096830716cd021e0299135144235342e780e9011e387c8d7820480cb03a489a92ed010a0a64a8980bb052659f484d93a90b0a387a029d2ed010a0a64029951300ca164446a4065a26a35342e78a21011e0bc46a683c701d244d4510808f01e646bc162806480a7041c0808d4d078e03a489a84171cea03140d88053010e241c8d782c10a1605747264087820e04046a685cf226a288404782991022040a029d1351442023c6a685cf1a460f8c1e380f3010e25a40299148836344d40808e75020e096489a81011cea041c5108db3011e4bb44d383071609056e14c807e81d303a489a8a21011e153c380823125da088c12d828f053201fca42828104e6056c07491351442023c2a7870104624bb4111825b051e0a64a4281b108990a3e9768ee284b7021489a82991ce602eca894231a26a288414c914f0c121c7c3854223a26a28840478223053201fc3a541fdaa92186c6ba40e981d207f4118808525da0a64a8980c7213640b2118d13514420a3cbb392ed04620a640428887018e153c22683fd21365d12118c231171907f60fe8d4c8423261422641fd81d24a8c2e782730a9e44d412d844d03fa5cac4a688d483fb153c2e780e9254609cc12d844d018e44d451083e30202023c97681b12d8e1594aa381fc83630a6434080bf0a9e44d4510808f082a08449768293018e0a64166818b03620a8416e8339156d0b765eb8c4708ba32ba150ccb306722af20d8d2ed03620ce41508cd0859b007408392a3226a26841e7889302be42643708c3c85432d0423a8c4e851f0f8c2b2871f229d09ce2a78085226a10cc2168f29078639ba12dc0e902b6088e14c868125460a4ca9288d482b74bb405d909b191d03a62a7913502b6088c2e7825b093e00c413982812a3e018c44782cd01d10a0689a939b2d360a640fb8293079e20cc3408efe84e744d40ad939b2d3616bc2ed81f705260f3c77f8832844744d42a7815b25da021411185d908ae07dc76b4223a26a288414c92ed010a1e842ee96490ea2115c97c8dce82b7153c0ad913514424bb447f8b9b04b62e3411884990445096e2e7845684b304bc6d981be8487486caa1423199460212111c2990e4e1774805421d999a325208fd02505ce44ea081c6f319aa040c08f822282d3021489a80f31ba234f48b1415f81ae057c72883031c45057e7ff821c828b1ff4748406382be018c70a80d7050205120afc0631c2a0bbc06b815f1b7d009e01585db043205a4013415f80c64be470a40639cae08c47298e5f085e018c722806b1cc2057c2658e5c82bf08342e082311ca6395c72f842f00c639140358e6109a2057a031c2590cc208c472982dd2796131426584b909a226b472d8e5d1cb2018c03e42319cbe388410680451cbe36d406b8e6104b6567c2258e5d048608c212dd47501ae0094730844b018e39744408231899e01f201fc283033a0cec1ba8377046217d401f42439c2a096c1218e5c84b7494472d84c104b3035c73042439f52388211fc0d70389080e03581c580a230fc14a8203005607146754203a5da0a6451184128403233c13988e080a30a5414c82010406014406885730a4a0a64100820300a203442b992a32f1a089eb3d80ca8407080400e889519d6080c035821f87b22882101c01d112a023c67542018cc601442bc829929761cdc958892d00a206cc2bc80d7144651d41d4838882a3003400a8e1902a210c20fed5010672191a0edc5092575071e3dc8299003a0a4c15741bb86e2071a0b1d55712e9054e14c84ed00e9043e14993a8821b00748b68b311ce9024e3b18dd8810b0a4c14c80d70d0201fc042405181ae1c02014d04500524104a2b8e15021a035c02880292082515c70a85d9021e11ac0fe809316de01f40b08227137d043e0149041208e1304821410d87b640f2028c3c707be01448218fa9012740f42ec94571c2a3adc5b78093088a19ea049d039207636ac2c9865126863fc2028c0292082130406b9046805300a486b8eb6805351f4047904724a20fa405894571c2a4114014844516de410c0de88650e021b846a689e08053023c82390450b96494403e85d907d2515c70a8029016240ec02883810126184c81f8607047e161c2f18ff11fea08040874051a08a40ec3098eb700a2534422c815307f640f2028c0511d6e40ec04980290fe21fcc3a38163021a405c25284db09ca40e41f49765001206ec7f8929507a240f20ddd0451d6e5384136900280a301440298ff1072240e20b1d03b07021d2410082030b523fc480b8391094a40e426d8655075d057e8d7807c823b105c14c81632b365cfa07fc11d0555033e1d5803280b3057c63e4033854203fc147829901ae1cac0e880a1073a00cc1c680cf004a0504225917503b62db2019c2950452016415080d701fe0a6414781d1073a1994331872b05d2021459b860d2f1a0f1c01981bb1a9e5a5c13884d123f900ce6918229006619441ca87e10fb61e74420821f0c5e18dc1704059851e1cac15094570faa0a5459b8058843f41bc8fe92b50ba503fe1478daf051e)) (q (ReplayFast.packedGroup 6 0x9660008fb48497000434242478002335a118c0012cc908b600088b484470004513421d8002267a108c0012481081e000959e840b000449941f9800227aa008c01d002107de00094ba83eb0004a0f41f18002243a0e3c0012661070e000930281ab007406a41b1803a21b2068c00101a106ae000829a81e3000407841a58002272a0cec0011411060600089f882d300044ff415d8002280a0adc0011375054e00089e2825b00044f2412b80022742087c0011421043600089e6821300044de41078002270a081c001139d04060008a3681e7000450d40e9800226fa072c0011981038e0008a2a81c3000451a40df8002287a06ec0011409031e0008a0a818b000450c40c3800227ea05fc001139102f600089c4817700044e640b1800227ca057c001147d024e00089dc812300044dc40878002277a042c00113b501960008a3a80bf00045064053800228f2023c00113c100be0008a38803f000451740178002280200ac9c7000335340178001082e005c00f8085226a0a6400a939b117256644c6821d247202bc28a851f12e90056149801d005e007c1bb80150a3e011a00ac0650029011e0178001082e005c0808093003e064c0378293010a0a64aab898b008e36c48b78562808f007c00b83770326007422f80910ac500be00e80170002105c0f8801f28764b5c04d856b005e06ac9348101048e249c19e806b0582007c0c981f50526007400b80bd01860b54080806f03e213644668168805f4b5c000841701bd000600b80472e9a005c02391352876353496b856b00025cbc1f1859e8003011c00f8d4d002e50ec2b5913526d64b5c149829901760004029969b27364464017852324721022029c01d003e44d4149801703e201bc93482470356064c68a806b1ed5011e6a6801703e2007c89a805f0fee031c73a969b2736038c02988bf2472011c05795030a3e555c604858880a7014c00b405f802e07c400f91350f9e0a4c02f80e525aa45bc0c9801d00ca147c2b14065802e07c489a831f25a9017e89a8293002e07c400f801d00be5a6c9cd81090a4610a41bb90fb008e0de4a81920480bf0a6400e82930f9e007c0c98377002a147c34080ca802b005c05e80c303e20a641db886d00ca005448c83b90bf20604210942e802f007c03580e1010e064c05f80c5052607dc0588017053203cc340805f089203749d483cf033a48f4076801507420cec187973b06920ddc462872f07e629f429d89571826307c8f08b050c52135a06ec0e105260a643409525003e064c6a6801701ba0cf4074851f096103a67b683e320f1037600f80e100d6017c14982990d02549440880e1002e451408081f7003e2214033405f81c20a4c14c86812a4a007c0c9805f1979021e00e808700be007c14980e10532064c1578cbc810f005c2c2801f0e76021c03588a4810f021c00b857c80bf03a42a7829301c2005c14c8103017e017c57c8b3f168618a406e8c21180a1bc458840dd802e0a5a02fc0e1020602fc00f819300be005c14b801f226a0ddc2a78293184230146d0810706da153c00f913500d6037498886e109c1037614c8681052607dc00f832b079e067406e82110c9d041e6288bdd06c2092c801820f047a307c2e4858a8207017c00f9135003a03840c98293002e0a644d7850d2cfa4ea4988806b0d02051412e86e529ea31441b08b4281d3153c043c01f00d61c0202fc01701d2371c0428299002e03a4a8980e501c2007c0c9829322de0ddc65e801f00be005c04280e9011a0a64a89808701c2298c5778bc307062d9c0e18b3d003e070c19d90a5070e10142b28b390be503a6070801f03ee0a4c6a68103078e0ddc08380e522de007c0c980bf082e44d40798da1197a112c29b80e8820f005c081902d01c2024cb3191890e01021e00b86dd205a021a081c001003d021e070801f010e02841498b372d120e1c00040e983ea020cade858a810f0a4c14c80750e661b7407080b1002e298c577846303d60db427681a5176d013e74a823d1d2500be34d8087003d005e89a801714e2024c01381c6802f35340499135005e4f3c0fc8017020236cc472879505321a041f1859f021e013c149973a809f1e541f188e5279e04040fc87950a32249c934801f032607d439c82f302d100be070801f1a9a026c96b943b003a064c8d78401005e0cec048806b003e0b0414982ab045a12940274091803e0a4c14c825d194e09aa027c085226a03cc6d080830b160e6c681402f803e03843a08193287644d496b840103ea04048d7801d1a9a0f1c04d829303f20a64079869b067a05d41848681102209746748da1010600bc074853d275217c4462804f002e105c41b839510f6362c3eb833f0f6e024403e844f118d0246048812b054a0d12074d1351ed5038600f802b038d037e89a8de301be5cbc14c947d0d0235f205dc5970a3242fa049c06b003d021e00381c680cb02f489a80e1076d014e89a810d027245b200fd1351442023c0ad823100a644d4510808f1a9a173c69183e3078e4bb4042829901e60194a89841708a20a4c59b896f0a3a56b400f40658502014e029806522ee44d4510808f060e021c02991351442023c9768d9f05ae29f2043c087040e014c03280c5226a040473a84171442023c6a685cf1a460f1c97680f315de0a4c05d93a9247a013c074809316ce) (q (ReplayFast.packedGroup 6 0x198c1ac803300d63b847b58d3d0615041619d82bb06bd03c604181dd02d60a9404e81e7052a03c4082830e8107020c0b5c52502bd020ea1d82a7052a14fc1578c1d27fe00140af978d06b200cc03592a300a2112429081ff1962078c99a84eb02d6139448a814f1ed64bcc0c68351055a0c2c1eb8082855f061400242a7800a057c1ac806b058a0a549d4822705560d7c19e42278cca00140af8295091e07dc06886632f1a0d64019806b2546089ca7a817f0dae5acc1538c6901060e4c2a342a78532382a113c9290676248a0bcc3530521057e14a978d25464b5c1134045910649aa002cd0105a6034416e82972546014414a92ed00664ea4002804506560a9c1f585cf02f20abc0af90990dc23502169c0d105ba0a5c14a92ed00664ea4002804507d6173c02293d7067e0abc19a802506310b2e541819d00e62db2153c44b01a1081e0058dc8823f00c45268d2101723d12082d3ff052d022616982cb05520f0411480d71ace020401c8207020a06fc0448d01023e0a9cba6830704d50b4eac382a88597515c154ce4f00c6174413a92a31bc9048e2928122840308044b584cb0a390a969ed860885471cc435082a310323152149c0d1009109f606880b70091094605b82d6843b01cc061420b860a01e2102d1170871080e34182ca83bf1cec95841c586620e8a0dac01106b5067e287966e832f12041fa41918d0609f202bc5b1063d00de02b803716cd05ee01b829a82df3114087416594fe122410e4029805240da08ec13f043a12b204bd41d0459016602c822880d3035c8e19457032d016e02d83e907de00141f185ff0bfa094440d86af00d1016e2ff80610b9e28841d983e71a02199433180d727220c7c19b805b06520ae4183405b94423404009958925da0ecc019811d00b601e463f80df1aa602cc929823880c305bc1d980610b0e32c4153817a80c3064439f8375052a190c0b783b325ae080c03585ff0bfa025c0cf806102c9067e19983a70b0a53742bd81b500224a340fb83f10762555c68c91b529b506462ff816f012e190c0c8823f0e7e37142e783a68323173c321816f0bfe28841f38cb101ae199412c8097032234641c4419193360c7c58b416f8002141204bc6650c8651ac1ac85ff0bfa0ccc04b8a21041605bc2c38cb1077e05ee15487b882df190c1ac8333012e288416383f1076251ac96b816282cb190c015816f00024b5c0b2416f8bfe0cdc19683ff0b0e11420b2c679123a34fc462819f2345018632185ff25460144000806125ae07840f3927d06020ec42df890d027b555c29440618c86000495185ff0bfa0ccc96b928d07e20ec4aab80610322158c18b835503c645ba030c643080a0d0c951800125ae0ccc94683f10762555c1ba85ff0bfa129433c833706020b5480f81e3054a15fc356806105a60642030c33d07aa0642013c285127a26cc0b24001811e17fc2fe83590002009c030851f09ce0aacb59806980222452030c0270002023c1ac85190c65017679394a3093d009e14a873f067a000404783e30bfe17f41ac866300d20dd40ef81e300c20cdc013813d065a0c8468c805d02f641e209ec1c5062a04f403c4027a386023c14a80270cc600041f4806903c60dd41f18359082e04f4068867b1e4d04f60ef873f038a06e47cb84df0a3d000604783e906b204f43318359011e0a4c1558051000e0f8c3328d3f066e0cec14a837506f61464102816f0c3a0df40fb83ff00010df649488d9284608968a28224840b023c1ac83e3052619940038d3f06760a541ba837b03420aac16083e90bfe17f41e391c30c1e000449485c71b3613bc0e08205058a105c7b581251a064f2c13891dc86f70cdc15585ff0bfa352c87c8e030b8e183c190806686e3365c217841d21510a4e3318007011e0fa42ff85fd06b20cec0e2873f1a7e0dbc19b82930a3e0dc42c2894286e3114422b84031da50a4e1f4943b0a32352c87c845105250b3603982cc86b3470c928873f052a0d6400293a92a86122a1acc2c7011e494491c91c306b2170414a81c5034646b4166803100e62262054d251015248e41b88359052a0dec8d6829886f702a48e18371247217021b8c2c701510d6679384170cca198c1b894e324a6192c1538359252d0dc6a3587b886b313ac1ac436b98d2353a1a9cd0f1a210546242848301b900060008150869f000479a4179800205e211ac00104690456000811482fb00040be4173800205ca0e8c00103a104c600081308133000404c41678002059a0c6c00103190d2600090ec86870004295401d803a0d0a15cc00105710d1600086b0867f0004a0c4337803a1bfa196c01d0c210cae000874c86430004b03431f803a16aa0eac00103a90c6e000912886330004259422f800208ba18bc01d07590c0600e830080ab000402a431380025a32187c00111dd0c36000918a861300744ce4303800231ca09dc00102750bf60008dbc85ef00044fb42f180020cda177c00111210ba600e8f8085cf007488f42e18002422216fc00121e1093e000824e85bb000470c42db8002400216bc001204d0b5600e9080859b00044d842c5800210ea157c00112cd0a9600e854c85430004475429b80022f9214cc0010a950a5e0009506852700742c1428f8002401a140c001212109ce0008c9284d700047fe425d800227f212dc0012129) (ReplayFast.packedGroup 6 0x412105c5730415086e06d88511f29084e0cc8561036905466cb83710c2d0006000815082df00040b741658002059204bc001012d0846000823480ff000403f417d800205f204cc0010131059e0008166807b000401e4075800201d2102c0010691080600086cc83ff000453f41f5800216920f8c001045d079e000863e83bb000418141d580020bba0e7c00105c1070600082de8373000414741b580020a020d5c00104e50696000826a8343000412e41998002096a0c6c00110210616000824a82f70004116416b800208420b1c0010d01058600095ba82bf0004b504135800207d2091c0012685047e0008602821f000430441058002069207dc001195103d60008ab881e7000456b40f180022cfa076c00115a1038e00080e281c3000407040dd80020372049c0010125037e0008c0c819f000460d40cb80022b0a062c001149d0196000806480bf000402f40538002014a054c001184502360008c4c80f70004565406180022cd202dc001168d015e0008b44809f00045fb404b80022b62019c001199d00460008c528013000460a4005800206aa001c2c91de1000606b8003001208fc14a805700b6000400381a125ae00441cc945700c200144ba85c10346237401984c900fa00bc025868706da2d02019c033000a03d4264804e80c3012c001806106ea0bc2008c0090006016c00080d700ae0a5411f873f0bfa17fc0258061000a114422b8b371a76198c00881b50a72285433c8375055607c424588e680b700240018295000a4bb42e7805b08a22cdc28f95570789015e0048003052a17fc002821900ae4bb42e7805b08a22cdc002851f1b6d015e00185ff04320a542fe800500024b5c08281628097000c04685cf0012001400180a9034202341cc83df28ae07cc645856f0e7e198c19d8295047e0fa4035807b27fe012c0d187b92aae109402b82eb258e0cdc8828257095e0314017810f0d0e0d8c17b90a0818b00142e0803301ea352479e82711d8102a60048003052a02341ef83e927fe0cf49c8955700950236680802b00060184004800508a2115c2b795090f71000e0468295000602a4292804a805300a482b86e320a902a6001967a811b000c0914083847a3b3a038ceeb04da4332001c009000600149768295287600ac8d680090b0e111465840038066445c00180d725ae02a429080710bda13ac273822b1a7901c600492d7287614842b380a925da00ac06b86632bfe1cf4002807102ae0cf413f87b880e3198cbc680090e7a001448a80710a02144c228823b0d525d92038c009000a161c2dd94ee800700249ff95ff25da0a5496b80a904c60cec1858003154603cc6328bd101f630b2001c0092bfe4ffc4c192ed052a4b5c054943b0ace000c03582630676001c0388687163603145e78213185501c600281a280070c945508a99153a29ac13187310c7a1b0c19d80031509015610e8b5e809700144ba83c5000e49d2004c04b00aa020ca3d911700aa00240028f2705320612025c009000a012c038948b1e4e0d6402a9239047e0a54065803b0119032ebc6962301950236025807129160d64332866300aa01ac00485ff0bfa0fc46ae857b1a620044a6c40718096522c0048071019e07fc0198345011a012c1ac805524721994331806b000a0a7c48e84f1258e24549c186d5244e0802038c08d00960d64332866300aa01ac004829f123a0cdc96386d5122a4e8c278807107e1023602583590cca198c02a806b14b20a7a025c055005603b4025808d01be0f7c1f486650cc6015403580052722015c19e836f1ab9012e046859d001a037c2fe83e90bb21994331805500d60c24254804b1a3103b604680df07d2555c00289748097015406f808d07d20f7c9c8833d0cc6199402b803300c20a6c025806b001200141b789750832068c08a811f02c201cc23e802e81bf51ec046c04b0066198c02a806b0012037c1a2808d116e40d401a84e51ed5037e019805500d6018414d80010069012e019805500d6445c025945700c205ea02ac009000a00cc02a80df0b9e20a206fc05500c200cc976829b01be0a8419c803081bf4bb406f82a903aa00c206fc05500c200cc9768009000a3404ad380df04a208e463f40558012154c07680548107000496b4055a5da033a028ce1100c500260288f0b00a201546ad800725f210442db85af04364794004829525710156030820500a300140e787b8804b131c0444005800a445c00280251a020f62012c0052546009403086650cc601ac95180050aa200e414a837507b20154186834302fe00de69f8066804b01aca2b83ef07ce09ec01b83ef25ad00160418005000201ac951805100de009437682670331009614a80050cc601440f9806f0106000439f85fd0bfe01ac0128fa9020a06e409a84a880a3020c002800125ae01849518051052e555c473832b0ac501460418061052a001403580010bfe17f408284ab07720c6c07882ab06764b5c39f92a300a2198c1ba8d3f21ba0b7418b84f703820df2082c33d1892195c18b891481e30b1c002408382be435c0af8359000a01ac95186630cca03c414a8375091e0bcc041833b031a3682041c083000a057c1ac806b067a0aac6e18226810703c4331815f06b21994002806b25460dd414a848f010652d402882dd052e53bc9d48105067a0aac46c83750cca)))) (q (q (ReplayFast.packedGroup 6 0x2b3c00a8465000a065c3248abc8147015434d409b8e82550c17691f080ef00140488ad503be2b2403c862b002a02dc2438a630cb6065c4278ab70ece03e403b8a9f0016491a048c0790c56005405b8487012238dc04d8a6f0cb6212442788470f861d9c3d6883d01f2028c54883630aba2572051c06d14c607cc4a894f51c4e0924142828304ee24441068241047a051c84c92db06ee2d64544409b802a4e2c4358a91108a31dca7a409180f218ac00a84870122155c361868721fe325a048c09100f21cd4315801515922ad4bb98849108e216c41e855d0d0e577c64b976b0dbd024620b8015016e121c00292470092058c9544079882e0054002807915a638dc566809106c60da45498001019a026c3248aba81371ccc31581ca812318ac00a8487230101e656d805515a5017620b827c802b005405f4021aede001200ac0210122017400a810500aa040c10e80bb0e660db42ad93cd10de216c96b85030d0e21a437e405d817e050c05f805502060084048803101a2087405c80bb0d0e035c7a34021817e01e402a80210d36000408180bb0d121d0402e81050e664e2401886270aba1ba4907856b002a212c0838117017a05cc146407980aa008434d8001020602ec344810501d250ec2ba80310c4e120c8fe405d80aa040c3618e3700290086002802125da02fa010c021009e040c05d800700f201bc17c805c80f302ec010804f043a040c06b807902120d8c343919280f30aac010817f05660ac40a689390d2255a4224844b248e070402c404f83e622f42bc8a4919ee1cec34a82f912da4fb464f81bd2ec6035400281fd018203ac8d340218062041405f8055020638dc2328015000a118432481068013035c61f400181460084a1d805500020024027857500f100260108055000202a4b0d943b0a9e4b5c28183f30e820684087811701be01e4350937b00121b0c24a88e3192e026c217881309a5028e06c80dd00420154ba683f30d0e2a0c069802100aa02a41f980a30d66339c603813318210376010974d00aa1a6c0fa91fc81b3008402a80d900f2008402a869b01ba586c12640dd8282008402a92d70d3604fc165810a81b30084067c0550d3605d2061c6a10a0e5912051c0a30a9e50ec01040a387e603740a980a3004201540ce8733000218a49ce815b108e20f496b86ef0a061c3438781cc814700843a083f300aa067405180c327120472051c0dd004201540ce862725da0c94000865b1092211c42d883d0dbe1a1c64b408b8d460cbc35e4079827e0482010cb670042367c53e4021819e00040ae8b6714fa00845e580d901fa1d9c427975307e5008653e802106ea0ddc5b3810f019e057403c8c0107e60cf46738233181501e60ae80cf0d660fca010c0210552057453e807316cd00860128021011606fa010c0cf000204a40344017804a0aa2000c3f301460084000816900f201540ce81270a06056cb0d82a30286005a051c021000205a403c8055033a030c31380a32c36141cb3340a380aa0674313850302b61574b0d80a30546165c00b937b0239000603c8021022a030c00081a1022e060208ac02100f201540ce81270a325d3408a813f0959049e96b80788137206441181c880f30574010c0790042073c0d2938d0009008603c81a503aa0084bb78bcb0c720dcc60981cf0e6a29f46d4809b02ca307c36181271a662f7c35184232c89049e03c81cf03aa026c0b28c1f2c3600846d48a7d034a0ec4b9c86af02ae206c831832506462d9c110807312765e84122409b80f200846d48a7d034a0754bb78bcb01b20ec46098b0503da05dc093809b2e721abc0ab881b20c60c941918b67044201cc0b687a90489026e69981bb17bd008603c8c0b182607540e787350042125404d86832c36307c39d8165187e2c145f185550d8e18c431c86531b822f2c0be920082cb29242bc88bd0d92002c9f7844c813701e46098c0b0042125435087350d6a218440f943314f901e604d8055090e05945fd8bf125ae50ec281803110560c5415180790ad62fca0b2c165183a026c96b974d0a0604fc02a8195036e3064581812f095906de02a81b71822339c5b641b7895a586c09782a31601065602a8a7b14860c9c5414165813601542408487180e2fbc5fe943b0a9e15d42b38aff17fe1b0c0bb8495036e29da04dc13301362f9a099c117021d04860ff84ad015104560b2813280bb1a1c0d1403b800a1d0402a9389248e50ec01d80311b5e068c2e082cd03710156aff92d728fa08bc9b5813f00aa035c4c480d100ba1464087405d893e3c9c2cc811500ba249c2df8f00822b338c7e98229086e477202ac1fb045e04849b5813f006201e401e92ed0bbe04541c180548243043c28c822f26d61ce42d0820b0ad2153c9b5813f1d5e00c403c8739187e1bec09086c1046a1a345f98bf102ee065211ac3f306ba310a117c0d7191257fc9b580d10d961b3c087846525da07ec04d80070f72242c12f40a38d36586c9074089814600f2012c06d01120fbc2d98025098a12fc117803b22b108be03683ef069e0092053cd6d16f1028e01d8456803709e4002400b83e61cec0ef80d7117a3494b31901d04c2403c199800b0036028c053854905ce16541d8845f0f8d08b6a0e80048127024c3148046845711440d541dd83ba04d2113ca530c52031210ec1030c52) (q (ReplayFast.packedGroup 6 0x5474020912b1abe3bcc3a580b325b20f34021403b801a0ddc1ba807d06f20104a8e83a52db6068c1e6868702622f0a007c519011e0c943f1400d80f600fc3dc80bd021e035c01f87b9000a0a1c04b803f0f7201dc04c837705d6003428f9389071600ec1f48f26801b07cc1f7803f00ee0264007808f0272322c0d787b9000a0a1c1bb800d0a3213bc174872f04a60294048856f25ea4bcc08f409980ee0fbc0f9808f2a864bb405480990e36147c48281392bae0bd4002818d030d025e04b807e80ef00fc03b87b9000a0a140f98001050e02841bb82bb001a1a6c46289052836068c04d851f271220ac1c58c90814300fc03b87b9000a0a140f9808f0e964bb4194915b0a3d01de01f8071800207cca088219259616bc2d8809721f6317c8708071022500fe01f8077000200149518027008207cc00680a3050a0a1c050825f14660bca051c03f0002009c9518041014607dc06b818d0579028e002810f254600fc03b8027013e00349c4800107de023c06b872b040a05ec0da836909c100fe08783ef078e4a8c013804121ae035c0c682ab01520cec15f947903ee105c01f407786ee01da006c00d01460012006c00519ee00343958daf03a20a14143802700d601fa051c10f0016491c02a81ab001615e422690d708a5027e0479756813b064c2f2400d800e064c2ef9239246200046bf8fd9001a0a1c394826e8137023c8ad833c8087010c017409985fe0b0c0004097804e24e204ac7350d0e19a4a18408f83ce05ac04787b8812306ac6d7408f81ae4a8c0028041004e0a2c144807f81520ddc1ba803680e3080c03882e504d209d474c407180e2443a03dc0d700fd00de179803700010176155800080630174018407799ee010410b80b68083010425b80012546376467b807702321a6c16140778082549a02fc8df144101660bd8199038206d41b68da1262201cc021c62901c101066bb806f2a8604dc38f8005034e11fc03781f30082039c04081e91442147c0d88157221a0f4a013c095004e35dc02081f300de090c23f81b30a3e001408c950312f6039c05081b11221009e01392a10086085c2d680cd00b20a5c1188247044608dc1ab809d0e4a0a440024059804e085ca3882ab0562064c97680cd254216c42d78043012a146caa1871b000a182c0c389b302aa147a013c09521ae043c1f7805f03e605fc013807b00ee38dc0fb82c50dae001492384a3011e03340ac891101960a2404d80591ed601d40fc81b8811f0004051814e80f7009c28f8094804f023c02f851b02fe043c00480950a32009c000833d0d36231405c82b5000a102c03d4027812a043c28c808f00be146c0f990d7000a01ecbb780c9018206c448880270306039a03dc005001202540fb82c500f615ea047c09f0129017e02f92ed00d6034402f82dd021e050c04a851909464bb420b83ef078e435c01fcd03024a09c40c491dd00024f2c7b5803f072501ee1ba83770121017e0028009021e0a5c04a83ef0a06023c1f1941d00f6025c0cc81b506da026403181350e620334155887d03820a74988807312c218a402f407b81520ddc1ba8005052e0b7404a839d0e56000405080bd050e3c14066872f01fe01ea04fc08f0151025604a818b02fe0314b9e809f2b1228840ec81e105b6091c05f8095031605fc062973d013e562451081d903c20b6c05d8000818b002404a817f013e562451081d903c20b6c12381e3018a00140698725052203542399229019a000403582f281ab02540f1817f03b2078416d8297013e091c00480d30e4a0d34002829125ae21f4066800101320b3a069c0950316027c062800503c605fc14b9589144205e4326956b01a20c4c69d844c818b02540bf809f2b120ddc5104095812a288406281f311bd031610f8095818a002406588d7018a02f404a819325ae0024a7a822481970e3c1428350818b064c04a80c50bc254a41a840c580d602e400089870676025414b82dd000a0dd40f48159018a53d41ab87230e4a0a4491495f0818b025416e82970172000419d837503d205641bb800505560cac0d484f5071102e616088c5067a0c4488840958172085c000809500de07cc19e80bd227202fe03588c4817b0a1400240b9812a0014142814d1366001c04a80a100de02e4064844b036201ac6ea40b9812a07cc0a689b300de02e405dc06b055502e60fb833b058a0564806837711be0d2c17684f70956043a04ac1930ac607cc04a833b28461c6c0c9800529ea495c0c194230e4a1c8c1cb80b9052248a47f540b981de039c06481ab0e550256a11871b03260014392809500de05340f98001057603bc06b92d70f9a05ec0d5844b006902de34d80a9934e0c1c0004091a9ea1b640c5900d050a1cbc5ac807b989607a203cc0cd000101de0bf847f0d21012e00a8077009601e404880c506da02a403d86c302ee5dec3c480f310e6240a054c05d0062050c076409181da0174ba6803080f325c4076407780aa03b202ec05d01da005402e80b7082e0154025862d00ee031406893de80ef01740798055009618b400a80b7082e38dc03d85570d861a1c64b886f10e620743e987f900ee032c087811701ea07c422040778d42141c17d405d802a121c02e8077012201e431580d7015200043a0954300aa29a4107868d00564212054c41700f2024403b80551c6e) (ReplayFast.packedGroup 6 0x6c4ba400b803a001c087800f011e06340b185290022002c00dc93715a9004600e8163021e003c294802b008e0634aab8b431a4a13f4010805d03320742006c101001a30fc668400d821e003c047818d02c614a40068cd100173494452800b117a3fac00887ce801b00ac5a04001801e00340b08001001a18a4262801a801b007c00686e30059002601e810f001e2884012804302ce01a401d82b8800718a41b48002800b0014160800880270b040094001800200a201ac2c1008900ce160813a805b000483f401f800241f200dc0012109005e0009046801b00048204003a08a00060068033000e005c006820d011e01ac001801700020aac020800d041a020c2e040038006014411e82d08007005c1718002802f008c00b8001041e001a00bc0d7041a001c00b82eb003e006a00bc10f005a00360038023002e0034044401781ae470c106801a8027445c8e192d70002035c1f388c5131622bcaab400d801a01b488b80170aa20fbc01c820d000a020496b8375004e0964073801301ae01fc0338287076a12c2009c20f0001003688b83ef0082010c96b816700d1001e006803d021e001c03a8463001e006446e8687241a26a4a638034801b00f45e1800780aa01240c2804b19ee001c19e805511ba00140f9800d0012064c03840098002158c4ba8285227201bc786400780aa1cec0098cf703e6001c46e8005001a158c4ba8287050a01bc004806b006d012e1278292809301240278012809301540098cf70af222f4524896d04ca130c365808f021e003c19e8b8b0279004e02a801315dd011e19d8000807b043c00792d68057043c007802b1442008c03d818f002600ac01e80470f720014024864b013e08aa024c03d021e003c015807b031e004c02387b906ea0ddc1f880d7031a001405e8049070a068c047846903ba4b241a34049850e0134179807f0002033415580ff0352349c1588208808f023c0138163000a552404f8058807b043c007803d013a00f401381632a921caa015c02b2b0e043c00780b3008e06ac024816f004e25d4a2b87b901ae068c67c81908093004c02381b5016607b40c780490c521ccc10988748093004c023806d016607b40c780fb01b603dc3b0878304264dca023c10f00870f9c116402b8166063c1ec80488027035c0c78c3f0056561cb31804300821ee400983cc8087561c03f80bd07b21ee2015c0d70e76043c007818f114a598c03d8a2100561ee406882dd22ea0104496838880570dd439d96631a4a30fc1e683cb040e00aa01fc5c103fa368201ec0b3009100ee01d81a7035a017a01dc03b02c6008c5108005266a0f9c01e8013050e11cc0eb403b807604dc09c8e8914420014055894e807709ec5104033803e2882016c00f144100ae03f82f3187e4a5c13f8000804700b4019802b0046043c1f483df000a50740b18211006b14a40138974805b008c2ec8123005a0e340a088dc805b0e340878141006600ac03583e907be515c8fa91cb1d0247dc83590bd18b6172c01685e7023608543cb879f2b220012019c5cf021d008e18e810e803f003c087401d800e000200dc0350151004620b803d0b0e157c1b5823d02a1003e00d8011001e147a008c00f001a0fbc00e802300220db400f86290066033c01d836d08e21e2c05a403b8e6259ac1b2812d019a0432019c62906721a1c0f2401f8e6207ac03a812f0d0e0ce403194a700e6038a008c023003a01541f78503003e01d40298339033601cc0008063002e0d8400380330021007e01181eb003a01540028279001e00342818735003e02c40678bb501660b0409786a10296119461e8b7b1f5e529c0ed84b50eea4eec3e0881906c2044200fc73503d60ce4097803b033e007c0cd807300020cec00b403b86721cd40f581c5033e30d2011c01d00aa003c2818015009600c405981ed0e6a50ec2a7856700762b1c5348acf02ee008c9b98ac5152a000401392ed0092001c24087b903a62af2011c7850f02207442d88230046292c42e8a8d066a01e454a403b809600541b68327157e1a8404a401d80aa0014006801d002a012c56d8031038607b419387cb159a4e3455d401d80320154006808f07de007403280af023a0db431492ed000e4c4200ec019001a0fbc281819b00e600049768055000e00ec031401b801e00341f783c70a06006c02a976b25da007400c808714a201cc031802b0077283c019c0270b81007602a800504f2007403a8a4102562bac0678af505b2030c23286870c52215c42f8ae109c61f0442194352ee6227a00ec055011e00ec00e8a53044e00ca01dc08f0126011c019c02b0d0e035c0a2401d80aa01cc0f7801d00c2016c350814b0e62586200ec1ef00e6015416c8ce702e2577400084651619006e0068a4d001a0214078800f16662bbc6738b40801f003428c800f149a03c40428b4100362be457786b32ede2cb2007c51905fa003c00a80b315a6012c00a80052ede070410d8ab6801f14641f78503025e003c047836700021fa41b0801d0032071c6278fdd002e009c056401d800a023c1b380010fd20db41b080a7007605241cf87750efa1f044309575053a00fc0468033056e095461f86ab003900fe351808b246a2f0c1a08b8080772dd40638c27187601cc01386cf0e7608042e0400f8a320fbc097800f00c600340e3803b037e))) (q (ReplayFast.packedGroup 3 0x24087800f02c6035c00088ed011e23c40028c3f0a5200d40af400d81ae000447683690d12005a005c03d000200244768003000e043c007816301ae023c4788005187e14a401a9344800b002400088f10056043c00788ed06ea2d0c00d8004800f043c00792d7000e0024087800f000223b41ba802b00ae23c40b08004800f043c00792d700560004476800301ae001c56d8031117a2942003c009000223b4001801901ae0ddc0398cd11a4a30fc380803f0066004a000c00906ee043c06b800f25ae043c0b18023000e0074000800d0016004400acc3f005d004600a800f0a2a14a2005c01d021e003c0058027187e) (q (ReplayFast.packedGroup 1 0x3c00092d7000d0006002800111da000c0068064800f001406b8015001200044788005021e003c0b188ed011e14a401a80e4800b00f4003800d0016) (ReplayFast.packedGroup 0 0x21e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36418 : (runProg 6 (evenMask 217) (s36418,get4 s36418 0) p36418).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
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
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3365 := (m.bitC 4 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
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
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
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
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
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
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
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
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [30] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [39, 57] [30] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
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
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h42 h48 h76 h84 h86 h88 h94 h96 h104 h106 h116 h118 h124
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s36418 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3683,Z7190,(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4821,(R Z7835 u118 118),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1901,(R Z5562 u48 48),Z1901,Z1901⟩,⟨(R (R u116 Z2694 116) u124 124),(R Z6741 u104 104),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z174,Z3885,(R Z7288 u118 118),Z174⟩,⟨(R Z1154 u24 24),(R (R Z4977 u76 76) u124 124),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2040,(R Z5794 u124 124),Z2040,Z2040⟩,⟨Z2961,(R Z6864 u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z4246 u84 84) u124 124),(R Z7488 u118 118),(R u88 Z382 88)⟩,⟨(R Z1337 u94 94),Z5109,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2241,Z6087,Z2241,Z2241⟩,⟨(R (R Z3228 u94 94) u118 118),(R Z6980 u118 118),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z648 79),Z4632,(R (R (R Z7716 u94 94) u104 104) u118 118),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5254 u48 48) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2398,(R Z6563 u118 118),Z2398,Z2398⟩,⟨Z3451,(R Z7100 u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3724,Z7226,(R u65 Z31 65)⟩,⟨Z917,(R Z4874 u124 124),Z917,Z917⟩,⟨Z1929,(R Z5584 u124 124),Z1929,Z1929⟩,⟨(R u113 Z2745 113),(R Z6762 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z226 65),Z4048,(R Z7347 u94 94),(R u65 Z226 65)⟩,⟨Z1247,(R (R Z5019 u76 76) u124 124),Z1247,Z1247⟩,⟨(R Z2130 u106 106),Z5827,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3024 63),Z6892,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4388,(R Z7632 u118 118),(R u65 Z449 65)⟩,⟨(R Z1392 u95 95),Z5160,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6156,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3251 127),Z7000,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z695,Z4706,Z7740,Z695⟩,⟨(R Z1762 u106 106),(R Z5284 u84 84),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R Z2504 u104 104),Z6615,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3500,(R Z7120 u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3813,(R Z7243 u94 94),(R u65 Z66 65)⟩,⟨Z984,(R (R Z4904 u76 76) u84 84),Z984,Z984⟩,⟨Z1948,Z5677,Z1948,Z1948⟩,⟨(R u127 Z2837 127),Z6792,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z282,(R (R Z4116 u76 76) u124 124),(R Z7382 u104 104),Z282⟩,⟨Z1288,(R (R Z5043 u48 48) u76 76),Z1288,Z1288⟩,⟨(R u42 Z2148 42),(R Z5859 u48 48),(R u42 Z2148 42),(R u42 Z2148 42)⟩,⟨Z3124,Z6911,Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4468,(R Z7660 u104 104),(R (R Z509 u76 76) u106 106)⟩,⟨Z1452,(R (R Z5188 u48 48) u124 124),Z1452,Z1452⟩,⟨Z2340,(R Z6287 u118 118),Z2340,Z2340⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7029 u118 118),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4742 u76 76),Z7762,(R u15 Z726 15)⟩,⟨Z1814,(R (R (R Z5308 u48 48) u84 84) u124 124),Z1814,Z1814⟩,⟨(R u113 Z2535 113),(R Z6668 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3572,Z7139,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3863,(R Z7265 u104 104),(R u65 Z126 65)⟩,⟨Z1075,(R (R Z4932 u76 76) u84 84),Z1075,Z1075⟩,⟨Z2001,(R Z5764 u48 48),Z2001,Z2001⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6838 u94 94),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z331 79),Z4168,(R Z7440 u94 94),(R u79 Z331 79)⟩,⟨Z1305,(R Z5060 u84 84),Z1305,Z1305⟩,⟨Z2212,(R Z6003 u104 104),Z2212,Z2212⟩,⟨Z3194,Z6940,Z3194,Z3194⟩⟩,⟨⟨Z580,(R Z4582 u124 124),(R (R Z7690 u94 94) u104 104),Z580⟩,⟨(R u22 Z1508 22),(R Z5227 u84 84),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u42 Z2367 42),(R Z6511 u94 94),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3393,Z7052,Z3393,Z3393⟩⟩,⟨⟨(R u79 Z747 79),Z4767,Z7807,(R u79 Z747 79)⟩,⟨Z1848,(R Z5519 u124 124),Z1848,Z1848⟩,⟨(R u113 Z2577 113),Z6715,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3641,Z7162,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3691,(R Z7195 u104 104),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4825,(R Z7842 u118 118),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1912,Z5572,Z1912,Z1912⟩,⟨(R (R u116 (R Z2698 u84 84) 116) u124 124),(R Z6746 u118 118),(R (R u116 (R Z2698 u84 84) 116) u124 124),(R (R u116 (R Z2698 u84 84) 116) u124 124)⟩⟩,⟨⟨(R Z190 u84 84),Z3978,Z7302,(R Z190 u84 84)⟩,⟨(R u88 Z1161 88),(R (R Z4987 u48 48) u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2049,(R Z5805 u124 124),Z2049,Z2049⟩,⟨Z2978,Z6873,Z2978,Z2978⟩⟩,⟨⟨(R Z401 u104 104),Z4318,(R (R Z7581 u94 94) u104 104),(R Z401 u104 104)⟩,⟨Z1341,(R Z5113 u124 124),Z1341,Z1341⟩,⟨(R u42 Z2246 42),Z6103,(R u42 Z2246 42),(R u42 Z2246 42)⟩,⟨(R u63 Z3234 63),(R Z6986 u94 94),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4644 u124 124),(R Z7723 u94 94),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5269 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6579,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3456,Z7106,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3739,Z7230,(R u1 Z36 1)⟩,⟨Z935,(R Z4890 u48 48),Z935,Z935⟩,⟨Z1933,Z5609,Z1933,Z1933⟩,⟨(R u22 Z2768 22),(R Z6768 u94 94),(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4066 u76 76),Z7354,(R u65 Z237 65)⟩,⟨Z1259,(R Z5024 u76 76),Z1259,Z1259⟩,⟨Z2135,(R Z5832 u48 48),Z2135,Z2135⟩,⟨(R u127 Z3057 127),Z6896,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z459,Z4404,(R Z7639 u94 94),Z459⟩,⟨Z1397,Z5164,Z1397,Z1397⟩,⟨Z2300,Z6199,Z2300,Z2300⟩,⟨(R u127 Z3257 127),Z7010,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z704,(R (R Z4714 u48 48) u124 124),(R Z7746 u118 118),Z704⟩,⟨Z1787,(R (R Z5290 u84 84) u124 124),Z1787,Z1787⟩,⟨(R u49 Z2517 49),(R Z6631 u104 104),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3512,(R Z7124 u94 94),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3828,Z7248,(R u65 Z70 65)⟩,⟨Z1023,(R Z4913 u76 76),Z1023,Z1023⟩,⟨Z1959,(R Z5694 u48 48),Z1959,Z1959⟩,⟨(R u127 Z2849 127),(R Z6822 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z291,(R Z4124 u84 84),Z7394,Z291⟩,⟨Z1293,(R (R Z5047 u48 48) u76 76),Z1293,Z1293⟩,⟨(R u42 Z2152 42),(R Z5865 u48 48),(R u42 Z2152 42),(R u42 Z2152 42)⟩,⟨(R u127 Z3151 127),Z6916,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4492,(R Z7668 u104 104),(R u15 Z518 15)⟩,⟨Z1490,(R Z5192 u124 124),Z1490,Z1490⟩,⟨Z2344,Z6319,Z2344,Z2344⟩,⟨Z3321,Z7038,Z3321,Z3321⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4747 u48 48) u76 76),Z7775,(R u15 Z731 15)⟩,⟨Z1819,(R (R Z5312 u84 84) u124 124),Z1819,Z1819⟩,⟨Z2541,Z6675,Z2541,Z2541⟩,⟨Z3589,Z7146,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3873,Z7271,(R u65 Z130 65)⟩,⟨(R u22 Z1084 22),(R (R Z4936 u76 76) u84 84),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2019,(R Z5775 u48 48),Z2019,Z2019⟩,⟨(R u49 Z2920 49),Z6842,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z341 79),Z4180,(R Z7446 u104 104),(R u79 Z341 79)⟩,⟨Z1316,(R Z5065 u84 84),Z1316,Z1316⟩,⟨Z2219,(R Z6023 u118 118),Z2219,Z2219⟩,⟨Z3198,Z6945,Z3198,Z3198⟩⟩,⟨⟨Z587,Z4592,(R (R Z7695 u94 94) u118 118),Z587⟩,⟨(R u22 Z1518 22),(R Z5232 u84 84),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨Z2377,(R Z6520 u94 94),Z2377,Z2377⟩,⟨Z3399,(R Z7061 u104 104),Z3399,Z3399⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4775 u84 84),Z7814,(R (R u79 Z757 79) u95 95)⟩,⟨(R u116 Z1858 116),(R Z5547 u48 48),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R Z2619 u52 52),Z6721,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3647,(R Z7168 u118 118),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R Z7200 u118 118),(R u65 Z23 65)⟩,⟨(R u22 Z876 22),(R Z4845 u48 48),(R u22 Z876 22),(R u22 Z876 22)⟩,⟨Z1920,Z5576,Z1920,Z1920⟩,⟨(R u49 Z2705 49),Z6751,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨Z194,Z3994,Z7333,Z194⟩,⟨(R Z1181 u95 95),(R (R Z4998 u48 48) u76 76),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨(R Z2056 u48 48),Z5810,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2987,(R Z6883 u118 118),Z2987,Z2987⟩⟩,⟨⟨(R u1 Z426 1),(R Z4356 u48 48),(R Z7587 u94 94),(R u1 Z426 1)⟩,⟨Z1370,(R Z5134 u48 48),Z1370,Z1370⟩,⟨(R u42 Z2256 42),(R Z6127 u94 94),(R u42 Z2256 42),(R u42 Z2256 42)⟩,⟨(R u63 Z3239 63),(R Z6991 u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z679,(R Z4678 u48 48),(R Z7729 u94 94),Z679⟩,⟨(R u42 Z1729 42),(R (R Z5275 u84 84) u124 124),(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6587,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3463,Z7110,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3765,Z7234,(R u1 Z42 1)⟩,⟨(R Z964 u84 84),(R Z4894 u48 48),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1937,(R Z5623 u124 124),Z1937,Z1937⟩,⟨Z2806,(R Z6777 u118 118),Z2806,Z2806⟩⟩,⟨⟨Z247,(R Z4086 u76 76),(R Z7360 u118 118),Z247⟩,⟨Z1267,(R Z5028 u76 76),Z1267,Z1267⟩,⟨(R u42 Z2140 42),Z5836,(R u42 Z2140 42),(R u42 Z2140 42)⟩,⟨(R Z3068 u124 124),Z6901,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u42 Z475 42),(R Z4416 u124 124),(R Z7645 u104 104),(R u42 Z475 42)⟩,⟨Z1404,Z5178,Z1404,Z1404⟩,⟨Z2326,Z6216,Z2326,Z2326⟩,⟨(R u63 Z3265 63),(R Z7016 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z712,(R Z4724 u124 124),(R (R Z7752 u104 104) u118 118),Z712⟩,⟨Z1796,(R Z5300 u84 84),Z1796,Z1796⟩,⟨(R u113 Z2527 113),(R (R Z6647 u104 104) u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3538,Z7129,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3832,Z7252,(R u1 Z91 1)⟩,⟨Z1038,(R (R Z4919 u76 76) u124 124),Z1038,Z1038⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5704 u48 48),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2859,Z6828,Z2859,Z2859⟩⟩,⟨⟨(R Z297 u86 86),Z4136,(R Z7423 u94 94),(R Z297 u86 86)⟩,⟨Z1297,(R (R Z5051 u48 48) u76 76),Z1297,Z1297⟩,⟨(R u42 Z2156 42),(R (R Z5871 u48 48) u124 124),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3162 127),Z6922,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4506 u124 124),Z7677,(R u79 Z551 79)⟩,⟨(R (R Z1494 u94 94) u95 95),(R (R Z5218 u48 48) u84 84),(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R u42 Z2353 42),Z6411,(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨Z3328,Z7043,Z3328,Z3328⟩⟩,⟨⟨(R u15 Z737 15),(R Z4751 u84 84),(R Z7789 u118 118),(R u15 Z737 15)⟩,⟨Z1825,Z5472,Z1825,Z1825⟩,⟨(R u49 Z2549 49),(R Z6695 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3595,(R Z7152 u104 104),Z3595,Z3595⟩⟩⟩,⟨⟨⟨Z147,Z3877,(R Z7277 u104 104),Z147⟩,⟨(R u22 Z1094 22),(R Z4966 u76 76),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2027 u104 104),(R Z5781 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),Z6847,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z349,(R Z4194 u84 84),(R Z7470 u104 104),Z349⟩,⟨Z1323,(R Z5070 u84 84),Z1323,Z1323⟩,⟨Z2229,Z6061,Z2229,Z2229⟩,⟨Z3202,Z6970,Z3202,Z3202⟩⟩,⟨⟨Z591,(R Z4606 u48 48),(R (R Z7703 u94 94) u118 118),Z591⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5238 u84 84),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2384,Z6535,Z2384,Z2384⟩,⟨Z3412,Z7067,Z3412,Z3412⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4782 u84 84) u124 124),(R Z7822 u104 104),(R u79 Z786 79)⟩,⟨(R Z1866 u104 104),Z5553,(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u116 (R u113 Z2624 113) 116),Z6730,(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3663,(R Z7177 u94 94),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3716,Z7217,(R u65 Z27 65)⟩,⟨(R (R Z912 u84 84) u86 86),(R Z4866 u124 124),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1925,Z5580,Z1925,Z1925⟩,⟨(R u113 Z2738 113),Z6755,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u1 Z213 1),(R Z4034 u48 48),(R Z7341 u118 118),(R u1 Z213 1)⟩,⟨(R u96 (R u88 Z1228 88) 96),(R Z5013 u76 76),(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨Z2121,(R Z5816 u124 124),Z2121,Z2121⟩,⟨(R Z3013 u124 124),Z6888,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u65 Z440 65),Z4366,Z7622,(R u65 Z440 65)⟩,⟨Z1377,(R Z5153 u48 48),Z1377,Z1377⟩,⟨Z2273,(R Z6143 u104 104),Z2273,Z2273⟩,⟨(R u63 Z3247 63),Z6995,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z691,Z4692,Z7735,Z691⟩,⟨Z1751,(R Z5280 u84 84),Z1751,Z1751⟩,⟨Z2493,(R Z6604 u104 104),Z2493,Z2493⟩,⟨Z3489,(R Z7116 u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3787,(R Z7239 u94 94),(R u65 Z62 65)⟩,⟨Z969,(R Z4900 u48 48),Z969,Z969⟩,⟨Z1941,(R (R Z5648 u48 48) u124 124),Z1941,Z1941⟩,⟨(R u63 Z2815 63),Z6783,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u22 Z267 22),(R Z4100 u76 76),(R Z7375 u118 118),(R u22 Z267 22)⟩,⟨Z1283,(R Z5033 u76 76),Z1283,Z1283⟩,⟨(R u42 Z2144 42),(R Z5855 u124 124),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3094,Z6907,Z3094,Z3094⟩⟩,⟨⟨Z502,Z4448,(R Z7650 u118 118),Z502⟩,⟨Z1414,Z5182,Z1414,Z1414⟩,⟨Z2330,Z6231,Z2330,Z2330⟩,⟨(R u127 Z3293 127),(R Z7021 u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4733 u76 76),(R Z7757 u118 118),(R Z720 u94 94)⟩,⟨Z1800,(R Z5304 u84 84),Z1800,Z1800⟩,⟨(R u113 Z2531 113),Z6655,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3555,Z7133,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3859,(R Z7258 u104 104),(R u65 Z115 65)⟩,⟨(R Z1070 u86 86),(R (R Z4927 u76 76) u84 84),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z1977,(R Z5757 u48 48),Z1977,Z1977⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6833 u94 94),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z308 15),Z4144,(R Z7432 u118 118),(R u15 Z308 15)⟩,⟨Z1301,(R Z5055 u76 76),Z1301,Z1301⟩,⟨(R u42 Z2162 42),Z5967,(R u42 Z2162 42),(R u42 Z2162 42)⟩,⟨(R u127 Z3166 127),(R Z6935 u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z562 u76 76),Z4560,Z7684,(R Z562 u76 76)⟩,⟨(R Z1499 u95 95),(R Z5222 u84 84),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2357,(R Z6499 u94 94),Z2357,Z2357⟩,⟨Z3359,Z7047,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),Z4762,(R Z7799 u104 104),(R u79 Z742 79)⟩,⟨Z1833,(R Z5499 u48 48),Z1833,Z1833⟩,⟨(R u116 (R u113 Z2570 113) 116),(R Z6711 u118 118),(R u116 (R u113 Z2570 113) 116),(R u116 (R u113 Z2570 113) 116)⟩,⟨Z3633,(R Z7157 u104 104),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z161,Z3881,Z7282,Z161⟩,⟨Z1129,(R Z4973 u76 76),Z1129,Z1129⟩,⟨Z2033,(R Z5785 u48 48),Z2033,Z2033⟩,⟨(R u113 Z2953 113),(R Z6856 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z376 u24 24),(R Z4218 u84 84),Z7479,(R Z376 u24 24)⟩,⟨Z1330,(R Z5098 u48 48),Z1330,Z1330⟩,⟨Z2236,Z6071,Z2236,Z2236⟩,⟨(R Z3224 u118 118),Z6974,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4615 u124 124),(R (R Z7710 u94 94) u118 118),(R u15 Z634 15)⟩,⟨(R u96 (R (R Z1655 u94 94) u95 95) 96),(R (R Z5245 u84 84) u124 124),(R u96 (R (R Z1655 u94 94) u95 95) 96),(R u96 (R (R Z1655 u94 94) u95 95) 96)⟩,⟨Z2394,Z6547,Z2394,Z2394⟩,⟨Z3434,Z7077,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z793 79),Z4816,(R (R Z7828 u104 104) u118 118),(R u79 Z793 79)⟩,⟨Z1893,(R Z5557 u124 124),Z1893,Z1893⟩,⟨(R u113 Z2635 113),(R Z6737 u94 94),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3677,Z7183,Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3686,(R Z7191 u94 94),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4822 u48 48),Z7836,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1905,Z5563,Z1905,Z1905⟩,⟨(R (R u116 (R Z2695 u84 84) 116) u124 124),Z6742,(R (R u116 (R Z2695 u84 84) 116) u124 124),(R (R u116 (R Z2695 u84 84) 116) u124 124)⟩⟩,⟨⟨Z180,Z3886,Z7289,Z180⟩,⟨(R u88 Z1156 88),(R Z4978 u76 76),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2042,Z5795,Z2042,Z2042⟩,⟨Z2965,(R (R Z6867 u104 104) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u88 Z385 88),(R Z4250 u84 84),(R Z7567 u94 94),(R u88 Z385 88)⟩,⟨Z1338,Z5110,Z1338,Z1338⟩,⟨Z2242,(R Z6095 u118 118),Z2242,Z2242⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6982 u94 94),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4634 u48 48),(R (R Z7717 u94 94) u104 104),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5255 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2399 u106 106),(R Z6564 u118 118),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3452,Z7101,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3733,(R Z7227 u94 94),(R u65 Z32 65)⟩,⟨Z922,Z4875,Z922,Z922⟩,⟨Z1930,Z5585,Z1930,Z1930⟩,⟨(R Z2750 u118 118),Z6763,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z227 65),(R Z4050 u76 76),(R Z7348 u94 94),(R u65 Z227 65)⟩,⟨Z1248,(R Z5020 u76 76),Z1248,Z1248⟩,⟨(R Z2131 u106 106),(R Z5828 u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3025 63),Z6893,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4398,(R Z7633 u94 94),(R u65 Z450 65)⟩,⟨(R Z1393 u95 95),(R Z5161 u48 48),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6163 u118 118),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3253 127),(R Z7007 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z696,Z4708,(R Z7741 u104 104),Z696⟩,⟨(R Z1763 u106 106),(R Z5287 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2505 u104 104),(R Z6623 u118 118),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3505,(R (R Z7121 u94 94) u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3823,(R Z7244 u94 94),(R u65 Z67 65)⟩,⟨(R (R Z992 u24 24) u52 52),(R Z4907 u76 76),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z1950,(R Z5678 u124 124),Z1950,Z1950⟩,⟨(R u127 Z2840 127),Z6817,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z284,(R Z4118 u76 76),Z7387,Z284⟩,⟨Z1289,(R Z5044 u76 76),Z1289,Z1289⟩,⟨(R u42 Z2149 42),(R Z5862 u124 124),(R u42 Z2149 42),(R u42 Z2149 42)⟩,⟨(R u63 Z3127 63),Z6912,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z510 u106 106),Z4476,Z7662,(R Z510 u106 106)⟩,⟨Z1454,(R Z5189 u48 48),Z1454,Z1454⟩,⟨Z2341,Z6291,Z2341,Z2341⟩,⟨Z3317,Z7030,Z3317,Z3317⟩⟩,⟨⟨(R u15 Z727 15),(R Z4743 u76 76),(R Z7764 u118 118),(R u15 Z727 15)⟩,⟨Z1815,(R (R Z5309 u48 48) u84 84),Z1815,Z1815⟩,⟨(R u113 Z2537 113),Z6669,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3575,(R Z7143 u118 118),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3864,Z7267,(R u65 Z127 65)⟩,⟨(R u22 Z1081 22),(R (R (R Z4933 u48 48) u76 76) u84 84),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2002,(R Z5766 u124 124),Z2002,Z2002⟩,⟨(R u116 (R u88 Z2892 88) 116),Z6839,(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u79 Z334 79),Z4172,(R (R Z7442 u94 94) u118 118),(R u79 Z334 79)⟩,⟨Z1306,(R Z5061 u84 84),Z1306,Z1306⟩,⟨Z2214,Z6007,Z2214,Z2214⟩,⟨Z3195,Z6941,Z3195,Z3195⟩⟩,⟨⟨Z581,(R Z4584 u124 124),(R Z7691 u94 94),Z581⟩,⟨(R u22 Z1509 22),(R Z5229 u84 84),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨Z2368,(R Z6512 u94 94),Z2368,Z2368⟩,⟨Z3394,Z7056,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z748 79),(R Z4770 u84 84),(R Z7810 u118 118),(R u79 Z748 79)⟩,⟨(R u116 Z1852 116),(R Z5528 u48 48),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨Z2594,Z6716,Z2594,Z2594⟩,⟨Z3642,Z7163,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,Z7196,(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4834 u48 48),Z7845,(R u113 (R u65 Z857 65) 113)⟩,⟨Z1917,(R Z5573 u48 48),Z1917,Z1917⟩,⟨(R (R u116 (R Z2699 u84 84) 116) u124 124),Z6747,(R (R u116 (R Z2699 u84 84) 116) u124 124),(R (R u116 (R Z2699 u84 84) 116) u124 124)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3980,(R Z7305 u118 118),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 Z1162 88),(R (R Z4989 u76 76) u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2051 u48 48),Z5806,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u42 Z2979 42),(R Z6876 u118 118),(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨Z406,Z4322,(R Z7583 u94 94),Z406⟩,⟨Z1364,Z5118,Z1364,Z1364⟩,⟨Z2250,Z6107,Z2250,Z2250⟩,⟨(R u63 Z3235 63),(R Z6987 u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4648,(R (R Z7725 u94 94) u118 118),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5272 u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6580,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3458,(R Z7107 u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3746,(R Z7231 u104 104),(R u1 Z37 1)⟩,⟨Z940,Z4891,Z940,Z940⟩,⟨Z1934,(R Z5615 u124 124),Z1934,Z1934⟩,⟨(R u22 Z2769 22),(R Z6772 u104 104),(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4070 u76 76),(R Z7355 u104 104),(R u65 Z238 65)⟩,⟨Z1260,(R (R Z5025 u48 48) u76 76),Z1260,Z1260⟩,⟨(R u42 Z2137 42),(R (R Z5833 u48 48) u124 124),(R u42 Z2137 42),(R u42 Z2137 42)⟩,⟨(R u127 Z3061 127),Z6897,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u42 Z463 42),(R Z4406 u48 48),(R (R Z7641 u94 94) u118 118),(R u42 Z463 42)⟩,⟨Z1398,Z5166,Z1398,Z1398⟩,⟨Z2316,Z6203,Z2316,Z2316⟩,⟨(R u127 Z3258 127),Z7012,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z706,(R (R Z4716 u48 48) u124 124),Z7747,Z706⟩,⟨Z1788,(R Z5291 u84 84),Z1788,Z1788⟩,⟨(R u49 Z2524 49),(R Z6632 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3515,(R (R Z7126 u94 94) u118 118),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3829,Z7249,(R u65 Z71 65)⟩,⟨(R u22 Z1025 22),(R Z4915 u76 76),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z1968,(R Z5698 u48 48),Z1968,Z1968⟩,⟨(R u127 Z2850 127),Z6824,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z294 u86 86),Z4130,(R Z7397 u118 118),(R Z294 u86 86)⟩,⟨Z1294,(R Z5048 u76 76),Z1294,Z1294⟩,⟨(R u42 Z2153 42),(R Z5866 u124 124),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3152 127),Z6917,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z519 15),Z4496,(R Z7669 u104 104),(R u15 Z519 15)⟩,⟨Z1491,(R Z5208 u84 84),Z1491,Z1491⟩,⟨Z2345,Z6328,Z2345,Z2345⟩,⟨Z3324,Z7040,Z3324,Z3324⟩⟩,⟨⟨(R u15 Z732 15),(R Z4748 u76 76),(R Z7777 u104 104),(R u15 Z732 15)⟩,⟨Z1820,(R Z5427 u48 48),Z1820,Z1820⟩,⟨(R u49 Z2546 49),(R Z6683 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3591,Z7148,Z3591,Z3591⟩⟩⟩,⟨⟨⟨Z139,Z3874,(R Z7273 u104 104),Z139⟩,⟨(R u22 Z1085 22),(R Z4956 u76 76),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨Z2022,(R Z5777 u124 124),Z2022,Z2022⟩,⟨(R u49 Z2921 49),Z6843,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4184 u124 124),(R Z7451 u118 118),(R u79 Z343 79)⟩,⟨Z1317,(R Z5067 u84 84),Z1317,Z1317⟩,⟨Z2223,Z6027,Z2223,Z2223⟩,⟨Z3199,(R Z6960 u94 94),Z3199,Z3199⟩⟩,⟨⟨Z588,Z4600,(R Z7696 u94 94),Z588⟩,⟨Z1519,(R (R Z5233 u84 84) u124 124),Z1519,Z1519⟩,⟨Z2378,(R (R Z6527 u94 94) u118 118),Z2378,Z2378⟩,⟨Z3401,Z7062,Z3401,Z3401⟩⟩,⟨⟨(R u15 Z759 15),(R Z4776 u84 84),(R Z7817 u118 118),(R u15 Z759 15)⟩,⟨Z1859,(R Z5549 u124 124),Z1859,Z1859⟩,⟨(R u116 (R u113 Z2621 113) 116),(R Z6724 u104 104),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3649,Z7169,Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3707,Z7201,(R u65 Z24 65)⟩,⟨(R u22 Z877 22),Z4859,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨Z1922,(R Z5577 u48 48),Z1922,Z1922⟩,⟨(R u49 Z2706 49),Z6752,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3998,(R Z7336 u104 104),(R u1 Z201 1)⟩,⟨(R u96 (R u88 Z1216 88) 96),(R (R Z5000 u76 76) u124 124),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨Z2083,(R Z5811 u48 48),Z2083,Z2083⟩,⟨Z2998,Z6884,Z2998,Z2998⟩⟩,⟨⟨Z429,Z4360,(R Z7595 u118 118),Z429⟩,⟨Z1371,(R Z5136 u124 124),Z1371,Z1371⟩,⟨(R u42 Z2257 42),Z6131,(R u42 Z2257 42),(R u42 Z2257 42)⟩,⟨(R u63 Z3241 63),Z6992,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z688,(R Z4680 u48 48),(R (R Z7732 u94 94) u118 118),Z688⟩,⟨(R u42 Z1730 42),(R Z5276 u84 84),(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6595 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3465,(R Z7111 u104 104),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R Z7236 u118 118),(R u1 Z43 1)⟩,⟨(R Z965 u84 84),(R Z4896 u124 124),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1938,(R Z5628 u48 48),Z1938,Z1938⟩,⟨(R u63 Z2808 63),Z6778,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u22 Z261 22),(R Z4088 u76 76),Z7361,(R u22 Z261 22)⟩,⟨Z1268,(R Z5030 u76 76),Z1268,Z1268⟩,⟨(R u42 Z2141 42),(R Z5837 u124 124),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3087,Z6902,Z3087,Z3087⟩⟩,⟨⟨(R u42 Z478 42),Z4422,Z7646,(R u42 Z478 42)⟩,⟨Z1408,(R Z5179 u48 48),Z1408,Z1408⟩,⟨Z2327,Z6219,Z2327,Z2327⟩,⟨(R u63 Z3266 63),(R Z7017 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z715,Z4728,(R Z7753 u104 104),Z715⟩,⟨Z1797,(R (R Z5301 u84 84) u124 124),Z1797,Z1797⟩,⟨(R u113 Z2528 113),(R (R Z6648 u104 104) u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3540,(R Z7130 u104 104),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3842,Z7253,(R u1 Z92 1)⟩,⟨Z1063,(R Z4920 u76 76),Z1063,Z1063⟩,⟨(R (R Z1974 u104 104) u118 118),Z5706,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨Z2862,(R Z6829 u94 94),Z2862,Z2862⟩⟩,⟨⟨(R Z298 u86 86),Z4138,Z7424,(R Z298 u86 86)⟩,⟨Z1298,(R (R (R Z5052 u48 48) u76 76) u124 124),Z1298,Z1298⟩,⟨(R u42 Z2157 42),Z5955,(R u42 Z2157 42),(R u42 Z2157 42)⟩,⟨(R u127 Z3163 127),(R Z6930 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4508 u124 124),(R Z7680 u118 118),(R u79 Z555 79)⟩,⟨(R (R Z1495 u94 94) u95 95),(R Z5219 u84 84),(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R u42 Z2354 42),(R Z6423 u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨Z3351,Z7044,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z738 15),Z4754,Z7793,(R u15 Z738 15)⟩,⟨Z1827,(R Z5477 u48 48),Z1827,Z1827⟩,⟨(R u49 Z2550 49),(R Z6696 u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3613,(R Z7153 u104 104),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z158,Z3878,Z7278,Z158⟩,⟨(R u22 Z1095 22),(R Z4969 u76 76),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R Z2028 u104 104),Z5782,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2946 113),(R Z6849 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z353,(R Z4198 u84 84),(R (R Z7472 u104 104) u118 118),Z353⟩,⟨Z1324,(R (R Z5071 u84 84) u124 124),Z1324,Z1324⟩,⟨Z2230,Z6063,Z2230,Z2230⟩,⟨Z3203,(R Z6971 u94 94),Z3203,Z3203⟩⟩,⟨⟨Z618,(R Z4608 u48 48),(R Z7704 u94 94),Z618⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5239 u84 84),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2388,Z6537,Z2388,Z2388⟩,⟨Z3420,Z7070,Z3420,Z3420⟩⟩,⟨⟨(R u96 (R u79 Z787 79) 96),(R Z4783 u84 84),(R Z7823 u104 104),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1871,Z5554,Z1871,Z1871⟩,⟨(R u113 Z2632 113),Z6731,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3665,Z7178,Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,(R Z7220 u104 104),(R u65 Z28 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4867,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1926,(R Z5581 u48 48),Z1926,Z1926⟩,⟨(R u113 Z2739 113),(R Z6757 u104 104),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z218,(R Z4036 u48 48),Z7342,Z218⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5015 u76 76),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2122,Z5823,Z2122,Z2122⟩,⟨(R (R Z3014 u106 106) u124 124),Z6889,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z441 65),Z4368,(R Z7625 u118 118),(R u65 Z441 65)⟩,⟨(R Z1388 u95 95),(R Z5155 u124 124),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R (R Z2289 u106 106) u124 124),Z6147,(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3248 127),Z6996,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z692,(R Z4694 u48 48),Z7736,Z692⟩,⟨(R Z1759 u106 106),(R (R Z5281 u48 48) u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2501 u104 104),Z6607,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3495,Z7117,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3791,(R Z7240 u94 94),(R u65 Z63 65)⟩,⟨Z972,(R Z4901 u124 124),Z972,Z972⟩,⟨Z1942,(R Z5649 u48 48),Z1942,Z1942⟩,⟨(R u63 Z2820 63),(R Z6786 u104 104),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z269,(R Z4104 u76 76),(R Z7377 u104 104),Z269⟩,⟨Z1285,(R (R Z5034 u76 76) u124 124),Z1285,Z1285⟩,⟨(R u42 Z2145 42),Z5856,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R Z3095 u52 52),Z6908,(R Z3095 u52 52),(R Z3095 u52 52)⟩⟩,⟨⟨(R Z506 u76 76),Z4452,Z7651,(R Z506 u76 76)⟩,⟨(R u96 Z1421 96),(R Z5183 u48 48),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2331,Z6255,Z2331,Z2331⟩,⟨(R u127 (R u96 Z3294 96) 127),Z7022,(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4737 u76 76),Z7758,(R Z721 u94 94)⟩,⟨Z1808,(R (R Z5305 u84 84) u124 124),Z1808,Z1808⟩,⟨(R u113 Z2532 113),Z6659,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3559,(R Z7135 u118 118),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3860,Z7260,(R u65 Z116 65)⟩,⟨(R Z1071 u86 86),(R (R Z4928 u76 76) u84 84),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z1978,(R Z5759 u124 124),Z1978,Z1978⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6834 u94 94),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩⟩,⟨⟨(R u15 Z309 15),Z4152,(R Z7434 u94 94),(R u15 Z309 15)⟩,⟨Z1302,(R (R Z5056 u76 76) u124 124),Z1302,Z1302⟩,⟨Z2189,Z5991,Z2189,Z2189⟩,⟨Z3175,Z6936,Z3175,Z3175⟩⟩,⟨⟨Z567,Z4572,(R Z7687 u118 118),Z567⟩,⟨(R u22 Z1505 22),(R Z5223 u84 84),(R u22 Z1505 22),(R u22 Z1505 22)⟩,⟨Z2358,(R Z6504 u94 94),Z2358,Z2358⟩,⟨Z3365,Z7048,Z3365,Z3365⟩⟩,⟨⟨(R u79 Z743 79),(R Z4764 u48 48),(R (R Z7801 u104 104) u118 118),(R u79 Z743 79)⟩,⟨Z1836,(R (R Z5504 u48 48) u124 124),Z1836,Z1836⟩,⟨(R u116 (R u113 Z2571 113) 116),(R Z6712 u118 118),(R u116 (R u113 Z2571 113) 116),(R u116 (R u113 Z2571 113) 116)⟩,⟨Z3635,Z7158,Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z163,Z3882,Z7283,Z163⟩,⟨(R Z1150 u24 24),(R Z4974 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2034,(R Z5788 u124 124),Z2034,Z2034⟩,⟨(R u113 Z2955 113),(R Z6861 u118 118),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z377 u24 24),(R Z4220 u84 84),(R Z7481 u118 118),(R Z377 u24 24)⟩,⟨Z1334,Z5105,Z1334,Z1334⟩,⟨Z2237,(R Z6075 u104 104),Z2237,Z2237⟩,⟨(R (R Z3225 u94 94) u118 118),(R Z6975 u104 104),(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4616 u124 124),(R Z7711 u94 94),(R u79 Z645 79)⟩,⟨Z1659,(R Z5246 u84 84),Z1659,Z1659⟩,⟨(R Z2395 u106 106),Z6551,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3436,(R Z7080 u118 118),Z3436,Z3436⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4817,(R Z7829 u104 104),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1894,Z5558,Z1894,Z1894⟩,⟨(R u113 Z2636 113),Z6738,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3679,Z7184,Z3679,Z3679⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3689,Z7192,(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4823,(R Z7838 u118 118),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1906,(R Z5564 u124 124),Z1906,Z1906⟩,⟨(R u116 (R Z2696 u84 84) 116),Z6743,(R u116 (R Z2696 u84 84) 116),(R u116 (R Z2696 u84 84) 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3915,(R Z7292 u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 Z1158 88),(R Z4981 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2043,Z5802,Z2043,Z2043⟩,⟨(R u42 Z2968 42),(R Z6868 u104 104),(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨(R u88 Z391 88),Z4314,Z7577,(R u88 Z391 88)⟩,⟨(R Z1339 u94 94),(R Z5111 u48 48),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u42 Z2244 42),(R Z6096 u118 118),(R u42 Z2244 42),(R u42 Z2244 42)⟩,⟨(R u63 Z3232 63),(R Z6984 u94 94),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4636 u48 48),(R (R Z7721 u94 94) u118 118),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5256 u84 84) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2400 u106 106),Z6567,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3454,Z7102,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3735,Z7228,(R u65 Z34 65)⟩,⟨Z925,(R Z4879 u48 48),Z925,Z925⟩,⟨Z1931,(R Z5586 u124 124),Z1931,Z1931⟩,⟨(R u22 Z2757 22),Z6764,(R u22 Z2757 22),(R u22 Z2757 22)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4052 u76 76),(R (R Z7351 u94 94) u118 118),(R u65 Z232 65)⟩,⟨Z1256,(R Z5021 u76 76),Z1256,Z1256⟩,⟨(R Z2133 u106 106),(R Z5830 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3037 63),(R Z6894 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4400,(R (R Z7636 u94 94) u104 104),(R u65 Z452 65)⟩,⟨Z1394,Z5162,Z1394,Z1394⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6167,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3254 127),Z7008,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z697,(R Z4710 u48 48),Z7742,Z697⟩,⟨Z1765,(R (R Z5288 u48 48) u84 84),Z1765,Z1765⟩,⟨(R u49 Z2509 49),(R Z6624 u118 118),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3506,(R Z7122 u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3826,(R (R Z7246 u94 94) u118 118),(R u65 Z68 65)⟩,⟨(R (R Z995 u24 24) u52 52),(R Z4911 u76 76),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z1955,(R Z5683 u48 48),Z1955,Z1955⟩,⟨(R u127 Z2846 127),(R Z6818 u94 94),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z286,(R Z4120 u76 76),(R Z7390 u118 118),Z286⟩,⟨Z1290,(R (R Z5045 u76 76) u124 124),Z1290,Z1290⟩,⟨(R u42 Z2150 42),(R Z5863 u48 48),(R u42 Z2150 42),(R u42 Z2150 42)⟩,⟨(R u63 Z3128 63),Z6913,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4480,(R Z7665 u118 118),(R (R Z511 u76 76) u106 106)⟩,⟨Z1470,(R Z5190 u124 124),Z1470,Z1470⟩,⟨Z2342,Z6311,Z2342,Z2342⟩,⟨Z3318,(R Z7032 u118 118),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z728 15),(R Z4745 u76 76),Z7765,(R u15 Z728 15)⟩,⟨Z1817,(R (R Z5310 u84 84) u124 124),Z1817,Z1817⟩,⟨(R u113 Z2538 113),Z6671,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3578,Z7144,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3866,Z7268,(R u65 Z128 65)⟩,⟨(R u22 Z1082 22),(R (R Z4934 u76 76) u84 84),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2015,Z5767,Z2015,Z2015⟩,⟨(R u116 (R u88 Z2903 88) 116),Z6840,(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4174 u48 48),(R Z7443 u94 94),(R u79 Z335 79)⟩,⟨Z1307,(R Z5063 u84 84),Z1307,Z1307⟩,⟨Z2217,Z6011,Z2217,Z2217⟩,⟨Z3196,Z6942,Z3196,Z3196⟩⟩,⟨⟨Z585,Z4586,(R Z7692 u94 94),Z585⟩,⟨Z1510,(R Z5230 u84 84),Z1510,Z1510⟩,⟨(R Z2372 u48 48),(R Z6515 u94 94),(R Z2372 u48 48),(R Z2372 u48 48)⟩,⟨Z3395,(R Z7057 u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z750 79),(R Z4771 u84 84),Z7811,(R u79 Z750 79)⟩,⟨Z1853,(R Z5530 u124 124),Z1853,Z1853⟩,⟨(R u49 Z2608 49),Z6719,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3644,(R Z7165 u118 118),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3701,Z7197,(R u65 Z21 65)⟩,⟨Z864,Z4835,(R Z7848 u118 118),Z864⟩,⟨Z1918,Z5574,Z1918,Z1918⟩,⟨Z2700,Z6748,Z2700,Z2700⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),(R Z3982 u84 84),(R Z7321 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1167,(R Z4990 u76 76),Z1167,Z1167⟩,⟨(R Z2052 u48 48),(R Z5807 u48 48),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u42 Z2981 42),Z6877,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u1 Z414 1),Z4336,(R Z7584 u94 94),(R u1 Z414 1)⟩,⟨Z1366,Z5121,Z1366,Z1366⟩,⟨Z2251,Z6119,Z2251,Z2251⟩,⟨(R u63 Z3237 63),(R Z6988 u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z669,Z4674,(R Z7726 u94 94),Z669⟩,⟨Z1712,(R (R Z5273 u48 48) u84 84),Z1712,Z1712⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6583,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3460,Z7108,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,Z7232,(R u1 Z38 1)⟩,⟨Z941,(R Z4892 u124 124),Z941,Z941⟩,⟨Z1935,Z5616,Z1935,Z1935⟩,⟨(R u22 Z2773 22),Z6774,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4074 u76 76),Z7356,(R u65 Z239 65)⟩,⟨Z1262,(R Z5026 u76 76),Z1262,Z1262⟩,⟨(R u42 Z2138 42),(R Z5834 u48 48),(R u42 Z2138 42),(R u42 Z2138 42)⟩,⟨(R u127 Z3062 127),(R Z6899 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z471,(R Z4408 u48 48),(R Z7642 u94 94),Z471⟩,⟨Z1402,(R Z5168 u48 48),Z1402,Z1402⟩,⟨Z2318,Z6211,Z2318,Z2318⟩,⟨(R u127 Z3260 127),(R Z7014 u118 118),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z708,(R Z4718 u48 48),(R Z7749 u104 104),Z708⟩,⟨Z1789,(R Z5298 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2525 113),(R Z6635 u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3528,(R Z7127 u94 94),Z3528,Z3528⟩⟩⟩,⟨⟨⟨Z87,Z3830,(R Z7250 u104 104),Z87⟩,⟨(R u22 Z1031 22),(R (R Z4917 u48 48) u76 76),(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5702 u48 48),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2852 127),Z6825,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z295,Z4132,(R Z7412 u94 94),Z295⟩,⟨Z1295,(R (R Z5049 u76 76) u124 124),Z1295,Z1295⟩,⟨(R u42 Z2154 42),(R (R Z5869 u48 48) u124 124),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3153 127),Z6920,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4498 u48 48),(R (R Z7671 u104 104) u118 118),(R u15 Z531 15)⟩,⟨Z1492,(R Z5213 u84 84),Z1492,Z1492⟩,⟨Z2347,(R Z6343 u118 118),Z2347,Z2347⟩,⟨Z3325,Z7041,Z3325,Z3325⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4749 u76 76) u124 124),(R Z7781 u104 104),(R u15 Z734 15)⟩,⟨Z1822,(R Z5429 u124 124),Z1822,Z1822⟩,⟨(R u49 Z2547 49),(R Z6684 u118 118),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3593,(R Z7150 u118 118),Z3593,Z3593⟩⟩⟩,⟨⟨⟨Z141,Z3875,(R Z7274 u104 104),Z141⟩,⟨(R u22 Z1086 22),(R Z4957 u76 76),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R Z2024 u104 104),Z5778,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),Z6844,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z344 79),Z4186,(R Z7459 u118 118),(R u79 Z344 79)⟩,⟨Z1318,(R Z5068 u84 84),Z1318,Z1318⟩,⟨Z2224,Z6031,Z2224,Z2224⟩,⟨Z3200,Z6961,Z3200,Z3200⟩⟩,⟨⟨Z589,Z4602,(R (R Z7698 u94 94) u104 104),Z589⟩,⟨(R u22 Z1520 22),(R Z5234 u84 84),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨Z2382,(R Z6531 u94 94),Z2382,Z2382⟩,⟨Z3405,Z7063,Z3405,Z3405⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4780 u48 48) u84 84),(R Z7818 u104 104),(R u15 Z760 15)⟩,⟨(R u116 Z1860 116),Z5550,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u116 (R u113 Z2622 113) 116),Z6726,(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3651,(R Z7172 u118 118),Z3651,Z3651⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3708,Z7215,(R u65 Z25 65)⟩,⟨Z888,Z4863,Z888,Z888⟩,⟨Z1923,Z5578,Z1923,Z1923⟩,⟨(R u49 Z2707 49),(R Z6753 u94 94),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z207 1),Z4002,Z7338,(R u1 Z207 1)⟩,⟨(R u96 (R u88 Z1217 88) 96),(R Z5001 u76 76),(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u42 Z2084 42),(R (R Z5812 u48 48) u124 124),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3009,Z6885,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z434 65),(R Z4362 u124 124),Z7596,(R u65 Z434 65)⟩,⟨Z1375,Z5148,Z1375,Z1375⟩,⟨(R u42 Z2258 42),Z6135,(R u42 Z2258 42),(R u42 Z2258 42)⟩,⟨(R u63 Z3242 63),Z6993,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z689,(R Z4688 u124 124),Z7733,Z689⟩,⟨Z1735,(R Z5277 u84 84),Z1735,Z1735⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6599,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3467,Z7112,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,Z7237,(R u1 Z44 1)⟩,⟨(R Z966 u84 84),(R Z4898 u48 48),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1939,Z5642,Z1939,Z1939⟩,⟨(R u63 Z2811 63),Z6781,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z262,(R Z4092 u76 76),(R Z7363 u104 104),Z262⟩,⟨Z1273,(R Z5031 u76 76),Z1273,Z1273⟩,⟨(R u42 Z2142 42),(R Z5853 u48 48),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R Z3092 u52 52),Z6905,(R Z3092 u52 52),(R Z3092 u52 52)⟩⟩,⟨⟨Z480,Z4436,Z7647,Z480⟩,⟨Z1409,Z5180,Z1409,Z1409⟩,⟨Z2328,Z6220,Z2328,Z2328⟩,⟨(R u63 Z3269 63),(R Z7018 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R Z718 u94 94),(R Z4730 u124 124),Z7754,(R Z718 u94 94)⟩,⟨Z1798,(R Z5302 u84 84),Z1798,Z1798⟩,⟨(R u113 Z2529 113),(R Z6649 u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3543,Z7131,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3854,(R Z7255 u118 118),(R u1 Z101 1)⟩,⟨Z1064,(R (R Z4923 u76 76) u84 84),Z1064,Z1064⟩,⟨(R Z1975 u118 118),(R Z5707 u124 124),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨Z2873,(R Z6830 u94 94),Z2873,Z2873⟩⟩,⟨⟨(R Z299 u86 86),Z4140,Z7425,(R Z299 u86 86)⟩,⟨Z1299,(R (R Z5053 u48 48) u76 76),Z1299,Z1299⟩,⟨(R u42 Z2158 42),Z5959,(R u42 Z2158 42),(R u42 Z2158 42)⟩,⟨(R u127 Z3164 127),Z6931,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4512,Z7681,(R u79 Z556 79)⟩,⟨(R (R Z1496 u94 94) u95 95),(R (R Z5220 u84 84) u124 124),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R u42 Z2355 42),(R Z6443 u118 118),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨Z3352,Z7045,Z3352,Z3352⟩⟩,⟨⟨(R u15 Z739 15),Z4758,(R Z7796 u118 118),(R u15 Z739 15)⟩,⟨Z1829,(R Z5484 u48 48),Z1829,Z1829⟩,⟨(R u49 Z2551 49),Z6699,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3620,(R Z7154 u104 104),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z159,Z3879,Z7279,Z159⟩,⟨(R u22 Z1096 22),(R Z4970 u76 76),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z2029,(R Z5783 u48 48),Z2029,Z2029⟩,⟨(R u113 Z2947 113),Z6851,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z366,(R Z4200 u84 84),(R Z7477 u118 118),Z366⟩,⟨Z1328,(R Z5072 u84 84),Z1328,Z1328⟩,⟨Z2231,Z6064,Z2231,Z2231⟩,⟨Z3209,Z6972,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z621 15),Z4612,(R (R Z7705 u94 94) u104 104),(R u15 Z621 15)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R (R Z5243 u48 48) u84 84),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨Z2389,Z6539,Z2389,Z2389⟩,⟨Z3432,(R Z7071 u94 94),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z788 79),(R Z4809 u48 48),(R (R Z7825 u104 104) u118 118),(R u79 Z788 79)⟩,⟨Z1873,(R Z5555 u48 48),Z1873,Z1873⟩,⟨(R u113 Z2633 113),Z6733,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3670,Z7179,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,Z7222,(R u65 Z29 65)⟩,⟨(R Z914 u84 84),Z4868,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1927,(R (R Z5582 u48 48) u124 124),Z1927,Z1927⟩,⟨(R u113 Z2743 113),Z6759,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4044 u124 124),(R Z7343 u94 94),(R u65 Z221 65)⟩,⟨Z1235,(R Z5016 u76 76),Z1235,Z1235⟩,⟨Z2125,(R Z5824 u48 48),Z2125,Z2125⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z6890 u94 94),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z446 65),Z4372,Z7626,(R u65 Z446 65)⟩,⟨(R Z1389 u95 95),Z5156,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R (R Z2290 u76 76) u106 106),Z6151,(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3249 127),Z6997,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z693,(R Z4696 u48 48),Z7737,Z693⟩,⟨(R Z1760 u106 106),(R Z5282 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2502 u104 104),Z6608,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3496,(R Z7118 u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3792,(R (R Z7241 u94 94) u104 104),(R u65 Z64 65)⟩,⟨Z973,Z4902,Z973,Z973⟩,⟨Z1943,(R Z5652 u124 124),Z1943,Z1943⟩,⟨(R u63 Z2826 63),Z6788,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z275,(R (R Z4106 u48 48) u76 76),(R Z7378 u104 104),Z275⟩,⟨Z1286,(R Z5035 u76 76),Z1286,Z1286⟩,⟨(R u42 Z2146 42),(R Z5857 u48 48),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R Z3096 u52 52),Z6909,(R Z3096 u52 52),(R Z3096 u52 52)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4454 u48 48),Z7655,(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z5185 u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2338,(R Z6267 u104 104),Z2338,Z2338⟩,⟨(R u127 Z3298 127),(R Z7025 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R Z722 u94 94),(R Z4739 u76 76),Z7759,(R Z722 u94 94)⟩,⟨Z1809,(R Z5306 u84 84),Z1809,Z1809⟩,⟨(R u113 Z2533 113),Z6660,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3560,Z7136,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3861,(R Z7263 u118 118),(R u65 Z117 65)⟩,⟨(R Z1072 u86 86),(R (R Z4929 u76 76) u84 84),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z1980,Z5762,Z1980,Z1980⟩,⟨(R Z2883 u24 24),(R Z6835 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u15 Z320 15),Z4156,(R (R Z7437 u94 94) u104 104),(R u15 Z320 15)⟩,⟨Z1303,(R Z5058 u84 84),Z1303,Z1303⟩,⟨Z2191,Z5995,Z2191,Z2191⟩,⟨Z3177,Z6937,Z3177,Z3177⟩⟩,⟨⟨Z576,(R Z4574 u48 48),(R Z7688 u94 94),Z576⟩,⟨Z1506,(R Z5225 u84 84),Z1506,Z1506⟩,⟨(R u42 Z2365 42),(R (R Z6507 u94 94) u104 104),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨Z3380,Z7049,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z744 79),Z4765,(R Z7802 u104 104),(R u79 Z744 79)⟩,⟨Z1846,(R Z5505 u48 48),Z1846,Z1846⟩,⟨(R u113 Z2575 113),Z6713,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3637,Z7159,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z164,Z3883,(R Z7285 u118 118),Z164⟩,⟨(R Z1151 u24 24),(R (R Z4975 u48 48) u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2036,Z5791,Z2036,Z2036⟩,⟨(R u113 Z2956 113),Z6862,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z378 u24 24),(R Z4236 u84 84),(R Z7484 u118 118),(R Z378 u24 24)⟩,⟨(R Z1335 u94 94),Z5106,(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2238,Z6079,Z2238,Z2238⟩,⟨(R Z3226 u94 94),Z6977,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z646 79),Z4620,(R (R Z7713 u94 94) u104 104),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5249 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2396 u106 106),Z6555,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3437,(R Z7096 u94 94),Z3437,Z3437⟩⟩,⟨⟨Z811,Z4818,(R (R Z7832 u104 104) u118 118),Z811⟩,⟨Z1899,Z5560,Z1899,Z1899⟩,⟨(R u116 Z2679 116),Z6739,(R u116 Z2679 116),(R u116 Z2679 116)⟩,⟨Z3680,(R Z7186 u118 118),Z3680,Z3680⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3690,Z7193,(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4824 u124 124),Z7839,(R u113 (R u65 Z853 65) 113)⟩,⟨Z1911,Z5565,Z1911,Z1911⟩,⟨(R (R u116 (R Z2697 u84 84) 116) u124 124),Z6744,(R (R u116 (R Z2697 u84 84) 116) u124 124),(R (R u116 (R Z2697 u84 84) 116) u124 124)⟩⟩,⟨⟨(R Z189 u76 76),(R Z3959 u48 48),(R Z7296 u94 94),(R Z189 u76 76)⟩,⟨(R u88 Z1159 88),(R Z4982 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2046,(R Z5803 u48 48),Z2046,Z2046⟩,⟨(R u42 Z2977 42),Z6870,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u88 Z393 88),Z4316,(R Z7578 u94 94),(R u88 Z393 88)⟩,⟨(R Z1340 u94 94),Z5112,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u42 Z2245 42),Z6099,(R u42 Z2245 42),(R u42 Z2245 42)⟩,⟨(R u63 Z3233 63),(R (R Z6985 u94 94) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4642 u124 124),(R Z7722 u94 94),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5268 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2401,(R Z6575 u104 104),Z2401,Z2401⟩,⟨Z3455,(R Z7105 u118 118),Z3455,Z3455⟩⟩⟩,⟨⟨⟨Z35,Z3737,Z7229,Z35⟩,⟨Z926,Z4889,Z926,Z926⟩,⟨Z1932,(R Z5594 u48 48),Z1932,Z1932⟩,⟨Z2767,Z6766,Z2767,Z2767⟩⟩,⟨⟨(R u65 Z233 65),(R Z4062 u76 76),(R Z7352 u94 94),(R u65 Z233 65)⟩,⟨Z1257,(R Z5023 u76 76),Z1257,Z1257⟩,⟨(R Z2134 u106 106),Z5831,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),Z6895,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z455,Z4402,(R Z7638 u94 94),Z455⟩,⟨Z1396,(R Z5163 u124 124),Z1396,Z1396⟩,⟨Z2295,Z6195,Z2295,Z2295⟩,⟨(R u127 Z3255 127),(R Z7009 u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z702,(R Z4712 u48 48),Z7744,Z702⟩,⟨Z1786,(R Z5289 u84 84),Z1786,Z1786⟩,⟨(R u49 Z2514 49),Z6627,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3508,(R Z7123 u94 94),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3827,(R Z7247 u94 94),(R u65 Z69 65)⟩,⟨(R (R Z996 u24 24) u52 52),(R Z4912 u76 76),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z1957,(R Z5685 u124 124),Z1957,Z1957⟩,⟨(R u127 Z2847 127),Z6819,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z288,(R Z4122 u84 84),Z7391,Z288⟩,⟨Z1292,(R Z5046 u76 76),Z1292,Z1292⟩,⟨(R u42 Z2151 42),(R (R Z5864 u48 48) u124 124),(R u42 Z2151 42),(R u42 Z2151 42)⟩,⟨(R u63 Z3140 63),(R Z6915 u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,Z4484,(R Z7667 u104 104),Z512⟩,⟨Z1471,Z5191,Z1471,Z1471⟩,⟨Z2343,Z6315,Z2343,Z2343⟩,⟨Z3320,(R Z7036 u118 118),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z730 15),(R Z4746 u76 76),(R Z7768 u118 118),(R u15 Z730 15)⟩,⟨Z1818,(R Z5311 u84 84),Z1818,Z1818⟩,⟨(R u113 Z2540 113),Z6672,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3579,(R Z7145 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3868,(R Z7270 u118 118),(R u65 Z129 65)⟩,⟨(R u22 Z1083 22),(R (R (R Z4935 u76 76) u84 84) u124 124),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2016,Z5774,Z2016,Z2016⟩,⟨Z2912,(R Z6841 u104 104),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z340 79),(R Z4176 u48 48),Z7444,(R u79 Z340 79)⟩,⟨Z1308,(R Z5064 u84 84),Z1308,Z1308⟩,⟨Z2218,Z6015,Z2218,Z2218⟩,⟨Z3197,(R Z6944 u118 118),Z3197,Z3197⟩⟩,⟨⟨Z586,Z4588,(R Z7693 u94 94),Z586⟩,⟨(R u22 Z1517 22),(R (R Z5231 u48 48) u84 84),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨Z2376,(R Z6516 u94 94),Z2376,Z2376⟩,⟨Z3397,Z7058,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z751 79),(R Z4772 u84 84),(R Z7813 u118 118),(R u79 Z751 79)⟩,⟨(R u116 Z1854 116),Z5543,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u49 Z2610 49),(R Z6720 u94 94),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3645,Z7166,Z3645,Z3645⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3703,Z7198,(R u65 Z22 65)⟩,⟨(R u22 Z875 22),(R Z4836 u124 124),(R Z7851 u118 118),(R u22 Z875 22)⟩,⟨Z1919,(R Z5575 u124 124),Z1919,Z1919⟩,⟨(R u49 Z2701 49),Z6749,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3990,(R Z7332 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1171,(R Z4993 u76 76),Z1171,Z1171⟩,⟨Z2053,(R Z5809 u124 124),Z2053,Z2053⟩,⟨(R u42 Z2984 42),Z6880,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4354 u48 48),(R (R Z7586 u94 94) u118 118),(R u1 Z415 1)⟩,⟨Z1369,Z5129,Z1369,Z1369⟩,⟨Z2252,Z6123,Z2252,Z2252⟩,⟨(R u63 Z3238 63),(R (R Z6990 u94 94) u118 118),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z671,Z4676,(R (R Z7728 u94 94) u118 118),Z671⟩,⟨(R u42 Z1723 42),(R Z5274 u84 84),(R u42 Z1723 42),(R u42 Z1723 42)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6584,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3462,Z7109,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,Z7233,(R u1 Z39 1)⟩,⟨Z962,Z4893,Z962,Z962⟩,⟨Z1936,(R Z5621 u48 48),Z1936,Z1936⟩,⟨Z2774,Z6775,Z2774,Z2774⟩⟩,⟨⟨Z244,(R Z4076 u76 76),Z7357,Z244⟩,⟨Z1265,(R (R Z5027 u76 76) u124 124),Z1265,Z1265⟩,⟨(R u42 Z2139 42),(R Z5835 u124 124),(R u42 Z2139 42),(R u42 Z2139 42)⟩,⟨(R u127 Z3063 127),Z6900,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u42 Z472 42),(R Z4414 u124 124),Z7644,(R u42 Z472 42)⟩,⟨Z1403,(R Z5170 u124 124),Z1403,Z1403⟩,⟨Z2319,Z6215,Z2319,Z2319⟩,⟨(R u127 (R Z3263 u95 95) 127),Z7015,(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨Z710,(R Z4720 u48 48),(R Z7750 u104 104),Z710⟩,⟨Z1791,(R (R Z5299 u48 48) u84 84),Z1791,Z1791⟩,⟨(R u113 Z2526 113),(R Z6639 u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3536,Z7128,Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z88,Z3831,Z7251,Z88⟩,⟨(R u22 Z1032 22),(R Z4918 u76 76),(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z1972 u104 104),(R (R Z5703 u48 48) u124 124),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2855,(R Z6827 u118 118),Z2855,Z2855⟩⟩,⟨⟨(R Z296 u86 86),Z4134,(R Z7421 u118 118),(R Z296 u86 86)⟩,⟨Z1296,(R Z5050 u76 76),Z1296,Z1296⟩,⟨(R u42 Z2155 42),(R Z5870 u48 48),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u127 Z3154 127),(R Z6921 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4500 u48 48),(R Z7672 u104 104),(R u79 Z550 79)⟩,⟨Z1493,(R Z5214 u84 84),Z1493,Z1493⟩,⟨Z2348,Z6347,Z2348,Z2348⟩,⟨Z3327,(R Z7042 u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u15 Z735 15),(R Z4750 u76 76),Z7786,(R u15 Z735 15)⟩,⟨Z1823,(R Z5471 u124 124),Z1823,Z1823⟩,⟨(R u49 Z2548 49),Z6687,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3594,Z7151,Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z146,Z3876,(R (R Z7276 u104 104) u118 118),Z146⟩,⟨(R u22 Z1093 22),(R (R Z4962 u48 48) u76 76),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2025 u104 104),(R Z5779 u48 48),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6846 u118 118),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z346 79),Z4188,(R Z7466 u118 118),(R u79 Z346 79)⟩,⟨Z1322,(R (R Z5069 u48 48) u84 84),Z1322,Z1322⟩,⟨Z2225,Z6035,Z2225,Z2225⟩,⟨Z3201,(R Z6969 u118 118),Z3201,Z3201⟩⟩,⟨⟨Z590,Z4604,(R Z7700 u94 94),Z590⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5237 u84 84),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2383,(R Z6532 u94 94),Z2383,Z2383⟩,⟨Z3408,(R Z7066 u118 118),Z3408,Z3408⟩⟩,⟨⟨(R u15 Z763 15),(R Z4781 u84 84),(R (R Z7821 u104 104) u118 118),(R u15 Z763 15)⟩,⟨(R u116 Z1864 116),Z5551,(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z6729 u118 118),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3661,Z7173,Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R Z7216 u94 94),(R u65 Z26 65)⟩,⟨(R (R Z911 u84 84) u86 86),(R Z4864 u48 48),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1924,(R Z5579 u124 124),Z1924,Z1924⟩,⟨(R u49 Z2719 49),Z6754,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z212 1),Z4016,Z7339,(R u1 Z212 1)⟩,⟨(R u88 Z1218 88),(R Z5012 u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2109,(R Z5813 u48 48),Z2109,Z2109⟩,⟨(R (R Z3012 u106 106) u124 124),Z6886,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4364 u124 124),(R Z7617 u104 104),(R u65 Z437 65)⟩,⟨Z1376,Z5149,Z1376,Z1376⟩,⟨Z2262,Z6139,Z2262,Z2262⟩,⟨(R u63 Z3244 63),(R Z6994 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z690,Z4690,(R Z7734 u104 104),Z690⟩,⟨Z1750,(R Z5279 u84 84),Z1750,Z1750⟩,⟨Z2492,(R Z6603 u104 104),Z2492,Z2492⟩,⟨Z3488,Z7114,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R Z7238 u94 94),(R u1 Z45 1)⟩,⟨(R Z967 u84 84),(R (R Z4899 u48 48) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1940,(R Z5643 u48 48),Z1940,Z1940⟩,⟨(R u63 Z2814 63),(R Z6782 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u22 Z263 22),(R Z4098 u76 76),(R Z7370 u104 104),(R u22 Z263 22)⟩,⟨Z1282,(R (R Z5032 u48 48) u76 76),Z1282,Z1282⟩,⟨(R u42 Z2143 42),Z5854,(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R Z3093 u52 52),(R Z6906 u94 94),(R Z3093 u52 52),(R Z3093 u52 52)⟩⟩,⟨⟨Z491,Z4440,Z7648,Z491⟩,⟨Z1410,(R Z5181 u124 124),Z1410,Z1410⟩,⟨Z2329,(R Z6227 u118 118),Z2329,Z2329⟩,⟨(R u127 Z3292 127),(R (R Z7020 u104 104) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z719,(R Z4732 u124 124),Z7755,Z719⟩,⟨Z1799,(R (R Z5303 u48 48) u84 84),Z1799,Z1799⟩,⟨(R u113 Z2530 113),(R Z6651 u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3553,Z7132,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3858,Z7256,(R u1 Z104 1)⟩,⟨Z1069,(R (R Z4924 u76 76) u84 84),Z1069,Z1069⟩,⟨(R (R Z1976 u104 104) u118 118),Z5756,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R Z2880 u52 52),(R (R Z6832 u94 94) u104 104),(R Z2880 u52 52),(R Z2880 u52 52)⟩⟩,⟨⟨Z300,Z4142,Z7430,Z300⟩,⟨Z1300,(R (R Z5054 u76 76) u124 124),Z1300,Z1300⟩,⟨(R u42 Z2159 42),Z5963,(R u42 Z2159 42),(R u42 Z2159 42)⟩,⟨(R u127 Z3165 127),Z6934,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4556,(R Z7683 u118 118),(R u79 Z557 79)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z5221 u84 84),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2356,(R Z6495 u94 94),Z2356,Z2356⟩,⟨Z3357,(R Z7046 u104 104),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z741 15),Z4759,(R Z7797 u104 104),(R u15 Z741 15)⟩,⟨Z1831,(R Z5486 u124 124),Z1831,Z1831⟩,⟨(R u116 (R u113 Z2569 113) 116),Z6700,(R u116 (R u113 Z2569 113) 116),(R u116 (R u113 Z2569 113) 116)⟩,⟨Z3632,(R (R Z7156 u104 104) u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z160,Z3880,(R Z7281 u118 118),Z160⟩,⟨(R (R u22 Z1099 22) u24 24),(R Z4971 u76 76),(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨Z2031,(R (R Z5784 u48 48) u124 124),Z2031,Z2031⟩,⟨(R u113 Z2952 113),Z6855,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4206 u84 84),Z7478,(R Z374 u24 24)⟩,⟨Z1329,Z5093,Z1329,Z1329⟩,⟨Z2235,Z6067,Z2235,Z2235⟩,⟨Z3215,Z6973,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z622 15),(R Z4614 u124 124),(R Z7708 u94 94),(R u15 Z622 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5244 u84 84),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨Z2390,(R Z6543 u104 104),Z2390,Z2390⟩,⟨Z3433,(R Z7075 u104 104),Z3433,Z3433⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),(R Z4811 u124 124),(R Z7826 u104 104),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1892,Z5556,Z1892,Z1892⟩,⟨(R u113 Z2634 113),Z6736,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3672,(R Z7181 u104 104),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,Z7223,(R u65 Z30 65)⟩,⟨(R Z915 u86 86),(R Z4872 u48 48),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1928,(R Z5583 u48 48),Z1928,Z1928⟩,⟨(R u113 Z2744 113),Z6760,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z225 65),Z4046,(R (R Z7346 u94 94) u104 104),(R u65 Z225 65)⟩,⟨Z1236,(R (R Z5017 u48 48) u76 76),Z1236,Z1236⟩,⟨Z2128,(R Z5826 u124 124),Z2128,Z2128⟩,⟨(R (R Z3017 u106 106) u124 124),Z6891,(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z447 65),Z4374,Z7629,(R u65 Z447 65)⟩,⟨(R Z1390 u95 95),Z5159,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),Z6155,(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3250 127),(R Z6999 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z694,(R Z4704 u124 124),(R Z7739 u118 118),Z694⟩,⟨Z1761,(R (R Z5283 u84 84) u124 124),Z1761,Z1761⟩,⟨Z2503,Z6611,Z2503,Z2503⟩,⟨Z3498,(R Z7119 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3810,(R Z7242 u94 94),(R u65 Z65 65)⟩,⟨Z978,(R Z4903 u124 124),Z978,Z978⟩,⟨Z1944,(R Z5668 u48 48),Z1944,Z1944⟩,⟨(R u127 Z2834 127),(R Z6791 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z277,(R (R Z4108 u48 48) u76 76),(R (R Z7381 u104 104) u118 118),Z277⟩,⟨Z1287,(R Z5042 u76 76),Z1287,Z1287⟩,⟨(R u42 Z2147 42),(R (R Z5858 u48 48) u124 124),(R u42 Z2147 42),(R u42 Z2147 42)⟩,⟨(R Z3097 u52 52),(R Z6910 u104 104),(R Z3097 u52 52),(R Z3097 u52 52)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4456 u48 48),(R Z7658 u118 118),(R (R Z508 u76 76) u106 106)⟩,⟨Z1447,(R Z5187 u48 48),Z1447,Z1447⟩,⟨Z2339,Z6275,Z2339,Z2339⟩,⟨(R u127 (R u96 Z3299 96) 127),Z7026,(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩,⟨⟨(R Z723 u94 94),(R Z4741 u76 76),(R Z7761 u118 118),(R Z723 u94 94)⟩,⟨Z1812,(R (R Z5307 u48 48) u84 84),Z1812,Z1812⟩,⟨(R u113 Z2534 113),(R Z6667 u118 118),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3561,(R Z7138 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3862,Z7264,(R u65 Z118 65)⟩,⟨(R Z1074 u86 86),(R (R Z4931 u76 76) u84 84),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z1989,Z5763,Z1989,Z1989⟩,⟨(R (R Z2884 u24 24) u52 52),(R (R Z6837 u94 94) u118 118),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u79 Z328 79),Z4160,(R Z7439 u94 94),(R u79 Z328 79)⟩,⟨Z1304,(R Z5059 u84 84),Z1304,Z1304⟩,⟨Z2211,Z5999,Z2211,Z2211⟩,⟨Z3184,(R Z6939 u104 104),Z3184,Z3184⟩⟩,⟨⟨Z579,(R Z4576 u48 48),(R Z7689 u94 94),Z579⟩,⟨Z1507,(R Z5226 u84 84),Z1507,Z1507⟩,⟨(R u42 Z2366 42),(R (R Z6508 u94 94) u104 104),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨Z3392,(R Z7051 u118 118),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z746 79),(R Z4766 u124 124),Z7804,(R u79 Z746 79)⟩,⟨(R u116 Z1847 116),(R Z5517 u48 48),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u113 Z2576 113),Z6714,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3639,(R Z7161 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨Z165,Z3884,Z7286,Z165⟩,⟨(R Z1153 u24 24),(R Z4976 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2037,(R Z5792 u48 48),Z2037,Z2037⟩,⟨(R u113 Z2958 113),(R Z6863 u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z379 u24 24),(R (R Z4238 u48 48) u84 84),Z7485,(R Z379 u24 24)⟩,⟨(R Z1336 u94 94),Z5107,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2240,Z6083,Z2240,Z2240⟩,⟨(R (R Z3227 u94 94) u118 118),Z6978,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z647 79),Z4628,(R (R Z7714 u94 94) u104 104),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5250 u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2397 u106 106),Z6556,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3439,Z7097,Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4820,Z7833,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1900,Z5561,Z1900,Z1900⟩,⟨(R u116 Z2685 116),Z6740,(R u116 Z2685 116),(R u116 Z2685 116)⟩,⟨Z3682,Z7187,Z3682,Z3682⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36418 ok36418)
