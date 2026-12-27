import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1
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
private def s35073 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162419) (lf 8560136018197622521894) (lf 57349)) (node (lf 8486322024707295297670) (lf 16107724912) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8634058124478226456770) (lf 1135043453861691432) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 8255283307) (lf 16376389748) (lf 8255283307) (lf 8255283307))) (node (node (lf 11476770955) (lf 3440993) (lf 9003002003250161090620) (lf 11476770955)) (node (lf 8929043885775664726162) (lf 864770297587630096) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 50033483997203) (lf 9298086854736732602422) (lf 50033483997203) (lf 50033483997203)) (node (lf 112434528969722038816768052) (lf 8117414143935113560072) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 46732801187861) (lf 981874338628845584) (lf 46732801187861) (lf 46732801187861)) (node (lf 136902151184565) (lf 1116978477548240924) (lf 136902151184565) (lf 136902151184565)) (node (lf 16711885015) (lf 786516) (lf 16711885015) (lf 16711885015)) (node (lf 8389615731) (lf 1044936275599491092) (lf 8389615731) (lf 8389615731))) (node (node (lf 121506840682637) (lf 98966985932852) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581121) (lf 9298140883638609985564) (lf 1581121) (lf 1581121)) (node (lf 876645) (lf 12818939916) (lf 876645) (lf 876645)) (node (lf 8658067569) (lf 103366441533496) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597575) (lf 3408193) (lf 8117459203021131530290) (lf 1597575)) (node (lf 15772016811) (lf 113255335444515) (lf 15772016811) (lf 15772016811)) (node (lf 6241755205) (lf 6863008549512073887796) (lf 6241755205) (lf 6241755205)) (node (lf 13429788193594314358860) (lf 1099000917913403462) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 9731940491) (lf 3309933) (lf 990899677409542212) (lf 9731940491)) (node (lf 11363716799950966136852) (lf 102264245534736) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327403610195) (lf 131953878499386) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147479) (lf 120955675049996) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429642899) (lf 927848736091652124) (lf 14429642899) (lf 14429642899)) (node (lf 138001260044443) (lf 819740899725983772) (lf 138001260044443) (lf 138001260044443)) (node (lf 138003407790235) (lf 138554572243056) (lf 138003407790235) (lf 138003407790235)) (node (lf 68727732084845) (lf 990907372917112852) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 86441664369572614215221262) (lf 100066497560630) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 1135006070465789992) (lf 614467) (lf 614467)) (node (lf 1990891) (lf 107758515421204) (lf 1990891) (lf 1990891)) (node (lf 3162371) (lf 127555966140476) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3293511) (lf 882806689282687032) (lf 13221601413)) (node (lf 16040452267) (lf 138551552344148) (lf 16040452267) (lf 16040452267)) (node (lf 112713499443340) (lf 113261777895476) (lf 112713499443340) (lf 112713499443340)) (node (lf 1974385) (lf 1044956066809110620) (lf 1974385) (lf 1974385))) (node (node (lf 5301985295) (lf 3375485) (lf 990910672525819992) (lf 5301985295)) (node (lf 93696104730989123407855654) (lf 138548129792016) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 64327672045589) (lf 131954281152576) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528306077753) (lf 9002893890470824935436) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 118759605141640) (lf 102265520603176) (lf 118759605141640) (lf 118759605141640)) (node (lf 68723570810909) (lf 8855301932278463594524) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718605853) (lf 9298276018015710412876) (lf 68725718605853) (lf 68725718605853)) (node (lf 139104664395965) (lf 107763280150566) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1318945) (lf 102265520914490) (lf 1318945) (lf 1318945)) (node (lf 112163408068740) (lf 1116994970222805032) (lf 112163408068740) (lf 112163408068740)) (node (lf 134155989721284) (lf 14966734898) (lf 134155989721284) (lf 134155989721284)) (node (lf 3326217) (lf 13288439878) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7305658333200028598407) (lf 3342675) (lf 7453367414664683094076) (lf 7305658333200028598407)) (node (lf 131954281660560) (lf 1117024662070427760) (lf 131954281660560) (lf 131954281660560)) (node (lf 6510207053) (lf 1135006070466150452) (lf 6510207053) (lf 6510207053)) (node (lf 16577880275) (lf 97865662087176) (lf 16577880275) (lf 16577880275))) (node (node (lf 9731940489) (lf 878287698908119056) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558581) (lf 1134986279256752144) (lf 35737953558581) (lf 35737953558581)) (node (lf 135804116164807) (lf 13690896460) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956283609) (lf 13288128532) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 8043618171440365453450) (lf 11678277678) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980123837) (lf 7896134290838605381660) (lf 16980123837) (lf 16980123837)) (node (lf 139103053652125) (lf 1080981565830070358) (lf 139103053652125) (lf 139103053652125)) (node (lf 2105591) (lf 118758665027626) (lf 2105591) (lf 2105591))) (node (node (lf 417827) (lf 1080971125838446656) (lf 417827) (lf 417827)) (node (lf 1035945575395639430) (lf 16107044904) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66527500754985) (lf 14093639762) (lf 66527500754985) (lf 66527500754985)) (node (lf 3490077) (lf 127558113624156) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 90119) (lf 3424565) (lf 9002956955159259398182) (lf 90119)) (node (lf 57728185999369) (lf 16913031292) (lf 57728185999369) (lf 57728185999369)) (node (lf 8634058124478159274122) (lf 100067235512366) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943819) (lf 945860937456959544) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3195235) (lf 909834884116725828) (lf 11476885643)) (node (lf 33538930286643) (lf 79171279978512) (lf 33538930286643) (lf 33538930286643)) (node (lf 102158438020455122562727954) (lf 1135007169977778230) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104664576181) (lf 9002956938666584981512) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10182981059645083369476) (lf 1134996725959720976) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1531963) (lf 783712102706954268) (lf 1531963) (lf 1531963)) (node (lf 104576584825608357357961290) (lf 14362083414) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8255135803) (lf 990895278289027092) (lf 8255135803) (lf 8255135803))) (node (node (lf 990879889489084556) (lf 981891933230809140) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 11806492703664705601568) (lf 9298239962830412316700) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 843811) (lf 1004410478438940684) (lf 843811) (lf 843811)) (node (lf 8658034785) (lf 115461069619256) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1335443) (lf 3522881) (lf 7305757431078695960632) (lf 1335443)) (node (lf 1548459) (lf 113262784675918) (lf 1548459) (lf 1548459)) (node (lf 6241755149) (lf 7084387492795500675124) (lf 6241755149) (lf 6241755149)) (node (lf 7449927727) (lf 111057922941002) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731940485) (lf 3178869) (lf 9002956972751445442630) (lf 9731940485)) (node (lf 134702859493557) (lf 105562780467216) (lf 134702859493557) (lf 134702859493557)) (node (lf 51132995624981) (lf 102261024522298) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712130803) (lf 6789149493632830849036) (lf 16712130803) (lf 16712130803))) (node (node (lf 12416376969) (lf 981874339434151964) (lf 12416376969) (lf 12416376969)) (node (lf 9224227824150619963546) (lf 102265050841116) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9224371956933029609626) (lf 9150512914241415659596) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68726792364093) (lf 990910671452045332) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1564833) (lf 107214598307894) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 918834384642424872) (lf 1663171) (lf 1663171)) (node (lf 1990819) (lf 122609640030228) (lf 1990819) (lf 1990819)) (node (lf 3227907) (lf 111063828348996) (lf 3227907) (lf 3227907)))) (node (node (node (lf 4764852231) (lf 3244363) (lf 8117513249515194957880) (lf 4764852231)) (node (lf 96218744414351) (lf 1080981571400237142) (lf 96218744414351) (lf 96218744414351)) (node (lf 1695823) (lf 12080382004) (lf 1695823) (lf 1695823)) (node (lf 8657969261) (lf 76974940848136) (lf 8657969261) (lf 8657969261))) (node (node (lf 13892722831) (lf 3506557) (lf 9003056064037875679324) (lf 13892722831)) (node (lf 101717107957911) (lf 8855355968876922372112) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 9150503900445091135552) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445950943288) (lf 909804097791148044) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959660571) (lf 1335336) (lf 3959660571) (lf 3959660571)) (node (lf 106115557187741) (lf 113260167282716) (lf 106115557187741) (lf 106115557187741)) (node (lf 68725987057741) (lf 1080977167783460942) (lf 68725987057741) (lf 68725987057741)) (node (lf 1139548161054572732) (lf 118758396592166) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 4362346513) (lf 1135014320964337722) (lf 4362346513) (lf 4362346513)) (node (lf 1630279) (lf 927847081589604392) (lf 1630279) (lf 1630279)) (node (lf 6912794663) (lf 12819333180) (lf 6912794663) (lf 6912794663)) (node (lf 3260685) (lf 127556905664586) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1188959098322862084) (lf 3490135) (lf 8560172059089269456956) (lf 1188959098322862084)) (node (lf 92487031301390908245950482) (lf 702640709391581200) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 6510206993) (lf 7527136373262611120182) (lf 6510206993) (lf 6510206993)) (node (lf 16309182643) (lf 108860778528776) (lf 16309182643) (lf 16309182643))) (node (node (lf 1204243) (lf 837759150552727568) (lf 1204243) (lf 1204243)) (node (lf 66524816023607) (lf 1116971880478933008) (lf 66524816023607) (lf 66524816023607)) (node (lf 9076798002144061571222) (lf 131955086458956) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 136905641107641) (lf 14764703764) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 33537050976269) (lf 981891932828155950) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905971869) (lf 9298086840443081441308) (lf 139100905971869) (lf 139100905971869)) (node (lf 1135028616763637916) (lf 1117024657037197408) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 2056439) (lf 134151828045866) (lf 2056439) (lf 2056439))) (node (node (lf 1368103) (lf 13691543628) (lf 1368103) (lf 1368103)) (node (lf 58829979639883) (lf 112156629106728) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282160193960349040680) (lf 14967046232) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3490079) (lf 134155988795496) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 8117396148228301717546) (lf 1106053)) (node (lf 10920940896786378440712) (lf 112163272949836) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 7315497035) (lf 7527136368864564609070) (lf 7315497035) (lf 7315497035)) (node (lf 15772246187) (lf 945863680263340100) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3342691) (lf 8560235113882099269700) (lf 1155085)) (node (lf 64325524299827) (lf 98965710602256) (lf 64325524299827) (lf 64325524299827)) (node (lf 133605361344659) (lf 864793389479493690) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104664461493) (lf 93467883945996) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3691175955) (lf 819744752848519196) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124558541550665754) (lf 7527082315773431414812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 121510733439179) (lf 14630518874) (lf 121510733439179) (lf 121510733439179)) (node (lf 16980598971) (lf 972885277557686292) (lf 16980598971) (lf 16980598971))) (node (node (lf 990895282853224588) (lf 1135014320561684532) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 12953559201) (lf 837768490630152232) (lf 12953559201) (lf 12953559201)) (node (lf 1925349) (lf 990868890211549196) (lf 1925349) (lf 1925349)) (node (lf 8657838145) (lf 12348915768) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 872488965) (lf 3227973) (lf 8560136028093227171896) (lf 872488965)) (node (lf 1433647) (lf 119857706909780) (lf 1433647) (lf 1433647)) (node (lf 59928551661581) (lf 9297996781644673400884) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194319) (lf 1004423677276291154) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537246853) (lf 3252619) (lf 972888577434910794) (lf 10537246853)) (node (lf 134152768102578) (lf 9298023783451228373008) (lf 134152768102578) (lf 134152768102578)) (node (lf 51133264076869) (lf 9298239979323086733370) (lf 51133264076869) (lf 51133264076869)) (node (lf 16577880279) (lf 8117396131735627300876) (lf 16577880279) (lf 16577880279))) (node (node (lf 14563942537) (lf 1080971123422527516) (lf 14563942537) (lf 14563942537)) (node (lf 35738222026781) (lf 8855274910680699322396) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555817037) (lf 1135019264605585484) (lf 53332555817037) (lf 53332555817037)) (node (lf 114852565098911132447113276) (lf 1044956066809085972) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1564827) (lf 864793393975787578) (lf 1564827) (lf 1564827)) (node (lf 46734412128261) (lf 1135007169977434152) (lf 46734412128261) (lf 46734412128261)) (node (lf 7852597349) (lf 12819152934) (lf 7852597349) (lf 7852597349)) (node (lf 3318163) (lf 127556503011396) (lf 3318163) (lf 3318163)))) (node (node (node (lf 10134560903) (lf 3178833) (lf 972878681830260792) (lf 10134560903)) (node (lf 1433745) (lf 1135026963804553306) (lf 1433745) (lf 1433745)) (node (lf 113813078204559) (lf 918833285667848244) (lf 113813078204559) (lf 113813078204559)) (node (lf 1990771) (lf 9126969352) (lf 1990771) (lf 1990771))) (node (node (lf 13892706439) (lf 3408255) (lf 13892706439) (lf 13892706439)) (node (lf 100617327796375) (lf 927820694518611984) (lf 100617327796375) (lf 100617327796375)) (node (lf 103366625961301253300994070) (lf 1135012667535818816) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 113643749955257345633878072) (lf 990868891083964428) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 10537361547) (lf 117660831105064) (lf 10537361547) (lf 10537361547)) (node (lf 139100906021045) (lf 131951865233436) (lf 139100906021045) (lf 139100906021045)) (node (lf 51132995575837) (lf 1080977167783559246) (lf 51132995575837) (lf 51132995575837)) (node (lf 1056863) (lf 134151559610406) (lf 1056863) (lf 1056863))) (node (node (lf 10805813393) (lf 13087801408) (lf 10805813393) (lf 10805813393)) (node (lf 12027736550504384708614) (lf 1116998268757737512) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638257831) (lf 13154115652) (lf 15638257831) (lf 15638257831)) (node (lf 3178773) (lf 120960372670546) (lf 3178773) (lf 3178773)))) (node (node (node (lf 9731907717) (lf 3359067) (lf 909830486070214716) (lf 9731907717)) (node (lf 133602945179827) (lf 85771570872336) (lf 133602945179827) (lf 133602945179827)) (node (lf 7583932433) (lf 112162400469046) (lf 7583932433) (lf 7583932433)) (node (lf 68727597867109) (lf 120955406614536) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 5570453523) (lf 10939924496) (lf 5570453523) (lf 5570453523)) (node (lf 66524279119913) (lf 864776894657396764) (lf 66524279119913) (lf 66524279119913)) (node (lf 53332287348821) (lf 117661569302606) (lf 53332287348821) (lf 53332287348821)) (node (lf 136904835801273) (lf 882796790993436692) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85835946946058649289785356) (lf 878301994975412276) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 532543) (lf 1080949679992766492) (lf 532543) (lf 532543)) (node (lf 778331) (lf 12818677855) (lf 778331) (lf 778331)) (node (lf 2023663) (lf 108863597101106) (lf 2023663) (lf 2023663))) (node (node (lf 88859811084653856798556166) (lf 688163) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 99740291179273090748661770) (lf 6443139112) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136905372803301) (lf 15570821224) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457321) (lf 7453250308979743342630) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1597573) (lf 3244349) (lf 9003001993354556440618) (lf 1597573)) (node (lf 58827831894059) (lf 112163273048140) (lf 58827831894059) (lf 58827831894059)) (node (lf 42336231399437) (lf 11677728814) (lf 42336231399437) (lf 42336231399437)) (node (lf 13429788193594314408036) (lf 1044942872669577284) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 9887797112474236461066) (lf 3342697) (lf 8560262135479863541828) (lf 9887797112474236461066)) (node (lf 64325255864341) (lf 9297969740255699828752) (lf 64325255864341) (lf 64325255864341)) (node (lf 1089990970752647314) (lf 112162668904506) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1117027414004498612) (lf 107761535320076) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 1237127) (lf 13087506460) (lf 1237127) (lf 1237127)) (node (lf 138001394393267) (lf 9297969746852769595420) (lf 138001394393267) (lf 138001394393267)) (node (lf 121510733373595) (lf 16107044960) (lf 121510733373595) (lf 121510733373595)) (node (lf 16846250171) (lf 1098986069003108372) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 13087719478) (lf 221207) (lf 221207)) (node (lf 9445602264933595545760) (lf 98961684070440) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1925351) (lf 1564692) (lf 1925351) (lf 1925351)) (node (lf 17249018097) (lf 111063291478076) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4630618117) (lf 3162439) (lf 7748515317645549535288) (lf 4630618117)) (node (lf 11142328850567594852366) (lf 131954482479188) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 121509793849485) (lf 864790090944610356) (lf 121509793849485) (lf 121509793849485)) (node (lf 16040911055) (lf 1004423677678944344) (lf 16040911055) (lf 16040911055))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 972892975481421906) (lf 7526974222789667537028)) (node (lf 31339772796967) (lf 119856431841296) (lf 31339772796967) (lf 31339772796967)) (node (lf 48933972254741) (lf 12885590080) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577650871) (lf 7453367388276404027404) (lf 16577650871) (lf 16577650871))) (node (node (lf 118757994446984) (lf 98966985670696) (lf 118757994446984) (lf 118757994446984)) (node (lf 68723570860061) (lf 7527136358968959959068) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605909) (lf 1080976068271931468) (lf 68725718605909) (lf 68725718605909)) (node (lf 139105067049149) (lf 93469628776486) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1826967) (lf 927843788759089210) (lf 1826967) (lf 1826967)) (node (lf 11953940565910645915652) (lf 102260219002920) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852564549) (lf 11409285162) (lf 7852564549) (lf 7852564549)) (node (lf 3211529) (lf 115462009143366) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3162451) (lf 9003002001051137835064) (lf 13355835527)) (node (lf 1581201) (lf 136350381572192) (lf 1581201) (lf 1581201)) (node (lf 999912930287337614) (lf 9298077846437966217268) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577896691) (lf 990866690986377224) (lf 16577896691) (lf 16577896691))) (node (node (lf 1140957193) (lf 112161125400643) (lf 1140957193) (lf 1140957193)) (node (lf 9076653869361651925142) (lf 981863889644453904) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 135804250415315) (lf 1135012667535917120) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905775456473) (lf 11945787412) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 14698111123) (lf 131952334995496) (lf 14698111123) (lf 14698111123)) (node (lf 12953559221) (lf 8043699236229295472668) (lf 12953559221) (lf 12953559221)) (node (lf 105181121531399715726917660) (lf 1135026961187029076) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 974959) (lf 107763548586026) (lf 974959) (lf 974959))) (node (node (lf 12953329809) (lf 963875884313002048) (lf 12953329809) (lf 12953329809)) (node (lf 127007486173319) (lf 688168) (lf 127007486173319) (lf 127007486173319)) (node (lf 16577781927) (lf 13557555274) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 120960775323736) (lf 3293461) (lf 3293461)))) (node (node (node (lf 5033517067) (lf 3277149) (lf 9002956967253887303740) (lf 5033517067)) (node (lf 133603213631667) (lf 8855139796094808195088) (lf 133603213631667) (lf 133603213631667)) (node (lf 1513271052682756112) (lf 131953610063926) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 66528305913909) (lf 6789149491433807593480) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 14161240211) (lf 927848735286345744) (lf 14161240211) (lf 14161240211)) (node (lf 12953526455) (lf 963856087935942684) (lf 12953526455) (lf 12953526455)) (node (lf 12691900407449987498068) (lf 136353267253326) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 9187586568371679461560) (lf 882806686598234132) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 85837127663780156267462668) (lf 918833290969448500) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1581247) (lf 8855401011470265925660) (lf 1581247) (lf 1581247)) (node (lf 1827031) (lf 1004413776705437704) (lf 1827031) (lf 1827031)) (node (lf 1958079) (lf 120958225186866) (lf 1958079) (lf 1958079))) (node (node (lf 819750800901554310) (lf 14631329882) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113813212455051) (lf 117654187327528) (lf 113813212455051) (lf 113813212455051)) (node (lf 136355080093924) (lf 884831) (lf 136355080093924) (lf 136355080093924)) (node (lf 3309867) (lf 801732000385220646) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3309875) (lf 7748515307749944885286) (lf 90117)) (node (lf 31338833174537) (lf 16644333688) (lf 31338833174537) (lf 31338833174537)) (node (lf 8043708269824413548682) (lf 6862999539014284247086) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315742795) (lf 1004421475300212774) (lf 7315742795) (lf 7315742795))) (node (node (lf 13624254603) (lf 3490145) (lf 9003056046445689634876) (lf 13624254603)) (node (lf 8929061900174174208146) (lf 9664004112) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 63228026216531) (lf 100062001266742) (lf 63228026216531) (lf 63228026216531)) (node (lf 112434676543674628493180980) (lf 7748515291257270468616) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10182836931262867980292) (lf 981891930814890000) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 16711622837) (lf 1134992876326158364) (lf 16711622837) (lf 16711622837)) (node (lf 16644776150) (lf 16107044948) (lf 16644776150) (lf 16644776150)) (node (lf 8389615723) (lf 1098979471933243412) (lf 8389615723) (lf 8389615723))) (node (node (lf 121508719763613) (lf 107214463991860) (lf 121508719763613) (lf 121508719763613)) (node (lf 11806208975238779568160) (lf 1080949679992864796) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 942181) (lf 9396019212) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 107764488110136) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 1204363) (lf 3440961) (lf 990889781804892210) (lf 1204363)) (node (lf 12550758539) (lf 113262784577614) (lf 12550758539) (lf 12550758539)) (node (lf 7315497029) (lf 7084369478396991160372) (lf 7315497029) (lf 7315497029)) (node (lf 1957999) (lf 1004418179181199434) (lf 1957999) (lf 1957999))) (node (node (lf 10537246859) (lf 3342701) (lf 9003002007648207601732) (lf 10537246859)) (node (lf 103916265447603) (lf 837748701165731856) (lf 103916265447603) (lf 103916265447603)) (node (lf 48933972369429) (lf 136351925076026) (lf 48933972369429) (lf 48933972369429)) (node (lf 8121147447) (lf 127552744914956) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159239) (lf 89620667334684) (lf 12282159239) (lf 12282159239)) (node (lf 7010609527555859234970) (lf 819740900531290140) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 9224371956933029675210) (lf 138555109113976) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 68727329366109) (lf 1044950569250865172) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319067) (lf 107214598209590) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 837769590141796392) (lf 680003) (lf 680003)) (node (lf 1925315) (lf 108858027065364) (lf 1925315) (lf 1925315)) (node (lf 3187075) (lf 12617351228) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1105927) (lf 3342663) (lf 9002893914660080746552) (lf 1105927)) (node (lf 11745419407) (lf 981902379597906006) (lf 11745419407) (lf 11745419407)) (node (lf 120960038027404) (lf 12080283700) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584211053) (lf 120953527591004) (lf 7584211053) (lf 7584211053))) (node (node (lf 9731956875) (lf 3391869) (lf 9003002018643323879512) (lf 9731956875)) (node (lf 93696104730989123407855638) (lf 7600977371862391160848) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 64327135043605) (lf 136352327729216) (lf 64327135043605) (lf 64327135043605)) (node (lf 66528305946681) (lf 7969903243938975268876) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269787) (lf 107214866432040) (lf 1269787) (lf 1269787)) (node (lf 11658900734477227950108) (lf 9150449837458353291292) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 53332555767885) (lf 963883575726997582) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153060609606975708) (lf 108862791794726) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 2214830097) (lf 107214866743354) (lf 2214830097) (lf 2214830097)) (node (lf 1026932878448541828) (lf 1135009369000722472) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1892455) (lf 12819300408) (lf 1892455) (lf 1892455)) (node (lf 3457291) (lf 134153707094086) (lf 3457291) (lf 3457291)))) (node (node (node (lf 1122313) (lf 3424597) (lf 7748515319844572790844) (lf 1122313)) (node (lf 1466419) (lf 1135039058432458864) (lf 1466419) (lf 1466419)) (node (lf 7583948877) (lf 7084387493895012302902) (lf 7583948877) (lf 7583948877)) (node (lf 16577880243) (lf 101164197019656) (lf 16577880243) (lf 16577880243))) (node (node (lf 10805715085) (lf 89619861667856) (lf 10805715085) (lf 10805715085)) (node (lf 31339772813353) (lf 963849491537641488) (lf 31339772813353) (lf 31339772813353)) (node (lf 118211661586583) (lf 117661435084876) (lf 118211661586583) (lf 118211661586583)) (node (lf 141303956283577) (lf 13556596756) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 1286173) (lf 13087653934) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 8043708243428550230044) (lf 139101174472861) (lf 139101174472861)) (node (lf 138553297944780) (lf 1117010363385905238) (lf 138553297944780) (lf 138553297944780)) (node (lf 2105583) (lf 120957688315946) (lf 2105583) (lf 2105583))) (node (node (lf 1368227) (lf 1116998271643877440) (lf 1368227) (lf 1368227)) (node (lf 8486466157489704943750) (lf 16643981352) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 62129454227497) (lf 14966997074) (lf 62129454227497) (lf 62129454227497)) (node (lf 3522845) (lf 14764834908) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 155655) (lf 3359031) (lf 9002983976757023670310) (lf 155655)) (node (lf 1333096278779019272) (lf 927853686511222860) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1679437) (lf 7084387489496965791790) (lf 1679437) (lf 1679437)) (node (lf 16040943787) (lf 1044940129259290680) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624369291) (lf 3228003) (lf 9002920942854914785348) (lf 13624369291)) (node (lf 31339638579221) (lf 1134986279256391696) (lf 31339638579221) (lf 31339638579221)) (node (lf 102158438020456222074355730) (lf 9298239977124063477814) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 139104933028069) (lf 9395404812) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83418980840616371454885892) (lf 89620666974236) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064487979) (lf 6862999529118679597084) (lf 33539064487979) (lf 33539064487979)) (node (lf 104575551798932480008470554) (lf 131955757547606) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980599027) (lf 1044938474622779412) (lf 16980599027) (lf 16980599027))) (node (node (lf 990895282853224602) (lf 98966986031156) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 11806492703664705568800) (lf 9298275991627431346204) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 942187) (lf 1004413776973873164) (lf 942187) (lf 942187)) (node (lf 8658034753) (lf 118759604551736) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 1597587) (lf 3547567) (lf 7453331383668640809016) (lf 1597587)) (node (lf 1400973) (lf 1080977173353726030) (lf 1400973) (lf 1400973)) (node (lf 7315496973) (lf 102266661453876) (lf 7315496973) (lf 7315496973)) (node (lf 7449731119) (lf 122609103372362) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537279629) (lf 3277173) (lf 9003002008747719229510) (lf 10537279629)) (node (lf 103366442524850) (lf 864770298930003984) (lf 103366442524850) (lf 103366442524850)) (node (lf 64327135158341) (lf 1135009369000935482) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130791) (lf 6936804511016068513804) (lf 16712130791) (lf 16712130791))) (node (node (lf 14563860617) (lf 89620667432988) (lf 14563860617) (lf 14563860617)) (node (lf 9224227823600260169882) (lf 7600896313666168111132) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9224371956382669815962) (lf 981896874993287244) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 114852675792889672658419804) (lf 1044953867785797652) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1826977) (lf 1080963977066709046) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 100061195714600) (lf 1728707) (lf 1728707)) (node (lf 8929278100447367282850) (lf 120952655151124) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3252619) (lf 115461874925636) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764917767) (lf 3260747) (lf 8560235107285029503032) (lf 4764917767)) (node (lf 131403384938639) (lf 119857706958938) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302214727) (lf 131953475846196) (lf 5302214727) (lf 5302214727)) (node (lf 16175194345) (lf 6789032397843495747592) (lf 16175194345) (lf 16175194345))) (node (node (lf 11745222795) (lf 3539325) (lf 1098999263142969436) (lf 11745222795)) (node (lf 135802102669491) (lf 9150503874056812068880) (lf 135802102669491) (lf 135802102669491)) (node (lf 65426781003847) (lf 9298077853035035983936) (lf 65426781003847) (lf 65426781003847)) (node (lf 113643749955258445950812216) (lf 9002920912068589207564) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107144219) (lf 1597480) (lf 6107144219) (lf 6107144219)) (node (lf 139101174472891) (lf 10469670940) (lf 139101174472891) (lf 139101174472891)) (node (lf 53332555702301) (lf 1117005965339295822) (lf 53332555702301) (lf 53332555702301)) (node (lf 1153060609204125884) (lf 120957419880486) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6509830161) (lf 12885426211) (lf 6509830161) (lf 6509830161)) (node (lf 56630687883271) (lf 105558753935400) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040927463) (lf 12617244732) (lf 16040927463) (lf 16040927463)) (node (lf 3293453) (lf 13556875338) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9740061023700435124228) (lf 3178841) (lf 882808888305942588) (lf 9740061023700435124228)) (node (lf 92487031319405306755432466) (lf 6641530507245635469328) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 7583948817) (lf 864791189650931766) (lf 7583948817) (lf 7583948817)) (node (lf 9224480056519836713138) (lf 111059801817096) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3422724115) (lf 878304191582781456) (lf 3422724115) (lf 3422724115)) (node (lf 66524279136297) (lf 9150666003643397701648) (lf 66524279136297) (lf 66524279136297)) (node (lf 9076798002144061472918) (lf 136353133035596) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 141303956185305) (lf 15570108436) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 51129237020685) (lf 107214061436974) (lf 51129237020685) (lf 51129237020685)) (node (lf 16980091037) (lf 963856087936303132) (lf 16980091037) (lf 16980091037)) (node (lf 138553297830044) (lf 1826879) (lf 138553297830044) (lf 138553297830044)) (node (lf 2056431) (lf 101167015591986) (lf 2056431) (lf 2056431))) (node (node (lf 30239724216359) (lf 13691805772) (lf 30239724216359) (lf 30239724216359)) (node (lf 58829979607051) (lf 1117004865827602472) (lf 58829979607051) (lf 58829979607051)) (node (lf 13282196222757368004648) (lf 14765514844) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3162407) (lf 16375513196) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 8560118005998136262698) (lf 1138821)) (node (lf 1333122668064743432) (lf 963882483530252364) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 5167996941) (lf 112161863598126) (lf 5167996941) (lf 5167996941)) (node (lf 1126030764498567338) (lf 1004418178778546244) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 15944059559941) (lf 3178857) (lf 945863681135755332) (lf 15944059559941)) (node (lf 64324987412501) (lf 7527082309176361648144) (lf 64324987412501) (lf 64324987412501)) (node (lf 1089990970954113218) (lf 8855301948771138011194) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1135043461982863588) (lf 97865930522636) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691175943) (lf 837759151358033948) (lf 3691175943) (lf 3691175943)) (node (lf 94905178124558541550600218) (lf 810733700471226396) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003542139091) (lf 131956025983066) (lf 138003542139091) (lf 138003542139091)) (node (lf 16846315739) (lf 990899676335603732) (lf 16846315739) (lf 16846315739))) (node (node (lf 270363) (lf 837769597188259894) (lf 270363) (lf 270363)) (node (lf 17248559293) (lf 864790088797028392) (lf 17248559293) (lf 17248559293)) (node (lf 1990885) (lf 1044912086343999500) (lf 1990885) (lf 1990885)) (node (lf 17249050873) (lf 134152767569976) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1409359877) (lf 3260741) (lf 846777892263657528) (lf 1409359877)) (node (lf 25841409253391) (lf 119859854393428) (lf 25841409253391) (lf 25841409253391)) (node (lf 59929625468941) (lf 105565196386356) (lf 59929625468941) (lf 59929625468941)) (node (lf 16175194287) (lf 115455969452114) (lf 16175194287) (lf 16175194287))) (node (node (lf 112710479093893) (lf 3375481) (lf 9003002010946742485066) (lf 112710479093893)) (node (lf 134153036538034) (lf 112159850332176) (lf 134153036538034) (lf 134153036538034)) (node (lf 64327672078421) (lf 9298276008120105762874) (lf 64327672078421) (lf 64327672078421)) (node (lf 16577880247) (lf 8560117989505461846028) (lf 16577880247) (lf 16577880247))) (node (node (lf 14564139169) (lf 1116982328255512604) (lf 14564139169) (lf 14564139169)) (node (lf 68723839311931) (lf 9150422815860589019164) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725987057755) (lf 8043744298613848326220) (lf 68725987057755) (lf 68725987057755)) (node (lf 114852675792886373586534460) (lf 1098999263142838292) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1826971) (lf 12483584058) (lf 1826971) (lf 1826971)) (node (lf 11953940565911115702338) (lf 864793387331960872) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 7047258181) (lf 11140849702) (lf 7047258181) (lf 7047258181)) (node (lf 3326211) (lf 13154222148) (lf 3326211) (lf 3326211)))) (node (node (node (lf 11208302727) (lf 3211601) (lf 9002983986652628320312) (lf 11208302727)) (node (lf 1974447) (lf 1135026965952036954) (lf 1974447) (lf 1974447)) (node (lf 131405532717199) (lf 8043699249423435006004) (lf 131405532717199) (lf 131405532717199)) (node (lf 7852679251) (lf 846751500763037704) (lf 7852679251) (lf 7852679251))) (node (node (lf 13892968591) (lf 3506559) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418983) (lf 8855364976076177129488) (lf 135801968418983) (lf 135801968418983)) (node (lf 103367511432038939215151126) (lf 963875879816708160) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905775554793) (lf 1098955282677858316) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12550643867) (lf 119857706909736) (lf 12550643867) (lf 12550643867)) (node (lf 12685107357) (lf 136349911810076) (lf 12685107357) (lf 12685107357)) (node (lf 68725718556701) (lf 9150666037728258162766) (lf 68725718556701) (lf 68725718556701)) (node (lf 1007735) (lf 97867943788586) (lf 1007735) (lf 1007735))) (node (node (lf 12953329821) (lf 918839888039215168) (lf 12953329821) (lf 12953329821)) (node (lf 98531217821735768159698950) (lf 1135012667535654952) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911047) (lf 14966882372) (lf 16040911047) (lf 16040911047)) (node (lf 3195157) (lf 127557442535506) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79174032212100) (lf 3391835) (lf 9002920938456868274236) (lf 79174032212100)) (node (lf 102816485367955) (lf 702640712344371216) (lf 102816485367955) (lf 102816485367955)) (node (lf 7584096273) (lf 113261912113206) (lf 7584096273) (lf 7584096273)) (node (lf 68727597867093) (lf 127552476479496) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 12013723795) (lf 13087408144) (lf 12013723795) (lf 12013723795)) (node (lf 66524816023593) (lf 10469310492) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526426882133) (lf 119860592590926) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360920) (lf 945847186716147732) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 85837127537679366701088780) (lf 837768497676632116) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 516155) (lf 1116978477548601372) (lf 516155) (lf 516155)) (node (lf 778327) (lf 12818907144) (lf 778327) (lf 778327)) (node (lf 2023647) (lf 111062620389426) (lf 2023647) (lf 2023647))) (node (node (lf 88859811120682653817520134) (lf 1335380) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99740291233316286277107722) (lf 131948912214056) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465828) (lf 15570108511) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162411) (lf 765703203366191142) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3326269) (lf 6936804531906789441586) (lf 1138823)) (node (lf 10994736874783047434250) (lf 1080976073842098252) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 59929625469003) (lf 131953073193006) (lf 59929625469003) (lf 59929625469003)) (node (lf 13429734148749317144652) (lf 107759388057668) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 9887797112474035109892) (lf 3178861) (lf 972885278900027460) (lf 9887797112474035109892)) (node (lf 64325524299797) (lf 100065222246416) (lf 64325524299797) (lf 64325524299797)) (node (lf 8929206034056095482002) (lf 113262180548666) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1135041812513980596) (lf 111060070252556) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1499287) (lf 918823944650850332) (lf 1499287) (lf 1499287)) (node (lf 102816351084699) (lf 6863008536317934354460) (lf 102816351084699) (lf 102816351084699)) (node (lf 138003542139035) (lf 16643981408) (lf 138003542139035) (lf 138003542139035)) (node (lf 16846119099) (lf 945866977925742612) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 918834390481076278) (lf 221199) (lf 221199)) (node (lf 1597507) (lf 963869282075574312) (lf 1597507) (lf 1597507)) (node (lf 1990887) (lf 778260) (lf 1990887) (lf 1990887)) (node (lf 17249018049) (lf 115461338054716) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 4630683653) (lf 3211591) (lf 7969876246530466807864) (lf 4630683653)) (node (lf 11142328850567594819598) (lf 136350381572180) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 121509793800333) (lf 8855301945472603127860) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 118754504335448) (lf 16040911023) (lf 16040911023))) (node (node (lf 1171471) (lf 3539321) (lf 9002984000946279481426) (lf 1171471)) (node (lf 30239992635415) (lf 9664462864) (lf 30239992635415) (lf 30239992635415)) (node (lf 64327403610133) (lf 117660629778496) (lf 64327403610133) (lf 64327403610133)) (node (lf 9150697582724241866934) (lf 7969876222341210996748) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 118759605141654) (lf 107214463729704) (lf 118759605141654) (lf 118759605141654)) (node (lf 35738221977629) (lf 864776895999770652) (lf 35738221977629) (lf 35738221977629)) (node (lf 51133398294557) (lf 1117004865827766348) (lf 51133398294557) (lf 51133398294557)) (node (lf 141304224719069) (lf 97867675353126) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1564815) (lf 927848738104918074) (lf 1564815) (lf 1564815)) (node (lf 97926681115943859833552900) (lf 981886979388424232) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16443580645) (lf 14966669354) (lf 16443580645) (lf 16443580645)) (node (lf 3227913) (lf 118760544075846) (lf 3227913) (lf 3227913)))) (node (node (node (lf 11208417415) (lf 3227987) (lf 1044936275868319800) (lf 11208417415)) (node (lf 1974465) (lf 136352529055840) (lf 1974465) (lf 1974465)) (node (lf 1071978770998050958) (lf 1135006070466052148) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16846332147) (lf 1098953083653881864) (lf 16846332147) (lf 16846332147))) (node (node (lf 10035172900632860393480) (lf 10939433027) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653869361651826838) (lf 79171280338960) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 119311441748119) (lf 9298239982621621616704) (lf 119311441748119) (lf 119311441748119)) (node (lf 136905775456441) (lf 12348489748) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550627467) (lf 136350381572136) (lf 12550627467) (lf 12550627467)) (node (lf 106115557138589) (lf 918820092333621276) (lf 106115557138589) (lf 106115557138589)) (node (lf 139103053766861) (lf 131948912312404) (lf 139103053766861) (lf 139103053766861)) (node (lf 974943) (lf 108863060230186) (lf 974943) (lf 974943))) (node (node (lf 1335331) (lf 981890282822516800) (lf 1335331) (lf 1335331)) (node (lf 1035945575865442498) (lf 14362001448) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 15503777959) (lf 13556768842) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 127557845188696) (lf 3326229) (lf 3326229)))) (node (node (node (lf 80396297311661228071944203) (lf 3318163) (lf 8117540273311982485564) (lf 80396297311661228071944203)) (node (lf 133603213598867) (lf 9150287701274697891856) (lf 133603213598867) (lf 133603213598867)) (node (lf 1513271053890715664) (lf 136351656640566) (lf 1513271053890715664) (lf 1513271053890715664)) (node (lf 68727329300533) (lf 6936804508817045258248) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 14161436819) (lf 89619862028304) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184567) (lf 981870486713860124) (lf 136902151184567) (lf 136902151184567)) (node (lf 1549291054346977364) (lf 138552290541646) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 9445854497302006923448) (lf 945857082320945172) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 85837127663781805736230924) (lf 918841538447507508) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1564859) (lf 9150548916650155622428) (lf 1564859) (lf 1564859)) (node (lf 1827023) (lf 1004418174752014344) (lf 1827023) (lf 1827023)) (node (lf 9445859000902036996286) (lf 127555295051826) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1035927981531652258) (lf 1335392) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 129207314784459) (lf 119853210615848) (lf 129207314784459) (lf 129207314784459)) (node (lf 136355549880550) (lf 1826924) (lf 136355549880550) (lf 136355549880550)) (node (lf 3326251) (lf 6936804525309719674918) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3326259) (lf 7969876236634862157862) (lf 155653)) (node (lf 57728185999399) (lf 16644595832) (lf 57728185999399) (lf 57728185999399)) (node (lf 8634004080183119200394) (lf 98967723868206) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 1004421475568648234) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476787339) (lf 3514795) (lf 8117477227315245695044) (lf 11476787339)) (node (lf 8929061901273685835922) (lf 918813493921382416) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 102158438020456222141603906) (lf 1116992771199762486) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 139104933028083) (lf 9002893888271801679880) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10182981046450943836164) (lf 89619862126608) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 16711688377) (lf 6862972507520915324956) (lf 16711688377) (lf 16711688377)) (node (lf 1794139) (lf 16643981396) (lf 1794139) (lf 1794139)) (node (lf 8389615707) (lf 882808885621522452) (lf 8389615707) (lf 8389615707))) (node (node (lf 121508719730829) (lf 963869287243235380) (lf 121508719730829) (lf 121508719730829)) (node (lf 11806492703664705601592) (lf 1116978477548699676) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 876647) (lf 14966423564) (lf 876647) (lf 876647)) (node (lf 8658067521) (lf 108863999754296) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1335435) (lf 3473729) (lf 9003001997752602951730) (lf 1335435)) (node (lf 15772115115) (lf 963883583041880142) (lf 15772115115) (lf 15772115115)) (node (lf 5167947789) (lf 100067638165556) (lf 5167947789) (lf 5167947789)) (node (lf 7584211023) (lf 1004421477716131914) (lf 7584211023) (lf 7584211023))) (node (node (lf 112710479093899) (lf 3285391) (lf 9003056050843736145988) (lf 112710479093899)) (node (lf 134702591025331) (lf 9150422809263519252496) (lf 134702591025331) (lf 134702591025331)) (node (lf 51132995625029) (lf 138550948364346) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986798647) (lf 9396125708) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429642887) (lf 107212853379100) (lf 14429642887) (lf 14429642887)) (node (lf 9224227824150620029098) (lf 9150404801462079504412) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 8191345281055680184474) (lf 927853679867445324) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 68727329366077) (lf 115455969345556) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1319063) (lf 981884785264377910) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 864791188308672552) (lf 1614019) (lf 1614019)) (node (lf 1925283) (lf 111057050353684) (lf 1925283) (lf 1925283)) (node (lf 3195139) (lf 134153036005436) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2617319431) (lf 3162443) (lf 909828287046959160) (lf 2617319431)) (node (lf 16040452263) (lf 117658683703382) (lf 16040452263) (lf 16040452263)) (node (lf 990904631520952460) (lf 117659824472116) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7584211049) (lf 122610311331932) (lf 7584211049) (lf 7584211049))) (node (node (lf 9731956871) (lf 3416479) (lf 9003056061838852423768) (lf 9731956871)) (node (lf 93696104730989123407757334) (lf 918813494458548240) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726246480931749908) (lf 138551351017536) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 66527500640313) (lf 8117477196528920117260) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1946378259) (lf 105564055535656) (lf 1946378259) (lf 1946378259)) (node (lf 106115557187765) (lf 9298023790048298139676) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725987057749) (lf 981897974504915022) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153060609606975676) (lf 111061815083046) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 4362346525) (lf 1080966176089964602) (lf 4362346525) (lf 4362346525)) (node (lf 125357547602052) (lf 12885426216) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047274567) (lf 12348809272) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 115462277578826) (lf 3178765) (lf 3178765)))) (node (node (node (lf 22541129293831) (lf 3408215) (lf 7969876248729490063420) (lf 22541129293831)) (node (lf 32439284441139) (lf 1135043456478969976) (lf 32439284441139) (lf 32439284441139)) (node (lf 5302231057) (lf 9150422830154240180278) (lf 5302231057) (lf 5302231057)) (node (lf 16846315731) (lf 103363220307976) (lf 16846315731) (lf 16846315731))) (node (node (lf 10805715081) (lf 810737552788455440) (lf 10805715081) (lf 10805715081)) (node (lf 66524279136309) (lf 9150548910053085855760) (lf 66524279136309) (lf 66524279136309)) (node (lf 9076798002144061571270) (lf 119860458373196) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 136905641238745) (lf 14093533204) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 33537051025429) (lf 927848737299611694) (lf 33537051025429) (lf 33537051025429)) (node (lf 12685058205) (lf 927827291588378652) (lf 12685058205) (lf 12685058205)) (node (lf 121510666272924) (lf 1135024762163822678) (lf 121510666272924) (lf 121510666272924)) (node (lf 2105567) (lf 127554758180906) (lf 2105567) (lf 2105567))) (node (node (lf 1400995) (lf 1135012670153392192) (lf 1400995) (lf 1400995)) (node (lf 1663051) (lf 16912449576) (lf 1663051) (lf 1663051)) (node (lf 66528037642281) (lf 14497079384) (lf 66528037642281) (lf 66528037642281)) (node (lf 3359007) (lf 134155183489116) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 155659) (lf 3424567) (lf 9003001991155533185062) (lf 155659)) (node (lf 1333122668064743462) (lf 112155823800355) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 5167996997) (lf 9150422825756193669166) (lf 5167996997) (lf 5167996997)) (node (lf 16846250187) (lf 990896933999181884) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624500363) (lf 3260771) (lf 7969939303522319876164) (lf 13624500363)) (node (lf 64325255864371) (lf 95667175669776) (lf 64325255864371) (lf 64325255864371)) (node (lf 133605361377491) (lf 105565599039546) (lf 133605361377491) (lf 133605361377491)) (node (lf 139104933028021) (lf 972854491231715340) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10182981059645553156100) (lf 107212853018652) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 32439015923739) (lf 7084360458003596869660) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357961242) (lf 136353804124246) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16980599019) (lf 1098981670956531732) (lf 16980599019) (lf 16980599019))) (node (node (lf 8117414157133615939724) (lf 1080962877555081268) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 12953559225) (lf 864786790262095912) (lf 12953559225) (lf 12953559225)) (node (lf 106994141370981130044981282) (lf 1004418175020449804) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 120958627840056) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7158066364012550996100) (lf 3178821) (lf 7969840217733447778360) (lf 7158066364012550996100)) (node (lf 1548429) (lf 1135020368882270286) (lf 1548429) (lf 1548429)) (node (lf 59929625468997) (lf 837768493180338228) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194347) (lf 1099000918181838922) (lf 16175194347) (lf 16175194347))) (node (node (lf 112710479126669) (lf 3309941) (lf 7969939306820854759498) (lf 112710479126669)) (node (lf 1098981675520925874) (lf 864770299735310352) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 46734814781461) (lf 981886979791339578) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130775) (lf 7231952416195958210572) (lf 16712130775) (lf 16712130775))) (node (node (lf 14564139159) (lf 107212853477404) (lf 14564139159) (lf 14564139159)) (node (lf 1548349) (lf 837755298235498524) (lf 1548349) (lf 1548349)) (node (lf 1810525) (lf 112156629172300) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 118754504278036) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1269911) (lf 1116992774085738550) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 100062001020968) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 127550328922132) (lf 1876069) (lf 1876069)) (node (lf 3285391) (lf 118760409858116) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3293515) (lf 9002956965054864048184) (lf 4765048839)) (node (lf 8781505959233624260750) (lf 119859854442586) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 61028197556295) (lf 136351522422836) (lf 61028197556295) (lf 61028197556295)) (node (lf 17248952553) (lf 6936606350433440595976) (lf 17248952553) (lf 17248952553))) (node (node (lf 13892706443) (lf 3359103) (lf 13892706443) (lf 13892706443)) (node (lf 101717107859607) (lf 9298077826646756917264) (lf 101717107859607) (lf 101717107859607)) (node (lf 47834326425623) (lf 927847081992372288) (lf 47834326425623) (lf 47834326425623)) (node (lf 113643491687329514818043960) (lf 8117540246923703418892) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6107389979) (lf 112161125400616) (lf 6107389979) (lf 6107389979)) (node (lf 12685107381) (lf 119857237147676) (lf 12685107381) (lf 12685107381)) (node (lf 68725987057693) (lf 963883576398102606) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 127554489745446) (lf 1056891) (lf 1056891))) (node (node (lf 6510092321) (lf 12886237248) (lf 6510092321) (lf 6510092321)) (node (lf 12027736550504854511682) (lf 105559559241768) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16577798375) (lf 14966816828) (lf 16577798375) (lf 16577798375)) (node (lf 3326221) (lf 134153975529546) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1188972292462395396) (lf 3211609) (lf 9002893916859104002108) (lf 1188972292462395396)) (node (lf 102816619602099) (lf 6862891436130552741904) (lf 102816619602099) (lf 102816619602099)) (node (lf 7584096333) (lf 864791190456238134) (lf 7584096333) (lf 7584096333)) (node (lf 2007157) (lf 115457848393736) (lf 2007157) (lf 2007157))) (node (node (lf 5570207763) (lf 864780748316999696) (lf 5570207763) (lf 5570207763)) (node (lf 35737953542185) (lf 819740897712603164) (lf 35737953542185) (lf 35737953542185)) (node (lf 9076798001593970114710) (lf 138552156323916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956185273) (lf 884756) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569877) (lf 1080971124630487086) (lf 51131384569877) (lf 51131384569877)) (node (lf 9298023808194401697948) (lf 981870486714220572) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1826911) (lf 1564767) (lf 1826911) (lf 1826911)) (node (lf 2056415) (lf 103366038880306) (lf 2056415) (lf 2056415))) (node (node (lf 25841275035655) (lf 13825761358) (lf 25841275035655) (lf 25841275035655)) (node (lf 99740291233317385855918146) (lf 1135019264605519912) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13282196226605860028456) (lf 14764728412) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3326247) (lf 6567806593440074252326) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 8560136020396645777450) (lf 1204357)) (node (lf 1400875) (lf 981896879892283468) (lf 1400875) (lf 1400875)) (node (lf 51132458688581) (lf 113261375242286) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722712141) (lf 1004421477313478724) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42333143965709) (lf 3211625) (lf 9002956971651933814852) (lf 42333143965709)) (node (lf 33538930286613) (lf 810727104206766096) (lf 33538930286613) (lf 33538930286613)) (node (lf 981902380672499858) (lf 9150449853951027707962) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 9298276040563618513076) (lf 101164465455116) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838921751) (lf 864780749122306076) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648939) (lf 810733701276532764) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733439131) (lf 136354072559706) (lf 121510733439131) (lf 121510733439131)) (node (lf 16846315707) (lf 1044942872669356052) (lf 16846315707) (lf 16846315707))) (node (node (lf 270359) (lf 864791194952532022) (lf 270359) (lf 270359)) (node (lf 12953526433) (lf 12080021544) (lf 12953526433) (lf 12953526433)) (node (lf 1876163) (lf 76973062479884) (lf 1876163) (lf 1876163)) (node (lf 17249050865) (lf 107764756545596) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630585349) (lf 3293509) (lf 9002857885863061717048) (lf 4630585349)) (node (lf 61026049810471) (lf 10939531348) (lf 61026049810471) (lf 61026049810471)) (node (lf 121509793849541) (lf 7527136372163099492404) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040943823) (lf 122609640243282) (lf 16040943823) (lf 16040943823))) (node (node (lf 13758472325) (lf 3424633) (lf 1098989367538319434) (lf 13758472325)) (node (lf 134153036562613) (lf 113259361976336) (lf 134153036562613) (lf 134153036562613)) (node (lf 51133264076821) (lf 112163071557696) (lf 51133264076821) (lf 51133264076821)) (node (lf 16577781975) (lf 828739304498331660) (lf 16577781975) (lf 16577781975))) (node (node (lf 14564139145) (lf 1134996726765027356) (lf 14564139145) (lf 14564139145)) (node (lf 33539064504349) (lf 9297996768450533867548) (lf 33539064504349) (lf 33539064504349)) (node (lf 53332555816989) (lf 981896875395989580) (lf 53332555816989) (lf 53332555816989)) (node (lf 139105067245789) (lf 1099005860212703252) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1237135) (lf 13087752250) (lf 1237135) (lf 1237135)) (node (lf 11953868503918561476612) (lf 12482723880) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 7852630117) (lf 14966636582) (lf 7852630117) (lf 7852630117)) (node (lf 3350935) (lf 134153572876356) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355786375) (lf 3244369) (lf 8560280143281303289912) (lf 13355786375)) (node (lf 16174817455) (lf 131952334995552) (lf 16174817455) (lf 16174817455)) (node (lf 131405532684431) (lf 918833286473154612) (lf 131405532684431) (lf 131405532684431)) (node (lf 7852679219) (lf 882780298318872584) (lf 7852679219) (lf 7852679219))) (node (node (lf 7600842263877932630150) (lf 3539327) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7010591510958326464662) (lf 9150512881256066826256) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511432038939215052822) (lf 1080969471202164800) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 136905775554777) (lf 11140382740) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 14698127515) (lf 10939531304) (lf 14698127515) (lf 14698127515)) (node (lf 16980091067) (lf 138548935098396) (lf 16980091067) (lf 16980091067)) (node (lf 68725718491165) (lf 117654187327572) (lf 68725718491165) (lf 68725718491165)) (node (lf 1007727) (lf 101166478721066) (lf 1007727) (lf 1007727))) (node (node (lf 1319057) (lf 927848738507571264) (lf 1319057) (lf 1319057)) (node (lf 127008023109831) (lf 13690830888) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911015) (lf 13289119814) (lf 16040911015) (lf 16040911015)) (node (lf 3227925) (lf 14093746258) (lf 3227925) (lf 3227925)))) (node (node (node (lf 2885787659) (lf 3490139) (lf 7969939299124273365052) (lf 2885787659)) (node (lf 133603213615283) (lf 8043483056850111528976) (lf 133603213615283) (lf 133603213615283)) (node (lf 1513271053890732108) (lf 12214501430) (lf 1513271053890732108) (lf 1513271053890732108)) (node (lf 68727597867061) (lf 9127690248) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14161207443) (lf 918823943845543952) (lf 14161207443) (lf 14161207443)) (node (lf 106115288719541) (lf 918820090991149084) (lf 106115288719541) (lf 106115288719541)) (node (lf 66526963769431) (lf 13825212494) (lf 66526963769431) (lf 66526963769431)) (node (lf 9445854497302812360888) (lf 972868784883023892) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736280084) (lf 864790095440904244) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 1134992876326518812) (lf 516151) (lf 516151)) (node (lf 778319) (lf 9127583752) (lf 778319) (lf 778319)) (node (lf 2023615) (lf 115460666966066) (lf 2023615) (lf 2023615))) (node (node (lf 127005338427527) (lf 1597524) (lf 127005338427527) (lf 127005338427527)) (node (lf 120410416455883) (lf 136347495596072) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117024664621465828) (lf 15571083368) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3244331) (lf 7453286337776762372134) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 8560136024794692288562) (lf 1204359)) (node (lf 10994736881380117200906) (lf 1135019267223158860) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 51132458688525) (lf 136351119769646) (lf 51132458688525) (lf 51132458688525)) (node (lf 13429788193594314408012) (lf 122608700719172) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 9887797112474236461060) (lf 3195245) (lf 9002983993249698086980) (lf 9887797112474236461060)) (node (lf 11363716799950966136882) (lf 819734302656217104) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 51133264076883) (lf 12482936890) (lf 51133264076883) (lf 51133264076883)) (node (lf 1135043461982748852) (lf 115458116829196) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 1761431) (lf 918841536836894748) (lf 1761431) (lf 1761431)) (node (lf 138001260109995) (lf 7084369465202851627036) (lf 138001260109995) (lf 138001260109995)) (node (lf 138003407855819) (lf 16912449632) (lf 138003407855819) (lf 138003407855819)) (node (lf 9298289549712696230074) (lf 1098989367538040852) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 778267) (lf 918841538581725238) (lf 778267) (lf 778267)) (node (lf 565315) (lf 981883680853491752) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 1826836) (lf 1892547) (lf 1892547)) (node (lf 17248952513) (lf 118759872987196) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 9463472261) (lf 3227975) (lf 8117450199120411656248) (lf 9463472261)) (node (lf 11745452199) (lf 136352529055828) (lf 11745452199) (lf 11745452199)) (node (lf 120960038027460) (lf 9298023803242437673012) (lf 120960038027460) (lf 120960038027460)) (node (lf 16040714415) (lf 122610042896472) (lf 16040714415) (lf 16040714415))) (node (node (lf 3154255887) (lf 3187075) (lf 8560280157574954451026) (lf 3154255887)) (node (lf 65424633258023) (lf 131951059927056) (lf 65424633258023) (lf 65424633258023)) (node (lf 64327672045637) (lf 119859653066816) (lf 64327672045637) (lf 64327672045637)) (node (lf 2039929) (lf 8117450174931155845132) (lf 2039929) (lf 2039929))) (node (node (lf 118759605059720) (lf 100066497314856) (lf 118759605059720) (lf 118759605059720)) (node (lf 68723839311925) (lf 8043645193033766928412) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725718605901) (lf 1135019264605683788) (lf 68725718605901) (lf 68725718605901)) (node (lf 141304224719037) (lf 101166210285606) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1826959) (lf 102265520816186) (lf 1826959) (lf 1826959)) (node (lf 125907840311429) (lf 102261024309288) (lf 125907840311429) (lf 125907840311429)) (node (lf 15638241477) (lf 12819251250) (lf 15638241477) (lf 15638241477)) (node (lf 3260681) (lf 120959567364166) (lf 3260681) (lf 3260681)))) (node (node (node (lf 13355901063) (lf 3277139) (lf 9003056044246666379320) (lf 13355901063)) (node (lf 1974417) (lf 138549404860512) (lf 1974417) (lf 1974417)) (node (lf 1071978770998018190) (lf 981883681256456244) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16443662547) (lf 91268592222216) (lf 16443662547) (lf 16443662547))) (node (node (lf 9731956877) (lf 734172510832263184) (lf 9731956877) (lf 9731956877)) (node (lf 9076653868811560468630) (lf 1080943082922999824) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415303) (lf 9298276011418640646208) (lf 135804250415303) (lf 135804250415303)) (node (lf 136905775325369) (lf 12616957972) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14698111115) (lf 138549404860456) (lf 14698111115) (lf 14698111115)) (node (lf 139101174472885) (lf 9298077833243826683932) (lf 139101174472885) (lf 139101174472885)) (node (lf 121510733389981) (lf 138546787385428) (lf 121510733389981) (lf 121510733389981)) (node (lf 115457138689183988937637950) (lf 111062083518506) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 319523) (lf 105564055797824) (lf 319523) (lf 319523)) (node (lf 963883583311200390) (lf 14630469672) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 9076870068535266164902) (lf 14966931530) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3375389) (lf 14496399448) (lf 3375389) (lf 3375389)))) (node (node (node (lf 9597722763) (lf 3375457) (lf 8560262131081817030716) (lf 9597722763)) (node (lf 6863008549520194945170) (lf 9297861653864642740240) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728595) (lf 138550679928886) (lf 1728595) (lf 1728595)) (node (lf 68727329169461) (lf 7231952413996934955016) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 945853788618670227) (lf 107212048072720) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 16711622839) (lf 85768349745180) (lf 16711622839) (lf 16711622839)) (node (lf 1549304248486510676) (lf 14362001492) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 9445854496202495295672) (lf 972878680487821332) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 121506572230797) (lf 927840490224205876) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564855) (lf 981870487116922908) (lf 1564855) (lf 1564855)) (node (lf 6510321753) (lf 122604674187272) (lf 6510321753) (lf 6510321753)) (node (lf 2105473) (lf 11946262578) (lf 2105473) (lf 2105473))) (node (node (lf 1035923583015338118) (lf 1597536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410282221707) (lf 136347495694376) (lf 120410282221707) (lf 120410282221707)) (node (lf 136355549880548) (lf 16376127604) (lf 136355549880548) (lf 136355549880548)) (node (lf 3359023) (lf 8117396146029278461990) (lf 3359023) (lf 3359023)))))) (node (node (node (node (node (lf 548869) (lf 3375413) (lf 9002893904764476096550) (lf 548869)) (node (lf 57727112241161) (lf 16912769148) (lf 57727112241161) (lf 57727112241161)) (node (lf 8634058123378647646346) (lf 6863008546213539004462) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7181262891) (lf 882810542673657912) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624270987) (lf 3162467) (lf 8560199085085080240196) (lf 13624270987)) (node (lf 1482805) (lf 79170474672144) (lf 1482805) (lf 1482805)) (node (lf 102158438002440724053245970) (lf 1116992771199860790) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 136905641320629) (lf 909801898767892488) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10182981059645553156114) (lf 107212048171024) (lf 10182981059645553156114) (lf 10182981059645553156114)) (node (lf 1116998273120780468) (lf 95667980976156) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 51133398278219) (lf 16912449620) (lf 51133398278219) (lf 51133398278219)) (node (lf 8389615675) (lf 972880879511109652) (lf 8389615675) (lf 8389615675))) (node (node (lf 846764701413228684) (lf 963877534721294388) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 96718788228421268288241696) (lf 1134992876326617116) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 942183) (lf 860288693293219852) (lf 942183) (lf 942183)) (node (lf 8658034801) (lf 111063023042616) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 1597579) (lf 3506497) (lf 7231970454783723536440) (lf 1597579)) (node (lf 8633913991695749628042) (lf 981897981551394894) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7315628109) (lf 819754093865517108) (lf 7315628109) (lf 7315628109)) (node (lf 7584210991) (lf 1044946171204460618) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720901) (lf 3482023) (lf 1098986069003436100) (lf 86321394720901)) (node (lf 134702859460787) (lf 9297996761853464100880) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327672045651) (lf 9298086856935755857978) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986667575) (lf 134149814779916) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429905047) (lf 963859940924637212) (lf 14429905047) (lf 14429905047)) (node (lf 9224227824150620029082) (lf 7084387479601361141788) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 9224371956933029675162) (lf 8855365009061525962828) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 68727329235005) (lf 1098993765584617492) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1319055) (lf 100066497658934) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 12214255656) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 115455096930324) (lf 1990851) (lf 1990851)) (node (lf 3219847) (lf 108864805060676) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4764803079) (lf 3195211) (lf 7969939296925250109496) (lf 4764803079)) (node (lf 16040452239) (lf 117660831187030) (lf 16040452239) (lf 16040452239)) (node (lf 120960037978252) (lf 119858847760436) (lf 120960037978252) (lf 120960037978252)) (node (lf 7584194665) (lf 630578715964833800) (lf 7584194665) (lf 7584194665))) (node (node (lf 11745239183) (lf 3441021) (lf 1098997064119713880) (lf 11745239183)) (node (lf 101717107957927) (lf 918813495263854608) (lf 101717107957927) (lf 101717107957927)) (node (lf 1761367) (lf 918839882737614912) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943320) (lf 8560199054298754662412) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1946378251) (lf 107215269134376) (lf 1946378251) (lf 1946378251)) (node (lf 12953559227) (lf 112160655638556) (lf 12953559227) (lf 12953559227)) (node (lf 53332555767837) (lf 113256140800078) (lf 53332555767837) (lf 53332555767837)) (node (lf 1153060609606779068) (lf 115459861659686) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6509830173) (lf 1135009371618508858) (lf 6509830173) (lf 6509830173)) (node (lf 1026932878448541828) (lf 918839882200645672) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047274535) (lf 14966784056) (lf 7047274535) (lf 7047274535)) (node (lf 3244301) (lf 118760812511306) (lf 3244301) (lf 3244301)))) (node (node (node (lf 22541129293829) (lf 3424599) (lf 8117450201319434911804) (lf 22541129293829)) (node (lf 32439284424723) (lf 1135043458626453624) (lf 32439284424723) (lf 32439284424723)) (node (lf 7584096335) (lf 105565330604086) (lf 7584096335) (lf 7584096335)) (node (lf 16846315699) (lf 107761266884616) (lf 16846315699) (lf 16846315699))) (node (node (lf 720655664502898824) (lf 819744752043212816) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35737953558569) (lf 1080943082923098128) (lf 35737953558569) (lf 35737953558569)) (node (lf 8191327264458147414166) (lf 13690994764) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136905641238713) (lf 14496235540) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537319477269) (lf 107214061338670) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980091061) (lf 8855364982673246896156) (lf 16980091061) (lf 16980091061)) (node (lf 138553297944732) (lf 1135026961187078234) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105535) (lf 11409391658) (lf 2105535) (lf 2105535))) (node (node (lf 1466531) (lf 13690830883) (lf 1466531) (lf 1466531)) (node (lf 50033081294923) (lf 112155823800360) (lf 50033081294923) (lf 50033081294923)) (node (lf 13282196226605860044900) (lf 14496292952) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473695) (lf 15570141288) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3506487) (lf 6936804527508742930474) (lf 77978150488493595035746308)) (node (lf 1333122667058085896) (lf 112161125466188) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 6241755211) (lf 105564793733166) (lf 6241755211) (lf 6241755211)) (node (lf 16846250155) (lf 909834883244310596) (lf 16846250155) (lf 16846250155))) (node (node (lf 7453250302387237781643) (lf 3309923) (lf 8117513256112264724548) (lf 7453250302387237781643)) (node (lf 33538661834773) (lf 7084360451406527102992) (lf 33538661834773) (lf 33538661834773)) (node (lf 120410953375891) (lf 864793388674187322) (lf 120410953375891) (lf 120410953375891)) (node (lf 136905641205941) (lf 91268860657676) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1237015) (lf 810737553593761820) (lf 1237015) (lf 1237015)) (node (lf 67623924949035) (lf 98966515908636) (lf 67623924949035) (lf 67623924949035)) (node (lf 104576584825608357357895706) (lf 138552827412566) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16980599003) (lf 945863679390810132) (lf 16980599003) (lf 16980599003))) (node (node (lf 990895282651873420) (lf 1135006073083625524) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 141300197728441) (lf 819754091852234792) (lf 141300197728441) (lf 141300197728441)) (node (lf 1892581) (lf 1004421473555382284) (lf 1892581) (lf 1892581)) (node (lf 8657969217) (lf 127555697705016) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1089541) (lf 3195205) (lf 8117414170323392626744) (lf 1089541)) (node (lf 12617859212) (lf 117660831105108) (lf 12617859212) (lf 12617859212)) (node (lf 51132458639373) (lf 8855274923874838855732) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 990907373118521426) (lf 16175194343) (lf 16175194343))) (node (node (lf 13758505101) (lf 3342709) (lf 9002956974950468698186) (lf 13758505101)) (node (lf 1098981675520925874) (lf 9150449830861283524624) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 64327135158293) (lf 1135009369001033786) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130743) (lf 7453313345080875483148) (lf 16712130743) (lf 16712130743))) (node (node (lf 12416458889) (lf 1080953531236483100) (lf 12416458889) (lf 12416458889)) (node (lf 35738222026805) (lf 837755299040804892) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555817045) (lf 1117004865827668044) (lf 53332555817045) (lf 53332555817045)) (node (lf 114852675792889672121417788) (lf 1098997064119549972) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1269903) (lf 1135007172595253302) (lf 1269903) (lf 1269903)) (node (lf 55531042086981) (lf 1116992771199516712) (lf 55531042086981) (lf 55531042086981)) (node (lf 7315726437) (lf 7248535572) (lf 7315726437) (lf 7315726437)) (node (lf 3293443) (lf 120959433146436) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3342667) (lf 8560262128882793775160) (lf 9597689991)) (node (lf 1581231) (lf 1080983770423492698) (lf 1581231) (lf 1581231)) (node (lf 131405532717255) (lf 138550545711156) (lf 131405532717255) (lf 131405532717255)) (node (lf 140753663541480) (lf 8117197971152999383048) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222791) (lf 3383707) (lf 11745222791) (lf 11745222791)) (node (lf 135802102669479) (lf 927820693713305616) (lf 135802102669479) (lf 135802102669479)) (node (lf 103367511432038939215151174) (lf 1116998268757901376) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 113643749955258445145505848) (lf 972854492574449676) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537361555) (lf 10939433000) (lf 10537361555) (lf 10537361555)) (node (lf 103916399665309) (lf 10469769244) (lf 103916399665309) (lf 103916399665309)) (node (lf 68725718556749) (lf 9150548944137946316878) (lf 68725718556749) (lf 68725718556749)) (node (lf 1056887) (lf 11140956198) (lf 1056887) (lf 1056887))) (node (node (lf 1319069) (lf 12885450816) (lf 1319069) (lf 1319069)) (node (lf 12027736546106338197510) (lf 1080969471201902632) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15638257863) (lf 13154902084) (lf 15638257863) (lf 15638257863)) (node (lf 3490065) (lf 118761349382226) (lf 3490065) (lf 3490065)))) (node (node (node (lf 9731907719) (lf 3277145) (lf 8117477222917199183932) (lf 9731907719)) (node (lf 100617462112403) (lf 7084252365015470014480) (lf 100617462112403) (lf 100617462112403)) (node (lf 6510190609) (lf 9150449851752004452406) (lf 6510190609) (lf 6510190609)) (node (lf 68727597867123) (lf 118756383326216) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 3422740499) (lf 878307490117713936) (lf 3422740499) (lf 3422740499)) (node (lf 66524816023605) (lf 837755296490520604) (lf 66524816023605) (lf 66524816023605)) (node (lf 1777753) (lf 13825114190) (lf 1777753) (lf 1777753)) (node (lf 141303956054201) (lf 16375513108) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 51131384569869) (lf 819754099167117364) (lf 51131384569869) (lf 51131384569869)) (node (lf 1564735) (lf 85768350105628) (lf 1564735) (lf 1564735)) (node (lf 794719) (lf 107764958093380) (lf 794719) (lf 794719)) (node (lf 2056383) (lf 107764085456946) (lf 2056383) (lf 2056383))) (node (node (lf 56628003282983) (lf 13826023502) (lf 56628003282983) (lf 56628003282983)) (node (lf 99739700883462732043010058) (lf 113255335444520) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905372803303) (lf 14967079004) (lf 136905372803303) (lf 136905372803303)) (node (lf 3424553) (lf 6936741474914936373286) (lf 3424553) (lf 3424553))))) (node (node (node (node (lf 1335429) (lf 3506491) (lf 882798992701292586) (lf 1335429)) (node (lf 32438747488267) (lf 112161125564492) (lf 32438747488267) (lf 32438747488267)) (node (lf 59928551710789) (lf 11677630510) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 990899676537126980) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9887797105876965343236) (lf 3309929) (lf 8117540277710028996676) (lf 9887797105876965343236)) (node (lf 64325524332597) (lf 8855247882485865283600) (lf 64325524332597) (lf 64325524332597)) (node (lf 1089988771729391762) (lf 9298023806540972556346) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1135043461982863540) (lf 103363488743436) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 1237139) (lf 10940022812) (lf 1237139) (lf 1237139)) (node (lf 103916399648923) (lf 8855247889082935050268) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003542139083) (lf 138553095848026) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846250203) (lf 107759387836436) (lf 16846250203) (lf 16846250203))) (node (node (lf 778273) (lf 12215148598) (lf 778273) (lf 778273)) (node (lf 17248559289) (lf 918833285130780712) (lf 17248559289) (lf 17248559289)) (node (lf 1876131) (lf 122604942622732) (lf 1876131) (lf 1876131)) (node (lf 17249050817) (lf 108864268189756) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 1409392645) (lf 3342661) (lf 7453367412465659838520) (lf 1409392645)) (node (lf 11142112669538808283150) (lf 13087014996) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 112713566560397) (lf 864790090139303988) (lf 112713566560397) (lf 112713566560397)) (node (lf 16040943791) (lf 1098993770618060882) (lf 16040943791) (lf 16040943791))) (node (node (lf 13758603405) (lf 3449251) (lf 8117540285406610391122) (lf 13758603405)) (node (lf 1499191) (lf 9664364560) (lf 1499191) (lf 1499191)) (node (lf 64327403610181) (lf 113262583201856) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577781943) (lf 7969840193544191967244) (lf 16577781943) (lf 16577781943))) (node (node (lf 101165808402568) (lf 1135014318951071772) (lf 101165808402568) (lf 101165808402568)) (node (lf 68723570860085) (lf 105563585773596) (lf 68723570860085) (lf 68723570860085)) (node (lf 51133398294605) (lf 9298140910026889052236) (lf 51133398294605) (lf 51133398294605)) (node (lf 139105067245757) (lf 134148204101652) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1564823) (lf 918836589504331834) (lf 1564823) (lf 1564823)) (node (lf 11953940561512599404548) (lf 918836583665713192) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7315693637) (lf 12819185706) (lf 7315693637) (lf 7315693637)) (node (lf 3178761) (lf 111063962566726) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3260753) (lf 990893080339775544) (lf 11208351879)) (node (lf 16174669969) (lf 131954482479200) (lf 16174669969) (lf 16174669969)) (node (lf 1071978770998051014) (lf 8855355988668131672116) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 7718199347) (lf 945830694041583624) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187857) (lf 102265520676922) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651925158) (lf 963849490866536464) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 1116998268757999680) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905775554745) (lf 11408850964) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627475) (lf 13087014952) (lf 12550627475) (lf 12550627475)) (node (lf 139100906021021) (lf 918820091528314908) (lf 139100906021021) (lf 139100906021021)) (node (lf 105181121531399715726983244) (lf 119853210615892) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 1007711) (lf 103365502009386) (lf 1007711) (lf 1007711))) (node (node (lf 1581217) (lf 105564055699520) (lf 1581217) (lf 1581217)) (node (lf 118211393151111) (lf 13825065000) (lf 118211393151111) (lf 118211393151111)) (node (lf 16577781959) (lf 14966898758) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 134154512400466) (lf 3277077) (lf 3277077)))) (node (node (node (lf 5033271307) (lf 3539291) (lf 8117513251714218213436) (lf 5033271307)) (node (lf 102816619585683) (lf 702640713149677584) (lf 102816619585683) (lf 102816619585683)) (node (lf 1513262256589733904) (lf 12214599734) (lf 1513262256589733904) (lf 1513262256589733904)) (node (lf 66528306044981) (lf 134149546344456) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 12013756563) (lf 918841536031588368) (lf 12013756563) (lf 12013756563)) (node (lf 12416639157) (lf 85767544438812) (lf 12416639157) (lf 12416639157)) (node (lf 66526963769429) (lf 131955220676686) (lf 66526963769429) (lf 66526963769429)) (node (lf 9445854497302812229816) (lf 1098969576328445972) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 85837127663781805736280076) (lf 12080930868) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 963856088607408156) (lf 516143) (lf 516143)) (node (lf 1827035) (lf 14966390792) (lf 1827035) (lf 1827035)) (node (lf 1958111) (lf 118759201898546) (lf 1958111) (lf 1958111))) (node (node (lf 127005875298439) (lf 14362894422) (lf 127005875298439) (lf 127005875298439)) (node (lf 129206509478091) (lf 138546787287080) (lf 129206509478091) (lf 129206509478091)) (node (lf 131957033582820) (lf 1564780) (lf 131957033582820) (lf 131957033582820)) (node (lf 3260715) (lf 8117369124431514189862) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335431) (lf 3375425) (lf 882803390747803698) (lf 1335431)) (node (lf 12550791339) (lf 1135019269370642508) (lf 12550791339) (lf 12550791339)) (node (lf 59928551710733) (lf 138550143057966) (lf 59928551710733) (lf 59928551710733)) (node (lf 13429788191944845590604) (lf 1004421477447696454) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 86321394720907) (lf 3244397) (lf 8560280149878373056580) (lf 86321394720907)) (node (lf 93091568025198314593337364) (lf 7084387473004291375120) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 48933972369477) (lf 12483035194) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023543) (lf 118756651761676) (lf 2023543) (lf 2023543))) (node (node (lf 12282159251) (lf 927831143905607708) (lf 12282159251) (lf 12282159251)) (node (lf 138001260109979) (lf 100066027552796) (lf 138001260109979) (lf 138001260109979)) (node (lf 120410684874907) (lf 136355548954736) (lf 120410684874907) (lf 120410684874907)) (node (lf 2072701) (lf 972892974139195412) (lf 2072701) (lf 2072701))) (node (node (lf 188431) (lf 927848737836482614) (lf 188431) (lf 188431)) (node (lf 581699) (lf 98962489376808) (lf 581699) (lf 581699)) (node (lf 1892515) (lf 105015708942356) (lf 1892515) (lf 1892515)) (node (lf 1157563659344281792) (lf 120958896275516) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 13221568645) (lf 3260743) (lf 8560172056890246201400) (lf 13221568645)) (node (lf 11745452175) (lf 138549404860500) (lf 11745452175) (lf 11745452175)) (node (lf 990904631520952460) (lf 112162266251316) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 8855513644349823500462) (lf 1044956072647655516) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5301739535) (lf 3219847) (lf 9003002015344788996178) (lf 5301739535)) (node (lf 93694038668630720082395158) (lf 136349106503696) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51132995510293) (lf 12885688384) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077785) (lf 882782500026875916) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 972878685320429704) (lf 107214597963816) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 68723839311901) (lf 864776896805077020) (lf 68723839311901) (lf 68723839311901)) (node (lf 51133398229021) (lf 9150666036628746534988) (lf 51133398229021) (lf 51133398229021)) (node (lf 141304224522429) (lf 103365233573926) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 8191210140627507527822) (lf 981886984287633466) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 125358017388738) (lf 1080966172666970152) (lf 125358017388738) (lf 125358017388738)) (node (lf 16443547845) (lf 11946156082) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 127556637229126) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13356032135) (lf 3293523) (lf 1098979471933669432) (lf 13356032135)) (node (lf 16174817425) (lf 1117024659922944112) (lf 16174817425) (lf 16174817425)) (node (lf 8781650092016033906830) (lf 1080962874132398132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662515) (lf 93467615510536) (lf 16443662515) (lf 16443662515))) (node (node (lf 9731956873) (lf 702640711203520528) (lf 9731956873) (lf 9731956873)) (node (lf 1515577) (lf 1116971880478834704) (lf 1515577) (lf 1515577)) (node (lf 119311441649815) (lf 113263388508236) (lf 119311441649815) (lf 119311441649815)) (node (lf 141303956283625) (lf 13153894420) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698373275) (lf 878300895061114926) (lf 14698373275) (lf 14698373275)) (node (lf 12953559197) (lf 927827290783072284) (lf 12953559197) (lf 12953559197)) (node (lf 139103053766813) (lf 1117024657037197396) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105595) (lf 115460130095146) (lf 2105595) (lf 2105595))) (node (node (lf 352291) (lf 1080969474624847936) (lf 352291) (lf 352291)) (node (lf 1035941177349128326) (lf 786472) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1908841) (lf 14094426194) (lf 1908841) (lf 1908841)) (node (lf 3391773) (lf 134154915053656) (lf 3391773) (lf 3391773)))) (node (node (node (lf 10403029131) (lf 3408225) (lf 9002983988851651575868) (lf 10403029131)) (node (lf 8929061901273753084066) (lf 837748699420753936) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 50033618231379) (lf 9150503894947532996662) (lf 50033618231379) (lf 50033618231379)) (node (lf 112434676557187077582389332) (lf 8560117987306438590472) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 29139004465157) (lf 963877532305375248) (lf 29139004465157) (lf 29139004465157)) (node (lf 12953526453) (lf 1080949679992406044) (lf 12953526453) (lf 12953526453)) (node (lf 1549304248956297300) (lf 14630469716) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2056315) (lf 990893079265738772) (lf 2056315) (lf 2056315))) (node (node (lf 121508719730843) (lf 927848737702264884) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564847) (lf 8855419025868775440412) (lf 1564847) (lf 1564847)) (node (lf 106390194929471084095537184) (lf 76972189450252) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658067577) (lf 134152364916786) (lf 8658067577) (lf 8658067577))) (node (node (lf 1035927981061849222) (lf 16107462768) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129207314800843) (lf 138546787385384) (lf 129207314800843) (lf 129207314800843)) (node (lf 1925227) (lf 16375513183) (lf 1925227) (lf 1925227)) (node (lf 3506479) (lf 8560118003799113007142) (lf 3506479) (lf 3506479)))))))
set_option maxRecDepth 524288 in
private def p35073 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3bd2778c4bb096e3bc2779d2071de6130c8015207895e12ac77852058a8e4772901c14902e94806257908ea3ff130c2579090a3fb05748fdc0c3037d47e63c4857323ee11fc4388873119e231443e8865231a065426947e390561f8a8eec1cd23b947de0a6870908fe14328fac1d5026d47ce3888324a3e313dc2798bf8878b00fc1e251ef8af2140a740c5d10bf13966317862d0b55393e1be811b05a91b1e2b78789231a1b1c726c881116b22dc45a49438ade071c2a3857e921b24344a3895712860cc48ee4e479c9a393c0b6816f1c8d393e72c81691c9d394e2e885f49c9b394c726816b1d013b2e20b84311d9547b678c909d094642528f5cf33214612b485f51e98ec21da43a151e7873a00ec08491930771125e3348496a3cb05440518186a3c71e543a251e18af231bc8e886b509d5402677b9009095a401a8efcf0d20f212b4836449781f6125a8eec56f0f2215fc8ab83888a17052c23f850aa3b70ea430885aa878f01041e3432786f60c9a8ecc1a3035a04da3fdc81d0ff5475e0d581b9026d47568e491d3839e06b40c551d180a607fa8e7c5770af2124a8e6c5d90baa1dea8e5c21f064909a60f08268a393073c09b51c78e220c9a8e2d1c51dca129477451c5897e12b47e8514d8f2a45328e1c797073147061d584968bd7171402385eb237f01b48dec8970f7f21ec3df51bb82360b6a8dcc1e30ba207ea8dbc37903ae0d741cc51b5817a08ea8d9c58d03e61ed4448432986f60ca28d8c37b0e220ca28d7c153031946b63bf86750e5946ae8d28eb8a35318ec31b85aa9d8b132427e43b5873a0ed275cc1df00ea087220aceb9082a3af420b8ed0882b3ae476284151d7d3b262d983b89d8b106c75ccec91d8a10b475c5085884a104c84251a78c0a077c03a9183043a469688387c4a3471da43af86faa343047427450fd8742181c87e919c883b107420c90a0a33f068c0d68138a33b077c03c821ca33716dc1dd5199886216dc302839d03be01d401c821d0fe60eea41ac87b10691f6643d87d8a32f1934325877aa32b1d0434b5193906e1f6e40e87daa32316642cd871c98df176c637518f820205d20fac76f0ed607d4126518d89ee15fa8c5c7970e8d46263138377017a08e28c3c785070d46161ce84230b6e0eda8c1c075113d46068af87930ef545fe1d3857b0af20f8a8bec6db0dda1dea8bdc4bb0211200645e8800a2f307548bbc0c901cd45d67c182031e8105067d985b51f6904f609e81a5028145ce07d849a85870dd41615171806a0edc034916f8f7220ba8a9c37122a545b601a83b683fb078c02f824503f945ae1638c6ea2d3020c201516782aa05442014ac388e6119c5615165903e1ff646787fca2c706a40dd80e6a2c321fc3efc8c50fbd457e386870b0b5545760f181fc98df078c637515b8e1e157c3a3445b8af6034c22d51598106101a8abc82711072214441515586ea0b9c8a9c1cd07154546384814d0621453e1bd8719229b18b43bd514b8aee0dec38d877aa29319a407d8280832319642d586ab0d31063e0c781a3032144e62c691390c3d451e2e4804d07a145160ea80e6a28702242cf859d0b32089c0ab802c8f7322fc3dc5141808e01b237ec7110ef51be637e87610df144fe3ca8742a27b1c8c219861e913f00c421580d9012d1eae41886470f56227c30d513b8f4620b289cc89b117a221a89bc72309821a0a89ac6050c3544ce0e7813aa2630edc30f912f906244b6458889ea2571c9434151278b8a191c2f447f3a24e1fca3d6c7ad11561a0a894c6b9024e0b62422c845224f22f441651258036004c03951238b7200ec26183ba878f10ec1e351218cce1c6c141511f895e03b4085511d8d72049c274511b838e06842bf87e5119e21f288cc3a30ca603b424447d7914a1f5a88bc845117a1f1288ac6d30dbe1dea1e1c0410785444e0b5843301394446367880b119e22ca887c70f0a4d44262088006a2031b64375877a8c430ea4880461d8ba20b3402d81fe8b0318842c0861ca203184404684048fd716ac31f865b0ef51d2e88487ea88b718f422d43c1874a0f023a4c7490ebe1d2a003c00700064402886c11b05ee04da3f6c57b08b51ed63da87ec908321ec42050f9a1f21fca885c8bd108920e61d283c68f471e8c41c5109917a224a87bc3a521ed441e45e87f2a20b20ec4235103823a06fa42ec7ad10b900060038001112b17141e747a78f4e225241dc7a71075440630183f0a1ff0e941e250fd87e21ec63d887f8a1f7211487cc8bd113543de2df83c6909b08b47ca47b18f62213287ac7870d9543ce74c85bd1d4543c645e87ea8feb22c43fa50ef8b8e17aa876c121024a00b2875c123023e00b2874c119022e00b2873c70f02aa149a637c05f03fd1a762bb83f508b50e261b883888d2f1a742c98696975f31bc17782e105da2eba637d0e718de0b8c5e850e785ca0bc45d24adb95be2b6c27a8ad6a1cb05440aa8406a1c7069c0d7818ca1c3078c2cd82790401437e86f90e121c63e9286fd0df052e0a247bf50e3851a3db2870cf8121bf3e4c1488f6aa1bb339c2398ab2a1b734642378abca1b311b42318cf4a1af015c02d81bea19f010486750d5893e12c479050d3a1a643540188e8aa1ab3944869c033006e3922868d0d11d9e10bc86050d1886210b476650cf886e0f1a866c1cd070d) (ReplayFast.packedGroup 6 0x4a0e01c809aa503183c113527f8e320ca293ec149066205da926c33f2499025619c8094a4f71dc41265279842a462293bc707062549d62df90fea20715e488152738f0a49c61c4872f24df2294410526d8e1e49ae0aa9242a4d301041e05267836a04da932c70907ce143a931c2210c25498638d852aa4bf02a4050802c8d4b15ac29440958e0e05241b9854d0f06071c2b7887d10fe20443ef88a506260c440ba81770e5e1cb489e80750c0a195407580950c36226c88388010fd2086c13486a50c52222a92ec11b05b1496e43887dc8fc71f8c4655259829a143a92bc1a7036a04e292ac5d124a7014c8ae52518c66193a927c5d122b949363c28388a497176c1f05249835e039a923c14b0a824916382850ea4870fd4294524187ea057c38d8528a47f07143c78388a47b1e441c4523ba2c205da91cc13d246f046c1835235845a111a919c5bb0bf148c60578446a45f0144039522d8c5608ea915c5d123a148662e785f8a42b217441951fd914a223a8fcc8a510fd47de0568188a3db181475c91e18ff61f9a8e5c44708820fd42b351bb911621f2028c04f00a206fa8dac7af0fc9466e0d0888ca31b18c422e51878b7248528bdc1eb1e7945c6318864ea2db1e0c2a6857ea2ab39442578e76a29b03ec3348282a27b1cb42da872e84970dfc125511b8ade446a898c39d226144de0f191e0a2271a848fc46c789ee1b1a87ec37d237543361ce91709d933bd48f6450b8ae2142a46ac03322f5234e3c4918c91a300dc88948cf8b6a44da466c5b5227923161bd9218918715dc8fe48bf8ae247da20ec41f083922f601a8ec8916f1c348a648b180f243f2455c3772369229e1bf91ca912b0dc48c34885873a466a43dc39d22d921d61cf889487a31e448aa438b86e20e2a11cc377047108760ef821c8437077c10d43cd873e0f321bac39f07a10b161ba82c483e707740f941f183ba07c211dc377047508de1bb823687e30e841f842c186ea0b0215fc375057d09ae0f0826a90570dc4866438786e20e1a1c2c37107090e0e1b88382876f0e741db43b3873a0eca1ddc39d0775121e1d18486879f0e7c1e743d3873e0f4a242c3a30909122e1d1848a8a1f15c428745098ae21422414c82b1051068644281a08fc322143f0481d910a21d23e7c8850f9d003e40e800e9037207440d47cd903a1f323e0c81d0f81201640e88048f5f21ec3d747cb90f61f2a42fc87b10bd01ee453807a8fe3229c3f84863916e218a404c8b71011219e45b8866914b23144614873918a21ca409c8c51025222e467888a8f67233c3d94871919e21c2408c8cf1021202e467880a912322944554879914a21e2437c8a510dd21564588854909322c44244819916220623e3c8b10f8d21b645f886c90a722fc42947e9917a1fa23d0c8bd0f41216645e88588ebb23543ae488f91a21d72446c8d30eb9222e466875c8b1b22342c6488991161632443c8890b191fa6443858c8fcf22442c647e5911e16320d0c7e903411f0e3f381a08f671f940d0407b8f8601ea007c7b3001d1ebe3d7800e8f531ea400747a58f4a003a3d0c7a1001d47ce223840686230dcc188431386e60c4a286c5710a19133e2b984ce89a715cc26944d18ae6134226ac57309a90fbe1d083ee87e70e841f943ed87420fb2244c3a3091115fe2b7857ea1ab12e486a5005839a40128edc37b23e50f161d283c4a21f15dc88751c386f2470a8e8c1e323a10f1e1d283c6a34315e48d051c783ca476a8dbc37b238d467617f91b6a2d7176c8b551538f22454a0fac6072339033e06781f4a2cf0ea48b35169875245a28b9c66922e545661d49158a2470e74891512183ce44828a8c37322a1451e1cf914687870e941e152298b7a43fa873c55f21cd09361bf824c88bf15ec22f50cf8752433a291c5770a450efe1d283be88130ea420444038752100a200c3a9080111662bd845888af15ec22b445d8af6117216bc37d05ad0b6e1be82da85bb0df416e44938756124a195c37b06550c961bd832486470dec19141ff83c607fa0fdc1e303f508060f1820084fb079c13e428183ce0a0224dc3ab093512561d5849483f3078c0fc43e1874e0f82276c57909d913ae2bc84ea89d315e427442d586fa0b5216cc37d05b10a160f3828484ff079c13f428383ce0a0a113c1e5044d0f8e1d383e287bf0e9c1ef43db874e0f6a1eec3a707b910161d48404880f0ea4203449987561262272c57909c9139e2bc84e687330de41cc52278c621a72295c5770a55149e2bb85268a4b15dc29245298aee14a2872c3a921c948361d3920ca40f0bf490351cf8756473a88ec579223945260f39148a2530df4894461d83c61872912cf8309863e4a0fec5db03f93bde7788ef72447402c25c9006a44315148ee521f80760ee290ed1930771486e2cd86948fdf22dc3f751e1823a478409c480f901e21a64428868901b22dc4065219843e0c8a90bc153030d485634083b9242720d4456500981d6479a779cef3201148463ec88aca41f17642e886f484971dec12581bea41b017c2ed83e2a417079c388870b0509032e06780cb00590ee61ce83b8a4131674010915ca40f0df4357811b05b140162b787910afd2b0e2368ac29deb3bd425084bb096e3c3a801c33124093bd677a84af09563c4277acf1f0986423224bc3ab092d3bc677890050986)) (q (ReplayFast.packedGroup 6 0x4e249c78dd91bee17fc20b85b726b54eee41b8df7084622129dcc22d1b014ed66c08dbd05be08b46e482ab051236c415c837b06fa3084185822b1b6d38de6db938f186316442d086928f8716dc9c4938f1bb217fc20b861e80f701ec3e1485fa6a64ed46e78d811bbe30c4143885f1bfa0a9c6cc8e37095a36646e4822b1b6e37dc30293b788464d6e01d837b06f20eec41b88310fb644b4085861f067e323e19c8c8e90bf37dc9a98ddf276a360461882871b9e4edc6cc837b06fa0a14074801d10be44ac9ad485f8956194c1ce88a9115a224442c8487098e4ee442f8df6a77336c40ee85ff0b3216341f085c91ba94ede6fb93b7273e36629dbcd990b424d4c6ef84ab0ca60a1c42f88ad276e1a0a42fc65310bd4ede392935b845a3722618d3531bbe373c1bd837d06fe0de413e827f01d2008c6cc86510b42197c1138dfd1b6e30c49db836d030a4d6c6f587231bed4ede6fe8ddf1b9e366438f935b9bee18149ad885f906a217c2059122a6b722849ad485f895a217c41a84892246141420b91591bb130c66fe8ddf1b9e36646e493b7186237da9dbc76f0ece1d12618c4c300760dec1bc829b0e4a44ac6188c3d115a0cc49bf53b59b9e16dc6fb53b386ca0ad29d8c015004602e29d7c3bb225e186a9abc59326ad38de0748e36a75b0dec1be865f054a09fa895c4af0ca644aa9c7c37b06fe4e3a9c0c37f06f209829b9c047273136c69b98db10ef21d9c9c0864f06fe0de488453ab80d646f42f45109815e0982000c44b2212441400053a98b8a17a26d8cdb127024cb43bc876706fe0de48b1864f04c14e9e00890fea74b0dfc1bc916304c14dde32e91c0a6e736c49b99376a747168411353a18dca17ca71bc0ed06f60df49a982850cbe38da9cfc0eb01da36f49a98ddea73b45bc1dc539b90821f928f0c60723c207d29c5cdf10b66373a9bbd37727154e6622583ce990b0b9c64253978a22124a9cac4c320114e4e3608c4ca723168434a538ba71637c29c7c081044d4e3603a8096a7171de43b38dcf1bee193c323842319d14e261bd837f270f18440468226a6ef36c41be837f26ee163c0fd53858822186a9c1c6050fd14e069b98db0a6ff1f64085537d8c0e0fc29bbd3771b612356075829326f2484446a53798b620a4c9bc458786ea161c243537b890e20fe42e883e8f4b20ec3d253798caa4d829bbc37d06fe20e400881f8a5cf4b9c67a846515754dd62ed805f04014dce1be837f23714dc62c983c4a6df006c05c52a1a54205d29b6c5c507994dae2889158a6d3135c9b3c05507c14d9603c860707e54d8e03b889e99570cc419f8caaa6c31afc25d8680a6bf191c30d535d8b7e0f1a9adc4230c3d4d6632e8692a6af166c2fc53558b7a0efa9a9c37b06fa4d4607d866905094d3e01f8838a69b08b415a43c38b7a0f0a9a5c7e10ffd4d2608492110d014d1e32f827ea68b0cc4618534380ea026a586c6051d712c2e5868b0b06662c629a0c5c5267f011c1ba533d89ae4cee2e783e0a673195c0788486a66f09a440187d902114cd62778138a66716fc1e2533197320b9c61b532f8b7a0f12996c37d06fe4cae02981f8a6530cf444a488b86e61c1c4455327a64e30cc1998c2aa64f0cdc19e8c8ca64b4c949938cf508d62aea993c47308ce2ad2992cabd19ee11a468c52898cce4a22397c7070e5d4c8e3d087d102114c860d6852aa63f047409c531d810e01f4220531b82be1c6c29352d18f064b4298cc0c3018a00b298bc151029e4c56038806f00594c4e0a4870706214c461aa91b0a61f1adc16e530d8d4e0454162530b8a9a05da984c80d10294c1e2a68bf6a1d743ac016826f05b133e668f846719f14c162338b50a477071c0a58535247615fa746c16d02de3a32981c12709d94c0635086caa10b421420a40f581f203d40df52ff8a92152c2988b80a1a3434484b52fd8a92152c2a18b74a5f70bfc09b52f982a60d3c0c352f786f6054c0df52f582a60ca2979cd4b08d22b7a978c63d01a61172909d2130cfd4b2e08a92caa5df11cc68d52ed8626204e4098820a52f0d5c94b523d839a48f2975c70924b149b62ad926ca5d3346c55f846919f14b9e230846f15694b8e9718ae915d611b456552e582a646da971d2e308de11cc69f52e39ad211c469d45fd829614ec8c745fb8bf6163c2fe529b82a64a6a96fd2df02b209f20f9c04503e54b7e8a492df04fd4b86382872ea57b4af40ba52df8cce149a890c76922420b6296ec26305b94b6e16a86b305054b661329150a5af20448a852d5824e13aa969c11d09d54b462bf91f90e594b3e1d583a90a494b360a9818aa5971a9c16152c987ea4b0a963c67d02023cca962c159037d4b0e3af8763258314a495fc1af0fd94af63f08816a5770dcc40887b30622043c13182d8a573052c28652b78f9a20da95ac7af0ff14ace3d3882ea5170dec94552b1a0fe3c1c2619064a55f00fc1e052438e1e490a956c11b02754aae0af8326a55316442d08698a54f16ec34c52a587124a8e0bb92a18fc2209a94fc14f030d4a7608e84eca537087c8d85277829249da94cc14f02a200b293bc33924ed4a5e0a991b0a52b16fc34c52938ec21da43a352918c3e46be3e688a2831b02dc8d7818d0e8e0544386928f844e08ba946c6b10ef54a2e38a83272513198c3bd52878c5608e2942d0e508bd) (q (ReplayFast.packedGroup 6 0x33e667c8d1a880715dc2bd84030802004c2c88838a6d722d436753618af215dc8b9535f80361022908d2110d054a1e0609286a6b70b6c13f53378af233f28c9d193020921b6436882ea60b34242348cf0a56703b432991b48f771f1c3dd52718f1e0e12925c1cd0f221c14299833d26524926937872ca3db19748e75173875645ca8f0c05507b946ce5ba91558a662db28a0c71b02be0ca2895c7850e0a49c2879c5b7275d3ede02f924a9eb715bc2a2867311a639343654e3786a246da4f8d3051691233e3cc86fa8dfb1e5437e48ada56617a242ec1a32491216e2d89360909f1744457484b9cc20a4c72847b986122c321e5c03f079639da2c6c5cf07bd0f2e71b84af0ca603b4240803f005e00541d183cb0b36170c73a85b50f723994425884f090e216c42e8859109222a44678e71086a39ac30186150b1a112c0ee8e690bb63972427c4af0ca603b401f802f0022131c4f888a9115a442c3ec911f02d639c421a884e93e3131c01f802f0022233c0848e710fa210d4885884f9cd61854224844b07ba39a2425c5b5050e0a4c730828306120c5472f81df23d90f2e01f8e750b6a38dc257865301da120401f802f00220e8c7ad90f31ce210d473580771f6e1854427884b1092217424384c707c227c4734800f07962222879c4af01da05ac46688a10fb204127dbc44908960f7c7344f5b805e38dc01f86051cbe16d43dc82291cc938de01f8e50890312041df4d6d8f321bcc606c7710c9d283638785228bc318442034481808200fc1d685bf077a16f42f0848122a91a06215935e89030044009802f09021a045064c0b847a4572506c4af1d4d1a060088013005e120425484a3095e3fa47f58fe51fbe37f470085910b5a163c3408fcd080e101428c8a0d0412081c7c98f5103fe457416680d3181528362158bd48d034d8c3e688a30d0117b603b841f012d120677584811ca1122e099812d037d12062d6858f1d1612047768eef0b22163c25084a71dc63b9c7748407080a14642828c0d0892194c2c78a0d0bda226c24588a0981b36746cc8209040e3b6c76a81ff22ba090c1668c0b826606fa506c4491126225c245c7a310b21f2c3e98ee107c2131c605848a8bdb16b421586470b0219cc2f649e78ac605542b5489f8ac615ac44cc1550a551fee004889e8903120477647a588260fc2240c4812216226c3404481883e180c03b83a30c2a0fcc224847f09020f7c77085c5008e0dd44f387a48d03180c32393848bc335b42f08e8b181a3bb230ac0770c0638da2f0c02f002a004c00890f30bc239246068e748bc3164c2d6858f0bc218542c78c0d0d011f4e2e28047079d1a0632980ed1efa0a4c3e986808fcf17149b947d3840e3d3c0ff82b7266d18562c786150412081c6068f91115e3d3a3dcc29b225605a445687d9223d18562c785ad0ca603b42c9859107461ee4143829b05320a0414187d31086218444c84870912131c28283e1080e1fec2e28047079e17a44f88ce107ce1f9c30a8fca8ff70c247c28f971f823edc1638315083e3d0c7ad8a0d0b8e47823e9c309056e1fec3da81f30fa60b1c7c88f81161a0c547aa47d386123d3c5868f3f062a3ce23dcc58f01da1a06632865301da121c26383e102121f4c3dc8c0d22823f022f0c5e10746194c8d98ea526b61a02457c2c703fd1a0632988af0d0244ac3608e971d2a0a8c621535b8746194c8d980ed18414c0e388874483e7171c0f951b3850e0a6c14c828105063a9474b8e95056e0b1c18a8e8f1d2207742e38207008a18148d945e18bc24a961498e928bc3194c07683a317b2081c7478e931d4a07fc8ae81e1056e08f41348e911002201430288a90fce178434050f39d4e30347f54e37883e0fc26dec2c7050135b67f38c0d21e531964308c218fb60422606c42b19c1302e006889e980f04742734c0388620eda58dc7690ec22c16348874491631ae4981485f8446056c191481985521ba48ca4803838a4a923eac0f10cae12223e1c4170c06187a328c0eb02050dbe374869682cf20a445d416590be36f46e78d81276a370c9dc81651b3200ec0b384ad098612fc25c8ddf1bfa37ac6f2865d0dd21a6434b85ad0b221c7c9c785831bee36dc6ec8605082e44c20b3cdc9051e373c6d8837b06fa0dfc1b78db70616300c0b38c2086df372414780eb26b5059e0f58b9082cb36641438dc91b8636f40d481b101d600ec159816502c6062c18181030faa059c89688190e3e37dc3e18db706160d0a0b3ce371bee16dc01d80eb073a36c40ee830b0c0a059c349858f0b2216ec6f885c706de195c6ef85831bb2105c03c81f511621fe422487af008601341ef8dd48b0710e49b5436f84d620143f34167807603ac328865d04d6377c40184ad26fd0596336803b1b92370c2c184ad0972377c6f2865d0dd205946db9389271e37646fb85ff0b22105c2db86930e3e44c20b2cdb106f60df41bf830b02ca2c1458d81eb15dd05961858db106f60df41bf837902ce05941b78c071816303415e8c638f161b2c45d882907150dbe6f28dc31ada36c41bd837d06f208cc1b78c6318ca1e2c09a838b174635cc4118207116a1b421b7cdb106de0aec0f581a1104e0dec1bc8bb317824ede3c5838a8b0703ac14393bb0b16160c6fb93b71b914eee6e4828701d64d6c6db830b007609ac40293baa6b7) (ReplayFast.packedGroup 6 0x16cc43d421b80ea181410d527d89720ee291dc5b9077148462888406a3671ae496a51278b761b94740506f8b9617343bd4f5b8cbe0a9434c4c0b8ba2302a762c5bd269d391627b8f5a9c7b1a8c1614e39843e450271acd11157211a46794e3182aa149a711c2991ced385602e83dc9b1f06b40d281889afb18242044d798ba60f7a6adc059037d3526773828f1eed351625e84c31e6133c69448282984f15ec06481be901f045435382e104ca134c40792ca97e7078c1d385db22bd2fbe29a857e8837106c216841720dd106e833841b20c12de6197833116292d8e132829e96c3184404685610abe101a5afc6350b552b760458519080d2b3e3b1876b0e852a1e3c986f29187075446193150aee4b12510c1d3073121be87481368f7f2d842338b78899b071c0bb43eb838a49f2134c65504d1003e1498dc0800348340d581b3001e0fac00084cd1b1e36748e787bf0312177c6ce8e3902d61ddc3b2857b16de2d7c327846716e11efe3bb87650af6177c9c28e2510de38f2266c3eb23da48343bb87650af6177c26687bf1c6236749c291cf1c4638d4437c64f0896191c6a447bfa41a177c2648cf0899b4834266849d099215e49e644cd8a5a00048f681ab036636346ce816b239e0624a03400180020fae6ce83eb001e133451087bf26c221bc0768de2912f0a94140486fa6c2473c2d9803b077220bc3d3883310de36d490693dd23ce0a1c44b8ec50bce191c71a4897837206ac44b47bfa41a28841f591cf0b6600ec1dc882d10b2370407591ed0f7d28860078de8912f1af49ff813a8f7f378c26492108a0f0be409d44cd801e4fc21f5c3eb23da384a1f5cd9d241a003c70a84c9239e4cda03dc65f0d29003e03d8dd3001e48343bb87650af6177c51080471b3a473c01983eb0b5e193c8938647112e35246ad87bf08d201aa1f5cd9d144216fc999800f23da473c90681bd035606cc28380e7150e112c26693850312365c1f58e44899b13346c54a878af62b3c06c8d848a0f15dc2bd83c727a23914715850727ad28866ce9333241a473c2ef8d7d27d6191c0de81ab0af635246ad844b08d235e456e93d101cd221e5f78bf108ce2fca266c0d9150d0fa68d98b6e801f01ec0de81ab036613346ce91cf07d2003c6e9933301ce371c5108d851aee1ba415480d9232a0624539400f80f6374c000cd9d239e47b490693d1266637ec2d78de31bba35dc0768001001d0fa603d91ed241a06ac0d991cf110e374c6f193d126ba37746f7818b07d22d8a443c1ab0366061c0de8dd31b9a361499981691aee039c9bf44cd8412374c9998d7680f7309c266940100f636742d991cf007603b41dc88370fb637346c28295110d309ea00807b0b6636146ce8037239e03b41dc88370fb60414510c57702c64dcc51044cda80201ec2d98dc70dd236748e7803b01da0ee441b87db099a0aa48ca8105144336140b58dee899b371c6ce803b0b66473c1dc88370fb65004374807b1b6a1334076803b1b0a373405f888782d2042a03dd40100f637ea3eac789247501ee4438d9d0dd2024403d8a20899b0a9461343e99bde05b46e640bf9b820a3c6e6407ba41a4f7401d85b3239e0ee441687a3008e0dd426687d3106e1f043ed885901da36d41cf856d23ce04140348287038602fc6b58c271b82078432b87d50f421fa49c183e9029601ea613c76d0366197c16393f9050209fc1c6801d2805288609a8d76910f36d44438dc704124fdc6bb4887a41a16cc4438d9d00760ee441787a7224d221e8e78d9c89074cc461343eb82d64dfa007c047073e4f742bc85770af6112c5108d431a8a1f4c24188431076003c1f58886a81b112c677540b8b26502600a90fea7874d749e154078afa2dba9ffc76d0366014c16388af060e07e42cd827f071a4ffaa02c21f2621500e0fc93ff847a0ca28e7d1cf27fe374c2618e00a7ff4ffca00d1ed1bc54ffe8e784ad1ba5473e9ff85930b7e473c70084af1bc54ffe1e2920d037a06ac2bd85df27fe0f1c9c293eb01ce35dc6c28ddd27fa37ea9ffd3ff1bde12a46f153ffa3da37bc2608e00a7fb0364225864715a548362bc857b24194fee9d383dca7f30b1c1835335835606e499a53f780a64fca9fac0ed094604229f9c03d01c201ca9f8c1b9035604e29f7c2c70502007445753ed81da12bc08453eb8eee1d9432750f18af215ec1ed47b7a1e21eda9eec5790af64f729f4c04121fd4f462bb857b086e45a23d5c7ab076d33c63bb87650af215ec678864f27a14e0e0ef85af2705141e71585071c694f9e2a0854d1aad4f96196822ea793112c9e453e3a77a375a9f0c1630acd07c62e38045040e07c29efc5b3076d4f762e385c5241b36d49068dd6a7b707343c8838b22ae401295bd2b7076d4f665a985351a354f5e2258d44a7ab15dc29d85471a694f4e9a192b711094f462bc8d0908ce342a9e7c4c9279b15f46aa53cb887245a29e4c04d0b920f3a908c657090d447e3299211223d2d8e2bb857b0896141c5b153c78f52212430a517f80aa45fa9e2c5c30fd14f0e3b687650aee10ec2b18565030a1d129e0d1d7277f1ba48f753bd8af215ec8f047ad8f5a20ca610cc21106d35662bb8b751ab214d46ae53bb85f20e629dcc5770af64ed6046861108114ebe32f8282a71f1f5c41983b4a70b10d4201537f81b229ca9b9c7410acd)))) (q (q (ReplayFast.packedGroup 6 0x1e3c1c554e988ce337aa73c467196d53963b187710d1a1bd2a71c68d0ded53860d281b501cd32be6578333067e2cba657ccaf06622e1aa6fc0af08814b76382814b0a821432659d2dd053d2e2e1b3876b0ec61d14a61868923512cce5c58333067e2cca5c5cb8b066232caa26d44d05692d8e4048b62a9bb0dac8ad54db8cfa4b42558ca6d156142263bc87770c16089ca5a8085037d421671e831183320c4220ec67309ee15149684415882a421420e8433085e4222a6cc469196d535e0b386cca827059ca094a8f95620d0454754d5a29a22c254fc36b0ed61d8c2b0874694db29b45378339153d2d1619a83371689223e29b888e94db0ccc19f8a6c9aa311946a854d38cea1dfc0e482ef265253460b39300a99f0d3419454cd82a60d4c193549f8ed6527ca618e58a99703ec24c54c9a92e13b2a63d2e7156552a608d94a8a89b0d34a26548f84da523c19354c58d460ba4a0e54c386ce2c1254cc361231529ae54c833d067e29aa54cca7d06762a623f5c60b0fd501861eb80608d8f19e436354c1802e009405c536f80224dbaa5fc605226152f61b281868fc71dac3b887e2a977099495e54b9866a3232a5bd4b720b547ee3bc8777294a52d48fd54b79d6610c481f54b58112529231fc59f0b4a18faa59c78b070d30ee1d38c3aa9632cfc648833919b1329e1988ca6a95f0ccc59454ad8c2e432a1f1c5d307c552ae77682931ef9324e32f828098770ea4a3e8b418192116258bcb171876324c19a8b4099ab1e243c58cd496cb118c5b2541d8f165072a54c05b0809529e6278c490a66311aa52c60b044d528e29a854719fd51ce2dd9472a943174c1ed54858b1e521266dccdb16820ce4649549f86ce1a248f14b35865e0cec19e8b34a93b0c9c113549389ea32eaa42c5910c7d4f5e2aa85411a694a8e19e93d6985f071419d92a329092c5ea498b17066230baa49c33b065e2cc2a3ec59d28f910163bc876b0eee1d8ca49407f8c12101203ec07f00fa06faa4dc01100260352a4cc0f7062e09f2a4bc05907bd52562ad8acea8074e0ca015493a39a0802a48c5a90931523e0d682d8a37715bc8dd8bee995b1c146564c538a9214cc62951ad8cea1e248d6511b8a6a052c88d51618a9a4584985548d83965062a45c33b0bf952262e585f6a90f007c1ef5485838a0cec1c3427185ee09c2a29c54528a550ee177943a912b071419f889502ce51c2a41c59b0b4218fa447c57524ca1c244475481904e1f848c752ab84ea4aaaa3fc2d905ae048c8ae41758aa605d2a3ac77f038e51d2a3ec5a30c7d51ee0a48335231d51e60f181e705ad51de72686cca8eb0d042a68675235b46b42bf488f90e6223a95ed29b0672052495e54738b9617ca5afc63916bd51c63bf86730d9551be093946f11613c96792849f1e2d51be33482dca8db13a4272812507bd51ae1d583a709c951a60f383ab0cd216aaa33c7630ee2047428086f30cba13a2138c27124b9519614d8fde8e9f0a4c7bb46d18e12053428646cd8da21d3c366546385524652a30c3330e0e517e339872ca8bb071c537545b8ab614a2a2cc6790cea2fda8d6c88110fe22d445286cb0ea646b2a2bc4331d75510e275944309c951566918d070cf2313a6a0cd410cf231623f1c52b035a13b20bac72d0fc605d2970c67d189947f68fe92e0a8a70cf441554518046007406a544f84da44a2269c12705b9045608a84d2a2c345842bf54499dd651247f4544d850a0ac2a25c05508b151261498f7aa88f1e0c2a2857ea88b153419f882aa887048424c5441835a0b729ffc5290a4605648e053a9808e4ffc9d4543f81ee06faa1ec7290e4a4162a1dc33b105521be2cb859510dd50e60af8157093150de09382daa2234444986541581ee5052a1ac1c5067e2252a19c8731041064e07a849882f71bc42fd417982f2064c0bd4b058ed61d8c58254318a5a111aa17c05b03fd50b618285faa85710ec1e0542985263b5aa13cfc31dc20a4c7b85425a29a0b727e5cfb31d4a10647e553d5a7aa3ecc2128ea4a847156c3a1542182be0caaa0fc05f22b91d2e3a585e89097212c73b4ad395a62b9c2308ac8a83b0e1ca0dc1670d9d50663518e44a82f017426f83e0a82b0c5c1414f359e2a351479a54138efe19d436554119daa503e1498f3aa80f105c43d4885a25e2212a01c135025213aa8abc0331ccd20ae802915710554ffe8de806aa3771c248dd449b81ea126a9b5c1011dd5027635186ce81332204351936a800702740018098a2df00d48b753eb80aa16328b7c06b22de21ea9ebc67505de40d274dce9b1f52107c74c4e9b8862105c74d53d5884610ac74c53d1a14e42d420c8ed2a79b03cc140538380aa0f7a456c8ad076d026e085800d013522be2c9858f058e22bc00e8284a6ff053c07e511f895e447a8f9c60923e544c62db9130980700e46014e458efe3912340c5af0d014c2e0e3930aa69f0bdc95652c78aa64b1a889c4f522252fbe0e38beea66316cc90f46fd86f61bf23e1c5b70f854bee0eb92faa4cb0534932450b8a76142a469c56f11a54c4e2a893d483e7081c0f9529b86724c4a935c355253549360e2924ca487156c92148bd8aba49aa1cec39d117920ae3c8882aa5ab03248c6519d8f2e4672873c57721cd271e96a9331138e0cc449a533186660cfc48952d59362279419c8914a58b) (q (ReplayFast.packedGroup 6 0x1deaa68c2a90dce46528acc1c90f1653441c54611a2b21c643088328a45b030491655a78c5607ac45555a58fbe20841c155a38d561aa42d5559f8f26075c182836107310c063cd83012b3d414e8239053095640eaad0c3030bf5445e17e90fc8bdb17b488b8614ab3f0d6c51054298f261d0a952d2a51d15381ea148f52804b00942034d879b0e1094703559d8d0a2a1aacdc6ad09d51246248852aa7a710c49e95599808248a2acbc3db294256562eb877aab2741bc2f95581a64e5602ac8d19f0311563e2f29448ab1b078c126558b802e007c039558998962a442358c40a4f749ec16e405980b20f72ac3c1c9071156162c990feab070d940c75581998a0cbc652557f823604daabec1c929ad424684f84a9212155ee2c79579aade115aabbc65d0925521e2cf9486aaeb33bc55b846b1a0555ce32f8284aae301cc027805508b955be1f080590fd955b602a8072977f0bcc5df541ba8360e2aab5c36b0e9155a6306840086230d6c17f8a208587208c40f880d10220c44161555f83ae0e62aa4c76b0ebe193aa12c127236644749729424aa3b075c1b091c2aa0b0d9c3a454e5a5220b72a58c70f157104362f885ef22bd041e08d82dc800300046fa4005821a001408350518b9e17da657c33315dd30ee5da8af306622f125e7caf117a60ce45d94b8986662e225bfccaf29612cf62a3852f16791fae2a3852f16fd18fe5fd8bff0a822bf21aec54706b9076668e8cbf067e2d3a0c9c76b0ec61dc43f58bcf03b2075403783672a2a53943a3852d03264ab4128825d187654146bc92d323f631fc827905129ce191c9ed8d18832709743f58771179e01bc0ea80df04a204ac3b1876b06ce1d14344951529ca1de461d95051af218fc461819329ed49f6019927c980716dc60151138a5e444aa37c2232a9133563c38cd4a86f1ae4a3752ab8e364aaa138c6b304e1507e35c9436a5cb176ca0f435786ae4b920c6c561031954563b587630b9654743a24c7faabe545468d84f11a192ea65d48c7f2ad2332263fc2e705e631faab4c2eb18d1559e87e91faaa3b1a44a8e51fba3f65596ab282eb05e6319aab2cc7b05ce330aab1ccf905e6539a7e5cfdb040a3d22757c42b08223aba74dce9b1f953ad675a842308563ab275ad041084a3ad2aaec7890afd530e89783b2a06f104481b547d840a3d2a3f5c25d0fd5450e0458d7c8fd72f3c3b5876306ce530c3a281292aba1d8c037807103aa1de43bb877101c2037c128822f037e51f431f91430fd55456aaf84f72a2955862e585bd0bed557e6808d0509ea33f2aaec63d187654165e783672a0a0384aadc1e5045d556610895578fde208a5dbcaf5176e0cc45e3555597c22f7c2368bd4aaa7022418d80f702c1554623389feaa9f3b2477a84b9093e3c9aaa6c0531d05355e29f854b1aad552e045851f02c12c2659081eb161155260ad94ceaa4f5524a938eeeaa9312ac2618ee4aa8f0d9c8f150d985d22eaa723ce4702de54ca643c1691dd52eee0a5814917752f3e86c8bcf29fd31b663682e705e6321a5e7d0d92a8e0d9c86c822f0ed61d8c3a282a503aa09445e7554783aa5516a708138aa6354c473855438baa07eaaa0cba306622bb28fdcbc517c60ba45d34bcf825a47ec42e8e3695ff2bfc5e74bb995ee0cc45dc553fa3ba2f7a805cef120152ea65f58bc705d22ea2a9ecf911cea080c7a7552b886244c2761c42b08223b0a8d2d183234a086a66bd52b1ce931b666b82eb18d954ee5e68bad05d22ff2a9cc1cd038e2bc2a74d4e919d14df603c937caa6f128c25a90be9e4312ec25984a11e410d762978afa83b307641ae91c2aa6b080c7a855339d46081c74755319fc2081c7a54fd19fa23ba42578fe4aa5f43a48fa552d9f92081c7a2552b9e9e081c7f34f43808a011c7a155299df23c0c2558efa928f03b425691e6921b24344ab81cd128d1fde44887f69d133a247398e5d040a398a744ce890412080c7a651b5a8fe07ea744cf3d040e3e3a743c40d08463a1a742c5b70b663f9a741c5d522b9396e72d84c3095a413272dd043095e40e272bc04d03ba01e48da4e559d06395472b84ab1cb53a0e74184c3095a3a22741ce85095e3a0aa93c4ad1fad54967d88f41040e399aa91ce651f42081c79f55219de6081c8ffcfe923fe3baaa8fcfab1dbe12bc7da551d8d1a17e2a8dcd0319de119c68055198bca346a5dfc5e529ad2bfe5df833115fd54562798d08a1b302bc86c54f7a53a140a86cc25d21b12c163b587630e8a2c143448e58a1b302443b5876304b20d9c11580ab04a21d143a394f718761a3429695152a0a540c67c878b29de27c486c94fd866253f286ccca121b23262a77d4ef19cd545e5e68afd06622ef2a8ac9e913f611b44ff51f197c647c45ec55138c6a45645a0551188c233daa87cbc517b22f7c9028af2aa1b2f8c5ec84f717bd542e7b282071e71532e874813ea30f00ec2619186a52319a4a6540978c0a01d49488096aa1316dc0a055078662270aa82c76b0ec61d14582868916bd540e6608cb508da32faa80c5351a5553fe0ea94e1026d53f60a48802a9f70714a6254f9826e04f408e8502a9ef1dac3b18351228215943a354f59d6a104c82254d78f16535c1c554f38ef21ddca78c0f5092953be86c8d1883271de43bb8192a9db3c842558f12a9cf32fca738cc0a9d7) (ReplayFast.packedGroup 6 0xfb604d856f0c6236846f985bf0b760fb41fa85111a32339c6ff85831c3537fe21186471c3137ce04d8da10cba1dc4a3586350c7237fc2d543ed813616fc2dd8ddb1c2213e47078e190c8e0fb227cd5a9108e214c27c8df29c23026c2df8e1b1c7612e46d74ddb813616fc6dc8e29081a386a6d0c7711bb636826ffc56f13f537b66bf877b0fda1ac41ff85aa9b7310442118e0e9b5b166c2cf83d51bd915d61828260891b056401643b3860604f204dc5750ade33d444e83b3013637fc2b687510ade36b41d58d47091a27ec6808b5f1bda13841ea8d7f0b560ffc22d87ed183206bc0dd80c90a521dec55d8e111a3211c46738db9248634743398d1b0f3632fc0ec9587103e184c3fe92789c2315b42b788b70f3234743398d1a9bdb2d7c22b845d07fe06d4ad985aa9bcf18c4a444dad8ae615bc684889d076636846d687711bb71dac227932109d136b608e8dac9b6719cc6804dad876636841ea83a7113a026c2b784e90ed21ac46d587ed07fe27ec2d54dab835e11442954da78bf2193a6d0c4e709ca06d43b8845c804b00942d54d938c6204343bd43b38ae215bc1d98d1090ab115c22c87710fc706d427643b3ab8621541d987e30756026c2b78d4713f636823f1c5730ade115c26b8d088767369cae18855013615bc6a387e3074e0ecc3f68d93035e29746cac70f0a550eceae188551b4e14941d9809b0ade18c468e855b077e339ca448d949b4f15cc2b78d091bfe1214339856f0a02346a292c5230a4a1dac95f4da382be49826d0c48d16bd3656713840d1c31364e22b87ed09ae0f540d78d7f0a551f8e3f184569aff1c4c38b85aa9aeb18c43f648559b4621541d98dff0ade35d47208d7f1c32108425e8d2c9aff35d41d9809b1b2621541d98d751c82368c6ff856f085235fc6964d759b46026c1df8d951aea15bc6d188551bfe34b46d084bd1b5535d642a8da31c2e35d470d4d959b46369c2108427085236541e18e1a9b4f368c04d83bf10aa369670b84231c85364e8678d929b4715d42b7889d07ea33d26d0c4c30982385a6cdc5711a213646064845c9aff13046d64d478ae615bc6844d338ee2113c276485590aa22762b8856f1a21215e26f8451037d21566ff885510ae144424284ab1c6621e62118b0c90af14442ba856f07ea351c26184ab1b4d21562888dff0aea15bc42a843507ea38446d08d4690ab1214288809b1bfe0efc6d08e1090a3173435885aa890b15bc68043b39bfe37e41d984851ba1155e11e92e4890b12146fc809b077e10d432383ed1bb512166fc809b090a11dc6f68df90c8e37fc2ba856f08ea215c43c85570982366a242cdff1bf20ecc70b8dff113a37e223bc40b084e10ac41c80411b210ece32385b1084613e41f6847710a2214c3d1882f26da448c8c280391afe36946f383b3095612f42b78da3090a38bc21c8ce6890b135c24285710ae610e42888d328ab3215441e42698852365204dc09b1bfe36cc13485592b8a49a413443ed8aea15bc20883ed08ea57364298846913b191c2ba856f084e1c8c23a8853113a1602ae2c6470aea15bc205843708ea214488595a987da376a90ac6311bc31e643274dcb8f321ab43794d838c6255c22acc2690ade36bc934843b1c86130468042698aea15c42b78df91b06191c215847510a2215c885887904d2376c58684351bda1c8c2ac816b1b35371601f956c9b7f1144a4b4db98ae215bc2ae8d109b67026c2de8df29b4312bc6d0409b813637426bac427161b15bc6734801884e386a2c1c4211c8513e62ba856f0846191c23a4485890a0eca23bc5730ade12dc35f83b310da13e2134c5750ae2571204dcdff013620041348d75105e214c416910b0b2216b42ba856f006a48546fc842307da11dc06c8d831bc2160c6ed48018b5a35d401a887b242a4614ae6426984d2121625e84c31b5509a641988791bf2108c2ab8dec813737fc6fc8423013620b48918d9a8137216404d84ab0909026e6fc842322160fb4ad485910aea15bc6ed8de11b36130c891803b106e20cc41787db0f9a21e442984750aae37b42c18d8304d220046e581690536026a400c03b226208a43028db884d3190440091070b1e1c946e582291b72086c5868231061209849298359071a36cc8a68dc51b7e0a6407582b904d1155e2b8856f0aad573621095cca42b12ac90a55a9ab52130c6cd55cd884a1034ae655a981ae16b4ad484231bf148561dc9215090957362c88e431b2a38a42c18e32890b15c42b98653090956a62ba856f08ee56a41d955cb80a6302aae4c08300590206040802cab8f00748e045578e46155a6d1c4c31b450fb62ba85710c060fb29b6c5750ae64db2ae2c07707dd570e2b7857519e955ae2b0956aab37145424c84950d624b4a1f9c60307e501ae018806aa98f1404acd4cdfa98e4b9c673846919bd57069c387ecab7f1a143458b5eab7b0df4357877a8bc302342f055b580be56d2addc3690e9156e62f885ef0b55435e86b8200ab6f05ac88f55b58bb60f7aad9c6b509d556c676f82931edd51562cc85910bf1299e944827e947b51549708c430cea34124c8ca3d1482299c33c8990947b4b8451e867513054b8633992e08cc31994330877aab5f1ac43bd866509d956b625e84c31dd131466988c510cea34baad5c5d103fd11ee23d95a990aa20c232dc65b0cb2))) (q (ReplayFast.packedGroup 6 0x1ab428084e8a5b3087c12652d18ba24b42611c2eb1845364e3c98d92a5a3046ca17521da43a0012269c6b909a54b262889290a587075cabf52bf866e099496c930925954ae636a8502a51b183428b8406a4f3198424c45f38b36164c2f9526f8b7e1a6a930c65d24b7144424c51178d5e445a87cc4f30d9d187e30f90f903e90f5e31883d708b92dfe3cd8b7ea47f535489452198b22168434d4b2783164d740c34b0b96162cd45a28b26a21b02440b250b980763082858c5792519424e9448284a10b203416050478ca603b49a442438486457281dc31705093c963c2814b0a82200a769c331247e05249764ed187f64ffa761c3f50ab618c49604ebf8e22462a75dc58f0b361a6a72dc79b03a60d7c1cc4801866e2002721c5612b750bee17d86af0df5390628984929c53396ca944d419c523b4c2118ec098a331449708d409c774a44458429f90120a7a719c3a51d3538be21484271d7d38a6212842b214d389e3b8954d05b50ab66b882ac917b108c45e4e1b81f2524494c4e19a56e000a70bd03b208e12b477e4e118856108c75d4e0f9d863b3c20990b09bff167c2cb85f49bb70d941174dad83ca56326cdd1b325ca507a14fc2ef067a19d414f4d6586fa047ca1f8d638d5e0b626a3c26f05a934ce2de921899a74a640c34b63812208ba586c1dd008a4c8a45ec42508423b4244ec6e52465225644a8f2d213612b485c48959e4a12e4251909290e7181430f486f96ae34c42a68d2c90cb46bc9a1485783be01d43d048158af215ec23b480b8ba217da403c437008202e2400c2e504ca1c1c33a8801100e0a72400c80b102242123adc265253604045b188148eaf4b9406995b48ea315340e392d08e5714e445f45fd8a764ae22c1c53b0bfa496c45f44e390e6219226fc37f0c761dea246c2a9027511de2e783da82bb057424643ed807a5722134c3030d35067608e8197839e04e20b9c155039e062204dd5c3013606743a8856f07da1d7c44e84770b7e05cc3ca879d197e065c9618ddb0a5a339c45e8441169e07640488802832f026c23b826907da351c2df889d0ec20fd458688010a2246820b9c26908ee026c2dd85bf113a15bc68c817307ea339c6ff85831a0105ce134847707da15bc68c809b0b7e22743af866d0eae06740cb87512586376c296873b19ce340426f8d1d117a110471d872b1c362d3c04888c909721f840b9447784d20fb43b08d4728d622746cd87630ade36b4271847713f616ac1ff87ed019234ca23bc3ed1b3611dc04d44e387da351c44e8d9b0ec61d7c04d92c907ea1cec22b87ed1b561a4c27181a70dc609a409d44778f321e543494269913a366c1f687630ebe026c3ad85730ade13bc370826925920fd445e873b0d2e115c3f68dab0d26069c0da80cd09ae163c6aa8b771ac635948e09369002a21bc97d82df112a334a134c56f19ce026c1f686e1113a366c2b682690e76279c3498ddb0a22140c3b1876110ae1f8a134c80107da2274961809b0b7e433c23b82689bf31cb493794b29b3715bc6cd8e0f07da1d7c3b1809b0cba36ac1fa8df91ba22002707c3ed0ebe1d8c04d865d1b560fd45864df98ae615bc6fc8d089b57115c6d587ec9bf30fb404d865d0ec61d7c3b0856d0fc636ac3f6851907ea468442bc73b0ece215c2b547e38fc6117242bc1cf10ad1216115914087db0fb42424df39afe16ac1ff85289b7322d4a384daf85d222526b7c15f1b46125c6b7426984d2390a6d2c15f1adf1c6c1934b7f860a557a292c8cb10520e221f6c3ed1a8d13e62e7936687db0fb444e44558b76193a1f6c45507da13e42928b7f08ae0ffc1d486b5037615b404d865b0192026c2b789fb0b5616ec3278d3399ce2aec2388d1896ff1da42708daa8a4b06ec0da856d0ef614941d383d508a215bc4fd8d7f1bb6339a292c4ed0a3a115a27cc3ed037615b404d84550cb606d40d7840b07ea490c22b83a707aa13e428086ad0ef613a438b85131b4210f227cc09b0d2616ec327856f1a3237e426fc09b0b7616fc32384f91c3111561f681b50ee2115427585010ee20fb40da845509da123c04d865d0756114c06880cd035e137c9218d710d2600b42df80b50881137e3b883ed036a1154276809b0cba0eac22980c90ade339c318856f1bb62d7c52a847112090fb6699889d0ade0fb46b787ec87db0fb444e8d331b4a0f5c26f84d7013615bc6d78ce70c6251cc3b5844f0a5605640ae81a31b46149444c863d074e15bc2ad86971ae200b46dc8b7f1bdb00f42204b7f89de04dc88692fb10324dd45bf95232a1d36e6999935d22f24bec1304daf8a020fb26d2c56f08b235be1fa8ce69a67102c44e809b1ba204746b7845908ba34cc28888009adf026c2058dd1113a0fb426b84dd1ade113c6dc8dae9adf35bc3f64d718b2e16a43494801900236926b7c56d100235bc3bd85171b4935be6b784231ae136be7198e1b095a36ba400c421100137462df83be9b4316fc87f80170b5521e62dd86928cb318e41ea845c87db22741f687ed07ea21e41df858307da1fb41fa88790cb2108c6d0465988ba0f543f683ff07ea0ea404d856d0ade37444f485ab1bda19640db84e89ba30ea432e8a170b5536863f683f5077e374243cc09b0ade16fc2dd864f0b0621e470c86471a3121e604d85bf10f2160e70d8e3b093e12c471985111c85) (q (ReplayFast.packedGroup 6 0x238242ac0ad2c0e28342968a0513ee215447c8a190f12071c4a1887f0fbe51ec4bd919d2c8d23e60568d95035e0e9c1d4845911ef2784483846111f1223e4af897103d624ea42ac0ad2c0e28dc508846f11f9189e50283a7075625b21f5ca23168211c447e40ad815a0fac12e8a4d1206580c2348a2687d7189c05683eb268a223c4fb900510fa21c447b92652c06215247bc88f140a27dc1d383ab1422444c50988b114162672447c52f0a62284242aca0513ee288c8898a1a8c4f0fac0568a190c4e28143c596031452223c315825312d5189e50c89d1259a58e21f5c0ad140a0fac205814d06120e941d4843d088214b4b17856101224d143c590c710050fae50289f7074a0ea43138855124a2fbc29a887f0fbe110404883eb268921561d283a910a9189e1d283a90c4e21562b0843c8c4f24644fb8627200623ba313c52f038e27dc5028bef10fe1f7ca3d91132c06591c313919d12bd189e502878906e627dc313899f0c5646ec8ce96208c4f27dc3c483730d4646ec315919d12fd02b650088f7015a29342338a272c0a11cc48140ad815a27f2312c47f022902b650289f708e62154b0280ad0c4a189c5118965222614bc4778a1b933e282e17493da815b296c239885508ce02b24b6c6a10d4657ca056d60506e628144fb8a232226267c35191bb015a248242aca05074e0ea41d588fd222623fc233885511f123de4b68a0b1432286c23988f6941728141d383a9075628ac505962b1472295c527911310aa2922b15c46d2c5528ae2318a2aac8f400c4e8496dac0a282cb2382512c921894315896cac93296c44784611499591e50c84671435223e2308373140a480c4478a369457118452b4a0b945228ac2368a0a8a470ea41d5852b13ce148ab22c3a50752537a78dc4c31e35587e479846908e627bcb018a0097df1e245f743498692587ab10c3a707561a843519620ac870d34b20c26d055558fe2d3802b11de274490481d705fe0d641cc82af0ec243f4142560185e65112966d60313c1480e1d383ab0d421a8cb004a43869e4b322b8c5730ae2290a512c3392405267e1d383ab133e22c4512563d84b227424a8c3a707562544458893eac5b096cb16563b816e560ab1cc25f120d58de251908eac6b12747875633874e0ea42338b4113dd541e19f8f24a18f541c496504da18e12dc24f904cac63073c0c39625835a04ea27fc4ff10da0ed24fbc9f713f957fe3128627145257fc4b549f793ee13c44fa49f789de58944fb562f925a158450c562d86662742b15c471120d58a651c847311f94a869509586ac4f1c143c2872cac4b0e9c1d58c069027204c94d562383661deab10c9711162261a16bc6af05ad587e0a98322a68b096c4e84b35a68a2cd288dc783223558762db86030c36226c450910b106a001c1db51618f064582b0dc2071e9158661d283ab29aa27d2b0bc2532412445aa03c5b7280d585689d83b8ac2716dc30d912f10f558463b4875f0ded538e3c994e2ac1f0d7c5bf560d874a0eac77a909d1e5f3cbc25690baac171da43a240ad874a15840568446ac1314bc46956078ab62832b02c3a707522d026cac3a907563652aa7c4ef2a9d580e1d383a92bf123be12888ee93f30b3c0ff49b587520eac4da8da313f158064d488b1148d38ce1d48e3294c3068c1cc4a5bac02296c3c68a60ac031e1c3c48a568e53335ca9887292a450d8e0e98363238523be12788ee941b0ea41d58a0c93c311bc2328a2893ab27542a9854d146d27564928545125923be12988ee82eb040433e817491df57fc4ea89e108d623baaffc63d074e0ea4069845ea17b42f42568f30abfb42dc84b84ab21854b3e0aa92ceabf7153c29b8a52abe32494af883a50752111420a8a10abe357dc0d78a372be202ac47e55f1abe211a451155f1874e0ea422f8631147211b4af855f98c62115aafbc1cf031557d627793daabe7268c4588a2eabe302dc50855efa75e453407b910eabdb1abc16b920f28fd57ae3328492abd349a40c452ad85fa4ab2ae9d5d317d1579e0e792f6a68b0cfc5854b3596162cd49a255e58aa62d6aaf1c333083957864099434abbf1c3c24c463f8c7e3bbc1488ed88c7f0a3c14d8f7e86bb0d7431f55dd8ef6147493c55db9e0240fc256904aabb31a3c37c55d786a6485aaead5d105b5574e57a944517d957462eb86b926cd573e0f58ffeab930be472755c5976a20045f24b6d88ce2f5a397c3330e5d150e298854b0a862db2ae1c55b081156ee0458408ab63175c3569366ab5356c47da4a69a88a29a2ac6c47314e9336e3c986fa996314442b34b898a6a20aa598ccdb17122cc419f8cb097130cc45c4555f884610447d453918b224e42a94c3650565543e26980fb223953567d68fcf095a3b9a958c65d09313c363b887630df53a167428fb30b5e3ec262fc6850d1616aa54bcc5f08de2a5a17dc79b05f53c1695894d51e0a12dc78654d5897212ec8364c978682325aa48c12109d14c0e3cb9302a18f40e425090429e6f3c642598f129e5b431c79684b71e6d431e25c84c3218d51ce2128039076d02060f28055074e00f404050878846104484354718d5a13a2a35cf1509764292a1fceeb051e3dea9b6c03b076d09ae32a826aa693109474a532380724c862d985c711594c267c786bf1f250f8e31883e2890312041e052ed823a) (ReplayFast.packedGroup 6 0x1aac1f544d5838e07140e18aac89570ebc26a84aa8a47079c0f2871b0655135600b80c9036a069c28094c72ada4c7a255c59f07d511360e281c311d90fae31880d107c2115a1d7c6310f3206ec2bd83af22fa193a1d7c3ff07ea18c43cc830506060324389870f0e360db41d7864e87cf274c23788ec876328742378908875f0064adc94c12ab50eae0da813a87530ea419e833b16e90ea662d833f16250e9e5f88af7179651145fb43a590ba061a1cdc35916fd097e7c2844b1f0d00664fe80192c66587a12bd5211ca90066500839b1296006412f83a7133223cc96a825713de258c060862b03d608ec3fe881f07a227f212fc9d104be23ca1cdc0d72c3e27f21b9c2a70d350066500961700310d6e35386248573151ca3d41958d5e0b6a056c7830afd00ae33c82ef22b100860eb82f90f2e0d2c1cc4019803227acb2289f70042140cb0c4021804227f44798473140100861d383ab023a13b43b887610b2a16746d340198042006428289b4803300ac2d38595032a1a4c50283a907560064056835b057242ba1adc3a9075612ac78d40ad874a0ea48458673141100660ca802b0032169c2ca86932c0628141d2840d082202b433990a6832b0064b01840b00420ea41d5819506b6368c2b288f7015638ca1adc9c308c226ea15cc4ad1e3902b652983e71459009e388835523c500665008e33004202b41d383a900322d0423189ee8033102c0138019017208ac94b89c308e623aa056c02b140a169c2ca83a507521a4c05686730c2e42d420690a6815b02b42058021074e0ea41d589c91b4615a4719818508c628b422b876b04564bd2056c02b140a169c2ca81950d260ae40568a088573102c42a854f11f224da0cac3a507521054116929313ee0e9c1d594f72c3103c61168748815b19cca56402b815a580c511825d005502b651c83a70752118c1f5402b88ca23f2010c021057224940ca840b140a232c3bf85a70b2a02b434989f7146e152407889910056108c1b989d106b657c42b185230ebe0c42015c0ad0b4e165434982b9119628143bf8195004203c44c88a370a92249420583a5075200ac392836508224182015ca37124a0c244fb85a70056009c2d183a506e623bc4e8822706b657c42b185230ebe2884835901705ea0c2c142901e86e71cbc8fc900481e328dc2a48925074a03c41b990a7074a0ea430b83af14720614b16906c86e70ea420683730c2e3b2c51c81852c5a41ca1b9c3a9216903c61d283a909a900860ca88cb0b4e16540568693061228140158021004e168c1cd83a50b3a0e9c1d483ab0ce6153c1b98285089a23bc113820101e2281446581950a9e0dcc22689d111de0c2401585a7050a102c2ca80ad0d2615ac2b883b0889b1134901877f13ee1134a3089a9118e0ba46dc43b1832a102c056856b06e6232c50286730b4e16543498626875f4f44765908b083e3b02078d0b3217e428c85590252032403432b80f1075e0ec42e486071cad189e71980210b3a08041d283ab030a477c7798337111d15c61ad82b286e70ae41b98571259e24622b8c373074e0eac45881951196153c502867308161dfc05689f7005615ac291857113a21134a308a47118e22d498082f312ad15c63af862686e70654465854f140a19cc2d38595015a1a4c1d283a906e6135685990a3082e432a1b9c195081602b42b14195832a0ae450288cb125a249422689d104b60964498847311c106564fe84d5259e232c15c8a0513ee15c4af88a330a6606544d1880106e6260c1ad89d08ae3281446585a70b2a02b434983a5075619cc2a291ea89ab0ea41d580ad09aa158c44c875f140a232c5088a19089a274401585710c4f046c18882f9224115c61d483ab015a13542b188990ebe28144658a11143211344e8899d10020c444bd44d5874a0ea405b8440889b1c1c0e695e286e70ccc174882a832b2814465877f0e0e0dcc4fb83a7075622c42b8844d0c4e28dc5198a2f029a1cac5118195111a18ac4b388ef066647720cac88310d220742bf9245032a112c26a472bac0a580cb14444d874e0eac4588571140a232c3bf87070b4e1654056869306e60ea4339888b148e480c526872b08fe207485790a9111a1134aff8a292c06295a445c3a7075622c444588cb0e0e169c2ca80ad0d262814481841d03960734b1e88fe92070c2419983372c7e261a445c5711196169c2ca80ad0d260c24502911311160ccc19b963f1311222e88986a10ce61dfc383841d0e5a072c0e688c1120623bc445960512d218ac51348f98a5a4b3cafd48cb815a282215cc0ad1412058c4ea89f50b4e165405686930e0e28143bf83390ce61cb446088112536231c45a816306120e941d591df11960db41c088ef11f20e941d58e2904c648247278ef3111e0ae4178893e91f30e0447789f72c1a0e941d582df026a1b2c36693011caa482435185df2a422542465c77f06721c1c339872d119620a447c82df05fe50d44e848f9867219cc3bf87070e5a2304408929b04c60ac242ac8550aaa15445204855943e154c50840ad940a27dc0568a0d0a5a215447c890704ba09644e881c506620bcc8ee920314ae1794a0e490790aa02b4506852d0756439c18489f704b2243247cc0ad1b2a06bc1d590e72c0e24b448e83a70752118422c892090ab02b41d590e72c0e2154496891d08de))))) (q (q (q (ReplayFast.packedGroup 6 0x7d40a3872d13f60794117819b03da0974057892f08da246a0f6d4c11f3e10e47cc419b83ca08bc05b80ab0cda079c159819b08de25e433e8a0e8337239433e88fa828f079438389c1122608bc0a2c0b7015626dc23788e881ff07d415688bf03b6058c4e38a07102e066c0a48147028a26c44a088d7138249342a68823104e207c41088090fc21ff445288770eaa1c0c380823b047207ac0f781ed043a264c3fc87f5124a24b43d7888905be25cc33d80ff054121de3c281e703ca1cb4336822f012223fc0bc4817855a07d40b189c7140e078c43b8817104e232492689b113ba1c1c94d8783038e1534396866d12a6256c4ba94bb0cea265488b89e292b7079c15949538cda079c14982b312e921de3f082ad03ea058c4e38a0703ca21dc4a989dc90ef1f840f288771382254e5b1930a91ff0acc4b988f991f23db243bc50f0a9a154c51a4523917e08c40f29109045d143e3c2814903ca2d8c40141f5855a079c0f28523064a0c8c4ad86ff0286054c47f89e512ba26bc528893505ce07d443b89530a1d21de43b882922a629720fac8bf11fe25744ad89af03d60ab44f281e703ca0c8c0a989350a46294418481e307ca08bc4b8833b131e254c4bf8f4b03ea441c44d87c31e824d7415949538a6a297247fc1e703ca0c8c0a9814312b60ab445f895312da25ec0f588ff122a0b9caad898703ce0794192876b0646054c15689150f0a0f9429181af12d6262445f89690716207c3fe922d0fda247a4b4c1c912d223724c4c1e31e95261e2918929125614cc1e89433248925ae4b5892883eb078c0f28f3903ea3d124c1c039268523fe47f895292ff078c7a748ff867e0d04156897503ce23fc155497b932a0cfc488496d928a0cfc4854953855a22fc4b6897103d6254a4b6c1e703ca0c8c0a9895b0a4626544d2896d122125c60f18f3e92a7079c0f2832302a6148c4a28953121625b65b18f2492d714e44914969815e15a2156c2590559256e0f381e303ca0c9419187692881252e0d283988693259448842ad84b6252c2d4859716fe0ab44b28dff0d2a25a44ae895b127219d41a48fa492d3165c2d4869503ce259c4b48a652b1e298a4b3c96711c925a645f81e703c618fc7d2867512c226b24b3c473131925960f381e32b91258e0f28f5692c307ac79f434983ce079419b834112820d244854951a98208ba4a5ca5d129625444afc98b12af2dfc156495183ce079419b834113820d24495494b92aa078c12d8a55127e2dfc52c8dff0bca400249fc955117e079c0f181eb2b92269a49dc1d7238524de1738e4f134d24c67e58f8a855b079c17f919d055924b617b892583ce078c727492192720b9c4b7430f823a531a15eceed05163df215dc30f05760af48cd491d89ee511a48cc7950c9d243649583311381242647688e906622372483c9091496241c4954909921224a42978922921314d42a38a30920f14ec51a48bf92c2094445f48f1839253aa45fc961117e094c4f688f108d627fa481d5331c9123fe13482b2917f034c31e8dac89c7138c45f48fd83ce07941aa91da91f30a4c7d248f7816e556a291c15f0a4523ce0f381e506a2476a3a6c3f5258109a62cb85a904d235c2399c30505fe1a5a398c7330e9a1cc2477c019021a465a475c7690ec20d14530832684ef09dc19548e189ae3eda465c6d50dc21dea463d13b076d150668e8b4f0a82344244ccfb7111f574487e488d897e12b4824466b8c66389a1f5c03b07d512ae3b887630de50fae8c983b88173006418182fd05be034406681bb036a06bc2bd87990c6202e4255859b0b2616a435486610cb64a24335915f1afe4bb407e8715005a189c2b183eb0c9e10d4378888b90aa310c434ccff193a341c67e92bf18e9215677a8ec92a9e3cba313c1a7035e02c40c444ab875e12ac313472f807e01ca395c78524920e1238bc22d0315189e31887990c9e006431880c901a206ec2bd917d0bde0f8422b860d2b7223c44fd846f13d112ae00c83af0c621e6406481b5034e193c37885ef07d60fdc31343af8192069c28083af2b164c7a1d7c019036a531c1ea92ed0f3215ec0dd86310d5a1dec28080c9034e193c2f8931f1afe55c400a8498817318c43cc80c90376069c2bd83af0d5a4bb42808661095602e43958717016a55c498f472b8052126205cc3af0af618c43cc81bb25da198428086ad019203340d380b90e5627a438bc0190f3215ec0dd86310ef60c14181864f0b2a56e46c9836d0c1e08ba255c019036a0ebca6383d50af618c43cc81bb25da1984356877b0a0206bc25585130e2e37ccadc84551b951cae0d380cd01920ebc28080b90c6206d4a63872b08a23a6a05cc0b9007a4c7a395c7990c9e1404762931e8c4b0cf45ae45a784520caa2cac0190e2a1c64adc43af803218c43cc80c9037606d40d3857b075e193c36d86f10c4a364a1d7c6310f32193c00c8595075e18c41828303019206ec0da81a70af61bc48be85ef07d60fdc2d387150c4f56e4312d58b0271169e1fb871d0b521994333801906da034c9c380d1019a06d40d7822f016a03f401645a3896e1284847449d896612c424e90948b3b14ec2a985471acd16561d7863101a203340dd857b242a45f42f783e108ae183420343af803212ac1d787170e2656e490a4571867230f21d7c3af0c621e640dd857b0ef6) (ReplayFast.packedGroup 6 0x63608781d3031a23dc4a6846f12a906360e9818d021e087447b89d308de277210ec17103ce078c197821d05be393c16f81e70556248210ec17103a622fc4fd91531046207c40687fd043a05c419781d308de07d44cd892d12f1087605e81eb046e22ac1858759058107d647b810e83a700640c6817100f205dc3ca810f117e16a42cb85a50b3e23b419788e511ee456c01288e303a607ac49688e683a723d40f381e303a60c2c7fc84111fe9074e47a81e303ca3fc42088ff2831b096c0bbc17703ea22fc0f381e500f2476c47489c5021e074c3cb8231031a11c44db41f580f2043c0bb8797062205dc0fa823312b208744b289aa846705dc0fa88bf03ce078c11988e312ca239c13282a0846722fc087823100f205dc0e9879703ea0634119896508e2266a119c21d129a11b44aa421d84ca22fc0f381e3054107d645f88e5131a01e4087817703a61e5c118818d08e225e20bbc8bf04620982087c1e703ca01e48ed810f03ea05dc4e083e7125505de0fa8259021e079c0f2807923b605dc23988e911ba0cd48ce88e482ef07d40bb810f03ce079403c91db138a24bc19a82ac83eb05dc0fa89df043a27720fac1e5045e079c0f2807923b6043c486817703ea0cc44e2823308e62422119c1e703ca01e48ed80af08da26da0fac1e703ca01e48ed810f121a05dc119892e82ef05dc08781f503ce079403c91db117e096c12e8909057624341a4891312160c2c0f582e707a2208c40f880d0ffa0b043ac88aa86930cc44d942bb83ca01e412d8177021e07d40f391db117e078c4d8894506160a860f58f3a82ef043c0f381e500f2476c0bb82bb0542096c4ca891513620cd44ba82f7061b24944ca42bb82ee043c0f381e500f2476c4e0892b13ba0cd44af42a182ee043c0f381e500f2476c15d82a1138a277c19a895713190a860bb821d021e079c0f2807923b625944c9919d05410aee1a48914846711b4239891b015e24220bbc1e500f2043c0f391db02ee244c488832f125a243a0bbc1e500f2043c0f391db06620cec4c9892d12e5043e0f381e500f2476c08781770466264c48882bb132a1e441868795045e0244a7e852d0a6a1d1c38789a4861b26ac236852313350aee12c825b11ce11cc4d542338466079c0f2807923b622fc4b881eb128108ce0f182331e7d0ab68ce898c846b48f48b2823a846707d40bb83b103ce3db445f81eb046608d42b78377061a0aec3c882ad04b625121d8c1cd0396071c48a825911b90ab63c887890f1a277c5bf8a5e82ef043c4d388bf03c625844aa410f83ca25941d889dd125605dc482825d14aa1e3c5b1810f142e079c0f2807923b62704a7e8551146905de1d8896513ba24ac08781e501ae2542087c1e703c6134c5228573038a079403c91db1382052445f822f012202bc48280bd021e209cac383830f160b7c16b8a58821f01e445f837703ce078c3f081a102ee043c15643b183ce079403c91db0762050c226822f015e143c48988dd029a11a44949243123d143e0a181e703ca01e48ed8149029623a44df8469248626e2226c1e703ca01e48ed844d136e052448d444d88de11340a488dd04ba181a226c1e703ca01e48ed844c843b148c10e43b1917e07d41d8823312e1133689687a8876325940f381e500f2476c1d8891313621e4426689b7045e024429188030f2a19ea266c1e703ca01e48ed846f089b23a412e846d13890ec62b7896503ce078c2698079117e0ddc11881e50762143c1308795045e0244a60867b089a13340e381770f661f7c087882105ba48f494986af13b2156c4f189db2226275a266c1e703c6134c48a892723ba13d488b8932889b1f7440f84cd089919ee03c852d0e8e1c3c483460788da24ba287c25d0b2e078c2cf81e5045e0384a9191170be9113691e8914876325143c89539121615bc03c88bf06ee079c0f181e5247a209c11781a10122043ca7e82ad85ba14b494941f583ea096c0fa82ad12aa256412c847311c50ab60fa81e703ca01e48ed82ad138224ac1d883e7866a46744c543b183c6079449f8fee855b07d40f381e500f2476c12c82ad138a11cc47442ad80f222fc0f381e303ca2dfc8ce89651bfe259c15681eb04ca3fb2156c1e5135a0a844d585e520290a86488833512dd07d60fa89cc843b11b44e941f582e2258c198891682e3079c0f2807923b626ca07fc84926f901e61508079055a09742914079854223dc48b8a07055a273415681f5054223dc1d881e5045e02444e3840b01fe3c940b889630c0e01e49b287b1043905c6926881f1022209c3e787e11e4a0ab422683a1117e076c2878149253649dc2a6817100f24d9448280eb109202f406d806700ca1ea21d8c2ad138e25144ae89411216143c2a68954854303fc0fa8a07055a0a844d9833313990a864f481ef88223e8a0f6d061084641c20a3c5970b3e17da0a2c81d24b103fe0fa80ff028e051452e8333138105160a382ad138e07940f6825d11ee08bc1d88333028907b615688bf0462098415689c703ca066e055822e828f0ab44e640ff81fe0ab40a3891513ba0ab40f2822f016e02ac1f3414781fe051c49a8a5d2ab602dc05583b0828f03fc3c2819b104222940a3955b03da02dc0f785490a8a283a0f7ca17084e3e8a0f6c92b0a8a248a0cdc1e703c60e1491e82df126e25520a3c78501fe)) (q (ReplayFast.packedGroup 6 0x34b2485c90b0a8a14bc69b490d92122d742998b58921734c42998d2a921314d42a68d3691bb237462c400f9b3a003c7004901880615dc480840f881e151ca80440f96b214bc5ab44038806103a483c045008e483227dc04709f524162d88e00881f109c2078e2a880715dc2bd91690806241470e84331b112416216842f1b2d24062bb890116de2d6c29b8b7c920315dc98981711a5923fe27b894291fb0b6c16e82f7050523ee33e85530e5923de05b818e91eb1dc43b186390c6a21ac37b48eda95e2cda08ac6a7022923ae199882a91d30bd4475948f05b21d7c4a5486b8d1e1a1c0894587a5ca46ca27dc4c901da13ec43587a310b2161a473c299208d1ac61428281054e4502090c6b10242139a472c5bb0dce01ea471d1491b4523766298c550a7a317246dc70f2845236635686f691af3ca486a8f1291a3005c4a748cd802e2522464c0171299230e0ed8138900715740aa8802911316ec34d4877988a31242788c4290a301746ad48178a460622403c75f0ed61654327480383a247da3fcc4070c1a1d1a3fac1cf23b2061a3eec0d100591f262bb855b222a47a43bd441d839610723d9c6a32109029e1a882251636044a04fc09f014e076a3d8c0b10146067a3d7c7410cba50e48db4755a5ca116cada46b189ca46cc35882808e07094c9c34701a7360f3a244c0ed091119ee38787448ce31dc43b186f48cdf0dac0c74629806601b2271c5d32b290d6e271835a8c0f0bbca0993288033006462f45ab80322e2a2d4c0191c35169600c8da087db00641f645a3803235fa2b9c01910a1057600c815c8adf0064669452380324a62086c0190219143e00c95a2899b0064adf4491803256e2226c0192995106e00c952e87cf006458243d78032527a1d7c01916bd0dde00c88c2861b006498a42d780324c5a162c01926310b0e00c90ea857f00648d442698032497a11dc0191cb1086600c9180832300640c842178032457a0edc01921d1067e00c90ec805b00640164113803216aa014d2a51d4d007e46887230f921f3444888a30d06162c4664017804a0ddc00f838d05ae0adc00b82a9060e0c3401282a90052044c13488fd12e604044de411384d2009447e836b122500a60f18db50dc61b5c01282a905be079c014826906d6243c1328f3a80530c246d8802502c60db439b877b0c4600a44ba810113ad00a6012832d117e07141c18823103e20343fe823b033e0afc1328976802f0ddc0f18f5105ae0adc00f8025071a005c183834d06ca0d9c16f822d06ee0cb445f81db03c60f9c01489d7147628fc4de88db12461e2c1c286a30ce219bc3838823103e0b0c40687fd102203ac1629277033e044c10b8219047618a43f287af006e3a3a014c3e7004a007c1c682d7056e005c183836705be12ec26080290ce6281a014c9e327b6296200bc2d7004a007c1c682df06ee0cb42cb81e3002e00a41f383d7060625d44c0890f038a0e0c411880d261a261428090ff1de2488a014c2d7003e0ddc012836b06ca00a41eb83e6805300940e7838d05be36c419688bf046216a40148975131e1e141c28823103e20343fe930d245a26144be811d25da12640aa83af22050f9e1bb830c875f309c1d7826085af0b5c00f82fd132d0f5e0f18f5103ce078ca07430d83c63b5216bca03004a007c1c6837703c60b5c1838367055226bc7a8867313410b5e16b830c8763460c8d7861a861b009400f838d117e08c413081e303ce046c16e87610ee2193c2cb859f0bf10b5e12e8dff06ee078c7a685e513fd007e00f837703c63cf416b802507620f5c179830d06b224944b743d7989a24b44d643b1803e0ddc0f18f3d05ae0bc449289ac85af009417182eb05ce31341ac89e2803f079c0f182d7132e0ddc0f18f3d003e0b8c17383b104b227321d8c02511ca0d64476401f804a08b41bb81e31d1e035c06c8377003e078c00b80731cb90dde1d8837707ae00941c688bf046209840f181e70b2e167c08d911705ba1d843b88da687af0ec40f181e702360b743b8825d09a6007c2cf83e11b2227b4aa889fa87a319f42a2872c876322fc0f5899686ef22fc0f58925132d0d2611680248627542c72f4311840a3d92033c06708810aee6d88df1040a370a15cc1b12c450ab60e391608543071c15c42778966168a11bc381166908ce0ab8276843b199472041f581a20f5a0f7c0f7207507b6387945a83a70be496141a18106201a0cdc11f1a8d05660ac8490831b1aa4ace40cb803208c445f80ca82ef544c6c841718aa2355a0a6c4bb2a6d05161978b44821f053ca5e40ef838a522a03cc5a90052470442a89f280cf111c2ae840880cb12e490e4025803201e4087817703ea1e540c685a90b2e16942cf81e5045e456c0128065142e019c1e381ef03d9019e00c806502ee01e408781f5142e16a42cf85970b4a1e548ad8025031a07bc0cd406583ea01e40bb8795021e456c12d825d02e206340e9870900ca14c423788ed247a209c0f7814480cb05c40c681f500f205dc3ca810f22b6097412d81e5045e02440e98709029a15bc320871f117e0ddc0ed88f513a623644a680bd039648f4413881f0f9e068440880db22a20c4c03380651f4603bc10b84cd0b01074e480846f1429066e0c690710b2e005c41c841a82ef066c0bb418d83360632064c0c90fd9066e0f2819b021d) (q (ReplayFast.packedGroup 6 0x4028424b8002092a341c001116d19fe00091cc8c8b00048be4219800208622c2c001222915ee000914e8af300043bd41bf800206fa2b6c77f28bd126e0e2833b2b4a03ba1f7c1cf1b1e04ea1dac0010cc2126a0d5c2f309ee4f6a085c50f0ded02fe000885107bd012e97f890c809300dc76d400180023672007c58507e1000600780bf0076012c07684ad000215b461083b48003012c05f84ad009215ec0d5800127d6042c716940d1c41042e05f810b08461034715410b821602fc02584ad0076003c1da88370fb60fbc9fa8e2487df003c05f803b009612b41da88370fb64fd405f804b095a00ec1da882d22161e8c08580010af606ac9f58e1f08964f249be8e032b963812085c9010001012e02494011c01012605f81b9122e02fc2dc8048800302fc01d8df50c8a4f7c418912d00024ee405f85b31b7637ec32391348093003c4a340019bba02fc01d8df50c8a4f7c41687a3035600049e493e2800335ac05f803b1bea19149ef882f10a620cc448882d22161e8c2d993dd0af2003c9068001239e112c70083cf12460024005804b0092216c8c3868307de042c2f2911b08e9191605f81ab0af6102c212840d0ada362c0708cde8adb02fc21284230ada365a2bcc57b037b2f7c5eb846708d22f8412e8a82817f19146f486451ba606f40d587650af21dcc99780be8c8b374c0de81ab0eca15e43b98503265e04d437a462b84ba337a2bbcc491882119c2348c4b04ba2a42265c59b0b2617da201cc4909ea31121cecc7703d630620decdd3266606ae2018def0eee06f43b281ab0af6475c9f884cb1aee36142bb8dd30f7a0e749c28df51bae37746fd80e70c9e4ff22bbc4cb1b0a35dc2bb8df5102a375c023862b0b6e37ea2bbcd9d075a15da315c0d9084a43322bbc00f1ba616cc4a38de323da4d8470081b91b81132e2658ddd0adb100c6f785770af64f2a265c4031bde4f0c3158df527ba35dc6e98035099610342d983b7105a20bc88587a70ada11ac22585e912364832315c4031bde4f0c6e98d77102a375c6fd844b081a501c416910b0adb4df41158dba899716cc9ee840d258a241c416916f0f46246c9cc920c891308f4117431588760f0a0dcc5b9126906ce2348bc880f7166c34c400f80f6003c0d9832d062a249c0dc8e011b3a18ac35e86f11bea24149ee80ed095e35ac49184cb0912374a265c4031bde15ec9c28cef08963772244d331105a20cc417885911221e9c24484870cfe179c26587810e0a100c2b686450c8e47f2315c1b9079201ec315877329ed1ef62bc86f10a050e762bc857b0f7906e60078927074615e42bd8e011246375c9068d9d102a4ef42578df51aee24140dc882d073a374c3ded0f10b1e4fea0dcd3dd03ba1fa44908dfa80f706e40d5807b027102fe3798c7e80f73674315857b1bc637a403d93eb017e13246eb40bf8c56378c251933680f71d9400787730de602fa007c1b3062a0a1c2018def23da20643a08d9d0f7a003c4728df500024f746f18de91ba612b401d85b3077220b441b882f0f461f043d389291bae1efc8bf858f00f61af42f386471bf51efe48d8d77120e18a2007c00f1b811ef60d984031bde1d0400782870b7e1a6c32f8dc083670c543de884f026a37a40078dc1107e36743158de3000237d449784a31b9a100c6f787770eca15e40d581b30af64d7459393e31b0a132432781690f7e3552497cdfb0b5e378c09a8de909464f746e9892f00760ee48bf882f0b1e1e9c7ad86bd0c8e179a497cde31bae37ec6e989290b6e00ecb0a484fa66a1ef418a93bf1bd120fe3de892f06291ef670087bd1b991f5e029884e8f7b0a6c6ce462b88fa47b449340bf8c5637a2007c2631b3a02fc0078315862a371a007cd9d01d6098c2018def0aee24dc6fa800f103247b43a080011bd2378c251883f27c635dc48d8033008a18a43de87d727c2041249bc263080637bca68800e925f0a1c3739357254d0c5649b83150002240416f81b9035604ea18ac2df0ee606e40f482db05be24bc2018def126e1d048f682870aee159c6ce8163030a0a2c6c28de31b8200dc32f869b04fe16fc6fd83151ba636ec25693d2926f380414c8d9c926b0a4c9ca493381d62452497cdc71b3a0a546e6483f899224a441f93388b4f169c1b6492da7b23452495c03b2439042e01d938f021524a62649146924f15dc2bc800f22e6378a492c4f51a1d248e3298655122f245c6f149218c0618146ee93b91b75245e9b08dc091db23b45aa4915a172448a489c2610edb08a4126460785e63212201c6071226100c296876d0eca48d43a34607837206ac48b8139122a245c30391ed0af2378c9f193cf1bd1247e5b78b6b09ea2dca48dc2071aed245e48a93332781181e30384a91b39181e48a91ed0c0e384c25f8da88c0f24548f68da9122a16fc30391ed266635ec48b93e91b19245e0de81ab0aee02440b580d901ce29dc2978a74922b1d943b6852d0e86244e30389151226356248ac5770b3a24542978539170d24562bb859d170215145be49138c0e15dc489915516dd244e2bb93e692232aac2348ccc92031b948f7462b8af231fa303c4030a5a06ac0d980b7031108d60e684f50d42181a060c0c10c5608d2201c76d12021d94296874708052406480836b0805243e692846b1a71100e20185771217242c69a8d3d0a72) (ReplayFast.packedGroup 6 0x138c5034baf8c9e45c46be4b8b8f32192c36d896a8b0f161c2694b81976a2e9c5ee8bdb06b62f625b9d0691e16420c0dc901c96db2f945ef854d15e52dae4b0850c96c74c1c57b4b5f99ce32d46769445168d2d661598b57892e21524adc15d12b52d3614282aa968b0acc97c8284966b15345a54b2790ba28024e2c4c113892c6e37a8135150d2c4e13689ec8a87103c69a8d2d0a762d6a207c543081d2c165e68bfd177a2bf4580c78b29f91a4e32d8692948b2f545228c1294c3338c5308cea909f213cad98112955b00ec7454a758d6a1772533c2051e81299621084251d61298e319954c94c313d46734a5faba62f1a52ecd31074e331c5ab8d2f2c0234b252dc37b037d28263bb8a0890a32ebc4284a59804a00643a2496396022bb41748af08a8315044b194a316a9295e3b387790c9d29562978b808e97081c2e3874b03e5294e3b08c0c94a31044763447ba8e6109423d4a4fa6661bd2291c2070a452936a968e6a946710ac5194a4b8b1e166c3494a49881214642234a478116057420448e78066239a522c1eb18e129069d3858c947f076c09d4a3b88823a6c51ccbd5196a0b9c88b8c70946f102c9aa4a3598aa4f6c61a4a33889611e630a95cd08f128c675794f4945f31248ee8c32945b2e545e282e1174d28ae5ed8bd909e22f7a514c5650cf615aa428c851189a0bcc6114a2797622f4c1748c009447173435d4a218cb61ddc1594a1f9a3631dca7d8b4e846b338c6768c3f196a33ac11a8ce6943b1acc92e461d8c3a04e250dc6b305b91fa68ec957f0fd1245626189148c27184c0894a19835206dc09b4a179d024c3a38cc5b92a123faa38ac32b0e2a1c623f4c5d10fd10ed61da8578942b1dc43b186f693bb173cad9457b86f615e42bd89dc9427143c3794a118e365082507c661238128361fc87ec94173314619867519852826401871c940f00041f04a058cb61a642c786ba940724fc0fc4a0183a206224ffc76906320b724fec67f0fd127ee3518dae93a71ce44e949f98d6615e24fbc05703fd27d67c98f6b05263b6a4f9c00107b9019601d806493df1e4c3de41b383662a024f6c2f724b927ae33f81fe93d30b3c2bc4121a29204824f2c9e31f5e13047da49e3897e130c7f249e1897e246a4efc91b098647aa247c48f0ac5277638a81128ea742c435a81128e9f3b9c3a78fde883b072c20e87531c891ede3db806c93b7327c63b8d1d1002346a3eacb4b18fe341468087d519fd276600c86708e331c6408949d78a224ed24eac0f52381274e39f857893a315ac6588440939b273425f84c12085273681e84c320b1272625e8efe938f12e425d84b521450f7e27183de938b3bfc82c84af20911ace35b86b30225270e39b8578937b2b0c4de49c18f2608c445f86d709be00624dfc60d0af126f62378ad293773cb484d47878f0e1e2468c49b98dae1b8c2bc49b79f5a26d677384bf1fb126b6333871c8d8326b436090830d8641f2360c6c10d8a41fa4d9c1cf030d26c686a907b097e3c1a4d7cd0129462d2a4d6d03520621afc81649ab8c423a6a4d4c5d913f1269e34689a58f261d124cfc1af133d268e3b4875f0de91f4e0c0817d037d15663e9855908f11e967cc899b00ee1e924d0c1cf220509ee13d8112933f069c0c5499d8a1e08624cdcf9908963e5a456c5b311592666097812900f9265e0978129037d148e02285c7275514360958131037d134614c8fa4899f148c0df40e381c603740df4199910221f44338871099e13443a981990a192656027944a932746ac9c649918f26085c3a1498f83b644ca4c6c6ad28d9100e2018c4c931732dc2358cc092b31a8c4ac4989a71a215c3e24987862e0c6c11749858eee0a024c0d0fd222e17342fc497f8a4225ea4bec64b291125ee306840892f32a8464d8469193d187e302861e92ef07ac3c282e72ab20e2a4baca8308d22f5a4b9ca9b08d231ca108c2e703d608424b8c469182925bea6c8aa886430c84113496d8e1e05821dac5a3076925ae1bd85950af10ff60ae83fd011d25a606f81be92cf3a547c6816b1db525966258c4108ce31224b1c54d0a662d324b0c15b12bf055c016495d8d520a024adc08b080d16a60aa85a892b307ac175911092af069c933495586fa046c0df4953a2824a424a8c1d5018e06fa47cc8f91db90846108955722a5253e6c89570929b2f845418bdf1b222db24a5c2f7239123a6136834511d125268e384408adb154c2b64943857e2506065824c927f016c02b81be926f06bc8b390e50c6a117249acc0b045d24be07d86691b7924a602382090c51249e2d890ee9247507c24b439d86fe0df41ce8db092431ab428086f69237246c4908f27097a3c3a490c4a5094e3c6248dd4ed1e65245e04481be921b1c1c19c8750824f1ae409394252a1e00b4162815b037d21465d78b8f189a0ba45c9400180022142271c00109c523be00088ee9197000446549078002299a482c0012bb92406000927891cb0004af348b780024402245c00109152246000909289bf000426f485b8002359242cc00129e1213e00095ae907f000467848338002564a03ec00100f9198600086608cb7000432d48158002565a3f4c00121ad1efe000922e8f7b0004ade4781800241ba3bdc001232d1bf600086fc8eef0004944477380024bda07ac00101e91d96000928a80a3)))) (q (q (ReplayFast.packedGroup 6 0x35462388d50995732ac5964e2f9c5e42842158ebc80ff193c8b8807e9d93549ca8f4ca7894212ec7724c5987ae193a5b7c76b049905c60b88b6e986b3f3c77384af1fbd2c4619f8ca687c70f8c32746258c4a30d4588833f18b1332e38e89b8967306b40d281b50eda061a47cc2c9062e06fa3fbd3790fee086a31fc63f11f118963128ccb06822ce2312c33b0c493b1e76e8ec589723e525a1cb3316853b062ad93b49d5f46442714baf975e11024b5c1ad12d539ae381822e9cbb060c0bf81be9cb31cdc3c046f38eea1d9c3794e578b1e486a4a2c283290620fa079c0f31289393e21e845d2b75390631785dc93c31dd43b386fa93bf2e9cae28be29237277c48d84c113c1381e7038f689c6748442d0925a9c63147c4584e2d9926197c52dc0f701e6296c13f4e2b989a2e542f28c4a9c4b18242034e219c620db26dec7930de9351679a8d451b79387e00c8566937f520c32d46098c1226fa5b8cb7114e611cc5b74ac38ace111a487cac3121d3876388869a9a4f25ec6be87bc803f130400f4ac9843a03f2561cac3159211a46934e1b83a2575a709d1e126ce18e40644e118f7a27aa093c12703ce134a62bc45908ae4bc40d381b521113156307860b13712a4e62b8a9308e631526a2cf351a8a12fc86449f986fa27e2702cecd02d23ca2701d1c110a90a4e26182929c03145424c4dff863637ee9d18284929316642c885a1129137e635b92529beb44a496488b09be72f945da8bdf121a2bca6f8c5990b2217da6f7c86b142937a684c8f2b09864312563c5470a8a2d52556c0391559243e4878ac69bc7054c6ad4ddd8ed21d7c3794dcd9b9a4e1a6ebc5e11b4a4e1a6e9c9d1088d37366d293b497ef53a467349d78882275c2234b75894a42ea57bcbcb17ee0cfc57b49f193e22d3a59dc33f1919271e4e395ad13c63bba596cb2d16ea0ccc59d4dcb8352061a6e3c3af08b937065ea8ceb0bca33a26ded0a50982427a6ddd1910cfd36e688e92910b0d36d683f8f07098241ea6d7cf6f1dbe0a3c7ca4dad9dce00dc74f496b834a061a499c79912d50a4e149893291cf12bc47348fd823623f2015c4f3005523ee1a088fa87a31e0c1e84da9834e0eaa6d3c70b2bbd1d6e33e875a8adf00942b74d5d8a963572484c54b12111ac632f86b08b5723342d54d2d8cce34b26d0c041285525460e3916c912f197c44b494b86fe254247fc11b12951c4e3c488fe82b31c4c0ac4d9d8a2210d42c884070046164c24c4d97919a044a33fc1e90cfd36560e192a0961b00cc5864175868205d26c9c6052c251d6e19c875a8b070cd42c14d8d81f2566a6c5c6b9284931a60e79590858751e416143e7804a0f9a488d1dd122130466088bc703d631a22a7c54f170d32465ae8d5d16dd26ae20589aa884b384484d84251d9d1036211840d208909ee0ab827a938f32444e38f3690f7108c43d4c91a12e42742608f10985b324477c84a320712ece6168bb299b34d441129468999f3bc48034613919a184a303c60718d60bac6674cc985ee43f2657d09b084e425a648c49f09723bea5fac0150f7d2926524844083df0ac40f782b497a32f445fa833d067e2c52106c7ef0419285e50b85f8987330e464882ef199a2faa648cbc705e2332261ccb97199a30d24f0c4a913c24252616c421084e41025facc3906822cfa5e8cb8719b20cec6304bcf99a20d0459d4b798cd250e48a64a658efe37e230cd12f0c3110a65328b7908523ab2195c22306552f0e5fa90d91795269e1b389a6978340cc211902684f7009413d83289767415c211903c928b03dc0df493d95e62f9419f8bc4927324e449e82e112892c765a182eb16392c0e5e88ba517662f4c4008b92909f04749698775109d2bc65818af097472ecc5d182e917812de6532903c94bf2ea452f4a1f943e32fa597cb2f16f230e419a8c9096f32de419d8c2c965f2cfc5bc8b2e96072f3c19f833117852bc65818caf15e135762a885551ab92ff65d68bff173e2ff44008bbc9b1309cc1914c7b98f62d4a6bfcd1d169e32fcaf08d7e9b0b35247ce4d7f969e49dc64f4d7b8e9219ec2b24d778efe19d4364439d873a2f7a64bcd1d169e31249638d009853330c27b8cb884f7089413d83268ae315c46144145828a325a652c3311949184e11d86129ae32d744154d6b978a303c0f58c669acb04348f14c7b96522d544008b1e983b30740f58c7a9ab702241134d598d4243e24efd1eb13be480448d4b5da5fa2d726abc365060d35565878c33067e313a6a3c0f512012d7643785450a8e2d7266dc6ad19b534e611d85788ea71d4c2bc4d37821a191269ac7950e8d34c631995429a5f0ac41a882849a5b0c6413f457b8af60a12695c93f22b9349632e82b285830c64151883e85231a8c40688b505820a443654cf18f1219e4a3b88fe99a7196c9534ccd85da0bcc6264cc78e22478a65bc76b0e8d32c6aa48746993b39bcb0d8fda993739941018f3e990b3e047d082091cc931ce7c08f3f040a3e8262fc4c3095e418a62ec78b0709049e1be812698a703d424c4c3d82ae0c32611cdb11b86080c6b94c2192aa022c1864b6b86f62daa43dc5b72986186a41ac8a1106a21ec7314c15a2ea39f204fc137013e5382609c62d0c5e21ac3384c0d8d72140a605c1e903f619fe6d8867e9803373c2128164979b19d4382872a9763) (q (ReplayFast.packedGroup 6 0xab4a9d407f81663a240d99025081a020c03f8bd5178a1e547898bc0881b10345ea41b381663a24812813d09de255c8ec852d04ba19042058439182a55246ba822b0652545c9ed81b28c331d9430c8f4c972f396444e4a5d943e2972571c2170e89297e00081bf010a00b252ec3650fe9244635990fc910b173c44e487b978a2f8c5d38be515e627ec5ec4835978a24f45b6953e8b0347644ab9016838308a415a40b3827a13bc12d85df0c824d5c43d80b30382140c953941f10a23ad4628871f004e09fc442822906d6160441a8b9717d62fa46788af4910b1d2486f852d1469160675a8ff317a911ee4428580838304f4281811d2392507c059887b26ae13bc12d81c106ce0d342b58879117a0ac45d48a5f26a2395452e41c192ae04f428180b310f64d5ca2a864b04ba419464a40b3827a140ca0f825b08f621449ab92a7023a21ec223852d088213bc129864b0bbe53e450c91c9038224440139387045e0cb44e9869f01652446223852d09de27447148f1088f704f4281941f04b647ec320887b1b8604f4281811d2392111c296844126ae5154277825b0c9a192c12e9065065a0d9c57189d10ace38a41fa891108f5419632588cd045e0ad438185bb10f215cc37e506184ba25d243dc13d04b61934325825d10f6140ca0f822d119a255c50c8a1f20c2334c9d88851130a437c66f845d09ae418e7148c4290f7418c12d813d0a06507c4289357254e02dc205822d0456192c12e864112ae21ec38f874908721fb441a897490f704f4281941f10a2190443d8a3d127a40d2831c8cd027a19343258503283e4186281822d045651548ec8a19269a0aac2dd8693113a15cc98885cf26a253da50fc0b10146076c8e449178a8e4f6a43dd53d1eaa181443d46c7810a245a059ca1f016632e461986c719853d363b28f4c8167477450f40a5816602940ed4c519d6a31447c9505f892e38a2816c36d1cd511ee23d8bd89cab38a472a82031de5405600e80d501e53c0e39b88ca9df3193c765c8cd0c5a18bc4ec4ea98f322334342868b0476193a393d43d20be1c9c82b4cfb99f62b042348d1c9cff0c748164d559b4a158a547c6ab20292a2e4668c131bc104963cc88cd126620fa030c12500c1237675a822f21be4e1c22088dc951308b486f8eca91bb237451a40ad839602b253fc5f1119a17bc3cc86d90af2168c10c8ac294df10c473f48eb95122a0454588eb14fd29a65408a8914d22a2a030c0d100c129ae5358a8f14dd273678c8d549393273477c89c91e0539fe01c90f29cfb18148794caf810e101a210ccaf0842108c860496f92de32fa456c25d0c823ad44568a829cf344bc1db4e4ba862392a542ceb504ba19044568a849c97097432088ad15024f6c5444c59919a1e5462c48ad9cfe22b406c8e7d264639e2456ce4b1d5a00d44568ea89cff39fc06c8eb2915b171c75988ad1d59416697a91412ad1414e0768b0ca06f0a6c81b4c15a06239ec8138ffb006a4c825e5cbcb27b62fc25ddd53d084645d473342ad97760ab241ad53d182a108c41a487b90f620d49708f929a5f34bc15a504d84a64b922f4d1bf0bd1412614293512921411e52995669e97233410b954688f73054a9e8e950b6e3d2c23d4ae9a09a414a572c66109252b8e32d887895b72b6c5728ae309e62ba230cc22502250ee62db861907713c968d98f24a08b00441f05043997e0bcc68d503ba0022f145ca82ef85de2f8a677cab71a0211a46774d9b9b3631fa6a7d56f08ed350e2348d4309ee13c46a74ae589ee13c45724d43a5e611a427a8d42a06f1c9488f43b18c0a0ec2206c40d206e410241ad53d182a16042db8834927f007449f45838386160a816c60f0e39385633f8d2a975756d470a4b9997562f2c1708b98a04b075c3ce8398a03f294c87e501d8b7e4d624bac97517bd406608e91b32b6607fa80bd00d08b93cbe0f28f2f10d63c6a80ac7690d52184a806c5cf140d40066668cc305e230ca7fcc45d01a2493a7facf331df212ec8214ff3aa7a21ec3028f5490f754f443d8c149fe31e040894e15a83e0f6c70a85d705b53ebe31e8fae9fdf2f54541846f17bd3fb606c8a829f5f034c1264f4da4fe044a4bdc08312f53d2e06c8e628d7715e427186ba927f006c0b0893e9e8b51fc8dc4f41806a01a279bc23123713cd62d985b720b53cce25b84b91e053cbe305860f0b09248e49193509e57115c22d95429e4f03cc1424f25a85e13aa0cac11f03293c7649f924e9e371b7c3698f1a89cb3edc88e8c6f09ca139c2ec942e9e37086432d88889ad3366c0fc92e503f60494ad94cdd81e60a0a64ac7ed19bd2a56238846d15292d0e1d7845696672bc45988b330bca2d0a61bd4eb071633546b44bcf90aa546a52ac4350a5516762ce854514a92d0e5a18c95067233721d4c3a9179e30da78ccf19198a0d0459b4f119e22340246bd0d511ae12d4b1a48d7a1aa58dc46b4ccb8dc6196c66549b193624192710d31b1c41334622384410a2e25ea655ccc30bca3302647cce727b632d2596ccab165a323c6684f19867a0cec5aa4eaf9d5e0f82508ca1104523692789cbe5067e2bca788d3db19713c3ea73833b13e13bee9ed8c9e9d9b4c9cac08c4e9d97313ca539327145d3af629785451a2d38be65c8d07067e2d2a6e9c0671ba52cce5788b310bca2cca45ec8bd1c5d) (ReplayFast.packedGroup 6 0x47fc1028ef2833f06b40da819e89a31fac2a3852f2b1909d613a8942852f3d7414b84d11db90a5e14b82951ddd3d767c08f9305363b6a57ac76115e93cae0e5945c84f70a0413d827e956303cc13e4aa79f3a5194773453fa7ae14fa536cab114da2a9c1988a7c9a5311ac6944ca7994e354e7eb84a31ddd2c960dd87790fd92bae0d38b24947718fc51d4ad58fda116431c83e08e5f014c39749bd835e256c22c447198de3caa232c45b25ca26f2231c46308e211946a9446395d6118c56a4f4d894612ec83c4f299e52430c25790b6849309240fc4ef9ab6a116c2074aaf943e2aba5fad49917ea09f2568cad1060d39e61be86f3060d396605b95d69bd737ac0b58d98948f06bc22e8a469cab1f7422e4e4b86f609f221fc567087d283601687dd1419043e1b2810e9c8f340c2f28d048ba7174c9b349f3919a4ec41f64543984e27ca1c7c38f0f3d0d761ae85429acf24fc8ae45738ae64b4a29fcd3d0a7e359a471c8e304fd315e9c38c569923324486d847108da2aea6ddc49310a91b2e3c486ca9aa33c1431f8c429a4b00d401d8e508a6714cc6834cf1850e3b32658d4ef17ee11b4a884b45814602c40164b3b814602c40e788c28a6f30ac6198331161d103e7db911d26e905c6207853702e12b463598106937b116422b80d11d05243e48789bd15a115461d481450aa2246a544c1af034e061a18fc1ad062e0b72164c2c905960c7c15c81be91db23b45448b3b06120ce44764b0b9982348419f8b508ae3348c1a08b52846f3e847ce86bf1f4905162b88b0b046e05122b8c2370ae22c2a569ca8317c211cc5ef4ad19aa22b442318ad2821f043c5a247dd819a1f72594c05708b90cbe1978b28994b03cc44849b191ae26c2648d0dd19d1041e083830694eb0f5453a415982b209f2628d23b0b72484a611cf7b1e76081c7304aa389a62be488e4a73955629cc1988aa2833f023c0cf4c1586661caa5f8c2b312a621525f6d2f126492fae06c8d72863f06fc18f8cdc97cf135c5724bc78e1e57aa5e1cdbb22b92dd67239530893b036474b4277893a09da544cca51989127624e8b75097a2a225bac49d16ea42725b1c24d04c1150e5b18bf082e3103c0b885428a6714cc67f4bbba5da44741834aff88da2bfa2a8d1412522154213bd5fd04ee428c24f90be8aa30c941918665287114de2a185370aa22df25cecb870a722df24a1c273128521be648886e96df1c444834afb8502045c09c4af9a52245048a640f981f2552a577ce771fd2081c7a84aed95da2be457d835b15dd032e0658b6e9737124ca418ae4972309fca418906971f1afc7514b1d80ee3d7257ac7690ee21dd43a94a5b94b60a02571d2f118de3eba552d2ed26cd106674f8fad08323f1a54bcc4b189211cc5484a959a062adc549c4731a012a26253908c92a7254c9a84a3b94762a4a53fcf9f1dba05ac74b4a7ba522349424c4a3b952a2a5a51cce4904123a8a50fcaa5066229ea503c26d16261da4192496d9cf2186a456c1fb0cfe1c440f48db103f607e4501867f003600744b6483584123f822c0ca1f0fe901fe2c0825b106a22b403f91171d1228b21a2c34516fd20d603f8a8b0b0301fc12d88ad222e28e42c0876f106a269c5164835947201fc09e84ef04b622b488b88348b0328e403f813d0db2233432589330dca1404277825b0be217bc4568799222e23bc5038a3b163a073c325858120c128ee03f85ef119a17c409e86d90ef6168c4778a391512192c277825b14ba159c53f8af4940f0ad45038b98906b23345168a5d106928e6544807f027a1b6412e88cd0c9624cc129850109de096c2f885ef115a308c3bd88ef0b462eec61188cd147628e49c38447045e14b42b3832d039e2974517858105da25ba503c64b119a1dec48385a321be2e845c78b9f17362e445ce854506b523762d1852a915b23745e18e891159237646e91c9022e01fc2f791d9027a140450c81cf140e2f0c3fa825d12ae22743cc86410c9608a422e8a0f12ea38a47f948dd91ba286412d807f027a1b645718b1d919a192c477893306d92b8e46e825b00fe04f428084ef0bde227432082b1163a125c72a82291fe5237650c825b00fe04f436c84ef0bde22745e19117119a17c42f7879915c60ad432582530ef624cc2d1890711b92f0e544807f04b63a244668a1f0f3204f42778ef910692a261168a88963b0d9c158905f074d2a2650c807f027a1b942f885ef0f32233415a8ae300fe04f437286d90be217bc277825b0f32445c466864b0ef624cc2d18907151102ce325893280ff2334059807f04b6297458e8bc1a03e21425a4c79519612c760598e8900fe233450f80b31159258e58e89628c0f181c5e14b25835e06ec5d84a8595ba35d203fc0b3203e01fa488c91123f501fe12d91fb00fd1d965a78469169117a602285c70bd101fe3b2825b00fe02cc542840b027a13bc7254b1d963a0bcc1738b2495eb22f45e38be917da2bd45f3833f24091d960598e88881b2d74af28d3c80ff02cc206879500fe08b4658440d881a096c0599046881b02cc8ec825b045608b4744954906522bc47c0407f845a01fa156ce8912e906ce3ca856a80ff02cc0d9807f204a294c2b590fd18b221420d9c07f204a04f427791d9012202cc21c954914a643f411588511d120aac1948c5912c64d445138af10a56))) (q (ReplayFast.packedGroup 6 0x102c0ea80d726660f142d685910b26356c0f7822f156221441b6871f1d2a012471f8e2b20b6025c80943e9815e0c8e04e94fe8643274c2b342b98116148415c41ed817e3c4207ac48305da0b8c63540e3997e0b9c63b40bf98ea0b9c65c409d813a0c1418186e9025a04d416f84ef03aa097407a81771c9608ac11680e32a0602fc4f385511ae2325a05fc9a5017e1d220bbc1d524d2392a07ac251013a0c1418186e905fa1bbc378813509de075412e840b015e45e442e93a5140609749d294e713e225940bb833b2a4603d20bbc25d12ca434c12880d7065a08a407a890319ae0c4c302938d13261f3418488a317221a04a2440f593e2539c5ec920517bd037638889a4817f146c2b2408981120ae43078320813b07b41168025025a02fc071809d1ba202440b2822b0152037412c825104ba17ec09a82df09de075428183e90cb205dc17b82a51c8e07ec134815d064603d42b281712a622c1429d8aff176d05de116802501ba0964128830702ee03cc9fc806104d10fa612e80bf196107b61f480bf8eb202bc04e813503aa094412c8025045e45e416f84ef04ba140c42e93a5017e0a946e694df088616fc0f6853d0acd07b6221852d04ba217410a8e3703da1c249ed94e6817f0c1c03d8d2b017e134c45894371eb6275c2c885a4910f01dc1f9475984b204d4057825122f2027412e82a910320c1c34b837d137e48d2295c01511f9119e5798b530bca2d4204ecb73025a027423380e3812249a40b280e288cf02741f4c13503aa392a04ec467026a02bc8bc8259025a2dcc4a5825d0bf60b7c27781d5045e08541f480bb037614ac78794e713e233e44b281c519aa0bdc1c58823104e207c45a88830ffa19dc367809d0eb208e4604467799021c4c5c7452b84ba17ec0ea852b0cee0bdc501952317b2539c4f88cf9240a071464594c5175919de2fd93f92a46539c4f8896517b2322c0808f0a8a5709742fd82b318890fa609a848b12aa1d9c3b79389060e1d1460582b326a614ac2b38c3d06ba0fa45ba8dc888cf04d405791790816096412e85fb05be13bc06b832d0452434c23382a327f2539c4f88cf912ca071464594d70cea19e433b8c89110d119e1968135015e45e412c825d0bf613bca7389f119f207146459449298a259417b836708ce477463b4c8b990248145c74c83966635145964b7384a2320c0d781d503622dcc07981e7026a38c417b82a3163608bc1348c8b0a06391e030865903f538ee6408fa09c6338c45b9825927f206bc0ea81b101e6079c09a850300c209a40734e319906322e12e8cb09913240c66b8097062505de26992e508ca38c40bb4b7399063224934825d0bf60964115822d056618fc7158b730a6e476c4e64c89835e04d48a24c83835e04d40ea80af01cd32067238bd898cb037c99681e300de0ddc63281ff18de166c2ec8c5309d9319699681e303aa44a45fd80f311e61d52629c1d506ee314a5fdce3b22512fe639d873505712c8e5ca8bc515e62f6424d8bdc8e3352ac7f541418e320502590cc652231119e59184670a8a153459044679902119c6454b239912320c2a98b228a773c2483b9067095a2f2a1adcbf915fa2eb45fd8bbd0a760d6a823d485291140e6a24884b284e16c42f54effa07a223477f4d4b8a561dac6a5501f8dca17ea610cc211f19148629084069c27507c88b850280f7163c03d4cad8e1e4ffa622c25d195926be4d78f1093d309144f44c058a060f7c5c1caf509d926fe39e89bf25292d965b28b8292b352e459b461f882e187a2aacc4d1c5630946228b95180a100c3c389588a9715542a5495ba6ce384c2cc859f12b53d067a080352739088e11782ab04460a125fec5fb10a22ff280bce8917293fce06f89549ef7037c2864e4b84ba392a5c7cb8f17bd24e614c93929193005c46489391d693d7681f905d20963c0407689149de750fc7d04ed38b4223f23d6cfb7049a3ebca5045b98b721eb22a1c85d22c6150a725d177196138fe02494491c0e3e442d8809686930d241344709969e34646888cbf193e1c247694c61860a3774a14836c963316c47f385b51fd116c62d885af1fd5152e58c854b18c1386e32285fa803f16d400f4e0d8c8e3faa6ffc1bf01e62c6a6afce2b1fb532b631f8e2b1f41023e21a8229011d30f61bd8e0d166638fa5fece2b0806413a0adc15b18792e3ea8c8d18970f2f7429a8af296fb452c1658da496b73fac7be81b91dd904868d9812093cb279476f4b03971e3a9a4c2ce4b1309257e0b5927291bb12a481c485f960621444158bfc89bf006428784de893f127c77241f783ee0b0a29fc707195914f6525935911b9012e29f804b16b62e1c29e8b7c86470c8c42f895e962b04d415a45558a92155458a4d4b8af217742d14c6da0fe41d42578f06984320d47384bd188de2f425bbc0871b8d067e0cf84e695bf13dc2798b7693e7352c56f846b1abd1fa692a87e889f7128c27d4909a6de27ca29fc9090a7d2e76310905891af13bc46b4b1b811237fa160c75f0581092602b824894eb18e453a4a198156386a504c34b260525fe045897e940b1dbc50447c98ec22812380c7930f910b961cf870085230b9414848f383aa30823f4ca190fd11fe604187f8814f23cc05342c18ed60b0252cc79314b1250e636953a8b3b1e4c58d43e987d216745ce47eb9c52) (q (ReplayFast.packedGroup 6 0x4ec9a78117023a47ec03c82690562125c5ab8c81296e3d7207cc1d5075502be12c859d013a005c07c86f92666075403880af0276046c71691a3265606b44668127065628fa093c09d002e075409d86f9119a04748d181ad0646049c6398af317b228ac290412784ba0db439e8741031a1a2c5d892311b8e32c207cc259013a167400b81d50276046c428811d00c60974197855518fe3e3c77e810108cd02be06f859c813b167404e92af015e0f142c881d504a209642df85970b2604a4031801704ba03e418182f701be06fc629837702b6356c11783670aa2159c2a08f291e423f9207cc59d03aa027495780af04a2097403883c50b2209642df85970b26163c16f806f002e03e417e84ab0ba6050c0d7815b14b6161c1918d5b07c208bc4a78c610a5a049c43b951b13e2539c0e294810705049e3a78a2e81f316740ea809d04a20f142c792530b7e165c2c9807100de005c12e8307024e03e40d7815b19ba31fc24140f98b4a167204ec59d01c2027417f82f7060609442ce807100de018c00b85d3119a05740ad856901f208bc1adc1af06b50cbe5ec8cb9182e3204680821118e903e600b825106060bdc17f856904ba546c07c82a5045e37344d594df17ed03e612e8f0510aa0cbc07c94df0ac915a612e82a906ce154442a80f929be15a44e3455197b232e460b8b4b1902341c63a81c512ed027612c809c86b752d4ae0409d86b600940ea82510b3a005c04e82fd0ba606bc0ad8ab1064608bc6a88c551ab502762ce81d504a209741ad802502520b7c00b830701be06fc1bb815b013a2c8c1918c7f20fa1544640435b84b209742ce812900e201bc00b835b0ba606bc466815b06da1e4c0c68c530b0e17cc56a8659088e0fdc3a085c1142519660d7895b137a16446e345f39962111c3a08bce8ba716740ea812912d10d6e2ce81d504a2097416f807100de005c18385d3035e0274466815d1646216463f835b15aa23cc0798483232a48c40b88fd886b7546c77a835a8ba7167418385a583aa3fca1a4cfdb0c8e3f7209fc349027d167600b81d502720d2608b8119069253822c3c11d18a651c229bc8890e6a161228dd49d045d138e2fd84cb0da616ec36f88892912270a241c74f1abd10fe4259449040e5044577441b89c60f821c7cc8108ce0404715432f8e92320a191c53703db256419d832e813b44745bc8586812f17cc95340498e7e0e3a00bc09d0092005c0db81ed012e01c43bc825d01c207bc28095551962253c27c82ba83df17ec0f78e0b1b0e370204bd10d22c5005e024832300e201bc04b850104ba037c286895b087e005c65889bd0c6a253a191c09d087e005c19180a10152106a21fc04907d30974aaa409784a2025c0708097013a02a4050822d004a106a04bc259013a025c191812b0a0631947098049255e233406f83770aca05c4ab28ffd0852291204bc049013a140c08e81ed012e0c8a0f6d2af23e9012604e825d081602bc128804906f21dd43b3877922c607b41f485010642373c15d86e509f23644a738dc305da36646fe939f12290fa6128804903da027412e85fb05750d6eab1848283db02bc128804922c60dec3bc81bb06fa0de4277825d01ae07b42808bd9129a0d6c34e91e086434cbc52741ed84ba027405782510092458c3b7877903761d9c1be837901ae140c5ec894d09ae07b46e781ef1b3e12b470441ef86fa0de48fd41ed89de4ccc1e2858f27061fb421a874310f50126057809d09de075412c80490a020fa409580df0a36005c1bb885903de4cbc37286d90fd243f4223852d1d9207b20f7c1d5009214041f480df0256146c00b837710b201c40378b6b0a1a0964057809d064216740f785a52656553442d86af087d169600b80af0fd61b5432c8ac283df01c403780af0816027412e80d726660f14338858f0b22164c6c892531ab6291ca739117045e110c0f794150ace259438f82ed1c7e3a522ced3670b4a163c1e2432187d2037c095851b002e0ddc2868049015e027427781d50642174c33b885b0d5e389c21fc8f30b3a10fa33bc259246214b40f645d384ba4ccc3388d912a350c8606f812b002e0ddc038806f16d614342808259013a174cad893671f6e163c1e283210b3a2cb46394659815e48c4342868b08822fe46e391428b4b174c7db87eb0dc2232c757873524610c8619092348a370fa406f812b0092140412c809d0a3623345ec812b00e201bc2778b6b06ee0d6a28dc25d01ae2264713894c86b70d6c5c38aed1876146a2cec59d17f248c229ecd150bca344a29dc28706d901261f4812b04b202742818c651c2647ec12e84ef013a02bc12c83e901be04ac46683770a0631947098049012e17ec29d853d0aa2576c32e8c528aa3119c6558917171d14f62fd8c811e023acc7ff8b0902d605a482a9373206114ee277809d07d2037c09588cd0a0631947098049012e01c40378b6b0a1a14ec71480f929bd14ee12e85fb04b202bc6408f011d663ffc584816b03d9025e04e812b0a06319470980df119a01c40378b6b04b213bc12e809723f62f642fd95db08ce30ec290cbdf0a3748145e24483a9ce27c467c878b038a0e2ca6b8827110619da04bc07100de2dac286812b04ba035c26b80f918a625345a09482809302741f4812b0a06319470980df119a01c40378b6b0a1a09742fd8259015e) (ReplayFast.packedGroup 6 0x21ca186c4911bb90b5e7c6947d1fc10b2698486c50d863fa213bd1c104ed0b161648a5a8577164c2c793ee84d309a425c849e84d33eac2518ede8447452498d92de80e31dcc038420193162aa20f7cd1927b633020eac039256e4a0a0e8cbff177a2bf40dbc8132499056e0ad90d082ef1d8c65b415b82b6515c84d415b885e10b476741478ce651dca2340f98af20b2c48340e78ac2063a071d3751652080206fc015003a01ca063c04f01a903161ea84ea81870b3c0fd40bf983e07ac63e40af815e3a3470240af9e0e3adc0b5907a81571e4c09f8b6f134902866248b0f18662e24623409f88761d2204ec7231a0d025e0e883a4811f2d4c6618d152a0e348a03cc6470a4501c666e82dc80df136c4ea40498eee39fc2bc40178dca025a001c0490362005c00180ab1365000e02481b703aa000c09c813b06fa0de400b816301ae0d94183806f26661b9c0b28dcf271600e46008e1880df01240db81d5027604e41bc801702c6035c73c932f1b9e0594600803902823862001c06f01c2005c1b28017009206c4500806f026a0df41bc80711006000c99991951b9e140437282bb2aee370c6cc8ddf095a2e62001c01700e2200c205836b009206c4500852d00de04d4277832d0ece1dd40b1825d01ae01e428086f50996124c1908dcf02ca050401c80030f9a20dca9383ba80f30dec1be83790bf60aec42f4071802e0dac02481b1140201bc09a877904ba035c03891951d76140437282bb26ce2532038c06f255e005c02481b1140214b409a807109de0cb46d887790ece0df43ba837f06f209740f78c010a021bd460884f923ba253ca77406f802e02ac8b18049802e02ac00b806f009209740a382d7011e01e407c89b303aa440c0388365014101e600b825d0092051c03782d700e217ec0ea81292b420bf44d98a01037e252c61382c5208e4fac322830f00f1023e00b825d0092051c03782d71ef501be12e8049002e0754a7080e724ae05ec8e4404980920384024807100de005c0ea856f06ca012403781d5002e01c42b7809f013a0f14957859705ae205c06f850d011e28fa04ec04901be01bc0ea801700e215bc04f825d1432094412c836b017e1a5c75d915d222e030c09d8f0d022e04749bb9367129e546c04e8a2d01c602bc278887705da32ea061c09f0092005c095850d1cba0b5c22388c8817f027c02481d504ba030c09d86f9022e047408d8bfd04fa4cac42895a90e9e3ccc05f40c3809201c403780170256143472e82d70b52246c468409f8092075400b812901be06fc46682d68093031c00b804911fe0c0c055801703aa039c0ad8a888093030c0248017239204f404f859f282d012600b80ab0186005c0ea825d22ee039ca708b27290e56d406294971512495c2a18d790b1e16642eb838d0a02135c4e98049180a2b4450c8a051c95031e466809e8187005c055801729c247248698017164e0754073885d018a26cc92b8819018e53848bb825d1432030c40181770d7a0bf43778a031722259421f903882ef005c1b5825d02b6140c02486b911622f0ca7240c382ee005c0ea80e710ba26cc5939257103213bc296838d05be031c8bb825d018614043778f111c96200c5cd8ec88187005c0ea80e7018621744d9836b04ba2c9c92b881922ee056c51e8d410446537c033850300921ae4304422383aa09748bb8bf684230d5c6aa415b871a355a09fc7630ed61d1204fc01703aa027a03ccd2d1591005e0ea801700f206dc09d825d027e16742fd8079265e373c6d8837d06fe035c3738165007205046008a45076e537c41b93890f9a4e346db413f802e01e46f2825d0b3a018c0ad89e1027d056e2ce801700f236c43b781b106fa0dfc1bc815b0de60c0c9d6933302ca02446008a4529be111c9c4822f0e82169a0adc079002e37942ce825d00c604fea868db106fa0dfc1bc839d183a13dc197407984a201e2050c4f9099627542fd932f09c6285442a894f2a3501e603c801703aa02842de932f27d25512050c0a1027e097403c85fb04b2056c0ea84cb00e2051c00b8211058a161c27c830d00de09a492a91171be251342dd86d30dbe21ac34694891b8e15e4111834d045246441fe8cb08423045c09d415b80f2028492a825d0bf6445c00b81470996177c0ea80df0b0e13e44ea815b0b7652246e38537246232c20adc06310aa02a45ec413f80f2028492a825d0bf6445c00b81470996018c2ef82df02525684a1686e701be0ddc6298855164602a66808c1718ea084465c40a1802e075409f8079002e075412e814702b6028405488c282b701e412e81d522ee039c8238e1b01863344725407984a201e205fcbd91a0a31d4175815a815f097406b8fcb129902760ae951a80f30274057859d00e2005c0ea80f900f21be434388cd0b0e28fc4ea8259002e1be44668023234651bc050866d2bb20f14343868d00e203e403781d5255a4cac14282ab04520cac2418a2b0a42235c05f45218ace0ff42b544839f9637ca195c15d17b2305c8bd8c7480f3005c2ce8071013a02bc0ea8079078a4ccc2c98597147e008c9a7944c80f3005c2ce8071013a02bc12e825903aa01e44668a3f004604ec9a7811d265647ec9bb815b02bb30b470b415b97b2305c64095cf18e901e62ce809d015e01bc03c412785aa37e492e407984b20a1c00b81d504ba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8bc9c3844106f1297e8868dcf04522ab400193810c8230046e78db71bee138e302891486f30de419684e30eb129469bd933e948f1cd439d867e948b17447a24a4189ae4dda51fc79924a111663ee8458924f56ec2214629808a18a435f91bd040e249a516c4f52ab9187e2db861e943304fc48c4a1381da2c82502cb6906662caa3d3c567276a110a39fcc5f23bd12a60e486a30e7d087610e8854829b1e9c0a684c1095242ea500c0032ada36343df49e1838a4eda4efcdb5097612d484045b98b7248ea4ebc4c7272d1fee06c80310f821f343fd806885cb112c30182e4859b0b34501453d8a7a2f724eacc7911d232824e1c003152d26fe2cd827103fd232601f88c8937b0f142c793689357085c3a343738cbe1d041b948399b3a20e400980151c65264e15393ae9317157c94847758816421c934842b14a115463b8877488ff009423f41e583ca15424c1c5bd148125de08b937e8487015c121496d86963afa062c6b50189055e0ab8d888edf03dc58d42c18ede0b024b4c8cd03d236c43ca8d3892cb07340018f2a92c32dd4a91495b835e393a4acd153186d25362dd8f1a84eb079c13a494b8e7a2e5a48ac5b712d923fe0f28a5e8f93035c6a14619804a18623bac7750f911c06387870091e7173c6a74835906a3e32472c5bb1e5d205e0af871b299d184e00c942887f7044c1fd86128e5b2eac8d946c38d861cb204ac951012a323234ac9df172910062038b77080111865b2846d08c22d9a31ccfd10c723bbc2548fd68c73129c2608ee48a37326c7c043e3839e205a025c52d0886012a1ecc3d90f121e2c65f43d99a361e4466143d5997e03362398cc0819318e422b83d927e6146c31c84570b9e0f641ea80cd07c6032464843e38f320f8a206c40d10dd146e2c783c50881033631c87ed036a069c22b83d5019a1236281813a821f096c5d440cd8c721fb406681b5034e06bc22b83d50bae173c2ed80c9164a116c2cd85990b1e1efc6e2803d021e110448c8c90821f1efc01e80df1b8a04d42208c9104b655240878695091a0a9428d410f88823a6c16f82351992043c701886f1d3611045308c8e91c74fcc22048d186320ad23d3c14d1e51041601b83b7106e1f6c0ea800d02091b1610486c50bd50f362e2883b0f4e214c1e685e709ea11d2464c05300e522c601f8072914715ac2b3843502b345244718da302b1016e0f48db126de015c02d87d28f5b0f8422e43cf835e069c0c4400fa2161e8c023844b001e0f3a16cc1b505b227da02ccfb71f5e01643d64845908a501a073c63701cd227e3cc86f691130dfc1bc887780060982439c00301bd1c9e3939035205e1c8c81940e59a8e126407280de90bf048424b485d919a2cea42dc0030ae9204e0018305102509a613494d48a7f14fc39548339f5e18f41158b389027034c13047e9816e019a108c003039e0844308c15306f6575c05887be842308440e788cd1676575a229c22b06510846401850102a6073c00188cd06a6575c8f2818b042202c424b81db11ca114c5ce8da30ac61c4493580c7134a1ba44ab4453919a073c1a991e52bae02c40ed88e50a02054c0c588030422125c2298611090a158a308c1530f26157c38886110fd1114e3b1876b08a6227c26687449007073c72c40b38db202ca3fccebb241d1fce5338f828fd32bac22b477796063a7a162c77705891eee3238f8e8f630a5c6264767a75e0a5a23fc9612361030e3b487610cfe030a0ccc4f108fe14bc0cc90048eb32d1c64c833119691cfe3c582f3283505b60b693da8e1300943468d648de7468c7868e108d0f2adc670846f1a01038e7db92f101c519de2df93e88cb316ec9d045f38bf63a0403f45e185ee47422e9c0032ad916a6114863e8b4b481c2fd459d8fe6086a2c3c64b1ca901ce001807280d703648c187bb00d501e606c80788adf16dc211896c8a6f022c2864521860e22c4216d14d09a50d5e3b0879d020d06462bc88cb25520642073c70d24c5025e29080970b7e10b204bc5210b7e0dac01280e7031e2a244b58839045e004c01f8b610a6e23941b5809709c6063c39d822f06ae039c0b280250aa224644874551857e52921abc65f0cb60d5c12094a48a6f16fc3f6845b075e529432f83568a430dac09f85212ad608bc544874916c205943f6891919611486ab5926882cb0dac29b80b10aa2028c01281650a421b9c4c7416582ca407c2a8456984562d8a2aac7612c15154600181650a8755ac64840f581ea2e6229bc16506d6039c291c003192114860b285fa89c706c46e544db8e761cd43468832893f1cec39a865b1fe110b605b80b110710596216816489071e2c364442d8f2a0dac01280b70ac255ac54f90e325261d1c2dd86fd042e08bc2e78253270e117c216416584ba337c318879529ba0dac0b28a89045e17843f64165a6aa18c43ca836b0122059424191e30f021614919448389064d540488165030205f405180b10a5a18c43ca94dd04b60dac0128735251a127c0df845f0f62403224fc25d0f7e4d5431880d31e3a01fc16f845724ae13bc5f38ec91e21120e318879529ba0dac01287490e8e19bc2dd82170ff2173c4cf845e885b0dac47b862a87fb0efc1e0858f20890eee26e8bb0874b16f4405439d80de06fa1bed1af13050dde4d18742865f2eac458432b8dd23d6a190d343235e) (ReplayFast.packedGroup 6 0x482a0f2c3af018d03e615389c10cbe0a9c0f28bb7059603e41aa82830006037c09e41e58cfe000c161822d023e197c15394150e82125c88783550cbe0a0c01181e5088a105464c8ab319c62d1c61f8ce50b06338233fc0f9054e44741aa914c81f3000c32f82a706aa0a0c00e802306c2505439e87370cfe03e4245467f977a197c1538355050600741b089f9282a1434161873d0e6e244c33f82d322ba09145db4913a1fa01fc3b88912977b197c1538355050600544fc9415034e1efcabf49f9854e27061aa93468d77137435d490f8cbe0a9c34c42c3845a0a9c3a0865f03ce16fc1aa828304fe57bc00a80230d3243dc16184428ecb1d9453848bf8cfe4572161c73d0e6e1ef42668d26823f0dac08f41e58cbe079c8f98d7d0b7e0eba08fc65f03ca1a44161827f0506047c0a7801d0046163c05181cf12aa062c121873b0e6a4eec0e780f9283e123207cc0f9048e098431880d48587054c94b822b13650796051865f03ca1a640b28c5883cb028c32f81e70586158439d87351eb61a640708363039e47940f2817d016208ac028802d04de0984571890e83cb073c8f281e71512575c1178b6703ca098411089f88587063c051865f0d32197c15282c2899f233411d4191a1ee00549bb40a386d6028a067c231117e0afa051c21101461e4c346868b0d0a033c0c78735004a26ccb18815103220da60f2822e81cf3a2456940cf8146033c070c0250b01033e0708165016e3aa464840a38dce1b5c3c9915b004a000c1b480b1014602dc754822b03b62c842ba80e71382006439a80cf099d0da60e780030dae25ac1b485750d061b1c11743698dae1e4c01286850d160afc2bc87350cdd0b0e0e783692526474c4cf8a4323aa01f45b3803d0586014c16d409b81364aea3aec09b0eb92ede39e87370af12ec67f184bf1dd91a263448691075d2cd62c2837a899f267c267424b84962caa30ed22b0c392b1e5638d1d169e154c6804ac7958e2cd46834bad858e302a162c2c50c7d2eae2dd865b022524263c085f88a6f0384484439d8a2a0e72043c0870a6d127ea2a9357004a21e42dd92a72a2a127a209c7731649003e03b8413001d2ea676e8f4d18d9277e4ef8edc9743552489f44a7947a129c67e4b9da9e6514424a4187845208ac6f18186973748e40cb48c3839e23348f288c2973300f40be87be972f0d948f243ab839e0eaa5c8d19f039e0d9442e818696e72dcc3f946a989961aa444f4b89807a04f2503c11d2265029e1b38271140e029c5894b8780aa39524d5c70d0e6e4a3a2eed2930bba26aa253ccb9156e4564682414d894e05347908eee96ef004456a4b758b6a3e4a253c14d1e523bbc2538f1e8e9b18c43a64b6b96d63a523f9c7f31f612dce9a48b6b08622dbe7f382051e9d2dae75182051d1d2da67518c871f4128063368748835306a450042cd83520b324cbc1a9132d2d9e0d48f2681cb06a407249998352266229bc1a90a6d06460d48190893f06a424f43bb83520eea038c1a900e1136e0d484da8de706a437940ab835202aa07cc1a901f1106e0d4841a858b06a416248f9835223e25b2c1a91a9501be0d4806e809306a402449e9835227a2558c1a915612d860d48dfe96af06a46b34b4183522fd259dc1a919492ce60d48f0295cb06a4572494b8352252a3e9c1a90fa523fe0d488fe965706a470a4b2983523aba35dc1a90d752c9e0d48cca929b06a44a64a0f8352283a592c1a919b92c8e0d4900c927f06a449f48e583522392590c1a91c4903ce0d480f2963706a472e4b0983523152304c1a90c112c0e0d48d368ea706a43a9469383521a4a510c1a91441274e0d489d2876b06a41da450d835214321efc1a907bd27f60d489fc93d706a44f549b9835226e2501c1a9140526860d489a0933b06a44ce470183521c02000c1a9000123be0d488ee919706a446549078352241a482c1a9120924060d48900916f06a445b448b8352122a448c1a9112121660d48858907f06a441f407d835201f2330c1a90cc1196e0d4865a902b06a440a47bf83521efa57fc1a922051e060d487808ef706a43bd405183520142341c1a90d0519160d48644843306a410c4585835216122bcc1a90af106fe0d481be95fb08fca4d4aed848a55321cec1a907392bae0d487950e1e1e02568c05527e52b269ab887894af000c5694379897e0de24a2c1a9128a008c80a48f3836a5322363c1a90d8e089a46fccc91751222638889a68c6f18dc6f741f78bb207da412c727174118ae3158cb0824b06a432581248ef31a243488112899f06a40e784ce8b0f20941c444b7807e174a217c4b709723bba149c43105250416217816b020912f6326864b004a161cafc845d007a06bc11786190e050dfe31892f11ff10dee0d48cd286f312f477742958b7a4142144c289052a3b620ddc63111e657e20d8c003156d06a64448a57159206c48b18df703622b241bc85bd1b6207743bc81bb21fe06a46cc90d31b0235cc00887ed1bb24e7c022858d06f6112c6ea437b874201dc9e341b1a65e0de20d4c37f06f64e1c56483791b6206a40d893551b022fac6b98db71b32434c2058435008a4e7c0c48deb11be2622564d59906f1294600185689073132452845b7886a20e21bec5b706fa44d2533c65f01be0a1252fc44119290de652f8dc914be44341bd837f27aa)) (q (ReplayFast.packedGroup 6 0x3cb478b84bb214d13e6ad489f52a4e03d225ec4bd0db2000c892932f0ef613e43cc800301be12f428085f112fa283c46680b30bde4d9c37886d90dca4494997864106fe55c461381bb222e00bc489889108160ac426495a90e32381ca938e7c89933b2462144bd8006449406f932f0be2132436d897d0ef6186425e84f999a2337a25ec6db0be217bc3cc84bd0e2a13e448292ec8c3317bc2f88003119a132436d877b060623bc5c5897d02520c14892932f0f320db430c891319be1c5605c8d748c33111c66880b91635132630c800317ea037c2f885ef119a25f4129822924aa445c26489330e2a0d344ae44c98006094c92a91170be225f46d480df265e17bc3cc88cd1122132444f82b0899317c44be80030f3236a499785ef119a132444fcc0514bd132600185f104b636a406f932f0f321904466810b113e1aa446c85ff2b62380c6e384c88c332fd46d485f10bde1e64117897d04a618644729387052e0ad43f6857694df192c5d544c992ea25bc2bb82ed1d2a3e445378f82896712cc04e44878ca61284264848688b3233422c45979802399c0188e9887c700bc8698aad1936329465b8dad26660f8c1e0843521fe4cbc2c786710b2e2a9422b4597994a434c5568c9b265e4ccc3388de1126d0f8e5568c9b21a64ccc652802f078a4cbc957858f0b22165c33889a30c26334c2218de107c60fd449b43e3878a165c2a0893707c600745c34cd39d4200dc7744cb789de32945568c9b21a627e45568c9b265e434a652ccb7194a2ab464d90d3265e00bc99984ab126e332e0019570996f04d486945758006033c2ba4cab8b7e197c2674ca5a1a62ab464d8ca5265e00bc09a9275095532968698aad19361e64997864e99373a6401b8ede993334749ed8cc4992f493c741864e81174c7404581be992b538c3c9868d06ce582a645cc912bf2337a644c6330c62514243cc6e510f10a4614888809907005448045258f0a1494b134c5ba5ca550c22e49df84ba360a49cc297056a2a5a49bc0032649057e15a815e8f6310dc49b46c188d63582273c25b060d057e36086f90f6100960018025127200fc87f859307824ccc094812f026a12dc03987bf009e277c15982f716ce50e4273815f0876261a0afc15f02a61d2463f854120f5277e25b8939026a00949998c8313be316c31f81211881316e3a48c5b1f4a3e7c3918fa2990700fc25b8939026a04bc0948025266606a42738ba91886310663f8aa6804b12dc999893906060bf401f90ff0b26037c140863f07820094620843508b215da620c939007e43fc17e93330606164c06f82810c7e0c0c09a89df188524e67d1803f21fe163c49c932f26661be455283c1190610d499793330ce20ad414b899b08ae3102552c9bd1549320e76e9333052e0ad49978939134600fc87f85910b1e29647d28f9f0e46130462d4939a6663e9499982b51dba320c49c8f8099074cbc7d04b89826a31ca20ac415203d2756370873b26b1249637c885da65e04f22b8cedd1f020a2c7b6444d83ae0e643b19025004a24945c4844d0ae24fcc4924571924a21742b84925ac6215c2226c00300361134ab893248ae315c47ce81d716fe320a2b8c1d707321d844a98b7f204a15c449d8c7f1f16000c49288dd91ba2afa492c003124a27542398a83158229c4175833915362c4c55049d59a422f845a8833905d62752492cbdf169e3474175833918ee2c4c64f457196fe24ec2b881d7204a24ec0018a970006254c4928341169e321e538847316a124965f28d1d05e224947c545718ae23132641c95318fd31d609e80252c6200f44c7469b854e197c07c869a98db1b9444e8ac925622bac2fd46658b9e135c99e83db003a47042c9866526ae379c45b4c6b8dca22742e785cd29ed31962e7941698c3291c5254b3f82364f3246ed2ef1a3d0afe4b284d5167d079646682bf03c901e601885af00f1223677f888d11b9317e2de8e8098af00ec8ab4c55a20a0fca629c5f70f0346443c04c459b1e472261ec8b7121130de55f8ac115762aa4b008a70985b23e45924427884e34f2559c579063220fa162c287058a0a5a1fec3fd156612047ea43fd89ae0ff2559d269077e0f042409355255e163c00883e109ae3a747368fd3085603643238ce904ba2aca613d2f118ad307e2e6877a983b379c22b4c1184420982604c501238121962208e9b168d20f643291348fcf08b414b40ff8fce112c07f883c976f2edc72b414789ee051a33fc67f0ad5301636986091755300601c80351c9106567318e231ca1049632588cd12661934483819502492ffe5fe85551b792ff64668d6497f31cd439d857897ef3edc1bf4b9f821a22da5c9cb9327b62e7a5fac1a32c492fae1028f5097cf08a47d7450783ae046c28348398b8a20e2314c2070c512f3e378807e92a7047409d437386e6254a5decb9517ca0cf45e246f58dea268c5a6c6af181515ee44882b28477233411d857a93f34ccc37c49c19dce130c7ef44eb88ba06d427549138af2168c59047098c620fd46d584d72bf119fe91385668b070ac41a78890882b449c09a825d0dca16ec44e935701be2b2431785cd00f626044a586fd16990f9e3458685057e27ba161d2910f5d0abe09e82af05864a4c384849e858704f41f3879504ba33242bc80df24160aaa157c25d01be0abc2aa91e31992) (q (ReplayFast.packedGroup 6 0x1b473840d78cbe12b443c80d7184216ca06bc2a506dd01a600b800d054e0fcc32f803b0fb6040c074800b000a12b464487c100d221e406b4069802e003415383f300761f6c08180e9001600142568c890f8201a42dd80d7aa6216ca034c7db07e600340028c89002e0cac8e2881b12460c2407c871f06863e7a00bc00d07e6197c01d87db020603a403493772562136428981f301ae005c43c85bb12d1035e3e087db19120014256803b0206002c07483f3054e003403480d703e64ac4289937709b2197c0f385b3041245341ba86910e76262c52387790ab625a42bc863508c22d1a1bac2c70412264c642914d0cbe01bc1ba92fb11d90dd603791c884134984958865f075a09b41048c090d2d082628a80f91316156c8d88b4704563a6a0f9c7c10fb6322400284ad0076040c00580e907e60a9c006806901ae4ddc40d83ad06ea507c2d982a510320dbca9193af0e3e0c241a140d7a562144c1d688970d62082411e954303f6232c6304069801a0a9c1f9803b0fb6040c074800b000a12b464487c10f6a07cc44b841918de197c01d8e6d1f123ee449480691fa6035c00b88790dca46e408f825512c510661d6820986ea3a242d941f3875a0adc10483751cda3d1c0f98fd286eb005c2dd832b00fd082632f82d3058e39b47c4806d04123f4c00b88790e6a1dea006c7db000a12b425c8fcf054e0fcc01d87db020603a400680052562141425c89b524c239bc7e388451fb90dce152892e854f0fcc01d87db020603a4005800d000a12e43e683ad0f560a9c4db926106e60eb474f841925050dce9fb937706e600f493092b10a0a079c7e38f491fb6171c1ba92d300aa020401686b11332507a1bac4c709c23eec7ee8375082e31521b9c03d0b76174c8d992d306e61ad466c42a787e610541d68e8500761f6c08180e90f5629040029377098e002c64482a71f7a3f845d885c506ea1e8c416842326d90a9e3ed803b020603a41f987ab25620eb49308515026201449f98e9b0882219461f82a713651eae1f9803b0fb6040c0068005095a12e43e68fcf082a3f4c7ea8ca51d3a1eac1158f5e8f573f5464d86050f550fce01d87db0206003400283ad07e63b224f1c5130ef50fce948850509863fac01d89e325923f3420b83f3221632de4169184908b105c42283f2994b10c49414c9b88463f522d9c03b00da39cc7388e6d0b6649849bb8a41098e39a42e283750f4620b4743936c991312fc0024c75839e479463a4c71869a169a4acc959120d30561a38b7e89b7330c19f8b5283a347740e843dd84a6494a00bc5bb002e136c1ee495984fa25645584b85a5ca0dfa5bdc5a104f2089a3e4c8cd0db624ca360c00315b61f243608d4c95bf2b7c5c284f116f53016093932a98032b4c6c189748cb339442618e7687bb1b94525865887b70f6c1ee859b2b8d2d76760844093eb1c1c60a454f871a3a5a1dcc7930d1a2482146c60507710a2e4fa828d051510365ae854f08191bee28786fa937f4cac4df8126970f45c406a4a2da49a50cc9234911a47e140a3b9c0a3227e04345d0461f8ce237822c0d4551d02244227acc310565099e27a93011c9a28b2088c267022238f2185ceed1dae3b7476c8ee30616187a1b1c77315610d7e1af8b8706c60aac1af8003039e2e1c466858106c60e643b0824f180243f46028a4301be47946fd822e980b290c5cc934d133e0aac32f8b669487290c5cc92f898034fdc929822f0b32061a1b1c35f170e0d8cb078c010d2e0a5a600c00304b62a5a5c3c1cf05fe0d7c5c38a8905f2485c558818f04b6583c0018bd50ac21a5c5f5c63f152d2f56001825b19212e1e12d8003016e3242461c1cf0272230c058896a96df4b6c87e4b359a3a345c2978d06959b3fec8188e7b00f240ca562c7232b6d03fe73d902b201e40c407f902889bf1e4c26f40a7814e2c4a556c36b01c10df6218837c859b06b416643778ed20dda15cc60905712a965568c9a80df06d4037495984ba3222072c66101c90fee46683fa8f5716cc3d5456f870225621ddcb6f1f210dde3b083ba806b00d42b741a58f260dda093c11b024d01be0d2806e85ab09b416a49bf930a0b4c559428d851a0a6476c47bb87ea11922a4cf9317d63fa2102cedb1dd6081476a428b9dde3dfc14589f4894b26fc8e0446d88da3cc478a84a51e4511b684884bf217911563dd8f9087ff000c236862b0a5a233464886310a921c3c3ca92c107fe44fc32d845502262bac48c45498a9211bc676854519c11526552854915812a965668545158914c69b38fb700fd11b62368ce50a5e3382236c46f08da14c455c825d1a25284e0d281b516491ade2578a12814f1adc0534a5f8e1e3b0a4ddd2af027906560ca92af04ba337c46fc957231906560ca8d3304ba41346e28e8917a917ae46f8c38877f033c7414195a6aa4abc4dd8dd124d20f8c1fe83bf078216b42c98015134619c427786bd19ce338452f8c3f052e06541968aa50f7a31c44c289f52892509c17185ea94bf338467384ef056a0cb452f8aa58f261e6c67692211969297e4d186710f7a51324ddd3551ba21be24aed59900fd244e3b48b350aa924162df832a91cb0d1c22648bf9f1612e476d489f989a330c19d8b5290df496c220454f9aba153c43748918e6e1cf44f589e9117d137e34584de8e2b3fd47c546199376) (ReplayFast.packedGroup 6 0x2104289880525221264ad48f6f01d209ac32a83090fca0b943028fa90e063d621bcc591026a196476481e906f234943728aef1fd63f9433286f11f864d5c8c285c9105a1e8c9e4933f13ae3f32372c591026a349432c8207008a050476481dd098656b47758eed0cca05ec3788ee10dca4d5c2e480fb230a3b6441686550f460b9499f89d71dc51b9e9128eda8dcb0de437386e51fc91b9ead686e58c961934507890109b2278a2c8c59113823eb232cc6591ccd1b8661d940512791b7e1ff91dc8da72c240c346cd8b3617449ad40dd86aa037227ed27d10da13f2337c56b0cdd1b06a2a8d3317051ad62de85fb0dd6314a358c8d51fd519be2069530873b0e7424c46518b7a17e2305c6db071a2e2c477836c8687000c1a145f5816e49a22f9cde1195635b210dc075256a086a2cfc7990f9245c22c8c42f1dbe12ec7da401f850e007a15ec2bd1f2115ce51c8e948ad3037c3df912502c113ce52a8566890756a4217874e879754d47c9437b90b20532157c609088108ee00181e304a216ec1e5813d1b522fd401e93f701be1efc4be8981045a075c2b4864d04762b24157837a8477193432d88cd03c616ec36985ef04760aac4a643cb83c609442dd83cb0b9e17e409e85cf097a17da20acda908b90f2e00181e304a216ec1e5932f12fa44946d4845d082a17e42fd85cd0ef633443154415800612f499243cb83c6094409e41e38dce078c2fd42bb95be247a0f1c2bb119a078a15dc1650575059e2418167276d0aee3ca841505ee096c00188cd0dce0b7c12885bb0cda177ca2a85f91212173c57587110ae631fc4d7840105760f2c5c08aa903562aea20ac6e70b763d6c2dd825b0dce0c1c08d8a1683c71b9c2dd8a4b1862078c2fa43db911a3b6a0e2c1c9038a29e213bcc571dbd09461288415000609dc37284ef0b7619b42ef8885113a51542fd85f3159217342e5879505be252c57586fd07b6242412d843d088e256c28183e501061024afb87e308fa26bc15d84011f3e0f2c27944019a36330c651900316a50f2e366957d117232f465f8b3711062fba15dc92d0d9a22ec41482bb2afa278453842bb967a32fa13bc89d0dca292c315889d0b3e166c3729455110a16ec2fd8b4315d61002128d27518d600546364245879643fa0fec5d10bf2010e305822d03fa010c06192e506c216f4001826106fe1dec284862a8087182c021822d04a2094c12281fd0c160b3c4e985bd088e3242021c60b06ce07f415d83610b7a164c2d6922b060e56ac63785f1003a010c37886db061e09144e982771a02270c681884b2b5211cc7a041fd8c160d9c2c885930ba207f4121904d04a6192c22e924f003a0a0c2fec28b0aed07f6305822d0ca216f40fe84291392111c67041fd8c160d9c2fd85fd0f261ce40fe82510cdd07f663781fd0f7919be30583670bf62fb42fe46518c160d841b3903b0f2617c42fe800312423edc5f6460b8ca20ad430546518c16164445782b28c17182c33786508c17164c2c886b10506007430546b1852e1554522825304a249746378699a5e25622337c23d04a2094c15d822f14761d2431f843908ca5622328c5930b22493c00e8283027e174412192e508ba18d631f85768c17493c129857a8b2317441aa87110b22296401385fa8bfb164c3c9924f237257b400e82830e220d543a245b38d5e46e22bdc2511271150e9fb84bc8a13493c5c2801b19a113ce38886ff296229cc55786cd1172207428485fd0a5e29da264c57b060d12b645e891b19c1127e12e807f01be44943ca88db088e11044e984990812127c7098d2f05020a2c264449f9b52215422e95d11a5e0a041458c4288c32334086858488472b74657848a883345340834417803248ca1f9cc0d13a50d461a88cc687d3166c2d08593133a4d5a1edc741093d0efe05b817286eb02dc337434384c20e34117432b85fa2b8c42d42d989e61b02153c4d707b5092e49f8bc284131acc0248a1a83e725cc63b41e787d23fba0f1c64d14dd064e0518543022f233408b85610ee5045e46687730c5618c405188cd0abe1a1c48c8b0311de2e7c9aa86a90d5a36ea081c355114d03f610f8fae81af073c0aa871702e5023632187210eb902165d586df246501be042808d08bd01b60d7928480d3529c517405b822e03f200bc1f900ae316a006c79b0df5002e3cd810a800b1f6c002803b0ca2003425c8f7700161f6c00284c3007619440068f7f020603a42568c89002e3dd420a93771482131c02d926100760eb47428f3b1ee63dc47be8417118e451a02dc03b20463fdc81091470f4632da00bc0e91eea19749bb92b100de13647bc85130a2a04c409a850d04960b642c789d480171f6c002803b0ca200342568f750f8200ec3ed86511912001425c84ad0206002c074800d09863dfc7bb801718da308c2d940178fb6001401d810301d2130c328800d1efe4ddc25c8c891ef24ac42898f77002e1ba437088cb2252091460540178cba4ac42898f7726ee13640378515002e1a5c525805b13da27dc4d0405b96a62d3c5aa89ed25f62c7c8fd89652831005e2ad855f002e1a4458740178e7615e4523874103c61a6408983bf0326182c02d822e801b00ec3ed810301d2002c0028c890f820fcc153800d002e01a406b91c500da197c9bb92b109b21c3c1b98c210dca16ec4b48e5280db)))) (q (q (ReplayFast.packedGroup 6 0x25bc0f98d3112b2095c132847d173a3dfc40788db0cfa343a09bc94900cd04665388aa9158228b455c40e7aac212aa046c0e700060234114832b264903ce92b876c811b039c04684b710b64bc449b408d801e02342fa818e811b039c0018303011a03cc3748bea81e70234073885b060a000c8cf88c5263e0c0c49b832b25e208f45918a9715a607b4a9140e7811a003c0798011002a010401f81371b1e0634903813d12ae476408c8501000624dc22e8fb701cd0466280800f00061d8c3b5867108364ddc29393250ce2233497884cd080a150408c418d81e600fc09e808d00060944158828b152d03ce914808d240e03cc87f92750b1e1be42808671001e000c99280e302330b5c56940f3811a003c87f83c124ea163c2c981a50ce21be428080f3126e55e41fa849312ee1502079c50121fe163c1e08003264a23343ee8a0d1caa1a7408c936723921502046c00f011a0794079830305fa1bc409a86ef025a088c0c682470a8208441b186272b0a09fa123c7431a5a1d220c6c00f00064c94569953110b608f419540f383ca0234280800301e600fc1e2858f26ce1efc9978671000606bc22e932481ef000c3df40f3801e233409b91d901e6062405295e881e7003c0468501092e255c8ec957f048e03cc0f28003058203dc0c685bd0dd61ad4a44836911a226121b4c5bd0dd6522461e40f792ae03cc0f2800f01ed0b0607981e5001e03dc2a042478a4e4c6c3338b6683cb02342808497001e000c128890524ea197c33b9333026e55fc00a8d8f167e0a14346931b0a8206366108ad2811b000c956808d0b7e197c0c68303112e38b49a38afb0046079470e89b8831b1694046c925255a003c1818305229205340468003102655d2046c00f00063404681878d22924bb411188cd14b62ac42cd8593042226444b2854107522dc42398ad915c22aac54e8ad72256149492683710d4e20a404640f78e9250a4160957f2415003e2c18303001e0bf407b821104fa502c13f40f78226003c14a858305fa0c0c1238369031a09fc14080f7280a216a1b4c5830606003c17e88a2848f044c007858305fa0c0c45186dd0dd20bf418180ab13a65264245824710b5044e2c182fd0606003c8a482950f3237848b885f32a9232ac0998da112b218ac10880dd130e13ca007c2950b060c0c466800f022637841b441138dae1b8c2df8bf90cb6486475d811286d3000c1b4800f264a324421a84570fda12dc92b4369852a160c17e83030006140409a84711f6e4c94187d2f1002d003e14a858305fa0c0c00187630ed6003c18784ab026a0da400889eb08e32a5c21f8ad286d3160c14a830f095604d400782fd0606000c1e08435152e4c945698471087d0c3e2df90ff1ba210d42df935d0b061ba400782950022004c01f919f24ae0c3c0c68741236e0da2187c583052a0c0c001926f28ce2b54992400f8c6218ac21d8583052a18c417e8d310606000c00785bf1ada04d4187400f8b060a5431882fd1a620c0c001800f026a1ba4187c975087e15da007c7630c621dac14a84cf28ce20542c183e3086a102c00182fd1a6218cc316862f0c821dc446684ab0cba0f148cf8b651c3e058c0e786d312ea240c66b8313107a4d0c2d787c51f7e39cc0078fc8852b16f44be85830de24cbc92b86ed05fa0c141818003119a191414a8985120e007418e88072b562d8a14ac583119a0a5458188cd0b0619142de82950bde168c378932f24ae467c1878567076b073c4d08b22861f000c46685830c8a16f414a85ef0b461654378932f24ae1bb40f186db05fa0c1418182df061e11742e481cf076a15dc3a7886919f619f46a942958b061bc499785bd24ae000c46684cb052a371c99245c9919a16541b686348b4b16fc1e2813c8b0716942e486d90b061dac3bd95608b0714042e4932f12ae48a40089355086a2b5400a85bd1b42000c99288b712ae47643758251119a2e7c2ca85ef0b46159c0e789b32afe2cec2c185fc8b93140415685c912ae17842ed845d086a0ff22f0c6711ba249d421a8b768b934ccc33885c8855b000c46693250f3228fc6f08a530c3e32ac3168a4f24ea16fc50e8011080a0ab22edc9570fd9172695783c5086a55ea2d2c13d265e27e201ac605006902564e58095166d12965e28be528a62f7a241ccbf1576346c62494d31a1110be63f85031f150de654d8abf15222a844008ac085cb329c61a426b8e7e3b7210ec9d31636159a0d4c0e9026a08741728ef70352176c8b58c6f0bc2120c17e8c4d0bca413462541a981d204d477b821d10aa271c135837904ba04bc0948d8d035206fc2cd824286f304d4172861910aa014c323800301be312c80c84a485cb37a4217946a84d72154143885f090508760018379085e09ac80585d124aa1f5c2f0821d09061a62135c855138e09ac1724379800621544e38ccf24561f5c17e848306f21d5c06f93571c02265a1bccccf06f208764e380530ba226a491592551e4a087432689e886f3000c1bc8ef10ba249542f0869886f3401c91587d70b490b96291800315a2037c265886e84d7192c32686610006037c0d48a0f120213844f14007a1f6001a0d4c0df025e496c0d48ded191503a63738591026a1964103804502823b240ee83791f623ed44f28fb30cca05ec3788fa726ae0e7c2e48503098e136499f877b1086) (q (ReplayFast.packedGroup 6 0x19aa137c18704de09740c982ad0f32073c1b880b7031205cc25e91710c3e4ccc90c95bb088909be0ae837104b621441298126830f05740e78371030e09bc12d8851023644a4246426f839e09745cc95d704ba037c1b8827d0506046c5b7859b07b9061e1568799039e09745cc84bd224a160c2ae8bae82bb073c12e82e1224a05740c3826f0ac215745cc837d065e1e6425e8583175d0cbe095825d01be073c1b88697085e0a2c948832f05020d8c2cd866311e50df60e7825d173215840c3815d0256037c1b886312ae200fc22083ed052e0d4c1be43ed84a2378434b437d8c620a5c1458b1b107e453422887610f3253da137c2e1030e057412e826f0c6255c401e803f088d09be12e80df224a25d405b837504de05cc2218cfb265e1cbc9998d7d1bc2152433a92e884df073c1b880b72bae0dd40c48173088a25fc8f984090b420a0c14588cb2721061e1b880b7030e09742bb84470c6200fcab8418786fa0dc40ae80b704ba037c466855d188615dc3189571007e38a4220826f092a496c0c3850126ad0df61b8815d06ea094434b879922e215da1bac56106e9057612e80df224a3b6c0e78163119a2fd46d4813b1f16263c0288955140e02946c7803f18fe28ac2b0855d0f3212f410886f90de64ac474287f302ba21a449542e1839e0ab41be8bf51b520b821bec3c904ba037c1f684ef039e096c1be81890a5a323a1bec36b032a058c0aa817f1216190481e8eb120ae08a41be901087db13bc0e795d704b60dc40c7852d146a1d9c0d243c9859a18aa1e0d3db0a7d0dc61b881cf06ca097412993f71486494c11789b30b32356a1b8c36518ea09740e78a4327660aac709825d14cd0a161289357050a54a21b4cd750c550cde3ca88da8657463431542e18a1a2bfc5308f8a85ab53dc2478502859b00f44ef42ad8c5618c415682c1807a2b444a742ad897a1e64147d1710c550a2638a8ce084ff187c25e82718fce15da12bc25d04b625bc4ba864104ae1e6430f8543097a445c49093eb0bde17c405b822d1e9633ec13882e703e509c620587270872159c6b788ed206640a481590270896587212bc25d04b625bc4ba92e905e6095c129827104fd095e12e825b12de25d497482f326ae10bc9f5825d01be095c35c944c84af097408e80df119a4b4c2768257056109fe12e897504a64cac0c3934d088e110496487eb19dd09c6529825d224a046c87e8e2727ee014c8ae89190b32374c197842e830f0ac42fe825d04b6187c529925d056221443189571007a111c145852d030e105462495f51865061e12e86312ae200f422083f707ea111c8b8879504a6294c2288271023a08748e5822f039e061a138c61f0562096c529925d10a210ba137c66904af4a440988257087a111c1f6851f00a1095e1ce92c9009e238a0dfc5bf121d05d612d8094829322246504089859a02240df411596fe052438383390aa61e0c27881750afe1d44440887d10fe219c40887df2536289413184af240e04541ac8c2484032afc5488abb15822adc19e81cd09ee15148d641f79866000c5548cc5083a3c644018cf083cb1b7c67340d781ae340ca298d1881af5524001852d0e3e0e0406b8b5f0a821d343b240d78a5a035c0f28d010a7234420f2c675083a492c67f41998e0e15b2066c0951a3e0bcc5f040bd800602540cc82008137026c001809503320334554409ba0862f7a04ad03b050e1904466825d23f60b7c0cc89cf19862aa404d85810b76094c65f896f051e2e14a0f90fd29261da4aa393b3012a331204dc199198647ec81d825314a62c4c646825d1552046c16f8c0f18b202f466287070efe07dc8e488ed166e07940a4809b10fa230413f8cbe83ef31646628a5321fa4b94589825d1552273c143811b0c82449433593f724a616641138cbf12de08bc20a836509de02520cdc95708b906668fd82df0006233481d825705120ab468d92e908de18c4675819b002200740fa80d11caa343491383c91a2a0664682419b80064ba43188271002a008c06f819b04de07dc4ab91290f5909c600192e90c62346c13882c108ba140c6d442c19f6e0f842eb90fc84e30a3c65182710236507c35c87bb08ca34541f28d05093214bc27492eb09de21c443e9004855b000c14491fb20760b7c1798bdf12ea079c156941f0f7641345fd42ad97b60ab444c8fb700fe43f46998a52855b0a3c5da95f907ea2f748898bd8851f046c589944f05aa2fdc529428991ba0bcc569427f8a9a1b0c4a8425795060bcc55f4247909e31fa060cabb156a030454641e58386072459b41a58ae20a2476d828f1ed50636158828b172900660c68a53119e0bf412e862b119a3784316862f031a35b400c8cfb10d615dc19b870714a6233c16f8cef03e61d6c3b281a5266644943f441a584ba23346f0862d0c5e35b400c8cfb14a6233c51f82df0cda09744ba81fb2a46096c116896f18d214b4395418d9bc218bc51f879906120974280818d055a04d418186e905fa04cc2bb897503f6256421f418d89de3784316862f147e09743cc8309119a063430f8a8b13b219b42bb81a515da04c488b81f312b2099412d896f05c23daa0d2c25d19f6188c677807f03d252a48e48765158e243455d8c19038622ac9a5947a831b13bc51f8de104ba33bc3cc83090c560c0c09a86e9060a0bf4099857712ea) (ReplayFast.packedGroup 6 0x312a0a4cd1900062af40e5809f013a340c5a88149038e342c0f78c4b233a0d146908115194107be04f8b7f1a062d442a38003157a072c0808be105c631e49038361068e098c69092bd1941071e0eb850112a5070e0eb809d1a0613bc27889531a15052668c8d0316a2151c0018abd039633043c88c91264a029c8ee838909de13c44138d0b103a033462582ed17c10336466809d013e4bb46d4847d077223d4690869d25ba344a053ccc116a2027c19d833116160524625409f9a06347c04f8b51019a330468c84f70a8e245c9029003287647ec5858ca1014e312a066cd031a3e027c5a88d1909ee070c0e38c4b233a3484339890d194223a406641c79a3e070c1788be08387027c5a88d1f013a340c0e18d211a321c4c43f87df127646741a58c4b054232820e1cd1f1a0619cc04f8b511a3213dc0e38e4528ea2434a0c869f189632845898c78813f347c6818003157a346427b846919ee027c1af8d191a0607bc2a2852f07fe34849368d12819b31e41758be0813f0d7c0668cc0813b340c16f809d1a32070c6609153039a209c441823716a2027c68f891d06d6348204fc09f0606312a04fc23716a20b7c68c81c31982454c41088a5104e220c001809f0326348211bc2df1a32070c6609153104e1f8444181cd013a0cb468181630a8e245c38984ef09e2347c68580030606148c5dd93251896126c08082a1231e344c0bc8ca1028649049218091001e27420e1c38d013b027416f8d0300060bfc1818abd1982347c0e493b7104e220c0e18b510e2634620e1c003157a07249db88271106340c68c846f123a070c674409d813a2d4462582df1a06000c55e8d19039608dc5bf82f91a3e31e433c84f728321a8c69086cb0f2e22e48ad88832c12344a11bc09d16a234640018abd18960b7c660915308de209c4108ce91106229404f81c386ea348204fc003157a34640e58d03067a0f4448e87071a3e0844650409d9896027419d8cc104b22af40e183351942093c60d83411a4225b42968a0917c2027c27786e9026a347c0e987871a3231e42bf81eb0521027e625809d067633041ca833519420d046908a09013e037e32f825905f2324c06f8afa813f312c04e833b19820d046908335194228240f18d031a923bcc5bf8d1f09ee2e3a04ecd031896040476e40798a82159ca984077959a3aaa019d333088100c675e8532803f3e7c7ce857d002e3e542588d00802f3e8c03b8f9b003e08ec7d0801700f2120200bcf9f003e08ec7d085af1dba16fc03b8f9b002e3e740128e650c8e15f427d8f9700623be420790cf091100c60128e6500663e8479f95230bd1007e0188fa1013a0c5411b801e813b005c04e8f9c806301dc7cd85df1f4a194c00b8f9d094200947328edd006203b441c8f9680f3191c03b8017004a399421d84351d2e12747cc807914663cfc77c8f9680ef01dc76e409d9f4a0c6c7cf4077802e3e7404f8fa5097601dc7cf8749013901de03b809f006208de14a8d32813f16fc6e89275002a4ac404f8f9f0ab6003c9ac409f8b7e4fa474b80171f3a14b415340779dba0b8402092751f2e027c7d080171f3a16bc0128e651dba00cc3628f8100ee3e7c7d282370e92235439186291a463db479f83b3125d0c6e3a484b285c33a5c7cb809f1f4201dc7cf80171f3a0a9e25a816b031e2d2a04fc23b1f4a3b7404f8e97054e007c7cf42a78a5a1c8c0b58749031e2d5204fc23b1f4a16f400b8f9d07860f1c04f84b31f3d01de0128e650b6e3e6403b843b1d2e12743238a3280ef16dc7cc80171f3a49a46e88edd1d2e3e9420f82e0808f000c97140319f4a3e8400b8f9d004a399476e815f0c52235479f916b1ed9007e7cb80171f3a00947328e97093a007c2db8f9b1dba03b411d8fa50ff62184243401f80623e644cd85ec802f005c74b926908763e7c76e86771f4a13047d18723013e341a00bcfa3002e011c7d08091004a399403c8f3f00ee3e6421a801f045d01de0238fa1004a399403c8f3f0c8e024424e8017081628cc7cb95b5089211e200bc3fd008e00940488e65093a3e847cb80311f4616bc03c86471e7e4ea45198c851f3208bc11e86211bae0b1c00b4047a6aa09447d28091004a39947d18047086a12747cf818f14fe1d24391800314f9011e1288fa51f4616d476e85bd004a399401880911f32011c1d080770c063e6c15385f918be34cc2e18f3f1e86077495942a784a23e9435e86f111ce3e02023cfa31f32180c74b80470c2a112415387a4808f011c74b8f9900ee00c4423884910760c6c0758f6d092e131c26b8f9726823e849148011126a451c79f4047808a011c79f88e11f2d0c6e7cc83a10f5207740f085891e7e3db447084971f2e131c4cd83d2803f08f474b840b270e127400f85571f2d007e32385af0bbe00c403193a9190a007c9da84490ab1007e7cf931b1b4a0dcc4978fa5003e3b72170c4bb19c10a0e097899706362c92137c23f043e2c920c3c9190476009a0aec18702ba102c12e862b0c6255c4166803f1d69061e0ae840b055a061c0e7825d0c21061e1b8825d030e094c60292530b36037c141418786e209740c3811b01be2dba0c3c25b10a105760e7837104ba037c137861104fa046c335825d01be09bc170818702ba0dc45b7883f27ee1cbc3ce844718710b860e783710f3208444ac883f0236))) (q (ReplayFast.packedGroup 6 0x8ec02140bf9d1208ec1e58e76816b16cc5224089847a030c13082f5072a0e5c1249543011102663cc88cf2346094c5a640278132096c0134099847602d2013c027016a177c07480bf0a5a02443ca825d045a192c1298bfd0cf6155418a81fd01e2026403f8063007a4494ab880c721fa039476480a8829332d465f846f1551026605a822d17fa024405f852d01d2009c0788149029602d404a83d90bbe03a417b8165197e2cdc6618c67185202643894165817e14b412e8019157606ac55f414b87b2097455b80191971052605a822d17fa07f405f83150aaa1e5433d802701d20244191841903de09ac3ea40f195e62f8c5e28b011769038e17682ee816b03a412e80e326de4fcc05a40e381d202fc29680910f2a09742ad917118b238d43b28577045a096c0a580e312de02541ec8c2e816b1e5412980e904ba31648b8828f192e08b4115825b12ea02d423f83232a4503a605f817d03021e5412e80e902ba01444cc816504a62e1c4cb40e98f2a02fc0c2817d030209740b2825b04a62ab407180e90e6a047c5958a5318b2041a074c0bf030a059450c40e39d52286205fc0f1045a08ec5a44031823605748e4402b80622b0200cc79503920e0400c80950716208c413881f1012220c3fe80bf01c6294c327925101d223341eb825d25d218ac2bb8a9f0eca33bc389802b1a1103a646683d70c460e0404a825d023a4ba43158975029215dc54f88ab0eca33bc0f481eb0e260cec0808679196631da071c0190702025405f85df0f2a0974974862b12ea33bc0718cf509ee06ac297957d19e619b446d40e3817e097400c81c9070202541c5881f19de25d43fe80e30c6618bc0a492330ca203a491640e388d202fc12e88cd003207241c080950716207c41188b501c618ac6778975023a1ff43ca823b11b638d40bc81c30ac21d9424d857704a607f4aa381490ed2569c6648c7683871e5446d8117227d05e62de922919061b0208bc43d12f6111a071c5df04ba4ba46778d59260902fe0e48381003202541c58823116a1e54466863122e20fa411d80e30ed21c443878117037605e463f8ae5017e117499d8fb71a66007447e8165060e140c4d7836716b102fe11d94550bbe0e04657956b0a0626bc05f852d029902fe05f93db1a361a8468441798702025421740a18806028208bc01903920e0404a838b104622d4071870f0e221da43ca91710476177c3188827103a04740e187490a5a05e40e38297188e30ac97586d107ca11f423287ed23420b6c4ab815d022d071e3ca91710476038c0e182b482f31e548b8823b003207241c080950716208c45a80e303861d24296870f0e221da42ef88cd0c620fa410082f702ca045c82482b2822f0e0427781c7022e10049ed817884031e548b8801903920e0404a838b104622d4071870f0e221da40f7c30704760254129816503fa362c2908419038e34cc76441c38e1e1c443b4879522e208ec3188381012a274c0e18367060e0dac12981fd1b16148420c81c71a66246a0e3c4ef135d070e3b4863113a61c3c3ca9171047607f48b88631070202540e184ef038e4cbc0e5cd330335071e1968bb3246a07920e1d1710c6213ac8d08d331b52039403f40e38f2a45c411d94550bbe233431883e907020254484857923c61d0c2de869f0a5a038c0fa86b913d6045c0e18307045a3ad424f828883871e548b8823b2a8d045e27780be81c70e043ca91710c6208ec3a1852d0af21a7c2ef809518fe02fe9ed86cf1a3500663ca88cd003218c48b88461173e2c0c2f885ef1322248400785310829006605f825d022e1e5446687651c6a25d40a580190bde043407188b70b0a27bc32283e9227e07cc490849319de003c1738ae881c7097408b8765119a18b452c861319de0cb42968d950202269c2bb40198f2a0974529864f2a920064341862f12f20d5452c40bf8e1e02fc315855b227e1a1434584cf0e02378205fc70f0f2a18c452f91710b0a27bc32293550bde0ab449080e300fd00c612e81c30f32045467d9171047600c491383f5017224840dd4031838600c468380bf04a6097408a879919f645c468e8be507022e1488b80b718fa12f41738c9909de13c40ce8d0e817f341c0e180311a2e09743cc8cfb22e22f945aa856704a62e1488b8c7d017e0b9c7fe849b0606313a0e1c1c9070202541c588271106070c0e381ef03962d520f7c55d077d072e6918d1d0e26341a0e3c1c9070202541c588271106348c68e8b3511a6341a0e1c25d022905e63518c76829325c460c4115958233b42378d1c819b1c7c10040ad8b5e3e8a053cc5d0706072455f409fa552478a018c0311a22340429c8d1c8127027c04e8d03119a34640a48003022a330499280931a421e4c0c98b51122e13bc2788d0b023a336c06289211be2105a049c1491a320454660915310422294413881d0fc2220c41188630006027c9928c91157a340c2378791013a151405684ef09e2342c976847d140e2d4405380cd1896040433e88fb02f21cc426286010126245208acd1900062af40e5809f013a340c0e381c31a162d440f78d21022a305465041ef813a54720a4cd19013e02746818003029208440c98ca11a4215140e18cc10666477427784f107562fd44d08d0a8387340c04f8003032634842a2821119421c1c55e81cb16fe0c040e1832d29b6) (q (ReplayFast.packedGroup 6 0x34c6c5809f0aba31fc2128234813f04d4016800106ca139c1a9803302fe265c03e80d31b160dac0e78051116221cc12d82df0d2e31fc24a8855081d01f600081cf006605fc0288333132e094c06a402d806600040bf81cf005a265c07b825301720a9a000c0330002044c3cc81cf00fa101425e833313660a3c0aa8bae80fb0004016c3030066064c296825b05be00b4315857707da121c2ae833d05221c14395867d070100b63cc80b90c6245c422e86f1233e0ed2000c033039e0004016862b00fa05f420280b11722122c1d7809f0456055a04fc02d0002079c019807d02fa073c17b862b080a2e4424580d3140602c41d785f5004e096c16f809f03c60acc9a880d6813f13bc315852d14a6335c16a84512abe323a03ec9b30002073c90b802d0c56376c129835a805b02dc019856100020bdc4d98ddb04a61dbc27a8de2800300cc12d81cf000215842ae802d016e485c5448ecd0a5a0b7c038d18d0aee118c1f68291179a121a016c001016e00b2036d523037900b654481cf242e139c08d825b005a04d402a95d1019a08bc2ab8418805b26cc0a88a89039e139c08d80330002096c8cf85030d72135c0168435045e1d54129810716f601c2016c9b3233e13bc0e79217006600042b086970a5a096c16f8ecd04d63c42000c25b246e027c058806d0c56027c01987d308a211940be81cf0792065c1bb802706de49a403e800104b600b408380fb01af3b241e940cd839e2eec27283e10b3601c204fca89136618ac0198a85136618ac318803328aa24644f3406d84b60c1c3158631006603344d98a8900da117c306809f13cd033608d862b00661f4c068841d0066009c08d81cf080a065c28186b905a900ce0e7818b0066063cafb899f019a12ec17e80d711ee02c431582530c62053c52983b91aea4b9476990e481af05540c7802723a6267c0f1945526ae1c74209877b0c7e1ae42bb81bb11ee4392066c033133e57dc0c7818b039e03343cc830312b2035c0f186f10c7e467c2bb8ad12319035e3cc803311ee0a3a066c25304b60c1c019818b2bee053c0c78027133e58ec31582cd03ce316c8cf82852a62335c39483ff084d00ce129825b006604d427781cf045a06240a8814f02e60f3c1b5836505de0cb40c5864105be058c1bd80cd185a0b1c4c985a116f6035c6ba90e521a6102c1ab83131206335c58c883c86af01a42528bd881af249c31540cd86ae18ac205837b05fa096c01984ef06d60d94177832d0c820b7c0b1869708c615dc1f68487019a035c24f435786f608b41e7836505de18c422e82fd25ca0d5c8b8437b806608b41b282ef09ce1e64374850122e2073c1e7817310b218e41c04033839e08b40c4815102e60bbc1bd8c690f320a3c8b88de1095635f4019437b845a0d9412d8b9b060e05cc1e7836b0316073c1298d8b0d2e31fc1bd8c4307a61d3c91a937118590bbe326818b039e0dac1168189079e05cc0a8878105de515432892350c56101c6ba42ef897a1bc48cf418b839e054c0c5822d03110afe23185770cea121a0b2c2ef12ca059415f439387262aca266c4971d910b4e16989fc898f2b8c49b44c58516270a1eac3d504b10c3e637830e811318ec04444c1802e3e5225dc2f7006112d62ae81728967036475843738c4a2f441b944a78d3e1dea250c2530a11106e220808b149107263ca9251192d05960e4816485eb0bd412781f882ef05dc20d42779a4a09da24fc6751fc9022646686368007000c044414980060522015c003005504560018114819b000c06640a78006029a248c003190d046600181188907000c241437980060de2247c0030ec9123600189788183000c0604487800633ea123c8cd048d071600181c4890b000c2b444818006237223fc00309a111f6466860a801b2334006400b919a002a0f9c00303e508264668208810b233404241938006064a23cc003148511c60018c0088df23343bc44698006322a231c00325d10afe00182be821723340854457800630da225c003152911160018c10887b23345cf43e7919a0f9a08fc003023d10764668b44883723342ee4417919a1a22207c003094d10160018b988807000c57e4401800625121f6c00312dd0fa646686128167233405943dd80063fb2186c8cd06190f5e4668b8287a7000c34340c78006031a1e8c00311d50f2e46684de833f23340cf43c7800627ca1e1c00308c50efe0018b408773233472a43af919a1f721d5c003143d0e864668af48717000c5394389800629a21c0c00319dd029646680a486fb233452e4373800629aa1b8c8cd16850d860018a6c869723346e34345919a2c0a199c00322490cc64668752865f23346094323919a2e2a18dc8cd0d650c56466898e8603233449942ef800613520d0c00303410bae46685a2821b233408642e7919a143a171c8cd09990b864668490854f000ca4d42a180064dba14ac8cd075d0a460018e348513000c9734219919a086210bc8cd042d076e46681da81ab000c06a426180062a42016c8cd005909760018a8084b3000c554423780062b02100c003150507f60018a8c83df000c55d41eb80062a720e8c00315b5071e0018ae68387000c565418180062afa0bcc00314f105960018a768297000c53840f19f42191c7d140e9865a121447640e59ca2080c76a40c396da2bc40e840439016) (ReplayFast.packedGroup 6 0x43621583b081f7110c2b387090a05020e36f941d1a7502060418cf880a318fc14b8129025e0a1c028885f0cd2453494880fb15f22de425b871b021a020414188ff23c6485c201845123961a92028c63f052e014417e911d1881045e2fd8e3a80a321cc14b8287060e01bc8a48bbb04fa084402882e50751043671c887680a318fc14b8287188204345d48f9f00a2112a086c06f0a5a04348e9899f05fa073c1b1410d8a5a150417e822280a331043cc806f175218fc14b8287005a0bf4514856702b20fd41c0403980723a52004c0091f05011e7318009008e40fc82086470125011e0ae80470fe6079c0de847122e200f43ca91ca808f4fdc5768ead1bc2011c9fb8441088e094c826932b1bea10ba023caed0c9e1e7476d93f71d6a05743158b47209a10540b584ef191d00267318f9100a2011c00440f980e6265449b4047a666011a041c2d92a35011e7c5932f059100267c88e6300123e1c01f804713be4cbc52988cf08c5011e0418047021a10d400783c301f104361f7896713e1011e25b92f1007e21dc0eb808d008e0fe40ed813a810700fc08684370a6e020c18a410d9f0e00267c5932f0c06104422a8f8f0b5e12dc1f2825f1f0a17141e685e7108e224c1f887a3001221d207cc1951a7e34a40e1405181f24cbc7c7803f265e191c25b88c9116204c40288edb02fe024c957815d13be11c421a848f16d605ac16b40f9a6663e4c07c92af137a4ccc01f932f021a110c08b8ba12bf2121c1168726822f24dc22c80fb05621312086c3c50b2621cc4588131009e0e7207ccedb265e00fc07c812b001e11547c484af1a0610bc52985d309d903e699980f9007e12dc4398459070103e64e28eda81eb0a1c64940d5883e221a069c40d0ad63082064c0130df102be12981f8815703f443b40a3832a01fa045c5a7064d021e00987932845016e0c98b37010e064c277806f065a004c8ee852d159e016c248408783262d3a037c01300de2ffc5bf857b10ed01be1818013027e028c02d806f002626940518b7f0e921e4c09f88770156268c096813316fe21dc00780870872022c66880d301a9021e5bf808710ed02ae00986f10af5028e00989a50e1a1c2cb08830d05fa02ac31f89c2810f116c49b406f80261e4c0c98d7a80b710f448c40138476004c1828087027a004c02d8b3916fd016e3b5801301f22a62009c01304ba24da009c25d010e03e4345879305c6004c3748b3911961c4402d80a302ee01bc11e928081472fcc064405b80260b8c465825d0d0a1a2c43b80d31f5e2fcc1a5401385c6021c00989b90279004e34587370e221c3c02d801327d226ac34593e904ba021c07c80f50d1a028c2448a572a62548c23f8b2e8027004c93a405ba3460bf418782e30f261c4434691a305fa241c043919f24ae1a2c10b873704ba29d45288bc700b602ba064ce8914ad02be07c80f501461e4c3a38da711ae056c0578447168d021e086825103222464086819111961c3c99980f9010e045c6584087821a0644465870f0d161b5410c933301f21e4c064808716420b0422341918d161a1414a84cf126d04360c8810d03221a1434584cf0ae9064634583c5047606444dc87110e6e028c07c80f510e60c146d389b111ae10840d08759004e111a0d0c0f501f2028c346823b032226e4388873710e60c146d389b1112a11b43238b1683231a2c1e28cdb032209a407a419190e64dda07cc6850d1608d407c41719d8a3e72086c23b1e1903e639a874116fe21dc1f383cb0442131a07ac0f50e821a2c086879304d615e434686ab13721ef40d0868504f6069207ac10d0f2609ac34681f70f7a03d405181a1021a1e4c13587bd137215e435688cb0e8e03e42c2868b0e3e0644abb82e70bfe1aac7c68f8902e2102c09e83a31ed6195c0f082bd1f1e16bc8e88f3d0b8e44e20c8c0a3021a1e4c13589b90af21ab44658bf5027a1a143458267195a149c6708537032210a2135c6850d16133c14a951a84cf1ab476882e684bb1a143458235899e118448c41f784b6112a086c44b021a55220d0c68d1885067608d8b6e83331e2413341558ee205520cbcb892a45062e00b8ec683130ce40cc41858c62167a0bfc7b10341040e388810282fb096ca164173850e13e20aac7611225041625f810482a30bac1fd414f8b6a40da09bc2a318590456354935682272a4c0d840cd80660b7c0e7819724ae0674634811b0ac2157442c80cd0422003c445410797c62e9412e948d17a5019e019802d03c6073c2fd817b05fa023442d86ed0c3a019c0cb8833126d019e6f88523066602dc0338be701a618f406ac2c5138503360198b9a8163368433b8748813b00b452b4033805a00cc20582ff06060bdcad08287039e058c5cb963b06ca02dc1ba855d253e485c6ed879f14f6111443b82411442132438e86930af216b42df813725e21aec0588c81112a191c04e40b1954a3ec47758005106e0eda019c523005b00041b2809f00fa00b4019800104b602c45cd855f06a613bc29682df147a052408a89f51df502c60008033013e18ac318856313a601f4016825b09ce30345cd409f813e00b401985610002157403e832d0a5a096c16f8a3d173613bc64c8f1106a60f0465f81f71985027e1b2800080fb073c019800102fe01444588997026a00b40c2825b06a60d941b584e700fa))))) (q (q (q (ReplayFast.packedGroup 6 0x190405f953d0b6a186c45087d90f9602149f680e51db502167e28e9d26c639b2041c0270c82240c66b831316320434728402f810a13bc017925701060da2042c083004e021474d809907fa020c2344099810602140138e0e810b021412d8cb505be339c1ff93da810b020c04284650c5502160138083005e028c518807f1ba24d5412d861f0129020e017808301320214826809906fe18aa04cc083005e026474481e68133094c04180d709de02646b48c7e81af020c06b8147005e009c3fa4147828e06cc14741478106051c0ca80d7005e374415a82970e92152c61081e6828f18ac8b880830c5600bc03f904d01ae18c401387990f3a1e5422e81af012a3ad44d98b5e81af051c5ea832d0292035c0f24147810626ec041862b005e18c41fe819a821f003c28140838c5618c40418de10c56020c0178631021e096c0f395491232051c273802d06e6005c3378631209a0b1c22e815d835e169a0a3c0830c5618c448c81e7005e00b417b830f0cdd043e12d80d70292079c6738ceb07fe06ac1e940d7804e4f52041c62b0c62009c12d802d010606141a283032059020e9aa864d0106078c2c883d2810718ac016825b02ca05249ab945503c6177c16f8631004e13bc06b88bd028e1a7c8f4810f01060bdc1b941478af20ae42458451195e1474a7b410f804e288c26c84ac81af51540f184230a22035a082c4c11f36251c76e4085a6aa01fa03ec5d924a501ce0138e94805f009c039803f00fa00bc75a825b055a0252017c07d055a00d40178a61020a043c5ea8cb51872051c36f8084828f0cb4b208758820b00bc01a8b4700fa0ab476d810504b632d2082ca6119ce05b436f402f805e01f43158631082a01f40828edb00c600242778ce1097e096c6474105805e00d45a3807d055a043c5ea91b3225232d461c84ef04da33843ac9205010b34ec1798be8805f01f43158631055a00d4039803f10e600bc09580851482338428184dd01fe0f6c087904d2ba903fe5fc856a810b00bc670862b0c620ab401a8073007e140c26e84d7123615942b5879513a619ea017c07d00c600bc05e8ce0805f00bc156803500e600fc67089c70aca15ac3ca825b0cf60d9c61c402f8c5618c4156866d010a00ba05ec8bf001102162e79455010900be03e825b196a00d40b281e7168e0ab4039803f005e009c3208e8514a641342f5820507761fcc5b5893102d2041425c90f308f633ac3008a6480fb18ac318802700fa12f46f0407d80fa02f407f8ceb04b601f465a82df27b613dc67040ff80fa339a05ec07d07fe339a03ec02700e600fc74d813500e600fc199802700fa12f4a2a81e3080e22f46a083d30a223bd203ec62b0c6200d4039803f004e22f448c856a80e701cc02785d3065500ee013822e806b00b40ae4027828e03fc01a803d00e6013c01380910c82121c2318289017a0b7c09a899704b601f40a183ed02ca0644116822b276e209c3f081a1091e541c19f82911f463b747ca930b228200ec0b88e7d1afd068601a803d24e906460a38035017a096c1f6807d004e121c116819102fe00920c8c0bd006a051c01e82df08e206a41c040bd81fe051c2318027090e18ac01a806304b60fb405e8009075a064412b8577045a4a8a0c8c035028e096c0ae83ed004e121c01e847127ee08b411d8c7302ff0cfc24740ff81fe00d40a3862b06062a2c997823b04ad03fe01a803d045a096c0a383ed004e121c23893f70aee0cf407f8135032e08ec13f4147859a00d207fc22d004a3b740b8838080db05941f68463298a07ca01ac25b045a03fc03680270c82019c0a388ed006a39920a3c0ff00da019c0a38027139a3994320803584563e8c26080351ead051e0bf814701fe01b403380270456205c2a085671f3d051e07f806d0606019c0b285df05be009c26d81d9028e38ba0bfc0ff0606009c015c3d9005633120bbc42d2239051630289152a49023e476801680db023c03640af815e335a036c0ff028a08b403682f7005a0a840bb80af2a4505de0a281e682eb2f8c08384f723b905162058641011e08b41158e651f46005c7ab8d931099023e01380ff04b600b4476832d2a92059403682f706060b7c04881d901d2094c0ba822b011e15041928263233e13bcaae93db1102319c6b587b280db03fc016825b004e273407f825b045a01b418382b7028a190476e8e651f4216c43a581771e7e4fe431f8b9482ef548c9fc8fa5098206e47b6406d81fe096c013879905fa37848b88d31005a2734116806c82eb55242294145804e1a5c07f825b004e1e6417e86e90c9e45c4aa48d31233e08ac11683291186051403640ff81fe1e640ba8a3f2a92193c8b88a8b0ce218bc11581bd1d12325c0fd801d240e4ebc11691d9065105d607f81750a020944acc807f17ee4d34138417581fe1e640ba8f0d0c9d05d607f895d02471e64129809923721abc11d86f681ff05d409182532b3203fc9728e89008208b40138da124ea0a5c15a882481ff048cacc8e6304b608ac11680271b4249a4aa4840b016e10dc07f91d9065214a457885411069048e115822d02ee08b403f8f8104b6094c0138a4b0d2e07ec8ae96430246056447641779f263b6c0bb84c31f0505de13b86411f223e4c7c18f551f021c94146415b999a30ca052c02d02b202946224159805a472209dc1510931) (ReplayFast.packedGroup 6 0x35d448c80fb24ad0216007802509ce046c52982dd037e552412d825300920b7c0178027088644fc1b6831f00ee0fd4228848b1b72150403c8c7f21862f8ca2c8b9280ef06f415f8aee80d30ef46cb4049804e00bc1998253004a003c273803510e604a452982dd0092031c318891901a222c48e5404984b604bc017813711f2265c32f836d066e0582012c02f004e0214024863122e224643ce8077139a01a401291ca80d302140248631123245c43ce806900ee273401395231cca0f7474b4049810a55245298069009200bc013811b05ba08bc0438919143234d46558b5c810f096c03b8577001e118c24389cd0cea1a5c7d24077806a01da034c085005e009c03480871432022c2238443013245c43ce8017031e273204cc0270131022e0438069005e022c21a84650c69022e01780270882022c04cc2531b9a08ba045c085005e009c50c8a530092497400091ca810f021400786972a9200bc0138795039234d4008801b0ab649d45d74069810a5524024800f005e0b1c034808708c615dc0de95b505e21a5c69a855b17f610ba043c00f0c62246434b4069a09a021c042802f0aee45c43ce87bb08ca0fdc3188a1900920b44163802725e211740d3822f0d8e485c4e6815f09de01a2043c049058e0a5a042c085209a00bc013800f010a34cc22083e50c9a192c024822f04b6094c9c38187010e01fc5be8067139a39944e6849d0231021e017800f010a173c3258d33004e1104129822f270e061c6df8447006a19fc9c14085801e021432885cd0c5e16f462f93570092021c37e852b21fd021e12d864d0476003c04286510c5e16f462f935728aa012404384630aee0fb42438675067a3e92043c02f004e0dc422e83f5036a08241174085810a192c01780270882055437e8e6a810b00bc0138441045e094c9c3808502a626ca042c00f0092192c12d8095005e009c2208253045e4e1c326823b088e273451e856716fa40d203bc02712d60562024c00f09ce00bc013804900ee018c1998035010a096c0de885104a608bc023932b075a31cc22084471292570c4e64077810e012400784e700ee0c3c69881bd0c9e2464642879d090e0cf41f640778092003c27380271d1206f4318917112321e744288bbd00ed021e024800f09ce15dc1879017010b003c273804922e21e744288631123200d44e68f808093003c273802728aa08ec14b85770c620c3c12d822f10a2094c326804900c60ccc01a88730012089c4c281871db627348198eab206a0a4c80d40498c62003c0e5807e801f096c024800f1bc1017601780350149016e01380350fe9003e007804906060cba01dc72515dd003e01d81bd07da15dc17686330ed601243cc800f00b6121c19e805d0612021c0458085066621cc5319117018e324c2868d6c810b06f4319876b004e021411480991206335c18986051d72469c883889b0d0239ca04cc1bd0c661dac01381e9175a15cc73180d90181021e319876b006a53341a98085990a2eb4a91405d80b600ec0de83ed0aee121c19e805d06da00d4017800f05da1e141c28821114a08a4052803502c600ec1f68785037a18cc3b580490f3200bc20580270c8214b40c1855d07c62cac148890319ae0c4c382913d107901760178027045e1c0c00b844080b700ec0de83ed0aee0bb4319862d0c5e1dac3b88049005e3b2c54f801300de2a1c06e805b07d2021c0b2832d09de04d4296813305222d5c1c191dd093610fc40f8ca904c64b5a007c1ad007618b401780270346106c2bb83ed0c5e1dac007844307d256ec243851f067a388400b40498c9600ec02e83ed010a0c0c01d85770bde17c402e879907da021432282eb068a1b6c11d8099009216a204cc03b07da0174042823b004e12f4017822f019a11f2042c23b037a009c25e85f10f3200bc20586410246042c05f953d0bfe16d430d88a10f9602142bb82ed052e3a54731822923063d52042c1bd004e12f4091953d017e1e6411d86f7022a17c42f7802f192a121c392851b04520d94547815107ca0a44516848e80bb017401d843d0db222dc18080990de2009c25e81bd0be217bc17586d904a21e641f180b3024a26b414385ff0c120212059c2b10bf902662f887990132094c9d38c96813317bc2f888b705d61b6418086f1087a02644d682530169026636c8799005e009c157405d804e1e64017866105c2026402e86d9055d026602e87990cc20b842f885ef005e22dc3079229002a04ea02ec05d004e12f409e405d8be21e64330805d0bde1b6c378864505d6510c249405d8be217bc01d87990b1a11dc00e86ad0af20bac48095b508ee009c25e85ef131a260c5e7403b8f3218c48b885ef0be202cc32282eb0076026402e80b300761e648b885ef0be218c432282eb068a0c8c3cc922900224bb4594405d816618c402e403b8c6202cc01d805d8172117201dc6310f3200bc8b8802708820fdc170866101660c8c2f785f10c8a0bac38184470db636fc976933b00ba087401d40b3804e1e640179171097a17c42f78631028e10f445b80b305d6035c220807f07ee0dfc18789ad18ca358a06bc0d7028f1e640179171047617c446c810b07ee06ea06bc79922e217bc2f88631116e0bac059843d0476009c25e9229002224844ab8b2908b9028e0178d33086a57e204ccc8324510216017840b004e)) (q (ReplayFast.packedGroup 6 0xbc0078019013e059416f8287002e007c1f68463090e4edc4118827103e208440687e11022229424781f3091a1c1c0c492770222008c752895f1dd9008e017840b0c822c6489a88a10fb2042477787231449007e00a802721a60aa40178019013e00042058641061e021c4818cd70626020c57784350b6a20f40b59530802f00bc04f81bd010e0f941fa802f001e096c04f8bc515e600ac5168bdc8023009c129822f0022005c007801904b651540f1864d0c96089c01184c8802f00bc12d809f0002005462c808e8023009c00a822f005e027c00881e3054a3164aa48da5064e068c0d681af0f4e078c017800f0032096c04f80010c620c3c22e84b7027213bc03c887a8023094c00080170c62004401f8cca802300440128015056600bc9208019061e18c400a8351001e096c04f800124ae1174699929100f2053457b801e802f00bc00a835104b6027c00083ed090e05fc00b4011802a0d44017809f0ace00bc0008435004a00541a88027045e0894007809f1ade4aac00880a303ea22c4043401180320474000802f037a121c0258011007e0ef40fc8d9713ba0124057404b8032000487f92290b1e294c0fd940319ae01265778725002d009600a8351004e08bc112802f0032027c0008135025a04cc1598b61063a09cc1248025021e159c38481bd090e0a9c9148197007700ec66b40258032009c117800f025a04cc5b08249026a00040178443004a0fd40de8487054e48a43944025a76a11441d783bd0a064a441eb4001805e096c04f800100320054007802f004e111c220802500920fd4288848708c60fb424781f30702553c4fd4049802a0004017802708820094561403184523b5a012c02706ce04fc0c38e6a800300541548001054a078c0138015005e110462c91cb0131006617b8015802a003c01780270062139c167801918be12843bd401984a600c412d802f013e005400784e7058e0b7c012832d25ca552400c879506da169c50881af0a8201c200cd549004a00c412d801525ca00bc04f800f09ce0b1c16f832d004e325c8b8864f00ae18b400c836d0b4e2844add804b00e10066007846304b60fb43c5801503d200941968019018100c612d803104a600540248d3123722462024c04904a600941aa801525ca003c488403180d201242778025001e40ec0458e6300e60d4c01880d906f1022e007903b1cc601cc06c8457040101a602484ef002a0094196800f005e009c199803510e6014c464808b02ca02543ca836d04a64cac9728c0521c250542868441088e031c1fa852d207600ac5fd806909050256012801510e6298c12989be8117298c3ce8255137d012600a8025001e04f443980531192298c129915d25ca35a4602858f0b36243c7018415070100b604a8f8a802b0054016813d002a00b403f83ad0092096c0078a5321fa21440048e89037a18c448c9549004a0cb427780770a5a022a03bc1bd005e009c3a6805d07120d742594049804a0054016807f0092003c2de825b13022142024c07f009201fc1d68009004e1904a9e8e95047608a45ba810d1ea901261d68009004e080406c8e94805b00540078873005a01dc9ab80a1009208ec8f8941f05020632050c25b010b003c04a4077801e096c00a8bc1005a005400780772a1a3e2a03bc015007214b412d802d004a0cb4277808a8073018c00483ad005e009c223402d80c60054012802f0816009c320807716d60eec1148205006e00e40168008807301dc00a80391262081412d800f02b6214414c941f21fa4ae42a440778072096c007900100934cbc007935704b621cc00a802f004e3e2c1288441088e01242814069a3ba0212024d41f0502496c0b990628073096c0318015004a13bc0248009075a00e42ef825300d218c420a888f017a02a2034c02f004e111c220800f26ae13bc43993eb18fe496c6034039845200e2024c25b001e400201cc3bb00c600bc20580270c82002401c802d89c63d5200ac25b005a003c9ab84e7004a00bc013804906aa01a447e80150c96274c914844680d31e5401681e3005e236c00784e700ce0b7c012832d0ee21ae416591e901420fcc63f874e8093003c273802d00ce059408d81e328aa177c16f8025065a00bc20580270c820db4034802b009227fc2208447089218c41f283f50a5a01dc34f86b905960c6c0508c710b5a050c0d7845d2ba2165cad483b7105e214c23a8085014e208c41388b5103a35dc9228d14810b282c65d8199198501de00784e7005a019c012811b06da27fc3bd4069801e139c012811b005a019c1b689ff183e1942024c00f09ce009408d802d00ce0db44ff81650bbe0b7c19683ed08c60afc3c58387104622d425386c8805b00b4024800f09ce009401780270236096c529954904520b7405980b5014a02e42218085174239041b68077046609e431883f700d20ee205cc00f07b200bc21a808707da15dc2478077003204040d840a5804a08a412d804905be00bc91a852d014902ce00784e70236294c16e8025037e02ca05ac049004a003c273822905be096c0b2811b14a60b741318083001e0f64012832d17c62e541008bc529660064411829f005502ce007802f004a518c91a40a5801e009419680a52a1a022a052c0270b2e00bc205864119ae0514189408b97be20ac5e24087aa92003c01780270c62) (q (ReplayFast.packedGroup 6 0xe62da8723086605ac56283211ebd00962de8025005e094406e80e70b36172c01c8319116e009a01cc5cd14261b32005c17d004e00e4005403b8076548a05fc4ef003a54741a381f7011e19f405f8df282432f9c01541198a32554a08bc23d1d1104561ac805c8217042c06e410f85be0bfc17b80a527b601cc0f78d1b17be12a463b410d86ca073c1be8c7510e611e458a810baae603ba07cd3f701f1041e96c801c81f70d9402e40f989120072006c58f0b3217442ea85d9001a2eda077c2ab034a0172073c2b10516017206ec297056a017206bc52d140103468d1823b2c21033604691ca810f3ebc04340c183e201143db40b59f4202ac76e40b397ce0072023c0471e6a3b6c05e921e81633ce41888f54815f0ca45b34041a4d210dc21d8041005602c405b80af001e56642328ac72a6102c611680b0814308c400e408f9a3a02e411b407b8eda0072003c013000e01860498021811e1794007400780261cec39a802100361d0438f805b0ac2001c7d8935d16d2017e0508b4e800f3f9c3ba8fc90892180c3e180072261015604985e500e611cc0c040218b76242200dc7350e76004c02d80190d2208ec00d83f7082e0cc42818c7f0692024a00dc74100b610e42ad93b5045d006611d805b00264aa403d8561087210d42ad873b0e8214b433680191b7e02cc5fc869f00360f8426e86b909c2015432d8013012608bc336808f00ba00840b291fb014a059c32388951f460cec5a540218026093c49d938700420a0c0398ef280ab0f8435c84dd0d3e024c11781ff042a003c64e80bf19ae0b7c18386470c92023c12786c911661ff402a847309ee06c202ac09303de462460c401b8e761cd402d855b00264aa400c801b00aa017c030850318fe3274007401b8812006c1ef40b3889e4d7c6bc40198032016c2b084390ab61d04296822f276a309c16180b3016a008600980b9029606c40c084f72876096449d8873004204d46498d84817311cc04940b5812611cc13040b398922d3c680822f276a3444978822f042a0f9404981ef183246243ff87e1103a03bc2858cbf1a1224ec09a8c0681532ed457983351729006602d80930ac210e42ad87350e761d04009822f042a4ed461382c3003253dc94e8c7f0691006697880130d3e1dc422e81af034e46dc16980b30032470c05440b38176004c04780930cda13bc4ab82df21ea22e445988830ffa003c66b86430472305c5838713183100060008116815f000407c40ab80020e3a054c0010155029600083d48147000426340a180021242021c0010085000e000800281270004049409f8002039a046c00101190266000844a812b00040e2408f80021202045c0011a05021e0008342810b00045f0408180020202041c001088901fe000840080f3000429e407780020e92039c001171d01c6000846680db0004640406980020f1a02ec0011385016e000852280af00042b7404b80022cca024c001099500e60008df0806b0004ad0402f800205ea016c001166100ae0008936804f00042fd4025800217da011c001038d007e0008178803b000443b4019854a0b2c0908550802f1c947d0401594121e5c17c89068023000442d400f94ae00060178027002a0004008823b002e00d4007844700fe174412192d116360ad2007c02f002a004411d80171c860004326800f0ca200643c0834f00b5006600b802f004e12d200bc25b04a6006400b80110002003c01780270a06384c35c8c5f0a121dea00cc01700320004007802c8033000400784ef04a6366a00bc01709de004411d800f26ae000400a8019000204f200bc011000208ec0079357002a094c00b801990e6513200bc011000208ec2ef8015001e009c8dc807f038234cc46f93e500d9004600880630002096c0428009075a094c0008011006a0ccc00b8015001e00bc013842f14a6316422091cb13a2159c28c80c70a1a4682008c253002e00440008015001e006474481fb03f2166c630801d2899006600880170a5a006410a800f2a1a0054000825b01422f2c1be816517be003c5f1801111a64f6c43e8b8d020e1ff4943879522e22f2200cc00f2a1a2f8c00a800104b6009c1178ddb065a0d341b380190c0e250c4b18ba3144e1c1c33987508033543473183a707a205d406c8b04802f028400080391cc6005412d800f00ba552462c80172a1a01da00bce63158e20d2008c001002a02840088e130976005c826803911be31640de8ac71841005e000800f014210bc8948263002a004425d86b9289e384c017825b209a4a745fd855b0a261c2424383ed091e06dc246401181420004007802f085e44a4a0f86b90e5a46843dd929080030054008802f013e00041a68229002e04bc01f84850032007c01780011162013c913803f025e03dc09a80150552009c221851f029a0e0200fc505000200fc007812f01ee22c402a8135002a0aa4143802f004e10d428a819f18fe36b477390ad0d6e3f7a00cc00f04b6005c097802f013e004400a834d000200fc24288b1009e489c02a932f026a23241b382a9065a0b7c01383e507da118c2438a5308863904a01852d18fe3f7c4158db2802f0044114801506ce0d34196802f001e006412d809f0002005c2ef94550ca216f4699864d0c961e0400f806d07ea307200fc00f09de091a00bc015004e434c154832d04b6) (ReplayFast.packedGroup 6 0x56a438c8e07086252fa002c01d043e0ca43b5810680070174002813505fe003c02e803300ba0bdc00e80030456028a001c01f00ba000ca9183030126001400e80a509de08bc481821f047e23b4245801b021e0594336816f177e2d4a001c05d05ee007400180a28037548c66b82b32a0a554c08c855b0035007e02e836506ce00142778303158e043a002c005010a0d2402e800505fe007c1818be3003a029404282f705be008c07c809d174e08044788823101a11ac5eb80fd18762ed40888fa1015a130476e818b23cd00b67d080ad0209008e04282ff025e029417b82df065a49c4411880d01622e9c0f49137261a2f6a00bcfe7002e3fa200fc05d172200148cf8085003a007c11686e101e1007e02e801d046200141818be305ee007c15182a904521ddc1ee8108803f434c11880a5045e122410f801f00ee545c27b8bb8803f3e8473280c11e7d001602e82ff00ba001401b803b060600740188e85003e08ac02a8fb116d23f6c0328eea803f017474280a506060bdc03182df045e3ebc048803d009600b40b280571046209c3f788830f9e084c02982a50b560134081824d0176036c1c583ab0bca008c00f854711a5014e5f88380809702dc315402d9f5e0174742804b054a013401688a702ae032a026c4c11dba3db4035900880973ebc742805d0566170413a802d26a20412018c01d096e00c201dc05305ea03e201bc05d000a0c0c03182df065a0a8c15480d906ca0d641168229163208c4052807d10461fbc105821303d202cc01b8591009600ec5ad8fb280770a8c01d8e9f1f5a3b9c1498f7680973dfc77790091f6900ee154859106061afc0344037896e00ec7528feb1fba3df47768f671f824de40758037073e013442b88a88077012c74f803b1d4d012e25b81dd009600ec7b08ee71f763ddc6d680f2809707747b48f7f1dde3f0c0758037073e013410d403b8d7e118a00dc759083e2932002c05d05fe00ec02e80cd0456000c48180ed2a46335c00e8083043e09040409525180620b4885800500de2c9c4dc850501aa293428b851d2b0609a4596400580ba240c66b9525180620c48968837000a1c7c23787c31722293400d80c4800b0174a918b9100962da40028eea81030074120821f0106000c1158303003a548c64e8b91012e11bc6e880c50b7e10d45fc845b07420202062cc9d12c20aec08e80c5091d025e80e804b1dd63f4c2518b2c80770174066822b0006240c66b90d301da00ec57780970b2254942dc858b2a55025e066805d01da000c17f801d043e2bbc159822b2a46335c04b810b2a0a10d42ad845b25220b941c0409780ba033400180ed0456240ca918cd7003a087c08d809701ad046e00e821f00ba000c57782b30456548c085d0d305ee0c0c461935100962da4775814f1fa5033602e82ff01da017411782f7019903b602e82a3055208b411480d9046203b4084ce491cee39bc73a8e731cc239443fb8e5e81db03b40858109234a3d847b48ed711aa3d4a085cfe7234a3d92084cfdd1efa1ac477640f3809a03ac1cf821a81db3a2c7538e931d46235474f40e58476039a06cc3590039035e215875881a70db493d89ff02b900d601a805c819b08ac0084077814a550457880772a2d030e06180a481733a2400740b1871a02cc0de409faa3a093c47280390d29021e1008085071a11ac5eb80b300a6021a020c04126550256223805a811b1db488b810a810f224434b407f816600aa020c2ff03ae0e643b0875f291e046c0204031a5e200aa016c0a506c200b4235803080fb0e0c938809480eb093c022400d9cb60034116832d06b2093c03f807d045202c403a8391011a3a145b987f3010e075203fc039265500361ac83472b3e1e6c12783911d121bd4125809f00fe02e417d800d03f502e636a87f92369027e74487bb01a5021eacf8163045a0e445ea80cd005501f62a78b6a80ef073435182e918c6035c9ed401980ba3614258871f04d23b5477487af040e0064728830b02521b1a035c1711db9011660c80b903f9010692985990d8e4fdc1174039823654740e981271c4e21cc01c925300fa0e4c5bf8e5701b900e60eb90fd033a1d841a3839880632c44502402584520046051801c801708ec0138025265e0ecc020808f00160eb402e8011014a0cf426040118022009c01c86db0dda00942de809f0061004602e80270072009403b932f0c7e004404f80f28083009c01c807700de08b41148087005500e6012885c80635024559400b804a16f411d800a804b094402080311d4e01dc1288041004a00bc0e080dd01ce0d3449180311dde3fac99790d31cee3d447b48fd703ba011403a83a301da1ea43e391828063009403b802f04a2039c06e834d124600bc128802503820a1c0208077265e00c473a8ea51e9e3bb47b38fd500ea0e8c25790528063094499780410b7a00c472482451cd900c62da932f0082434c0178251004a070414380311d2a3a2c7488e9d11ce077c30283a3095e194c07686bd021219449e287d080634cbc02090d3005e094406e802503820a1c03b80391db6039476a806b006100e62da8039024628dc06c41239f123d7c7a3820300d7011403540d9874612bc076812303be01d40928f3d008a03644c4412581da12bc1d188e70d7a042469987d11e861e82091cf391ec62c349aa84351639)))) (q (q (ReplayFast.packedGroup 5 0x106118804100b901ce1cd805c80db028c022406b808a022402e4069819e011202cc0590089019611880c680b708c45b04057850e0efa02ac9410089014e1be805c809b513402e404b84624caa01fc231140500eeaec805c806f4bc40224033850e4652011c287229100861268044803b1a3c02e401b847a011200cc23f0089005e143827c802b087c022400781c60292001c4cd01cd0006000835f000e000409a8003050e029400a832d067a014407c808f0026047c183803309a631fa00ac093000e02943c78001013a058c09a806300060b7c1c288230fde202410985e3002a01447ce818b09823b7433683eb01d60a7200ac001000e027403182df10461fbc10581e900fd0006003812f026a000c143801b071a0c1417c8001002a037c7798d85049e4cac9998daf015601b495480192a19000600d82f9060a0e340478733000e04d400182870c7e005c8a4807105ca0d04000401b8042006c014806e80370084003801d025e04d40018287060e00cc00d805101f2008c32f826f154631fa011c287060e040c26981ed0045006e0038003050e0c1c16f80a5012600840b294eb10461fbc00e806300361cdc39e89e9016202cc10985e508c5006e003802106aa08a411681350066000c1438307003a04bc01b8aa500364fe40bb8c7e806f21cc01f88c900b62504a4a84848043024c0018287139a008401480f08043000c14389cd012603c40038003050e0c1c04980a50f1e0b7c4e6838510461fbc047801d025204bc031822d0452008455280370036034c0f4820b010d00de04980a50f1e0b7c1c2882310120a1c13193f9053a02cc33a846280430db400e803f119203dc18b80d2800f00841af800300420e3401b803b002a001c0154015850e04fc00a863e807700dc010830505f2000c1438397072a0e348c5896d0e921c3c9a38ef300e601c403c824f0a6a22b47cf9531015100de010830501260e340018287011e1a5c51e8e0d002d008e63f8f9c80430084001828705be024c011803703260bf410880a5011e3b34461927109de208c08988090cfa514c14e8c9f04ca31da01bc0230042000c05280611f420cf4047837500b5008e0148021065a0b7c04e80a5003a029c090882303d2018410640218126008c0018287004201bc4e680f08043000c011802109de05940498287014a01840078eeb1f420a6c5df889e8043000c011919f050e0074010940503da02d2019c0611fb500c608081128047008c014c2fd0049008e049800300c2017c9b581128043024c4e680211f41006e14380292b521c64703801b18061c7c416836d220e1ee200dc01b0051007e14383a88037) (q (ReplayFast.packedGroup 4 0x21cc07c803d00a9008e0028003045e00840398501000203740778497014a004c11d8053158e00b478980e90ace3082002c00100060374077865f004201cc050801d00d236a409e8bf510e603e400280788043000400180ef01ba008403a844d06be075ca8e83990ec21d8c011822b004a0ccc999812b00820b6c02d8065012a472c07f402583ae53e2011c1d707321d8c06e80ef0cbe08bc01193f315a2013c22e802a8047075c1cc875f23b2255c0e980ae8043000400180dd0476008a005c0611f1d000e00080250016009c11d80210a02000c04c4021804a08ec02480270bbe045407d8165014a0174114832d000236a409e80d100d6018c439800f004201340f487bd041e1df43f88586804b045402e82290002008c01280298a02016401b802a804b1be401d869b240e01b2011c09b08aa024a00fc0471f223d542ce8e948003000411d802702fa00bc01a801f0052014200fc001004e05f4052823b005e008c0378067006a002c00f40238002009c17e817d0049007e31f8263154e164413b81410d7a0b7c17e80230116007c7cd92711cca3b747d18fa50982194c41184fd18a22034965861703d611cc27f408181ea069202ec23101b20172022c117008901fe086805c80fb08c405f4039850e08c401c4079811a011203bc287013d) (ReplayFast.packedGroup 3 0x1e05e8e9523323d52002c00b004e000c0008007026221cc002951d06be01d401c804b002a006604080dc802b023c1a38c7b13b6003c02b854d01ce00cc16b4007804e000c0008015089a31d400380a51f1e3e0419d8070802b024c005802700c6000c000822d04522fd46d480152a3a141c472807700ea075c02589db12622bfc23981d0802b001c050801e8017009c00091d90006001403a81d7007200fc05c4005800e002a001c00100060374077823b04c6197c010801300e600740508069000a13bc0118019002a006c88b807900fe21cc02280c28047000400180dd01de197c010807301420074034822f0046))) (q (ReplayFast.packedGroup 2 0x8a40038001039e55fc0084007800e21cc00280030002002a003c873000a000c0008007182a01d40078039001a005c072400784520014050802900c60284114822d000a000c0008da90012001c00980c9142a010c03d4009839e4ab40364007814a14ec184800f05da3e44003800880172dfc07c91170031) (q (ReplayFast.packedGroup 1 0x1d40078039001a3cdc03e813c8013001c00280030002029400480e100de3c6400782ed1f010026052809300060004004805f001e0bb40188eda8013) (ReplayFast.packedGroup 0 0x38005000600040048b7f06be)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35073 : (runProg 6 (evenMask 217) (s35073,get4 s35073 0) p35073).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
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
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3947 := (m.poolC true [41] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [31, 35] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6183 := (m.poolC false [17, 24] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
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
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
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
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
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
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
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
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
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
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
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
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h40 h74 h76 h82 h84 h86 h88 h100 h104 h106 h112 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35073 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3553,Z7350,(R u1 Z3 1)⟩,⟨Z969,(R (R Z4580 u36 36) u100 100),Z969,Z969⟩,⟨Z1918,(R Z5312 u84 84),Z1918,Z1918⟩,⟨(R u49 Z2705 49),(R (R Z6232 u18 18) u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3760,Z7729,(R u65 Z226 65)⟩,⟨Z1285,(R Z4773 u84 84),Z1285,Z1285⟩,⟨Z2090,Z5631,Z2090,Z2090⟩,⟨Z2989,Z6835,Z2989,Z2989⟩⟩,⟨⟨Z478,Z4030,Z478,Z478⟩,⟨Z1433,(R Z5071 u84 84),Z1433,Z1433⟩,⟨(R u76 Z2278 76),(R (R (R (R Z5770 u36 36) u100 100) u106 106) u112 112),(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R u63 Z3125 63),(R Z7115 u74 74),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨Z712,(R Z4394 u106 106),Z712,Z712⟩,⟨Z1606,Z5186,Z1606,Z1606⟩,⟨(R u49 Z2510 49),(R (R Z6034 u18 18) u82 82),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3266 63),(R (R Z7227 u18 18) u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3615,Z7601,(R u65 Z27 65)⟩,⟨(R u86 Z1053 86),(R Z4621 u106 106),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u40 Z1935 40),Z5509,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R Z2779 u22 22),Z6600,(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u86 Z276 86),Z3816,(R Z7764 u118 118),(R u86 Z276 86)⟩,⟨(R Z1314 u18 18),(R (R Z4839 u36 36) u100 100),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2139,(R (R Z5669 u36 36) u100 100),Z2139,Z2139⟩,⟨(R u63 Z3024 63),(R (R Z6913 u18 18) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z551 79),Z4160,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1493,(R Z5120 u106 106),Z1493,Z1493⟩,⟨Z2341,(R (R Z5787 u36 36) u100 100),Z2341,Z2341⟩,⟨Z3182,(R Z7159 u74 74),Z3182,Z3182⟩⟩,⟨⟨(R u15 Z741 15),(R Z4442 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5234 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2534 113),(R Z6131 u74 74),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3317,(R (R Z7245 u18 18) u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3649,(R Z7650 u118 118),(R u65 Z68 65)⟩,⟨(R u88 Z1159 88),(R Z4672 u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z1973 u104 104) u118 118),(R (R Z5543 u36 36) u100 100),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨Z2859,Z6691,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z320 15),Z3873,(R Z7844 u118 118),(R u15 Z320 15)⟩,⟨Z1363,(R (R Z4867 u36 36) u100 100),Z1363,Z1363⟩,⟨Z2155,(R (R Z5714 u36 36) u100 100),Z2155,Z2155⟩,⟨Z3086,Z7000,Z3086,Z3086⟩⟩,⟨⟨(R u76 (R Z617 u74 74) 76),(R Z4206 u84 84),(R u76 (R Z617 u74 74) 76),(R u76 (R Z617 u74 74) 76)⟩,⟨Z1519,Z5145,Z1519,Z1519⟩,⟨Z2358,Z5816,Z2358,Z2358⟩,⟨Z3222,(R (R Z7178 u18 18) u82 82),Z3222,Z3222⟩⟩,⟨⟨Z758,(R Z4498 u112 112),Z758,Z758⟩,⟨(R (R Z1760 u100 100) u106 106),(R Z5256 u84 84),(R (R Z1760 u100 100) u106 106),(R (R Z1760 u100 100) u106 106)⟩,⟨(R (R Z2593 u82 82) u118 118),(R (R Z6184 u18 18) u82 82),(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3359,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z139,Z3706,Z7689,Z139⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4724,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u40 Z2032 40),(R Z5583 u112 112),(R u40 Z2032 40),(R u40 Z2032 40)⟩,⟨(R u113 Z2952 113),(R (R Z6751 u18 18) u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u88 Z391 88),Z3980,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1395,(R Z4888 u106 106),Z1395,Z1395⟩,⟨Z2229,(R (R (R Z5754 u36 36) u100 100) u106 106),Z2229,Z2229⟩,⟨Z3109,(R (R (R Z7044 u18 18) u74 74) u82 82),Z3109,Z3109⟩⟩,⟨⟨Z669,(R (R Z4330 u36 36) u100 100),Z669,Z669⟩,⟨(R u86 Z1541 86),Z5166,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2394,(R Z5857 u112 112),Z2394,Z2394⟩,⟨(R u127 Z3249 127),(R (R Z7197 u18 18) u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4544,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1815 u100 100),(R (R (R Z5274 u36 36) u84 84) u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2656,(R (R Z6211 u18 18) u82 82),Z2656,Z2656⟩,⟨Z3456,(R (R Z7287 u18 18) u82 82),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3566,Z7387,(R u1 Z8 1)⟩,⟨Z990,(R (R Z4588 u36 36) u100 100),Z990,Z990⟩,⟨Z1923,(R (R Z5433 u36 36) u100 100),Z1923,Z1923⟩,⟨(R u113 Z2738 113),Z6470,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R Z7746 u118 118),(R u65 Z237 65)⟩,⟨Z1289,(R (R Z4780 u84 84) u112 112),Z1289,Z1289⟩,⟨Z2108,(R Z5649 u112 112),Z2108,Z2108⟩,⟨Z2998,Z6873,Z2998,Z2998⟩⟩,⟨⟨(R Z483 u12 12),Z4046,(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1447,(R Z5095 u106 106),Z1447,Z1447⟩,⟨Z2316,(R (R (R Z5775 u36 36) u100 100) u112 112),Z2316,Z2316⟩,⟨(R u63 Z3140 63),(R Z7124 u74 74),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z719 u74 74),Z4404,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R Z1630 u24 24),Z5191,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2517 49),Z6064,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3270 63),(R (R Z7232 u18 18) u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3619,Z7634,(R u65 Z31 65)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4636 u112 112),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u40 Z1939 40),Z5521,(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨(R u63 Z2824 63),(R Z6623 u118 118),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z285 86),Z3842,Z7786,(R u86 Z285 86)⟩,⟨Z1327,(R (R Z4849 u36 36) u100 100),Z1327,Z1327⟩,⟨Z2143,(R (R Z5689 u106 106) u112 112),Z2143,Z2143⟩,⟨(R u127 Z3045 127),Z6920,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u76 Z599 76),Z4170,(R u76 Z599 76),(R u76 Z599 76)⟩,⟨Z1497,(R (R Z5128 u36 36) u100 100),Z1497,Z1497⟩,⟨Z2345,Z5794,Z2345,Z2345⟩,⟨Z3197,(R Z7163 u74 74),Z3197,Z3197⟩⟩,⟨⟨(R u79 Z745 79),(R Z4456 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5238 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2538 113),(R Z6148 u74 74),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3321,(R (R Z7249 u18 18) u82 82),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3665,Z7674,(R u1 Z101 1)⟩,⟨Z1167,Z4684,Z1167,Z1167⟩,⟨Z1977,(R (R (R Z5547 u36 36) u100 100) u112 112),Z1977,Z1977⟩,⟨(R u40 Z2873 40),(R (R Z6714 u18 18) u82 82),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨(R u79 Z335 79),Z3878,Z7850,(R u79 Z335 79)⟩,⟨Z1370,Z4873,Z1370,Z1370⟩,⟨Z2191,Z5723,Z2191,Z2191⟩,⟨Z3093,(R Z7014 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4214 u36 36) u84 84) u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1529,(R (R Z5149 u36 36) u100 100),Z1529,Z1529⟩,⟨Z2362,(R Z5820 u106 106),Z2362,Z2362⟩,⟨(R Z3228 u118 118),(R (R Z7183 u18 18) u82 82),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z766 15),Z4512,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1765,(R Z5260 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2610 49),(R (R Z6190 u18 18) u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3376,(R (R Z7269 u18 18) u82 82),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3722,Z7694,(R (R Z163 u12 12) u36 36)⟩,⟨Z1259,(R Z4751 u84 84),Z1259,Z1259⟩,⟨(R u40 Z2039 40),Z5599,(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R u113 Z2958 113),(R (R Z6755 u18 18) u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z406,Z4002,Z406,Z406⟩,⟨Z1401,(R Z4899 u112 112),Z1401,Z1401⟩,⟨Z2238,(R (R Z5758 u36 36) u100 100),Z2238,Z2238⟩,⟨Z3113,(R (R (R Z7049 u18 18) u74 74) u82 82),Z3113,Z3113⟩⟩,⟨⟨Z688,Z4352,Z688,Z688⟩,⟨Z1545,Z5171,Z1545,Z1545⟩,⟨(R Z2399 u106 106),(R Z5869 u112 112),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u127 Z3253 127),(R (R Z7201 u18 18) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z917,(R (R Z4554 u36 36) u100 100),Z917,Z917⟩,⟨Z1885,(R (R Z5281 u84 84) u112 112),Z1885,Z1885⟩,⟨(R Z2670 u36 36),(R (R Z6216 u18 18) u82 82),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3465,(R (R Z7291 u18 18) u82 82),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7430,(R u65 Z19 65)⟩,⟨(R Z995 u24 24),(R Z4596 u106 106),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u40 Z1927 40),Z5455,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u113 Z2745 113),Z6547,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,Z3774,Z7756,Z247⟩,⟨Z1295,(R (R Z4816 u36 36) u100 100),Z1295,Z1295⟩,⟨Z2128,(R Z5659 u112 112),Z2128,Z2128⟩,⟨Z3009,(R (R Z6902 u18 18) u82 82),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z524 15),Z4138,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1470,Z5106,Z1470,Z1470⟩,⟨Z2326,(R (R (R Z5779 u36 36) u100 100) u112 112),Z2326,Z2326⟩,⟨(R u127 Z3154 127),(R Z7132 u74 74),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z723 u74 74),Z4420,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨(R u88 Z1646 88),(R Z5223 u84 84),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2526 113),Z6087,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7236 u18 18) u82 82) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3635,Z7640,(R u1 Z36 1)⟩,⟨Z1129,(R Z4654 u106 106),Z1129,Z1129⟩,⟨Z1943,Z5531,Z1943,Z1943⟩,⟨(R u127 Z2840 127),Z6660,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3854,(R Z7810 u118 118),(R u86 Z290 86)⟩,⟨(R (R Z1338 u74 74) u82 82),Z4858,(R (R Z1338 u74 74) u82 82),(R (R Z1338 u74 74) u82 82)⟩,⟨Z2147,Z5706,Z2147,Z2147⟩,⟨(R u127 Z3056 127),Z6978,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u76 Z609 76),Z4180,(R u76 Z609 76),(R u76 Z609 76)⟩,⟨Z1503,Z5135,Z1503,Z1503⟩,⟨Z2350,(R Z5801 u106 106),Z2350,Z2350⟩,⟨Z3202,(R Z7167 u74 74),Z3202,Z3202⟩⟩,⟨⟨(R u79 Z749 79),Z4470,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1730,(R Z5246 u84 84),Z1730,Z1730⟩,⟨(R u49 Z2543 49),(R (R Z6170 u18 18) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3326,(R (R Z7254 u18 18) u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3689,(R Z7680 u118 118),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4706,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2016,(R Z5552 u106 106),Z2016,Z2016⟩,⟨Z2912,(R (R (R Z6731 u18 18) u74 74) u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u79 Z344 79),Z3882,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1381,(R Z4879 u112 112),Z1381,Z1381⟩,⟨Z2211,(R Z5737 u106 106),Z2211,Z2211⟩,⟨Z3097,(R Z7032 u118 118),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z646 79),(R Z4232 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1533,(R (R Z5154 u36 36) u100 100),Z1533,Z1533⟩,⟨Z2366,(R Z5832 u112 112),Z2366,Z2366⟩,⟨(R u63 Z3235 63),(R (R Z7187 u18 18) u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4516 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1789 u36 36),(R Z5266 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2624 113),(R (R Z6195 u18 18) u82 82),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3412,(R (R Z7279 u18 18) u82 82),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3733,(R Z7710 u118 118),(R u76 Z178 76)⟩,⟨Z1265,(R (R Z4758 u36 36) u100 100),Z1265,Z1265⟩,⟨(R u40 Z2046 40),(R (R Z5608 u36 36) u100 100),(R u40 Z2046 40),(R u40 Z2046 40)⟩,⟨Z2976,(R (R Z6760 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4010 u36 36) u100 100),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1409,(R Z5062 u84 84),Z1409,Z1409⟩,⟨Z2243,(R (R Z5762 u36 36) u100 100),Z2243,Z2243⟩,⟨Z3117,(R Z7058 u74 74),Z3117,Z3117⟩⟩,⟨⟨Z692,Z4372,Z692,Z692⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5175 u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5947 u118 118),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3257 127),(R (R Z7218 u18 18) u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z940,(R (R (R Z4561 u36 36) u100 100) u106 106),Z940,Z940⟩,⟨Z1894,(R (R (R Z5294 u84 84) u106 106) u112 112),Z1894,Z1894⟩,⟨Z2684,(R (R Z6222 u18 18) u82 82),Z2684,Z2684⟩,⟨Z3512,Z7299,Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3601,Z7485,(R u65 Z23 65)⟩,⟨Z1038,(R Z4608 u112 112),Z1038,Z1038⟩,⟨Z1931,(R (R (R Z5469 u36 36) u100 100) u112 112),Z1931,Z1931⟩,⟨(R Z2775 u22 22),Z6559,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z271 u22 22),Z3800,Z7760,(R Z271 u22 22)⟩,⟨Z1304,Z4825,Z1304,Z1304⟩,⟨(R Z2134 u106 106),(R (R Z5663 u36 36) u100 100),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R Z3015 u106 106),(R (R Z6907 u18 18) u82 82),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R (R Z4152 u36 36) u100 100),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1480,Z5114,Z1480,Z1480⟩,⟨Z2330,(R (R (R Z5783 u36 36) u100 100) u112 112),Z2330,Z2330⟩,⟨(R u127 Z3165 127),(R Z7136 u74 74),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4432 u36 36) u100 100),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1655,(R (R Z5228 u84 84) u106 106),Z1655,Z1655⟩,⟨(R u113 Z2530 113),(R (R (R Z6102 u18 18) u74 74) u82 82),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3295 127),(R (R Z7240 u18 18) u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3642,Z7646,(R u1 Z42 1)⟩,⟨(R Z1153 u24 24),(R Z4664 u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z1959,(R Z5538 u112 112),Z1959,Z1959⟩,⟨(R u127 Z2849 127),Z6676,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z295,Z3863,(R Z7835 u118 118),Z295⟩,⟨Z1343,(R (R Z4863 u36 36) u100 100),Z1343,Z1343⟩,⟨Z2151,(R (R (R Z5710 u36 36) u100 100) u106 106),Z2151,Z2151⟩,⟨(R u127 Z3063 127),Z6993,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z4198 u84 84),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1510,Z5139,Z1510,Z1510⟩,⟨Z2354,(R Z5811 u112 112),Z2354,Z2354⟩,⟨Z3213,(R (R Z7173 u18 18) u82 82),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z753 79),Z4482,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1736 u36 36),(R (R Z5251 u84 84) u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2549 49),(R (R Z6175 u18 18) u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3352,(R (R Z7259 u18 18) u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3697,Z7684,(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z4714 u112 112),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2025 u104 104),Z5558,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2940 113),(R Z6744 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u40 Z366 40),Z3939,(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1390,(R Z4884 u106 106),Z1390,Z1390⟩,⟨Z2218,(R Z5749 u112 112),Z2218,Z2218⟩,⟨Z3105,(R (R (R Z7040 u18 18) u74 74) u82 82),Z3105,Z3105⟩⟩,⟨⟨(R u79 Z657 79),(R Z4242 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u86 Z1537 86),Z5160,(R u86 Z1537 86),(R u86 Z1537 86)⟩,⟨Z2372,(R Z5846 u106 106),Z2372,Z2372⟩,⟨(R u63 Z3241 63),(R (R Z7192 u18 18) u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z792 79),Z4530,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1810,(R (R (R (R Z5270 u36 36) u84 84) u100 100) u106 106),Z1810,Z1810⟩,⟨(R u113 Z2635 113),(R (R Z6202 u18 18) u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,(R (R Z7283 u18 18) u82 82),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3746,Z7722,(R u1 Z213 1)⟩,⟨Z1274,Z4765,Z1274,Z1274⟩,⟨(R u40 (R Z2053 u36 36) 40),(R (R Z5614 u36 36) u100 100),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨Z2981,Z6767,Z2981,Z2981⟩⟩,⟨⟨(R u65 Z450 65),Z4020,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u76 Z1426 76),(R Z5067 u84 84),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R Z2263 u36 36),(R (R Z5766 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨Z3121,(R Z7108 u74 74),Z3121,Z3121⟩⟩,⟨⟨Z696,Z4386,Z696,Z696⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5180,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6000,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3261 127),(R (R Z7223 u18 18) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z964 u84 84),(R (R Z4572 u36 36) u100 100),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1901,(R (R Z5299 u84 84) u112 112),Z1901,Z1901⟩,⟨(R (R Z2697 u84 84) u100 100),(R (R (R Z6227 u18 18) u82 82) u118 118),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩,⟨Z3524,(R Z7330 u118 118),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3560,Z7356,(R u1 Z4 1)⟩,⟨Z978,(R (R Z4582 u36 36) u100 100),Z978,Z978⟩,⟨Z1919,Z5419,Z1919,Z1919⟩,⟨(R u49 Z2706 49),Z6276,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3762,Z7731,(R u65 Z227 65)⟩,⟨Z1286,(R (R (R Z4774 u36 36) u84 84) u100 100),Z1286,Z1286⟩,⟨Z2095,(R (R Z5634 u106 106) u112 112),Z2095,Z2095⟩,⟨Z2990,Z6842,Z2990,Z2990⟩⟩,⟨⟨(R Z480 u12 12),Z4032,(R Z480 u12 12),(R Z480 u12 12)⟩,⟨(R u76 Z1436 76),(R Z5072 u84 84),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z5771 u36 36) u100 100) u106 106),(R (R (R Z2289 u100 100) u106 106) u112 112),(R (R (R Z2289 u100 100) u106 106) u112 112)⟩,⟨(R u63 Z3126 63),(R Z7117 u74 74),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z713,(R Z4396 u106 106),Z713,Z713⟩,⟨(R Z1627 u24 24),(R Z5187 u112 112),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2511 49),(R (R Z6035 u18 18) u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R (R Z7228 u18 18) u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3616,(R Z7628 u118 118),(R u65 Z28 65)⟩,⟨(R u86 Z1057 86),(R Z4624 u106 106),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u40 Z1936 40),Z5510,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2806,Z6608,Z2806,Z2806⟩⟩,⟨⟨(R u86 Z281 86),Z3817,Z7765,(R u86 Z281 86)⟩,⟨Z1315,(R Z4842 u106 106),Z1315,Z1315⟩,⟨Z2140,(R (R Z5670 u36 36) u100 100),Z2140,Z2140⟩,⟨(R u63 Z3025 63),(R (R Z6914 u18 18) u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4162 u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1494,(R Z5123 u112 112),Z1494,Z1494⟩,⟨Z2342,(R (R Z5788 u36 36) u100 100),Z2342,Z2342⟩,⟨Z3194,(R Z7160 u74 74),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z742 79),(R Z4444 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5235 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2535 113),(R Z6135 u74 74),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3318,(R (R (R Z7246 u18 18) u82 82) u118 118),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z88,Z3651,Z7651,Z88⟩,⟨(R u88 Z1161 88),Z4676,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R (R Z5544 u36 36) u100 100) u106 106),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u40 Z2862 40),(R Z6695 u118 118),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨(R u79 Z328 79),Z3874,Z7845,(R u79 Z328 79)⟩,⟨Z1364,Z4868,Z1364,Z1364⟩,⟨Z2156,(R (R Z5715 u36 36) u100 100),Z2156,Z2156⟩,⟨Z3087,Z7011,Z3087,Z3087⟩⟩,⟨⟨Z618,(R Z4208 u84 84),Z618,Z618⟩,⟨(R Z1525 u22 22),Z5146,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2359,(R Z5817 u106 106),Z2359,Z2359⟩,⟨(R Z3224 u118 118),(R (R Z7179 u18 18) u82 82),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4500 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1761 u100 100),(R Z5257 u84 84),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2594,(R (R Z6186 u18 18) u82 82),Z2594,Z2594⟩,⟨Z3366,(R (R Z7264 u18 18) u82 82),Z3366,Z3366⟩⟩⟩,⟨⟨⟨Z141,Z3710,Z7691,Z141⟩,⟨Z1235,Z4726,Z1235,Z1235⟩,⟨(R u40 Z2033 40),Z5587,(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨(R u113 Z2953 113),(R (R Z6752 u18 18) u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u88 Z393 88),(R Z3982 u84 84),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1396,(R Z4890 u112 112),Z1396,Z1396⟩,⟨Z2230,(R (R Z5755 u36 36) u100 100),Z2230,Z2230⟩,⟨Z3110,(R (R (R Z7045 u18 18) u74 74) u82 82),Z3110,Z3110⟩⟩,⟨⟨Z671,(R (R Z4332 u36 36) u100 100),Z671,Z671⟩,⟨Z1542,Z5167,Z1542,Z1542⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5858 u112 112),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u127 Z3250 127),(R (R Z7198 u18 18) u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4546,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1817,(R (R (R Z5275 u36 36) u84 84) u100 100),Z1817,Z1817⟩,⟨Z2660,(R (R Z6212 u18 18) u82 82),Z2660,Z2660⟩,⟨Z3458,(R (R (R Z7288 u18 18) u82 82) u118 118),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3572,Z7391,(R u1 Z9 1)⟩,⟨(R (R Z991 u18 18) u24 24),Z4592,(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨Z1924,Z5443,Z1924,Z1924⟩,⟨(R u113 Z2739 113),Z6482,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3769,Z7747,(R u65 Z238 65)⟩,⟨Z1291,(R Z4783 u84 84),Z1291,Z1291⟩,⟨Z2109,Z5651,Z2109,Z2109⟩,⟨Z3002,(R (R (R Z6884 u18 18) u74 74) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z484,(R Z4122 u84 84),Z484,Z484⟩,⟨Z1452,Z5103,Z1452,Z1452⟩,⟨Z2317,(R (R Z5776 u36 36) u100 100),Z2317,Z2317⟩,⟨(R u127 Z3151 127),(R Z7125 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z720 u74 74),(R Z4406 u112 112),(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R Z1631 u24 24),Z5192,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2518 49),Z6072,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3271 63),(R (R Z7233 u18 18) u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3620,Z7635,(R u65 Z32 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4640,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u40 Z1940 40),(R (R Z5522 u36 36) u100 100),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨(R u63 Z2826 63),(R Z6624 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u86 Z287 86),Z3847,Z7793,(R u86 Z287 86)⟩,⟨(R (R Z1335 u74 74) u82 82),(R Z4852 u106 106),(R (R Z1335 u74 74) u82 82),(R (R Z1335 u74 74) u82 82)⟩,⟨Z2144,(R Z5692 u106 106),Z2144,Z2144⟩,⟨(R u127 Z3049 127),Z6971,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u76 Z600 76),(R Z4174 u112 112),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨Z1499,Z5130,Z1499,Z1499⟩,⟨Z2347,(R Z5797 u106 106),Z2347,Z2347⟩,⟨Z3198,(R Z7164 u74 74),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z746 79),Z4458,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5240 u84 84) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2540 113),(R Z6155 u74 74),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3322,(R (R Z7251 u18 18) u82 82),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3666,Z7675,(R u1 Z103 1)⟩,⟨Z1174,(R Z4694 u112 112),Z1174,Z1174⟩,⟨(R u40 Z1978 40),(R (R Z5548 u36 36) u100 100),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u88 Z2892 88),Z6719,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u79 Z340 79),Z3879,(R Z7851 u118 118),(R u79 Z340 79)⟩,⟨Z1371,Z4874,Z1371,Z1371⟩,⟨Z2203,Z5724,Z2203,Z2203⟩,⟨Z3094,Z7015,Z3094,Z3094⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R Z4216 u36 36) u84 84) u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1530,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1530,Z1530⟩,⟨Z2363,(R Z5821 u106 106),Z2363,Z2363⟩,⟨(R Z3229 u118 118),(R (R Z7184 u18 18) u82 82),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4513 u36 36) u100 100),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1785,(R (R Z5261 u84 84) u106 106),Z1785,Z1785⟩,⟨(R u113 Z2621 113),(R (R Z6191 u18 18) u82 82),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3378,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3725,(R Z7695 u118 118),(R Z164 u36 36)⟩,⟨Z1260,Z4754,Z1260,Z1260⟩,⟨(R u40 Z2040 40),(R Z5601 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2961,(R (R Z6756 u18 18) u82 82),Z2961,Z2961⟩⟩,⟨⟨(R u1 Z414 1),Z4004,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1403,Z4901,Z1403,Z1403⟩,⟨Z2240,(R (R Z5759 u36 36) u100 100),Z2240,Z2240⟩,⟨Z3114,(R (R (R Z7050 u18 18) u74 74) u82 82),Z3114,Z3114⟩⟩,⟨⟨Z689,(R Z4356 u112 112),Z689,Z689⟩,⟨(R u86 Z1546 86),(R Z5172 u106 106),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R (R Z2400 u106 106) u112 112),(R (R Z5886 u18 18) u82 82),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3254 127),(R (R Z7215 u18 18) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z922,(R (R Z4556 u36 36) u100 100),Z922,Z922⟩,⟨Z1891,(R Z5283 u84 84),Z1891,Z1891⟩,⟨(R Z2671 u36 36),(R (R Z6218 u18 18) u82 82),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3498,(R (R (R Z7292 u18 18) u82 82) u118 118),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7431,(R u65 Z20 65)⟩,⟨(R (R Z996 u18 18) u24 24),Z4600,(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u40 Z1928 40),(R (R Z5464 u36 36) u100 100),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R Z2750 u118 118),Z6548,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨Z258,Z3793,(R Z7757 u118 118),Z258⟩,⟨Z1298,Z4817,Z1298,Z1298⟩,⟨(R Z2130 u106 106),Z5660,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3012 u106 106),(R (R Z6904 u18 18) u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z529 15),Z4142,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1471,(R Z5108 u106 106),Z1471,Z1471⟩,⟨Z2327,(R (R Z5780 u36 36) u100 100),Z2327,Z2327⟩,⟨(R u127 Z3162 127),(R Z7133 u74 74),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4422,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u88 Z1647 88),(R Z5224 u84 84),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2527 113),Z6091,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3291 127),(R (R Z7237 u18 18) u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R Z7641 u118 118),(R u1 Z37 1)⟩,⟨Z1141,(R Z4656 u106 106),Z1141,Z1141⟩,⟨Z1944,(R (R Z5532 u36 36) u100 100),Z1944,Z1944⟩,⟨(R u127 Z2841 127),(R Z6667 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z291,Z3858,Z7814,Z291⟩,⟨(R (R Z1339 u74 74) u82 82),(R (R Z4859 u36 36) u100 100),(R (R Z1339 u74 74) u82 82),(R (R Z1339 u74 74) u82 82)⟩,⟨Z2148,Z5707,Z2148,Z2148⟩,⟨(R u127 Z3057 127),Z6979,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u76 Z610 76),Z4182,(R u76 Z610 76),(R u76 Z610 76)⟩,⟨Z1504,Z5136,Z1504,Z1504⟩,⟨Z2351,Z5802,Z2351,Z2351⟩,⟨Z3203,(R Z7169 u74 74),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4474 u36 36) u100 100),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1733 u36 36),(R Z5247 u84 84),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u49 Z2544 49),(R (R Z6171 u18 18) u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3327,(R (R (R Z7255 u18 18) u82 82) u118 118),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3690,Z7681,(R u65 Z117 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4708,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2019,Z5554,Z2019,Z2019⟩,⟨(R u49 Z2920 49),(R Z6737 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3885,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1382,Z4880,Z1382,Z1382⟩,⟨Z2212,(R Z5739 u112 112),Z2212,Z2212⟩,⟨Z3099,(R Z7036 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z647 79),(R Z4234 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u86 Z1534 86),(R (R Z5155 u36 36) u100 100),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2367,Z5835,Z2367,Z2367⟩,⟨(R u63 Z3237 63),(R (R Z7189 u18 18) u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z787 79),Z4518,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1791,(R Z5267 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2632 113),(R (R Z6196 u18 18) u82 82),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3413,(R (R Z7280 u18 18) u82 82),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),Z3735,Z7711,(R (R Z190 u84 84) u100 100)⟩,⟨Z1267,(R Z4761 u106 106),Z1267,Z1267⟩,⟨(R u40 Z2050 40),(R (R Z5609 u36 36) u100 100),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2977,(R (R Z6761 u18 18) u82 82),Z2977,Z2977⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4012 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,(R (R (R Z5063 u36 36) u84 84) u100 100),Z1412,Z1412⟩,⟨Z2245,(R (R Z5763 u36 36) u100 100),Z2245,Z2245⟩,⟨Z3118,(R Z7062 u74 74),Z3118,Z3118⟩⟩,⟨⟨Z693,Z4374,Z693,Z693⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5176 u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5962 u18 18) u82 82),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3258 127),(R (R Z7219 u18 18) u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z941,(R (R (R Z4562 u36 36) u100 100) u106 106),Z941,Z941⟩,⟨Z1896,(R (R Z5295 u84 84) u106 106),Z1896,Z1896⟩,⟨(R Z2694 u100 100),(R (R Z6223 u18 18) u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3517,(R Z7305 u118 118),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3604,Z7567,(R u65 Z24 65)⟩,⟨(R Z1046 u22 22),Z4612,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z1932,(R (R Z5470 u36 36) u100 100),Z1932,Z1932⟩,⟨(R Z2776 u22 22),(R Z6563 u118 118),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨(R Z272 u22 22),Z3810,(R Z7761 u118 118),(R Z272 u22 22)⟩,⟨Z1307,(R (R Z4828 u36 36) u100 100),Z1307,Z1307⟩,⟨Z2135,(R (R Z5664 u36 36) u100 100),Z2135,Z2135⟩,⟨(R Z3016 u106 106),(R (R Z6909 u18 18) u82 82),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4154,(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1490,Z5115,Z1490,Z1490⟩,⟨Z2331,(R (R (R Z5784 u36 36) u100 100) u112 112),Z2331,Z2331⟩,⟨(R u127 Z3166 127),(R Z7146 u74 74),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4434,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1659,(R Z5229 u84 84),Z1659,Z1659⟩,⟨(R u113 Z2531 113),(R (R (R Z6103 u18 18) u74 74) u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3297 127),(R (R Z7242 u18 18) u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3644,Z7647,(R u1 Z44 1)⟩,⟨(R Z1154 u24 24),(R Z4666 u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z1968,Z5539,Z1968,Z1968⟩,⟨(R u127 Z2850 127),(R Z6683 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z300,Z3864,Z7836,Z300⟩,⟨Z1355,(R (R (R Z4864 u36 36) u100 100) u112 112),Z1355,Z1355⟩,⟨Z2152,(R (R Z5711 u36 36) u100 100),Z2152,Z2152⟩,⟨Z3068,Z6996,Z3068,Z3068⟩⟩,⟨⟨(R u76 (R Z614 u74 74) 76),(R Z4200 u84 84),(R u76 (R Z614 u74 74) 76),(R u76 (R Z614 u74 74) 76)⟩,⟨Z1512,(R Z5141 u106 106),Z1512,Z1512⟩,⟨Z2355,(R Z5812 u112 112),Z2355,Z2355⟩,⟨Z3215,(R (R Z7175 u18 18) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z754 79),Z4484,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1737,(R Z5253 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2569 113),(R (R Z6176 u18 18) u82 82),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3353,(R (R Z7260 u18 18) u82 82),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3701,(R Z7685 u118 118),(R u65 Z128 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z4716 u112 112),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2027 u104 104),(R Z5571 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2943 113),(R Z6747 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z374 u24 24),(R Z3947 u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1392,(R (R Z4885 u106 106) u112 112),Z1392,Z1392⟩,⟨Z2219,Z5751,Z2219,Z2219⟩,⟨Z3106,(R (R (R Z7041 u18 18) u74 74) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z658 79),(R Z4246 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1538,(R Z5161 u112 112),Z1538,Z1538⟩,⟨Z2382,(R (R Z5847 u106 106) u112 112),Z2382,Z2382⟩,⟨(R u63 Z3242 63),(R (R Z7193 u18 18) u82 82),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z811,Z4534,Z811,Z811⟩,⟨(R Z1812 u100 100),(R (R (R Z5271 u36 36) u84 84) u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2636 113),(R (R Z6203 u18 18) u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,(R (R Z7284 u18 18) u82 82),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z218,Z3756,Z7723,Z218⟩,⟨Z1280,Z4766,Z1280,Z1280⟩,⟨(R u40 (R Z2056 u36 36) 40),(R (R Z5615 u36 36) u100 100),(R u40 (R Z2056 u36 36) 40),(R u40 (R Z2056 u36 36) 40)⟩,⟨Z2983,Z6818,Z2983,Z2983⟩⟩,⟨⟨(R u65 Z452 65),(R Z4022 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1427,(R Z5068 u84 84),Z1427,Z1427⟩,⟨(R (R Z2264 u12 12) u36 36),(R (R Z5767 u36 36) u100 100),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3122,(R Z7112 u74 74),Z3122,Z3122⟩⟩,⟨⟨Z697,Z4388,Z697,Z697⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5181,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6008,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3263 127),(R (R Z7224 u18 18) u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z965 u84 84),(R (R (R Z4574 u36 36) u100 100) u112 112),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1905,(R (R Z5303 u84 84) u112 112),Z1905,Z1905⟩,⟨(R (R Z2698 u84 84) u100 100),(R (R (R Z6228 u18 18) u82 82) u118 118),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩,⟨Z3525,Z7332,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3561,Z7357,(R u1 Z5 1)⟩,⟨Z979,(R (R Z4584 u36 36) u100 100),Z979,Z979⟩,⟨Z1920,(R (R Z5421 u36 36) u100 100),Z1920,Z1920⟩,⟨(R u49 Z2707 49),Z6332,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3763,Z7744,(R u65 Z232 65)⟩,⟨Z1287,(R Z4775 u84 84),Z1287,Z1287⟩,⟨Z2104,(R Z5636 u106 106),Z2104,Z2104⟩,⟨Z2992,Z6847,Z2992,Z2992⟩⟩,⟨⟨(R Z481 u12 12),(R Z4034 u112 112),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u76 Z1439 76),Z5090,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2295,(R (R (R Z5772 u36 36) u100 100) u106 106),Z2295,Z2295⟩,⟨(R u63 Z3127 63),(R Z7118 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z717,Z4398,Z717,Z717⟩,⟨(R Z1628 u24 24),(R Z5188 u112 112),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u49 Z2514 49),(R (R Z6036 u18 18) u82 82),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3268 63),(R (R Z7229 u18 18) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3617,Z7629,(R u65 Z29 65)⟩,⟨(R u86 Z1058 86),Z4628,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u40 Z1937 40),(R (R Z5511 u36 36) u100 100),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u63 Z2814 63),Z6612,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z282,Z3823,Z7767,Z282⟩,⟨Z1318,Z4847,Z1318,Z1318⟩,⟨Z2141,(R (R Z5671 u36 36) u100 100),Z2141,Z2141⟩,⟨(R u63 Z3036 63),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4164 u106 106),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1495,Z5125,Z1495,Z1495⟩,⟨Z2343,(R Z5792 u112 112),Z2343,Z2343⟩,⟨Z3195,(R (R Z7161 u74 74) u118 118),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z743 79),Z4450,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5236 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2536 113),(R Z6139 u74 74),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3319,(R (R Z7247 u18 18) u82 82),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3661,(R Z7665 u118 118),(R u1 Z91 1)⟩,⟨(R u88 Z1162 88),(R Z4678 u112 112),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z1975 u118 118),(R (R Z5545 u36 36) u100 100),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u40 Z2865 40),(R Z6696 u118 118),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨(R u79 Z331 79),Z3875,Z7847,(R u79 Z331 79)⟩,⟨Z1366,(R Z4869 u106 106),Z1366,Z1366⟩,⟨Z2161,(R (R Z5716 u36 36) u100 100),Z2161,Z2161⟩,⟨Z3091,Z7012,Z3091,Z3091⟩⟩,⟨⟨(R u15 Z619 15),(R Z4210 u84 84),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1527,Z5147,Z1527,Z1527⟩,⟨Z2360,(R Z5818 u106 106),Z2360,Z2360⟩,⟨(R Z3225 u118 118),(R (R Z7180 u18 18) u82 82),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z761 15),Z4502,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1762 u100 100) u106 106),(R (R (R Z5258 u36 36) u84 84) u100 100),(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2597 49),(R (R Z6187 u18 18) u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R (R Z7266 u18 18) u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z147,Z3718,Z7692,Z147⟩,⟨Z1236,Z4730,Z1236,Z1236⟩,⟨(R u40 Z2034 40),Z5596,(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R u113 Z2955 113),(R (R Z6753 u18 18) u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u88 Z396 88),Z3994,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1398,Z4892,Z1398,Z1398⟩,⟨Z2236,(R (R Z5756 u36 36) u100 100),Z2236,Z2236⟩,⟨Z3111,(R (R (R Z7047 u18 18) u74 74) u82 82),Z3111,Z3111⟩⟩,⟨⟨Z677,Z4340,Z677,Z677⟩,⟨(R u86 Z1543 86),(R Z5168 u112 112),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z5859 u112 112),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u127 Z3251 127),(R (R Z7199 u18 18) u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4550,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1871,(R (R (R Z5276 u36 36) u84 84) u100 100),Z1871,Z1871⟩,⟨Z2665,(R (R Z6214 u18 18) u82 82),Z2665,Z2665⟩,⟨Z3460,(R (R Z7289 u18 18) u82 82),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3575,Z7394,(R u1 Z12 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4593 u106 106),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u40 Z1925 40),Z5452,(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u113 Z2743 113),Z6518,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3771,Z7754,(R u65 Z239 65)⟩,⟨Z1292,(R (R Z4803 u36 36) u100 100),Z1292,Z1292⟩,⟨Z2121,(R (R Z5653 u36 36) u100 100),Z2121,Z2121⟩,⟨Z3004,(R Z6896 u74 74),Z3004,Z3004⟩⟩,⟨⟨(R Z485 u12 12),(R Z4124 u84 84),(R Z485 u12 12),(R Z485 u12 12)⟩,⟨Z1464,Z5104,Z1464,Z1464⟩,⟨Z2318,(R (R Z5777 u36 36) u100 100),Z2318,Z2318⟩,⟨(R u127 Z3152 127),(R Z7127 u74 74),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z721,Z4410,Z721,Z721⟩,⟨(R u88 Z1643 88),(R Z5211 u84 84),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u49 Z2524 49),Z6080,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),(R (R Z7234 u18 18) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3632,Z7638,(R u65 Z34 65)⟩,⟨(R u88 (R u86 Z1116 86) 88),Z4648,(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨Z1941,(R Z5528 u112 112),Z1941,Z1941⟩,⟨(R u127 Z2834 127),Z6628,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z288,Z3848,Z7803,Z288⟩,⟨(R Z1336 u82 82),(R Z4855 u112 112),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2145,(R Z5698 u112 112),Z2145,Z2145⟩,⟨(R u127 Z3050 127),Z6972,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u76 Z601 76),(R Z4176 u112 112),(R u76 Z601 76),(R u76 Z601 76)⟩,⟨Z1500,(R Z5131 u106 106),Z1500,Z1500⟩,⟨Z2348,(R (R Z5798 u106 106) u112 112),Z2348,Z2348⟩,⟨Z3200,(R (R Z7165 u74 74) u118 118),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z747 79),Z4462,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,(R (R Z5243 u84 84) u112 112),Z1712,Z1712⟩,⟨Z2541,(R Z6159 u74 74),Z2541,Z2541⟩,⟨Z3324,(R (R Z7252 u18 18) u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3668,Z7677,(R u1 Z104 1)⟩,⟨Z1181,(R Z4696 u112 112),Z1181,Z1181⟩,⟨Z1989,(R (R Z5549 u36 36) u100 100),Z1989,Z1989⟩,⟨(R u88 Z2903 88),Z6720,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1375,Z4875,Z1375,Z1375⟩,⟨Z2204,(R Z5725 u106 106),Z2204,Z2204⟩,⟨Z3095,Z7027,Z3095,Z3095⟩⟩,⟨⟨(R u15 Z634 15),(R Z4218 u84 84),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u86 Z1531 86),(R (R Z5152 u36 36) u100 100),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨Z2364,(R Z5824 u112 112),Z2364,Z2364⟩,⟨(R u63 Z3232 63),(R (R Z7185 u18 18) u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4514 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1786 u36 36),(R (R Z5264 u84 84) u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2622 113),(R (R Z6192 u18 18) u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3380,(R (R Z7271 u18 18) u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3726,Z7696,(R (R Z165 u12 12) u36 36)⟩,⟨Z1262,Z4756,Z1262,Z1262⟩,⟨(R u40 Z2044 40),(R Z5604 u112 112),(R u40 Z2044 40),(R u40 Z2044 40)⟩,⟨Z2965,(R (R Z6758 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u1 Z415 1),Z4006,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1405,(R Z5060 u84 84),Z1405,Z1405⟩,⟨Z2241,(R (R Z5760 u36 36) u100 100),Z2241,Z2241⟩,⟨Z3115,(R (R (R (R Z7051 u18 18) u74 74) u82 82) u118 118),Z3115,Z3115⟩⟩,⟨⟨Z690,Z4360,Z690,Z690⟩,⟨Z1549,(R Z5173 u106 106),Z1549,Z1549⟩,⟨Z2401,(R (R Z5887 u18 18) u82 82),Z2401,Z2401⟩,⟨(R u127 Z3255 127),(R (R Z7216 u18 18) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z923,(R (R Z4558 u36 36) u100 100),Z923,Z923⟩,⟨Z1892,(R Z5284 u84 84),Z1892,Z1892⟩,⟨(R Z2673 u36 36),(R (R Z6219 u18 18) u82 82),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3506,Z7294,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z7441,(R u65 Z21 65)⟩,⟨Z1023,Z4602,Z1023,Z1023⟩,⟨Z1929,(R (R Z5465 u36 36) u100 100),Z1929,Z1929⟩,⟨Z2756,Z6552,Z2756,Z2756⟩⟩,⟨⟨Z262,Z3794,Z7758,Z262⟩,⟨Z1300,(R Z4822 u112 112),Z1300,Z1300⟩,⟨(R Z2131 u106 106),Z5661,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3013,(R (R Z6905 u18 18) u82 82),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z531 15),Z4146,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1478,(R Z5111 u112 112),Z1478,Z1478⟩,⟨Z2328,(R (R Z5781 u36 36) u100 100),Z2328,Z2328⟩,⟨(R u127 Z3163 127),(R Z7134 u74 74),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4426,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R u88 Z1649 88),(R (R (R Z5225 u36 36) u84 84) u100 100),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2528 113),(R Z6095 u118 118),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3292 127),(R (R Z7238 u18 18) u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3639,Z7642,(R u1 Z39 1)⟩,⟨Z1142,(R (R Z4658 u106 106) u112 112),Z1142,Z1142⟩,⟨Z1955,Z5533,Z1955,Z1955⟩,⟨(R u127 Z2846 127),(R Z6668 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u86 Z292 86),Z3860,(R Z7817 u118 118),(R u86 Z292 86)⟩,⟨(R (R Z1340 u74 74) u82 82),(R (R Z4860 u36 36) u100 100),(R (R Z1340 u74 74) u82 82),(R (R Z1340 u74 74) u82 82)⟩,⟨Z2149,(R (R Z5708 u36 36) u100 100),Z2149,Z2149⟩,⟨(R u127 Z3061 127),(R Z6980 u118 118),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u76 Z611 76),Z4186,(R u76 Z611 76),(R u76 Z611 76)⟩,⟨Z1506,Z5137,Z1506,Z1506⟩,⟨Z2352,(R Z5807 u112 112),Z2352,Z2352⟩,⟨Z3209,(R Z7171 u74 74),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4476 u36 36) u100 100),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1734 u36 36),(R (R (R Z5248 u36 36) u84 84) u100 100),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u49 Z2546 49),(R (R Z6172 u18 18) u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3328,(R (R Z7256 u18 18) u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3691,Z7682,(R u65 Z118 65)⟩,⟨(R u88 Z1217 88),(R Z4710 u112 112),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2022,(R Z5555 u112 112),Z2022,Z2022⟩,⟨(R u49 Z2921 49),(R Z6738 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z349,Z3886,Z349,Z349⟩,⟨Z1388,Z4881,Z1388,Z1388⟩,⟨Z2214,(R Z5747 u112 112),Z2214,Z2214⟩,⟨Z3100,(R (R (R Z7037 u18 18) u74 74) u82 82),Z3100,Z3100⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4238 u84 84) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u86 Z1535 86),(R (R Z5156 u36 36) u100 100),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2368,(R (R Z5839 u106 106) u112 112),Z2368,Z2368⟩,⟨(R u63 Z3238 63),(R (R Z7190 u18 18) u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4524,(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1808,(R (R (R Z5268 u36 36) u84 84) u100 100),Z1808,Z1808⟩,⟨(R u113 Z2633 113),(R (R Z6198 u18 18) u82 82),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3415,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3739,Z7718,(R u1 Z200 1)⟩,⟨Z1268,Z4763,Z1268,Z1268⟩,⟨(R u40 (R Z2051 u36 36) 40),(R (R (R Z5610 u36 36) u100 100) u106 106),(R u40 (R Z2051 u36 36) 40),(R u40 (R Z2051 u36 36) 40)⟩,⟨Z2978,(R (R (R Z6762 u18 18) u82 82) u118 118),Z2978,Z2978⟩⟩,⟨⟨(R u65 Z447 65),Z4014,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1421,(R Z5064 u84 84),Z1421,Z1421⟩,⟨Z2248,(R (R (R Z5764 u36 36) u100 100) u112 112),Z2248,Z2248⟩,⟨Z3119,(R Z7063 u74 74),Z3119,Z3119⟩⟩,⟨⟨Z694,Z4378,Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5177 u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5963 u18 18) u82 82),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3259 127),(R (R Z7221 u18 18) u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z962,(R (R (R Z4564 u36 36) u100 100) u106 106),Z962,Z962⟩,⟨Z1899,(R (R Z5296 u84 84) u106 106),Z1899,Z1899⟩,⟨(R Z2695 u84 84),(R (R Z6224 u18 18) u82 82),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3521,Z7324,Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7585,(R u65 Z25 65)⟩,⟨(R Z1048 u22 22),Z4618,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z1933,(R (R Z5471 u36 36) u100 100),Z1933,Z1933⟩,⟨(R Z2777 u22 22),(R Z6564 u118 118),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R Z273 u22 22),Z3811,Z7762,(R Z273 u22 22)⟩,⟨(R Z1310 u18 18),(R Z4831 u106 106),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2137,(R (R (R Z5665 u36 36) u100 100) u106 106),Z2137,Z2137⟩,⟨(R Z3017 u106 106),(R (R Z6911 u18 18) u82 82),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4156,(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1491,Z5116,Z1491,Z1491⟩,⟨Z2338,(R (R (R Z5785 u36 36) u100 100) u112 112),Z2338,Z2338⟩,⟨Z3175,(R Z7151 u74 74),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z734 15),Z4436,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5230 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2532 113),(R (R (R Z6104 u18 18) u74 74) u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3299 127),(R (R Z7243 u18 18) u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3645,Z7648,(R u65 Z62 65)⟩,⟨(R u88 Z1156 88),(R Z4668 u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5541,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u127 Z2852 127),(R Z6684 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3866,Z7837,(R u15 Z308 15)⟩,⟨Z1356,(R (R Z4865 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2153,(R (R Z5712 u36 36) u100 100),Z2153,Z2153⟩,⟨Z3071,Z6997,Z3071,Z3071⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R Z4202 u84 84),(R u76 (R Z615 u74 74) 76),(R u76 (R Z615 u74 74) 76)⟩,⟨Z1513,Z5143,Z1513,Z1513⟩,⟨Z2356,(R Z5813 u112 112),Z2356,Z2356⟩,⟨Z3216,(R (R Z7176 u18 18) u82 82),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z755 79),(R Z4486 u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1757,(R (R Z5254 u84 84) u112 112),Z1757,Z1757⟩,⟨(R u113 Z2570 113),(R (R Z6182 u18 18) u82 82),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3355,(R (R Z7261 u18 18) u82 82),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3703,Z7686,(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4718 u112 112),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨(R Z2028 u104 104),(R Z5577 u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2946 113),(R (R Z6748 u18 18) u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u88 Z382 88),Z3978,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1393,(R Z4886 u106 106),Z1393,Z1393⟩,⟨Z2223,Z5752,Z2223,Z2223⟩,⟨Z3107,(R (R (R Z7042 u18 18) u74 74) u82 82),Z3107,Z3107⟩⟩,⟨⟨(R u79 Z659 79),(R Z4250 u84 84),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1539,Z5164,Z1539,Z1539⟩,⟨Z2383,(R (R Z5849 u106 106) u112 112),Z2383,Z2383⟩,⟨(R u63 Z3247 63),(R (R Z7194 u18 18) u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4538 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1813 u100 100),(R (R (R Z5272 u36 36) u84 84) u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2645,(R (R Z6204 u18 18) u82 82),Z2645,Z2645⟩,⟨Z3451,(R (R (R Z7285 u18 18) u82 82) u118 118),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3758,Z7724,(R u65 Z221 65)⟩,⟨Z1282,Z4767,Z1282,Z1282⟩,⟨Z2083,(R (R Z5616 u36 36) u100 100),Z2083,Z2083⟩,⟨Z2984,Z6819,Z2984,Z2984⟩⟩,⟨⟨(R Z455 u74 74),(R Z4024 u106 106),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u76 Z1430 76),(R (R Z5069 u84 84) u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2266 u12 12) u36 36),(R (R (R Z5768 u36 36) u100 100) u106 106),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3123,(R Z7113 u74 74),Z3123,Z3123⟩⟩,⟨⟨Z706,Z4390,Z706,Z706⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5183 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u40 Z2465 40),(R Z6024 u118 118),(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨Z3264,(R (R (R Z7225 u18 18) u82 82) u118 118),Z3264,Z3264⟩⟩,⟨⟨(R Z966 u84 84),(R (R (R Z4576 u36 36) u100 100) u112 112),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1906,(R (R Z5308 u84 84) u112 112),Z1906,Z1906⟩,⟨(R (R Z2699 u84 84) u100 100),(R (R Z6230 u18 18) u82 82),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩,⟨Z3536,Z7339,Z3536,Z3536⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3563,Z7361,(R u1 Z7 1)⟩,⟨Z980,(R (R Z4586 u36 36) u100 100),Z980,Z980⟩,⟨Z1922,Z5431,Z1922,Z1922⟩,⟨(R u49 Z2719 49),Z6454,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,Z7745,(R u65 Z233 65)⟩,⟨Z1288,(R (R Z4777 u84 84) u106 106),Z1288,Z1288⟩,⟨Z2107,(R Z5648 u112 112),Z2107,Z2107⟩,⟨Z2995,(R Z6861 u118 118),Z2995,Z2995⟩⟩,⟨⟨(R Z482 u12 12),(R Z4036 u112 112),(R Z482 u12 12),(R Z482 u12 12)⟩,⟨(R Z1442 u84 84),(R (R Z5092 u36 36) u100 100),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨Z2300,(R (R (R Z5773 u36 36) u100 100) u106 106),Z2300,Z2300⟩,⟨(R u63 Z3128 63),(R Z7123 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z718 u74 74),Z4400,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨Z1629,(R Z5189 u112 112),Z1629,Z1629⟩,⟨(R u49 Z2515 49),Z6054,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3269 63),(R (R Z7230 u18 18) u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3618,Z7633,(R u65 Z30 65)⟩,⟨Z1075,Z4632,Z1075,Z1075⟩,⟨(R u40 Z1938 40),(R Z5514 u106 106),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨(R u63 Z2815 63),Z6619,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z284,Z3830,(R Z7768 u118 118),Z284⟩,⟨Z1321,Z4848,Z1321,Z1321⟩,⟨Z2142,Z5686,Z2142,Z2142⟩,⟨(R u63 Z3037 63),(R (R Z6916 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4166,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1496,Z5127,Z1496,Z1496⟩,⟨Z2344,Z5793,Z2344,Z2344⟩,⟨Z3196,(R Z7162 u74 74),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z744 79),(R Z4454 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R (R Z5237 u36 36) u84 84) u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2537 113),(R Z6147 u74 74),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3320,(R (R Z7248 u18 18) u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3663,Z7673,(R u1 Z92 1)⟩,⟨(R u88 Z1165 88),(R Z4680 u112 112),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z1976 u104 104) u118 118),(R (R Z5546 u36 36) u100 100),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u40 Z2871 40),(R Z6713 u74 74),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R u79 Z334 79),Z3876,(R Z7848 u118 118),(R u79 Z334 79)⟩,⟨Z1369,(R Z4872 u112 112),Z1369,Z1369⟩,⟨Z2189,(R Z5718 u106 106),Z2189,Z2189⟩,⟨Z3092,Z7013,Z3092,Z3092⟩⟩,⟨⟨(R u15 Z620 15),(R Z4212 u84 84),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u86 Z1528 86),(R (R Z5148 u36 36) u100 100),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2361,(R (R Z5819 u106 106) u112 112),Z2361,Z2361⟩,⟨(R Z3227 u118 118),(R (R Z7182 u18 18) u82 82),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z762 15),Z4510,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1763 u106 106),(R Z5259 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2598 49),(R (R Z6188 u18 18) u82 82),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3375,(R (R Z7267 u18 18) u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z153,Z3719,Z7693,Z153⟩,⟨Z1247,Z4732,Z1247,Z1247⟩,⟨(R u40 Z2038 40),(R (R Z5598 u36 36) u100 100),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2956 113),(R (R Z6754 u18 18) u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z401 u104 104),Z3998,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1399,(R Z4898 u112 112),Z1399,Z1399⟩,⟨Z2237,(R (R (R Z5757 u36 36) u100 100) u112 112),Z2237,Z2237⟩,⟨Z3112,(R (R (R Z7048 u18 18) u74 74) u82 82),Z3112,Z3112⟩⟩,⟨⟨Z683,(R Z4344 u106 106),Z683,Z683⟩,⟨(R u86 Z1544 86),Z5169,(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5865 u112 112),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3252 127),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z4553 u36 36) u100 100),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1873,(R (R Z5278 u84 84) u106 106),Z1873,Z1873⟩,⟨(R Z2668 u36 36),(R (R Z6215 u18 18) u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3464,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3578,Z7423,(R u1 Z18 1)⟩,⟨(R (R Z993 u18 18) u24 24),(R Z4594 u106 106),(R (R Z993 u18 18) u24 24),(R (R Z993 u18 18) u24 24)⟩,⟨(R u40 Z1926 40),(R (R Z5454 u36 36) u100 100),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u113 Z2744 113),Z6539,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z244,Z3773,Z7755,Z244⟩,⟨Z1294,Z4815,Z1294,Z1294⟩,⟨Z2122,(R Z5656 u106 106),Z2122,Z2122⟩,⟨Z3006,(R (R Z6901 u18 18) u82 82),Z3006,Z3006⟩⟩,⟨⟨Z512,Z4134,Z512,Z512⟩,⟨Z1465,(R (R Z5105 u36 36) u100 100),Z1465,Z1465⟩,⟨Z2319,(R (R Z5778 u36 36) u100 100),Z2319,Z2319⟩,⟨(R u127 Z3153 127),(R Z7131 u74 74),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z722 u74 74),Z4418,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1645,(R Z5222 u84 84),Z1645,Z1645⟩,⟨(R u113 Z2525 113),Z6084,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3273 63),(R (R Z7235 u18 18) u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z35,Z3633,Z7639,Z35⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),(R Z4652 u106 106),(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨Z1942,Z5529,Z1942,Z1942⟩,⟨(R u127 Z2837 127),Z6659,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z289 86),Z3849,Z7807,(R u86 Z289 86)⟩,⟨(R Z1337 u74 74),Z4857,(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2146,(R Z5704 u112 112),Z2146,Z2146⟩,⟨(R u127 Z3051 127),Z6974,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u76 Z608 76),Z4178,(R u76 Z608 76),(R u76 Z608 76)⟩,⟨Z1501,(R Z5134 u112 112),Z1501,Z1501⟩,⟨Z2349,(R Z5800 u106 106),Z2349,Z2349⟩,⟨Z3201,(R Z7166 u74 74),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z748 79),Z4466,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1729,(R Z5245 u84 84),Z1729,Z1729⟩,⟨(R u49 Z2542 49),(R (R Z6163 u74 74) u118 118),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3325,(R (R Z7253 u18 18) u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3670,Z7679,(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4700,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2015,(R (R Z5550 u36 36) u100 100),Z2015,Z2015⟩,⟨(R (R Z2906 u104 104) u118 118),Z6727,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1376,(R Z4876 u106 106),Z1376,Z1376⟩,⟨Z2210,(R Z5736 u106 106),Z2210,Z2210⟩,⟨Z3096,(R Z7029 u118 118),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4226 u84 84) u106 106),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1532,(R (R (R Z5153 u36 36) u100 100) u112 112),Z1532,Z1532⟩,⟨Z2365,Z5826,Z2365,Z2365⟩,⟨(R u63 Z3233 63),(R (R (R Z7186 u18 18) u82 82) u118 118),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),(R (R Z4515 u36 36) u100 100),(R u79 (R u76 Z785 76) 79),(R u79 (R u76 Z785 76) 79)⟩,⟨(R Z1788 u36 36),(R Z5265 u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2623 113),(R (R Z6194 u18 18) u82 82),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3397,(R (R Z7278 u18 18) u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3729,Z7708,(R u76 Z172 76)⟩,⟨Z1264,Z4757,Z1264,Z1264⟩,⟨(R u40 Z2045 40),Z5606,(R u40 Z2045 40),(R u40 Z2045 40)⟩,⟨Z2966,(R (R Z6759 u18 18) u82 82),Z2966,Z2966⟩⟩,⟨⟨(R u1 Z420 1),Z4008,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1407,(R Z5061 u84 84),Z1407,Z1407⟩,⟨Z2242,(R (R (R Z5761 u36 36) u100 100) u106 106),Z2242,Z2242⟩,⟨Z3116,(R (R (R Z7052 u18 18) u74 74) u82 82),Z3116,Z3116⟩⟩,⟨⟨Z691,Z4370,Z691,Z691⟩,⟨Z1553,(R (R Z5174 u106 106) u112 112),Z1553,Z1553⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5915,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3256 127),(R (R Z7217 u18 18) u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z924,(R (R Z4560 u36 36) u100 100),Z924,Z924⟩,⟨Z1893,(R (R Z5285 u84 84) u106 106),Z1893,Z1893⟩,⟨Z2678,(R (R Z6220 u18 18) u82 82),Z2678,Z2678⟩,⟨Z3510,Z7296,Z3510,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3595,(R Z7451 u118 118),(R u65 Z22 65)⟩,⟨Z1037,(R Z4606 u112 112),Z1037,Z1037⟩,⟨Z1930,(R (R (R Z5466 u36 36) u100 100) u106 106),Z1930,Z1930⟩,⟨Z2767,Z6555,Z2767,Z2767⟩⟩,⟨⟨(R Z270 u22 22),Z3799,Z7759,(R Z270 u22 22)⟩,⟨Z1301,Z4823,Z1301,Z1301⟩,⟨(R Z2133 u106 106),Z5662,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z3014 u106 106),(R (R Z6906 u18 18) u82 82),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z4150 u36 36) u100 100),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1479,Z5112,Z1479,Z1479⟩,⟨Z2329,(R (R Z5782 u36 36) u100 100),Z2329,Z2329⟩,⟨(R u127 Z3164 127),(R (R Z7135 u74 74) u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4430 u36 36) u100 100),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u88 Z1650 88),(R Z5226 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2529 113),(R Z6096 u118 118),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3294 127),(R (R Z7239 u18 18) u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3641,Z7644,(R u1 Z40 1)⟩,⟨(R Z1150 u24 24),(R (R Z4660 u106 106) u112 112),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z1957,(R Z5535 u106 106),Z1957,Z1957⟩,⟨(R u127 Z2847 127),Z6670,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z293 86),Z3861,Z7833,(R u86 Z293 86)⟩,⟨Z1341,(R (R (R Z4861 u36 36) u100 100) u106 106),Z1341,Z1341⟩,⟨Z2150,(R (R Z5709 u36 36) u100 100),Z2150,Z2150⟩,⟨(R u127 Z3062 127),Z6987,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),Z4188,(R u76 (R Z612 u74 74) 76),(R u76 (R Z612 u74 74) 76)⟩,⟨Z1507,(R (R Z5138 u36 36) u100 100),Z1507,Z1507⟩,⟨Z2353,Z5810,Z2353,Z2353⟩,⟨Z3210,(R (R Z7172 u74 74) u118 118),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z752 79),Z4478,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1735 u36 36),(R Z5249 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2547 49),(R (R Z6174 u18 18) u82 82),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3351,(R (R Z7257 u18 18) u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3692,(R Z7683 u118 118),(R u65 Z126 65)⟩,⟨(R u88 Z1218 88),(R Z4712 u112 112),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R Z2024 u104 104),Z5556,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u49 Z2932 49),(R Z6742 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z353,Z3927,Z353,Z353⟩,⟨Z1389,(R Z4883 u106 106),Z1389,Z1389⟩,⟨Z2217,(R Z5748 u112 112),Z2217,Z2217⟩,⟨Z3101,(R (R (R Z7038 u18 18) u74 74) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4240 u84 84) u112 112),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1536,(R Z5158 u106 106),Z1536,Z1536⟩,⟨Z2369,(R (R Z5843 u106 106) u112 112),Z2369,Z2369⟩,⟨(R u63 Z3239 63),(R (R Z7191 u18 18) u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z4526 u106 106),(R u79 (R u76 Z790 76) 79),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1809,(R (R (R Z5269 u36 36) u84 84) u100 100),Z1809,Z1809⟩,⟨(R u113 Z2634 113),(R (R Z6200 u18 18) u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,(R (R Z7282 u18 18) u82 82),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3741,Z7719,(R u1 Z201 1)⟩,⟨Z1273,(R Z4764 u112 112),Z1273,Z1273⟩,⟨(R u40 (R Z2052 u36 36) 40),(R (R (R Z5613 u36 36) u100 100) u112 112),(R u40 (R Z2052 u36 36) 40),(R u40 (R Z2052 u36 36) 40)⟩,⟨Z2980,(R (R Z6763 u18 18) u82 82),Z2980,Z2980⟩⟩,⟨⟨(R u65 Z449 65),Z4016,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u76 Z1423 76),(R (R Z5066 u84 84) u106 106),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2254,(R (R Z5765 u36 36) u100 100),Z2254,Z2254⟩,⟨Z3120,(R Z7067 u74 74),Z3120,Z3120⟩⟩,⟨⟨Z695,(R (R Z4382 u36 36) u100 100),Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5179 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z5964 u18 18) u82 82),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3260 127),(R (R Z7222 u18 18) u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z963,(R (R Z4568 u36 36) u100 100),Z963,Z963⟩,⟨Z1900,(R (R Z5297 u84 84) u106 106),Z1900,Z1900⟩,⟨(R (R Z2696 u84 84) u100 100),(R (R (R Z6226 u18 18) u82 82) u118 118),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨Z3522,Z7328,Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3614,(R Z7595 u118 118),(R u65 Z26 65)⟩,⟨(R u86 Z1051 86),Z4620,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z1934,(R (R Z5472 u36 36) u100 100),Z1934,Z1934⟩,⟨(R Z2778 u22 22),Z6584,(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨Z275,Z3813,Z7763,Z275⟩,⟨Z1311,Z4838,Z1311,Z1311⟩,⟨Z2138,(R (R (R Z5668 u36 36) u100 100) u112 112),Z2138,Z2138⟩,⟨Z3018,(R (R Z6912 u18 18) u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z550 79),Z4158,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1492,(R (R Z5117 u36 36) u100 100),Z1492,Z1492⟩,⟨Z2339,(R (R Z5786 u36 36) u100 100),Z2339,Z2339⟩,⟨Z3177,(R Z7158 u74 74),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z735 15),Z4440,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5231 u84 84) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2533 113),(R Z6122 u74 74),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R Z3316 u112 112),(R (R Z7244 u18 18) u82 82),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3647,Z7649,(R u65 Z65 65)⟩,⟨(R u88 Z1158 88),(R Z4670 u106 106),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z1972 u104 104),(R (R Z5542 u36 36) u100 100),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z2855,Z6690,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z309 15),Z3868,Z7839,(R u15 Z309 15)⟩,⟨Z1362,(R (R Z4866 u36 36) u100 100),Z1362,Z1362⟩,⟨Z2154,(R (R (R Z5713 u36 36) u100 100) u112 112),Z2154,Z2154⟩,⟨Z3085,(R Z6999 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R u76 Z616 76),(R Z4204 u84 84),(R u76 Z616 76),(R u76 Z616 76)⟩,⟨Z1516,(R Z5144 u112 112),Z1516,Z1516⟩,⟨Z2357,Z5814,Z2357,Z2357⟩,⟨Z3219,(R (R Z7177 u18 18) u82 82),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z757 79),Z4494,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1759 u100 100) u106 106),(R Z5255 u84 84),(R (R Z1759 u100 100) u106 106),(R (R Z1759 u100 100) u106 106)⟩,⟨(R u113 Z2575 113),(R (R Z6183 u18 18) u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,(R (R Z7262 u18 18) u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3704,(R Z7687 u118 118),(R u65 Z130 65)⟩,⟨(R u88 Z1228 88),Z4722,(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2029,(R Z5581 u112 112),Z2029,Z2029⟩,⟨(R u113 Z2947 113),(R (R Z6749 u18 18) u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3979,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1394,(R Z4887 u106 106),Z1394,Z1394⟩,⟨Z2224,(R (R Z5753 u36 36) u100 100),Z2224,Z2224⟩,⟨Z3108,(R (R (R Z7043 u18 18) u74 74) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z660 79),Z4316,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1540 86),(R Z5165 u106 106),(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨Z2384,(R Z5850 u106 106),Z2384,Z2384⟩,⟨(R u127 Z3248 127),(R (R Z7196 u18 18) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4542,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1814 u100 100),(R (R (R (R Z5273 u36 36) u84 84) u100 100) u112 112),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2647,(R (R Z6210 u18 18) u82 82),Z2647,Z2647⟩,⟨Z3452,(R (R Z7286 u18 18) u82 82),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3759,Z7726,(R u65 Z225 65)⟩,⟨Z1283,(R Z4772 u84 84),Z1283,Z1283⟩,⟨Z2084,Z5623,Z2084,Z2084⟩,⟨Z2986,Z6826,Z2986,Z2986⟩⟩,⟨⟨Z476,Z4028,Z476,Z476⟩,⟨(R u76 Z1432 76),(R Z5070 u84 84),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R (R Z2268 u12 12) u36 36),(R (R (R Z5769 u36 36) u100 100) u106 106),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3124,(R Z7114 u74 74),Z3124,Z3124⟩⟩,⟨⟨Z707,Z4392,Z707,Z707⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5184,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2477,(R Z6031 u74 74),Z2477,Z2477⟩,⟨(R u63 Z3265 63),(R (R Z7226 u18 18) u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z967 u84 84),(R (R Z4578 u36 36) u100 100),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1911,(R (R Z5309 u84 84) u112 112),Z1911,Z1911⟩,⟨Z2700,(R (R Z6231 u18 18) u82 82),Z2700,Z2700⟩,⟨Z3542,Z7340,Z3542,Z3542⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35073 ok35073)
