import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s21551 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 1008926176385433690) (lf 90117) (lf 90117)) (node (lf 11745452175) (lf 129749620613128) (lf 11745452175) (lf 11745452175)) (node (lf 876645) (lf 76971988058120) (lf 876645) (lf 876645)) (node (lf 3522841) (lf 1062952873400696870) (lf 3522841) (lf 3522841))) (node (node (lf 13624270987) (lf 10469425180) (lf 13624270987) (lf 13624270987)) (node (lf 516143) (lf 118757188689940) (lf 516143) (lf 516143)) (node (lf 109412288176133265261412394) (lf 115455700910088) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (node (lf 3162443) (lf 7748524331441874059332) (lf 3162443) (lf 3162443))) (node (node (lf 85771907383428) (lf 13422755912) (lf 85771907383428) (lf 85771907383428)) (node (lf 8634058124478159274122) (lf 860290894329774122) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 112434676557187077582389332) (lf 118756651794444) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3539321)) (node (node (lf 221207) (lf 8855446074954330406990) (lf 221207) (lf 221207)) (node (lf 135804250415315) (lf 1062958376529264710) (lf 135804250415315) (lf 135804250415315)) (node (lf 1007727) (lf 103358119854116) (lf 1007727) (lf 1007727)) (lf 1597494))) (node (node (node (lf 1597575) (lf 102264245534736) (lf 1597575) (lf 1597575)) (node (lf 1089973376418857106) (lf 860290892316508172) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1892515) (lf 1098959680723648520) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 14496366630) (lf 3309861) (lf 3309861))) (node (node (lf 1171471) (lf 8265042150715703230492) (lf 1171471) (lf 1171471)) (node (lf 1613893) (lf 105015306240036) (lf 1613893) (lf 1613893)) (node (lf 16980484331) (lf 7231790286609372577804) (lf 16980484331) (lf 16980484331)) (node (lf 3490135) (lf 107759119597636) (lf 3490135) (lf 3490135))) (node (node (lf 1269787) (lf 15033368672) (lf 1269787) (lf 1269787)) (node (lf 13893198023) (lf 1004413779524010034) (lf 13893198023) (lf 13893198023)) (node (lf 13872528070710259515496) (lf 81370034765844) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 107212047581200)) (node (node (lf 8191210140627507527822) (lf 12818571272) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15034163400) (lf 1062972121162809418) (lf 15034163400) (lf 15034163400)) (node (lf 1958079) (lf 1062947375842476068) (lf 1958079) (lf 1958079)) (lf 15033720928))) (node (node (node (lf 4630683653) (lf 1134986279256752144) (lf 4630683653) (lf 4630683653)) (node (lf 1531963) (lf 76972190040076) (lf 1531963) (lf 1531963)) (node (lf 7852564517) (lf 882803388063301640) (lf 7852564517) (lf 7852564517)) (node (lf 3162419) (lf 882803390479368242) (lf 3162419) (lf 3162419))) (node (node (lf 9731956877) (lf 102266258800686) (lf 9731956877) (lf 9731956877)) (node (lf 98531217821735768159698950) (lf 14967046180) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8855513644349823500462) (lf 1098955282677268492) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3162467) (lf 1062968272872112202) (lf 3162467) (lf 3162467))) (node (node (lf 14698373275) (lf 1135017065582231616) (lf 14698373275) (lf 14698373275)) (node (lf 47834460741651) (lf 1098983325056270396) (lf 47834460741651) (lf 47834460741651)) (node (lf 16980598971) (lf 7453331363877431509012) (lf 16980598971) (lf 16980598971)) (lf 1080971122617221136)) (node (node (lf 352291) (lf 12818645087) (lf 352291) (lf 352291)) (node (lf 68725987057755) (lf 14496292956) (lf 68725987057755) (lf 68725987057755)) (node (lf 141304157569248) (lf 107759119400996) (lf 141304157569248) (lf 141304157569248)) (lf 131954482479158))) (node (node (node (lf 13745036271623) (lf 109955995058200) (lf 13745036271623) (lf 13745036271623)) (node (lf 35738222026781) (lf 860285395295158292) (lf 35738222026781) (lf 35738222026781)) (node (lf 135255904018630) (lf 909834881834975240) (lf 135255904018630) (lf 135255904018630)) (node (lf 3473729) (lf 882808887232200764) (lf 3473729) (lf 3473729))) (node (node (lf 14161191059) (lf 131953878499386) (lf 14161191059) (lf 14161191059)) (node (lf 13490512069) (lf 107764957872166) (lf 13490512069) (lf 13490512069)) (node (lf 8255332403) (lf 8707709956493916209164) (lf 8255332403) (lf 8255332403)) (node (lf 3285391) (lf 129756868477020) (lf 3285391) (lf 3285391))) (node (node (lf 85837127663781805736280076) (lf 981894675970031688) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 51132995624981) (lf 1062957277017636932) (lf 51132995624981) (lf 51132995624981)) (node (lf 114852675792889672658419804) (lf 909808494763917332) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 138551552344088)) (node (node (lf 10994520702000933650442) (lf 122608700391432) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 778327) (lf 134148203995228) (lf 778327) (lf 778327)) (node (lf 3326217) (lf 129756868476964) (lf 3326217) (lf 3326217)) (lf 1080973874818842696)))) (node (node (node (node (lf 155659) (lf 131952335061104) (lf 155659) (lf 155659)) (node (lf 1433745) (lf 134155384815624) (lf 1433745) (lf 1433745)) (node (lf 942187) (lf 81366276538376) (lf 942187) (lf 942187)) (node (lf 3473693) (lf 107758314094630) (lf 3473693) (lf 3473693))) (node (node (lf 7453250302387237781643) (lf 113260167282716) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1441222253865320508) (lf 122605479362580) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 15906726059) (lf 14496366600) (lf 15906726059) (lf 15906726059)) (node (lf 3293515) (lf 8707755023276515573828) (lf 3293515) (lf 3293515))) (node (node (lf 5838675991) (lf 123159127523406) (lf 5838675991) (lf 5838675991)) (node (lf 15906463941) (lf 909832139498405930) (lf 15906463941) (lf 15906463941)) (node (lf 13724936103172250566740) (lf 76972794019852) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3391869)) (node (node (lf 86441664369572614215221262) (lf 1008926169741606996) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 135804250415255) (lf 945866978798223434) (lf 135804250415255) (lf 135804250415255)) (node (lf 909407) (lf 6174326820) (lf 909407) (lf 909407)) (lf 548928))) (node (node (node (lf 1335443) (lf 119856431841296) (lf 1335443) (lf 1335443)) (node (lf 12685041813) (lf 1004410478438940684) (lf 12685041813) (lf 12685041813)) (node (lf 1990851) (lf 108856349065224) (lf 1990851) (lf 1990851)) (node (lf 3260711) (lf 134148203970598) (lf 3260711) (lf 3260711))) (node (node (lf 5301723147) (lf 7896134290838605381660) (lf 5301723147) (lf 5301723147)) (node (lf 97926681115941660810297348) (lf 107758515421220) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1957999) (lf 666609716838957068) (lf 1957999) (lf 1957999)) (node (lf 3244381) (lf 909835982554611782) (lf 3244381) (lf 3244381))) (node (node (lf 3959644179) (lf 16912449656) (lf 3959644179) (lf 3959644179)) (node (lf 1974479) (lf 105015306584114) (lf 1974479) (lf 1974479)) (node (lf 1693423836756607080) (lf 882786895388786708) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 107212047826960)) (node (node (lf 4362346525) (lf 12818571300) (lf 4362346525) (lf 4362346525)) (node (lf 51133398278171) (lf 118761350226002) (lf 51133398278171) (lf 51133398278171)) (node (lf 8658067569) (lf 909830483788398628) (lf 8658067569) (lf 8658067569)) (lf 983107))) (node (node (node (lf 13221666949) (lf 1008892084880637976) (lf 13221666949) (lf 13221666949)) (node (lf 67623924949035) (lf 1062954524816015372) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443547845) (lf 1062947375842476040) (lf 16443547845) (lf 16443547845)) (node (lf 3473719) (lf 9002920932959310135346) (lf 3473719) (lf 3473719))) (node (node (lf 1543675923) (lf 524342) (lf 1543675923) (lf 1543675923)) (node (lf 127008023044231) (lf 12818645028) (lf 127008023044231) (lf 127008023044231)) (node (lf 13577380161132323242088) (lf 76971988271116) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3309923) (lf 1098989367538188362) (lf 3309923) (lf 3309923))) (node (node (lf 33537051025429) (lf 119852807913536) (lf 33537051025429) (lf 33537051025429)) (node (lf 102157552558725185994768402) (lf 1004413780731969604) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846119099) (lf 8707709960891962720276) (lf 16846119099) (lf 16846119099)) (lf 1335320)) (node (node (lf 160531180961796) (lf 81370235961352) (lf 160531180961796) (lf 160531180961796)) (node (lf 68725718605853) (lf 14967046248) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 108857825738788) (lf 3219847) (lf 3219847)) (lf 927848738104918074))) (node (node (node (lf 9740205143286557491204) (lf 113254932676632) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1423172670715281436) (lf 882810540257738772) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 13282196226605860044900) (lf 107759119400968) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178821) (lf 891816087292264508) (lf 3178821) (lf 3178821))) (node (node (lf 14161240211) (lf 13825065024) (lf 14161240211) (lf 14161240211)) (node (lf 118760746303684) (lf 111063492804646) (lf 118760746303684) (lf 118760746303684)) (node (lf 16443662547) (lf 882782498953134092) (lf 16443662547) (lf 16443662547)) (node (lf 3482023) (lf 1099008065946943596) (lf 3482023) (lf 3482023))) (node (node (lf 103914386186389) (lf 8265123239698251857992) (lf 103914386186389) (lf 103914386186389)) (node (lf 64327672045637) (lf 1098986069003329604) (lf 64327672045637) (lf 64327672045637)) (node (lf 139105067245805) (lf 945837291782946836) (lf 139105067245805) (lf 139105067245805)) (lf 107212853133340)) (node (node (lf 102816082649227) (lf 122609103093768) (lf 102816082649227) (lf 102816082649227)) (node (lf 1827031) (lf 134148204068927) (lf 1827031) (lf 1827031)) (node (lf 3326221) (lf 134148203970596) (lf 3326221) (lf 3326221)) (lf 1008919579315667022)))) (node (node (node (node (lf 1106053) (lf 79169132363792) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 105012755988492) (lf 1466419) (lf 1466419)) (node (lf 1892581) (lf 882786895388639240) (lf 1892581) (lf 1892581)) (node (lf 3440927) (lf 108857825738790) (lf 3440927) (lf 3440927))) (node (node (lf 1206973497100812292) (lf 131951865233436) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 565315) (lf 1062930883168428052) (lf 565315) (lf 565315)) (node (lf 15772246187) (lf 129749620588552) (lf 15772246187) (lf 15772246187)) (node (lf 3539279) (lf 972892981386952772) (lf 3539279) (lf 3539279))) (node (node (lf 14429642899) (lf 16107044948) (lf 14429642899) (lf 14429642899)) (node (lf 1941645) (lf 93464864456746) (lf 1941645) (lf 1941645)) (node (lf 2023543) (lf 1098955282677825548) (lf 2023543) (lf 2023543)) (lf 3359103)) (node (node (lf 1564833) (lf 1080987063388209236) (lf 1564833) (lf 1564833)) (node (lf 9076798002144061472918) (lf 122610043666506) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2105583) (lf 909820588183601188) (lf 2105583) (lf 2105583)) (lf 13423370312))) (node (node (node (lf 872488965) (lf 79170474868752) (lf 872488965) (lf 872488965)) (node (lf 2007229) (lf 909804096918732812) (lf 2007229) (lf 2007229)) (node (lf 7315726437) (lf 129749620129800) (lf 7315726437) (lf 7315726437)) (node (lf 3195179) (lf 882798991627550762) (lf 3195179) (lf 3195179))) (node (node (lf 11745222791) (lf 1080949679992766492) (lf 11745222791) (lf 11745222791)) (node (lf 1026930679425286276) (lf 111057050353700) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7449960495) (lf 801717702841630732) (lf 7449960495) (lf 7449960495)) (node (lf 3318163) (lf 108858631225414) (lf 3318163) (lf 3318163))) (node (node (lf 10537361555) (lf 131948912050230) (lf 10537361555) (lf 10537361555)) (node (lf 1974473) (lf 882810542942093372) (lf 1974473) (lf 1974473)) (node (lf 8389615707) (lf 81370034782228) (lf 8389615707) (lf 8389615707)) (lf 79169334018064)) (node (node (lf 6509830169) (lf 107764958093380) (lf 6509830169) (lf 6509830169)) (node (lf 120410684874907) (lf 122609640112210) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034785) (lf 103361072824356) (lf 8658034785) (lf 8658034785)) (lf 107214061338670))) (node (node (node (lf 1543577607) (lf 13422362648) (lf 1543577607) (lf 1543577607)) (node (lf 138001394393259) (lf 105013292859412) (lf 138001394393259) (lf 138001394393259)) (node (lf 7986815079) (lf 909830483788398600) (lf 7986815079) (lf 7986815079)) (node (lf 3440955) (lf 1098976173398655026) (lf 3440955) (lf 3440955))) (node (node (lf 3422740499) (lf 16107044918) (lf 3422740499) (lf 3422740499)) (node (lf 8486466154191170060422) (lf 129749620613156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1974509) (lf 7453286323483111211020) (lf 1974509) (lf 1974509)) (node (lf 3309929) (lf 118761349414994) (lf 3309929) (lf 3309929))) (node (node (lf 33537319477269) (lf 138546787287104) (lf 33537319477269) (lf 33537319477269)) (node (lf 133605092909203) (lf 118760409915460) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727732019293) (lf 972885281584218132) (lf 68727732019293) (lf 68727732019293)) (lf 107214866432024)) (node (node (lf 1315106069256880132) (lf 14965571592) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 68725718556701) (lf 134154915668084) (lf 68725718556701) (lf 68725718556701)) (node (lf 3293443) (lf 118760812396580) (lf 3293443) (lf 3293443)) (lf 1080971125435793466))) (node (node (node (lf 2885787659) (lf 963880277192015896) (lf 2885787659) (lf 2885787659)) (node (lf 16980091067) (lf 1004411578487455764) (lf 16980091067) (lf 16980091067)) (node (lf 7449976939) (lf 108857825738760) (lf 7449976939) (lf 7449976939)) (node (lf 3293509) (lf 945859282820808764) (lf 3293509) (lf 3293509))) (node (node (lf 46730922074131) (lf 16107044928) (lf 46730922074131) (lf 46730922074131)) (node (lf 12175256455500754599946) (lf 14497079334) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315731) (lf 8707754992490189996044) (lf 16846315731) (lf 16846315731)) (lf 3277173)) (node (node (lf 720662262378037388) (lf 981897974504915022) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12544200348022960848916) (lf 1004418178912763974) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 139104664527037) (lf 118757188763668) (lf 139104664527037) (lf 139104664527037)) (lf 927848736091652124)) (node (node (lf 1053937981793255562) (lf 14496292872) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12987084341976450695200) (lf 1099008059235991647) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3522833) (lf 882798990016725030) (lf 3522833) (lf 3522833)) (lf 117660831105108)))) (node (node (node (node (lf 1597573) (lf 702640711002193936) (lf 1597573) (lf 1597573)) (node (lf 11289920813158002606098) (lf 860280996711710732) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1876131) (lf 118757188075528) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 111057654333478) (lf 3178789) (lf 3178789))) (node (node (lf 10537246859) (lf 85767544635420) (lf 10537246859) (lf 10537246859)) (node (lf 1614019) (lf 12818104356) (lf 1614019) (lf 1614019)) (node (lf 1639371844329750628) (lf 1099008059235991560) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3277139) (lf 118760409890884) (lf 3277139) (lf 3277139))) (node (node (lf 1261025489527685140) (lf 123159932829786) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 61028197556295) (lf 860290894866645042) (lf 61028197556295) (lf 61028197556295)) (node (lf 16577781975) (lf 882786895388770324) (lf 16577781975) (lf 16577781975)) (lf 3473791)) (node (node (lf 1564827) (lf 1135039055815114836) (lf 1564827) (lf 1564827)) (node (lf 123159866687688) (lf 111063493050442) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056431) (lf 945853783786012708) (lf 2056431) (lf 2056431)) (lf 1597524))) (node (node (node (lf 1409392645) (lf 981863889644453904) (lf 1409392645) (lf 1409392645)) (node (lf 30239992635415) (lf 118760074739724) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852630117) (lf 882798990016725000) (lf 7852630117) (lf 7852630117)) (node (lf 3408175) (lf 7231970451485188653106) (lf 3408175) (lf 3408175))) (node (node (lf 9346855575561) (lf 9298140883638609985564) (lf 9346855575561) (lf 9346855575561)) (node (lf 98531217821735768226848834) (lf 122609640030244) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16040943791) (lf 118756651335692) (lf 16040943791) (lf 16040943791)) (node (lf 3473761) (lf 1098987168515031110) (lf 3473761) (lf 3473761))) (node (node (lf 12550627475) (lf 1008923970718318646) (lf 12550627475) (lf 12550627475)) (node (lf 15101141137) (lf 1004418178241675324) (lf 15101141137) (lf 15101141137)) (node (lf 8255135803) (lf 7231925398996240449556) (lf 8255135803) (lf 8255135803)) (lf 927848735286345744)) (node (node (lf 10805813393) (lf 115461539487826) (lf 10805813393) (lf 10805813393)) (node (lf 1126021967331868826) (lf 1062972121699680338) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 8657838145) (lf 909834881834975268) (lf 8657838145) (lf 8657838145)) (lf 113262784528438))) (node (node (node (lf 4765048839) (lf 16107044888) (lf 4765048839) (lf 4765048839)) (node (lf 9224227824150620029098) (lf 81370236108820) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7986798631) (lf 103361072824328) (lf 7986798631) (lf 7986798631)) (node (lf 3350935) (lf 7305793462074738245692) (lf 3350935) (lf 3350935))) (node (node (lf 5570453523) (lf 109963645616186) (lf 5570453523) (lf 5570453523)) (node (lf 40136939708425) (lf 134155384815652) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852679251) (lf 7453331359479384997900) (lf 7852679251) (lf 7852679251)) (node (lf 3260781) (lf 1098993765584699474) (lf 3260781) (lf 3260781))) (node (node (lf 51131384569877) (lf 927851480038883400) (lf 51131384569877) (lf 51131384569877)) (node (lf 1089990970752647314) (lf 122608700588100) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727329366109) (lf 7748524305053594992660) (lf 68727329366109) (lf 68727329366109)) (lf 119859854393368)) (node (node (lf 10847144907794593103878) (lf 105015306240008) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 12839492372788973043740) (lf 129755190755420) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 3178761) (lf 1062964968028782628) (lf 3178761) (lf 3178761)) (lf 927851487487967304))) (node (node (node (lf 2885902347) (lf 1008926169741606936) (lf 2885902347) (lf 2885902347)) (node (lf 1564735) (lf 945860935041040404) (lf 1564735) (lf 1564735)) (node (lf 7449960523) (lf 111056849027080) (lf 7449960523) (lf 7449960523)) (node (lf 3227975) (lf 103361073086524) (lf 3227975) (lf 3227975))) (node (node (lf 10182981044251920580612) (lf 13422461000) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 14698537163) (lf 129755190755366) (lf 14698537163) (lf 14698537163)) (node (lf 2007157) (lf 9002920912068589207564) (lf 2007157) (lf 2007157)) (lf 3375481)) (node (node (lf 846764701413179532) (lf 1135020364117213262) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12618104422856248672326) (lf 108858027245638) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1139548161054703804) (lf 1098959680724238356) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 11678277678)) (node (node (lf 25841409253391) (lf 14966030344) (lf 25841409253391) (lf 25841409253391)) (node (lf 141302345441441) (lf 882782497342062600) (lf 141302345441441) (lf 141302345441441)) (node (lf 3326229) (lf 97862709297190) (lf 3326229) (lf 3326229)) (lf 123158389325908))))) (node (node (node (node (node (lf 155653) (lf 1080983770423492698) (lf 155653) (lf 155653)) (node (lf 16040452267) (lf 129757338238984) (lf 16040452267) (lf 16040452267)) (node (lf 827459) (lf 76972793364488) (lf 827459) (lf 827459)) (node (lf 3162395) (lf 891820483057057830) (lf 3162395) (lf 3162395))) (node (node (lf 11476885643) (lf 102265050841116) (lf 11476885643) (lf 11476885643)) (node (lf 1564859) (lf 122610043224084) (lf 1564859) (lf 1564859)) (node (lf 16040960235) (lf 1062964968028782600) (lf 16040960235) (lf 16040960235)) (node (lf 3195211) (lf 972886384317087812) (lf 3195211) (lf 3195211))) (node (node (lf 1237015) (lf 138551887888456) (lf 1237015) (lf 1237015)) (node (lf 1663173) (lf 882810541734133802) (lf 1663173) (lf 1663173)) (node (lf 13724936103172250681444) (lf 118756651892748) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3187075)) (node (node (lf 188431) (lf 9298167932724164952142) (lf 188431) (lf 188431)) (node (lf 119311441748119) (lf 1062958370959122502) (lf 119311441748119) (lf 119311441748119)) (node (lf 1007711) (lf 107756703236132) (lf 1007711) (lf 1007711)) (lf 12483584058))) (node (node (node (lf 1204363) (lf 9664200720) (lf 1204363) (lf 1204363)) (node (lf 1548467) (lf 846753702135431180) (lf 1548467) (lf 1548467)) (node (lf 1990891) (lf 97859890610184) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 129756868476966) (lf 3326245) (lf 3326245))) (node (node (lf 3154255887) (lf 900805695434719260) (lf 3154255887) (lf 3154255887)) (node (lf 11953940565910847266882) (lf 122607492284452) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 16980517101) (lf 7453151215494289850380) (lf 16980517101) (lf 16980517101)) (node (lf 3440987) (lf 1098986069003305028) (lf 3440987) (lf 3440987))) (node (node (lf 1946378251) (lf 138553498501216) (lf 1946378251) (lf 1946378251)) (node (lf 8781650092016033906830) (lf 118760075051058) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1693423836756623476) (lf 81370840072212) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 878287698908119056)) (node (node (lf 1318945) (lf 122605479125012) (lf 1318945) (lf 1318945)) (node (lf 1794139) (lf 1098989372571549770) (lf 1794139) (lf 1794139)) (node (lf 9445859000902036996286) (lf 1098976173398310948) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 15033983072))) (node (node (node (lf 4630814725) (lf 8265123208911926280208) (lf 4630814725) (lf 4630814725)) (node (lf 33539064487979) (lf 122604942491660) (lf 33539064487979) (lf 33539064487979)) (node (lf 6778560549) (lf 891810587452260360) (lf 6778560549) (lf 6778560549)) (node (lf 3227955) (lf 9002893911361545863218) (lf 3227955) (lf 3227955))) (node (node (lf 10805715085) (lf 11677466670) (lf 10805715085) (lf 10805715085)) (node (lf 127008023060679) (lf 12818546724) (lf 127008023060679) (lf 127008023060679)) (node (lf 1974385) (lf 846753699786440716) (lf 1974385) (lf 1974385)) (node (lf 3195235) (lf 1098997069891141706) (lf 3195235) (lf 3195235))) (node (node (lf 8043618171440365453450) (lf 113255335444544) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 63228026216531) (lf 891820484734795844) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315739) (lf 972880883537641492) (lf 16846315739) (lf 16846315739)) (lf 89619862323216)) (node (node (lf 417827) (lf 105012755791880) (lf 417827) (lf 417827)) (node (lf 53332555816989) (lf 14967046236) (lf 53332555816989) (lf 53332555816989)) (node (lf 3162371) (lf 1062957271447273508) (lf 3162371) (lf 3162371)) (lf 138551552344118))) (node (node (node (lf 40133852274697) (lf 102258876825624) (lf 40133852274697) (lf 40133852274697)) (node (lf 68723839311931) (lf 801722103908155412) (lf 68723839311931) (lf 68723839311931)) (node (lf 66527500755017) (lf 945863679390810120) (lf 66527500755017) (lf 66527500755017)) (node (lf 3506497) (lf 882808888037507132) (lf 3506497) (lf 3506497))) (node (node (lf 12013723795) (lf 12483231802) (lf 12013723795) (lf 12013723795)) (node (lf 119310502125765) (lf 122608700391462) (lf 119310502125765) (lf 119310502125765)) (node (lf 7718199347) (lf 9002857861673805905932) (lf 7718199347) (lf 7718199347)) (node (lf 3375473) (lf 134154915053660) (lf 3375473) (lf 3375473))) (node (node (lf 85837127663780156267462668) (lf 1008916274136907848) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 64327135158341) (lf 1062957271447494724) (lf 64327135158341) (lf 64327135158341)) (node (lf 114852675792889672658419772) (lf 909808495569223700) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 10940022812)) (node (node (lf 10994736881380318601250) (lf 108858027065352) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 778319) (lf 134155384815708) (lf 778319) (lf 778319)) (node (lf 3178765) (lf 134154915053604) (lf 3178765) (lf 3178765)) (lf 1135017070347386952)))) (node (node (node (node (lf 548875) (lf 1135039060579942512) (lf 548875) (lf 548875)) (node (lf 1974447) (lf 860268902083624972) (lf 1974447) (lf 1974447)) (node (lf 876611) (lf 81366410756104) (lf 876611) (lf 876611)) (node (lf 3490077) (lf 107759119400998) (lf 3490077) (lf 3490077))) (node (node (lf 1155085) (lf 10469670940) (lf 1155085) (lf 1155085)) (node (lf 11806492703664705601568) (lf 105013293416468) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16040943787) (lf 129756868476936) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 9002902928456405270596) (lf 3342667) (lf 3342667))) (node (node (lf 3691175955) (lf 13825409102) (lf 3691175955) (lf 3691175955)) (node (lf 15906463885) (lf 1004418177033715754) (lf 15906463885) (lf 15906463885)) (node (lf 16980549875) (lf 1062926485121892364) (lf 16980549875) (lf 16980549875)) (lf 3416479)) (node (node (lf 1319067) (lf 1080983764853276756) (lf 1319067) (lf 1319067)) (node (lf 9076798002144061571270) (lf 1004418179181199434) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 115457138689183988937637950) (lf 6979633188) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 1597504))) (node (node (node (lf 1597587) (lf 123154966773776) (lf 1597587) (lf 1597587)) (node (lf 16443220147) (lf 891817738975625228) (lf 16443220147) (lf 16443220147)) (node (lf 1990819) (lf 14495809544) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 7231970447087142141994) (lf 3309863) (lf 3309863))) (node (node (lf 5301723143) (lf 8265069172313467502620) (lf 5301723143) (lf 5301723143)) (node (lf 11953940565910645915652) (lf 122608700391460) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7584211023) (lf 8707529812508821061644) (lf 7584211023) (lf 7584211023)) (node (lf 3277149) (lf 8707773038774536716358) (lf 3277149) (lf 3277149))) (node (node (lf 3959644171) (lf 109955995140150) (lf 3959644171) (lf 3959644171)) (node (lf 1695889) (lf 122607492628530) (lf 1695889) (lf 1695889)) (node (lf 2056315) (lf 909808493555662868) (lf 2056315) (lf 2056315)) (lf 837759150552727568)) (node (node (lf 6509830173) (lf 105014769737770) (lf 6509830173) (lf 6509830173)) (node (lf 67626206978123) (lf 122610043732050) (lf 67626206978123) (lf 67626206978123)) (node (lf 8658067553) (lf 945859281344233508) (lf 8658067553) (lf 8658067553)) (lf 1597560))) (node (node (node (lf 107762072780933) (lf 1134992876326060056) (lf 107762072780933) (lf 107762072780933)) (node (lf 94905178124558541550600218) (lf 1062926485121916940) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 134156258156740) (lf 1098976173398310920) (lf 134156258156740) (lf 134156258156740)) (node (lf 3506487) (lf 118759201931314) (lf 3506487) (lf 3506487))) (node (node (lf 1812111379) (lf 13422362678) (lf 1812111379) (lf 1812111379)) (node (lf 8486466157489772093634) (lf 6980100132) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13577380161132323242088) (lf 1062926485121449996) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342691) (lf 1062960569982451786) (lf 3342691) (lf 3342691))) (node (node (lf 33537051025421) (lf 123151745450048) (lf 33537051025421) (lf 33537051025421)) (node (lf 102158438020455122562727954) (lf 945863686705791044) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 9298289549712696230074) (lf 7305793440084505690132) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 548888)) (node (node (lf 160535408844834) (lf 122605478772744) (lf 160535408844834) (lf 160535408844834)) (node (lf 68725987057749) (lf 129756869156972) (lf 68725987057749) (lf 68725987057749)) (node (lf 3227907) (lf 108858631045156) (lf 3227907) (lf 3227907)) (lf 107214866645050))) (node (node (node (lf 1138699) (lf 123151745286168) (lf 1138699) (lf 1138699)) (node (lf 1423205656265465914) (lf 882786897200971796) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 13282160193960349040712) (lf 1062957271447273480) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3195205) (lf 972888582803505212) (lf 3195205) (lf 3195205))) (node (node (lf 14161436819) (lf 688192) (lf 14161436819) (lf 14161436819)) (node (lf 58829979639883) (lf 122609103093798) (lf 58829979639883) (lf 58829979639883)) (node (lf 16443662515) (lf 882782499758440460) (lf 16443662515) (lf 16443662515)) (node (lf 3506545) (lf 129749620686940) (lf 3506545) (lf 3506545))) (node (node (lf 88521223348365) (lf 9298167929425630068808) (lf 88521223348365) (lf 88521223348365)) (node (lf 51132995510293) (lf 1099000917779185732) (lf 51132995510293) (lf 51132995510293)) (node (lf 139105067180221) (lf 945837292588253204) (lf 139105067180221) (lf 139105067180221)) (lf 878304192388087836)) (node (node (lf 129205167055019) (lf 115455096930312) (lf 129205167055019) (lf 129205167055019)) (node (lf 1827023) (lf 134153237332072) (lf 1827023) (lf 1827023)) (node (lf 3440913) (lf 129749620686884) (lf 3440913) (lf 3440913)) (lf 1080977171206242382)))) (node (node (node (node (lf 1138821) (lf 79170474541072) (lf 1138821) (lf 1138821)) (node (lf 32439284424723) (lf 76972189581324) (lf 32439284424723) (lf 32439284424723)) (node (lf 1925349) (lf 891794094777597960) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 1062958370958917670) (lf 3473695) (lf 3473695))) (node (node (lf 1206980094371930122) (lf 10469965852) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 581699) (lf 1062972117538930708) (lf 581699) (lf 581699)) (node (lf 1941613) (lf 134148203970568) (lf 1941613) (lf 1941613)) (node (lf 3162451) (lf 945863680062013508) (lf 3162451) (lf 3162451))) (node (node (lf 14429642887) (lf 983124) (lf 14429642887) (lf 14429642887)) (node (lf 15906414733) (lf 122606955757610) (lf 15906414733) (lf 15906414733)) (node (lf 8121147479) (lf 9003074034455920082956) (lf 8121147479) (lf 8121147479)) (lf 3383707)) (node (node (lf 1826977) (lf 123153356161108) (lf 1826977) (lf 1826977)) (node (lf 9076798001593970114710) (lf 111063492952138) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105567) (lf 846774590507466788) (lf 2105567) (lf 2105567)) (lf 13825761358))) (node (node (node (lf 1409359877) (lf 1008885487811166224) (lf 1409359877) (lf 1409359877)) (node (lf 2007189) (lf 945860934504169484) (lf 2007189) (lf 2007189)) (node (lf 7852597349) (lf 134148203511816) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 882798992432857130) (lf 3244331) (lf 3244331))) (node (node (lf 13892968591) (lf 85769960718364) (lf 13892968591) (lf 13892968591)) (node (lf 1630279) (lf 122609103093796) (lf 1630279) (lf 1630279)) (node (lf 7449731119) (lf 846753699786424332) (lf 7449731119) (lf 7449731119)) (node (lf 3375457) (lf 1062958370959097926) (lf 3375457) (lf 3375457))) (node (node (lf 10537361547) (lf 8053588022) (lf 10537361547) (lf 10537361547)) (node (lf 1646737) (lf 882808887433527356) (lf 1646737) (lf 1646737)) (node (lf 8389615675) (lf 1062930883167961108) (lf 8389615675) (lf 8389615675)) (lf 900809545336029200)) (node (node (lf 4362346513) (lf 122609103093823) (lf 4362346513) (lf 4362346513)) (node (lf 138003407855771) (lf 115455701016658) (lf 138003407855771) (lf 138003407855771)) (node (lf 8658034753) (lf 1062952873400696868) (lf 8658034753) (lf 8658034753)) (lf 102265520603190))) (node (node (node (lf 2617319431) (lf 13825064984) (lf 2617319431) (lf 2617319431)) (node (lf 102816351084699) (lf 81370236092436) (lf 102816351084699) (lf 102816351084699)) (node (lf 7047274567) (lf 945859281344233480) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 1062947375842918450) (lf 3506491) (lf 3506491))) (node (node (lf 5570224147) (lf 983094) (lf 5570224147) (lf 5570224147)) (node (lf 8486466157489704943750) (lf 129757338239012) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1990771) (lf 801717705660317708) (lf 1990771) (lf 1990771)) (node (lf 3506539) (lf 1098997070428012626) (lf 3506539) (lf 3506539))) (node (node (lf 51129505521677) (lf 1008926169741606976) (lf 51129505521677) (lf 51129505521677)) (node (lf 1089990970954113218) (lf 122610043617348) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 68727732019261) (lf 882786896999645204) (lf 68727732019261) (lf 68727732019261)) (lf 109964249595928)) (node (node (lf 30239724199943) (lf 12818104328) (lf 30239724199943) (lf 30239724199943)) (node (lf 12839492374438441861204) (lf 134155385634932) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 3318163) (lf 111056849027108) (lf 3318163) (lf 3318163)) (lf 102265521111098))) (node (node (node (lf 5033271307) (lf 1080977167783411736) (lf 5033271307) (lf 5033271307)) (node (lf 139100906021021) (lf 909832138022010900) (lf 139100906021021) (lf 139100906021021)) (node (lf 8255283307) (lf 1062958370958917640) (lf 8255283307) (lf 8255283307)) (node (lf 3342661) (lf 118759873019964) (lf 3342661) (lf 3342661))) (node (node (lf 46731190542357) (lf 983104) (lf 46731190542357) (lf 46731190542357)) (node (lf 12175328513094792527882) (lf 14967046182) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315699) (lf 972888579582279692) (lf 16846315699) (lf 16846315699)) (lf 3309941)) (node (node (lf 846764701413228692) (lf 1008919572671791182) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1761367) (lf 118760544919622) (lf 1761367) (lf 1761367)) (node (lf 1153060609606975724) (lf 1098997066267262996) (lf 1153060609606975724) (lf 1153060609606975724)) (lf 107212853379100)) (node (node (lf 1053944578863022218) (lf 14967046152) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1585337444088922144) (lf 666609712007053320) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3178773) (lf 118758664650790) (lf 3178773) (lf 3178773)) (lf 119852807913507)))) (node (node (node (node (lf 1138823) (lf 702640712344371216) (lf 1138823) (lf 1138823)) (node (lf 11289920815357025861650) (lf 765688908842614796) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1925351) (lf 81370034634760) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 1098989367538040870) (lf 3195173) (lf 3195173))) (node (node (lf 10537279629) (lf 1008892084880932892) (lf 10537279629) (lf 10537279629)) (node (lf 1630403) (lf 14965588004) (lf 1630403) (lf 1630403)) (node (lf 1639378441600868458) (lf 666609713080860684) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3342675) (lf 118760409989188) (lf 3342675) (lf 3342675))) (node (node (lf 1261021641035644936) (lf 131956025983066) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 43435743043599) (lf 882810542271004722) (lf 43435743043599) (lf 43435743043599)) (node (lf 135805928259798) (lf 891794094777729044) (lf 135805928259798) (lf 135805928259798)) (lf 3506559)) (node (node (lf 1826971) (lf 8855446081551400173658) (lf 1826971) (lf 1826971)) (node (lf 15034163414) (lf 111057654505546) (lf 15034163414) (lf 15034163414)) (node (lf 2056415) (lf 118759201587236) (lf 2056415) (lf 2056415)) (lf 14362632278))) (node (node (node (lf 2483134469) (lf 1008885487811330064) (lf 2483134469) (lf 2483134469)) (node (lf 65424633258023) (lf 118756651819020) (lf 65424633258023) (lf 65424633258023)) (node (lf 7315693637) (lf 891806189405683720) (lf 7315693637) (lf 7315693637)) (node (lf 3440943) (lf 846774593460338738) (lf 3440943) (lf 3440943))) (node (node (lf 18143082815497) (lf 9298167905236374257692) (lf 18143082815497) (lf 18143082815497)) (node (lf 98530627489893313900199942) (lf 14496030756) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16040911055) (lf 76971988254732) (lf 16040911055) (lf 16040911055)) (node (lf 3490145) (lf 945866978596896842) (lf 3490145) (lf 3490145))) (node (node (lf 14698111123) (lf 102260219052090) (lf 14698111123) (lf 14698111123)) (node (lf 1080987069697294480) (lf 118760075132988) (lf 1080987069697294480) (lf 1080987069697294480)) (node (lf 16980599027) (lf 7453286327881157722132) (lf 16980599027) (lf 16980599027)) (lf 107212048072720)) (node (node (lf 15100813469) (lf 14967046207) (lf 15100813469) (lf 15100813469)) (node (lf 1126021967331803290) (lf 1098993770618060882) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 17249050865) (lf 945863679390810148) (lf 17249050865) (lf 17249050865)) (lf 13086916662))) (node (node (node (lf 13355835527) (lf 983064) (lf 13355835527) (lf 13355835527)) (node (lf 9224227824150620029082) (lf 122605478920212) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6912794663) (lf 1062952873400696840) (lf 6912794663) (lf 6912794663)) (node (lf 3375425) (lf 7453367414664683094076) (lf 3375425) (lf 3375425))) (node (node (lf 10134659219) (lf 113262180548666) (lf 10134659219) (lf 10134659219)) (node (lf 57729259986953) (lf 105014769303590) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852679219) (lf 972880883000770572) (lf 7852679219) (lf 7852679219)) (node (lf 3309933) (lf 1062964968028962898) (lf 3309933) (lf 3309933))) (node (node (lf 51131384569869) (lf 7896134315027861192776) (lf 51131384569869) (lf 51131384569869)) (node (lf 8929206034056095482002) (lf 107759119401023) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727329366077) (lf 891794096254402580) (lf 68727329366077) (lf 68727329366077)) (lf 123158389325848)) (node (node (lf 10847144912192639614982) (lf 105015977410568) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1826911) (lf 129749620613212) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 1098993765584617508) (lf 3211529) (lf 3211529)) (lf 109964249694280))) (node (node (node (lf 5033517067) (lf 1080987063388209176) (lf 5033517067) (lf 5033517067)) (node (lf 532543) (lf 945837291984273428) (lf 532543) (lf 532543)) (node (lf 8255266891) (lf 1098989367538040840) (lf 8255266891) (lf 8255266891)) (node (lf 3293511) (lf 1062952873400959036) (lf 3293511) (lf 3293511))) (node (node (lf 10182981046450943836164) (lf 119860189937736) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 15772377291) (lf 134153237332006) (lf 15772377291) (lf 15772377291)) (node (lf 66528306159701) (lf 945832893736435724) (lf 66528306159701) (lf 66528306159701)) (lf 3424633)) (node (node (lf 270363) (lf 8043744299713359953998) (lf 270363) (lf 270363)) (node (lf 12618104422856248672278) (lf 122608834805830) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 1153060609204256956) (lf 1062930883168501780) (lf 1153060609204256956) (lf 1153060609204256956)) (lf 11677491246)) (node (node (lf 61026049810471) (lf 12818645000) (lf 61026049810471) (lf 61026049810471)) (node (lf 17248821409) (lf 891789696731021320) (lf 17248821409) (lf 17248821409)) (node (lf 3375385) (lf 1062947375842476070) (lf 3375385) (lf 3375385)) (lf 131954482479188))))) (node (node (node (node (node (lf 90119) (lf 1135026965952036954) (lf 90119) (lf 90119)) (node (lf 16040452239) (lf 134153237331976) (lf 16040452239) (lf 16040452239)) (node (lf 876647) (lf 1062926485121237000) (lf 876647) (lf 876647)) (node (lf 3277083) (lf 909834881834975270) (lf 3277083) (lf 3277083))) (node (node (lf 13624369291) (lf 10469507100) (lf 13624369291) (lf 13624369291)) (node (lf 1564847) (lf 105013293318164) (lf 1564847) (lf 1564847)) (node (lf 16846266603) (lf 1098993765584617480) (lf 16846266603) (lf 16846266603)) (node (lf 3244363) (lf 891820484533469252) (lf 3244363) (lf 3244363))) (node (node (lf 1677910035) (lf 13825114190) (lf 1677910035) (lf 1677910035)) (node (lf 1941707) (lf 882798991828877354) (lf 1941707) (lf 1941707)) (node (lf 13724918087124272316500) (lf 1062968268711362572) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3219847)) (node (node (lf 778263) (lf 981902372551442516) (lf 778263) (lf 778263)) (node (lf 135804250415303) (lf 1062972120894373958) (lf 135804250415303) (lf 135804250415303)) (node (lf 974959) (lf 108856349081636) (lf 974959) (lf 974959)) (lf 12482797626))) (node (node (node (lf 1335435) (lf 109960827043856) (lf 1335435) (lf 1335435)) (node (lf 1466517) (lf 882810539720867852) (lf 1466517) (lf 1466517)) (node (lf 1925315) (lf 103358119837704) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 6980075558) (lf 3162407) (lf 3162407))) (node (node (lf 5301739535) (lf 9298059818845317169180) (lf 5301739535) (lf 5301739535)) (node (lf 11953868501719538221060) (lf 105015977410596) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16980484325) (lf 7748299120674179547148) (lf 16980484325) (lf 16980484325)) (node (lf 3539291) (lf 1062957271447568452) (lf 3539291) (lf 3539291))) (node (node (lf 3959660571) (lf 16107110512) (lf 3959660571) (lf 3959660571)) (node (lf 1695945) (lf 122610043469874) (lf 1695945) (lf 1695945)) (node (lf 1693419988264583272) (lf 1062930883167944724) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 10939924496)) (node (node (lf 2214830105) (lf 105013293342740) (lf 2214830105) (lf 2214830105)) (node (lf 51133398278219) (lf 1098989367538212938) (lf 51133398278219) (lf 51133398278219)) (node (lf 2105473) (lf 882808885621522468) (lf 2105473) (lf 2105473)) (lf 16107462768))) (node (node (node (lf 10000375941) (lf 10469212184) (lf 10000375941) (lf 10000375941)) (node (lf 67624059232307) (lf 105012756545548) (lf 67624059232307) (lf 67624059232307)) (node (lf 16443613413) (lf 97862709297160) (lf 16443613413) (lf 16443613413)) (node (lf 3359031) (lf 891810589734125618) (lf 3359031) (lf 3359031))) (node (node (lf 1187981) (lf 123156980039726) (lf 1187981) (lf 1187981)) (node (lf 118210990497927) (lf 6376095780) (lf 118210990497927) (lf 118210990497927)) (node (lf 62129856946281) (lf 882782497342275596) (lf 62129856946281) (lf 62129856946281)) (node (lf 3228003) (lf 111057654480970) (lf 3228003) (lf 3228003))) (node (node (lf 1286173) (lf 1008919572671742016) (lf 1286173) (lf 1286173)) (node (lf 50033618214931) (lf 909834889686761540) (lf 50033618214931) (lf 50033618214931)) (node (lf 16846315707) (lf 846758099980615700) (lf 16846315707) (lf 16846315707)) (lf 1135014318145765392)) (node (node (lf 1400995) (lf 76972189384712) (lf 1400995) (lf 1400995)) (node (lf 68725718605909) (lf 14497079400) (lf 68725718605909) (lf 68725718605909)) (node (lf 3187075) (lf 1098986069003108388) (lf 3187075) (lf 3187075)) (lf 102265520652346))) (node (node (node (lf 9739988966106397196292) (lf 102262634922008) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 68723570860061) (lf 1004400583371014164) (lf 68723570860061) (lf 68723570860061)) (node (lf 66527500738633) (lf 118760409694216) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522881) (lf 8707746011679214305340) (lf 3522881) (lf 3522881))) (node (node (lf 14161207443) (lf 138550948364346) (lf 14161207443) (lf 14161207443)) (node (lf 14564270279) (lf 108864469516326) (lf 14564270279) (lf 14564270279)) (node (lf 16577896691) (lf 7305793435686459179020) (lf 16577896691) (lf 16577896691)) (node (lf 3441009) (lf 129756868477032) (lf 3441009) (lf 3441009))) (node (node (lf 85837127663781805736230924) (lf 1135017065582329928) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734814781461) (lf 1062972120760156228) (lf 46734814781461) (lf 46734814781461)) (node (lf 114852675792889672658288700) (lf 9002920916466635718676) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 13087506460)) (node (node (lf 10994736874783047434250) (lf 111063492804616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1843423) (lf 129755190755432) (lf 1843423) (lf 1843423)) (node (lf 3244301) (lf 6980075556) (lf 3244301) (lf 3244301)) (lf 113262784577614)))) (node (node (node (node (lf 286739) (lf 702640708586242064) (lf 286739) (lf 286739)) (node (lf 1974417) (lf 666609717040283660) (lf 1974417) (lf 1974417)) (node (lf 876579) (lf 801722100888010760) (lf 876579) (lf 876579)) (node (lf 3522845) (lf 1062957271447273510) (lf 3522845) (lf 3522845))) (node (node (lf 9887580933094851559428) (lf 119857237147676) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11806492703664705601568) (lf 81370840555540) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16846250187) (lf 134154915053576) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 909834883042984004) (lf 3359055) (lf 3359055))) (node (node (lf 5838659603) (lf 14630469716) (lf 5838659603) (lf 5838659603)) (node (lf 1941701) (lf 118760074985514) (lf 1941701) (lf 1941701)) (node (lf 16980549861) (lf 1098955282677727244) (lf 16980549861) (lf 16980549861)) (lf 3506557)) (node (node (lf 1319063) (lf 119854821228628) (lf 1319063) (lf 1319063)) (node (lf 8191327264458147414166) (lf 118760813355082) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105595) (lf 129749620146212) (lf 2105595) (lf 2105595)) (lf 13423108168))) (node (node (node (lf 7158066364012550996100) (lf 9664659472) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16443138197) (lf 891789698409218060) (lf 16443138197) (lf 16443138197)) (node (lf 8929278100447367282850) (lf 6174310408) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 7305793452179133595690) (lf 3326247) (lf 3326247))) (node (node (lf 5301985295) (lf 981870486714220572) (lf 5301985295) (lf 5301985295)) (node (lf 15369576645) (lf 108858027065380) (lf 15369576645) (lf 15369576645)) (node (lf 7584210991) (lf 9002677717688710758412) (lf 7584210991) (lf 7584210991)) (node (lf 3293533) (lf 945864779573641286) (lf 3293533) (lf 3293533))) (node (node (lf 6107389979) (lf 113254932676662) (lf 6107389979) (lf 6107389979)) (node (lf 15101190345) (lf 105015306682418) (lf 15101190345) (lf 15101190345)) (node (lf 8389615731) (lf 945837291111497748) (lf 8389615731) (lf 8389615731)) (lf 878304191582781456)) (node (node (lf 2214797329) (lf 105015306608690) (lf 2214797329) (lf 2214797329)) (node (lf 51133398212635) (lf 115461539463250) (lf 51133398212635) (lf 51133398212635)) (node (lf 8658067521) (lf 118759872757796) (lf 8658067521) (lf 8658067521)) (lf 16912769148))) (node (node (node (lf 1105927) (lf 12482723864) (lf 1105927) (lf 1105927)) (node (lf 103916399648939) (lf 1098983321835044876) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892455) (lf 882808885621522440) (lf 1892455) (lf 1892455)) (node (lf 3359035) (lf 97863514947634) (lf 3359035) (lf 3359035))) (node (node (lf 3422724115) (lf 688182) (lf 3422724115) (lf 3422724115)) (node (lf 7896134315035445444742) (lf 129749620351012) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1657395039200723052) (lf 1098955282677284876) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3178857) (lf 1098989367538286666) (lf 3178857) (lf 3178857))) (node (node (lf 51129237069837) (lf 131948912214080) (lf 51129237069837) (lf 51129237069837)) (node (lf 102158438020456222074355730) (lf 945863680263340100) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 2072701) (lf 7453367392674450538516) (lf 2072701) (lf 2072701)) (lf 13086670872)) (node (node (lf 1315106069256880132) (lf 12818087944) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 53332555767837) (lf 129756868477023) (lf 53332555767837) (lf 53332555767837)) (node (lf 3260675) (lf 1062958370958917668) (lf 3260675) (lf 3260675)) (lf 981891933633462330))) (node (node (node (lf 1006739467) (lf 131948912050200) (lf 1006739467) (lf 1006739467)) (node (lf 1423205656064114716) (lf 1004410478975811604) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 13282196222757368004680) (lf 1098986069003108360) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3227973) (lf 909830485801779260) (lf 3227973) (lf 3227973))) (node (node (lf 7748434236364146507923) (lf 14630469696) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 58829174300683) (lf 115461539381286) (lf 58829174300683) (lf 58829174300683)) (node (lf 16577880275) (lf 9002893890470824935436) (lf 16577880275) (lf 16577880275)) (node (lf 3539313) (lf 134148204068956) (lf 3539313) (lf 3539313))) (node (node (lf 103914386137229) (lf 1135017065582624840) (lf 103914386137229) (lf 103914386137229)) (node (lf 64327672045589) (lf 909835982755938374) (lf 64327672045589) (lf 64327672045589)) (node (lf 141304224719085) (lf 9002956945263654748180) (lf 141304224719085) (lf 141304224719085)) (lf 900805692213190684)) (node (node (lf 837765199679471754) (lf 122609640030216) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 1843297) (lf 134148204068959) (lf 1843297) (lf 1843297)) (node (lf 3457297) (lf 134148204068900) (lf 3457297) (lf 3457297)) (lf 1080977173353726030)))) (node (node (node (node (lf 1204357) (lf 1008885487810838544) (lf 1204357) (lf 1204357)) (node (lf 63225878470707) (lf 105012756004876) (lf 63225878470707) (lf 63225878470707)) (node (lf 1990885) (lf 909808493555515400) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 118760812396582) (lf 3490079) (lf 3490079))) (node (node (lf 1206980094170578948) (lf 900805692213346332) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 614467) (lf 1098983322371915796) (lf 614467) (lf 614467)) (node (lf 68727060930667) (lf 129749620686856) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195219) (lf 945863680867319876) (lf 3195219) (lf 3195219))) (node (node (lf 13745439023113) (lf 16912449620) (lf 13745439023113) (lf 13745439023113)) (node (lf 129755929673868) (lf 105014769811498) (lf 129755929673868) (lf 129755929673868)) (node (lf 8121147447) (lf 81366410887188) (lf 8121147447) (lf 8121147447)) (lf 3408255)) (node (node (lf 1269911) (lf 1135030259721961556) (lf 1269911) (lf 1269911)) (node (lf 123709622509769) (lf 111057050501194) (lf 123709622509769) (lf 123709622509769)) (node (lf 2105535) (lf 882803388063301668) (lf 2105535) (lf 2105535)) (lf 13825065027))) (node (node (node (lf 2483101701) (lf 1080943082922835984) (lf 2483101701) (lf 2483101701)) (node (lf 16443220117) (lf 945832893937762316) (lf 16443220117) (lf 16443220117)) (node (lf 7047258181) (lf 6174326792) (lf 7047258181) (lf 7047258181)) (node (lf 3309867) (lf 891806191687614506) (lf 3309867) (lf 3309867))) (node (node (lf 7600842263877932630150) (lf 1134992876326518812) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 47834058006599) (lf 115461539381284) (lf 47834058006599) (lf 47834058006599)) (node (lf 110620845065368920025317422) (lf 882782497342259212) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3408225) (lf 1098987168514932806) (lf 3408225) (lf 3408225))) (node (node (lf 12550643867) (lf 963880277192015926) (lf 12550643867) (lf 12550643867)) (node (lf 1974497) (lf 1004410481660166204) (lf 1974497) (lf 1974497)) (node (lf 8255266907) (lf 1098959680723795988) (lf 8255266907) (lf 8255266907)) (lf 900827137522073616)) (node (node (lf 6509830161) (lf 111063492976714) (lf 6509830161) (lf 6509830161)) (node (lf 1126021967331868874) (lf 1062964973599031378) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 8657969249) (lf 1098981670956531748) (lf 8657969249) (lf 8657969249)) (lf 107214866432054))) (node (node (node (lf 4764803079) (lf 688152) (lf 4764803079) (lf 4764803079)) (node (lf 138001260109995) (lf 122605478903828) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047274535) (lf 118759872757768) (lf 7047274535) (lf 7047274535)) (node (lf 3277117) (lf 1098976173398753330) (lf 3277117) (lf 3277117))) (node (node (lf 3422773267) (lf 16912449590) (lf 3422773267) (lf 3422773267)) (node (lf 1646665) (lf 134153237332004) (lf 1646665) (lf 1646665)) (node (lf 7986913395) (lf 9002812825677532119052) (lf 7986913395) (lf 7986913395)) (node (lf 3178861) (lf 115455700992082) (lf 3178861) (lf 3178861))) (node (node (lf 33537050976269) (lf 1080987063388209216) (lf 33537050976269) (lf 33537050976269)) (node (lf 981902380672499858) (lf 107764958068804) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 70926889558125) (lf 882786897804951572) (lf 70926889558125) (lf 70926889558125)) (lf 113262784528408)) (node (node (lf 56628540203047) (lf 14965587976) (lf 56628540203047) (lf 56628540203047)) (node (lf 12839366271999406669852) (lf 12818645084) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 3326211) (lf 1098989367538040868) (lf 3326211) (lf 3326211)) (lf 131952334995520))) (node (node (node (lf 2885804043) (lf 123151745450008) (lf 2885804043) (lf 2885804043)) (node (lf 16980091037) (lf 909808494965243924) (lf 16980091037) (lf 16980091037)) (node (lf 7315742795) (lf 1098987168514752520) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 118759873118268) (lf 3162439) (lf 3162439))) (node (node (lf 10182728842672787832836) (lf 16912449600) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 12175328519691862294538) (lf 12818546726) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16309182643) (lf 909804096717406220) (lf 16309182643) (lf 16309182643)) (lf 3342709)) (node (node (lf 846764701413228684) (lf 1080977167783460942) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 65426781003847) (lf 118760544133190) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153060609606975676) (lf 81370840530964) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 981891931620196380)) (node (node (lf 8633913991695749628042) (lf 12818546696) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 17248821465) (lf 76968229961736) (lf 17248821465) (lf 17248821465)) (node (lf 3277077) (lf 882803388063301670) (lf 3277077) (lf 3277077)) (lf 119859854393428)))) (node (node (node (node (lf 1204359) (lf 9297861653864642740240) (lf 1204359) (lf 1204359)) (node (lf 12550824083) (lf 860285394758287372) (lf 12550824083) (lf 12550824083)) (node (lf 1990887) (lf 81370839941128) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 1098993765584617510) (lf 3227941) (lf 3227941))) (node (node (lf 10537246853) (lf 1134992876326354972) (lf 10537246853) (lf 10537246853)) (node (lf 1663171) (lf 105014769303588) (lf 1663171) (lf 1663171)) (node (lf 1639378441399517284) (lf 6567707499954620760076) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424597) (lf 1062968272469459012) (lf 3424597) (lf 3424597))) (node (node (lf 1261025489527685128) (lf 138553095848026) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 12322920488879339945998) (lf 1004410480989077554) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 66528440393833) (lf 945837291111481364) (lf 66528440393833) (lf 66528440393833)) (lf 3539327)) (node (node (lf 1237135) (lf 9298167939321234718810) (lf 1237135) (lf 1237135)) (node (lf 14564376776) (lf 1062960575552520266) (lf 14564376776) (lf 14564376776)) (node (lf 2056383) (lf 97862709297188) (lf 2056383) (lf 2056383)) (lf 14631067738))) (node (node (node (lf 4630618117) (lf 1080943082922999824) (lf 4630618117) (lf 4630618117)) (node (lf 11437512784544503578646) (lf 122610043158540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7315693605) (lf 93465468026888) (lf 7315693605) (lf 7315693605)) (node (lf 3457327) (lf 8707709977384637136946) (lf 3457327) (lf 3457327))) (node (node (lf 1224996691971784716) (lf 1134992876326813724) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 98531217785703672605851654) (lf 14497079332) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040911023) (lf 76972793561100) (lf 16040911023) (lf 16040911023)) (node (lf 3514795) (lf 8707809069770579001418) (lf 3514795) (lf 3514795))) (node (node (lf 12550627467) (lf 1135009369000935482) (lf 12550627467) (lf 12550627467)) (node (lf 1728595) (lf 105015977771068) (lf 1728595) (lf 1728595)) (node (lf 16980599019) (lf 801722103706828820) (lf 16980599019) (lf 16980599019)) (lf 981891930814890000)) (node (node (lf 303139) (lf 14497079391) (lf 303139) (lf 303139)) (node (lf 9224371956382669815962) (lf 1099000918718709842) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050849) (lf 118760409694244) (lf 17249050849) (lf 17249050849)) (lf 119859854393398))) (node (node (node (lf 13355901063) (lf 16912449560) (lf 13355901063) (lf 13355901063)) (node (lf 9224227824150619963546) (lf 860280997248581652) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911047) (lf 1098981670956531720) (lf 16040911047) (lf 16040911047)) (node (lf 3408193) (lf 7748515319844572790844) (lf 3408193) (lf 3408193))) (node (node (lf 10403094675) (lf 12482936890) (lf 10403094675) (lf 10403094675)) (node (lf 57729259970569) (lf 105015306240038) (lf 57729259970569) (lf 57729259970569)) (node (lf 7986896947) (lf 846753701934104588) (lf 7986896947) (lf 7986896947)) (node (lf 3342701) (lf 1098993765584797778) (lf 3342701) (lf 3342701))) (node (node (lf 85835946946058649289785356) (lf 8043708267617806041160) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 51132995625029) (lf 107764958167108) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329235005) (lf 891794097059708948) (lf 68727329235005) (lf 68727329235005)) (lf 131952334995480)) (node (node (lf 1400875) (lf 107764957872136) (lf 1400875) (lf 1400875)) (node (lf 794719) (lf 134148203970623) (lf 794719) (lf 794719)) (node (lf 3227913) (lf 14496268324) (lf 3227913) (lf 3227913)) (lf 981894683016511560))) (node (node (node (lf 11476770955) (lf 123153356161048) (lf 11476770955) (lf 11476770955)) (node (lf 516155) (lf 1004418175557320724) (lf 516155) (lf 516155)) (node (lf 8255266859) (lf 118761349333000) (lf 8255266859) (lf 8255266859)) (node (lf 3342663) (lf 1062952873401057340) (lf 3342663) (lf 3342663))) (node (node (lf 10537312403) (lf 123158724870216) (lf 10537312403) (lf 10537312403)) (node (lf 14698504331) (lf 134155384815654) (lf 14698504331) (lf 14698504331)) (node (lf 68727329415253) (lf 8707809035685718540300) (lf 68727329415253) (lf 68727329415253)) (lf 3449251)) (node (node (lf 270359) (lf 8265105228598277226574) (lf 270359) (lf 270359)) (node (lf 12618104422856248573974) (lf 108864469794886) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 1056887) (lf 1098959680724336660) (lf 1056887) (lf 1056887)) (lf 1335350)) (node (node (lf 61026049777679) (lf 6980100104) (lf 61026049777679) (lf 61026049777679)) (node (lf 1153045214564909216) (lf 909804095508938760) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3424537) (lf 882808885621522470) (lf 3424537) (lf 3424537)) (lf 138551552344148))))) (node (node (node (node (node (lf 155655) (lf 1135030264486920288) (lf 155655) (lf 155655)) (node (lf 1071961176664260750) (lf 134148203995144) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 942183) (lf 1098955282677071880) (lf 942183) (lf 942183)) (node (lf 3375389) (lf 945863679390810150) (lf 3375389) (lf 3375389))) (node (node (lf 13624500363) (lf 109961632350236) (lf 13624500363) (lf 13624500363)) (node (lf 1441187619047702560) (lf 81370236551188) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 15906726091) (lf 14496268296) (lf 15906726091) (lf 15906726091)) (node (lf 3260747) (lf 891820485338775620) (lf 3260747) (lf 3260747))) (node (node (lf 3691192343) (lf 119860592590926) (lf 3691192343) (lf 3691192343)) (node (lf 1663117) (lf 1004410480452206634) (lf 1663117) (lf 1663117)) (node (lf 13724936101522781798484) (lf 1098997065730392076) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3375485)) (node (node (lf 778255) (lf 1008923970718318676) (lf 778255) (lf 778255)) (node (lf 119311441649815) (lf 945866985240674378) (lf 119311441649815) (lf 119311441649815)) (node (lf 974943) (lf 14495825956) (lf 974943) (lf 974943)) (lf 1335360))) (node (node (node (lf 1597579) (lf 9664364560) (lf 1597579) (lf 1597579)) (node (lf 2007219) (lf 882782499154460684) (lf 2007219) (lf 2007219)) (node (lf 1925283) (lf 107756703219720) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 129749620588582) (lf 3211559) (lf 3211559))) (node (node (lf 3154239499) (lf 927827290783072284) (lf 3154239499) (lf 3154239499)) (node (lf 11953940559313576148996) (lf 107764957872164) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1135039063399416036) (lf 972858892767887372) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3178845) (lf 1098986069003403332) (lf 3178845) (lf 3178845))) (node (node (lf 6107144219) (lf 138554572243056) (lf 6107144219) (lf 6107144219)) (node (lf 1843407) (lf 97862709403698) (lf 1843407) (lf 1843407)) (node (lf 1693423836756623464) (lf 1098959680723779604) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 9664225296)) (node (node (lf 2214830097) (lf 14965792804) (lf 2214830097) (lf 2214830097)) (node (lf 67626206978131) (lf 1099000918181838922) (lf 67626206978131) (lf 67626206978131)) (node (lf 8658067577) (lf 891816085010481188) (lf 8658067577) (lf 8658067577)) (lf 1335416))) (node (node (node (lf 13221601413) (lf 85766202163224) (lf 13221601413) (lf 13221601413)) (node (lf 32439015923739) (lf 76972794044428) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906676933) (lf 97863514603528) (lf 15906676933) (lf 15906676933)) (node (lf 3424567) (lf 909824987438334002) (lf 3424567) (lf 3424567))) (node (node (lf 1204243) (lf 12482723894) (lf 1204243) (lf 1204243)) (node (lf 127008023109831) (lf 14966030372) (lf 127008023109831) (lf 127008023109831)) (node (lf 70926084186217) (lf 118756651352076) (lf 70926084186217) (lf 70926084186217)) (node (lf 3260771) (lf 1062960569982353482) (lf 3260771) (lf 3260771))) (node (node (lf 15944730714125) (lf 117653516222528) (lf 15944730714125) (lf 15944730714125)) (node (lf 102158438020456222141603906) (lf 909834883244310596) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846250203) (lf 846758100785922068) (lf 16846250203) (lf 16846250203)) (lf 107212852920344)) (node (node (lf 1466531) (lf 105013292728328) (lf 1466531) (lf 1466531)) (node (lf 51133398294557) (lf 14496366687) (lf 51133398294557) (lf 51133398294557)) (node (lf 3195139) (lf 118760543928356) (lf 3195139) (lf 3195139)) (lf 900827140340645946))) (node (node (node (lf 9740205138888510980100) (lf 1135009369000722456) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 68723839311901) (lf 860290892853379092) (lf 68723839311901) (lf 68723839311901)) (node (lf 66528037642313) (lf 107758314094600) (lf 66528037642313) (lf 66528037642313)) (node (lf 3547567) (lf 9002893916859104002108) (lf 3547567) (lf 3547567))) (node (node (lf 12013756563) (lf 13422362688) (lf 12013756563) (lf 12013756563)) (node (lf 14564270277) (lf 122608834625574) (lf 14564270277) (lf 14564270277)) (node (lf 16846332147) (lf 972885281047347212) (lf 16846332147) (lf 16846332147)) (node (lf 3457393) (lf 134154915053672) (lf 3457393) (lf 3457393))) (node (node (lf 86322065875085) (lf 8265105225299742343240) (lf 86322065875085) (lf 86322065875085)) (node (lf 64327135158293) (lf 1098986074036666436) (lf 64327135158293) (lf 64327135158293)) (node (lf 114852675792889672121417788) (lf 972892978165727252) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 878297595318222876)) (node (node (lf 10994736881380117200906) (lf 111057050353672) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1827035) (lf 129749620686943) (lf 1827035) (lf 1827035)) (node (lf 3293453) (lf 129749620588580) (lf 3293453) (lf 3293453)) (lf 981897981551394894)))) (node (node (node (node (lf 77978150488493595035746308) (lf 9663873040) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 16107552912) (lf 1004384090159480844) (lf 16107552912) (lf 16107552912)) (node (lf 106994141370981130044981282) (lf 846758097832804360) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 1098986069003108390) (lf 3359007) (lf 3359007))) (node (node (lf 9887580933094851559428) (lf 123155772080156) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1441222253865320480) (lf 1062954525352886292) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 16846250155) (lf 6980075528) (lf 16846250155) (lf 16846250155)) (node (lf 3490127) (lf 909834883848290372) (lf 3490127) (lf 3490127))) (node (node (lf 5838921751) (lf 15033172052) (lf 5838921751) (lf 5838921751)) (node (lf 1613965) (lf 105014769713194) (lf 1613965) (lf 1613965)) (node (lf 138554908754148) (lf 1062926485121990668) (lf 138554908754148) (lf 138554908754148)) (lf 3539325)) (node (node (lf 1319055) (lf 1135026961187029076) (lf 1319055) (lf 1319055)) (node (lf 9076798002144061571222) (lf 118760812568650) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2105591) (lf 134148203528228) (lf 2105591) (lf 2105591)) (lf 13422362691))) (node (node (node (lf 1089541) (lf 138548129792016) (lf 1089541) (lf 1089541)) (node (lf 1548437) (lf 909832137485139980) (lf 1548437) (lf 1548437)) (node (lf 1876069) (lf 6979616776) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 7453367404769078444074) (lf 3162411) (lf 3162411))) (node (node (lf 11745222795) (lf 1008892084881096732) (lf 11745222795) (lf 11745222795)) (node (lf 15369543813) (lf 111063492804644) (lf 15369543813) (lf 15369543813)) (node (lf 7449960527) (lf 76968364376076) (lf 7449960527) (lf 7449960527)) (node (lf 3342685) (lf 118760544206918) (lf 3342685) (lf 3342685))) (node (node (lf 85232590957988797898440714) (lf 5637668918) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1843401) (lf 1062954527366152242) (lf 1843401) (lf 1843401)) (node (lf 8389615723) (lf 118757188222996) (lf 8389615723) (lf 8389615723)) (lf 89619861864464)) (node (node (lf 4362346521) (lf 122608700391487) (lf 4362346521) (lf 4362346521)) (node (lf 104576584825608357357961242) (lf 115455097012306) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034801) (lf 103360267517988) (lf 8658034801) (lf 8658034801)) (lf 16913031292))) (node (node (node (lf 1006706695) (lf 524312) (lf 1006706695) (lf 1006706695)) (node (lf 103916399583387) (lf 1098955282677751820) (lf 103916399583387) (lf 103916399583387)) (node (lf 7449944167) (lf 891816085010481160) (lf 7449944167) (lf 7449944167)) (node (lf 3391803) (lf 1062947375842820146) (lf 3391803) (lf 3391803))) (node (node (lf 5570207763) (lf 15033172022) (lf 5570207763) (lf 5570207763)) (node (lf 8486430125394151096454) (lf 129755190755364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1657395039200723048) (lf 6936777489418304241676) (lf 1657395039200723048) (lf 1657395039200723048)) (node (lf 3211625) (lf 9003074068540780544074) (lf 3211625) (lf 3211625))) (node (node (lf 18143888187405) (lf 8053751872) (lf 18143888187405) (lf 18143888187405)) (node (lf 120410953375891) (lf 1004418178778546244) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727732084845) (lf 7748515297854340235284) (lf 68727732084845) (lf 68727732084845)) (lf 102265520603160)) (node (node (lf 1315106069256880132) (lf 6375637000) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 68725987057693) (lf 129757339123820) (lf 68725987057693) (lf 68725987057693)) (node (lf 3285391) (lf 1098987168514752548) (lf 3285391) (lf 3285391)) (lf 1008913531397734458))) (node (node (node (lf 1812045835) (lf 109956800512024) (lf 1812045835) (lf 1812045835)) (node (lf 1423205656265465884) (lf 891794096455729172) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1925227) (lf 118760543928328) (lf 1925227) (lf 1925227)) (node (lf 3260741) (lf 972892980850081852) (lf 3260741) (lf 3260741))) (node (node (lf 1220629) (lf 15033172032) (lf 1220629) (lf 1220629)) (node (lf 12175328519692063694914) (lf 122609640030246) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880243) (lf 891789699013197836) (lf 16577880243) (lf 16577880243)) (node (lf 3228021) (lf 1099008059235991656) (lf 3228021) (lf 3228021))) (node (node (lf 6936696433977169445004) (lf 963883575726997582) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 64327135043605) (lf 1004413780866187334) (lf 64327135043605) (lf 64327135043605)) (node (lf 141304224653501) (lf 118757188665364) (lf 141304224653501) (lf 141304224653501)) (lf 900827138327379996)) (node (node (lf 1053944579064422562) (lf 14497079304) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1585337444088922204) (lf 1099008064269221996) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3490065) (lf 1099008059235991588) (lf 3490065) (lf 3490065)) (lf 1135020368882270286)))) (node (node (node (node (lf 1335429) (lf 85771570872336) (lf 1335429) (lf 1335429)) (node (lf 11289668611578869858322) (lf 122604942049292) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1876163) (lf 945837291111350280) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 111056849027110) (lf 3522847) (lf 3522847))) (node (node (lf 1206980094371930116) (lf 900805692213428252) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 680003) (lf 1099000914557960212) (lf 680003) (lf 680003)) (node (lf 13429788193594314408036) (lf 134148204068872) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3227987) (lf 9002956971651933814852) (lf 3227987) (lf 3227987))) (node (node (lf 18143619751945) (lf 123159664394326) (lf 18143619751945) (lf 18143619751945)) (node (lf 1695823) (lf 1062972119015325738) (lf 1695823) (lf 1695823)) (node (lf 16577880279) (lf 846758097832935444) (lf 16577880279) (lf 16577880279)) (lf 3441023)) (node (node (lf 1269903) (lf 131949449314388) (lf 1269903) (lf 1269903)) (node (lf 123159866687688) (lf 122609103241290) (lf 123159866687688) (lf 123159866687688)) (node (lf 2056439) (lf 891810587452260388) (lf 2056439) (lf 2056439)) (lf 1335380))) (node (node (node (lf 4630585349) (lf 8265069165716397735952) (lf 4630585349) (lf 4630585349)) (node (lf 134153036513428) (lf 1004418175020449804) (lf 134153036513428) (lf 134153036513428)) (node (lf 7047258149) (lf 6979633160) (lf 7047258149) (lf 7047258149)) (node (lf 3359023) (lf 909820589391822890) (lf 3359023) (lf 3359023))) (node (node (lf 1187857) (lf 8265123215508996046876) (lf 1187857) (lf 1187857)) (node (lf 47834057990151) (lf 115455096930340) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943823) (lf 891789696731217932) (lf 16040943823) (lf 16040943823)) (node (lf 3440993) (lf 1062958370959196230) (lf 3440993) (lf 3440993))) (node (node (lf 14698127515) (lf 131948912214070) (lf 14698127515) (lf 14698127515)) (node (lf 1843345) (lf 909832140706365500) (lf 1843345) (lf 1843345)) (node (lf 8255266875) (lf 7231889370199221420052) (lf 8255266875) (lf 8255266875)) (lf 927831143100301328)) (node (node (lf 6510092321) (lf 122609640030271) (lf 6510092321) (lf 6510092321)) (node (lf 999919527894007962) (lf 1062964968028889170) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 8657969217) (lf 891820483057057828) (lf 8657969217) (lf 8657969217)) (lf 109964249595958))) (node (node (node (lf 4764917767) (lf 15033171992) (lf 4764917767) (lf 4764917767)) (node (lf 7010609527555859234970) (lf 105013292875796) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7449927719) (lf 103360267517960) (lf 7449927719) (lf 7449927719)) (node (lf 3326269) (lf 9003074055346641010738) (lf 3326269) (lf 3326269))) (node (node (lf 5570256915) (lf 12482773050) (lf 5570256915) (lf 5570256915)) (node (lf 57729259987013) (lf 134148203995172) (lf 57729259987013) (lf 57729259987013)) (node (lf 8255348851) (lf 7231970430594467725324) (lf 8255348851) (lf 8255348851)) (node (lf 3244397) (lf 1062964968028864594) (lf 3244397) (lf 3244397))) (node (node (lf 51129237020685) (lf 131949449314368) (lf 51129237020685) (lf 51129237020685)) (node (lf 1089988771729391762) (lf 107758515617860) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 70926889492541) (lf 9002893894868871446548) (lf 70926889492541) (lf 70926889492541)) (lf 13086916632)) (node (node (lf 56628540137479) (lf 105014769303560) (lf 56628540137479) (lf 56628540137479)) (node (lf 12839492374438441861148) (lf 6980100188) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3350935) (lf 115454895603748) (lf 3350935) (lf 3350935)) (lf 131948912074816))) (node (node (node (lf 5033287691) (lf 131948912214040) (lf 5033287691) (lf 5033287691)) (node (lf 138551150198940) (lf 1004413777510744084) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315742763) (lf 118760812396552) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 1062968271932588092) (lf 3211591) (lf 3211591))) (node (node (lf 83418980732527781374738436) (lf 113263120072776) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 99740291233317385788735498) (lf 14966030374) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056519836713138) (lf 909804097522712588) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3252619)) (node (node (lf 846763051944411276) (lf 113257751412814) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 47834326425623) (lf 122610043633734) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153060609606910140) (lf 1062930883168403476) (lf 1153060609606910140) (lf 1153060609606910140)) (lf 1008913529384468508)) (node (node (lf 1433647) (lf 6376095752) (lf 1433647) (lf 1433647)) (node (lf 15101272225) (lf 846753699786227720) (lf 15101272225) (lf 15101272225)) (node (lf 3293461) (lf 118759201587238) (lf 3293461) (lf 3293461)) (lf 123151745450019)))) (node (node (node (node (lf 1335431) (lf 9664118800) (lf 1335431) (lf 1335431)) (node (lf 16308986035) (lf 801717705861644300) (lf 16308986035) (lf 16308986035)) (node (lf 1892547) (lf 1062930883167813640) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 14496268326) (lf 3260709) (lf 3260709))) (node (node (lf 702640716170477700) (lf 7600959364060951412764) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 1728707) (lf 122606955348004) (lf 1728707) (lf 1728707)) (node (lf 1639378441600868452) (lf 6936642381429482881036) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3424599) (lf 1098997069488488516) (lf 3424599) (lf 3424599))) (node (node (lf 1261025489527668744) (lf 131956428636256) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 12322920488879339913230) (lf 909832140035276850) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 70926621122665) (lf 118757188206612) (lf 70926621122665) (lf 70926621122665)) (lf 89619861536784)) (node (node (lf 1564815) (lf 1080987063925211232) (lf 1564815) (lf 1564815)) (node (lf 123159866687688) (lf 1062960569982378058) (lf 123159866687688) (lf 123159866687688)) (node (lf 2023663) (lf 97863514603556) (lf 2023663) (lf 2023663)) (lf 14631329882))) (node (node (node (lf 2483200005) (lf 79172890951696) (lf 2483200005) (lf 2483200005)) (node (lf 11437512784544503480342) (lf 105012756447244) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7852564549) (lf 846774590507466760) (lf 7852564549) (lf 7852564549)) (node (lf 3506479) (lf 882803389674061874) (lf 3506479) (lf 3506479))) (node (node (lf 1224996691971784712) (lf 11677384750) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 98531217821732469624815622) (lf 14496292900) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040714415) (lf 1062926485121433612) (lf 16040714415) (lf 16040714415)) (node (lf 3539297) (lf 118760812544074) (lf 3539297) (lf 3539297))) (node (node (lf 14698111115) (lf 109956800512064) (lf 14698111115) (lf 14698111115)) (node (lf 50033618231379) (lf 1062954528037240892) (lf 50033618231379) (lf 50033618231379)) (node (lf 16980599003) (lf 7231970434992514236436) (lf 16980599003) (lf 16980599003)) (lf 1080953530431176720)) (node (node (lf 319523) (lf 12818571356) (lf 319523) (lf 319523)) (node (lf 53332555817045) (lf 14497079388) (lf 53332555817045) (lf 53332555817045)) (node (lf 17248952545) (lf 107758314094628) (lf 17248952545) (lf 17248952545)) (lf 123158389325878))) (node (node (node (lf 108861718642823) (lf 1080959575597105176) (lf 108861718642823) (lf 108861718642823)) (node (lf 1548349) (lf 1004396185324437524) (lf 1548349) (lf 1548349)) (node (lf 16577781959) (lf 891820483057057800) (lf 16577781959) (lf 16577781959)) (node (lf 3440961) (lf 972885284268572732) (lf 3440961) (lf 3440961))) (node (node (lf 12013707411) (lf 123157785346106) (lf 12013707411) (lf 12013707411)) (node (lf 1477237857281687620) (lf 105015977410598) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 8255332435) (lf 846753702739410956) (lf 8255332435) (lf 8255332435)) (node (lf 3211631) (lf 14496366684) (lf 3211631) (lf 3211631))) (node (node (lf 85837127663781805736280084) (lf 8265069196502723313736) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 64327672045651) (lf 107759119622212) (lf 64327672045651) (lf 64327672045651)) (node (lf 68726792364093) (lf 972888580119150612) (lf 68726792364093) (lf 68726792364093)) (lf 131954482479128)) (node (node (lf 58827831894059) (lf 107758515421192) (lf 58827831894059) (lf 58827831894059)) (node (lf 778331) (lf 134153237332060) (lf 778331) (lf 778331)) (node (lf 3293449) (lf 14496366628) (lf 3293449) (lf 3293449)) (lf 1008916278633300040))) (node (node (node (lf 11476787339) (lf 138546787581976) (lf 11476787339) (lf 11476787339)) (node (lf 516151) (lf 118760074805268) (lf 516151) (lf 516151)) (node (lf 7181262891) (lf 115454895603720) (lf 7181262891) (lf 7181262891)) (node (lf 3490121) (lf 1098981670956892220) (lf 3490121) (lf 3490121))) (node (node (lf 10537312389) (lf 131954818023496) (lf 10537312389) (lf 10537312389)) (node (lf 129207314800843) (lf 860285396771553322) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727597867093) (lf 9002956940865608237068) (lf 68727597867093) (lf 68727597867093)) (lf 3506553)) (node (node (lf 778273) (lf 8265123242996786741326) (lf 778273) (lf 778273)) (node (lf 119311441748167) (lf 108858631249990) (lf 119311441748167) (lf 119311441748167)) (node (lf 1056863) (lf 9003074038853966594068) (lf 1056863) (lf 1056863)) (lf 548918)) (node (node (lf 11142328850567594852366) (lf 129755190755336) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 843877) (lf 118756651139080) (lf 843877) (lf 843877)) (node (lf 3490073) (lf 103360267517990) (lf 3490073) (lf 3490073)) (lf 1135024766928781398))))))
set_option maxRecDepth 524288 in
private def p21551 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1af434745ef8d7a17ba32cc6bd0cfd17fe35e85fe801f196400746578cb2195a311c6590c4517a632c85e88bc319642f045d18d621742356c6b10d59179e35885e68dcf1ba4373463d8dd218f234ec6fd0d391a7e37e869e8dc31c2c384464f8e16193a362c7130d89180e38986028d1b1c4c346464d8e261932322c7130c89175637085d48dbf1b8437846ab8dc21aaa32ac6e10ca91aa637b86a88d0b1bdc34245e58dee179225ac7050969185e3818616825f1c0c09745c38e06170a349c7030d25162e38c858a8da71c742c546cb8e2a162a364c71b0b151b1e38b858a8d8b1c442c544b58dbe12d2240c6d30901103e363840e8d871b1420746c18d86103a30bc6c1081d1856365840e8c271b2420741898c2a0622308c6130311183e30b81888c0b18440c446038c1e0622097c603025d1756302812e801f175400745d18ba2003a2e6c5cd001d172e2e5800e8b8f171c00745c38b86003a0e8c1bd08720742125c27d04950ebe1ef83ae86f30f841bc437b87c20dea1bec3e106f90c7e1f1831e85e30a5417842f5852a0bd2177c29505dd0d2e14b834a9f5f0f741f843ef87ba0fba03fc1c500fd3e6e0db8f9a9f230a0c7c84f7b8b323dea7bac2831ee93e0614f8f8082f316e40bc4f6588fe3d927a6c4f51e993c5e1488f169f5b10f47954f3d85263cf2103c285040d0c8e1f5832283db07140f641f1838a07c20f7c1c503dd0ed61f383b486030a741804353853e0d4a12cc28304b1095e141825683e707140f9435b853e0d6a1aac29f06a90b4614d82d087270fa41c9439187d20e421c7c3e9071d08860e3822083eb07140fa42d385360b4a167c29b059d0b2e14d82ca859b0a6c1664359853e0d621c5c3e907150e361f4838c87fb0f941fe43bd87ce0ef21dcc3e707710ede1f383b687770f9c1dd4f79853e3de27b6c1c51ed93eae08c8fa98d6e17f637e85fc9f4f01041544fa581f63d7c15446a18d7a1a82323c6fd0c8d3e8e2828fa185523e7e33886f29a6b033407c4d2d9a5a34d203fc20100fe07c27cec5f70de502be05880af00590aa614882a89f370f742dc83f09f333e641b383631aa13e666b3836f1d210d5e14f83569a5b3e64696836f1c0d3e661b383631a513e5e1b38e929f2b0dbc1b38e949f2716c41e68f8b03561afc0af860d8cce18327c8c54104b13dce7b98dbb1a320d846df43f387ba0fca7c7c3e907ca0e5a7c6c6b70df71bf437d4f8b87ba06ac1e683f097e73e2c7c6815902b62fca7c6cc1b02aa30027c5cc0f17ee055c62b4f899af23a8c1b28ed89f0f163c2cb857281f30a4402080f91ebe0aa21abc4f506ad3e0e7c188929c3b0fa428c82c3072134d669a8e1d06ca383a7c2ca97177a0d945b5435781d60d5a7c1c8f304c2238a24fc045093d096e141825a9f0303841ac4f7f87d20f941cd4f7d844200b40f4813d04b93dee2c884830aed3de61f383e906a508660e182189eef0a7c07083569eeb150412d4f739ee634741ae8d209ee70dac1b28dd69ee30a7c1ab46d18da2177e35885de88b3116426e823b081e076c2eb86ca84bb0a0c12e4f6f826a05d27b6c491010e07ca7b5c43508d93abe0e0807103c112e625e84b908590a9614882a49d37070403881e69d073abc74d82db1d053abe16e82d91d5d3da616e843505513d9e01e8f629ecb070403d81e69ec710ec15546718d6219c22fbc6b10bed3d8614881571e2e3cfc7afc6730bf319642fc4f5d98fe324c1b18c669eb73d6c1b6836119093d6e63f836719253d662568281014607fa145c5ad05153d5e21c855b09393d5621e8477038201c479581e51ea718bc30c4f5185360fac1f482d29e9f01ec0f246418e0619027a6c0eb06b508f613f823c8bb7176c335417984f605e27a5c037054d3d2614d805b01660b4a31bc7130c6d3d1e2678f099e121a327a2c53d0a7610b27a1c53f0aed3d0633186bb8d7a1aea0bcc1b7051d05de0bb818b02f11b5620786d509393cfe1b780cd01f5073e21b81ce9e7b116c02c82be9e77073479cc0671e6f186c2edc7050bb53cd60e68f3389363cc636b861c9e5f171433446d58daa1c0c3604f2d8ab20db428341cb837a072a795c1bd00760742794c47509313c9e04f816702d60682792c2a71e471274790c66d0daf1bdc36b4f1f8ab6141a2e9c6710ba63c7631081cc8b9f173c37885069e3718640e646818d021c0c3344f198d021c0c30c4f17887e01041b782aa9e2b0d9c06780fa9e2711040e84f118c3e17d637085f49e1f149c786c5ff0d7a1bfa24fc07d013d126e24f840109353c1e23a849c8c5b037406d81a08c4b3c1c312457b87d612fc19145798af216342bd45d78bae18b233dc6b10cf53c2e2c584cf0e223c2638986e28ceb1c0c34045c58b8a19d2783c7030d99364623b84751b2118be381862e9e0b156424e4f038abe1272367c47708ea38ba34cc5cf0d3117262e486ce8cef172433b4f018d0a1bdc34b42b185320ac277fc49d1dfb1a0438186d49df716a426746278e0a189a344c5d30d1118c631387050c613be6381862499ef0c0c67b46438c8618ce37b86328bdb1ba42f64ef78222044c0164ef58c9a1c4c383428d84f60a32779c18d032a05d2778c18f032e05d2637c2d705ba31ba0e6c1bd0399326e7788ef3006200d464d4ef39de2302401d8bf29de300cc01c803f17e9) (ReplayFast.packedGroup 6 0x10c01b89cc9777033c141905b044213ac5dd507f819a033c550905b156941f603880731606403c5a2507b806e0aa42ed8066a0f319ec3094b5d96ba10dc21a8aa696bb2d742218ac8a0ef0b747b550758506037c110507382124064786cf0d023134d61b78d34a07701f40fa501780e20242807c283050a3cc6248808703e92bee3398623039d2be635086c895eb00d40e74af1a0761c2a574cfe308d52b9623b861695c300d40198a5095bb191480745c78cee171a56dc44117d52a662e88620942b10f40e68f311e0d274e4e98ae115ea2a6456e8a1500762b9430c86210c3a19d42f386d7061a0c0c57c8ae9087a2b6c7838aed80e6405c04a4ae595322b7450a89d315c23eb41868af895bb274c1878ae094af0a1426880c5041d274e54c804308862bd456e8a5720e60d741b48af115da2bec274903d15ca073431086710cce0b644e95073953241c602184430ba7174c155506f8c460732836c6dd20bf188c0e5505d80e6412e31085e7012940e622982b895bb412c56e8afb06da2bd256ed04b20ba2a6401f8add15ea0dac570906f0c4217dc07a8157061e285256fc07301292b761188adf044e2b7482580f3153216742ca902f0c3e195457a836b06c22b84576844909d2143c2a68577207209b2825caf5153200fc8368afb088207348368afb20962a64220905d007e188430f85f70dbe417a836d05d153200fc83786210bee03ec0ac906ca0df40bc54c506d84622b7a835c6710555417e07d85070a9a417a82bc14520ad41a613288d6a0cf17fc08c50658c3e418e36f8502a0bf0514141815920bd4186274850ea0bf09dc56f504b89b6412c56e505d819e03345768add20b70a0c82cc0eb09ea088282bc54d04ed412e14184d309b208840758aec95b711dc8258adaa0ab1b5c24b5053839241468238090a0733f6c81c504f9f5a187436b843d09314116141828520893f6e14182851fb541360388094a0970a0c142846f08ea07d40438ae8a093090c74dc4771d35411e2f2861ca08b01f40f6504382ae03ea820c2db08a6015415f4f119e22073281fc285041d40f61bf8f76a0771b7c30f503984862b6a81bc4db0a0940d62748f80a06709f429986c4a063191432d4fcd8b6e06cc7e644f38cca1b4a1a8c41d059e0d441c944ef89e613ba2b3c5330acd40be01f81c8a05b163c1c841b9813606e40ba502b80d23cde79b81cca053014c01b80690bb60a92813c1b1023217f435b83f28d6b16ac35a4fb79f6e0a3a812c1bb07f9408e084851306f540863118614a03f084427c823682c309940b0501d89561332304c6e70c1108fe0838515047d329e0ac815b194d406e1e083cf11194066289852281cb03a407281a09edf05d47b7813303e53ea62d881b11f51405e1e482f485f704dc17d83ba9fe7018c7f9465d8496193c32e4fff9ffe199a7d1c1b71f45405609a8f74a02706ec7b7501183663d642db8637201f196c14746e38d8a1b8a308c6110179403602981daa017018c08e5009891e07ca35acfaf0d6a1592387c29f053a0eda17ec13502e504fe17e813f07751a46307869082c30494299870f02c1401e2fe86049e4b014c22a8f24a00b011404f43af824e0eba7f0c31f063a114c7f082f4a00717a433946358ba218d2800c6850b953ffe2368ffd8b9219aa7fdc59d0aed3fe62fe8ff78cbe0a3a7facfd505513f760928fdc826304c4099802c9fbb09947ee4ff3820e04727f8c13702e918462f686108dc71b8c2664fef836a0fca7f6c58f0b2e15da7f5c5bd0a8215da7f4c5ad04c63f327f3c5170b4513be27785a29fcb12cc0ff4fe38b92186a7f0c6890c253c6e2e18f1a9fbf028c2568f049fbb14cc1254fdb891207ba7ecc44905611b86370865c9faf018c05f4f4b9e9613327d4c3f31f5204727eac6230ce53f4e056831e877b15241de4fd181e604627e7c0a5063e0b6c2674fcd851a3edc05e470f8ace1836306870e9f9704b429c824a8b0318dc326858103fd3f2609b83ba9f8f12ac18e4fc5887a3f0e7d68fc19e6212727dfc2f91f7b05042a483ba9f7706a47dcc5b7051916062c0824a9f6f17bc3314fb5836e3ece2dc828d1f63198c35d83f29f4716e41464f7d8bda02fa7b4c6e7099d3d8e29f83ba9ec312ac15a831e9e9f19943764f4b9e760fca79fc5ff0cc53cee35d86ea8e3b1c7405f4f2d8d3219ba35ac6e10d693c9e00a8f709e4b17443094f1383121b22782c0bd099a1c762f886ec8e3710fc7d147198246170a153c431054d1c5e0e38f7c8e2b0114793471385223c9222cc1bf08b11c4601a8f3a87e316c41f8470b88723cb2384c4411e3d1c1621c8f048e0700dc7b4428b84f60a2a37ec2911ec51bde1488f4a8de301047b046e988fe3d3a35ec03f1e251ac622081cc839f06f40e7468f80823cfa10bc1c3042d07260de81c8851f09ec14741ff850207fa0f1c1c103c5079e0e081e683cb07040f242f7852a0bda15cc29305710afe14982be847f09fc11f41db837e076a0ecc1bf03b10bce14a82f283c307040f0421b8386086a144c27b05110a1e13d82868ccf0a4415342a385220a8a155c29105550aee14982ba857b0a4c15e42c185260b021a3c297068d0d3614b834c86930a5c1a4431d87c60c72307c6670c1d199633386648c03199c30045f18cce17c20c4c6bd0311182e35e860a8cff)) (q (ReplayFast.packedGroup 6 0x17e415350af853e3d32856c5bd204941ae45a9057878222b281dc549028209727e0c3dd079613fc1f88f8d0a453cd61388f749e3b10d419d84c305463c467fe846a9dff09040f94b3780b20762587c40906952a562f38f1c94c3156479a4a5d8a7e0ed24dfc061011926960398090927b115402981d885e701cc179486788a60b6c02a82bc85e711d4179486588aa4032431c45305b611b22abc55703991c2603984751dfe0bca31ac2732025185601d803517f1154e06c821b0aa607322abc6270c350a9e36f821b0d1e099428342698b660a34379852281ab0354153826914d1154e320861884d308a4134823116ce0db45aa426980062c6c066826909b6154a134c2690aa708c45b34269807e110413442a781aa0a9c114426984d20732270c47709bb3f040e642a7a0e20a9c542836904622a52153c36b06de08c45ef42698506188430f85f70dbe03ec82b8506842f3c4407d41d581b207520f1c44321710756271834a81ab08a400180d5166228840ea8b3f0086110c0e686210ce20a4459e82a705ba276a0eaca670086110c58c80cd039a18644ed90ad16020a444e981bf00a6170c03d830b166d0356114800301aa289450e8a0b0086110c0e686210bee03340ea80fb06d628fa0eac159147d05464e981bf05060a140ea81d30c2a170c237806b03e90356114800304d229a401f8b1b136218d45b0843d039a1864310861f0c3a18bc32085f70dae138432a80cd13a609e4121847702a2086c10b81e303ce155c2a984dd047207ec0fc80790d92218c0c481a501a918d6066803f13a606fc1418285215a2c0c121830b0f0a231c4608b4503a601ec31a8f6489c341145814151819a274c13c824308ee078c0f3821b04d609b410b849703f607e403c84dd09c216dc0a882391e2509a60218443046e0734310867104d22984155836b165109a60218443039a187436b861f0caa1864320862f0c4641c44328709048609a40f181e108121756004821a84d3090c1488a57151e11dc13481e70012085a134c9d303aa08ec11c81f903f6090c4d281bf04f211dc0f3861500f21384134849704d609b42db81a91e2509a62af8a8481ab090c32a8269035e16b414786630cb6062436280d500f214c42ea48658086110c0e6861b0b92187436b861f0caa18842fb86190c8218bc27c89d3050609e4066836b127a090c10b821b047208ec204840709a6078c0f381f900f221944df88670aae218c0798269035e0a3c32f86630bfa1bec0c4811d0a46270416e846c90c70a0c07a826710c5219e13680f310cd26fe2a6849c90cb26fc432850e937f11145ec48658a9a09b40798151137e219249ed04506d62c3a384d04514b91bce33287008453000c5538a110de62a8481d8a51045208cc56a8709154a16741418595048642d42ba893ca0772a840c8819901de05cc552906b207542a62d985230e021994147486593a60a0c13c82390312198c431886520eb16cc147506b8506411454e8243110603cc426503b954a411454e8243050623727f4c26711c91bce0018aa715423fa4141822f0462294456a80cd0082136c83586f30bee03ec0a2903b04ed41ae21f80410506141c2a68277028a175e2eb80faa0772b5426d843f00821534283906b0de53fa6117823114a20dbc56a4f1f88262eee211850e927711dc24e470986d22b0a377c1b31fd1175e2fa866f055513ae2eb86728457101c10c4003a0b61c242758aa714222ad40018ad5045a08ac5288bbb06ca295c5288aa5208a2a74567847700820a0c15586730cda17e436b80fb093a099c132893a80071c2450880030453411454e40038e122a9c2758a11000641d452882830442031c82d8ab506c613648548229159e3c7c1118aa48007416c55a836309b2108c81d8a9d0dde2b3c00182289e03170c2f9422986162b0c557807b08fe0e941a58f0105e9000e82d8ab506c61364001907f14a208a455290af0cde1b7c28390b58aba2b0a857cab506c60aaa377c42320762a7423b905b156a0d8c26c90af14a208a4552855b0a0e1bbc36b8f56a15f416c55a836309b242d437985070ab22b0a854d0b50de529e677c81d889d71c24275843f154d13ae384905b05062a9c56a84eb044208b40638ab514a20d94020843b0806274c0df822b154a284456790ad153a29e42f9830b155e01ec2e18053139929e607d815915851c263848443088242a2384c709044a29e48578a8aa173010c0e650afa0b6174c1b290aea16b19c478b4bbb818e2eea78fc36709b23c7a84dc477092d41be83786f4a0770a0c142903a8ba7010c2e94a79844a1c2482d909b14f242d41ae8a84a16f2bec38150b5808642ce0e790b1a0d6188284dc7090086073c310867120b6426c15590af86d62eb284dc6210ce20d94155470983962894384909aa15b0a0c142848920751c2630f86df0e1142ae062903e8e131c24854c22716cd1c2682d8b4b09b2088c1128b3114d20d9c38450a788ee1c12852c073074a0bd2851c499214341bc36e4aed8dae3c1c23a8aeca13f02dc81f509d80ce1b44235509b86222d8284cc0350399425e23b8475162a403c5cc4a199432403c517509585ce0ac2849c45308d5424600882b0a11f0cbc1cd508d807e2b844e3508b89d23dc2844c5591e0d421e2ac8a14a10b157c50a5083839a3f567ea8666a103) (q (ReplayFast.packedGroup 6 0x164c1f38bab06be0e941868573131e2f3a06bd0cf1721034e1a082b717920d1485e831b052210d401e80d301ae2e2c5d3835d09b20aac334810d0c2e06f4559410d88aa2baa06bcbc9086a0a4485e83db00e605344db8bbd021a0da416e870301ae19a4339866b1df219d42f485c905ea054c577845500a621940ec902908da11ac28a84ad020e147c1d6414d807a0d7485286810555043685e89ec81a70d0415b834506362f2485e840501a62e2c5de807308ea11e423d8bb913da00f421a8369055619ac2e486730bc219a42e290bd136e0f941ed83eb05ba043405b84d106760b945b88055057e11b4034851d0a3e2be4811410d86d2035c01e8435055619cc2f4815305ba19ac2e489b707b6023c0a6907720f6147428f80511e25035e16e8435009e1a42069c40906820adc1a2831b007a2f2421a83db06ba0aac33486730b8a1a4c2f4810d13662e9c4f482dd07520d2c004800701a6035c2e684af02a60c74348c0b920f50c76348831c82a700f40a980bb011d17361f383eb10ce17344ae43a985ba26cc01e843506ba0aac33585c90cd23be420283db0a6a0ea4575805310ca0764814846d20f611ac28a84ad020e147c05c80bb1e2517361728b6e8b1719fc18e44df8c021b4a086c341056e0d1418d803d179210d41ae82ab021a2b643398623007a073a086c2b706820d1418d835d007a2f2408684352165043615b8341068a0c6c1ae8bc9074a0f9c08689d105ba2582086c2b706820d1418d835d007a2f2421a82ab0cd21a4c33585c9080a0b542368bc90a3e147420489a7021a274218dd0bd17920f941f48b4916d62d3c21984d906be137c1cf858b001a0c6c555400d874a0a5485286870d121a64309800d0695162e22a8ae286370f6c4d784791792147428f847b0b161b9c23a840500760b541af84d90866278408686950b921334235410d88f20f6c23d86c90d421aec16a83a500e60f941f383eb068e0d2c003810d01ae0df42e683f3063625fa2e6c153017642fc04744df96d642f45a7835f074a0f62240c29521ae03642e64345868a2d4a1ecc3e713190eb61d683ab1e250d1615b8341179210d401e8345055619cc31181cf15810dd64f9805508a60b5c21a83e507d63c7405b907a868b0da45e94341856e0d0401d8ac686832f8c5e4808b06820c548678bc286830d041868b5886830dd485e8bb109b20d042198b9700e60a541f38363055619a430b890d217a2ec414a83e907d60d14175896e8683115457b42b79792436c1a082b716b210d401e89f905ba199c3398623039a2b1a1d3c22d16550d161a285c315ee014c4fc4375837a2b1a15bc2b700e60dd41ec83a706ba43644f0803100e602541ae85e30bce19d431090a50802073455543a7a1762d3c21a803d21b20e9a1ecc07321760e941e38b4f086a00f41d3c0950bd219cc33382dd13d90dd60458315056e01cc85d8375074a2d3c21a803d055619cc2f48095028a056c1e48b390ae226521bac08b062a111415b807321760e9c5a78435007a0aac334866f0cea1aac17a846f06ea0f642a690d2874f022c0c9819b07ce0e9c11a8175166a056c45643a787ce022c15b8193033610d401e82ab0cd219d485283750fe622b21bac2b708f20f941f3898901160c54249814502a60f3c4ca84a313160d0e2da8f4a856f42ec5c58b97169210d401e835d055619a43498375056e07541168b20856f2e5c85d8b8b06ba2e8401e8435055619a414b83e507d20fac1d384df130e25cc3fb8343068a02a45c888b516de114c15b86170b8612bc038831d0cfe120245ac3e505ca258c16e89e889bf2e5c045819303360f041e184df116a1fce11a817489bf022c0c9819b0ae205d444543758116124c18a43419792112402482b105aa0c3417382e106660cc45c890bb052a01cc5e18bab06ea2f3c4f98b77086211d4018805508a6429426f868b0cf20afc1a090dd001d137e34285e515d90dd603983e507d20f9c1f583a5131225c43f989851072262c0da80a5095616d45bb829507b60dd44dd8bcf07e610c423a86b30d1a1b1426f8fe0a1bb06f456050d987ca0f9c86c50dba176022c0c9819b151229dc0b88a7d074a0f941f3890d111a43661e68918a1af0e940ea50d584863d92869c4d1094d400e82690030df9148629090d18df61b1a85fd0bf00cd016602c845b05793c5626c8f9d1e29173634c85cca19f0f941f482e707313e367c685268b5704240d885ab1f563eba866c6810df9263e2ac898ea1971124864c0492129431e2e7866ea18b022c0c9819b07ce03bc0ab8171074a0d84456435b88460d6a4cac3e507ce22d44c783c3132912461f383eb010f021c248830086ef188c7d6431b86ee0dd418d83191e2502ae00d809e815302a405585c28ac71b842b150c387d20f9c85750c187d20f9c1f582cb059a106c00d83009f3b3e742834bc987ca0fa41cd8bc89fcb02b47f250bf8bca17727b4cf69051d3cee79d84ce9ed33da43304b2585aa02dc19d446585aa0fa41f383eb179227cc231846505ba0b6c5a98b77059a0b2c579804d0036007420d841d037e0c041ad8b9117560c34187829517862f3c51e83a508ea00c403982f50d161a240078613019e036426c8a83164a08b45e950bd87d20f9c85a50bb89d23de285ac0e106a90a9e26d80cd055219a4339866f0c82) (ReplayFast.packedGroup 6 0x58c0bd81648237047c0be811a95a7191c4c24ac186de41c255ccdeb18620b746e140978b62025a559c5151e1e26ca555c053142d189622a893d0c4a11aa11fc5b3035e08fa379c28d0de6149a4c8c94d1f6a2642551c515136d2a7e6448c6f18c92a6e63a8c9705ae31b2549cd55116a35f2541c359072529de28a81071e2518c62d881b107e502ae00880aa83b318c40ec467b8c5619ec79e423f847e40c414644c98b5e1322538c033184d299612781f294bf06bc7d94a5b85b60b7474446d18da2019a52ac023013d025e7c683f2812714542934001812e00040494a17806e019c2edc5db0ded283e86885268993145426485270dcb1bec3724a098ce20afa501c03705ba27b6029893d0756019a4f4c4db019a086a4f0cf110ccd2756066837493a3205c4108265105d22b601a88ac8903070c24049cb86ce3c522a9c4e30aa51c4e21d8712937f01c417549b78b4e3f024d9c1ad1fe5173622285cc85db10d417649af807a0aaa4d3c43b1e0d0fc61ee83f089bf110c26f4615808618524d1c1bb1fe1263e1488f668e070a4438146bd837a1af24c6cd8f1a2a0dbc6c142bf886a0afa2e9c44306d6174a4c3c29500e626fc2e149858a2a08f21dcc137077125be0ca818d02e10d4600e811106a1258602d81a0916b0da41b78d74916711540ec48ad9e6e0192454c1af023120360d481b3035e20322f7c4ab014a198c33085ef0cfe1b9c7e780be896f12dc21647f7814a12ac18f47f380fa07ca1cfc5910b3215ca1bac4db04310bb616b8fa6829b3dfc0a690bb05da28f45d58057178643141818b9085db0c3c0a6c39f05663dfc3f982ed01a642f41748bab178605341ba42ed8fe63dfc1cf82b305d20bb47bf8375073d1fce7bf8b52842f00fc10b46e9a0d622ba34ac3a5161e42921f5c1bd0d7a3d4c37442ed85da42ec34a83eb169e0d845ac43eba1760f941f4836507362eaa176c7f3007e1a541cf83d907d20f9c1f587f716d60d9c5a783551ef2031c01184d308460c045a482ed13c11fde3f9803f0d2a03bc1cf83d907d20f9c1f5836f1f0a0d547bc80c70046134c2118301174e2824176c437037a0a4c02a81cd0c3217142e1861705da219a3f9c6950fe62aac1b78ad88fe71fcc85d8ab88fe71a541b28aaa8d2b433c34a46d38cf6188234ac69521762f0c1b68bd28d2b2f0c1b08baa8d2342ec1b090cf17550e7e54d839f01a61a4485e8aee8d230a5c1cf8057142e1a441878ae28d230e7c34889d5006a42da348c0d3217a2bbc573869115fa0d8c5798ae305c63e3a348c0d3217a2bbc02b8a17008a1a44571835d15ed1a46573844905620b8c579439f87d20fac579839f0d222bbc1b3836506c22bf45bd8ae305c6112484882cc8d230fa41f390bb06aa3de457e801d083a0db47a88b7a873f2bcc57389d5006a10dc0e686210ce20f941f4869105aa0e7a348c3e507d20aa457182e3073d17a657481cc8b9b15c425344af807e073223cc3670a09113632081c30c2e086c2378efe81f3010415486690c82033410c823f01f10f6622a8f7f15e50eae77c85d886f301f40f8414d86ba2d4a069c057141e034c1888a9281a7015c50783ab1792015c507814d01a60f620a6ca55037a11e42268a9706f22f240a68437052a184c33884af14da137e0218666895f015c1878a0e889b295402b8a0f17920f64226843700863f540e7447b8086420a226c0d3089a1124536447988ea11dc53b849114bd113616a80d314da103602382b087b30c3c53643ab860e29da1bcc3e907ce136426d8a7d215e299218dc1c108622b920eacba1074a2ee202bc057060a0752175c15b012907560ea82eb14a9075618d82eb00ae12445e48a9f158e07541818aaa83ab11dc0388431052200f41bc8ad9217a2ae41ae8f670cd219cc33686930bd21b5c1168095093a2a8c1e481d487530f241e7898886f73ff47b5437985220da48538f211ecd0c6e56982eb80ae2f2418d82eb086e0de401d81cd0c4219c4333830316c90de616a90c1170a0b6c501434580a61c42175c2eb00762f2421b8345028a0de21a2c2eb00762f2421b834506f32a54826434580ae0bac5e48477007610dc1f283eb06f2126424e84c3068a0c0c5ac81cd0c42179c3389017164a199a1bcc03b086e42821a2c3e507ce0f2480d891885d7015c248831b1792297c248830316262c5c01d8437160e0bac310867105560d7485e8b0a8683081c10742eb80760baa18dc30500ad0bae21881cc857f0b7437b42b788aa11aa0edc48903e5054e0db85b9051e3d047cd40d785ae0aa2069c2dd1395015e0458bc90326066c1ed82b701a62a2453b89a302e22a5c14a80730866035c536803d06d20aac33486730cd63be433a85e10bd217240a6805705ea103423c847b14b6272c02982dd02a6170c7b5806903b6042c28e851f09be046202bc14d06d210cc01e82ab0cde1b7c33485c5052a268c1f483db07ce0e941d58a7d053e3d3453281c309b640dc28e851f0c2e11e417586c90d420afc1bc837b05ae015c15e42bf87ca0fa41f5897d078622a20a6c45514b5035e54b8bc901ae2a0a086c3d913260f0c45940d78866035c53e84d906be0b9c0a68a7108a604320a6c3e907d60b2c226810d801a0c3423a8a9281af0fa41f38f7906aa105400a909481a70d0415b80d301ae42f48678bd30b36)))) (q (q (ReplayFast.packedGroup 6 0x101431781e4931310dc57a8fe310c51b8653c81cc8c233fbc7a08eb6875f0f1c1d745fb814618422a4c5fb0231121e2a184870775139e2b286e118dd0bfe2a1842d05fe0eea1dcc4e709d20ee20a0c1410a92096a243c29d088a121a1dec1410779151e1ef83dd1311150e2a18547085943be220835f0aba3cf2876c049056143ae1f183df12e12dee0098b7aa1d30f8c1ee8972a1cf0da45e050e5a17e438e0ab868721c31aac1ea4487890e10b286fc677207111fe01e90bf0d02199a17bc3e307be01ec23f82f6a143430485090d0a1bb007408050dba07a2eda85fc3e307be42fa86cc36921a30f7c1ee90d0868f0f7c1f084d9068d434e00e8f709e5b0f7c1f0836309b23cb437e50d18ab20f4a796cf2d068d43061f183df08ea0bba81cc3e307c240e285fc07305e142de7968348a167055c1ea434987be0f840678348a15f0bc4850c6750d4d387614c82ad1c3942562e29040a123015415d41298c5e01e40f381290b8538b61ae907085eb11d417a4ad3819603240668ad2985309d42bc4aeb9c5a38cc16d8c389397055c4e5452998522bac2944c29985e309c16b8c28a013094480444ed89e213b42d14dbb86be36ea6ebc3631bad420e1b4836f1a413bd62d385331fba3bd42b244e589ce13942d145618a620f142b0507781fa03fc05746398b7218e2835c5850a4d3ede14781830cbe17f48054aef83662bba372c6e51dfd2bbe7db80be82130424577500b835a402a79fcf3f1d6d3fbe2da8fee899f1614267505581fe02740bb4113882210540898af906b20074167505388be168a223c44705613b761ae83691db940c67b68206a04706cc7d5452588ce149477f501b88220ac280ac1b30b6e17bc1464ffd9d9a3bb41d28edc9dff16bc77f4ff58df617aa7f9ce5d1ce20b7462946a19d420d8474a42b58d4219fc15a4bbb888a2eec2534fa19f423a9a00fc421003d3f362558faa8f2302947e6478d8f1a1e440164fb98822106c2534aed8b5e2bb2744c5b30c7306dc744417b8c7218dc327865b049605ec7dc4fd58cfe18fa0a6c14d17913f4e0de805315332a640e44f6785363f525e9c4431ecd20660d688188a2f16bc5e944b389663f4a1a8c51706a13fc629f8fc885f7151c17d4fe184e640524c3c031130d0eb61ef83ac863b0f8c18e4fd588ba10b272fce5f1d6236b27e8c94b11320f0c4a44fcf823a3cfc1434fc187a63ece354866c9f433b741b28d7c8a1310fc020836f1f4214227d8c1a91091132e2658eb69093212475b4f4f8812140a46fc8df11dd132e7a784ca9f5721247dc4f9b86d20aaa5fdcbfb05ae300a7c9cf9318593ae616e82d91d7121267a788489107090c4414e839d0623c246ec8eb1116098446e45538486154a642c36906ba32127c9cc33184e2fd460486f118453e3e6eb8d2106ce37a27c6c1e30886010c7fa4f85887e37b26c2c05300aa36127bcc4371ddd3d9e21d84351bd53d4621b843d08863a927a6cf4d1822305c1b18c209e9b3d341b7836519093d36636836718c53d2e26d85069e7b13642834f3b80a622b279cc43d0862377a709c05500a6384a38dc04106de1c6a79bc4d90a0503ae27a80ea9e3b01c48294f19807e304278ac43d03993c46158831495f700dc57d82be9e1b1434225489b9e1a239a35ac6b511353c3e079884e9e1b221c13088d8978706bc75b489b9786226a741ce8311212bb657684671e753bfe23384ce9aa735a41b18d529557110c55544f78b32167c27b4eb78b6e0a3a758c44308f533be16c8cee9d133ec40bc48df91be223a265c5b709953a0e13088e091bf098446f48498b6e133235acbc3035e06a4424458789fe0f2c35a423d8b0e08f25bbcb771fb9387670e842c903306bc0d288189ceb0e6c17440eb81d60d62379c5150de5322623a86d498eb0b5c8494939820e24e2637c5b305193156070810097a716c42d989548de716cc3794bc3836e2f0a5e7c0cd0b852f0e0d581b1108d2ee673a8e5f05ba31525d3c45d059524d608481071269226e43581a511352e8621d8a1697173a8c77682d71d690df62338c8f063f3ac416c8ea080b7016c16742b58a260ad418f837c8917122c0f84b8585ba2ffa5bdc02302012c96083892e8bf72c942fd4b779dea159a5b8c01b059d1496372852496df169c0d280f3130b13fc590464b834a3f420c0c57d0302192a27bc50b09ed192e0798f928bff261432586450d7617fc37c83f102320db42914b658f221e342164b378cfe198a00fc01f059d2c9609386028983107421184c09643041c28a8b0a95a72b4c302460d87a2183225dc0351e722bd225bc4bb096d2c5e4488267124d0e3e2d384ff0a450e2e022810082270e3c1c58113059d2c3e0e3829f09ea10b23d5c7a70f5610b23d1c7a10f4610b22bec1b101e63eac7c545299b960b646e045258a5215f42924af987222be41c5460d8aca18340af423d8c8e08f2585cf0d0a452bf62d883f28993119c264467b8cf6116a57cc11106b12bce083898482770eec1da813b1ee12bbe289837c95db16d41f9431f83060c7a54fce83153d2bae16e82db1b6d2ba602182aa9267119c4994ae7a00e0462572cef908b529e653c86188cb319643754ae3992a3a9416c8eb695b3415430e445b88b62cda27ec4fd0c2d05f601d8a95202d059601d8a950001058e78c82f4823f) (ReplayFast.packedGroup 6 0x2cc608387c2965714543e14b238a2a1da20bcc1790f15190e2718642963716b45774b1384f61e2a586c801077a1f3a581c32f0fb52b1e0cd85a293bb0a6414f8ac713ba0d841b58e90958f0a6414e829f1aa2357c6b38d6f074a0d74563464381b2090c10d86431ec90a8e86382a2869b0f841ef834c95fb06f401d80731e352bde0de843d08ea40840e64ac7853a0a7c3fa89bd0e1e23041da87fd031616341fe87f8957b00d421e90a28f570a6414d8a9f0f5600ac010802700321e322d5c3c10b55176e2ed80688f570a6c14c82e889d71bdc275845a884b3e6474f8d7306ca3b4a20fc4250852105c20f87aa954f06d405e4a898eb20ef43a84a7f853a0a7c3e383bd0fb90fbe2d883ee8e531d0439c84ab0e521cd4372c4670b5e1b940494a79835a29da4dec29d053e29721a1c4ab06851fe64de83d1079e1fe24dec77307961dda3b7c773137a1dba534ce711cf20d747314a43897e0a6c14e80b3064528e60ca818d02e5289614d829f13f20b5c75683651ab527e676a83651ae927be7688e9906c63b8a4eec299053e3b4474c83651add1e8e2148417084a107c3d149bd8e8e0a64391806311c626c46338365183526c61b0835d1821238e14c829f182e31fc1b58c62918304dc387488185320a6c7508c67102b0b6c74247b185360a7425484ab06461f923cac29b053a028c05287948af702cc2bd4401887e10023cac7e50af61ec2278c4f106a5161e13185868eff09945bb474b810a0c02242c483090a168a31ac6351a3d1bd627483588beb3d445e98dc3086237022eac0410ccd14d621a845513c10dee21d82a286eb090c2ea81e6863b06d457e431385ba0dec15f42eb89da0d620ebcefd05e905261308fba825304a4591905b17522efc0a48b3b03ae29fc1168abd17a243bc220905f0de9075e55e81291646416c5d48bbf06c2052459d8159019e00fc07d85f50c3e40ba0a4c12904462c8a094c129157904be03982ea8253075c59d8283050a04a45868fdb1e6241145e58b8d147200ec8428bbe8253075c59d89d3037e26f41418279050a090c3c288d71182231c0fc81fb047208ec0e989ef109a2f144718035035e073c2d98619051e197c331865b0bfa0624362811900f204a40a480cb0a6a04ba0ebc22f06ea03440eb8bcb06260a5418e4313862628e455e81d717963f6c586807114fe033401f89d31fa627ba18ec3091719075e1898a39157a29fc01f89d305060a147d6843d0c320c745868f3103de07b45c6846f00d60a540eb8814863b2af41898a3913de3eb430c862f1d36091c4e98f5503f607e40388a7f019a00fc13c8fd305260a543bf87890e962dcc5c68239035e0c8418e879486270dd40688a7f157a08c45e886bd0c3e1b7c18984db0e162efa189c31317950dd64408b3b13620dd415089bf846603524d8cbbf157a0dd402184430b3a06640e68e2d0ba618845d48a7f0bce40d44df83bb201e2c321bac37517a123961b489ae917f10ec85c488186ea20561188bd082bb05748244375902a0da45df41d78c8206fc26d80cd0c2e170c0eb8374902b41c455e47a987d23f9a373c4ef0441149e1ae8443135d133e2d7865f0cc21bec37384cf0a4d183e13f81070c1d18d66ee836d1bc509ce2a085bd0c6a09cc3bdc3110aed19761308fbb024a1972303c1371fe23d0c185817488f713e42ba411b82360e9e0d78ff8843310dc0e54215886a3e12109c03b039a411c046417b838a081a0aec62f0c323eb2068c3a7154e26c44e98279050a205458d8213117e23240bd8a2501aa41140778b030486091c0fc8b31046a05b45b388810882136c0d481cb02ba186430386410c06034410c417b954e00ec0e4907d0426232414288bf102a2c6c1d38aa70506186430e86750dae08540668a6908f62c0c7b68fdb03de2d145b0846f087a0bcc7e182f509323f94131853102f511ee40a8b1b074e090c1178b30842b2a9c01d907d04261dfc23d4213902a2c6c1d38aa71362274c13c828504260854598822f046229a406a8b67007e41f435e861911ca277414a877b168a403c5818247049207ec0fc874b0f5206bc2d98a7693bb2a9c23dc47b13a523964e981bf050a1e2446181d30b8508561d3821504262a9c141828504862c0c7b68fdb208a07bc5a28b61144a11bc14a843d1f5a00ec7e186190c46098c0a888c2902b20541128a68902b0a0c82c8b4b052e2a9c001803b20fa274c067847b9fa627721d3caa713a606fc1418285074e11ec53480d5007e41f4460878503a6072430c85c3019a033c58d9059169511ee141859d0b2a08bc598823316ce2d542ba855d11c90e9e14188c686ab00e40aa8094869706bc0d988148383070403885c2818f2b1c063834b061e2d621a5c47b13f1031e4fc8a43007606f41f483e715120e9c5f1844106962e5c2488b1300e2073430c86210ce20c0c5ac829114f20aa42e18363018e0d545d8434b874e2f8c2208a4300e60a54544803b037a073430c85c30696015a1d3c3a71513014c57b43a794862cac5cb8491162601c485d8bb1052e31bc1a580d9074e2a22595ca43052a01cc637834b165531be01d81bd0ba2188457a8bc89657015c521447b888611ec53cc2dd179110061b189af1f3e3cf21a5c0cf019a2cac8618bb083cb13641a541d994f210041ff81d903c929e60e686e10c32)) (q (ReplayFast.packedGroup 6 0x1e1c0d985b70301139e197842b0832109c2108b64853305ec39b873f0e661c7c39781af09560a64233874289931e1c23dc76304c21e0a214c1b31d6d107e2558fb0882f06cc7e6417b816612fc0bd43f18b662bba1e1c515020e17f432386fb02322bcc29183bd81de407a1bcc25b04ae123c1bc43199e5e199a14fc0370e250a761e383d1079a267214dc80d050d0a662db8f6884e709cc62682db1cc509ce16c82d718b106062f78eb682f306bc79f88a8823f10fc15441019362306a015c5990ae9008616e8e3480330a7c14e811f077a060413984170362107c2d883dd00420c640158299003205e4080877316461dd421483f10d6e1bec2918f9907421da408383330e4505e63cc811f06323f84108829f053a0ef413984170362107c14d81790f7a198c1df86bb07e105e60bc8416853706c42d88515020e17fa08fc18104e6105c0d8841f0b62008418c811f05360a7c3e5876b078626f43e683bf07e21adc2fe86fb023203bc4ee839b04ea28e43da83930a2a163c2cb847a8303107c20b85b104e6047c0c087cb0afa0f0e139811f020e1ed20c0c3190a820a7c14e83bd083e105c2d8827300420a6c3c583c3030215f408187ab0736097c1c9858f09910f0e20b87f50786054a264c41f082e16c4139802106320a6c14f8f8b0d6e1bec2be81030f560e6c1c9851108f711ec291402787be009a20bc0210f4509ce1398333082d10a621483bf079a1dd2214c777078e200220bc0210eb61c840da82730f161844198875e871f00dc2ed437d8b62148a139cb5500430c6408f802b003200843ab8751151209cc0808747065e0f1c3a98a251101008619b832f0041009e0798548804300ac010802700321e3419a8019071e0c644de841f00561eec20b8273020210a4079837d10061d041e3806318350df614c829b08ce0df41ae8d54882f047c20f87d1082e1cb21c7c319023e107c19b8335065e0e3c13987cb0f8e1f443968751082f018c3aa438f80320cdc19783350536047c20f802b0532040421484170eae2a243af838f0ea510a6015801902021dba20bc11f082e1eec3ed441785320a6c14f88e301e635646a78d6905b20f1c53f438f878e0df218cc38f0632201c20f83350ec20cdc40587c30e8a16bc197879f0fc50c663cc811f0a5a0f4436083190a660cd42908565023e107c40184ab0f7a13243064319883e15941f185a70a6210a420b850f0f3213fc29983c517ba14842b087070c16139c18c86c50a2a0cbc35f45338a421e6420f84ff0b4e0e3c2b283e30852105c287811f05360a7414f87cf16261efc1de8801078a158475a870716760c642994521871e1e6408f829d053e14b41e28b0d0a5a1e641e2855107a2107c27f85a70aca0f8c21484170a1e047c19a832f14fe1b0452188030956119c5f485208d830a7414f83bd11821daa35fc41f053a0a7c19a8b451ff918361978a7e8c170a6c75a452d8f32107c27f8429082e143c14c829b1d462e2c7588de887df14bc29686c0871f107c3cc87af07960fbc35b86fb071e1e022b2c60b0aca1eac19283a08c1715943cc841f0fde1fa41e583ef0d6e1bec3dc838f8a2a0e3a2b2c5650f3210a420b850f023e107c14e829f066a0c9c3f687ef0f92119c27f83bd1ffa1f9a2b2c32f064e1f62299c299053a0a7c7468ebb06c63b22273c29d1d910ad628a8522851b165c2ba411f8aca0cd419b811f0eae1eec581411f8aca047c19b88c1083e0ad43c5853304c60a340d981af0e410a3627f85a7051a139c32f83c50df6290c1c74587865e0e7208fc11f0ec915963d18799083e0ad43c58533036e161a15ac7290f5d047e20f8729023e159440381ab0b6209f43fe82b51f5e1afc33281ab0b621e2c130828c8acb107c394811f0c1a15942d7860a8c1b0a7414f852b0a720ed440245658e52047c2b283270fdd1596394811f0aca182e19a880a8acb1ca408f8565066e1d122b2c3e3083e1ca408f8b2b04fa12ac09281a7014a3c4c5988760856b2cac14d829d053e0f1c1e68805100e1c3c1da8327066a06542cb852b0fde202c1c983e3095616bc3ff832f0d920ad43f1411f828a09f420f829b053a0a7c29985a7023e1fe41e483d1066e0cd43fa87590e761fec38783b5064e06540cb85970fca1e543d8839307c61b243f8832f0cfe3d843ed411f8f32099420f85a70a66049421484170e52143c27f8ef50aca1c343058299053e3b6475183650c1a047c0d3803d1e3a37a2394c9bd0ece0cdc3b3827d0e7a14e439c8335065e04b41ef841f0e9a1cd439487bb883e1cec3fd87bb0f6f16bc3cfc46715651cd63f087350f6e16bc25580a514f11ca618b827d0e5202940d680630eaa1f04083900713651d5614c829b053e119c1be8c6906ba32023a6c3df083e1d7c3a687530b5e12ac2338f0a8e731d9c19b8327083e1ce419783350eaa1f643f685af08ce2acc3dc47599696107a39ec41f0f3e200c2d78767066e0cbc39e87dd08ce1ef455987588f3f0cd43b3c79f0f461d9c3cc4b5587421eaa3b3c3bf0ecd2d2e28a87ba948714543de477198ce31c416b8c8e8ecf054c3c547238d6e191c359872316262d2c30180a501461dc4521876696970484096876b1e6a08445798768968b1edc23387c096770a7414f86c5206614c4586474d8a2a1d323dfc5150f7d2a2614e829f1511) (q (ReplayFast.packedGroup 6 0x30e06f802c8183030c06081a081db065c0ce80ec89db412c0e4448d86063b3a207c43d088235fa1d9c03b152a00ec4d2416388ea058a180c48d060102be1d980ae87e3157c24d43a587e20eea0cdc0cf02ae00e40cd85f301f5053621c8475052a0e9426c86c3081e1a1434c814c827304f409c802c89cb40ec07544c98b7a0ff225cc44315d100960128206892310cc38840d788660dbc06b448785ba3e32242c43f1f4d11961b7868f1ebe047a20cc41908ca35b41b48d4e88cb0d741af8d568833354c6bc405d887a072a02bc05700b90fa602b841887cf015c24242eb80ae0baa1f2c0570dcd0f6e02b84ec87b3015c27243c180ae13ba072c05701c90ea602b871486b7015c316433f80ae168a0d0c05703410c2e02b805d059d0c26065814701f5084e0aa8212846b3eb401d9050845b186c2e4909283cb10fc69a40c7852a322202bc057018d075601181f2833719d4349869483270d6c180414d85ea00240f2410d88823d2a069c50708123d5a03cc43500820aaa02bcf7f021a07540a681bf17920f64069805709f20f6c2328b53137627cc1488703086a014c01b90290cd219ac83d8ef90b9206b4432893d08d6041c28a80a30b5e2c2c2918ad30dfe1be42e181890c6e01e47ac410d80ae064c1f2810c81a7433c0cd80d306060c3c0ea90bb17562e448628a3c8337075419f859b0b2608d4186857680af066c116836100ae3dfc1878a3c833708b41ae83610b360cfc2c9819b0aee075411a8a6c845b166c19f8593033615dc0ea90bb045a2d3c1b5823514f908b60ea90bb045a0c3c02b8a36845b1a440ea419b83aa42ec0cd8f7f1755066e186836106ba066c19f81d50ae2064c1f38b3516920e941168311145108b60ad888c83370cfc0ea85710326166c0cd849106160c2412e8b07166a29b4514822d02b6220c58e41d58b26166c19f81d50ae50cfe0c983a9067e26521d4c3e507ce0a741d483bf078a22ea1d4c3e707ca0a7445c83cb116d07560ea83e9075242f41e0836d01a50f0654b836b07810fa61af835d07830c345b543a9977a0da41868b4e83ab166c2c98193067e26542ba83e503aa243a19fc19307ca0f9c19f9057115d0cfe1f283e70751075612f819307ca0f9c7da8fd08327064c1f281d5067e0f041e2827512450f06264833f83aa0f9c1df88ed090e064a0eac3e7121a075448a8275032507561f283c1121d064e1f384b90326075448a83c1121907561e583bf1239064e0c983e507d20f9c48b8919067e243a0c9c4b90326066c0b990bd02ea0f9459c84c9060e0c440ea855f124513261f283e7123112e60c9819b02ea166c2c9877a896f0d64274853b0ae9128e21f83690ab2431c37e447b8a7e15ca22ec17b08ba130c290445d88ba11ea243c25f1f6911ee3d0801704be3ed43c3445d866a1e9202ec05d12c110b60988170823b060c08e42bda0f20af2213c1bd1531108638e8efe8833117482940198032121a17fc01905fd0fc600c854282630064098434b803241da14cc019096d085600c84b88373006438b41b780323d120d5c0191ded00b600c802c826b0064216412d835e3f3a057c199158d02b60d9828e813f10fc472409b88860852014c1b70695009600c81f702f602ba00fc27f14ed005e0d581c7038a04d47c88783013e04b40dc81370f3a14e419b87a10b6a0f7404d8ef302f612b4140842b00521064012842708420cac1998793003e0c045b280ad002e124c26686e30dd6144433f8f6115061e6a00bc419002e3c420d5c7a5041a04b60d587250f0e0a641ef812d036605ec05182810e921e9c2d9828f0cc60624083877c853314b409a85bb09463d0c3ce41ab838e071409a8f910fa6071c0e281351f221d3c0e381c5026a3e440d585b30f8906ae0e381c5026a3e443d981c7038a04d47c8872b035a1f140c0828e829318c41e186b6813f1d8c0a48725066e027a0a4c1ab0f0e052409383df02f6069c05182810532180c32d828685331df40838748835706ac04f81350f3a13440e9c5bd1e8506ae0bd80b70a4105260a482610f0d05260e381c5026a3e4423d87c4813f027c0e381c5026a3e44264409f8f421d8c0d581c7038a04d47c88783024a052404f81c7038a04d47c887831b2636043be817b03f207ec1ee82810a65027e3d087630356071c0e281351f221e0c0928149013e074c14c8dfe83a702dc1ee81c7038a04d47c8878302f60a040fd81f90efa074c3c385b91f4609243318189020e30fc71d84371159027e3d087630356071c0e281351f221e0c092814902f6077c0128017013e14b426183f10a92333c251904f1c7915260bd81fb0e4a028c1ee82810efa14ce12485b90f0d0fc62618017004a027c09a8cc30946413c70041498f420fc40bd8533041a1e1c3b187a50292196c31b8fe506561e4a299c1c7038a04d47c8817b0f0e1d8c392847b024a028c7d185810cb514b60bd852183ee083a1f8c1c7038a04d47c8878283030f0c32f41358f5a04d43c385ad0512197c3be87490f4e06bc1e141358f0e071c0e2818104ce095c09a8762830306043c3417b82f61e843bc820907e21e1c39284e7836e18421f8c77904161e92124c249047208ec7894299879a1e5a0c0c2630f0505ee3bc82090ef2082c197829902f6139c0c087eb0faa1d74052806307e220220c0c17b0f26) (ReplayFast.packedGroup 6 0x215a3e1c2030f691f0609881748f7f1d5410747bd89160cfa3ddc885111e224427388168f73232431c88ce8ee7243c3b98854816702cc107479b9222241447584ab0f351ece3d988268f6b075419f47b3920a23ac48888dd082d0816102820e8f0f1e1c47984e712411a467788ef30d2205d23c3c99f0c72255a3b5c76b1eb904ce7a48206811304cc04443cf8f0e0f3c2fd47b19ade3b8c1b38ed0874b42d409b83a488b7072c30c86211df2179c22d8dfd1c0a331401d812e8f5f33947018db71d0e00ec3c547ad9d621de41b487a98f52373a3bccdc90cf6362204dc779013637142198dc08f572b0c0ab8a50815f0e0c1c080ae8f5319ec6c747a789b61e9683281ca8d3f3a3476282d71d51158e16b8c42836332341b18c7c82df0d2c0b7414983620522266c5630bb504662d784cc821317f434f8119021224e20f0c24303c11e8e01b804118110e967bb90b5083a0e923d0c37f06ad05be0cb818f02dd1e7e4b888391292105c4c54481806237f47158e391cb639740298480879f0f3c1e4899b12a625fc20b88428b1f06d41a1402b8b2200aa146c58f05191e7628a90a88f3720344244799811206aa3cbce8b0cf6383a3cac44120ca07323c9c23709ca10923c6c071016e084a2a9cdf51bfa381c2a98df08f17115437047879162226440d8417114d13c629f84f08f070554684477d899e2f0a3bcc09b088210dc75345fb92a226644bc84171081158e2cc856284b31de42fd877c84af096412b858d03160ff23c0cc571cc20b7473c477b9dba1dea321ce3f1c623a4c3218e8c8e771cec4f7477d9b7637123bdce9506be3a9a2a4c5491cc51de66f48dd71b7d1dde7768ea106c63b523bacdaf1d6239823b5cc8518c60d7c636473b8e760da43b5473b8e763a7a1dbc137076d0f1645d83c5116d1dce813863916491dbe11284e5083117ee1b4835d1bb50a0614085fa801300241aa476b86be3a42272c4e520b11d6e6d78d1702ae32ca38fc0eb0e3e0d62247c75b09310f967d08f951ad60d8c6aa425595363ae474582db1d4d0756247825503aa0f923b4c01514a91d9e47a863912451d961bf8ba68ec7276c502855b13fd1d8683186d88ebf30641b78c8c8ebb208c31c882a8eb73c843334027820e009a3acc19700bd0f6e1ed8352892f10ec24b82a88af710f453040b3897e15ec0599030815f02bc0d047578b2200923aac4bf0166081a1c5c3290595037600890dc81b70e2c5bd80dd01b60304802475396f607ca3a8d01d1e121fda245c20309151d3e65781551a290f2e75b828f0a2e267a1dfc29d07960efa39fcf530e7d129e31c88f08847108c25345e9886e11542f4474d873e15423a4c4411ddd1d1e48a88eb04ce222a3a2cded0ab2379239fc73f0399039e0208fa481c7038c07347338abe37a22f7ce651cce15647304563858606da20cc5ef08320db42b143018a7e0c0418a40af815e0392260ca930e8a1cca1ecc4c107b11cfe021873e8e8b2a4c45a836b1dd91b1636288e68e87063c19147419a0205546b74725891e402439281f28e7f00ec01f8ca08e1f1c3c427414182823cc239ec55b1e6505060a080868e770d74769448180e2120239cc43702c91cde75883691bc5180e2ff8eb12106180c69344a7882a129a39ace991d623772399cea706da3a82397c5a71309035e02080d688cb0104232430980720c22396c43d12750ad62d982b48a8b00f4801421f8a8a087a013c1a5004d1cae14a8afc8e5309fc569471d8e3a23ca2ffce991d3e0db46a8456386c217fc74b44979e42125a073c0e70341087e10f8258851716b42b1828a8e4b095411b45ef9f1217bc7cb84188e4706ac1bf805e81cb039417545db8bb60cfa37fc6ff109d1c8647e863911cd1c7e27482368dcf1b9c427471d9126099c494471784c23fa238ac63912411c3e31c88568e0f16642bb46ff90ba098c42646fd81fa03fc01646f98b6616b449446e790ba099c42246c59206099c44346c38b660a2209cc13102711b0656c81cc8d7f0a5457b419b86c2066a35dc4450a1d16ae4a3894b10aa25442d589488d2b0f6428742c38a320b0a09ec089026204f413b42a381360a8a1dfc3bf117104e609c82768a43104420e850e883732641b18c8284a3015c29081a0849f094420d828307d2106c127830a8d23017c098441b83de07b420d8b708d1f0124223463781062992316c36d18cd0946247825103dd18363068bfb05ba33ba308cc8b1d3a0b74772460d99ca33ac16d8bf88c17180c6df836d1b89180e1b5836f1bd117fe1b584188bdf10641b78f888bb71ea428c81348b7736dc33d8d8285870b0c23043ab85ba0b6c7408e8b06be3a12034c3ab00d116e60d8881087130e741fb8389034116d60728f708b47168c6aa8c1d05b235722d1c5a305ba0b5c60945a398220b6c6a5459b83e6108c11045979856377c16e8dbc8b27122409a456f83ee05ec14281f3035615ba2c0c24f0106076a2b7c24f034115ae2b5856f067d14b666f852d19ad15f67ce80fa8acb2b8c52d8c6b05ae31ca010caeb0aca008461d456585ae0b6461e453384e614cc72c45619a062e14673455188c206da1bcc07d06f207b22a4c3691cfd150e0cb818f02e514ce73482dd189d14b616e8bf68a47188c57a4521870e0b32288c43513c113be6d882dd1849037e02984552139))))) (q (q (q (ReplayFast.packedGroup 6 0x1fc041830b04a5017e107849307fa062c0c6818f00be1664101879304ba1eca02fc2370096083c2498341078208740ea81b90aea0eec02f82eb05661094084404d86221344026822f011203f62b6870f0f721c8425387b70eb90136026822f09261344044868f051a0eac193822f044a095c10782d301fa03fc3ab902485a7094c20f82b317720b4c37381ad13a10eae264802b031e0d02146c22f009a1344244828d0b7a42b42da42d3883e2ee47418f8304c2119c2d784ab09961d44411428d891208bc044868f09263ee4193828d04a60374167428d83763dba129ca9f083d013618680b3074201341d584d10f7e08bc1fa85750a7608947c8828d0056153418680b30926117418284a5036e083c2308207207a0d2c20f879b04a60fcc2c28f82809b0eac1fb84d1061a02cc2498fb908460c9c112822f041e07dc2e082b305a640f4026809b02121dac1f98259006a0734310878b0ce20afc2a9410991d61be408445c188ba14b407f86908a5b107c29982550f3614fc38e86e70a5a13fc2dcc7b711a90eae1fa83f7045e12247b783ab0b6b15d42a08752875708bc1fb84891ede0fd4268830d0166124c7dc832700fe16ac1078203075516ae06e82d287570e74057841f0f361dac1d583f28b373db418a459389663f547f2458f9222119c489458588ce3a0a269c4d3194e1d02269cd4319b6055c73940978b0a025a1e5ceb118490b4e167839505a50876011821d03b50b7e2338eff0cb20b7a104c20902930cdc10687b90ada145c3878149079606bc47743cb8ada145c0a483c311de197c1e5420984120cdc12f833302de1ee42698721095a1b942b6c71511e508fe48088cb11ce08fc428452d962e23c21c1c3830b69102e83488f48807102c201849c8a3715cc7c3874c821f24d4438810f10c1134e1068859123e297c47844cf8da211b220fc88711fe239c20f88f680230b3416580112035120603982f488bf1124876441792d63ed44a04401a1960c52130c8e91112098446d42538f0214b47f9825318ba100462642539fe6094c16e84011cfd094e733835f0901038e48f84671241020e04180e304a6166a1e7c5951ff50f3644d8f750d890ede31c8884876310fc86341938ab61592042c0e9010a0ec40c942c5854637ac21c8dec854710dc21984311bdd0a7623384ce836b073478a8748834700a40da41538052054c0d6883282a700a40da886a827723240a988ce826732341b48c86816704cc059850b0ad215b422284d1041e0cbc22e8215050a128419f81350bb6117c73a40b3865e1344044822f02660c4464d827104be124c16a80b3064a180c09d40b3841e07dc04d8089045e097c24982d507360b941b980b302761eb415185bb0f2e07341b686191a962b94694413b853a00a40da894a8267134421186bb09a20c94188832f09260b5422e808904be08bc025813302760ba416281390346180c14e41a3834605c435a413b82660dcc2688089045e097c182832506220cbc24982d508ba0b9410781f7054604ec26981a3053a1eb43cb836d1a9619ec694429d93220f347da83b7082e20ea09dc25f04ee3ef414e83ce82671344044822f04be0c1419784230266166409d8353083213b2099c4d11f72108c28d832f064a17045dd839b011204a4117833f05d204cc107456f835e06cc40941b5836a16e2099c2d30266006c392453f904e205c40f882f105a2dbc40744ed91d63ed448744d3809625bc0b8875908591336406884688b70f741f083e312f90fce3bd8776853b0a741a140ed840e03b4012419b9ce639bc66d8e6b0336350a1e2c07100e638da13ec4d306a5071e22090988187071c06141c5838a164a09ec01b0279092613e824887130e241d043bf80221c8a0f8c56f03e10af614982bc829b0d7c0a64019888a00621a1c6e9077e0f12151c7871d621de2084c911104e1d444824089865e0c34182832501120b5424982e90566042435a8e5f05463e0c46f85170c720d0a151cfbd0f761e6c15187348213022418682e9041e0c441978305064a0b54249814520aa05dc07e80ef044a04240158fe1004a076c03584cd08b50d0e1f986b70d661a341a183c3102221b43fb8868868724c41a1892c899b1cd439b8ce7099a36f222dc4ed0a2e1dca1dbc63912e504260bb80ef0566117408482c50f82068c397410981de11741d2873b076e13b42d585170c7200a414788750212197a09fcfbd0a7e04fc0ed43a5874a10547bb43cd928625341a1894a81130cbc044419d832a06743cc4089862202221b3cca91a1a0d9c67d42a3879a0f1c48c408985ce0c14172839b06e6022416a845d041e07dc14282a3046e03bc2c784a1094a00ac22d458f8d6a1cba151c2e7041e07dc172832507360dcc04482d509261174112858f0a9a1284252802b058604d458784d308320a8a2c7c225041e0a141cd85c10f3610643b783810f8513b64c9883f132e163c4bb44cd807613b2253c4a7123d05be461863911890226188830d073605dc07e80ef1de6415422e820f02de0a140fb837305aa0b94182805f0f8200b40d180890912080c39784a508b713342d2845a8547026c15187970b76141c30a906e85473ac415187a888b7026c3b987ad0f0e16ec22d8e030f5e014c62f47879d0a19ec704472f8ece1ee43ae87870a2e14543b989b70e5e) (ReplayFast.packedGroup 6 0x69432089e9024a275426d80cd03860dbc02082910126092c23b861700ea0efc227801e80eb013c03a85c28127145413f8107019a070c02082910ca2194c32786470df6062436580f9012602a422784c508e207f425a4161824a159c0b0877f0e1a0704027818887d310cc263851f0ec2126a1f3c37f07390f3e16e8534879b0f340ac81551a150f3667081571cf50f261e4815902ae337a1e4c7831cf10ede1db8cda8783342c2ad8d0c877f183c3808092876f341c2ad8d04876b1ec41b683611da506a60d4907481a7156c21c80d28763033407343ab8762047a1c9c43307250ea621a84db072715741b4839286eb18bc32084db06e90e4e2838f9f0e050e4621c83690ab2141a0b1c43d02c5092621a8c74834716f423d405f8a32017a0a9c15307da068a123c24704910e2621d848e860315a4180438388821e9a06dc09d01b506360c68fa8870316bc2d4896c86cf06940d381a910210d461b3835106160d8467f435186be0db4652433f86be305a184cf8f0612349c1b08dda86130d7c1b68d1c8197032c7808308821304243ae431380a600dc21d82bf05ba11543348535142e0e3c1898ef9098e06b4590886486730b64275430b984235f4693830b1a4e0c0c6b28d79061a35fc1878cad081e058e0398fad02c611d401583c91f8905ce16d8055006a026c0e68711131205cc0d686190b5e41cc84a430b95f6355a169c0550b8e4102164ce411d4e27a46aa42a382ee04e2146d08f073909ee2df9024813b42ac822820d098608cc045822514ae08bc146830f01a2420411481e3054609dc5f2827b01390a8e15189d308aa187430d86d70b9211ac16e89ff13ae1d8c84d428d93a606fc1418b41154a2cf458c8b3f1602276c57a8035086e115426d847700a61864370809d0c2e07e43c487850dde1c9a13dcbeb0ab62f9213bd09717c909ae2d485b704d50996066815904bb0dac12dc0410bad095e21d8f0284a7052c573422d8e9e360210ec1a50352213a102c27f04f623220f8c4d908f107a62db827b0a2a13cc21441db86de12120e2c155027106760ce86210ce207147218c4b057e39520e2c1c5061e33520e2c1c51cae368c21e819d0c3a1b5c30c86750606392472880731e0e00ac1e482f4838b0c347218e55033a188433882bf189506766d181c519aa3eb472b830d033907166d1830f033b078c7214175800a1b820b9c43715ea0b6c116413180e218cc2f286d71d360254132893a817b323474f82dd1dcd02d643386d315e902be05e8aa702a5027621e86c08043008419c845d215a0b942de80b504ea30a428685771fda03fc2a8402180420e7485640218b7a02d413a8577002e008485683f702e605dc04e813114723fb40cb83cf01fe02bc1c981750af10656255852482eb14341ce82c9036d02d613a8021062205da010c021060a02d20b4c3830341021e1938086816b008413a90ad07ee16f43038577060e14f40ba83270e95016e7d982aa80430cdc193832f1fe200840b6831101320f3c2bc8fed206a076c022845d03560e4c1d4805b05920d2c05a402b807641747954021866a0cdc81f833708ba0cbc85685bd005607140b48195094212940ce802083b7161c856419d8ad2176c1ce4195880215e2015cff1215a0fdc0ce859f066e117419790ad032a05a40158f7b01fe40d422281db07260e720edc50b1ecd071685683f7033906e6104804a833b09d40ba419b82ee134c09cc1391089063e14e8428831b1ae40c18f7c827f136c066857c827304e4449813f065e221a09fc18d027e205a0c6c20d1122119c3be8884827f221409ec1ad00c616cc7db8aee82730edc4474133a0121ef2090c4410f4903fe2c8870681fb0d7425c409b806a40aa025c04d009501fe2338f82809b134481f404b862203fc02584d101f9012e197804d088a08cc113809b07ea01fc2858569073a1174268830d041e012c10a833f0bb60e0424480ec813701342228233044e08c422e84d1041e0c3403f850b0b7a42b42b4821507fa062c0c7825b06823db40ed81c5027e008c1f4871f153e0f340cd407f89a22eea02fc2c707210136188802189a2017c05983a100be02cc026849308ba083c0fb830d00fe120c10184bf040a12f4182809b04460484252827504e204d427b87650f66107c12a85a3004214a41b683eb0d3d048612f80b3060a1664254804b07ee124c22e813d073a06740d0812102720efc20c83b50bf643ac3cf8531031a04cc49f418d8ade3eac2d6899712ea20f449b8877014a007a099c94f125e253441887b710a9026e0bb818d046d01fe02f80b3061a026c026804b041e0fd41fb813304460c9c1ce81b90912160403f81f102e20e240f4856b04ed06e61ce804b03ee124c103802501da065c1a8838106fe0d3c0b883e7067e15ac2a582410371075613f827b125506e620f860d004214a439f8eae8267017c059830d009a0fd42498177046e0c9c099857503aa06363b7879a8267083c1fb84931f7204cc29640b385ce02ca099c30b00b6020c103405f89a2017a084c0630e1d017e02f80ff861a02ca02fc0fd009a0c3402f804b064e117410780ff037610b48128171003a16442c0802481ff0224249879a811317fc260863515f604ca02fc04d02ee0c341938305046e017c1fd85bd01121e4c2728747033502267dc84930912)) (q (ReplayFast.packedGroup 6 0x27422f89c705060a140f6806513ad004604e800300161124206822708be06440cc8171002204e45058a8502b608c453340118006112404e840d00222bd431085e7086e00d41418285009a2ca450e8157209a00ac57f8f31163d013657a86190d26000c02683030006112404e840d147e0ac400a859d033228bc1dd86f514660d8486b404d819a2bd431085f7086e000c04e84490562005401a89d300a616740cc872b01a22e4c1dd81570dea03ec1b08b86802300d44e98003013a117c0df8283050a2a2c5968a45019a072430c86210bee179c5ea8157209a03d44c38b151e622e62005c04d020a002c06f8bef02162934008816317bd004600183031745002e0828119009a002c4fd803501be2f9413b81cd0232187436b849d0ab22f52005c105009a042c005801113850196826815713e9004601d86b10c3a1b5c04e800305060a1422389ff13ea058c85389e51e62275a005c10b020a046402680350252052416d800b00ca274c22a81cd0c32187c30d86df0b9211a405680df00f60274001859d03320ac420a8303077602dc7c08011170e058c5d640b781aa282a056c09d0006274c0df829709b23cdc282861706be12542238bd880f702740018a8f17022ed4038d0ed082a40f2032c2db025200d44e9805308aa046457a86190c42187c30d8ef90bbe179c36f85c910ca24f40f8846900e2019408a8117002212b413c80910e720aa409180a701e618ec31f8189206e08f2008c09d000628ac519837f07320c9c0084071816e01c2005c00b0a3e052423382db020a04a44e9805302320a1403d80f11d12217c43d88ad015a198c33f84b3064e21ca078c46710d901ee04e83350741002e28f810b0292119c082803513a6046403181cd0c323be443281070016409c00f807b12aa0cdc41a407b841a0cd4419401f874e22a2005c9d3006a073430c8ef9127a219432086230a3e014c22a811701e2136c06689e9003e0a54005814d051e196c326810d03f207ec03d410d839a186432089e9019a187c36f86210bce2864095810d1fba085a095c0f3011d007e4e981bf0c2e170c0a884b103be14dc09580a71356007a078c11713a600d40e686191df22194083893d0c3e1b7c28e851f00a611540df827915e6192432286470c7a196c147814d02fa03c427d814b0b1207f439486050b86048c10b40f193a606fc13c8617096207fc0c380a70d8e170c29780f10a0d05f64e981bf050607ec0a5861703be235a0a6c7d7041a1cc20a5c27909ae136436389b920b626b20a4c105006a274c0298119039a1c4430d80b70b9201c415b407b8006274c0df81df048e01ec18189b482170c3c001410595aa2b2421989d308aa013400181bf01be2b3c561855906062abc14a8475029a2ad482d8aa109b61b5206fc09d088e000a026c0df020a013408280df00060124023802f0215046621b8ada8217000c4e981bf09a229244ff8a8f17de014c35e861906062e7414a80730b8603340678b2f20b62ed2082c0df0926130c001804700261674141859503320a1419a83030ae60eec082810b08de11d423b81f51611042e8278abd138504160018047032201240cc817114221eac1a18ac281bf037c19b903e81bf04a404e83a081ab2a140b18a7281a30c0c001409d80060b9c094408d86ce2064266404b8a2a0df2001c08d0096000c06889cd138e08c45608a04811b08bc0014071898640fa033c4351ffd012e001804b045e0352025cb5d13a6014c06880370006012c16e8071016e019c2f08673045e08c43888a5103b62b52038c0d116ba000c025903f13a600dc26183ce809b1344567404b9592012c05b804c8097012c026d03f009a130c5f28277209d012e4e9859503220a14555817d05aa0b6458a8b7d0656093a001c0031fb607844e9805301a200dc5ae82910b42067c13c809d0096270459e8b15159201c479584d103b2186431081f90382179c1a080b704263cec04681a5020a094a025c00309263f6c04e81e113a6014c068803716ba0a442d0819f04f20b7402589a9154a2a7403884d1068202dc0338a030292037c2ec85dd03f207ec77c81c10bca0464432810b011a1bac10e814b0311012e4e982dd00a612ec05b804a813b000c0f089d300a603444df822901aa02745228a4d05ba1244268909e83c3000c7ed89fb092603444e9828304f242044ed89cd1342275c0e786190c3e18bc32a81ef013a08944e189d900e2090c0f088c703ce07ec268823b08fa238413586e283df27344ed80031fb6275c5ae80d5138e1e34026414980a600dc21a845505ba133a001c9d3079a115406882910292000c4df822901aa010c0e7809d0c3218745268a21143a292436b855b09b6269c18d8a18829303441e68149159e07bc16e89fe83df3ac40684149879a03441418285029211bc23b81ef153a3ac416e89d68293034401e83cd02921b6c36e86710c460afc0e789cc829303441e684350932130c0a4903e879b2f9413b80d108762cf45648043039a187436b8f0317a90efe274903c87570dfc84542a9a02e024403681fe854f0f346a48cab02b635da125c36f087e0a9a092c27f0a2a283a07cc2dd015101d621c84db00660eac0ed871b0aaa153c33480750cd501ee14a807b1e4902a6020836f0755024e154866b0b9219bc36f8505080e3daa03ac46503ca) (q (ReplayFast.packedGroup 6 0x2e0a024c06b179a03745b180b303222e0c1818b9f17b601cc035811107c60f7c0a182f115221a1c024869905620d1c20a90da832301ac5f380dd16c606441818b9e832301ac1f183df07c201cc178817d8d0619dc8208a00828701cc1f183df215e068206ec06b179a044421f80b300d603745c1817d176e02145cf814302d102161bf8321059a116c04283f700ad05f6035811106c60d1c34c866f013e2f6a06ec06b02222f6c04f86690b8a044c50040b385aa02cc06e82e705ca2d0c0a6cb5f13be40e433e862315ea2aa206ec0dd178d047e7958aa881bb02cc16a8b5105c22dd44f890390cfa188c57a8abe816702cc06e41178296045a059c0b305aa044401e806b023e2e0c0a6814386d22f6a08fc03d022e19a433785c50d5640e486c8b7881bb02cc01e82d500d62dfc5f389fd022e3cbc08940b385aa0b9405990e7022102ce088803d00d6047c3378bcd0d5643445e0406b822201ac18680b3087e0b5424983e307ba0c141988333065e0c940a1847f172a0da44b940b396a201ac10480b280d70c340c8819302220c140be8311144e01ac5358b57217e1a1c34186990cee03745a6835f068d037606e8b4307c60f840ca81990575065606e81951685066602a89de832b277c16d8b5e832305f408883e307be10fc0c8807302d20bc41b4868b0c46065206ed03d06fe107421582d1074a03720cac1e3158906460c9817d00d60c440888a0d03220da4520419194820f8c1ef83e107ba0654334866f0b8a19d434986ab05e20bbc1a383d3000a101451a854d0582064451641958972284a0c9c17d061a0c440888b51087e439c0b48a3a82fb0c14088831114620c345a3806b14ea2e5404f86690b8a05f45b6811313cd05f60be8369013e19a43498347171215345c78191a07a0dfc20e838b084501ae1868305062204441ef83dd00d606445a3836f032506460888311060a0c340cc843300d606440cf8199086601ac0c8819483430f7c1ee90b280d70f8c1ef83dd144e28c41b78f17148219a433786410cea1aac17b82f105de0f5450d806b08de05640f98a23048209344f48a1e8333291c0d083df07ba06645a381939e2e2e540c9866e83430dbc0cfc36d16ad06660ca843f02d106561ef83dd217e438c5ab419382ae43820c8c36f02d106261ef83dd13ce43944fb417d87be0f7404f83691f8105a685f8681135d024e21f809282a342fc5c7414d85ae047c0a5cf2f2071052631186ae828716241f1817f030e15fc1ee88371e0a2602088c11117e2281c1868b69060a2e941888a4f217e19d433482bf17d904460888ad6826700f408bc43b0ccd04460888b691d62281c0888b6905ba2fb2089c3e307c2015416c82ba822304441878a4e82230c0c5f08163174903461f182f306ee1a2a050c429166e1fda013c30f05d1006e21e84dc80070cd419b8021011a006c27c80030b7a0cbc22f830f1fb2004c2858231064e0c340e985770a7a15040f98139040a043405080270226004408880d082273a0c7c1819504c104461e480f301a9043622e820f042a0d0200dc337000616f422e830d0a360084086811300060cbc876830f061a15e42de85730562004c80481390606297400a82710286052c1fb825f19360d4400d8309066e0c9c19a8117014208140138103026618841e385e7078a024409480630536216c14e8858821b0c34001833708ba16f423d8573073e14f429d84f1021a005408882b1072a3872089c33700420cd4197830d0af2097c04680d08207073c0da40f19982055c6f440e5841e12f4103401b9eb60c2c19f8c1a8007129422485790b7a15cc2a0802101e20524295825f073e3e1c23d82af055a1054209842f08220cdc1508335064e0c3c10782231936023408981dd0402000c00d863700d6039409980d106120d440a581cb07ee188408285e70206024409482870cbe196c2fe864d20163f2c426412991e6213c47887b71191044e046820f01da0cf409c813301a20f1c1d786a30d4a1a74332837105363c3a068c8cd01a2244c37988ea81e3052422482af055a12942bc8337066a083c2de85730a8214ac1cf8021044603c407681dd0272236447f865d11cd03c60ea84a50b7a0e7c7c3847b082a0084094810d01d2044c1fb80f10142009e09c88f911f6214401388ca82970ed43d8830b06be359a0a4c4a5089208bc2bc4133920e23b448d90151051006e392801b064e0b3a089c3270225039609480e507ee2be2001c0030265020e00180828257000c3da412980060f6a091c00307b1039600180e48233000c34a411780060942060c0030181015e0018056821b000c175410b80060d6a082c003034103c6001816881bf000c0b386fd02d6015a032c36b00c9035642d846710b103462c788f8816f1fcc2cd40ad835a3f5a04ec1390e2e102a04bc255032614ca03dcaed08ce025a008cd1700f634fc0088d49061e0c0c64f8d4102c6351203dcc0f1a2e2bec6a3406586d20c2a008cc0f1a2e0c346a38afb1a7d002e0d68f3f2015000e005822700222a840018065061a2b3a032c10b1422000c04e845f139a2b84528907f159211244e981bf0b3a0664218830305622abc1dd8015052a01cc23a86f51e4a138c55a404d80e611d479240118022002c001809d08be1124158840d13f642340098437039a18842f389c30006) (ReplayFast.packedGroup 6 0x247c477882b1f7e0be446f83150926408a00cc06b000a006419480d102ee045c17d85cc822f0f7c1ee891881a30054150831500320be41ef801906560f74421832512d201ac0bb825f030a21e44a98063025902d616b8be680330f741f183df12fe01ac05a830508b60054002897301a2045c543835d14f62a041a783ab14de0064546411787ba0f8c4b983df12fe116c00a800506d60d945d78bc1069e0eac5bc801917ad0346035801515220dac5ed40b587be0f741f1897f00d60054150800509f2160c0bf8ff113060c540bb849304be0a2c4a2406b8466001200cc049002a00f416b8116802b012400c806b06060c3408f800505aa117c00a8a75152203445294015802a062409b80b5158a050c558413797b6050c5cf40b587be0f740688af5172a18840ab86ad07a90056002844905aa0ac400a80b5000a0d8409b815109d23dc40b8837f02920b6c50080d113cd05c65c780d1179905465c480d1176d05265c180d116d904de00289cf157e2adc16d84e91ee20dfc556411f97362f9c0688aca80d72d7c08f8b63009201ac30f817c80d71a640358b4716a22d5c00c89df05aa001416d8b43010a2d34059823314d501ae024811f00d62d8a08fcb57009200141828b47217e1a1c26886ab177600141ef83dd0a9a15c41eb815b166502ce1b0834880d70344554401980320cbc19283e307ba242200cc3e307c20f7400c8967064e256a02fc137037605c200cc06b016629ac024801916ae055c0a44019816600141f183df07ba017c08f896912be1f7c1dc813706420b1c00c8314823f01ac1f183df023d017e03583e307be017c08fc1bb02e204dc0c9405f81662d0c035896f009200141f183df07ba25a44af87df077204dc02f8445023d017e17f83a100bd02ce035800507c60f7c1f083dd089202cc181819502a225a44af89670fbe0ee409b82ff053205c4163874282a325bc0bb800505c20b9c0a8832508b505462248150832b02cc4b783e307be0f840dd8171026e065417082e7065a4094816897a832b0f8c1ef8193864e25720a8c38d04ea4182059c049061a0c0c059814902ae02d65ed80b5172905261f183dd02a20cbc19288aa8167064c181830d07c62a1c5488a75217e1a0c33b80b314de0b840a8814907a2294c21e8708832727244fb815702a20b9c4f8419182ae2f020a8c3e307ba227c19388a080d701ac1f183dd11fa0c9c47b406b800a0124035815105ca2d420a8c2e108bd01ae0358b4306062db45bf89e3217e1a2c3118af5155901ae03581930cfa188c0c8815116c5064e05989de832301ac0be411f823e2d8a0a8c151060a2d1a0a8c6790d0a42fa08fcb5f207219f43118431023d01ae00290cb0606016c33c868502a1016e81c80b313f90126002805b141a01ac513830d08be292c18182d505c228c45168a4700924302088c4e301b20d32035ca4700d63ac4509406b85ba271202dca47148201ac5168111144e0dac02d411187c62714186830310ce292c51880dd8cf21a14860406b9476290400282e500d60d841b58a35144e13a41bf8f271fb101ae4e28a3b05ca01ac5138303061a28c45098111149501ae16e814880b70b5c0a582ec800b001406e8a13138a001406e805b148e01ac52583031462044686085230d150376187805a81670f8c1f0909080b7001403581110166016c5138b631552037430c81c681bb19d418390c1168d016e02d80b300d604441b4836321ce2f6c5d78ac5038e18642e28675022643045bc81871729016e059811101ba10fc01b805b055619cc31181c680b701ac0888ac500b62b4206ec11100d62d8c5ab90a1168e00141838a268167277c08880b306d227da059c0dd00d6064c5ed8ac5008602cc0c84193939e01ac088804300b6280206ec111000a29041b480dd0086284a0c8c3071729016e21f805a830f0b9404240dd822210fc002806b1496290402dc05b21a102ce86690c080e30b8c0384049a1be1a0a002c0b3000a044406e804882930f8c1ee8963064e256206ec03d08720aac33786ab21a219cc3118fad158900160598049022203740c38303000a03bc0a4400581ba061c1818b95032200145c7414995622e5453a90d102921af20c8c0dd01660124088819117120d1c34b86a921a22e520c8c303030f03745a380b3009201ac08883e316ae156486886ab0db2429c5828187010e068c17c8978830f151c17c90e882fb3eb455440dd8166044402483e305e61a1c35590d1016b034456240b3809204441f180b50166439c06e8b56816705f405a8111009210e4059808b00d62d5c01e8f2d175e2d5c18a808516f227dc16c8319022505f605a804907c603765628fad0c3219d41798303172902d6088804908720f8c2ac836906be0db405a8005169a0c0c3848b88816b0da42ac843907c62d441818709171d001602481110ab210e4059808b07c6001405a817d060603720bec3e3060643b420a903d0e122db205ac06b1686021418a40058ab210e405a8aa90ab200ec2c483e302fe061c1f08fad1f8a186430e84050812171436b879505720b0424d800500aa108411a40b5860602d206ec70914e902d61f180b50e122ac205ac3e30e122e6c05a89e6809302cc035811107c60f7c1f080dd16c62f340248bdb06be0db45db8a9121da0c0c20a8b9f17ce40f403982f102fa)))) (q (q (ReplayFast.packedGroup 6 0x36c20c9d071032615245348bb9077e14ca0c9ceb11b6106468388db0824f337c0778db11cfa049c1818e6302bf41c47588533177239e453483bf0a91049e7d6861d0dae18842f386190cea10f401d8e6d02c601cc23a89a515be0bcc794849d05ea069c09384ab02be182477d40c991de23cc55188ea80a3014406485c28317004c24f41898026036a0c3c389080a14420c2c45308aa380a0bfc77102fb0c7c16e881481631104058417b8a2a011a0b8c75f18c905be7618ee31a0e058c6f1416d853a2f0a0a6c5b7029a23ca0b5c47706e905a6361865f0df60ad20b3c45100b501ee2b6872100f623bc75b829d0ad900b6171802c8257080c095414b88ea095a0a1c0a509563d1c7e3410f8286346206fc36b076100b61bf802c818b130412a85a306de0db440a82550c5a168a033c45500cd03060608563188d030616c82dd1c8902c621e8f78805b0b2c166841d21a5009e42c84a711e206bc0138021124e244449284ff21521454468402782722344492810711e206a432f85fd0c962442009c0c5060e03040b6801702d603bc01383fd04f616942c68591041e3f24009830f065e08cc06f80b1216a2a7c39d810f029621ba013c0c50116009c10581530eba15b40b780a3015e17b435c8661063a41d44774027818a03040b6801702ce05ac107802d0eaa009c02bc09901bd00b6022830700fa00b4100848b00ae0c8c013c0270675052e00f893e81830a34022816d0182005c04c81aa8183059c060816b020a05a40b6801707420d2c0a54169813202c60b6801702ce05ac02281ab0dfa041406080b1066a083a0a7c45308aa38420a5c331041d048e190831481a315644e5404d852a070c066804c8047022c0a540138026008a021c04301a1020e0cb80828197048c09a406f80de032a089c29305a5020e0c58082804b00946ba8d5506ba35aa012c6a106d627e2005c0631636060c0054023804601f40124111905e217448189270b7224a207cc1130c2a309c0188cb480f3033412d407586de01d201ec4db007a0a4437880cd01f2076c232811103ca19a40a785a7022a190403c89e882c30a540264151919e3ed4464414d8b6616bc478414b81de055c151410b88aa1afa061c1631b6100b600b849f00fa059c0b580c3005a0de4100810a809b00c4218804c80830104125414980861e8a0a1c041007e29c209bcaf10d7901de029872a809f013c03b8426825b00fc8424125837e3c9208fc3031ba5045e77c864104564032089c03d006e010c5fa411189b61c6a07ec1b3035a213a07dc475052a073400d84fd0c310196032907081d3187c20485ce81bb15642af8e6681a300d478c40b597fe31dc6158c8b02c6321a059c43f1f35021e63389b118c502160fb817b04290016002812480eb001403a4079800a0582035c00503d1017e002828080b700147894049800a3c2a023c0050d91007609e88ee8033379c1b58d24802b00841d04007920620bc031885c800b0054003800500320c3c5a14019802a00145bf806b05ba3ac4556400580d600140248019008e2d7c554823316ae29ac00e8b4d0166148c34d401d85ca0014274837f075602141a9801d01d23d8c29082d0808f001c002804705c63f62024c06b00b62f1c55f8005009208cc54040498092121a02dc00505ca08cc02d8bd7151a017c1f38bb280bf2b2c06886990cde03f202dc005046601ac16e80b500b6021c543835d00bd016e03582dd000e2adc1888bb700b601e205ac2e507c60f841bf895b064e0e5a035c06b002a00144f889e3139e27dc0f186210ce212e407e836b13d60efc4e4406b802a001c00289e300d6277a043c365216e1c0a035c44905c2103202fc0050e0619a43498111044e298a024c36b1781006602f8b50802b005400380190622017c043401980d6017c00c8b4701ba012200cc01500d60b5c5cd90c10d161a0c31186770031021e05a8b6280f30c1c5c4405ba1821a0426f401580be053402d86790b8a1a1433484df002a2b4486084df156201ae183800680bf0c3c003404987c62d7c43389de8033044c00a8a01117e273a00ac311000f01ac0038a810032001c08b806b00920f8c193801500be06444534015803203ec00380790092021c0c88117002a01244c7866f0d560f7c1ee83d50a8a2c4207dc0fb060a01e207dcbcd000f045c03c8049002a00f41ef83dd023e001c07d815707aa1a9c35586930cde02cc4c782a505aa0c1403c8b83010a2eda07dc07900d6005400284f9060a296454889c906262a32003c049002a01e40358007060a2a444c7812d0cd1001e0248015007a0f8c1ef83e107ba055c1ea86a70d5e1aac2e285f90cde26bc1ff82c1000e03ea08fcac500d62a1c00a8443095e045c0248015007a42c208bc015026e0dac5e08365175e047c5bc811717ad04de0358015150e2a041ae8a7b023e29bc08b8a8c825b171408989c8823f061c03c4117802a10d4024803d05ae052c333407980d6012400a83df07ba045c5ca8a7502ae0dac1ea86ab0cde01e45cd4117809242fc34386ab022e00540248169086a01ac5eb81a11519045e02490bf0cea19a40358015022e2a3415f89c8822f00541b58bd7002a0afc4fb40d186ca0d2200cc3dd07be246400c83e307ba0ca4484401980320f8c1ee832b1211006600c8015054216241f183dd1212) (q (ReplayFast.packedGroup 6 0x58c63d40d19ce60c0c06840c9914622540b488968053054c0c58027019200a4464408381060c3c111822502ee0392064c0270052032447a40e58106088c112819b014f009c0a680a700060cbc0cf80970252063c072885a814f0b9c1d040a18df20a3a048c0a3014e0242042c55b022100c60768027011e043c00380630b5204d40188112810706e42fa819503ee088c1088227044a112c02181cd0c323be404180a1020a13d41ab84e520b202140f580f7058603f2082cd2d07ca24f47a640fd804e053407588cb11ce240442880fd15ba2bca050c223032a089c11281b90bea010c0e686191df2020c04b832f119a244c42a804b121d025e013814d01d6232c473890110a203f40c08428810706e40fb82d502c2000c08880970142020c0cb8193073a24f41bf8d2c81432ee405e855b0c21020e0b080a10402020c1ce8387070a04141fc812a81430acc01381a1014103b646580ed020e21420e3c267022106ee02a80eb11ee1e4447341a59c1200fc70741999d4e00fc75041978f420f920c9c7a11e990646676803f19d105e65fc8c6b182231b40748c6682df058c6b1416182a601ec01340ad9d4a02b467540e580c60392050c19111d6028448240298052139c4918921119e243c27f879c82bf0c940a0413d827a240a087c027109e043c0b041238616363c6608dd51bb606fc029829502bd043e80a885281ff03fc2ac855f021e037207fc7750ab637a48388ea281db009c473817910a1036e172806881a339ac73b816319b502de6888c0705ba33b2056cf551c65007e00f902711dd02ae0ca81f70aae24f2019c033002d02260b78ee8810f0c3c2cb4081996206a46cc80d11b3901fe60a82dd1ac501a60918192805f000c1d0402190fe000c43e401d983a31a41b78c96802f24f40298068800702240dc8feb0b7a15dc29e8003016e0c9c2bc850d032e007401080ab01b616f404481b903a600840cc84b71fd615e428585770a7a0cbc1108003016e03fc0ca81f701da00bc2fa80ad004a3dcc0e686190c423be43388017010e24f46fe807f1135005e75882bf00fe005a00ec57906020c54040801c80ff01fc0dd408983720cbc118822f015a06940018088834b16f41ce8003089610641bf81a4815b009c42a88f9122602b40c841378e7a074201fc559007e04dc204801a8383157c2ae8c9881eb10e407a411d83ee0652072c1af051e197c2fe811d15dd007600e80e4819700740654027803a009a088c01d022104a600e8128821b007408640d5803a03520d0c01d0341038e00e80e28377007474141b7803a145a0cac01d0329064e00e8192836b007449841a384da090482c418d8ab6030a090c5590e0a1024090404183760bf201ec041007904fe0a48dc50ab6370a084c18d0212098c09a40f582ae156409f401d8662130c02a83350039036e06d8099034500260aa85f70bce002407a40e98ab20db4074418382ee0712056c4670b5e02b4376870120d63bfa056c5f10c0202b40c1900a80eb010403a41b389de05220a6c4c3029906ae0dc8c28835306e46d040fb837a03ea027c035009d04a6094813480df15541f44039807201ba074c43d1f5a03a47e2417b84fe05ea0a4c00d1b49012e31886b70df6191c2d8810715e6012c1de9026821f3e346da40438292010c08741a7807e13820c5c2090eb90076104801c81cb082407240cf8412062a014c2090051032e06780ca8223082408840078412001a0d2c0cf0a350436104810c811b082404641a3819e1bf2057c209015d068610487be82a708240a9419f841214fa0ccc2090ed102ae10480aa832f033c0db41958412083a0c9c209067506461048826831b082441741618412203a09ac2091045049e104882c8227082440f41098412208207bc0cf026903ae104882481c3082440e40cf84121172047c061189a023c1868c5a811f0184626830318a2005c5fb8c5702c63092030cc2500af0a8400b80c300c218843388eb120e214cc5dc8c57002e2fdc04f852706d631740678010802f309400b830f18ae31342e983cb0022023c02b80da819f0efc629405580aa009a047cc4f061e09ca030c43715ea3cac5fb401d82a615b43ae870f021200740c6863080ab0cd43904031820e007a016c1bf02c1003e8368f56801b36b4006830f19650036061808b184a0c3418182e71b6636a46d7843108ea003c86490cb082a36d42bc8559001a2594016835f1b5603841ac89a3082d003616d8da7207a36ac852835f09b21a1c00686df08c61402016c55908ea01cc4528965078e075c382400f861a36cc1818da908ea01cc14a8daf05ce3094018808b002205dc3ad802d024e36ac2f185f3019e42941b0808f01ee1a2c03180610eda003a016cdb31b5232cc02a802d018501560758cb31b5201cc01886830d0a19dc02a80cd1b260d5c1b9837f1b4e410406140eb80a6360202acda9052a172c0df8d80805b11d40398295086200c417982f5062e0e8c01680eb1b4e364c02a8453038603342e881130c260dcc13e412788ea01cc14a80310cea429417982f51b560c5c1d1802d01d6369c6c9805503862f3a061c1270022030c7318e7906d60642061c0c3061a39f2061c30f1cf2337c18180c31cd9057e03980cf20024292093cdb102be049c73c830d0326398a0afc15f061e398a0afc2a102be) (ReplayFast.packedGroup 6 0x186477c86750c4219c400e8083046e13e40158023803a003c01181831cc1008e00e80228073003c0218f150c323be4675805b198900ae21e8083002234e46508d5502ba00ac0b98d3703ee164c6a582f31a9a0c840a0401d8462003c01c803b18d20074838403b846200ec01f806515823bb201fc2310076003c0218f150c32190421e81b9010633ac70582c91c82014c12080cd0e563a3c0ca8f6d03ee02b201dc00f1aaa01946ba4039807600e4118800f037205e40328ac1192500ee01c8231001e010c78a86210ce2186477c819503ee24f415f81911c1203a470740398462003c0218f150c4219c430c8ef9032a07dc0158c1100ca306a015c93d057e34a2007c30f007206e4007808f007e30dc64a8c03005608cc64b855b00ba187436b861f0caa18842f3803b087a020c623815d191e056c3828051000202541378405202205d201fc1b90072003c10c861f0caa00fc602806f01de08cc0478c910af2056c0e0826f04da1be4120811b0dfd01be00781b9007e32440dc800f007e301401c8023183d00fe0dc800f007e0c0c05a403f807206e401582330af200fc01d800f0432187436b861f0dbe10dc047805105ce0c0c0728f570ab6102448184670a05014609b83f1192500ae01c800f005500fe01c800f0432187436b8437011e30042af8f0706062ff2015c17717e604e2007c039006a003c0e486210bce00ac0dc8d0f01863bac09783031d9500c671080051dcd00ae01a8039001e072430e86d70c3e1b7c30c8ef9018600ac0188233060600fc7ab800508ea386201fceed02c63b32002c43d006a3d5c09b855b080a10242388473201a140c2d78004806300e400780c3005605dc0e28050805710f401a81c90c3a1b5c0618d090abe3c1c67b400f801e2bd431085e7006a00e40dc802b1a0a39dc770812f06063b02015c00f15ea187c36f86190b8a10dc01a80390372020c173803f04660c0c1ce83a106e60c9c8208031005601bc72780911d6603640388ed680df187c36f86210bce04bc7678eab21de01c475e402b9a2600ac685403f83720a9c151402ba1de33c40388cfc801f00fc11980ef007206e4007802b01a22bd430e86d70c323be421b8035010601bc7718e1f1c963d5c09b855b0706014c432847108e6131c2338711047205ec04d80bb20cd01be57a861d086e00d409886d70c3e195430c8ef907e2058c0ad855f02ca09bc1369011048224f470a8f6d1be500ae57a861d0dae10dc1db8f07060633ca007c039037200fc119857915ea187436b86190b8a10dc01a82a121920c0c173841107420e741f6832706e641040378031004201cc0158475028a003c2d58eb480e706e41198579010a3b22010c43707e2056c2af84c502ca240c16f8063004100c60dc82330af203bc018406f8af210dc03780730782285467a4073886e020c1f8855f1e0e13144818cf919a20b7c1c1406f99ba33648448ce2807f01bc01f8039037205dc1818073038a0342039c0d11a0204b4679406f80720c0c0088af50c323be401a806f023a24f469881631a5501be65190851951013e808826e807f00e40bb80a680730c3c01c8231037208bc01f8c1d192a300c64b80e9191d00fe01c8231037208bc64d81030c4217dc041803f1932301460f8c49019a01dc648403f807208c40dc803f0606039201fc039045e013c605803f1869013e11780391936013c26d84550d7e01bc01f830318f101be1818c14809f020c606803f188900e60dc8039009e3b940278039046206e41178c9b0206186477c805b1c45013e01c8231009e3b9c0278039045e35c401f8ede809f08c402781b900720c0c044404f846206e41178c9b02061864027803900e600fc06684db1df201bc70f802d06063afa039c22f09b634bc22a83030d7e357a037c05b198d013e01c8231037208bc64d81030c323be4041805b1bed00e611881b9045e326c08186210bee00e4027806f1af6343c77780cd00ee3baa037c039009e08c40dc822f1936040c31085f7016201bc03980cd0122055c03b802b09190246713830300a61cac763407786da410a039c6191df2016c699406f846206e41178c9b0206186477c81b900b6332a027c039012206e411880b1045e013c02880cd00de03a40b183031d9901be712805306061cac76240519aea0c0c0b7404f8072024411881b9045e326c08180b1009e0c2c066830300a238a403b8ec880a3186477c816300b6386a027c039012208c40dc822f1936040c30e86d70c3219d43208ef9016206f426d806f01da03344ea89e9007e09fc18180f7052a0ecc794802b00e6120435f8051009e02ec26281470a72059a07bc05b1c2d03b601c84db046206e41178c9b0206187436b82e7060603b4698810b1ac103b6090857b08ce03b2048c039046206e41178c9b0206186477c8303012203dc688803f1a1103de11782310122326c07b805b199903de26d803f1992042c67a409199360c2c6549087194500e611881b9045e326c08186191df2020c01c8e531bf6016e08e893c8073020c118819d037208bc64d81030c3a1b5c31085e70c3202c407b8ef9010606f418181051a7a37e47268b271c8e014c22a893d052a1afc1d98f2900e603ec048803909ae135405d84c7098a014402d4105810603a40b18d3a81ef020c64e803f19a5039664c8c071926))) (q (ReplayFast.packedGroup 6 0x36bc08a81c3019a24f402f871904b900960008d230186367c1328de480430004187823302923464000813902b236fa009c001000e0b9418785f505aa004c1128045060e033c62a80211b2209641bd80ff1e45004e000800705ca0c3c2fa82d5008600a4009802b00c230cc2ad802480570004187808b011a36141c78ba10cce061c334866f0cda131c77c86df0dae00ac0338865127a0f0c05185eb015d00ae0008d81131a034c6c74013800230bc6918d8b1bda372c0098d8506de076c28480a920f619a433681b70812171436b849700b2269c0a1402980020c3c09f80258af21d9a011c023003e0cbc00380290466000417285f505aa0094019802b195e32dc1cd8373023a19ea015c001032a07dc09c802b045900ce000808f1b02369c08e83388053007c197802880630ea46f340298af200a2015c001038a302419c8d1a804b000465a8149038a3462011c2e7000d00860008d831b2a37046e281851b7e36e40df84db0ab2031a00dc0011bd632fc6188acd0035007e197825f004e04e43878151029a041c00f80f309d900760008d191b2a32d46e2800f1b7d006e6928def035200f46e140179982156465d400f86da03d2003c001000e08941178233058a06540fb8ddf1bc230ac6cd8dad1bc6361c0e184db0ab6115402988b30c5618a433886df0a06062465c8027002e119c099800e802f00040638dd0802700046f5818d1bd9001e000819503ee004c00d8d871bbe37846158f39037e115449e8627003a009c0b08007098a000c47380171205007600081f71856377c6c3893d0c5619c46f08f391a3e0b5418785d51b79006e00080131936006c0a98d871bc230ac68f8cb9022a0584000819503ee30ac6ef893d1df21b3431586890ce2115479c8abb05aa27b4312813308da02e426384c51b7a0b846e3867b0a260c0c6ee8dd1075a120200dc001002606540fb8003065e04440138d871bbe37846158f39037e115449e84c5000e189c47380178f1e232c48080eb07de01aa009c001032a07dc009801705aa361c6ef8c2b0066347a00bc001010e2142009c00103ee326c6c38ddf1856035400b400f860636f2003c02700c604a40b68126800b009c23388f3024e40547da890b064e038a000c00503c618843388001001e41c426f800705aa06e4308856507ce106c641823306ca0402003c00503c6188433884df0002003c0dc82bf05aa18442b283e71db638b477540058372003c0008c6b006a17d475280ab1c1900060008233003a004c0228007000a017430f86df0c4219c4007907109be006c62a81b0803b001c000800500ba187c36f86210ce208cc007907109be006c2b080bd013e321a00dc2d501060e743b5837f018205fc12a84db0721001e000822f000a023c02e86190466003c0418c4118da05ac61c80cf001e0014000822f011e01741198c6d087a187c36f855b0106310426d85030c2a04dc63484670039001600280351e2a187436b861f0dbe188433886191df20004119822f001e0afc83884df018600c416a82bf07e60f9c0be80b304a9001601a8005060e0004119808300260114117800f0372315406786cf0036037432185ee800b0014000822f001e00d478a861d0dae187c32a86191df208cc21e81b90106001c00e819d1c1e3a8c676815d068a03740ad8ea7127a013c2f4401d8372000411782330af2156c4818009865e00a2003c3150af2020c0618dfd0bde24f4396890303ee057c7154005806a3c5430e86d70c3e1b7c30c8ef9000208cc117800f0372001c0048ea7000a382a004c001045e06e41198579001e00d478a861d0dae187c36f843d001204dc2ad8f5708ce3d3a004c2db05aa02dc751825500420fb403440078af20b542f780068003002400780431e2a18843388001003a008c118808f0c3a1b5c83884df05aa0c1c01285d306ca05fc63f83e7190d009603f814b1835008e007907109be05c47a682d5073a0dfc062401d801e010c78a861f0dbe0004004801d182208c4047830718ce04b4630401d810631046088c6d09b61c2c63340098012003c0218f150c4219c400e85d30046003c83884df1dbe0b54012817c803b003c0218f150c4219c40008009003a0044011830709be35d4842807e8047003c0218f150c4219c415f8008803b003c11882bf098241c2004c00f003a020c00480431e2a1864320843d0046030c5ad8e411c16033402981170476065401381f7029a1b8420384570436091402440238012003c04180431e2a186477c819503ee24f46fa80cd0c3a1b5c000801d004610f40158e0900fa157c00d8403080a1024226402b801e002400080431e2a18643178083005638fc71890d5060e3a32015c43d0abe04b40d383071c5d008e02d8dfc803b08c4004800f00863c540ca81f70332003c30c8ef9127a0692004c00f1aaa010c78a86191df2016c69440018046003c0218f150c42007401580390ba6015c2f38c011d6205541aa8009000201b464382d50742000c64781ad017e17ac2f685fd0cc226cc0508933036900e660c90711d620b542d1839d02020dfc60b402b8046007400780431e2a188433885e7005600e475882bf018605540048063000100e62e98d091e2a2824310402ba0e23ac415f82d50b4635c4012c39d06fe0092011c02b001e2fe40118c10805700e400780431e2a) (q (ReplayFast.packedGroup 5 0x6407340118002001c002801305ce08cc02182270bea0b9416a8009028a05dc2a18011065e065400d81f70abe1d9c7f08f0d0a160e6c04c810d06e607cc23787130b75004600081491b26004406f8dae8027000400382e705aa002400281450026005c6f58c311bde370c6f3800106d20e4c2ae870309b6136433981a91bb2195c0d1401780120b5400280170025006e0a98027029a15b409d870f00960f0c7fb88ee802f06ac010832f0ecd004e00081491b66023c6da8daf006e128c2ac8409053d0026002825f04ea00240888027029a004c09482890cbe0a742fe885b11a626cc093401390a203f44658901047e239c0d7823b04d213fc47c4009800a09d40044005800200140038013012e06cc017801a801f00042bc8903027e003c6f78db30aba379a007c001004203fc6da83691b5d00160078013011a097c1188029004e01ec0888001061e022c19381bb1572001400f400f8026001c0078231002e000404b81b30a52036c001801b8252071c09c4017800208c41d08449001a0c9c00183f51e3e148408c850f0196080c10f809c801f00040098017001e2ae404b80011572088c117801a801f0004009800f0af2025c01281b2801f005c0098223045e00a400080f9058a00740078f9305ba240c011860b005603c403c819c805700042ac80751b39005e0008013002e00342bc802b197e37bc6f3815b0aba22f4070889d027a212a015c001002e15e40068013004b0444010c0010ab61cca00bc001000e0b140098223045e005c65f8d251bce055c09c40178052326c12f8017000a003e0008cbd1a4637b46cf800f1bc9005e64d80550042240c1818495003e00941f38016804b000401240178002005c011802b024637a2015c0010ab202046c4811f09b60132014c00302c1008600080551936240c1c0801f0046005c01080259866156461640178002005a011c00106161564690402180020154262849503aa008407880c8804300046c285590a9e37246c48d9d029e0a4c0df84db08b20334092802d057a011c036858a803f00043a240138002001c011830f0bea022c00f82d5011a0b940098deb1b6630c46c68dcd1c26370c0108def044e08cc0d48d250032379c066815901cd00860008db30042349411280310351008601b80d706de19a4335907b01263be42e4851f127a3f7c12440138002001c1728023061e17d4045801f065e0b54046801309f2089c11980430042009401480611812308c1328c2c805300046c286f7071e2e840c386690cd6131c2e285c9005200ac6e48d9704ca346a015c8672082218c05290191fea02ba014c0011df20a440088d931b02) (ReplayFast.packedGroup 2 0x1b90002001c002800d04660024008809703660e8404b80030082002c013400d8002001c002800900220054006800f0366009455c400d80020c3c00683a12026009c04b800b8222042437f800b0251004600082d5000a051400382e70bea004c11382330022370c0d48d25019a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21551 : (runProg 6 (evenMask 217) (s21551,get4 s21551 0) p21551).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1_H1_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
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
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4653 := (m.poolC true [41, 44] [16] 0 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5895 := (m.poolC false [20] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5923 := (m.poolC false [36] [30, 46] 1 0 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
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
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6213 := (m.poolC false [17, 43] [30] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6225 := (m.poolC false [17, 53] [30] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6433 := (m.poolC false [24, 45] [30] 0 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6697 := (m.poolC false [45, 57] [30] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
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
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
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
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h44 h68 h82 h84 h86 h88 h90 h92 h102 h104 h106 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u92 (R u90 (R u84 Z1422 84) 90) 92)
  have u96 := (R u92 (R u90 (R u84 Z1431 84) 90) 92)
  have u76 := (R u92 (R u90 (R u84 Z1434 84) 90) 92)
  have u124 := (R u92 (R u90 (R u84 Z1435 84) 90) 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s21551 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4696,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u88 Z1158 88),(R Z6023 u68 68),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u49 Z2510 49),(R (R Z6727 u68 68) u110 110),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3439,(R Z7351 u83 83),Z3439,Z3439⟩⟩,⟨⟨(R u65 Z233 65),(R (R (R Z5075 u22 22) u86 86) u91 91),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z6151 u44 44),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2724,(R (R Z6871 u68 68) u116 116),Z2724,Z2724⟩,⟨Z3661,Z7735,Z3661,Z3661⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R (R Z5380 u22 22) u86 86) u124 124),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1923,Z6306,Z1923,Z1923⟩,⟨Z2986,(R (R Z7027 u44 44) u110 110),Z2986,Z2986⟩,Z3864⟩,⟨⟨(R u15 Z731 15),Z5832,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2218,Z6594,Z2218,Z2218⟩,⟨(R u63 Z3238 63),(R (R Z7177 u82 82) u83 83),(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R (R Z4264 u22 22) u86 86) u91 91)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R Z4787 u22 22) u86 86),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1287 u91 91),Z6058,(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨(R u113 Z2533 113),(R Z6747 u68 68),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,(R (R (R Z7389 u44 44) u83 83) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z300,Z5153,Z300,Z300⟩,⟨Z1712,(R Z6182 u82 82),Z1712,Z1712⟩,⟨(R u102 Z2787 102),Z6891,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3722,(R (R Z7763 u110 110) u116 116),Z3722,Z3722⟩⟩,⟨⟨Z618,(R (R (R Z5413 u22 22) u86 86) u124 124),Z618,Z618⟩,⟨(R u104 Z2004 104),Z6420,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z3092 u44 44),(R (R Z7049 u82 82) u110 110),(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z3976 u76 76)⟩,⟨⟨(R u79 Z757 79),(R Z5875 u68 68),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),Z6624,(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3261 127),(R Z7225 u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R (R Z4298 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4888 u106 106),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1447,(R Z6087 u110 110),Z1447,Z1447⟩,⟨(R u49 Z2550 49),(R Z6808 u68 68),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3553,(R Z7594 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5315 u22 22) u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1791,(R (R Z6216 u44 44) u82 82),Z1791,Z1791⟩,⟨Z2855,(R Z6916 u82 82),Z2855,Z2855⟩,⟨Z3765,(R Z7810 u44 44),Z3765,Z3765⟩⟩,⟨⟨(R u79 Z660 79),(R Z5716 u96 96),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z2087,Z6530,Z2087,Z2087⟩,⟨(R u127 Z3154 127),Z7120,(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4040⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5943 u116 116),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2351,(R (R Z6675 u44 44) u110 110),Z2351,Z2351⟩,⟨(R (R Z3316 u96 96) u124 124),(R (R Z7254 u82 82) u116 116),(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩,(R Z4460 u91 91)⟩⟩,⟨⟨⟨Z146,(R (R Z4981 u76 76) u91 91),Z146,Z146⟩,⟨Z1503,Z6118,Z1503,Z1503⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6840 u68 68),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3617,(R Z7693 u110 110),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5360 u22 22) u86 86),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u104 Z1845 104),(R Z6254 u83 83),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u49 Z2930 49),Z6990,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3823,(R (R Z7844 u44 44) u110 110),Z3823,Z3823⟩⟩,⟨⟨Z695,(R Z5769 u106 106),Z695,Z695⟩,⟨Z2143,Z6562,Z2143,Z2143⟩,⟨Z3198,(R Z7148 u110 110),Z3198,Z3198⟩,(R Z4120 u76 76)⟩,⟨⟨(R Z1044 u22 22),(R Z5992 u68 68),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6699 u110 110),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3359,(R (R Z7285 u44 44) u82 82),Z3359,Z3359⟩,Z4580⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4722 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z6028 u68 68),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u49 Z2518 49),(R (R Z6731 u68 68) u82 82),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3455,(R (R Z7358 u83 83) u110 110),Z3455,Z3455⟩⟩,⟨⟨Z244,(R (R Z5080 u22 22) u86 86),Z244,Z244⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z6156 u110 110),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨(R u113 Z2733 113),(R (R (R Z6875 u44 44) u68 68) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3668,Z7739,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z5393 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u102 Z1956 102),Z6318,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2991 u26 26),(R (R Z7031 u110 110) u116 116),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3874⟩,⟨⟨(R u15 Z741 15),(R Z5843 u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2225,Z6607,Z2225,Z2225⟩,⟨(R u63 Z3244 63),(R (R (R Z7184 u82 82) u83 83) u110 110),(R u63 Z3244 63),(R u63 Z3244 63)⟩,(R (R (R Z4271 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4794 u22 22) u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1320 90),Z6064,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2537 113),(R (R Z6755 u68 68) u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3503,(R (R Z7394 u83 83) u110 110),Z3503,Z3503⟩⟩,⟨⟨(R u15 Z315 15),Z5166,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1736,(R Z6195 u82 82),Z1736,Z1736⟩,⟨Z2806,(R Z6897 u110 110),Z2806,Z2806⟩,⟨Z3745,(R Z7772 u110 110),Z3745,Z3745⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5417 u22 22) u86 86) u124 124),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u104 (R u102 Z2059 102) 104),(R Z6434 u110 110),(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z7058 u83 83),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R Z4000 u91 91)⟩,⟨⟨(R u15 Z761 15),(R Z5887 u82 82),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2302,(R Z6654 u44 44),Z2302,Z2302⟩,⟨(R u63 Z3266 63),(R Z7240 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R (R (R Z4307 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4917 u76 76),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1465,Z6094,Z1465,Z1465⟩,⟨(R u113 Z2575 113),(R Z6816 u68 68),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3577,Z7611,Z3577,Z3577⟩⟩,⟨⟨(R u1 Z408 1),(R (R (R (R Z5341 u22 22) u86 86) u91 91) u96 96),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1811,(R (R Z6222 u82 82) u116 116),Z1811,Z1811⟩,⟨(R Z2880 u40 40),(R (R Z6928 u83 83) u110 110),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3773,(R Z7814 u110 110),Z3773,Z3773⟩⟩,⟨⟨Z677,(R (R Z5733 u96 96) u106 106),Z677,Z677⟩,⟨Z2105,Z6540,Z2105,Z2105⟩,⟨(R u127 Z3166 127),Z7126,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R (R Z4058 u22 22) u76 76) u86 86)⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z5959 u68 68),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨Z2358,(R (R Z6680 u44 44) u116 116),Z2358,Z2358⟩,⟨Z3320,(R (R Z7261 u82 82) u110 110),Z3320,Z3320⟩,Z4484⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5004 u76 76) u96 96),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R (R Z1521 u22 22) u26 26),Z6130,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R Z2669 u20 20),(R (R Z6845 u68 68) u116 116),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3632,(R Z7702 u116 116),Z3632,Z3632⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R Z5365 u22 22) u86 86) u96 96),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z6262 u83 83),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u113 Z2946 113),(R Z6997 u110 110),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3830,(R Z7848 u44 44),Z3830,Z3830⟩⟩,⟨⟨Z703,Z5779,Z703,Z703⟩,⟨Z2153,Z6567,Z2153,Z2153⟩,⟨Z3208,(R Z7159 u110 110),Z3208,Z3208⟩,(R Z4140 u91 91)⟩,⟨⟨Z1063,(R Z6000 u68 68),Z1063,Z1063⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6705 u116 116),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3380,(R (R Z7289 u82 82) u110 110),Z3380,Z3380⟩,Z4636⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4740 u76 76) u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1235,(R Z6034 u82 82),Z1235,Z1235⟩,⟨(R u113 Z2525 113),(R Z6738 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3463,(R (R Z7366 u83 83) u110 110),Z3463,Z3463⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5085 u22 22) u86 86),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6163,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2745 113),(R (R Z6879 u68 68) u110 110),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3688,(R Z7754 u44 44),Z3688,Z3688⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z5400 u22 22) u86 86) u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6335 u110 110),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨Z3018,(R Z7035 u116 116),Z3018,Z3018⟩,Z3880⟩,⟨⟨(R u79 Z745 79),(R Z5847 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2240,(R Z6612 u44 44),Z2240,Z2240⟩,⟨(R u127 Z3250 127),(R Z7194 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4276 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4852 u96 96) u106 106),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z6071,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u49 Z2542 49),(R (R Z6762 u68 68) u82 82),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3519,(R Z7449 u110 110),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z343 79),(R Z5175 u106 106),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1762 u106 106),(R Z6203 u82 82),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u63 Z2821 63),(R Z6904 u82 82),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3756,(R (R Z7791 u110 110) u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5605 u91 91) u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6494,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨(R u63 Z3127 63),(R (R Z7064 u83 83) u110 110),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4007 u96 96)⟩,⟨⟨(R u15 Z765 15),Z5915,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z2339,(R Z6660 u110 110),Z2339,Z2339⟩,⟨(R u63 Z3270 63),(R (R Z7245 u82 82) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩,(R Z4344 u106 106)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z4942 u22 22) u76 76) u86 86),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1482,(R Z6102 u82 82),Z1482,Z1482⟩,⟨(R u49 Z2596 49),(R Z6831 u68 68),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3593,(R Z7629 u110 110),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z420 1),(R (R (R Z5349 u22 22) u86 86) u91 91),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1815,(R Z6227 u82 82),Z1815,Z1815⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6963,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩,⟨Z3799,(R (R Z7833 u44 44) u110 110),Z3799,Z3799⟩⟩,⟨⟨Z683,(R (R Z5737 u96 96) u106 106),Z683,Z683⟩,⟨Z2125,(R Z6551 u44 44),Z2125,Z2125⟩,⟨Z3185,(R Z7132 u44 44),Z3185,Z3185⟩,(R Z4076 u76 76)⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5964 u68 68) u82 82),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2367,(R Z6686 u44 44),Z2367,Z2367⟩,⟨Z3325,(R (R Z7267 u44 44) u82 82),Z3325,Z3325⟩,Z4504⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5015 u76 76),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1533 90),Z6136,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2701 49),(R (R Z6852 u68 68) u110 110),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3639,(R Z7720 u116 116),Z3639,Z3639⟩⟩,⟨⟨Z463,(R (R (R Z5370 u22 22) u86 86) u96 96),Z463,Z463⟩,⟨(R Z1893 u38 38),(R (R Z6274 u44 44) u83 83),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2955 113),Z7007,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3847⟩,⟨⟨(R Z719 u110 110),(R Z5818 u106 106),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R Z2158 u44 44),Z6580,(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨Z3221,(R (R Z7164 u44 44) u116 116),Z3221,Z3221⟩,Z4160⟩,⟨⟨(R Z1072 u86 86),(R (R Z6011 u44 44) u68 68),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R Z2477 u44 44),Z6711,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3399,(R Z7297 u83 83),Z3399,Z3399⟩,(R Z4652 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4757 u96 96),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1259 u26 26),Z6042,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2529 113),(R (R Z6743 u44 44) u68 68),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,(R (R Z7374 u83 83) u116 116),Z3488,Z3488⟩⟩,⟨⟨(R u102 Z282 102),(R (R Z5141 u96 96) u106 106),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6170 u82 82) u83 83),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6883 u68 68),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3703,(R (R Z7759 u44 44) u110 110),Z3703,Z3703⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R (R Z5408 u22 22) u86 86),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1989,Z6406,Z1989,Z1989⟩,⟨(R u127 Z3061 127),(R Z7043 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3884⟩,⟨⟨(R u79 Z749 79),(R Z5851 u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6618 u116 116),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3254 127),(R Z7221 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R (R Z4288 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4884 u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1355,(R Z6082 u44 44),Z1355,Z1355⟩,⟨(R u49 Z2546 49),(R Z6783 u68 68),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3538,Z7578,Z3538,Z3538⟩⟩,⟨⟨Z354,Z5186,Z354,Z354⟩,⟨Z1786,(R Z6212 u82 82),Z1786,Z1786⟩,⟨(R u127 Z2847 127),(R (R Z6912 u44 44) u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3761,(R Z7795 u116 116),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z656 79),(R Z5639 u91 91),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u104 Z2074 104),Z6512,(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R u63 Z3140 63),Z7097,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4020⟩,⟨⟨(R u79 Z786 79),Z5931,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z2344 u110 110),Z6668,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨(R u63 Z3274 63),(R Z7249 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩,(R Z4440 u91 91)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4949 u22 22) u76 76) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1495,(R Z6107 u83 83),Z1495,Z1495⟩,⟨(R u49 Z2609 49),(R (R Z6836 u68 68) u116 116),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3613,Z7688,Z3613,Z3613⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5353 u22 22) u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1822,(R Z6232 u82 82),Z1822,Z1822⟩,⟨(R u49 Z2920 49),Z6984,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3814,(R Z7839 u110 110),Z3814,Z3814⟩⟩,⟨⟨Z690,(R Z5761 u106 106),Z690,Z690⟩,⟨(R Z2134 u106 106),(R Z6556 u110 110),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3194,Z7139,Z3194,Z3194⟩,(R Z4104 u76 76)⟩,⟨⟨(R Z940 u20 20),(R Z5978 u68 68),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R Z2373 u38 38),(R Z6694 u110 110),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3351,(R Z7281 u82 82),Z3351,Z3351⟩,Z4560⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z5047 u76 76),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1553,Z6146,Z1553,Z1553⟩,⟨(R u49 Z2712 49),(R (R Z6859 u68 68) u110 110),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3645,(R (R Z7727 u110 110) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z483 u26 26),(R (R (R Z5375 u22 22) u86 86) u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u102 Z1899 102),(R Z6286 u83 83),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2965,Z7015,Z2965,Z2965⟩,Z3858⟩,⟨⟨(R Z723 u110 110),(R Z5822 u106 106),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z2210 u44 44),(R Z6587 u110 110),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3228 u110 110),(R Z7169 u110 110),(R Z3228 u110 110),(R Z3228 u110 110)⟩,(R (R Z4254 u22 22) u86 86)⟩,⟨⟨Z1141,(R (R Z6016 u68 68) u110 110),Z1141,Z1141⟩,⟨Z2499,(R Z6721 u68 68),Z2499,Z2499⟩,⟨Z3420,(R (R Z7328 u83 83) u110 110),Z3420,Z3420⟩,(R Z4660 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4700,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u88 Z1159 88),(R Z6024 u68 68),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u49 Z2512 49),(R (R Z6728 u68 68) u116 116),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3441,(R Z7353 u83 83),Z3441,Z3441⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z5076 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6152 u44 44),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2727 113),(R Z6872 u68 68),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3663,(R Z7736 u44 44),Z3663,Z3663⟩⟩,⟨⟨Z512,(R (R Z5381 u22 22) u86 86),Z512,Z512⟩,⟨(R u104 (R u102 Z1951 102) 104),Z6310,(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R Z2987 u26 26),(R (R Z7028 u44 44) u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3866⟩,⟨⟨(R u15 Z735 15),Z5834,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2219,Z6595,Z2219,Z2219⟩,⟨(R u63 Z3239 63),(R (R Z7178 u82 82) u83 83),(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R (R Z4266 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z4788 u22 22) u86 86) u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 (R u90 Z1315 90) 92),Z6059,(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨(R u113 Z2534 113),(R (R Z6751 u68 68) u82 82),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R (R Z7390 u44 44) u83 83),Z3496,Z3496⟩⟩,⟨⟨(R u15 Z308 15),(R Z5155 u124 124),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1733 u38 38),(R Z6184 u82 82),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u102 Z2793 102),Z6893,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3737,(R Z7765 u110 110),Z3737,Z3737⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5414 u22 22) u86 86),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z2029,(R Z6430 u44 44),Z2029,Z2029⟩,⟨(R (R Z3094 u28 28) u44 44),(R (R Z7050 u82 82) u116 116),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,Z3980⟩,⟨⟨Z758,Z5882,Z758,Z758⟩,⟨Z2295,Z6626,Z2295,Z2295⟩,⟨(R u127 Z3263 127),(R Z7226 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R (R Z4300 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4894,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1452,(R Z6088 u110 110),Z1452,Z1452⟩,⟨(R u49 Z2551 49),(R Z6809 u68 68),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3557,Z7596,Z3557,Z3557⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z5316 u22 22) u86 86) u96 96),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1799,(R (R Z6218 u82 82) u110 110),Z1799,Z1799⟩,⟨Z2859,(R Z6921 u83 83),Z2859,Z2859⟩,⟨Z3767,(R Z7811 u44 44),Z3767,Z3767⟩⟩,⟨⟨Z669,(R (R Z5725 u96 96) u106 106),Z669,Z669⟩,⟨Z2095,Z6535,Z2095,Z2095⟩,⟨(R u127 Z3162 127),(R Z7123 u44 44),(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4042 u124 124)⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5954 u68 68),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2352,(R (R Z6676 u44 44) u110 110),Z2352,Z2352⟩,⟨Z3317,(R Z7255 u82 82),Z3317,Z3317⟩,(R Z4468 u91 91)⟩⟩,⟨⟨⟨Z159,(R (R Z4991 u76 76) u96 96),Z159,Z159⟩,⟨Z1504,Z6119,Z1504,Z1504⟩,⟨Z2655,(R Z6842 u68 68),Z2655,Z2655⟩,⟨Z3618,(R Z7694 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5361 u22 22) u86 86) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1846,(R Z6256 u83 83),Z1846,Z1846⟩,⟨(R u49 Z2932 49),Z6991,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3826,(R (R Z7845 u44 44) u110 110),Z3826,Z3826⟩⟩,⟨⟨Z696,(R Z5770 u106 106),Z696,Z696⟩,⟨Z2144,Z6563,Z2144,Z2144⟩,⟨Z3199,(R Z7149 u116 116),Z3199,Z3199⟩,(R (R Z4126 u22 22) u86 86)⟩,⟨⟨(R Z1045 u22 22),(R Z5995 u68 68),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6700 u110 110),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3372,(R (R Z7286 u44 44) u82 82),Z3372,Z3372⟩,Z4588⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4728,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z6030,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u49 Z2519 49),(R (R Z6732 u68 68) u83 83),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨Z3456,(R (R Z7359 u83 83) u116 116),Z3456,Z3456⟩⟩,⟨⟨Z247,(R (R (R Z5081 u22 22) u86 86) u106 106),Z247,Z247⟩,⟨(R Z1629 u28 28),(R Z6158 u116 116),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2739 113),(R (R Z6876 u44 44) u68 68),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,Z7740,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z524 15),(R (R (R Z5395 u22 22) u86 86) u124 124),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u102 Z1960 102),Z6328,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u90 Z2998 90),(R Z7032 u110 110),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3875⟩,⟨⟨(R u79 Z742 79),(R Z5844 u106 106),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2236,Z6608,Z2236,Z2236⟩,⟨(R u63 Z3247 63),(R (R (R Z7185 u82 82) u83 83) u116 116),(R u63 Z3247 63),(R u63 Z3247 63)⟩,(R (R (R Z4272 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4795 u22 22) u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1321 90),Z6066,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2538 113),(R (R (R Z6759 u44 44) u68 68) u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,Z7434,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z318 15),Z5168,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R Z1737 u38 38),(R Z6196 u82 82),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u63 Z2814 63),Z6899,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3746,Z7774,Z3746,Z3746⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z5598 u91 91) u96 96),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u104 (R u102 Z2060 102) 104),(R Z6436 u110 110),(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z3124,(R Z7060 u83 83),Z3124,Z3124⟩,Z4002⟩,⟨⟨(R u15 Z762 15),Z5895,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2303,(R Z6656 u44 44),Z2303,Z2303⟩,⟨(R u63 Z3267 63),(R Z7242 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩,(R (R (R Z4308 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),(R Z4920 u76 76),(R (R Z87 u68 68) u82 82),(R (R Z87 u68 68) u82 82)⟩,⟨Z1471,Z6095,Z1471,Z1471⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6817 u68 68),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3578,(R (R Z7623 u44 44) u110 110),Z3578,Z3578⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z5342 u22 22) u86 86) u91 91),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1812,(R (R Z6223 u82 82) u116 116),Z1812,Z1812⟩,⟨(R Z2881 u24 24),(R Z6930 u83 83),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3774,(R Z7815 u116 116),Z3774,Z3774⟩⟩,⟨⟨Z679,(R (R Z5734 u96 96) u106 106),Z679,Z679⟩,⟨Z2108,Z6546,Z2108,Z2108⟩,⟨Z3175,Z7128,Z3175,Z3175⟩,(R (R (R Z4059 u22 22) u76 76) u86 86)⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z5960 u68 68),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨Z2360,(R Z6682 u44 44),Z2360,Z2360⟩,⟨Z3321,(R (R Z7262 u82 82) u116 116),Z3321,Z3321⟩,(R Z4488 u106 106)⟩⟩,⟨⟨⟨Z194,(R (R Z5008 u76 76) u96 96),Z194,Z194⟩,⟨(R (R Z1522 u22 22) u26 26),Z6131,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R Z2670 u20 20),(R Z6846 u68 68),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3633,(R Z7707 u44 44),Z3633,Z3633⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5366 u22 22) u86 86) u96 96) u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1885,(R Z6264 u83 83),Z1885,Z1885⟩,⟨(R u113 Z2947 113),(R Z6998 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3831,(R (R Z7849 u110 110) u116 116),Z3831,Z3831⟩⟩,⟨⟨Z708,Z5785,Z708,Z708⟩,⟨Z2154,Z6568,Z2154,Z2154⟩,⟨Z3212,(R Z7160 u116 116),Z3212,Z3212⟩,Z4144⟩,⟨⟨Z1064,(R Z6007 u68 68),Z1064,Z1064⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6706 u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3394,(R (R Z7290 u82 82) u116 116),Z3394,Z3394⟩,Z4638⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4744 u76 76) u106 106),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1247,(R Z6035 u82 82),Z1247,Z1247⟩,⟨(R u113 Z2526 113),(R Z6739 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3464,(R Z7368 u83 83),Z3464,Z3464⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R (R Z5086 u22 22) u86 86) u124 124),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6164,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2753,(R (R Z6880 u68 68) u110 110),Z2753,Z2753⟩,⟨Z3697,(R Z7755 u110 110),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z556 79),(R (R (R (R Z5401 u22 22) u86 86) u106 106) u124 124),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u102 Z1969 102),(R Z6336 u110 110),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u63 Z3024 63),Z7036,(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3881⟩,⟨⟨(R u79 Z746 79),(R (R Z5848 u106 106) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2241,(R Z6614 u110 110),Z2241,Z2241⟩,⟨(R u127 Z3251 127),(R Z7216 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R (R Z4282 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4855 u96 96),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z6078,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨(R u49 Z2543 49),(R (R Z6763 u68 68) u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,(R Z7450 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5176 u106 106) u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1765,(R Z6204 u82 82),Z1765,Z1765⟩,⟨(R u63 Z2826 63),(R Z6906 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3758,(R Z7792 u110 110),Z3758,Z3758⟩⟩,⟨⟨(R u79 Z646 79),(R (R (R Z5606 u91 91) u96 96) u124 124),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6495,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨(R u63 Z3128 63),(R Z7066 u83 83),(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4010⟩,⟨⟨(R u15 Z766 15),Z5922,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2340,(R Z6663 u116 116),Z2340,Z2340⟩,⟨(R u63 Z3271 63),(R Z7246 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R Z4422 u91 91)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z4944 u22 22) u76 76) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1490,(R Z6103 u82 82),Z1490,Z1490⟩,⟨(R u49 Z2597 49),(R Z6833 u68 68),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3595,(R Z7630 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z421 1),(R (R (R (R Z5350 u22 22) u86 86) u91 91) u124 124),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨Z1817,(R Z6228 u82 82),Z1817,Z1817⟩,⟨Z2912,(R Z6967 u110 110),Z2912,Z2912⟩,⟨Z3808,(R Z7836 u44 44),Z3808,Z3808⟩⟩,⟨⟨Z686,(R Z5743 u96 96),Z686,Z686⟩,⟨(R Z2130 u106 106),(R Z6552 u44 44),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3186,(R Z7133 u110 110),Z3186,Z3186⟩,(R Z4084 u76 76)⟩,⟨⟨Z934,(R (R Z5966 u68 68) u83 83),Z934,Z934⟩,⟨(R Z2369 u38 38),(R Z6688 u44 44),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨Z3326,(R (R Z7268 u82 82) u110 110),Z3326,Z3326⟩,(R Z4506 u124 124)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5033 u76 76),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1536,Z6138,Z1536,Z1536⟩,⟨(R u49 Z2705 49),(R Z6854 u68 68),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3641,(R (R Z7723 u44 44) u110 110),Z3641,Z3641⟩⟩,⟨⟨Z472,(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),Z472,Z472⟩,⟨(R Z1894 u38 38),(R (R Z6276 u44 44) u83 83),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2956 113),(R Z7011 u44 44),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3848⟩,⟨⟨(R Z720 u110 110),(R Z5819 u106 106),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z2189,(R Z6582 u44 44),Z2189,Z2189⟩,⟨(R Z3224 u110 110),(R Z7166 u44 44),(R Z3224 u110 110),(R Z3224 u110 110)⟩,(R Z4164 u106 106)⟩,⟨⟨(R Z1074 u86 86),(R (R Z6012 u44 44) u68 68),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6713 u68 68),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3412,(R (R Z7302 u44 44) u83 83),Z3412,Z3412⟩,(R Z4653 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4761 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1260 u26 26),Z6043,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2530 113),(R (R Z6744 u68 68) u110 110),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R Z7376 u83 83),Z3489,Z3489⟩⟩,⟨⟨(R u102 Z288 102),(R Z5144 u96 96),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6172 u82 82) u83 83),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z6884 u82 82),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3706,(R (R Z7760 u44 44) u116 116),Z3706,Z3706⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R (R Z5409 u22 22) u86 86),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1990,Z6410,Z1990,Z1990⟩,⟨(R (R Z3068 u91 91) u124 124),(R Z7044 u82 82),(R (R Z3068 u91 91) u124 124),(R (R Z3068 u91 91) u124 124)⟩,Z3885⟩,⟨⟨(R u79 Z750 79),Z5863,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6619 u116 116),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3255 127),(R (R Z7222 u44 44) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R (R Z4290 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4885 u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1356,(R Z6083 u44 44),Z1356,Z1356⟩,⟨(R u49 Z2547 49),(R Z6784 u68 68),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3539,(R Z7585 u116 116),Z3539,Z3539⟩⟩,⟨⟨Z364,Z5189,Z364,Z364⟩,⟨Z1787,(R (R Z6213 u44 44) u82 82),Z1787,Z1787⟩,⟨(R u127 Z2849 127),(R (R Z6913 u82 82) u110 110),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3762,(R Z7804 u110 110),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5656 u96 96) u106 106),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 Z2081 104),(R Z6514 u44 44),(R u104 Z2081 104),(R u104 Z2081 104)⟩,⟨(R u127 Z3151 127),Z7099,(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R Z4024 u106 106)⟩,⟨⟨(R u79 Z788 79),(R Z5934 u44 44),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z2345 u110 110),Z6670,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨(R u127 Z3292 127),(R Z7251 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩,(R (R Z4444 u91 91) u106 106)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1496,(R Z6108 u83 83),Z1496,Z1496⟩,⟨(R u49 Z2610 49),(R Z6837 u68 68),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3614,Z7689,Z3614,Z3614⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5355 u22 22) u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1828,(R Z6234 u83 83),Z1828,Z1828⟩,⟨(R u49 Z2921 49),(R Z6987 u44 44),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3816,(R Z7840 u116 116),Z3816,Z3816⟩⟩,⟨⟨Z691,Z5762,Z691,Z691⟩,⟨Z2135,(R Z6557 u116 116),Z2135,Z2135⟩,⟨Z3195,(R Z7141 u110 110),Z3195,Z3195⟩,(R Z4108 u76 76)⟩,⟨⟨(R Z941 u20 20),(R Z5986 u68 68),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2401,(R Z6695 u110 110),Z2401,Z2401⟩,⟨Z3352,(R Z7282 u82 82),Z3352,Z3352⟩,(R Z4564 u106 106)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z5051 u76 76),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6147,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2717 49),(R Z6862 u68 68),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3649,(R Z7728 u110 110),Z3649,Z3649⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z5377 u22 22) u86 86),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u102 Z1905 102),(R Z6290 u83 83),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2968,(R Z7023 u110 110),Z2968,Z2968⟩,Z3860⟩,⟨⟨(R u15 Z726 15),Z5823,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z2212 u44 44),(R Z6588 u110 110),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3229 u110 110),(R Z7170 u116 116),(R Z3229 u110 110),(R Z3229 u110 110)⟩,(R (R Z4255 u22 22) u86 86)⟩,⟨⟨Z1142,(R (R Z6018 u68 68) u116 116),Z1142,Z1142⟩,⟨(R u104 Z2500 104),(R Z6722 u68 68),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨Z3432,(R Z7330 u83 83),Z3432,Z3432⟩,(R Z4664 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4708,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u88 Z1165 88),(R Z6026 u68 68),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u49 Z2514 49),(R Z6729 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3446,(R Z7354 u83 83),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z238 65),(R (R (R Z5077 u22 22) u86 86) u96 96),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6154 u110 110),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2731 113),(R Z6873 u68 68),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3665,(R Z7737 u110 110),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z513 15),(R (R (R Z5390 u22 22) u86 86) u106 106),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),Z6311,(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R Z2989 u26 26),(R Z7029 u44 44),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3868⟩,⟨⟨(R u15 Z737 15),(R Z5838 u106 106),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2223,Z6596,Z2223,Z2223⟩,⟨(R u63 Z3241 63),(R (R Z7179 u82 82) u83 83),(R u63 Z3241 63),(R u63 Z3241 63)⟩,(R (R Z4267 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4789 u22 22) u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u92 (R u90 Z1317 90) 92),Z6062,(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨(R u113 Z2535 113),(R (R Z6753 u68 68) u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R (R (R Z7392 u83 83) u110 110) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z309 15),Z5156,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1734 u38 38),(R Z6190 u82 82),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u102 Z2796 102),Z6895,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3741,(R Z7766 u116 116),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5415 u22 22) u86 86) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 (R u102 Z2057 102) 104),(R Z6432 u44 44),(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7051 u82 82),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R (R Z3986 u22 22) u86 86)⟩,⟨⟨(R u15 Z759 15),Z5883,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2300,Z6627,Z2300,Z2300⟩,⟨Z3264,(R Z7238 u82 82),Z3264,Z3264⟩,(R (R Z4302 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R (R Z4905 u22 22) u76 76) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1454,(R Z6090 u116 116),Z1454,Z1454⟩,⟨(R u113 Z2572 113),(R (R Z6814 u68 68) u110 110),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3572,(R Z7602 u116 116),Z3572,Z3572⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z5323 u22 22) u86 86),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1800,(R (R Z6219 u82 82) u110 110),Z1800,Z1800⟩,⟨Z2860,(R Z6922 u83 83),Z2860,Z2860⟩,⟨Z3769,(R (R Z7812 u110 110) u116 116),Z3769,Z3769⟩⟩,⟨⟨Z671,(R Z5728 u96 96),Z671,Z671⟩,⟨Z2096,Z6538,Z2096,Z2096⟩,⟨(R u127 Z3163 127),(R Z7124 u110 110),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4048⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5955 u68 68),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2354,(R (R Z6678 u44 44) u116 116),Z2354,Z2354⟩,⟨Z3318,(R Z7256 u82 82),Z3318,Z3318⟩,(R Z4470 u96 96)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5000 u76 76) u124 124),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1510,Z6120,Z1510,Z1510⟩,⟨Z2661,(R (R Z6843 u44 44) u68 68),Z2661,Z2661⟩,⟨Z3619,Z7695,Z3619,Z3619⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5362 u22 22) u86 86),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u104 Z1849 104),(R Z6258 u83 83),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u113 Z2940 113),Z6992,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3828,(R (R Z7846 u44 44) u116 116),Z3828,Z3828⟩⟩,⟨⟨Z697,(R Z5773 u106 106),Z697,Z697⟩,⟨Z2145,Z6564,Z2145,Z2145⟩,⟨Z3200,Z7151,Z3200,Z3200⟩,(R (R Z4128 u22 22) u86 86)⟩,⟨⟨(R Z1046 u22 22),(R Z5998 u68 68),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6702 u116 116),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3375,(R (R (R Z7287 u82 82) u110 110) u116 116),Z3375,Z3375⟩,(R Z4624 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4733 u76 76),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z6031,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u49 Z2520 49),(R Z6735 u68 68),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3458,(R Z7360 u83 83),Z3458,Z3458⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z5083 u22 22) u86 86),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R Z1630 u24 24),(R Z6159 u116 116),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2743 113),(R (R Z6877 u44 44) u68 68),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,(R Z7744 u110 110),Z3680,Z3680⟩⟩,⟨⟨(R u15 Z525 15),(R (R (R Z5398 u22 22) u86 86) u106 106),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6330 u44 44),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u90 Z3009 90),(R Z7033 u110 110),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3878⟩,⟨⟨(R u79 Z743 79),(R (R Z5845 u106 106) u124 124),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2237,(R Z6610 u44 44),Z2237,Z2237⟩,⟨(R u127 Z3248 127),(R (R Z7186 u82 82) u83 83),(R u127 Z3248 127),(R u127 Z3248 127)⟩,(R (R Z4274 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4797 u22 22) u86 86) u124 124),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1324 90),Z6067,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2540 113),(R (R (R Z6760 u68 68) u82 82) u110 110),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,Z7444,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z320 15),(R Z5173 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u102 Z1750 102),(R Z6199 u82 82),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u63 Z2815 63),Z6900,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3747,(R Z7783 u110 110),Z3747,Z3747⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5600 u91 91) u96 96),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u104 Z2061 104),(R Z6438 u116 116),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u63 Z3125 63),(R Z7062 u83 83),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4004⟩,⟨⟨(R u15 Z763 15),Z5903,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z2304,(R Z6658 u110 110),Z2304,Z2304⟩,⟨(R u63 Z3268 63),(R (R Z7243 u44 44) u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R (R Z4310 u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,(R (R (R Z4940 u22 22) u76 76) u86 86),Z88,Z88⟩,⟨Z1478,Z6098,Z1478,Z1478⟩,⟨Z2594,(R Z6829 u68 68),Z2594,Z2594⟩,⟨Z3589,(R (R Z7627 u110 110) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5345 u22 22) u86 86) u91 91) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1813,(R Z6225 u82 82),Z1813,Z1813⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6931 u83 83),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3793,(R Z7816 u116 116),Z3793,Z3793⟩⟩,⟨⟨Z680,(R (R Z5735 u96 96) u106 106),Z680,Z680⟩,⟨Z2109,Z6547,Z2109,Z2109⟩,⟨Z3177,Z7129,Z3177,Z3177⟩,(R (R Z4072 u76 76) u91 91)⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R (R Z5962 u68 68) u82 82),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z2361,(R Z6683 u44 44),Z2361,Z2361⟩,⟨Z3323,(R Z7263 u82 82),Z3323,Z3323⟩,Z4496⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5009 u76 76) u96 96),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1525 u22 22) u26 26),Z6132,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R Z2671 u20 20),(R Z6847 u68 68),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3635,(R Z7709 u116 116),Z3635,Z3635⟩⟩,⟨⟨Z455,(R (R (R Z5368 u22 22) u86 86) u96 96),Z455,Z455⟩,⟨Z1887,(R Z6270 u83 83),Z1887,Z1887⟩,⟨(R u113 Z2952 113),Z7000,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3832,(R (R Z7850 u110 110) u116 116),Z3832,Z3832⟩⟩,⟨⟨Z714,(R Z5788 u124 124),Z714,Z714⟩,⟨Z2155,Z6571,Z2155,Z2155⟩,⟨Z3214,Z7162,Z3214,Z3214⟩,Z4149⟩,⟨⟨(R Z1070 u86 86),(R Z6008 u68 68),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2454,(R Z6707 u116 116),Z2454,Z2454⟩,⟨Z3395,(R (R Z7291 u82 82) u116 116),Z3395,Z3395⟩,Z4640⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4747 u76 76),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1248,(R Z6038 u83 83),Z1248,Z1248⟩,⟨(R u113 Z2527 113),(R Z6740 u68 68),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,(R (R Z7372 u44 44) u83 83),Z3465,Z3465⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R Z5117 u91 91),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6166,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2755,(R (R Z6881 u68 68) u116 116),Z2755,Z2755⟩,⟨Z3699,(R Z7756 u116 116),Z3699,Z3699⟩⟩,⟨⟨Z567,(R (R (R Z5402 u22 22) u86 86) u106 106),Z567,Z567⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6338 u116 116),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u63 Z3025 63),(R (R Z7037 u82 82) u83 83),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3882⟩,⟨⟨(R u79 Z747 79),(R Z5849 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2273,(R Z6615 u110 110),Z2273,Z2273⟩,⟨(R u127 Z3252 127),(R Z7217 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R (R Z4283 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4856 u96 96),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1333 90),Z6079,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u49 Z2544 49),(R (R (R Z6775 u68 68) u83 83) u110 110),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3524,(R Z7458 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z349,(R Z5177 u106 106),Z349,Z349⟩,⟨Z1770,(R Z6210 u82 82),Z1770,Z1770⟩,⟨Z2829,(R Z6907 u82 82),Z2829,Z2829⟩,⟨Z3759,(R Z7793 u110 110),Z3759,Z3759⟩⟩,⟨⟨(R u79 Z647 79),(R Z5611 u91 91),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u104 (R u102 Z2070 102) 104),Z6496,(R u104 (R u102 Z2070 102) 104),(R u104 (R u102 Z2070 102) 104)⟩,⟨(R u63 Z3138 63),(R Z7067 u83 83),(R u63 Z3138 63),(R u63 Z3138 63)⟩,Z4012⟩,⟨⟨(R u15 Z767 15),Z5923,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2342 u110 110),Z6666,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨(R u63 Z3272 63),(R Z7247 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩,(R Z4424 u91 91)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R (R (R Z4945 u22 22) u76 76) u86 86) u106 106),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1491,(R Z6104 u82 82),Z1491,Z1491⟩,⟨(R u49 Z2598 49),(R (R Z6834 u44 44) u68 68),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3602,(R Z7631 u116 116),Z3602,Z3602⟩⟩,⟨⟨(R u1 Z423 1),(R (R (R Z5351 u22 22) u86 86) u91 91),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1818,(R Z6230 u82 82),Z1818,Z1818⟩,⟨(R u49 Z2914 49),Z6970,(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3810,(R (R Z7837 u110 110) u116 116),Z3810,Z3810⟩⟩,⟨⟨Z688,(R Z5747 u96 96),Z688,Z688⟩,⟨(R Z2131 u106 106),(R Z6554 u110 110),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3188,(R Z7134 u116 116),Z3188,Z3188⟩,(R Z4092 u76 76)⟩,⟨⟨Z935,(R (R Z5968 u68 68) u83 83),Z935,Z935⟩,⟨(R Z2370 u38 38),(R (R Z6690 u110 110) u116 116),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3327,(R Z7271 u82 82),Z3327,Z3327⟩,(R Z4542 u96 96)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5038 u76 76) u106 106),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1545 90),Z6139,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2706 49),(R Z6855 u68 68),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,(R (R Z7724 u44 44) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R Z5372 u22 22) u86 86) u96 96),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1896 u38 38),(R (R Z6278 u83 83) u110 110),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2958 113),(R Z7012 u110 110),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3849⟩,⟨⟨(R Z721 u110 110),(R Z5820 u106 106),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z2203,(R Z6583 u44 44),Z2203,Z2203⟩,⟨(R Z3226 u110 110),(R (R Z7167 u110 110) u116 116),(R Z3226 u110 110),(R Z3226 u110 110)⟩,Z4172⟩,⟨⟨Z1075,(R (R Z6014 u68 68) u110 110),Z1075,Z1075⟩,⟨(R u104 Z2497 104),(R (R Z6714 u68 68) u82 82),(R u104 Z2497 104),(R u104 Z2497 104)⟩,⟨Z3417,(R Z7322 u83 83),Z3417,Z3417⟩,(R Z4656 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4767,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1267 90),Z6050,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2531 113),(R (R Z6745 u68 68) u116 116),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,(R Z7387 u83 83),Z3491,Z3491⟩⟩,⟨⟨(R u102 Z291 102),(R Z5147 u96 96),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6174 u82 82),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6888,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3710,(R Z7761 u44 44),Z3710,Z3710⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R (R Z5411 u22 22) u86 86),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z2001 u40 40),Z6412,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3073,(R Z7047 u82 82),Z3073,Z3073⟩,Z3886⟩,⟨⟨(R u79 Z751 79),Z5865,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z6622,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3256 127),(R (R Z7223 u82 82) u110 110),(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R Z4294 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4886 u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1364 u28 28),(R Z6084 u44 44),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2548 49),(R (R Z6790 u68 68) u116 116),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3540,Z7586,Z3540,Z3540⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z5192 u124 124),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1788,(R (R Z6214 u44 44) u82 82),Z1788,Z1788⟩,⟨(R u127 Z2850 127),(R (R Z6914 u82 82) u116 116),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3763,Z7806,Z3763,Z3763⟩⟩,⟨⟨(R u79 Z658 79),(R Z5692 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z2083,(R Z6522 u116 116),Z2083,Z2083⟩,⟨(R u127 Z3152 127),(R Z7103 u110 110),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4032⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5935 u44 44),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2347,Z6672,Z2347,Z2347⟩,⟨(R u127 Z3293 127),(R (R Z7252 u44 44) u82 82),(R u127 Z3293 127),(R u127 Z3293 127)⟩,(R Z4452 u91 91)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4951 u22 22) u76 76) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1497,Z6110,Z1497,Z1497⟩,⟨(R u113 Z2632 113),(R Z6838 u68 68),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3615,Z7691,Z3615,Z3615⟩⟩,⟨⟨(R u65 Z437 65),(R (R (R Z5356 u22 22) u86 86) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1834,(R Z6242 u83 83),Z1834,Z1834⟩,⟨(R u49 Z2927 49),(R Z6988 u110 110),(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3817,(R Z7841 u116 116),Z3817,Z3817⟩⟩,⟨⟨Z692,Z5763,Z692,Z692⟩,⟨Z2141,(R Z6558 u116 116),Z2141,Z2141⟩,⟨Z3196,(R Z7142 u116 116),Z3196,Z3196⟩,(R Z4110 u76 76)⟩,⟨⟨Z1023,(R Z5990 u68 68),Z1023,Z1023⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6697 u110 110),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3353,(R (R (R Z7283 u44 44) u82 82) u110 110),Z3353,Z3353⟩,Z4572⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z5052 u76 76) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6148,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2718 49),(R (R Z6869 u44 44) u68 68),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3651,(R Z7730 u116 116),Z3651,Z3651⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z5378 u22 22) u86 86),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u102 Z1906 102),(R Z6292 u83 83),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2971,Z7025,Z2971,Z2971⟩,Z3861⟩,⟨⟨(R u15 Z727 15),Z5824,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z2214 u44 44),(R Z6590 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3233 63),(R Z7171 u116 116),(R u63 Z3233 63),(R u63 Z3233 63)⟩,(R (R (R Z4262 u22 22) u86 86) u91 91)⟩,⟨⟨Z1148,(R (R Z6019 u68 68) u116 116),Z1148,Z1148⟩,⟨(R Z2503 u110 110),(R Z6723 u68 68),(R Z2503 u110 110),(R Z2503 u110 110)⟩,⟨Z3434,(R Z7343 u83 83),Z3434,Z3434⟩,(R Z4672 u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4720,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1181 u83 83),(R Z6027 u68 68),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u49 Z2515 49),(R Z6730 u68 68),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3451,(R Z7356 u83 83),Z3451,Z3451⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z5078 u22 22) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z6155 u110 110),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨(R u113 Z2732 113),(R (R (R Z6874 u44 44) u68 68) u110 110),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3666,(R Z7738 u116 116),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z5392 u22 22) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),Z6312,(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R Z2990 u26 26),(R Z7030 u44 44),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3873⟩,⟨⟨(R u15 Z739 15),(R Z5839 u106 106),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2224,Z6606,Z2224,Z2224⟩,⟨(R u63 Z3242 63),(R (R (R Z7183 u44 44) u82 82) u83 83),(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R (R Z4270 u22 22) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z4792 u22 22) u86 86) u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u92 (R u90 Z1318 90) 92),Z6063,(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R u113 Z2536 113),(R (R Z6754 u68 68) u82 82),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,(R (R Z7393 u83 83) u110 110),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z314 15),(R Z5165 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R Z1735 u38 38),(R Z6194 u82 82),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R Z2801 u86 86),(R Z6896 u44 44),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3742,(R Z7767 u116 116),Z3742,Z3742⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5416 u22 22) u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 (R u102 Z2058 102) 104),(R Z6433 u110 110),(R u104 (R u102 Z2058 102) 104),(R u104 (R u102 Z2058 102) 104)⟩,⟨(R (R Z3096 u28 28) u44 44),(R Z7052 u82 82),(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R (R Z3987 u22 22) u86 86)⟩,⟨⟨(R u15 Z760 15),(R Z5886 u82 82),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2301,Z6628,Z2301,Z2301⟩,⟨(R u63 Z3265 63),(R Z7239 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R (R Z4306 u22 22) u86 86) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4910 u76 76) u96 96),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1464,(R Z6091 u116 116),Z1464,Z1464⟩,⟨(R u113 Z2573 113),(R (R Z6815 u68 68) u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3575,(R Z7608 u110 110),Z3575,Z3575⟩⟩,⟨⟨Z406,(R (R (R Z5340 u22 22) u86 86) u91 91),Z406,Z406⟩,⟨Z1808,(R (R Z6220 u82 82) u110 110),Z1808,Z1808⟩,⟨Z2870,(R (R Z6927 u44 44) u83 83),Z2870,Z2870⟩,⟨Z3771,(R Z7813 u110 110),Z3771,Z3771⟩⟩,⟨⟨Z676,(R (R Z5732 u96 96) u106 106),Z676,Z676⟩,⟨Z2104,Z6539,Z2104,Z2104⟩,⟨(R u127 Z3164 127),(R Z7125 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4052 u76 76)⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5958 u68 68),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2355,(R (R Z6679 u44 44) u116 116),Z2355,Z2355⟩,⟨Z3319,(R (R Z7260 u44 44) u82 82),Z3319,Z3319⟩,Z4476⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z5001 u76 76),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1516,Z6126,Z1516,Z1516⟩,⟨Z2664,(R (R Z6844 u68 68) u110 110),Z2664,Z2664⟩,⟨Z3620,Z7696,Z3620,Z3620⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5363 u22 22) u86 86) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u104 Z1855 104),(R Z6260 u83 83),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u113 Z2943 113),(R Z6996 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3829,(R (R Z7847 u44 44) u116 116),Z3829,Z3829⟩⟩,⟨⟨Z702,Z5775,Z702,Z702⟩,⟨Z2146,Z6566,Z2146,Z2146⟩,⟨Z3201,(R Z7158 u44 44),Z3201,Z3201⟩,Z4132⟩,⟨⟨(R Z1048 u22 22),(R Z5999 u68 68),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6703 u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3378,(R (R Z7288 u82 82) u110 110),Z3378,Z3378⟩,Z4632⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4735 u22 22) u76 76) u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),Z6032,(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u49 Z2524 49),(R Z6737 u68 68),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R Z7361 u83 83),Z3460,Z3460⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z5084 u22 22) u86 86),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨(R (R Z1631 u24 24) u28 28),Z6162,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨(R u113 Z2744 113),(R (R (R Z6878 u68 68) u110 110) u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3686,(R Z7745 u116 116),Z3686,Z3686⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z5399 u22 22) u86 86) u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6334 u110 110),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7034 u116 116),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩,Z3879⟩,⟨⟨(R u79 Z744 79),(R Z5846 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2238,(R Z6611 u44 44),Z2238,Z2238⟩,⟨(R u127 Z3249 127),(R (R Z7187 u82 82) u83 83),(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R (R Z4275 u22 22) u86 86)⟩⟩,⟨⟨⟨Z35,(R (R Z4798 u22 22) u86 86),Z35,Z35⟩,⟨(R u92 (R u90 Z1326 90) 92),Z6070,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨Z2541,(R (R (R Z6761 u68 68) u82 82) u116 116),Z2541,Z2541⟩,⟨Z3517,Z7445,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z340 79),(R Z5174 u106 106),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u102 Z1757 102),(R Z6202 u82 82),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u63 Z2820 63),(R (R Z6901 u82 82) u83 83),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3749,(R (R Z7788 u44 44) u116 116),Z3749,Z3749⟩⟩,⟨⟨Z643,(R (R (R Z5601 u91 91) u96 96) u106 106),Z643,Z643⟩,⟨(R u104 (R u102 Z2067 102) 104),Z6442,(R u104 (R u102 Z2067 102) 104),(R u104 (R u102 Z2067 102) 104)⟩,⟨(R u63 Z3126 63),(R (R Z7063 u44 44) u83 83),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4006 u96 96)⟩,⟨⟨(R u15 Z764 15),Z5914,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z2318,(R Z6659 u110 110),Z2318,Z2318⟩,⟨(R u63 Z3269 63),(R (R Z7244 u82 82) u110 110),(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R (R Z4312 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1481,Z6099,Z1481,Z1481⟩,⟨(R u49 Z2595 49),(R Z6830 u68 68),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3591,(R Z7628 u110 110),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R Z5348 u22 22) u86 86) u91 91),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1814,(R Z6226 u82 82),Z1814,Z1814⟩,⟨(R (R Z2884 u24 24) u40 40),Z6960,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,⟨Z3794,Z7817,Z3794,Z3794⟩⟩,⟨⟨Z682,(R (R (R Z5736 u96 96) u106 106) u124 124),Z682,Z682⟩,⟨Z2122,Z6548,Z2122,Z2122⟩,⟨Z3182,Z7131,Z3182,Z3182⟩,(R Z4074 u76 76)⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z5963 u68 68) u82 82),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨Z2364,(R Z6684 u44 44),Z2364,Z2364⟩,⟨Z3324,(R Z7264 u82 82),Z3324,Z3324⟩,Z4500⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5014 u76 76) u106 106),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R (R Z1526 u22 22) u26 26),Z6135,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨Z2700,(R (R Z6851 u44 44) u68 68),Z2700,Z2700⟩,⟨Z3637,(R Z7718 u44 44),Z3637,Z3637⟩⟩,⟨⟨Z459,(R (R (R Z5369 u22 22) u86 86) u96 96),Z459,Z459⟩,⟨(R Z1892 u38 38),(R Z6272 u83 83),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2953 113),(R Z7006 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3845,(R Z7852 u116 116),Z3845,Z3845⟩⟩,⟨⟨Z718,(R Z5817 u106 106),Z718,Z718⟩,⟨Z2156,Z6572,Z2156,Z2156⟩,⟨Z3218,(R (R Z7163 u44 44) u110 110),Z3218,Z3218⟩,Z4152⟩,⟨⟨(R Z1071 u86 86),(R (R Z6010 u44 44) u68 68),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R (R Z2475 u40 40) u44 44),Z6710,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3397,(R Z7292 u82 82),Z3397,Z3397⟩,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4752 u22 22) u86 86),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1256 u26 26),(R Z6040 u83 83),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u113 Z2528 113),(R Z6742 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,(R (R Z7373 u83 83) u110 110),Z3467,Z3467⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R Z5138 u96 96),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6168,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2775 u22 22),(R (R Z6882 u68 68) u116 116),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3701,Z7758,Z3701,Z3701⟩⟩,⟨⟨Z576,(R (R Z5404 u22 22) u86 86),Z576,Z576⟩,⟨Z1977,Z6344,Z1977,Z1977⟩,⟨(R u127 Z3056 127),(R Z7042 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3883⟩,⟨⟨(R u79 Z748 79),(R (R Z5850 u106 106) u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6616 u110 110),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3253 127),(R Z7218 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R (R (R Z4286 u22 22) u86 86) u106 106)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6080,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨(R u49 Z2545 49),(R (R (R Z6776 u68 68) u83 83) u116 116),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3536,(R Z7464 u110 110),Z3536,Z3536⟩⟩,⟨⟨Z353,Z5183,Z353,Z353⟩,⟨Z1783,(R Z6211 u82 82),Z1783,Z1783⟩,⟨(R u127 Z2846 127),(R Z6908 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3760,(R Z7794 u116 116),Z3760,Z3760⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z5635 u91 91) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u104 (R u102 Z2071 102) 104),Z6502,(R u104 (R u102 Z2071 102) 104),(R u104 (R u102 Z2071 102) 104)⟩,⟨(R u63 Z3139 63),Z7072,(R u63 Z3139 63),(R u63 Z3139 63)⟩,Z4018⟩,⟨⟨(R u15 Z768 15),Z5930,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2343 u110 110),Z6667,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨(R u63 Z3273 63),(R Z7248 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R Z4432 u91 91)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4948 u22 22) u76 76) u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1494,(R Z6106 u83 83),Z1494,Z1494⟩,⟨(R u49 Z2607 49),(R (R Z6835 u68 68) u110 110),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3604,Z7632,Z3604,Z3604⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z5352 u22 22) u86 86) u96 96),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1821,(R Z6231 u82 82),Z1821,Z1821⟩,⟨(R u49 Z2917 49),Z6982,(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3813,(R Z7838 u110 110),Z3813,Z3813⟩⟩,⟨⟨Z689,(R (R Z5750 u96 96) u124 124),Z689,Z689⟩,⟨(R Z2133 u106 106),(R Z6555 u110 110),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3192,Z7136,Z3192,Z3192⟩,(R (R Z4096 u76 76) u106 106)⟩,⟨⟨Z937,(R Z5970 u68 68),Z937,Z937⟩,⟨(R Z2372 u38 38),(R (R Z6691 u110 110) u116 116),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3328,(R (R Z7279 u82 82) u110 110),Z3328,Z3328⟩,(R Z4543 u96 96)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R (R Z5039 u76 76) u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R Z1550 u86 86) u96 96),Z6140,(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2707 49),(R (R Z6858 u44 44) u68 68),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R Z7725 u44 44),Z3644,Z3644⟩⟩,⟨⟨Z481,(R (R Z5374 u22 22) u86 86),Z481,Z481⟩,⟨Z1897,(R (R Z6280 u83 83) u110 110),Z1897,Z1897⟩,⟨Z2961,(R Z7013 u116 116),Z2961,Z2961⟩,Z3854⟩,⟨⟨(R Z722 u110 110),(R (R Z5821 u106 106) u124 124),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨Z2204,(R Z6584 u44 44),Z2204,Z2204⟩,⟨(R Z3227 u110 110),(R Z7168 u110 110),(R Z3227 u110 110),(R Z3227 u110 110)⟩,Z4176⟩,⟨⟨Z1129,(R (R Z6015 u68 68) u110 110),Z1129,Z1129⟩,⟨(R u104 Z2498 104),(R Z6720 u68 68),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3418,(R (R Z7327 u44 44) u83 83),Z3418,Z3418⟩,(R Z4657 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4786 u22 22) u86 86) u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u90 Z1268 90),Z6051,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2532 113),(R Z6746 u68 68),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,(R (R (R Z7388 u44 44) u83 83) u110 110),Z3493,Z3493⟩⟩,⟨⟨(R Z294 u86 86),Z5149,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6176 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6890,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3719,(R Z7762 u44 44),Z3719,Z3719⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R (R Z5412 u22 22) u86 86),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R Z2002 u40 40),Z6418,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3082,(R (R Z7048 u44 44) u82 82),Z3082,Z3082⟩,(R Z3974 u76 76)⟩,⟨⟨(R u79 Z754 79),(R Z5869 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z2293 u76 76) u124 124),Z6623,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3257 127),(R (R Z7224 u82 82) u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R (R Z4296 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4887 u106 106) u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1366 u28 28),(R Z6086 u110 110),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2549 49),(R Z6807 u68 68),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3542,(R Z7593 u110 110),Z3542,Z3542⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R (R (R Z5314 u22 22) u86 86) u91 91),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1789,(R (R Z6215 u44 44) u82 82),Z1789,Z1789⟩,⟨(R u127 Z2852 127),(R Z6915 u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3764,(R (R Z7808 u44 44) u110 110),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5710 u96 96) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z2084,Z6526,Z2084,Z2084⟩,⟨(R u127 Z3153 127),Z7118,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4038⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5939 u110 110),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2349,(R (R Z6674 u44 44) u110 110),Z2349,Z2349⟩,⟨(R u127 Z3298 127),(R (R Z7253 u82 82) u110 110),(R u127 Z3298 127),(R u127 Z3298 127)⟩,(R Z4456 u91 91)⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),(R Z4963 u76 76),(R (R Z139 u68 68) u83 83),(R (R Z139 u68 68) u83 83)⟩,⟨Z1500,Z6112,Z1500,Z1500⟩,⟨(R u113 Z2634 113),(R Z6839 u68 68),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3616,(R Z7692 u44 44),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5359 u22 22) u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1839 u40 40) u44 44),(R Z6250 u83 83),(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u49 Z2929 49),(R Z6989 u116 116),(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3820,(R (R (R Z7843 u44 44) u110 110) u116 116),Z3820,Z3820⟩⟩,⟨⟨Z694,Z5764,Z694,Z694⟩,⟨Z2142,(R Z6559 u116 116),Z2142,Z2142⟩,⟨Z3197,(R Z7147 u44 44),Z3197,Z3197⟩,(R Z4112 u76 76)⟩,⟨⟨Z1038,(R Z5991 u68 68),Z1038,Z1038⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6698 u110 110),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3357,(R (R (R Z7284 u44 44) u82 82) u116 116),Z3357,Z3357⟩,Z4574⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5056 u76 76) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z6150 u44 44),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2719 49),(R (R Z6870 u68 68) u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3658,(R Z7731 u116 116),Z3658,Z3658⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z5379 u22 22) u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1911,Z6298,Z1911,Z1911⟩,⟨Z2977,Z7026,Z2977,Z2977⟩,Z3863⟩,⟨⟨(R u15 Z730 15),Z5828,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2217,(R Z6591 u116 116),Z2217,Z2217⟩,⟨(R u63 Z3235 63),Z7172,(R u63 Z3235 63),(R u63 Z3235 63)⟩,(R (R (R Z4263 u22 22) u86 86) u91 91)⟩,⟨⟨(R Z1153 u24 24),(R Z6022 u68 68),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u49 Z2509 49),(R (R Z6726 u44 44) u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3437,(R (R Z7349 u83 83) u110 110),Z3437,Z3437⟩,Z4692⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21551 ok21551)
