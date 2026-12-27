import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s27945 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 1053944579064422562) (lf 8855446045267516456984) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 12322920488879339913230) (lf 1008926171352268890) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16577896691) (lf 9932832788) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624369291) (lf 105564055535644) (lf 13624369291) (lf 13624369291)) (node (lf 134702859460757) (lf 131953073193006) (lf 134702859460757) (lf 134702859460757)) (node (lf 1794139) (lf 1826854) (lf 1794139) (lf 1794139)) (node (lf 68727732019293) (lf 13153894438) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1220629) (lf 963882483530252364) (lf 1220629) (lf 1220629)) (node (lf 106115557187765) (lf 138554572243056) (lf 106115557187765) (lf 106115557187765)) (node (lf 140752589668512) (lf 1004423676470984774) (lf 140752589668512) (lf 140752589668512)) (node (lf 17248952545) (lf 990895278289256508) (lf 17248952545) (lf 17248952545))) (node (node (lf 221199) (lf 102264782405656) (lf 221199) (lf 221199)) (node (lf 1646665) (lf 981884782378696758) (lf 1646665) (lf 1646665)) (node (lf 16040943819) (lf 9002812825677532119052) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 1062970465587003480) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1597575) (lf 3506545) (lf 1597575) (lf 1597575)) (node (lf 12953444497) (lf 819754091852234780) (lf 12953444497) (lf 12953444497)) (node (lf 14698569875) (lf 9396019212) (lf 14698569875) (lf 14698569875)) (node (lf 13724918087124272316468) (lf 891810587452260388) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 112159850864778) (lf 12483584058) (lf 112159850864778) (lf 112159850864778)) (node (lf 135252682399922) (lf 109963377180726) (lf 135252682399922) (lf 135252682399922)) (node (lf 8191345281055680184474) (lf 1098983323848310826) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719037) (lf 129753781469226) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1237015) (lf 1080987068958376032) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 1008901982096457774) (lf 1564859) (lf 1564859)) (node (lf 1892515) (lf 14765514844) (lf 1892515) (lf 1892515)) (node (lf 3326221) (lf 9002920942854914785348) (lf 3326221) (lf 3326221))) (node (node (lf 1826967) (lf 8855220865286147522584) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 7600977398250670227520) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13429788193594314358860) (lf 882782499758440460) (lf 13429788193594314358860) (lf 13429788193594314358860)) (lf 3162443))) (node (node (node (lf 13221601413) (lf 3539325) (lf 13221601413) (lf 13221601413)) (node (lf 133603213615283) (lf 105561169854492) (lf 133603213615283) (lf 133603213615283)) (node (lf 134154513055892) (lf 1004410478975811604) (lf 134154513055892) (lf 134154513055892)) (node (lf 7986798647) (lf 990899676335603748) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222795) (lf 16912769148) (lf 11745222795) (lf 11745222795)) (node (lf 1405189058061565976) (lf 123158187999296) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 12839366271999406604316) (lf 1098983324385181746) (lf 12839366271999406604316) (lf 12839366271999406604316)) (node (lf 1007727) (lf 7748524321546269409330) (lf 1007727) (lf 1007727))) (node (node (lf 1253401) (lf 105562780467216) (lf 1253401) (lf 1253401)) (node (lf 1728707) (lf 9298023803242437673012) (lf 1728707) (lf 1728707)) (node (lf 7852564517) (lf 122610311200856) (lf 7852564517) (lf 7852564517)) (node (lf 3490079) (lf 9002920943954426413126) (lf 3490079) (lf 3490079))) (node (node (lf 12953329809) (lf 7600878297068635340824) (lf 12953329809) (lf 12953329809)) (node (lf 8634058124478159274122) (lf 8265105225299742343240) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211047) (lf 9002956940865608237068) (lf 7584211047) (lf 7584211047)) (lf 3342675))) (node (node (node (lf 1253521) (lf 878301993096364056) (lf 1253521) (lf 1253521)) (node (lf 29140480991253) (lf 119854821228572) (lf 29140480991253) (lf 29140480991253)) (node (lf 1108007568553853078) (lf 122609103093796) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 16375513124) (lf 2056315) (lf 2056315))) (node (node (lf 10805715085) (lf 963870386754863158) (lf 10805715085) (lf 10805715085)) (node (lf 9224227824150620029098) (lf 138552156323916) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 778331) (lf 13154115652) (lf 778331) (lf 778331)) (node (lf 1958079) (lf 882808888037507132) (lf 1958079) (lf 1958079))) (node (node (lf 33537051025429) (lf 963849493148254224) (lf 33537051025429) (lf 33537051025429)) (node (lf 98530627489893313900199942) (lf 9298239976024551850036) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 108807751488355205487820872) (lf 666609717644263436) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3162419) (lf 9003074068540780544074) (lf 3162419) (lf 3162419))) (node (node (lf 30239724199943) (lf 8043681219631762702360) (lf 30239724199943) (lf 30239724199943)) (node (lf 130306960629963) (lf 1008918474770874444) (lf 130306960629963) (lf 130306960629963)) (node (lf 70926084186217) (lf 97866467393556) (lf 70926084186217) (lf 70926084186217)) (lf 3342685)))) (node (node (node (node (lf 90119) (lf 3342697) (lf 90119) (lf 90119)) (node (lf 1433647) (lf 11677319196) (lf 1433647) (lf 1433647)) (node (lf 1071978770998050958) (lf 1135030259722158176) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880275) (lf 134150351650836) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944059559947) (lf 123156241842204) (lf 15944059559947) (lf 15944059559947)) (node (lf 1098981675319574676) (lf 102266661453876) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 50033349713947) (lf 129757338239014) (lf 50033349713947) (lf 50033349713947)) (node (lf 68726792364093) (lf 720934) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 10182836931263069331474) (lf 112163273244748) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 105565801365684) (lf 7084360467899201519662) (lf 105565801365684) (lf 105565801365684)) (node (lf 876647) (lf 1004418179181199434) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 990895279094595644) (lf 3162371) (lf 3162371))) (node (node (lf 86441664369572614215221262) (lf 113259898847256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57730333745221) (lf 1135007169977974838) (lf 57730333745221) (lf 57730333745221)) (node (lf 15772246187) (lf 103363488743436) (lf 15772246187) (lf 15772246187)) (lf 3547567))) (node (node (node (lf 1597587) (lf 3277173) (lf 1597587) (lf 1597587)) (node (lf 1974417) (lf 981883680853491740) (lf 1974417) (lf 1974417)) (node (lf 16443482323) (lf 1004423672578670604) (lf 16443482323) (lf 16443482323)) (node (lf 139104664576181) (lf 990889780730806308) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1140973575) (lf 13423370312) (lf 1140973575) (lf 1140973575)) (node (lf 3691421721) (lf 131953610063926) (lf 3691421721) (lf 3691421721)) (node (lf 1810525) (lf 1004410480989077554) (lf 1810525) (lf 1810525)) (node (lf 139104664527037) (lf 7231970451485188653106) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 5838675991) (lf 83572547584016) (lf 5838675991) (lf 5838675991)) (node (lf 11806492703664705601568) (lf 7600878312461798129716) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1990851) (lf 852063) (lf 1990851) (lf 1990851)) (node (lf 3522833) (lf 13154189380) (lf 3522833) (lf 3522833))) (node (node (lf 2214830105) (lf 7379508360984463310872) (lf 2214830105) (lf 2214830105)) (node (lf 129206509478091) (lf 8855355995265201438784) (lf 129206509478091) (lf 129206509478091)) (node (lf 139104396091621) (lf 9002902897670079692812) (lf 139104396091621) (lf 139104396091621)) (lf 3293515))) (node (node (node (lf 1171591) (lf 3473791) (lf 1171591) (lf 1171591)) (node (lf 8929061901273753084066) (lf 109959216431132) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 48934106587207) (lf 14966489108) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 13288128548) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 1008913530592428078) (lf 13892968591) (lf 13892968591)) (node (lf 67624059232299) (lf 112163608428616) (lf 67624059232299) (lf 67624059232299)) (node (lf 123709890977997) (lf 1004411581171810364) (lf 123709890977997) (lf 123709890977997)) (node (lf 115457138689183988937637950) (lf 11946098738) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10805780629) (lf 123154966773776) (lf 10805780629) (lf 10805780629)) (node (lf 97926681079912863791333380) (lf 8043681235024925491252) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 16443547845) (lf 134153237332056) (lf 16443547845) (lf 16443547845)) (node (lf 3227941) (lf 134153707094086) (lf 3227941) (lf 3227941))) (node (node (lf 1335331) (lf 7084387477402337886232) (lf 1335331) (lf 1335331)) (node (lf 42336231399437) (lf 981894677983346760) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 9003074034455920082956) (lf 7449731119) (lf 7449731119)) (lf 3211609))) (node (node (node (lf 900803498022584452) (lf 918841536568459288) (lf 900803498022584452) (lf 900803498022584452)) (node (lf 4094074901) (lf 131949449314332) (lf 4094074901) (lf 4094074901)) (node (lf 53332287348761) (lf 1826852) (lf 53332287348761) (lf 53332287348761)) (node (lf 16980599027) (lf 1098999263142838308) (lf 16980599027) (lf 16980599027))) (node (node (lf 5570207763) (lf 107214598504502) (lf 5570207763) (lf 5570207763)) (node (lf 1548349) (lf 138552290541646) (lf 1548349) (lf 1548349)) (node (lf 1827035) (lf 107764958036036) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 108864268189756) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237020685) (lf 819738698689249304) (lf 51129237020685) (lf 51129237020685)) (node (lf 127007486189767) (lf 7600923349557583544374) (lf 127007486189767) (lf 127007486189767)) (node (lf 13282196226605860044872) (lf 891789696731217932) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3211577) (lf 129756465823826) (lf 3211577) (lf 3211577))) (node (node (lf 10847144907794593103878) (lf 7896125281440327368728) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 121509793800333) (lf 963883578008715342) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657395039200723052) (lf 103364025614356) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260781) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11142328850567594852366) (lf 12885426204) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668972421186) (lf 1004384090159480844) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16309182643) (lf 1062930883168501780) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887797112474236461066) (lf 138551552344092) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 3691307031) (lf 113261777895476) (lf 3691307031) (lf 3691307031)) (node (lf 121510733439179) (lf 1004413778987139114) (lf 121510733439179) (lf 121510733439179)) (node (lf 114852675792889672121417788) (lf 16375513126) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 99516071190675) (lf 113262784872526) (lf 99516071190675) (lf 99516071190675)) (node (lf 138551150198964) (lf 7084369475098456277038) (lf 138551150198964) (lf 138551150198964)) (node (lf 1892581) (lf 1098989372571549770) (lf 1892581) (lf 1892581)) (node (lf 3285391) (lf 7748524331441874059332) (lf 3285391) (lf 3285391))) (node (node (lf 1564833) (lf 131951596797976) (lf 1564833) (lf 1564833)) (node (lf 13490503876) (lf 9298122885732774887482) (lf 13490503876) (lf 13490503876)) (node (lf 62129722712141) (lf 8707709956493916209164) (lf 62129722712141) (lf 62129722712141)) (lf 3260741))) (node (node (node (lf 4630618117) (lf 3424633) (lf 4630618117) (lf 4630618117)) (node (lf 32439284441139) (lf 1008906378532012060) (lf 32439284441139) (lf 32439284441139)) (node (lf 16443400341) (lf 1099000914021089292) (lf 16443400341) (lf 16443400341)) (node (lf 16980549813) (lf 945859281344233508) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301723147) (lf 14362632278) (lf 5301723147) (lf 5301723147)) (node (lf 8120623129) (lf 123157785346106) (lf 8120623129) (lf 8120623129)) (node (lf 68725718605901) (lf 14966734898) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445872513900345131196) (lf 7305793456577180106802) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 12282175639) (lf 7895891089861657165840) (lf 12282175639) (lf 12282175639)) (node (lf 1597507) (lf 7084387492795500675124) (lf 1597507) (lf 1597507)) (node (lf 7315726437) (lf 16376127604) (lf 7315726437) (lf 7315726437)) (node (lf 3326229) (lf 9002956971651933814852) (lf 3326229) (lf 3326229))) (node (node (lf 2214797329) (lf 8043591147639215128600) (lf 2214797329) (lf 2214797329)) (node (lf 129206375243915) (lf 9298122889031309770816) (lf 129206375243915) (lf 129206375243915)) (node (lf 9298240007368016167116) (lf 8707773006888699510796) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3457359))) (node (node (node (lf 13355901063) (lf 878300893047848976) (lf 13355901063) (lf 13355901063)) (node (lf 1482805) (lf 1008918473160097820) (lf 1482805) (lf 1482805)) (node (lf 103367511432038939215151126) (lf 1098983322371915796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528440295513) (lf 13556596772) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 149534722342924) (lf 900827139937992756) (lf 149534722342924) (lf 149534722342924)) (node (lf 103916399648939) (lf 13422755912) (lf 103916399648939) (lf 103916399648939)) (node (lf 139103053766861) (lf 1004418178241675324) (lf 139103053766861) (lf 139103053766861)) (node (lf 2105535) (lf 9002956961756329164850) (lf 2105535) (lf 2105535))) (node (node (lf 6107389979) (lf 7084369458605781860368) (lf 6107389979) (lf 6107389979)) (node (lf 15369576645) (lf 8265060178308352278580) (lf 15369576645) (lf 15369576645)) (node (lf 7047274535) (lf 129755190755432) (lf 7047274535) (lf 7047274535)) (node (lf 3162407) (lf 13556842570) (lf 3162407) (lf 3162407))) (node (node (lf 417827) (lf 7527136356769936703512) (lf 417827) (lf 417827)) (node (lf 59929625468997) (lf 1080973869785677896) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943823) (lf 81369766330388) (lf 16040943823) (lf 16040943823)) (lf 3391835))) (node (node (node (lf 5033517067) (lf 981891931351760920) (lf 5033517067) (lf 5033517067)) (node (lf 7852171285) (lf 102266258800686) (lf 7852171285) (lf 7852171285)) (node (lf 66526963769417) (lf 12818645028) (lf 66526963769417) (lf 66526963769417)) (node (lf 16846315739) (lf 846774590507466790) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013707411) (lf 1008913531397734458) (lf 12013707411) (lf 12013707411)) (node (lf 33539064504349) (lf 123159932829786) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450695256) (lf 107764958167108) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658034785) (lf 909830484728037436) (lf 8658034785) (lf 8658034785))) (node (node (lf 85837127537679366701088780) (lf 981868287690506264) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023109831) (lf 9298023804341949300790) (lf 127008023109831) (lf 127008023109831)) (node (lf 7315742763) (lf 990868890009763852) (lf 7315742763) (lf 7315742763)) (node (lf 3391803) (lf 15838576728) (lf 3391803) (lf 3391803))) (node (node (lf 10994520702000933650442) (lf 927825094175735832) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 990904631520952460) (lf 8265123247394833252438) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248952557) (lf 107762072190996) (lf 17248952557) (lf 17248952557)) (lf 3539297)))) (node (node (node (node (lf 1335429) (lf 3375473) (lf 1335429) (lf 1335429)) (node (lf 1071961176664260750) (lf 15033171996) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14698602707) (lf 1004410478438940684) (lf 14698602707) (lf 14698602707)) (node (lf 68727597867061) (lf 11408850980) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 112709673787525) (lf 12080930868) (lf 112709673787525) (lf 112709673787525)) (node (lf 65424633258007) (lf 131953475846196) (lf 65424633258007) (lf 65424633258007)) (node (lf 121510733373595) (lf 1004418177033715754) (lf 121510733373595) (lf 121510733373595)) (node (lf 139105067245757) (lf 882798991359115306) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10268876933) (lf 1135024766928781398) (lf 10268876933) (lf 10268876933)) (node (lf 516155) (lf 9298023799943902789678) (lf 516155) (lf 516155)) (node (lf 1876131) (lf 14966997074) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 909834882774548548) (lf 3350935) (lf 3350935))) (node (node (lf 1564827) (lf 6715398552731947221016) (lf 1564827) (lf 1564827)) (node (lf 58829979623499) (lf 8043681241621995257920) (lf 58829979623499) (lf 58829979623499)) (node (lf 13429788193594314408036) (lf 107761535320076) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3211591))) (node (node (node (lf 1155205) (lf 3375485) (lf 1155205) (lf 1155205)) (node (lf 102816619602099) (lf 1008908577555300380) (lf 102816619602099) (lf 102816619602099)) (node (lf 16443285653) (lf 1004400583371014164) (lf 16443285653) (lf 16443285653)) (node (lf 8121147507) (lf 891820483057057828) (lf 8121147507) (lf 8121147507))) (node (node (lf 9731956875) (lf 15033983072) (lf 9731956875) (lf 9731956875)) (node (lf 8120705049) (lf 109964048269376) (lf 8120705049) (lf 8120705049)) (node (lf 53332555702301) (lf 122607492595762) (lf 53332555702301) (lf 53332555702301)) (node (lf 9445872510601273245884) (lf 882803389405626418) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 12282159239) (lf 864770297587531792) (lf 12282159239) (lf 12282159239)) (node (lf 680003) (lf 9297996781644673400884) (lf 680003) (lf 680003)) (node (lf 7852630117) (lf 1004423677276291154) (lf 7852630117) (lf 7852630117)) (node (lf 3490077) (lf 1098986069003272260) (lf 3490077) (lf 3490077))) (node (node (lf 6509830161) (lf 9297969744653746339864) (lf 6509830161) (lf 6509830161)) (node (lf 8634058124478226456770) (lf 7896125307828606435400) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135037413930598604) (lf 120955675049996) (lf 1135037413930598604) (lf 1135037413930598604)) (lf 3195219))) (node (node (node (lf 1646727) (lf 1008913528579162128) (lf 1646727) (lf 1646727)) (node (lf 7852171315) (lf 113257751363612) (lf 7852171315) (lf 7852171315)) (node (lf 135804116066455) (lf 122608163455012) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121131113) (lf 720932) (lf 8121131113) (lf 8121131113))) (node (node (lf 9731956877) (lf 1008913530995081268) (lf 9731956877) (lf 9731956877)) (node (lf 138001394393259) (lf 119860458373196) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353229) (lf 1004411581708681284) (lf 16980353229) (lf 16980353229)) (node (lf 2056383) (lf 107764756545596) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 864770301345923088) (lf 14698111115) (lf 14698111115)) (node (lf 8412634141899923931268) (lf 8855401024664405458996) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135255904018630) (lf 666609713215078412) (lf 135255904018630) (lf 135255904018630)) (node (lf 3309867) (lf 990902974870650954) (lf 3309867) (lf 3309867))) (node (node (lf 1315106070263537698) (lf 864774699392434200) (lf 1315106070263537698) (lf 1315106070263537698)) (node (lf 12249124504285601153092) (lf 963882478497087564) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040714415) (lf 9932423188) (lf 16040714415) (lf 16040714415)) (lf 3178845))) (node (node (node (lf 13624254603) (lf 1335324) (lf 13624254603) (lf 13624254603)) (node (lf 64324987297813) (lf 113261375242286) (lf 64324987297813) (lf 64324987297813)) (node (lf 12691900407449987498056) (lf 122608700391462) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16846119099) (lf 891816085010481190) (lf 16846119099) (lf 16846119099))) (node (node (lf 12013756563) (lf 963880284506996808) (lf 12013756563) (lf 12013756563)) (node (lf 68723839311925) (lf 131956428636256) (lf 68723839311925) (lf 68723839311925)) (node (lf 140752589668572) (lf 1099000917779185732) (lf 140752589668572) (lf 140752589668572)) (node (lf 8657838145) (lf 120958896275516) (lf 8657838145) (lf 8657838145))) (node (node (lf 85837127663781805736230924) (lf 1134990677302804504) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7896134315035445444742) (lf 918834387595395126) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040960235) (lf 6936777489418304241676) (lf 16040960235) (lf 16040960235)) (node (lf 3244349) (lf 134155183489116) (lf 3244349) (lf 3244349))) (node (node (lf 102816082649227) (lf 963853891194765336) (lf 102816082649227) (lf 102816082649227)) (node (lf 1062970472097415308) (lf 1008923972329013334) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 8255348851) (lf 891794095985967124) (lf 8255348851) (lf 8255348851)) (lf 3260771))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 90117) (lf 90117)) (node (lf 1053937981793255562) (lf 1008889887468552216) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 131405532717255) (lf 9298167939321234718810) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846332147) (lf 120956211920916) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624500363) (lf 112163272884252) (lf 13624500363) (lf 13624500363)) (node (lf 103366241173652) (lf 11677925422) (lf 103366241173652) (lf 103366241173652)) (node (lf 51133398278219) (lf 122609640030246) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 107758045659174) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 15944596496403) (lf 981896882039767116) (lf 15944596496403) (lf 15944596496403)) (node (lf 139101174472891) (lf 16912449656) (lf 139101174472891) (lf 139101174472891)) (node (lf 843877) (lf 1099000917913403462) (lf 843877) (lf 843877)) (node (lf 17248952513) (lf 103361073053756) (lf 17248952513) (lf 17248952513))) (node (node (lf 778267) (lf 105563317338136) (lf 778267) (lf 778267)) (node (lf 48933166964805) (lf 1008906380142968886) (lf 48933166964805) (lf 48933166964805)) (node (lf 16040943787) (lf 7231970430594467725324) (lf 16040943787) (lf 16040943787)) (node (lf 3473729) (lf 134148204068952) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1204363) (lf 3539313) (lf 1204363) (lf 1204363)) (node (lf 16174669969) (lf 864790088797028380) (lf 16174669969) (lf 16174669969)) (node (lf 16309182611) (lf 14966423564) (lf 16309182611) (lf 16309182611)) (node (lf 13724936101522781798452) (lf 909824986230177828) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 112159649513604) (lf 12886237248) (lf 112159649513604) (lf 112159649513604)) (node (lf 1107989974220161174) (lf 112162400469046) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956933029675162) (lf 860290894866645042) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224653533) (lf 134151828045866) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1677910035) (lf 123158389522528) (lf 1677910035) (lf 1677910035)) (node (lf 1564855) (lf 6863008549512073887796) (lf 1564855) (lf 1564855)) (node (lf 1990891) (lf 14764728412) (lf 1990891) (lf 1990891)) (node (lf 3375377) (lf 115461874925636) (lf 3375377) (lf 3375377))) (node (node (lf 1564815) (lf 783709906099617816) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 7896125303430559924288) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 139104396091627) (lf 8707745985290935238668) (lf 139104396091627) (lf 139104396091627)) (lf 3195211))) (node (node (node (lf 13221666949) (lf 3359103) (lf 13221666949) (lf 13221666949)) (node (lf 102816619585683) (lf 963880277192015900) (lf 102816619585683) (lf 102816619585683)) (node (lf 1098999269451923604) (lf 1004413777510744084) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16577880279) (lf 107759119400996) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 878300895061114926) (lf 13892706443) (lf 13892706443)) (node (lf 1405189058732654616) (lf 131954281152576) (lf 1405189058732654616) (lf 1405189058732654616)) (node (lf 105181121531399715726917660) (lf 1099000916571226162) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 1007679) (lf 9002902918560800620594) (lf 1007679) (lf 1007679))) (node (node (lf 1677910037) (lf 109960827043856) (lf 1677910037) (lf 1677910037)) (node (lf 1613893) (lf 7527172400960118521908) (lf 1613893) (lf 1613893)) (node (lf 6778560549) (lf 12818645080) (lf 6778560549) (lf 6778560549)) (node (lf 3522847) (lf 13288276038) (lf 3522847) (lf 3522847))) (node (node (lf 15100813457) (lf 8264961083723387158552) (lf 15100813457) (lf 15100813457)) (node (lf 1679437) (lf 963880279473832008) (lf 1679437) (lf 1679437)) (node (lf 7584211023) (lf 990868890010189836) (lf 7584211023) (lf 7584211023)) (lf 3359063))) (node (node (node (lf 13490135185) (lf 878307490654584856) (lf 13490135185) (lf 13490135185)) (node (lf 64324987412517) (lf 1135026961187029020) (lf 64324987412517) (lf 64324987412517)) (node (lf 9076798001593970114710) (lf 516132) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615707) (lf 1098993765584617508) (lf 8389615707) (lf 8389615707))) (node (node (lf 1319057) (lf 963877534855512118) (lf 1319057) (lf 1319057)) (node (lf 9224227824150620029082) (lf 123159127523406) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 778327) (lf 14966882372) (lf 778327) (lf 778327)) (node (lf 9445859000902036996286) (lf 8707746011679214305340) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 18143888187405) (lf 1008885489422041104) (lf 18143888187405) (lf 18143888187405)) (node (lf 98531217821732469624815622) (lf 7084387493895012302902) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282196226605860044900) (lf 801717702841630732) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3195187) (lf 14093582418) (lf 3195187) (lf 3195187))) (node (node (lf 56628540203047) (lf 8265042148516679974936) (lf 56628540203047) (lf 56628540203047)) (node (lf 121509793849485) (lf 9298167931624653324364) (lf 121509793849485) (lf 121509793849485)) (node (lf 13577380161132323242088) (lf 7748434233061047418900) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3318163)))) (node (node (node (node (lf 155655) (lf 3178861) (lf 155655) (lf 155655)) (node (lf 25841409253391) (lf 12080021532) (lf 25841409253391) (lf 25841409253391)) (node (lf 1071978770998018190) (lf 14965792804) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880243) (lf 990873288056700948) (lf 16577880243) (lf 16577880243))) (node (node (lf 42333143965709) (lf 123158389325852) (lf 42333143965709) (lf 42333143965709)) (node (lf 134153036538004) (lf 105565196386356) (lf 134153036538004) (lf 134153036538004)) (node (lf 104575551798932480008470554) (lf 134155384815654) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 114852675792889672658419804) (lf 14764703782) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10182836929063844724740) (lf 1135019269370642508) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1135012671898730676) (lf 7600869301964008489006) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 942183) (lf 122609103208522) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 9003002003250161090620) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 117657945423896) (lf 1319067) (lf 1319067)) (node (lf 1477229061188665412) (lf 864793391090106426) (lf 1477229061188665412) (lf 1477229061188665412)) (node (lf 9224444023324234301610) (lf 7748479264659274694668) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3178821))) (node (node (node (lf 7158066364012550996100) (lf 3309941) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 16174817425) (lf 1008905279020367900) (lf 16174817425) (lf 16174817425)) (node (lf 14832787605) (lf 105012756545548) (lf 14832787605) (lf 14832787605)) (node (lf 16443662517) (lf 1098976173398310948) (lf 16443662517) (lf 16443662517))) (node (node (lf 3154255887) (lf 13691543628) (lf 3154255887) (lf 3154255887)) (node (lf 8120623157) (lf 12214796342) (lf 8120623157) (lf 8120623157)) (node (lf 53332555817037) (lf 1004413779524010034) (lf 53332555817037) (lf 53332555817037)) (node (lf 139104664395965) (lf 103366038880306) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 5838659591) (lf 6641512492847125954576) (lf 5838659591) (lf 5838659591)) (node (lf 12953559201) (lf 8855256909476329340980) (lf 12953559201) (lf 12953559201)) (node (lf 1990819) (lf 1826920) (lf 1990819) (lf 1990819)) (node (lf 3178773) (lf 129755526299716) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 7527082313574408159256) (lf 2214830097) (lf 2214830097)) (node (lf 113813212455051) (lf 918839885153534016) (lf 113813212455051) (lf 113813212455051)) (node (lf 132507057823949) (lf 111060070252556) (lf 132507057823949) (lf 132507057823949)) (lf 3342667))) (node (node (node (lf 1237127) (lf 3506559) (lf 1237127) (lf 1237127)) (node (lf 8929043885775664726162) (lf 1135017065582231580) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 48934106587159) (lf 1004418175557320724) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 945864778902454308) (lf 16577650871) (lf 16577650871))) (node (node (lf 7600842263877932630150) (lf 1080959575597105187) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 67623924949035) (lf 117661166649416) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218715) (lf 1004413780195098684) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 120958225186866) (lf 2105595) (lf 2105595))) (node (node (lf 87971199107220) (lf 131951059927056) (lf 87971199107220) (lf 87971199107220)) (node (lf 11953940559313576148996) (lf 8265042163909842763828) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 134156258156740) (lf 134155384815704) (lf 134156258156740) (lf 134156258156740)) (node (lf 3260709) (lf 115462277578826) (lf 3260709) (lf 3260709))) (node (node (lf 303139) (lf 8264979098121896673304) (lf 303139) (lf 303139)) (node (lf 59929625469003) (lf 9298140907827865796680) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194347) (lf 801722100888141844) (lf 16175194347) (lf 16175194347)) (lf 3277145))) (node (node (node (lf 1138699) (lf 927848735823216664) (lf 1138699) (lf 1138699)) (node (lf 7852236853) (lf 138546787581980) (lf 7852236853) (lf 7852236853)) (node (lf 66526426882121) (lf 122609640030244) (lf 66526426882121) (lf 66526426882121)) (node (lf 16980599019) (lf 129749620686884) (lf 16980599019) (lf 16980599019))) (node (node (lf 5570453523) (lf 1135014320695902262) (lf 5570453523) (lf 5570453523)) (node (lf 35738222026805) (lf 123159664394326) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827031) (lf 122608700555332) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 891816087292264508) (lf 8658067553) (lf 8658067553))) (node (node (lf 51131384569877) (lf 837753097467166744) (lf 51131384569877) (lf 51131384569877)) (node (lf 113812943986823) (lf 8265006136212335362102) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860028488) (lf 909804095509135372) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3277113) (lf 134154512400466) (lf 3277113) (lf 3277113))) (node (node (lf 10847144912192639614982) (lf 8265060162915189489688) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886822541) (lf 8855419053356566134862) (lf 130305886822541) (lf 130305886822541)) (node (lf 1657395039200723048) (lf 7748479269057321205780) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3473761)))) (node (node (node (node (lf 1106053) (lf 3309933) (lf 1106053) (lf 1106053)) (node (lf 11142328850567594819598) (lf 13422362652) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470404365078690807826) (lf 122604942032908) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 9224480056519836713138) (lf 103358119854116) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887797112474035109892) (lf 11677319203) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 7986405415) (lf 117659824472116) (lf 7986405415) (lf 7986405415)) (node (lf 138003542139091) (lf 12819185706) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852565098911132447113276) (lf 134148203937830) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 10268876947) (lf 981902379597906006) (lf 10268876947) (lf 10268876947)) (node (lf 138551351550132) (lf 819750797746552878) (lf 138551351550132) (lf 138551351550132)) (node (lf 1925349) (lf 1099000918181838922) (lf 1925349) (lf 1925349)) (node (lf 3293443) (lf 891820484265033796) (lf 3293443) (lf 3293443))) (node (node (lf 1826977) (lf 10201530392) (lf 1826977) (lf 1826977)) (node (lf 1663051) (lf 1135009369001230394) (lf 1663051) (lf 1663051)) (node (lf 68727060930661) (lf 9002857861673805905932) (lf 68727060930661) (lf 68727060930661)) (lf 3293509))) (node (node (node (lf 2483200005) (lf 3449251) (lf 2483200005) (lf 2483200005)) (node (lf 63225878470707) (lf 100063611633692) (lf 63225878470707) (lf 63225878470707)) (node (lf 16443482309) (lf 122605478903828) (lf 16443482309) (lf 16443482309)) (node (lf 16443547829) (lf 103359999082532) (lf 16443547829) (lf 16443547829))) (node (node (lf 3154239495) (lf 14362894422) (lf 3154239495) (lf 3154239495)) (node (lf 4362510361) (lf 131953878499386) (lf 4362510361) (lf 4362510361)) (node (lf 51133398229021) (lf 945860937054306354) (lf 51133398229021) (lf 51133398229021)) (node (lf 9445872513900345000124) (lf 7453367409167124955186) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 14429659287) (lf 8264825971336519286800) (lf 14429659287) (lf 14429659287)) (node (lf 565315) (lf 7379535397975390371892) (lf 565315) (lf 565315)) (node (lf 7852597349) (lf 16375513183) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 990899676335767620) (lf 3375389) (lf 3375389))) (node (node (lf 4362346521) (lf 8264952076524132401176) (lf 4362346521) (lf 4362346521)) (node (lf 120410416439435) (lf 1008911877701107776) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135039063399416036) (lf 9002920912068589207564) (lf 1135039063399416036) (lf 1135039063399416036)) (lf 3490127))) (node (node (node (lf 1187975) (lf 878301992559493136) (lf 1187975) (lf 1187975)) (node (lf 4094074931) (lf 112158239719452) (lf 4094074931) (lf 4094074931)) (node (lf 103367511432038939215052822) (lf 1099000914557960212) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8121147497) (lf 111056580591652) (lf 8121147497) (lf 8121147497))) (node (node (lf 1224996691971784716) (lf 927848737702264884) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 103916399648923) (lf 138551887888456) (lf 103916399648923) (lf 103916399648923)) (node (lf 15101305037) (lf 1004423675799896124) (lf 15101305037) (lf 15101305037)) (node (lf 2056439) (lf 1098976173398622258) (lf 2056439) (lf 2056439))) (node (node (lf 12550627475) (lf 819734305072136208) (lf 12550627475) (lf 12550627475)) (node (lf 13490495621) (lf 8855355988668131672116) (lf 13490495621) (lf 13490495621)) (node (lf 6912794663) (lf 134153237332072) (lf 6912794663) (lf 6912794663)) (node (lf 3211559) (lf 129755928952906) (lf 3211559) (lf 3211559))) (node (node (lf 1400995) (lf 7600923333064909127704) (lf 1400995) (lf 1400995)) (node (lf 51132458639373) (lf 1135017065582624840) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943791) (lf 81370840072212) (lf 16040943791) (lf 16040943791)) (lf 3473755))) (node (node (node (lf 9597722763) (lf 1008913529116033048) (lf 9597722763) (lf 9597722763)) (node (lf 33538661720085) (lf 105564793733166) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287234073) (lf 129757338239012) (lf 53332287234073) (lf 53332287234073)) (node (lf 16846315707) (lf 882803388063301670) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161191059) (lf 107214866939962) (lf 14161191059) (lf 14161191059)) (node (lf 68723570860085) (lf 131956025983066) (lf 68723570860085) (lf 68723570860085)) (node (lf 106390194929471084095537184) (lf 1062957277017636932) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034753) (lf 8707773033276978577468) (lf 8658034753) (lf 8658034753))) (node (node (lf 85837127663781805736280084) (lf 1008889885857382424) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127007486173319) (lf 8265042165009354391606) (lf 127007486173319) (lf 127007486173319)) (node (lf 7449960491) (lf 1062926485121433612) (lf 7449960491) (lf 7449960491)) (node (lf 3473723) (lf 16375513176) (lf 3473723) (lf 3473723))) (node (node (lf 10994736874783047434250) (lf 8043744270026546003992) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1062962225558880396) (lf 981902374564741206) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 140753663541484) (lf 882786896731209748) (lf 140753663541484) (lf 140753663541484)) (lf 3162467)))) (node (node (node (node (lf 1597573) (lf 3441009) (lf 1597573) (lf 1597573)) (node (lf 1581231) (lf 16107044892) (lf 1581231) (lf 1581231)) (node (lf 16309215443) (lf 1004411577950584844) (lf 16309215443) (lf 16309215443)) (node (lf 13724936103172250681444) (lf 93464394285092) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 79174300680324) (lf 12080144436) (lf 79174300680324) (lf 79174300680324)) (node (lf 65424633159703) (lf 12080578612) (lf 65424633159703) (lf 65424633159703)) (node (lf 138003407855819) (lf 105014769680426) (lf 138003407855819) (lf 138003407855819)) (node (lf 139105067180253) (lf 9002902914162754109482) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 12147957909) (lf 1008926174237950042) (lf 12147957909) (lf 12147957909)) (node (lf 516151) (lf 900815591039369262) (lf 516151) (lf 516151)) (node (lf 1925351) (lf 1564760) (lf 1925351) (lf 1925351)) (node (lf 3178765) (lf 8117477227315245695044) (lf 3178765) (lf 3178765))) (node (node (lf 1826971) (lf 7084333434206809341976) (lf 1826971) (lf 1826971)) (node (lf 58829979639883) (lf 8265042170506912530496) (lf 58829979639883) (lf 58829979639883)) (node (lf 13429734148749317144652) (lf 7748515293456293724172) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3260743))) (node (node (node (lf 1220741) (lf 3391869) (lf 1220741) (lf 1220741)) (node (lf 100617462112403) (lf 102262634922012) (lf 100617462112403) (lf 100617462112403)) (node (lf 134155184259268) (lf 860290892853379092) (lf 134155184259268) (lf 134155184259268)) (node (lf 8121147495) (lf 909834881834975268) (lf 8121147495) (lf 8121147495))) (node (node (lf 9731956871) (lf 16107462768) (lf 9731956871) (lf 9731956871)) (node (lf 1405158271735988248) (lf 112163071557696) (lf 1405158271735988248) (lf 1405158271735988248)) (node (lf 68725987057693) (lf 990896933328093234) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056891) (lf 882803390479368242) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 95667175669776) (lf 14429642887) (lf 14429642887)) (node (lf 1614019) (lf 7379562419573154644020) (lf 1614019) (lf 1614019)) (node (lf 7315693637) (lf 1062972121699680338) (lf 7315693637) (lf 7315693637)) (node (lf 3522845) (lf 8707854102468317904964) (lf 3522845) (lf 3522845))) (node (node (lf 6510092321) (lf 7084369463003828371480) (lf 6510092321) (lf 6510092321)) (node (lf 8043708269824413548682) (lf 8265060189303468556360) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1135039063399366860) (lf 9396092940) (lf 1135039063399366860) (lf 1135039063399366860)) (lf 3227987))) (node (node (node (lf 1187973) (lf 107212584484888) (lf 1187973) (lf 1187973)) (node (lf 33538661834789) (lf 981902372551442460) (lf 33538661834789) (lf 33538661834789)) (node (lf 1108007568553951430) (lf 107764957872164) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121131097) (lf 14764703780) (lf 8121131097) (lf 8121131097))) (node (node (lf 1187983) (lf 1135014320561684532) (lf 1187983) (lf 1187983)) (node (lf 138001394393243) (lf 123158993305676) (lf 138001394393243) (lf 138001394393243)) (node (lf 1135030266232520908) (lf 1004413780731969604) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2023663) (lf 7748515319844572790844) (lf 2023663) (lf 2023663))) (node (node (lf 14698373275) (lf 900799098364952592) (lf 14698373275) (lf 14698373275)) (node (lf 1630279) (lf 9298122882434240004148) (lf 1630279) (lf 1630279)) (node (lf 66528037642343) (lf 7231790286609372577804) (lf 66528037642343) (lf 66528037642343)) (node (lf 3326251) (lf 1062960569982320714) (lf 3326251) (lf 3326251))) (node (node (lf 1315106069256880132) (lf 9298023787849274884120) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 121509793849541) (lf 8265123241897275113548) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855513644349823500462) (lf 1062930883167961108) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3244381))) (node (node (node (lf 11476787339) (lf 1597468) (lf 11476787339) (lf 11476787339)) (node (lf 103915996995733) (lf 117659421818926) (lf 103915996995733) (lf 103915996995733)) (node (lf 12691792317210438467608) (lf 122609103093798) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 9298289549712696230074) (lf 12616957990) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14161240211) (lf 1008916280780783688) (lf 14161240211) (lf 14161240211)) (node (lf 68723839311901) (lf 15033368672) (lf 68723839311901) (lf 68723839311901)) (node (lf 123709958095008) (lf 13288333382) (lf 123709958095008) (lf 123709958095008)) (node (lf 17249050865) (lf 12617318460) (lf 17249050865) (lf 17249050865))) (node (node (lf 270363) (lf 95667712540696) (lf 270363) (lf 270363)) (node (lf 8486430125394151096454) (lf 927841586850152502) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846266603) (lf 7231925394598193938444) (lf 16846266603) (lf 16846266603)) (node (lf 3277117) (lf 15838576744) (lf 3277117) (lf 3277117))) (node (node (lf 129204361715851) (lf 8265123213309972791320) (lf 129204361715851) (lf 129204361715851)) (node (lf 1695823) (lf 9298167937122211463254) (lf 1695823) (lf 1695823)) (node (lf 7852679251) (lf 891794097059708948) (lf 7852679251) (lf 7852679251)) (lf 3309923))))) (node (node (node (node (node (lf 155653) (lf 3260777) (lf 155653) (lf 155653)) (node (lf 1053944578863022218) (lf 9298167903037351002136) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1071978770998051014) (lf 1135026961187274842) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662547) (lf 9932963860) (lf 16443662547) (lf 16443662547))) (node (node (lf 7453250302387237781643) (lf 117660831105052) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 134153036538034) (lf 138550143057966) (lf 134153036538034) (lf 134153036538034)) (node (lf 67626206978123) (lf 14965997606) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727329366077) (lf 1098986069003108390) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 15944596496389) (lf 1008918479804039244) (lf 15944596496389) (lf 15944596496389)) (node (lf 139100906021045) (lf 6715425586424339398702) (lf 139100906021045) (lf 139100906021045)) (node (lf 876645) (lf 13556768842) (lf 876645) (lf 876645)) (node (lf 17248821441) (lf 1062952873400926268) (lf 17248821441) (lf 17248821441))) (node (node (lf 188431) (lf 109961363914776) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 9298167919530025418806) (lf 57729259987013) (lf 57729259987013)) (node (lf 16846250187) (lf 7305757406889440149516) (lf 16846250187) (lf 16846250187)) (node (lf 3506497) (lf 1099008059235991656) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1335435) (lf 3178869) (lf 1335435) (lf 1335435)) (node (lf 1581201) (lf 900818886352863260) (lf 1581201) (lf 1581201)) (node (lf 8929206034056095482002) (lf 945860934504169484) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13724936103172250566708) (lf 11945787428) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 112159850864772) (lf 13087801408) (lf 112159850864772) (lf 112159850864772)) (node (lf 135252682399894) (lf 113261912113206) (lf 135252682399894) (lf 135252682399894)) (node (lf 9224371956933029609626) (lf 1004406082942500914) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653501) (lf 9002956957358282653738) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1677910023) (lf 131954482544752) (lf 1677910023) (lf 1677910023)) (node (lf 1564847) (lf 7084369478396991160372) (lf 1564847) (lf 1564847)) (node (lf 1925315) (lf 14967079004) (lf 1925315) (lf 1925315)) (node (lf 3457297) (lf 13154058308) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627507527822) (lf 6715425574329711493144) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 8043699256020504772672) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507057873101) (lf 9002893890470824935436) (lf 132507057873101) (lf 132507057873101)) (lf 3244363))) (node (node (node (lf 1105927) (lf 3383707) (lf 1105927) (lf 1105927)) (node (lf 133603213631667) (lf 981894675969933340) (lf 133603213631667) (lf 133603213631667)) (node (lf 134155184144532) (lf 12819005460) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577880247) (lf 1062957271447273508) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 878301994572759086) (lf 11745222791) (lf 11745222791)) (node (lf 1531963) (lf 12885884992) (lf 1531963) (lf 1531963)) (node (lf 12839492372788972978204) (lf 882810542942093372) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 974959) (lf 9002920932959310135346) (lf 974959) (lf 974959))) (node (node (lf 5972893717) (lf 112159850332176) (lf 5972893717) (lf 5972893717)) (node (lf 11953940561512800755778) (lf 7600959377255090946100) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 16443613413) (lf 6980100184) (lf 16443613413) (lf 16443613413)) (node (lf 3178789) (lf 120959567364166) (lf 3178789) (lf 3178789))) (node (node (lf 15101075617) (lf 8855256894083166552088) (lf 15101075617) (lf 15101075617)) (node (lf 51132458688581) (lf 9298122893429356281928) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584210991) (lf 1062926485121859596) (lf 7584210991) (lf 7584210991)) (lf 3424599))) (node (node (node (lf 1646737) (lf 900827138058944536) (lf 1646737) (lf 1646737)) (node (lf 64324987412501) (lf 123153356161052) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348809) (lf 1564708) (lf 53332287348809) (lf 53332287348809)) (node (lf 8389615675) (lf 6980042788) (lf 8389615675) (lf 8389615675))) (node (node (lf 1204243) (lf 1008913531129298998) (lf 1204243) (lf 1204243)) (node (lf 9224227824150619963546) (lf 131955220676686) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 778319) (lf 945863686705791044) (lf 778319) (lf 778319)) (node (lf 2105473) (lf 9002893916859104002108) (lf 2105473) (lf 2105473))) (node (node (lf 33537319477269) (lf 10200776728) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217821735768159698950) (lf 7379562420672666271798) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282160193960349040712) (lf 846753699786424332) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3277107) (lf 120960372670546) (lf 3277107) (lf 3277107))) (node (node (lf 56628540137479) (lf 900803496411463704) (lf 56628540137479) (lf 56628540137479)) (node (lf 130305886871693) (lf 1080976068808933452) (lf 130305886871693) (lf 130305886871693)) (node (lf 13577380161132323242088) (lf 801722104512135188) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3375457)))) (node (node (node (node (lf 155659) (lf 3195245) (lf 155659) (lf 155659)) (node (lf 61026049810471) (lf 12214255644) (lf 61026049810471) (lf 61026049810471)) (node (lf 8781650092016033906830) (lf 134153237332063) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315731) (lf 81370840498196) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143932933) (lf 131954482479132) (lf 42333143932933) (lf 42333143932933)) (node (lf 1499191) (lf 109963242962996) (lf 1499191) (lf 1499191)) (node (lf 104576584825608357357961242) (lf 1004400584847409194) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 114852675792889672658419772) (lf 852006) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10182836931262867980292) (lf 963883583041880142) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1135012671898730676) (lf 7896017207143898185774) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 942187) (lf 1004423676739420234) (lf 942187) (lf 942187)) (node (lf 3219847) (lf 1098981670956892220) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 119856968712216) (lf 1319063) (lf 1319063)) (node (lf 1477237858288345158) (lf 9298059835337991585850) (lf 1477237858288345158) (lf 1477237858288345158)) (node (lf 1941613) (lf 846753701665669132) (lf 1941613) (lf 1941613)) (lf 3195205))) (node (node (node (lf 1409392645) (lf 3342709) (lf 1409392645) (lf 1409392645)) (node (lf 131954281660560) (lf 1080962874132037660) (lf 131954281660560) (lf 131954281660560)) (node (lf 16443400389) (lf 122604942589964) (lf 16443400389) (lf 16443400389)) (node (lf 16980549861) (lf 882808885621522468) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301739535) (lf 13691805772) (lf 5301739535) (lf 5301739535)) (node (lf 4362526745) (lf 105565599039546) (lf 4362526745) (lf 4362526745)) (node (lf 68725987057755) (lf 12819251250) (lf 68725987057755) (lf 68725987057755)) (node (lf 139104127525053) (lf 8707709977384637136946) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 10268893331) (lf 6715299469142098378768) (lf 10268893331) (lf 10268893331)) (node (lf 17248559293) (lf 819754096281436212) (lf 17248559293) (lf 17248559293)) (node (lf 8929278100447367282850) (lf 15838576735) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3277077) (lf 134153572876356) (lf 3277077) (lf 3277077))) (node (node (lf 4362346525) (lf 7600869289869380583448) (lf 4362346525) (lf 4362346525)) (node (lf 129207314784459) (lf 927847084408291392) (lf 129207314784459) (lf 129207314784459)) (node (lf 139104396091597) (lf 909804096448970764) (lf 139104396091597) (lf 139104396091597)) (lf 3490125))) (node (node (node (lf 1630343) (lf 878285499884830736) (lf 1630343) (lf 1630343)) (node (lf 8929061900174174208146) (lf 963882476215304220) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 65426915254343) (lf 1004423673115541524) (lf 65426915254343) (lf 65426915254343)) (node (lf 1112522164304265398) (lf 1062958370958917668) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 1187857) (lf 1080959575597277230) (lf 1187857) (lf 1187857)) (node (lf 94905178124558541550665754) (lf 123158724870216) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14832853197) (lf 12819333180) (lf 14832853197) (lf 14832853197)) (node (lf 2105591) (lf 11946229810) (lf 2105591) (lf 2105591))) (node (node (lf 3959660571) (lf 9664659472) (lf 3959660571) (lf 3959660571)) (node (lf 11953940561512599404548) (lf 9298059832039456702516) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892455) (lf 1062972122370768988) (lf 1892455) (lf 1892455)) (node (lf 3309861) (lf 13556711498) (lf 3309861) (lf 3309861))) (node (node (lf 319523) (lf 9297996766251510611992) (lf 319523) (lf 319523)) (node (lf 51132458688525) (lf 1008916275747618888) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194343) (lf 882786895388770324) (lf 16175194343) (lf 16175194343)) (lf 3293529))) (node (node (node (lf 2885787659) (lf 963859940656201752) (lf 2885787659) (lf 2885787659)) (node (lf 3557072917) (lf 98967723868206) (lf 3557072917) (lf 3557072917)) (node (lf 48934106505241) (lf 14965997604) (lf 48934106505241) (lf 48934106505241)) (node (lf 16980599003) (lf 134148204068900) (lf 16980599003) (lf 16980599003))) (node (node (lf 10134659219) (lf 864793393975787578) (lf 10134659219) (lf 10134659219)) (node (lf 35738222026781) (lf 131955757547606) (lf 35738222026781) (lf 35738222026781)) (node (lf 1827023) (lf 990899682979577924) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 111063291478076) (lf 8658067521) (lf 8658067521))) (node (node (lf 51131384569869) (lf 864774695634042904) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023060679) (lf 8855301946572114755638) (lf 127008023060679) (lf 127008023060679)) (node (lf 1925227) (lf 9395535884) (lf 1925227) (lf 1925227)) (node (lf 3326265) (lf 14764703832) (lf 3326265) (lf 3326265))) (node (node (lf 1400875) (lf 918817894920978456) (lf 1400875) (lf 1400875)) (node (lf 130306960629901) (lf 981897976518230094) (lf 130306960629901) (lf 130306960629901)) (node (lf 1657395039200706664) (lf 846758099712180244) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3490145)))) (node (node (node (node (lf 1138821) (lf 3342701) (lf 1138821) (lf 1138821)) (node (lf 11745452175) (lf 14362001436) (lf 11745452175) (lf 11745452175)) (node (lf 12470512451469747699730) (lf 122604942049292) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2007157) (lf 311332) (lf 2007157) (lf 2007157))) (node (node (lf 9887797112474236461060) (lf 11678277678) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 30239992635415) (lf 119858847760436) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733439131) (lf 11409285162) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792886373586534460) (lf 103365502009386) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 12147925139) (lf 1008923977362178134) (lf 12147925139) (lf 12147925139)) (node (lf 1564735) (lf 8855274920576303972398) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 14094426194) (lf 1990885) (lf 1990885)) (node (lf 3318163) (lf 9002902928456405270596) (lf 3318163) (lf 3318163))) (node (node (lf 1269911) (lf 138548666662936) (lf 1269911) (lf 1269911)) (node (lf 50033081294923) (lf 7527172407557188288576) (lf 50033081294923) (lf 50033081294923)) (node (lf 68727060930637) (lf 7305793435686459179020) (lf 68727060930637) (lf 68727060930637)) (lf 3342661))) (node (node (node (lf 4630683653) (lf 3187075) (lf 4630683653) (lf 4630683653)) (node (lf 92487031301390908245950482) (lf 1135007169977434140) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 14832672917) (lf 1004396185324437524) (lf 14832672917) (lf 14832672917)) (node (lf 1135041812513980596) (lf 990895278289027108) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5301723143) (lf 14631067738) (lf 5301723143) (lf 5301723143)) (node (lf 8120705077) (lf 12483231802) (lf 8120705077) (lf 8120705077)) (node (lf 68725718605853) (lf 1004418177570586674) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 107764085456946) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 12282159251) (lf 684626316250775568) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 7896044232040197341236) (lf 581699) (lf 581699)) (node (lf 7047258181) (lf 16376389748) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 107759119564868) (lf 3391773) (lf 3391773))) (node (node (lf 6509830169) (lf 8855247886883911794712) (lf 6509830169) (lf 6509830169)) (node (lf 129206509461643) (lf 1080969471739166784) (lf 129206509461643) (lf 129206509461643)) (node (lf 1080994218402152652) (lf 115458116829196) (lf 1080994218402152652) (lf 1080994218402152652)) (lf 3539279))) (node (node (node (lf 1253511) (lf 918841536031588368) (lf 1253511) (lf 1253511)) (node (lf 3557187621) (lf 981897974504865820) (lf 3557187621) (lf 3557187621)) (node (lf 135804116164807) (lf 14965588004) (lf 135804116164807) (lf 135804116164807)) (node (lf 8658034805) (lf 1062960569982205988) (lf 8658034805) (lf 8658034805))) (node (node (lf 149535729000462) (lf 963877534721294388) (lf 149535729000462) (lf 149535729000462)) (node (lf 138001394393267) (lf 113263388508236) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980386013) (lf 105015977771068) (lf 16980386013) (lf 16980386013)) (node (lf 2056431) (lf 7305793462074738245692) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 7379562399781945344016) (lf 14698111123) (lf 14698111123)) (node (lf 15369609413) (lf 9298086853637220974644) (lf 15369609413) (lf 15369609413)) (node (lf 16040911047) (lf 1099008064269221996) (lf 16040911047) (lf 16040911047)) (node (lf 3309863) (lf 134153975529546) (lf 3309863) (lf 3309863))) (node (node (lf 1466531) (lf 8265006119719660945432) (lf 1466531) (lf 1466531)) (node (lf 59928551661581) (lf 8043744298613848326220) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040911055) (lf 801722100888158228) (lf 16040911055) (lf 16040911055)) (lf 3490139))) (node (node (node (lf 10403029131) (lf 107212585238552) (lf 10403029131) (lf 10403029131)) (node (lf 64325524299813) (lf 109962840309806) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526963769369) (lf 134155384815652) (lf 66526963769369) (lf 66526963769369)) (node (lf 16846250203) (lf 11945787430) (lf 16846250203) (lf 16846250203))) (node (node (lf 12013723795) (lf 107215269593152) (lf 12013723795) (lf 12013723795)) (node (lf 68723570860061) (lf 14630715482) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450695200) (lf 1062972120760156228) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 115461338054716) (lf 8657969249) (lf 8657969249))) (node (node (lf 85837127663781805736280076) (lf 1080947480969052184) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 127008023044231) (lf 900819989085880374) (lf 127008023044231) (lf 127008023044231)) (node (lf 8255266859) (lf 846753699786440716) (lf 8255266859) (lf 8255266859)) (node (lf 3506491) (lf 14764802140) (lf 3506491) (lf 3506491))) (node (node (lf 10994736881380117200906) (lf 8265105198911463276568) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1062970472097464460) (lf 9298140915524447191126) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1990771) (lf 882786897804951572) (lf 1990771) (lf 1990771)) (lf 3195235)))) (node (node (node (node (lf 1138823) (lf 3457393) (lf 1138823) (lf 1138823)) (node (lf 1433745) (lf 983068) (lf 1433745) (lf 1433745)) (node (lf 14430134419) (lf 1004413776973873164) (lf 14430134419) (lf 14430134419)) (node (lf 112434676557187077582389300) (lf 846774590507466788) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 918813498284261508) (lf 13087703092) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 135801968418967) (lf 138550545711156) (lf 135801968418967) (lf 135801968418967)) (node (lf 120410684874907) (lf 1004423674591936554) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067180221) (lf 11409227818) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12147925125) (lf 1008926176385433690) (lf 12147925125) (lf 12147925125)) (node (lf 516143) (lf 8265105211006091182126) (lf 516143) (lf 516143)) (node (lf 1990887) (lf 778328) (lf 1990887) (lf 1990887)) (node (lf 3244301) (lf 909834883848290372) (lf 3244301) (lf 3244301))) (node (node (lf 1237135) (lf 7895990173451506008088) (lf 1237135) (lf 1237135)) (node (lf 99740291233317385855918146) (lf 900825486644019264) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 13429788193594314408012) (lf 882782498684698636) (lf 13429788193594314408012) (lf 13429788193594314408012)) (lf 3293511))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (node (lf 133602945179827) (lf 900825483422728220) (lf 133602945179827) (lf 133602945179827)) (node (lf 120960373522580) (lf 1004406080929234964) (lf 120960373522580) (lf 120960373522580)) (node (lf 8121147479) (lf 13153894436) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745239183) (lf 1335416) (lf 11745239183) (lf 11745239183)) (node (lf 1405189058732671028) (lf 113262583201856) (lf 1405189058732671028) (lf 1405189058732671028)) (node (lf 68725718491165) (lf 1004423675128807474) (lf 68725718491165) (lf 68725718491165)) (node (lf 1056879) (lf 9002893911361545863218) (lf 1056879) (lf 1056879))) (node (node (lf 14429905047) (lf 98965710602256) (lf 14429905047) (lf 14429905047)) (node (lf 1630403) (lf 8265006135112823734324) (lf 1630403) (lf 1630403)) (node (lf 7315693605) (lf 1098993770618060882) (lf 7315693605) (lf 7315693605)) (node (lf 3359007) (lf 1062957271447568452) (lf 3359007) (lf 3359007))) (node (node (lf 12953329817) (lf 7379517368183718068248) (lf 12953329817) (lf 12953329817)) (node (lf 8634004080183119200394) (lf 918844283200045128) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 129751768203276) (lf 1957999) (lf 1957999)) (lf 3277139))) (node (node (node (lf 1253509) (lf 10939990040) (lf 1253509) (lf 1253509)) (node (lf 33538661834773) (lf 1008923970718318620) (lf 33538661834773) (lf 33538661834773)) (node (lf 999917328870719638) (lf 122608700391460) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121032793) (lf 852004) (lf 8121032793) (lf 8121032793))) (node (node (lf 10805715085) (lf 878307492667850806) (lf 10805715085) (lf 10805715085)) (node (lf 102816351084699) (lf 131955086458956) (lf 102816351084699) (lf 102816351084699)) (node (lf 1826911) (lf 13153894463) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 882808886963765308) (lf 2023647) (lf 2023647))) (node (node (lf 981886983751221386) (lf 8043708236831480463376) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 47834058006599) (lf 8855419039062914973748) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227529) (lf 81373255860236) (lf 62129454227529) (lf 62129454227529)) (node (lf 3359023) (lf 1098989367538155594) (lf 3359023) (lf 3359023))) (node (node (lf 10773348927598900822020) (lf 7527172385566955733016) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 130305886871749) (lf 981896877006602316) (lf 130305886871749) (lf 130305886871749)) (node (lf 1974385) (lf 7231925398996240449556) (lf 1974385) (lf 1974385)) (lf 3277149))) (node (node (node (lf 13624270987) (lf 107214463729692) (lf 13624270987) (lf 13624270987)) (node (lf 134702859460787) (lf 119858445107246) (lf 134702859460787) (lf 134702859460787)) (node (lf 12691900403601495359512) (lf 1564710) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072701) (lf 990895278289027110) (lf 2072701) (lf 2072701))) (node (node (lf 14161436819) (lf 109964249989192) (lf 14161436819) (lf 14161436819)) (node (lf 68723570810909) (lf 138553498501216) (lf 68723570810909) (lf 68723570810909)) (node (lf 1153045214564941984) (lf 14966898758) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050849) (lf 129754989428796) (lf 17249050849) (lf 17249050849))) (node (node (lf 270351) (lf 98966247473176) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 963870383869182006) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726091) (lf 7305712370893166362636) (lf 15906726091) (lf 15906726091)) (node (lf 3350935) (lf 16375513192) (lf 3350935) (lf 3350935))) (node (node (lf 129205167022219) (lf 981868289704280088) (lf 129205167022219) (lf 129205167022219)) (node (lf 12322920488879339946054) (lf 1080981566367072342) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7852679219) (lf 111060607123476) (lf 7852679219) (lf 7852679219)) (lf 3342691))))) (node (node (node (node (node (lf 286725) (lf 3309929) (lf 286725) (lf 286725)) (node (lf 8633913991695749628042) (lf 1080947481506611224) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 999912930287337614) (lf 1080987063925211232) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662515) (lf 129752305074196) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 119857706909724) (lf 1155085) (lf 1155085)) (node (lf 134152566751380) (lf 100067638165556) (lf 134152566751380) (lf 134152566751380)) (node (lf 51133398212635) (lf 122610311200806) (lf 51133398212635) (lf 51133398212635)) (node (lf 68727329235005) (lf 1098987168514752550) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 29139004497941) (lf 1080976073842098252) (lf 29139004497941) (lf 29139004497941)) (node (lf 139101174472885) (lf 6862999539014284247086) (lf 139101174472885) (lf 139101174472885)) (node (lf 942181) (lf 14966931530) (lf 942181) (lf 942181)) (node (lf 1157563658807279808) (lf 1098981670956761148) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 778255) (lf 112160387203096) (lf 778255) (lf 778255)) (node (lf 57730333745223) (lf 1080963974181027894) (lf 57730333745223) (lf 57730333745223)) (node (lf 16846250155) (lf 7453331359479384997900) (lf 16846250155) (lf 16846250155)) (lf 3522881))) (node (node (node (lf 1597579) (lf 3195253) (lf 1597579) (lf 1597579)) (node (lf 1974465) (lf 918833285130780700) (lf 1974465) (lf 1974465)) (node (lf 14832787653) (lf 122604942458892) (lf 14832787653) (lf 14832787653)) (node (lf 16980549875) (lf 945853783786012708) (lf 16980549875) (lf 16980549875))) (node (node (lf 1171471) (lf 13423108168) (lf 1171471) (lf 1171471)) (node (lf 4362526773) (lf 123157516910646) (lf 4362526773) (lf 4362526773)) (node (lf 9224371956382669815962) (lf 882810542271004722) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527069) (lf 1098971775352111146) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 3691192343) (lf 138551552344184) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 7379517383576880857140) (lf 1581121) (lf 1581121)) (node (lf 1925283) (lf 1564776) (lf 1925283) (lf 1925283)) (node (lf 3490065) (lf 120959433146436) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 7084360455804573614104) (lf 1318945) (lf 1318945)) (node (lf 120410416455883) (lf 8265060184905422045248) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127639757) (lf 108861046964236) (lf 139104127639757) (lf 139104127639757)) (lf 3260747))) (node (node (node (lf 4765048839) (lf 3408255) (lf 4765048839) (lf 4765048839)) (node (lf 6863008549520194945170) (lf 1008916274136809500) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1761367) (lf 9932890132) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 909835981346619428) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 918841538044854318) (lf 13892706439) (lf 13892706439)) (node (lf 33539064487979) (lf 138551351017536) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101305051) (lf 1004410481660166204) (lf 15101305051) (lf 15101305051)) (node (lf 909407) (lf 115460666966066) (lf 909407) (lf 909407))) (node (node (lf 10268893333) (lf 113259361976336) (lf 10268893333) (lf 10268893333)) (node (lf 11953832472922519257092) (lf 7896107282434980642868) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 15906676933) (lf 129757338239064) (lf 15906676933) (lf 15906676933)) (node (lf 3195173) (lf 13288407110) (lf 3195173) (lf 3195173))) (node (node (lf 1008911880453030032) (lf 819738703118647320) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 59928551710789) (lf 8265123239698251857992) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449927727) (lf 8707854071681992327180) (lf 7449927727) (lf 7449927727)) (lf 3178841))) (node (node (node (lf 1646745) (lf 918823944382414872) (lf 1646745) (lf 1646745)) (node (lf 4094074917) (lf 1135030259721961500) (lf 4094074917) (lf 4094074917)) (node (lf 66526963769431) (lf 778276) (lf 66526963769431) (lf 66526963769431)) (node (lf 8255135803) (lf 134148203937828) (lf 8255135803) (lf 8255135803))) (node (node (lf 3422724115) (lf 1080971125167358006) (lf 3422724115) (lf 3422724115)) (node (lf 9224227823600260169882) (lf 13825409102) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1843423) (lf 1004418178778546244) (lf 1843423) (lf 1843423)) (node (lf 8658067577) (lf 7453376421863937851452) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537050976269) (lf 810731499300290584) (lf 33537050976269) (lf 33537050976269)) (node (lf 118211393167559) (lf 7527136373262611120182) (lf 118211393167559) (lf 118211393167559)) (node (lf 13282196222757368004680) (lf 882782497342259212) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3178809) (lf 14093713490) (lf 3178809) (lf 3178809))) (node (node (lf 10847144912193109418018) (lf 9298059816646293913624) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 130306960629957) (lf 1135019264605880396) (lf 130306960629957) (lf 130306960629957)) (node (lf 1657386792662171752) (lf 7305757411287486660628) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3408225)))) (node (node (node (node (lf 286739) (lf 3244397) (lf 286739) (lf 286739)) (node (lf 61026049810447) (lf 12482723868) (lf 61026049810447) (lf 61026049810447)) (node (lf 1728595) (lf 860268902083624972) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 1062930883168370708) (lf 16846315699) (lf 16846315699))) (node (node (lf 9887797105876965343236) (lf 13087211548) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3691405351) (lf 112162266251316) (lf 3691405351) (lf 3691405351)) (node (lf 104576584825608357357895706) (lf 1004410480452206634) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 114852675792889672658288700) (lf 15838576678) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182836931263069331460) (lf 1008919579315667022) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 138551351550138) (lf 8264952088618760306734) (lf 138551351550138) (lf 138551351550138)) (node (lf 106994141370981130044981282) (lf 1062972121162809418) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3260675) (lf 108864805060676) (lf 3260675) (lf 3260675))) (node (node (lf 1319055) (lf 123155503644696) (lf 1319055) (lf 1319055)) (node (lf 13490512069) (lf 963872582892437562) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930667) (lf 846753702739410956) (lf 68727060930667) (lf 68727060930667)) (lf 3227973))) (node (node (node (lf 2483134469) (lf 3252619) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 864791188308672540) (lf 1466419) (lf 1466419)) (node (lf 14161584277) (lf 1098983321835044876) (lf 14161584277) (lf 14161584277)) (node (lf 139104664461493) (lf 12616957988) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3154239499) (lf 13825761358) (lf 3154239499) (lf 3154239499)) (node (lf 8120705079) (lf 109963645616186) (lf 8120705079) (lf 8120705079)) (node (lf 53332555816989) (lf 11946156082) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131228) (lf 9002857882564526833714) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10268893319) (lf 7084234350616960499728) (lf 10268893319) (lf 10268893319)) (node (lf 1153027620231151776) (lf 9297978767246163886132) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1876069) (lf 15839518828) (lf 1876069) (lf 1876069)) (node (lf 3293461) (lf 945863680867319876) (lf 3293461) (lf 3293461))) (node (node (lf 6509830173) (lf 7896017195049270280216) (lf 6509830173) (lf 6509830173)) (node (lf 120410282221707) (lf 963875881427320896) (lf 120410282221707) (lf 120410282221707)) (node (lf 139104127590605) (lf 8117477196528920117260) (lf 139104127590605) (lf 139104127590605)) (lf 3359055))) (node (node (node (lf 13355835527) (lf 10939924496) (lf 13355835527) (lf 13355835527)) (node (lf 8929061901273685835922) (lf 981896874993221660) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 48934106488855) (lf 1062972117538930708) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147509) (lf 1098987168514752548) (lf 8121147509) (lf 8121147509))) (node (node (lf 1224996691971784716) (lf 107214061633582) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 94905178124558541550600218) (lf 131954818023496) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16980353243) (lf 12617244732) (lf 16980353243) (lf 16980353243)) (node (lf 2105583) (lf 134152364916786) (lf 2105583) (lf 2105583))) (node (node (lf 6107144219) (lf 8264952072126085890064) (lf 6107144219) (lf 6107144219)) (node (lf 13758963909) (lf 8043699249423435006004) (lf 13758963909) (lf 13758963909)) (node (lf 7047274567) (lf 1098999268176199772) (lf 7047274567) (lf 7047274567)) (node (lf 3326245) (lf 120959835799626) (lf 3326245) (lf 3326245))) (node (node (lf 352291) (lf 7379562404179991855128) (lf 352291) (lf 352291)) (node (lf 59928551710733) (lf 9298167929425630068808) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194319) (lf 9932406804) (lf 16175194319) (lf 16175194319)) (lf 3359067))) (node (node (node (lf 5033271307) (lf 963877532842246168) (lf 5033271307) (lf 5033271307)) (node (lf 7852171301) (lf 100067235512366) (lf 7852171301) (lf 7852171301)) (node (lf 66526426882073) (lf 122610311200804) (lf 66526426882073) (lf 66526426882073)) (node (lf 16980598971) (lf 1099008059235991588) (lf 16980598971) (lf 16980598971))) (node (node (lf 10403094675) (lf 981886984287633466) (lf 10403094675) (lf 10403094675)) (node (lf 68723839311931) (lf 14362280022) (lf 68723839311931) (lf 68723839311931)) (node (lf 1843297) (lf 1004423676336767044) (lf 1843297) (lf 1843297)) (node (lf 8658034801) (lf 7748542341442337062972) (lf 8658034801) (lf 8658034801))) (node (node (lf 85835946946058649289785356) (lf 900803493189877784) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118210990497927) (lf 864791192066850870) (lf 118210990497927) (lf 118210990497927)) (node (lf 7315742795) (lf 945832893064970252) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 852056) (lf 3359035) (lf 3359035))) (node (node (lf 58827831894059) (lf 8265069170114444247064) (lf 58827831894059) (lf 58827831894059)) (node (lf 1062970472097464516) (lf 1008919574282502222) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194349) (lf 7305793440084505690132) (lf 16175194349) (lf 16175194349)) (lf 3514795)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 16040452267) (lf 14630469660) (lf 16040452267) (lf 16040452267)) (node (lf 12470512453668770955282) (lf 1004400582834143244) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 68727597867109) (lf 891806189405683748) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 112709673787531) (lf 11677491246) (lf 112709673787531) (lf 112709673787531)) (node (lf 65424633258023) (lf 123157382692916) (lf 65424633258023) (lf 65424633258023)) (node (lf 138003542139083) (lf 14966669354) (lf 138003542139083) (lf 138003542139083)) (node (lf 139105067245805) (lf 107763548586026) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 99516071190661) (lf 117660831383638) (lf 99516071190661) (lf 99516071190661)) (node (lf 532543) (lf 864786794020339758) (lf 532543) (lf 532543)) (node (lf 1876163) (lf 14093639762) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 111063828348996) (lf 3326211) (lf 3326211))) (node (node (lf 1269903) (lf 6641611576436974796824) (lf 1269903) (lf 1269903)) (node (lf 58829174317131) (lf 7600959383852160712768) (lf 58829174317131) (lf 58829174317131)) (node (lf 110016824881924623630630988) (lf 7453367388276404027404) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (lf 3162439))) (node (node (node (lf 4630814725) (lf 3219847) (lf 4630814725) (lf 4630814725)) (node (lf 92487031319405306755432466) (lf 900822184887795740) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16443482261) (lf 860285395295158292) (lf 16443482261) (lf 16443482261)) (node (lf 2023543) (lf 1098981670956531748) (lf 2023543) (lf 2023543))) (node (node (lf 5301985295) (lf 15033720928) (lf 5301985295) (lf 5301985295)) (node (lf 8120606745) (lf 138550948364346) (lf 8120606745) (lf 8120606745)) (node (lf 68725987057741) (lf 105015306551346) (lf 68725987057741) (lf 68725987057741)) (node (lf 9335178535360133824700) (lf 7748515314347014651954) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14429642899) (lf 9663905808) (lf 14429642899) (lf 14429642899)) (node (lf 614467) (lf 8264979113515059462196) (lf 614467) (lf 614467)) (node (lf 7047258149) (lf 115461539430482) (lf 7047258149) (lf 7047258149)) (node (lf 3473693) (lf 1062957271447437380) (lf 3473693) (lf 3473693))) (node (node (lf 4362346513) (lf 810731503863889944) (lf 4362346513) (lf 4362346513)) (node (lf 129207314768011) (lf 1135012667536113728) (lf 129207314768011) (lf 129207314768011)) (node (lf 1135039063399416012) (lf 9395961868) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 3162451))) (node (node (node (lf 13490135175) (lf 963877532305375248) (lf 13490135175) (lf 13490135175)) (node (lf 3557187605) (lf 1008919572671741980) (lf 3557187605) (lf 3557187605)) (node (lf 118211661586583) (lf 122607492284452) (lf 118211661586583) (lf 118211661586583)) (node (lf 66528306077785) (lf 14093533220) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 149535729000460) (lf 981891933230809140) (lf 149535729000460) (lf 149535729000460)) (node (lf 103916399583387) (lf 117661435084876) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103322218701) (lf 1098983325056270396) (lf 139103322218701) (lf 139103322218701)) (node (lf 2056415) (lf 7453367414664683094076) (lf 2056415) (lf 2056415))) (node (node (lf 12550627467) (lf 7527136352371890192400) (lf 12550627467) (lf 12550627467)) (node (lf 13758931077) (lf 8265105214304626065460) (lf 13758931077) (lf 13758931077)) (node (lf 16577781959) (lf 666609713080860684) (lf 16577781959) (lf 16577781959)) (node (lf 3162411) (lf 9002956974950468698186) (lf 3162411) (lf 3162411))) (node (node (lf 1315079680977813508) (lf 8855301930079440338968) (lf 1315079680977813508) (lf 1315079680977813508)) (node (lf 59929625468941) (lf 8265105227498765598796) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911023) (lf 882786895388786708) (lf 16040911023) (lf 16040911023)) (lf 3539291))) (node (node (node (lf 11476770955) (lf 1135014318682636312) (lf 11476770955) (lf 11476770955)) (node (lf 64325524299797) (lf 112161863598126) (lf 64325524299797) (lf 64325524299797)) (node (lf 66526426767385) (lf 122607492284454) (lf 66526426767385) (lf 66526426767385)) (node (lf 16846250171) (lf 882808885621522470) (lf 16846250171) (lf 16846250171))) (node (node (lf 14161207443) (lf 918844288233209928) (lf 14161207443) (lf 14161207443)) (node (lf 35738221977629) (lf 138553095848026) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450662432) (lf 1098986074036666436) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657969217) (lf 12617187388) (lf 8657969217) (lf 8657969217))) (node (node (lf 85837127663780156267462668) (lf 83570937004056) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466157489772093634) (lf 9298059833138968330294) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 7181262891) (lf 9395552268) (lf 7181262891) (lf 7181262891)) (node (lf 3522875) (lf 129757136912476) (lf 3522875) (lf 3522875))) (node (node (lf 90068884532267569981440010) (lf 8855401009271242670104) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 8855446079352376918102) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7986913395) (lf 108861583835156) (lf 7986913395) (lf 7986913395)) (lf 3228003)))) (node (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 1974447) (lf 16912449564) (lf 1974447) (lf 1974447)) (node (lf 16309248211) (lf 12818939916) (lf 16309248211) (lf 16309248211)) (node (lf 13724936103172250681396) (lf 882803388063301668) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 918813498284261508) (lf 12215148598) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 104465887019158) (lf 105565330604086) (lf 104465887019158) (lf 104465887019158)) (node (lf 9224371956933029675210) (lf 1062972119015325738) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224719085) (lf 11409358890) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 810731505810817156) (lf 119859854639194) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1581247) (lf 963865985822670894) (lf 1581247) (lf 1581247)) (node (lf 1892547) (lf 1826904) (lf 1892547) (lf 1892547)) (node (lf 3293453) (lf 8707773037675025088580) (lf 3293453) (lf 3293453))) (node (node (lf 1564823) (lf 8264925054926368129048) (lf 1564823) (lf 1564823)) (node (lf 99739700883462732043010058) (lf 9298059838636526469184) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13429788191944845590604) (lf 8117450174931155845132) (lf 13429788191944845590604) (lf 13429788191944845590604)) (lf 3457353))) (node (node (node (lf 10000375941) (lf 3506557) (lf 10000375941) (lf 10000375941)) (node (lf 102816485367955) (lf 1008911876090232860) (lf 102816485367955) (lf 102816485367955)) (node (lf 134155184259220) (lf 882810540257738772) (lf 134155184259220) (lf 134155184259220)) (node (lf 8121147447) (lf 107758045659172) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892722831) (lf 1597560) (lf 13892722831) (lf 13892722831)) (node (lf 11511308769138041061400) (lf 119859653066816) (lf 11511308769138041061400) (lf 11511308769138041061400)) (node (lf 12839492374438441861196) (lf 1062972119552196658) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 1056863) (lf 7453376416366379712562) (lf 1056863) (lf 1056863))) (node (node (lf 7896026202252887867526) (lf 100065222246416) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1663171) (lf 864790092555223092) (lf 1663171) (lf 1663171)) (node (lf 7852564549) (lf 1099000918718709842) (lf 7852564549) (lf 7852564549)) (node (lf 3473695) (lf 9003074065242245660740) (lf 3473695) (lf 3473695))) (node (node (lf 15100813465) (lf 7527091320773662916632) (lf 15100813465) (lf 15100813465)) (node (lf 8634058123378647646346) (lf 8043744296414825070664) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584211051) (lf 134149814779916) (lf 7584211051) (lf 7584211051)) (lf 3293523))) (node (node (node (lf 1646725) (lf 13087473688) (lf 1646725) (lf 1646725)) (node (lf 64325524299827) (lf 1008926169741606940) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553951382) (lf 122608834625572) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445950943320) (lf 15838576676) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 1187981) (lf 918841538581725238) (lf 1187981) (lf 1187981)) (node (lf 7010609527555859234970) (lf 13691191372) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 794719) (lf 13154902084) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 8117450201319434911804) (lf 2023615) (lf 2023615))) (node (node (lf 15944730714125) (lf 8265105194513416765456) (lf 15944730714125) (lf 15944730714125)) (node (lf 98531217821735768226848834) (lf 8855446060660679245876) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 66528037642313) (lf 666609716570521612) (lf 66528037642313) (lf 66528037642313)) (node (lf 3506479) (lf 8707854105766852788298) (lf 3506479) (lf 3506479))) (node (node (lf 10773348927598900822020) (lf 7896107267041817853976) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 112713566560397) (lf 9298140910026889052236) (lf 112713566560397) (lf 112713566560397)) (node (lf 62129856946281) (lf 7305712375291212873748) (lf 62129856946281) (lf 62129856946281)) (lf 3293533))) (node (node (node (lf 11476885643) (lf 107214597963804) (lf 11476885643) (lf 11476885643)) (node (lf 134702322573461) (lf 123156980039726) (lf 134702322573461) (lf 134702322573461)) (node (lf 12691900407449987383320) (lf 778278) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 68727732084845) (lf 1062952873400696870) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 7748434236364146507923) (lf 927853686511222860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11658900734477227950108) (lf 16107110512) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1153045214564941984) (lf 1004418178912763974) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 17249050817) (lf 134153036005436) (lf 17249050817) (lf 17249050817))) (node (node (lf 778273) (lf 100065759117336) (lf 778273) (lf 778273)) (node (lf 8486466157489704943750) (lf 8265123229802647207990) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726059) (lf 97865930522636) (lf 15906726059) (lf 15906726059)) (node (lf 3375425) (lf 134156257230956) (lf 3375425) (lf 3375425))) (node (node (lf 837765199679471754) (lf 9298140881439586730008) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 12322920488879339945998) (lf 1135024762164019286) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7718199347) (lf 115458653700116) (lf 7718199347) (lf 7718199347)) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p27945 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f8a7e3c1d51f8d3fde18c8ff690030cd44004fef86763fba7dbc33b1f6d08661928218881b13b420641ff83a607fa101c1d3040508060e9820086b30cec1ac449f89d2127a1e0c33f07810eee19f83ba87730cfc1dc440789da101a202c4ed0809102e276840a85430c8c15042a586460a92173c32105cd0b8619082e085bf0c8416f420583a60812123c1d5048d092e0ea824a884b0d04212437d867a0df2231c4eb08c51186275846088bf13ac22f429f86460a7a151c3230545093e0ea824e84930754124424d83aa0932103c1d3040d0dfe19e837e86f70cf41bd4377867a0dda1bcc33d06f10ef619f83bc877f0cfc1df445b89d6116a22ec4eb08b90cbe18f832e894f13a425344a389d2128a250c4e90941129627484a489f7139c27d44f989ce13e227fc4e709fd40fe0e9903e9f8313ac7e04fa783aa3e9a7e6c3231f9941d601a834aa0e740b41a550718a3a18d2835d06b0c4141be310906d869641ae3c9882aa0d3085403d8202a0cf1cbc41550658b4616a429640c5818a0304015434b86660d2a27ec4d509f9418e0d682ed20c305340b9505f835e1fc40b9873b8f121cea82ac1bb20a9417633782e089ef137c27b45cb8b9a172c296505b864604c414f4831906620c26d9c3c707aa36ca82cc333006a042c816834a975f0d0419d8440956b2ad450e4b8f975e0bb45c7505793da022c49a505589be1be42798ff906512ad656282ed1569414e01f8fb2a0a3139c0df86fd09f90b8e19082e2a09f06fc27e504d8ae201b428781f30ffa1d6e3be875aa097093c01581f902ae0b92824c6cf0af21ad211ac1d10469411e33782e29fe71bec7f950458dfe0cba7d5c31f037a0c1c197475d9f561d72821c0ab04250b9619082e4a0830c8433782e4a07f162404182049b8f1b9c30c868e9b6314d42b341f1839e01b40f84daf8bae174c2964da3889211f25e0c1cf00da07d2280c7010a012cfe23b8bc0965b11bc234846d179926de4db8b2d1b3e0f1c6e34b2d936e2cb41e28da2965b0f2c4dbcdb11b5e0f446cb49a7937626964d289a7164a0ae459649a7855a0ac459f49a5937626dc4d282af134d40f6374868ea07704cc22f4f3b879a0f2479d503980620d3281bc1cf00e207d281ac60508790d3629d834c8e170f5429d85710666073c03680310e151e4e3f18792a06703a401982791f8640c67dc810a8e5f1f8c397502f8a8a1aa431a502d8f2a1cc63be87308cf7146c28e867aa057144c28a867aa0530c7c38281c5065d409e38284fea04b1bfc35a50238372408605587258fd6207c39280d4a03f171418e80ab0421407626f86f509e9406e29e8571039e01b47f181f320333e8c3a25017867a13b4275837ea0271c14809501580e207ca3b0c8350ec1404e27381c50a01404607e8424a01f3c941ea8db6a01b01e41dd500b908a1d720b8c4df09ea05c4804c7e7200f20f439a50058cd619a42964581895e2b62052c5810bb502860508015014940068028f2b20023c5a802d00507920f1c6de50059ea60f546d55003829e123a800c3cf078e3662204c4ed019210227ffc079077d3ff67fe8f2b07a636f27fec3d107ae36627fdcdb91eee0f547934ff98f0a1fb63f787ec9fef199c0a882cc9feb0c8433b8ff38b961b8a7f8c4e9064219e43714fef80860d627d3c61101fa092a0eec53703b920062a9804706c51c363c6870d10023e9a7f6c66f0dc53fae37d86ae9fd3203c3a44fe78d060f5c2cf4fe58f2e1e2a1a2c33306893f8e0e5802f03bd3f862b7859a9fbf00e47eec0df013d3f6e0e58fd984ea077a7ebc33306993f562b8859a9fa706f40a54fd18f1e203e417880e9f9f09d434286228e2b1e4c38a87578e9a076a388c7111052188a385c1f50eae1c2c3c5834c9f9b192c09e82a29f9705a404947a18f4220d43a24fc98292051c0d24fc78c1e19e41264fc581d204327e1c54104f2077a7e0c64b027a117a7dfc1af031213cc39e88450fc93ef619c85fb01d2105a7ddc10d1f731d2c396c8170e591c6e3d088350e353ede02083589f6b19b42514fb380ee026a2d0c4e70a0116762d085050b393ec62b783cb0b3d3e9e2858566800f001c0028fb09f4b047c01180ed01df038404d40ed81de03b40d247518ec220d441246b98aa23e9c2b38fa50ea110262ec84088d6f1adc36586b89f17075413f8f8a9f6317f411a4faf89da10223cec7e30f393eb636485eb10863eae42288189f5320d43d047978e161e5a7d3c007000215440f44fa5906a1ffa7d1c8350ead3e6e2b88f9a8edb04cc0d247198e321db23dec7110f793e862b38f9f8e1a20023b2c7110ec91e6638687989f3b1e9441787ba8ea71d4c41b87629f37202c2cf4f998f4220d44054f97906e1d4a3d4c7150f513e5641a87509f2715442b34f9181ae3e3e3f585bb903e1c9209dc137027600aa2dbc5bb0a2616da7c6c139026a00aa097c12f025a00aa5b7c0ab01a90ca618b8328938f014c02d802a9377271c5b782b7055626ea5b7c9c716de0aa44ec49c7856a0a9c15989c69f1703c4303824a9f1327b45f0846917b13b5e1ea8ed69f0f14cc32c861a83b7072c0ed4e379f1238da757ceaf04a6099c7124eaf9d5609547174e379f0e38dc12a8eae9f1309ac12982671c553e1e12c826f1c390d1e19983469f033e1c6e283d31f013e1e1ea83d11b85) (ReplayFast.packedGroup 6 0x1a3a85ec6eb2179455e8ab84190da6128a8aec341067e12828adc46917e54566303902ea2af1064250845f075e04ea8aac3af02b21292826c05500ba04bc826511f8b861c8c39387af1042447a8a6c3a72299454e39e87b4a2a305540d2514fa10e03528a6c6cb0d9e12940cb8faea29743240ba51498e721dd239ac4bb0e69451e7cf87f4a21310041ff854f22120e8a8a2c4191f81450e39087948eb31c4c3ac51418ace44fe7cf878ca2230c84888513d8076410c015513b8b123eba89cc55706f942de33690b6a15b071438290aca26f15fc10e8202a26b04c40a550fd838643f2899c2290b6d0dae1b5840aa263135c27f512f83160cba896c43907f144ae194817522531ce43c25127815a034a892d0dd0695448e2ca90faa2431f0c3f284f68ecb182c3264123824a048c11a87650e1d0b3e0a682f5059d447e20083870bd544762dd873ea23720642f451198d9a1b4c35a51178c861b8a88ac395222717241ff51118ce60b8c887c60b0dc508462e48210a21b159c885cf9f0e8d44263d48740a20f19dc17251058832128c881c6d308bd440633684cb0d6943fe3a281dea1fb1bf427e50fb8156171481950f9829a0bb40ba50bb85f642ea320c2f50c8143de05580d2a1eb12ec879c6eb09e9434e17d90d2859f199416750f18afe08023b6c4eb0ed943be37690ed86521a4441487808f3f1e7c3f550eb8376426a847d08f0bd141fe37a907f203942a62e290a8a1d31bf426b84f8a1cf3e7c40650e587260ffa854c6f72151438e37e84d7212543860c090a2a1bf077c86ec74f0f29436e7c784f6a1b3402c39150d78cce0e5424750d59f1a0a92869c1ad0976426a868c679094d433e20c84a68c8319940a6831909761bac0d784df0fca1f9c3b7900710520b3c166817302ea1a443478fc300da15c42fe80e70116166c4058fa30ec21fcc0f982350c82171c3fc50998b864262866c0ab2145432e01f809ca1470ca485180d2a15342a441185e8a1931cec42050c78c4e1aba862c34f0875430e121829ea18304c415250bf86d214b285ed07f09e942ee3768328a173053c25a8663091d42de1d384a4a16b14f4859d07721633fa42cf50af904217aa856c4d309fd1af60ad8679094917b61b3840b0db611822f3c5ed0d7a179a855c1af09e942a60d690a78dee0ca2852c1c30b41428e3938784a1431be4194509f8b5e18b4357509da01205d284dc6f906523fe427a5099815a0ffa84bc079014542560ba900909e9208e3c38822a127070c27f5091838613f2847d08b09ed423627a908b8fda2082844d02701a9421e3d787228e6f16ec39b50858f7a1e42841c663091942061e48e3ca0ff1a4483ec8290fcd41ee392901ca0f306fc2d0504d8056044c0a5504b80f6020c7d750438092012c0d24f919f22407281cc1890ff540ce06985e9204f1ca441150158b9e102a801c53f20dd3ff62e785f29ff70d9c2304ff3815a03527f3c6eb1fb712ec27947778eee1fc27e7c0fd0c2209327e1c68f0a721a427dfc1d520953e9601f8fa49e7700fc04d484b839e4132424c4df1f7d05c60d78170908f15047e748458a723f9a421cffd1ff513f627384fc907b0f3c79d483b87aa40e241bc66b1fe520d618e90429067139c813482f839640ca1a6c3330699207e2bb90148fdf138480147e380663f0a3eac5411fb507760e581dc81df00e407741d78396075a108c31d042107d60e781f483ef073c0fb41f3839e07ca1d2c33707491e260db8b6e89eb137c27a435f866a0d7a1b1c33506c507ae0e681ea83cf07340f341e9839a07a2109c31d04250e8619b83a083b3072c0ec41df8396077a11bc1d1046d0d261998348882b0ce420a4361866a0d821b2c33506c9104619c841088270ce4209448b89c2122a247c4e1091d0ffe27283fe8e7b1e2439e47878f121e1a3bbc7890eed1ca63c4872883131fbc0c447398fde1ce23d6c7ef0f591ece3f787b28efb1fbc3ea47278fde1c9a008c77d00211d3e3be874e8e431df439047138fc61c4a3efc7e30fbd1f363f187cc8e3f1f8c38f47bf8fc61efa40ec81f10391ec640f87b08f3f207c3cf47c590661f12414c83d10751f4641e87d08ee320f43b847f9908a1fe238bc8450e2d1f3e42287ce8f8721143e147af908a1eba3b7c8450edd205e40b88288fbb205c3ee47cb902e1f2a3bdc8170ef51dae40b876a8fb720bc3ed47a5905e1e923bcc82f0ef11c76417871c8f9320dc3e44769906e1da23f9c8350fe51c2641a87088f6f20d43db46c990921b223fec8470d911fee42586c88ff3210c364450f8ff2143a3fbc7f70a1d1fd63fa850e8fe71fcc28747438ffa143a3a0c7fb0a1d06263a081888e7f1cfc0c4473d8e86062238bc73d0311004638b80108e271c4c008470f8e1e0042384c70900211cd60d784df09ea1f9c41e8735029a05cc41d86650d1e1f94422876f04ca0b327ecc1cb0a723f62166c31905990b3e18c82ce891b1384246445189c61142229c4e308a50ff627283fc88031394200439f866e0e7a1d1c33707450e7619b839c882f0ce420b44f389be13ca278c4df09e141a60e99068a0bb0c8482e4fb589d23ed2280c4e70a01411618f9044a09f139c82750498daa412281dc4eb2075411e1909046a03b06e480e50378aee40da806c33f2019404630890109fff0cfc7ff50778a7a)) (q (ReplayFast.packedGroup 6 0x1ac1034c2f8a8a0f94615c57d0b71309640b8810956f0bec55b4b2386420c8c18f8b23164a0bb45104c0f8906105a5b1c631061d17e62fc8c64908f3e540f445f9845e17e42a18541239233dc128827f187e00cc5b191a70e9a1cbc085814519d117e68eb83210646211c66f8037185635546128c0f01d217e46178607049e09b400b801f03be1d34397879302160d2c0a0838100d117e666f88471856355460791d7184a03a401b832106460c7c13c85fb03be1d343a5872f102e042c08686210c4606a42fc4d55988a00dc13681df0e9a1e4c7eb8d53878602826a8c03923e534f600b80230139324e7eb8fd10b3530ae64980df18552d8e07292248bf30ac415c85f905ea2d8a678c6ad0b7117e630a91d7045e0c84191831f05620ae45b1814d088612a40ba87330ede0b348cb85f90c45211e6498cf106460c848b38251006e211c66ad1ed1059211e191832122ce09ec90b8f8b1aa6211c66a4999855e0ae44cc48478bea0944311867d006e1f54423874d0f263f5c1e18d511a2b145429185b899270c841918cdf006e324c7c5921722ce17d412881dd0e96205c6888d309927311466f803723ae34f40ee874b102e324c68a85fb1a2319643104c93983e34448e18c929a2300dc0ee874d0f2634449118fd707863552688c74d0f2631f42a88321064603a47eb83c31a22093c6aac01700463f72688c5f50c0e344269eccdf006e31f42a891d706420c8c192825104f2091c12480e5004617d42918607040e30bc6508d3d03b634461998c7d039a1d143a687b70fe61e4c20b85710aee3f5c2408d551a220f0c8fa523587ca47d2422c571108948ce24183a2a4631d3c0ec522f83b248b67f4859a902b481440a522b812612d47d852298cba159a913c54f0ac94896074922386420c8c8eb824f0c0e34f2910c26f03bd487e3cb878b069548767d181f4a4370ac415c8a9e98e3146c2dc4c5b98e214dc29a8c5a98e333c42a18c70a433144428d85b4a42f0c84191921581e2093a909d1ab0eba20d2908c5230c69483e32c81d9241b442c2b151e3806e478a8e4c321064633dc8e48ca6a41701b404752099f3e1592903c037224a076a902c74f03b5480e2c48083040d451e8a38566a313442c2b249e99f122f5c8c489e8a21b14dc136910ca40315dc1d051ff93da47f68fe8b78a1ff1c2487f4f89888e3e24233846f13d547f615682b11755352629982651a9147ee3de879aa3f314dc886d10d03b947de4fe84ab1405258e2a0826303bd257e237847512bd25864b0893508d2258a497c4e5016e0622496c92d055e24ba8e0c0e704c247026a4c5fd23b5350e8fb8d490cb2350a8fbc65d0cb6354a8fac57d1ffd47ce03491f1803a02728f7c25121bf437c7eb51ed8e9e077a894d12902e547ae03791e98e9a1c7c04951e78a6e479601b838923c744940ef51e18a9e0d7a8efc04d06f9477603885770745476e32b8620a3b30bd45564b118e96205c30e499b96220ac44cd51d786420c8c8eac0fd0c22093a8e9c57d0b61474601e83588e3b1c740474bb587d60d625b6cbb505622db28e1c321064a470a8e7cac5055a2aaa8e6c321064a43c2833d0670215472e08590670c4147263038248a38f0c8418f8308a38b01b4049471d8e3a1d228e1c07703fd47060858fb903b946fe019810b1f72077a8dec3850a9e36c284ec037213946ee32d8a9aa37317fc0758414a36f051408551b583be46ce31091b1902e1d2a8d7c67d061946b62fe8620a35717142f4445188de1142851c3190cca1fe25a6c6f7036e428a599ca25169a0bd459951a9806e1c541a2510f8c1e443a348c6650d21469e01981d6a34b15247db51a38c4e18b46d751a18d9a11828cfc63d08d6197a8cec18f1f5d444e05b9112a3370f546f9515f895a198c37581af21ea0bf48af5199871236c28b0c15b0cf2128a05dc6eb22c102e605c80bb005544c637e9130a32f053433282cc9067071441951958dd612b427a51938df24642893c1b9224d46460dc84f688a304a431e8450a13b150c1a54bf99f1a00ac11d82a2967f06bc0a784af213a13ca4facb2d1406278c23589f4965b2cb459f8bf89ebf2bec5668477131d277e7af89dea31f11cc2388976a31b05ac0b68d5e97ff2f1457b84af143d2f1625684bb142d290e5ff8a4308ce2f242568bd29487290c25d8bc497ff11c42328bf3095a2ffa7afc4731ebd462e09e8462978712b44bc49dfa3162f0c23a89dea317119c23489e49ebf11c423289f89e3726dc41e8f1b07aa3d7a8c4c4751f1103de07d80f703493d6e7ad8dc507923cda8c3c5951605461625b8a63897212ac53151838832116a7c0cf811e650dae06385cf06d544ee10185d1227546062ec80c9081545fe12891671c6d1dc63b88780a17f01dc85050b7a2820d22850c57f0405427e0dd90a0883f0d3c26c866d074e42dc84f849f07de065c20f85a7217e101a891c1ab0dd2022c891511b8ff2446a8becf8f01a5046608981190055447688e80d2a2f700e404d51798832117a8b8d17102aa091a8bbc5450c6945c67d391710491041e08381a902e545d63318690a29345240b95173a2e6299425e8be0a2e712ec25b8a52a2e3183c251516f807601a28b6c135053d45ae3d887eaa2d30a7c322824ca2cf03c41235165827a11828b1c13308c14586279915fa0fa) (ReplayFast.packedGroup 6 0x31040188fd70f161e543c78fa90e42203c6a3475b8ade0cdc2418b910f4e3ea43de878b101608cc41d8c39188215243038d2b0a623ec433e8689187a09f431a419b9a5610e42188d0b033601b40e7875b1a8234e46868cef067215dc29a803107923f5c3c587951f461edc64c86d7197a03ac2ff841500221fcc22480450a9a405c680475b9a5610e42188d0b0336341c2bb8c9119ce120c5c887ab0f4e1d6c3de823319521b5c64cc2c5178132462bb83cd0a6a00c47eb878b1f522e448c78c6a991b0b1c81b46d78c0e03c413f824c83371b5c0cd8c8f1922326464e853500620f242418fed0f161e543c78fa90f6e1c8440782331a9a323464f860701e209fc126902f05c9342e2188439010e139c27584e923160fdc6878d0b19d6339c66d8cef090620f490b4d0b9a56342c6378333231e20ea685c33310761e3c40787950e421e2c7d483d5006234ac2988d4d1a160e248d48c609a9b01bc2b78d47874601bc9154d0f810e0fdc27384eb09d2343c6a68d471a7633d41e48483242f2f545ed846717b9462e21884391a56462c62e8c6f18d6318429a803107a62814241806f0f161e543db87210466315c30380f104fe09341688c5923eb05b4049518b8a8a10e40438d2b231610e421884e923ea339c66d8cef198e120c0b68a16a3eb00bc29b918f069628141c48d40a31f00bc29b8714a3171aa41f88b368e1f1ef4387512b878e15bc3dd87bd0f4a1e441d18003069943b60269016a1c315bc1e58483073931c627584ed21c11c463888790969f14446384a2796a2289c2578b4ea1c301341c783789fdb0f247eb4fdd869e11ac5e34fbb89d213b46a7c0830b120f0269bc607049927ee00e809a93df139c27489ef072a27ea4f7c4e709da27bc23389f099ef0b441854ccd89d613a466b4b09806e2c22502c3d31fad27ee4fd846713f927fe31886b292e325c450289fb097627fa502c4af096a281265bc1a1032610d40a54211816e0842616c1af183613d2614c47b183b1f243c64c1ba11617aa596c4e709d611d45964c11985a309c32e8c11199a30b460d8535196e201c3c983450786330460e8437185133366138c2d1862195c6664cf381e61092666cc1b0a6a32dc4038793199a0d2a608cc11185933b62b085dd0b6530466088035183614d41a5878d1f3e32dc32e8c2699d311bc5ab4cd786824042666c0371825330627484ed197715f41dc4c1b89d613b41c083851966306a65bc53509d613b48de8c1b182a15442b38381196701341bc4c1d878a0f4c60e4ca7897a022c0d586e905f643848954ca38cf2056c17249c985f60bd44e44c9b8dda198c8764c938ade314629d8c9297870c14823497192e22f0c4b94c458df63fb261fd13f0ac925861c485352451257e4af8960987714cc8ed4c378e5e1efc085846f0829303602381e89763087c1014b9180de0f349194b8f87423e8c3a281da96c7143420b47578e3e1d5a59ec6db0be52ce63568b378afe16e259ac57f0b692cc629b81da964709cc0b38fbb03bd2c6630d85950ac12c1e88581da947301bc1e7808e8ef30b44126428980de15bc14443a18ae22f0218ad1fb08250a261e783a0846f1b4c366862f0d61081e325918a82cb01341bf416183be0bfc3bc8748815f31942fc8c3f16c602bc0b0816504b6098461d4165999a058463e8165051e2c8a0f1cd1b03c30e246934165806e150c0ef874d0f260d2c39787450e9e0584622833301ce0434085816b1a4218c43b0819f0dbe0c9418f842908be059469b85ff046e08d416382f505da326c0f18b1882cb0c8418f847708da2e3a0b0c543006e067c36f831f186e328c13981df0e9a1d2c39787930ef63f5c1a581610c6205940f0816b05ea0bb465d8bb70852117c65b846b1761078661b86d10322043408780e9028232cc2148cb709fe463c23b8a6482cb328c61b83210da206440b2810d05fe03a46598429197613fc25b8a3882cb067c19086df063e05ac65d8429155a32cc22f8cb705f603a40b28b9082c3067c19086df063e33a40b58cbb085232cc22f8cb701d2058459a816588da042a0b0c2f505da2d0426a8b3d08e22a6a057c543006e0a2465380af194633040ef874d0e961cbc3c9881706962c8c0b08ca3186e0c7c0b2816b05ea0bb465d86251682135465b84711679059661b831f021e0ab4511416186422a22057c543006e0ccc63e8321062a0c9418f8ced18a2335c60680e703be1d143a6874f0e5e04340b5816502c22c8c6a78295040e2cc458382fb03c22ce405784d50e7a2cdc3f88ca18df213d2103cb23058e081c6504ced988a17f42a1803718fa039c0ef87450ec20a3c11a4b638bf22d8c14391c696c70c8418f8b63061133a60878145196d33962a18cc5806e077a653cfdd186e09e46604c3f98ca17e463e8ca7187e0a3c0738261006647d467b8ce919e633140eb80e70e8a1d343b0872f046a04342ff816b19ca10a46764cf38066098407391f519ee33cc0ef874d0e5e46da679c321063e14f467986a9061d47d62a085fd03be08d48f9c7610e89472685d87170efd43fe0d6912a9fbb098c1308c5083c3150c01b8333039a078487f423381d608ca6aac543006e076a584c7151fad08ce2ff841683c731f40e68321064a078a103cc7d039a0c84192831f04660bb458481e383c607843a187090ada))) (q (q (ReplayFast.packedGroup 6 0x13ac2748c858c0a1092641c6070c6931ee2a2857f13dd31de13681de98df151481786a90a4616ca59fc6f1167d2d8e2418b631721318601180170135305625a8a5c97df00041a54bd583961f8c80c881e96473ee44fc4af7a312077a52cc033164527be35485b2902b03a48db478f8aa22fbc2a685510a9e43b460a8bd5189227bc128850314b2099c6458439086e33243038c8515ee1e3c8178389102a0f448d44c1593de09b45ea4c11884a11025f7cc7713de09545ea4a5993de09bc5ea49f98066042a4f7c55113f2320c4f78bd5189204ac60a8c850a06142c8f28af718f62fbc21c8c8b1822209441687b70e9e077c0028417090610d43c749f993de2f546248551190a1974281850b086210bc6458af7006e29624f7c551190a19740d084eb032613a40808145029621d44f780e901ce320c8088c7693df06840c981010296154464281450cba139c50184eb13f211944f284e913fa140c28584ed20b22bdc1a78f8913de12ac5f7878f201a10cc60a8c8b005a419c8ed4c118a06142c6884bbf989204ac69584e908622efc6358c13246a10e421b8c6118ba31bc29a83c5068a1e2c3db8c351822315a60cc0770405304664c8c48977f312460c8251177e10dc12a8267197a45646694bbf9832312409584e9190e304491a8c97177e094412a8267195645646654c9784a210c412a8267196a45646684bbf8906321c60c8c4909d613a464b8bbf193a347c2248cfc993b13ac2768cb2992f094427584ed0722059464c8c970a3a40ba64cc1a10dba0a947c54c9784aa099c6524c199892306421c8ce29923324467489b29923119c23a89ae991311245f94c199a5614dc8f14c1198223062643c43918912ed62a38041176931ee27484ed07be4032620cc41068931e60dc8f90989f0a3c0f3412b825631a2626c58f0ac1310689f8db098171a0c30d4bc58712466489f834889bb17ec310412b89ba04ac69748158aa2322238ac023023d04ae6248c0b025634ac38a83d707aa349421a8ce28e2b15c4017853709ce13a438a874d0e921e4c4078c4d0b3e338c33e84db102904ae1e18c0b005e34ac29b812b0eae4712095c12b178a302a40ac02f0a6e349440a8845087234d25e2cd2b178a0f6c21b8d2b1a6a338c68f826f23cd2f161e185710a6e31042cf8bc51a493106017853710292f1627384e9096a2f145784c0b82563eec64b4715805e2cc226ec12b19820f741e1802f1a5614dc26e8795189d13760178d2b0a6e4812244c0f1023d0e6e89f834a84bf3f5c8a18092833709bc54d412b8336312421a8d2b0e2a097c095853518b9097e0188c5c8257066c6248715086a317409583c91a0d04ae0cd8c490e2a31043ca843507361e2c62e8791102e1edc6958721086e0ccc21584a909ba315c63a8c6b181631840e880eb0bfe08cc037848900221054049808f015204ac0d5871718da1ccc32b817304be188262ac57f0409310621a8c4119c5313e6268ce28e2b10ac21b8714989b0d241c48d1e8e2b00bc6958537086a313438a8cf8989b00bc6958537189a1c5638a8c40989b34ac1cd843519ce32a407585ff04c632443a28761046a0a3c63c4c419fda341a5eac55118a90e6e1cd8c6894b30e24837439b886e10d46958537005e076c3a588170e9a1e4c6668a591fda34241cd8d1294b314dc67c8ce7073717ec1378d1083373124692839b1a0e066c1e68d2b1a3e10bc2738a5909062f54620834f17c212bc5294bd5870e31c467f4a5989ce13ac2748c0117ba2fcc1a784651881066e692819b0736341c1e6842f1a56296427384eb09d2352c69f848317aa2fc47ee8bda97ab13ac274846708e22efc1a78bd49897296432e8d4a9883139c2748bc9179a12bc5244bef8aa231ea1ffd15307fd2e0605681b90f53436c06a474189060cdc5c887a70f521ef43a0800f082d2bde2a88c78940b3e84413439b9a4a066c69584eb09da281466d8cf919d6195c63c8af709060e6c6738381070e310c66c851d06ed2bde63c81a109d61b74274891f0876404465482a3051e2e021cdc551039a195c29983370906339c621839b0bea451a502c19b1a4a34ac5f78a0514b3195c68f4a05806214d4502878d1f3e2bdc52c4bef9a562fbc2a88c8a97df34ac6a580310a6a28143c68f9f0cba296257bc5350a161544645843b006213ac2748341202228143c888170c4231dc1318c5494b30f4c01885350666021c27584e915ee344c502878b1f52310421d83412022330c0e887f307360fc45ee439b89ce13b41cd8bef095e2962621c4eb09d233ca620c4eb09d214342fa8b9119e634fa57bc0310a6a28143c8881715ee10ea61cc0f104992bde29a84eb09d20d0480880f3084a17d429185150c36188433e86831872098c65f8af7197130e629a8c7318da2bde1c48cec8f1f1544643475b8afe16ca0cdcd2b0336313462183cd00de1d6c6278c3915ee10b46208535006228143c587950e42024c0b6878f18792bde6268c4b0906139c2748a1715e205b45e28c3d0d522bda61cc06f079a094464c87b7186614dc0178c910e9a1c7c3c980931fae05b46208c3d085a09f46258c351871326612887451866324629b8fe2986b120c119478f8d521edc7d483110f1e312c2418b91046615dc61c82d118691e3e302902e8eb701bc1e68d2b0a6215bc3ad8c4b085a) (ReplayFast.packedGroup 6 0x218c157886091eb23d415688e89de3055c917438da31e0e325fec037006637ca5fbc33d253928066c68ef107923b724fbcbfd17ee27dc5004bf788ea11bc5fb49f788ce27da967c421094d4b36303824aa53b0cfc94e92cb817e101a964c9c5055e275a5b6cb8716d949de0dd81af036a25b25fcd01917f127d66a089de93d749dc4f549df93be27d28cdd289233528fe4ea81a9147d4b1e15c82b5135123e696492c72596119c47c52c9a592248a965c471258d2dd615a8b74a593245c23288fca58f245423588faa58b12f425a8bda999318b4664529d8a3e4a72961c5951b914b0603a80730349114e020809a830b18f41ae818508a5160e2c18202a57f01fc0d252bd84722f0c95dc19505454ae6009801d01454ade266849ea56b048415150c98cc612d40a790c8a567160c10048dd8daa1b3c35883ed0d6505c625c817090c7218c15888dca56318c435852af82ca0e42956c0ab14f1176e28e85230bb51f4627290670cce1f42955c18d09fd43260b990c91b8d2a261598a9a85d70bac50582ed15114aa617b887a85d70bdc1758a0ea54f18d471b52a582ae080a951c4d90d5d4a8620d845ea53f06547da529d8a4a176a94dc03f023d4a662bc85b28ffb075415047d18fa21ff28a4d01105ea05348a452978af216d2677c5d519dd090612082e2a52b286c17d8b009ec34a242964ef39de63d8477152938036009c051529185fa2842947c6d50db6106c3158612a51b08f4150528b95720ab4550528986820cf422d51cfa436473a42fc85d10be14b245fc8bd117e14b245cc8b7117214b20a8c66702a21232575caeb15f611945774aeb88e211ac57541cf839e1e2a943c6110881466e09d84609c1f106c81d4d5f9c1e466c6af52858836116a941c1bf0a014a0606581a4927306bc49c527f826645e293ec3d71b3949ee03d8202a4f33dbc79283851e8549de5dd847717c149d6331814f0d1e43240b95273a4e60ae415a897ca4e7260c15b8a8aa4e30bec50c526f85a20802936c6f109ed49ae0458a12a4d32a6c1588a86a4cf08e47e65265838a44c2931c6ad1065498657d82b1154d417e82f84f49a1334247308dcf04ca389292fcdbb0cb236fa92ec04d080d496e1818307049949660c584a2970f0ae41568b86a4af15442b14e0d89a613e26fccdf31bf20e14706525584722f0a5f2c4b917c9494e31e8452a4a31bd427b44f18dea13c22f1c55f0bc5493e26584a4a49b11d44c14185830a10022f1c4710bc5492e2a791f8a49300dc7eb524788e611d45ce45e38dea178c27b5245886240ea921c3510c66152a920c46d15dd48fe33387f8a47b29cc15c897a86cb154c1b2523b827a0a92423c8470e8948e600f8068981b154c6065237831a118290bc18d0b41476e8ed9150a2eb03e490b514b8fa21e023abc02f0eae482a048c02f0eae02423d0c14f229645d20bdc7a1074505e6168828682ef05dc0bd81788e6b1bac39a4bfd980e281c2348bfca4670b44187522f82a6271a3bcc27d0ef148ae03a809a9cab00f40344d739c8a35cc1e48e5488c7012c231522582b60b9a911c15b0621485e169824ca427133420c843a967f11d459f520588ea2be28fac63f024e40e28f7c6f1036a11d427b49fb802627ea8f2ce6104b2389254fca9f15560a9c56251e3931e119c4c551db88ea11bc575515193262bec2348aee8f3b00fc8a847558eaa1e7440051c1870639228dbc07501453cfe00a8f3ea3332b4415c8ab8a32f0abc4bf518f8f3e13da8c5c2d704092a7e15582b5153d46262388984a2d72a742ca8a8ea2cb0d74229515981e2092a0e7cfa3039d454e26c80a0a2a3047c011809a812b046c1454091812a000c04845e38fd620742f14d879b0e0f1c6c15147a28e38ec1e78d66a28f0f541e38d6aa28738f41ea8d6c9ec30f246c84f3f803a01a26e4cf3f1ec20f246e4512181ea092a88ac039013d30fe026837a869330fc1a450f981ce327a5e2c535178943d629e922e9a2314cc68850df80da47d2605c53918153fb601a8fec99270f1c64950db8066470286bc5c5242543360db90cc8e6b0bcc39a486f835e21ba673c1b919cd42ee06f917a88a3119c228509b805e076a63bc03318ed27be2a289eea0ff00c47f64c9d8a6a3272622c321188925862a88960a0eb0c1c508492f863a24ba837c0b72229419e0a890d6a0b306e484d4f918a863e4280cc1390549404617a91969fc7134c27d4fdd835a42ea41dc1af21e9207e199883a839f073c40f47e383961f8a7d5c6ff1f553e4601b83489f1301041ef90969a9b150c66941f380da15c40f94d47806e47ba662c5351989350632591649a7312ec83f4d1389ea45ac2004d0f80a20de2686c55506f5342e02781a483d315440f44d099a12098413c8ece9a1338241318de09a03443c126486f895e13ca436c86d10de14b23edc7db0f7533fe056878519e71c9c06a4cef8ba214b2676c4c9074e453427f818b031e1294674c6d51f5d339e055917d2039336605685c3080112660408499077d334e01b90de999701dc1024cc98d9e1b543574cbd89d2454265ac1af02e532ae0d690f8994b0abc1568a02993f17f411a44518de206d48908450993b0e1483a4c9988663492526c4e709d613a45268a5b09562972607c0e9181d325e3db8414991703a40738cb48d8712343618716990f)) (q (ReplayFast.packedGroup 6 0x17a43ae821290371bbc4eb410f8b92444c0878212830b170c377855f0bd6206c41087c50f660612453c8a7115200aa970c607049d4b3e288851b0b653c7e0ea812d02623c7a027c37706fa013c7d752bd8daa1b2c2f952b19f9a3f3c7e04be58dde2f92952c4d510654a8e31886b684230844889810f8f661d7a084c10f000a0422616c6f518594a8607480e71d6d48fe19e923e996b150c65a49698cde25a2946c6432541493e336924ea50b191494652778c864a1227ec1bf09f948ee29e909a9c1f190c707515d8c9648ea1ffc4e507fd30de0748c36a2af45748ab4123824e048a231c04d08c54936318828aa3c70a0c3548286a3b71ab4353828aa2a345448ed91e2a47f15542964fd18b2e3d667e883449e673ccc6e183c91eb1480601c9200a4373dc48078756a4030f8c84b51cf9e8e3c3c1c38f28a3533b7482a8e329a1b01346864f4787060e247a351999b6e3d341e48f248eaf39646db8e9d0eae3dba8cbc1d9236218928c7c195094544961e28daa893b020424e815ca1bb00d401b8dcea0db14fc01a906d0c49424603c83e50145423637a908d0bd1272e11c905c9047429c41189caa11f01c4900497392e62b0a845cce50a8600dc89250758a7e39b282acce521ba3e427fcc6b108661ad265ac53b0a6a39aa655c5370a7a150c79e4ca59cbe0f1c72849ff860e27fa650c0370479306e2fd90028c4717f43114bf78bf6188a59fc62f0c52172a4eec9dd1779270615789c089e700d4801409981322cfc2794b698a7a077a59fc6d50d9e2afe31892a2947f2afc55c41b3836628fa55fca1305da2aba279c06109e528ce1588b689387473c8cb899292d30c1417245e592d228ca279cc1b17ee18c418282e90452089404c86d50d9e16f435784a90bca133c56084f3249a2b12279c2e9060a28fc5608983158a2b0c37784f30fca1fac3e7881d20ea2aec5568abf0cce2cfc65085e88bcb1b3c36a80990d5e12a41148225099e1b6c4e18783103a1e143be87390efe16f465590eb0bc9194656f8475130d179618b8a1915f21bdc6528afb0bca2bc4558865109c248fa655c6db13861e0c40e87850efa1ce42de905514322be44e58ca595b62bc45588667195632861e787ee97ef02645fb4a3fa4ee28fa60dc6cf214925ce4b98a1a92d30ae44b449d593aa2b125fbc6d50d9e4ac25f2d2510abe306a4ebc55f0bd527564eb89cf13ae11c44ea4bb39306486c56249c383664b8c379832891eb329496782b9138523c68cc898490c7218c47a47d1829e12bc65a47578a6e1d5a31fc8e5121e222c48288f1123a18fc25987d096d70f244f1c543235126fe15782b9137d218e8c782b910c513c6278908b0bcd178e5b58bb2813301841148099044a16342de909100ca178c5628ac124ee1bc48478ac28bc7278c4eb896d13aa06bc2f14b6b93aa0ac45b54b878dea423a4f1c9d9248e2eca4ebc47508ee2e6a2f1c9d70bc6273a4c0c1bb0df213dc7fc909e813301840328098847b15448fc4099813208a484882250b1a16f436d823d25c6277c3c1923b103a4b8437c85e9130127164c9847315a126065c38a0692eb208c853497385da2aca11ec6db043a08a44c08099044a42440d9858d0daa1b3c26c86310d660ba497187850fda2f945908c072152299204cc0650de6089484881b3045216342de86db01320ca415c89c512e64af44ba4099a12246243c287ed04521bcc1129091036626042d7821d17ee15e436d8ca1257a1ff4100923b054a06540ce813501320a844e3823d010a33bc1ee8cb309ee49e415c89e28133025c04c8f8c99431bcc3c287ed044a42440d984f721222a9a4e2c2b9055e2712534d05d254a411a4c0c06104524244112858d0b7a1b6c0d9898114d24b8a5f2c6f909ed29a63c1881d19424b8437c85e917ca29a2971c1b325c64af455a909f214e301a971d1cf132532863c287830fda207465092e1980e272e37b85e8930301941129091036608a42bc85b50a8e18bc2c685bd0db6260435682b9055e2714150827b088926063798225036618bc11486d50d9e16f436d86b309520ae4157828b138a040495e897312ea0ca43c29189139525d6176898092e725bc4ba897293971fb439c84f31396418c4b949dd88ea277296fc4a5084925d62f18974938b26f44e185e3138946267af847523112a9e1578aa6a1231b3c84841b3a4ee06cc0d68972a5bb03f422052db8cc6053c25a848c946728cc15689768eef20ec3bb82cea5b345e426d52cf994a2e0a5c9c155259d23d647a887494772e4c17782fb14752e4e53582ed172542560df86cf0b4141f62a28c829ec3383c7b04f1f849614a40974f1b832a0674042812e936f06e484a483d936e3c6c41e83d707a63c7a6e3d07d1b8d425604584b92129011e02381ea9fb71b9c23a8fdaa5af09cc70452bb9ee619647b752378af216c28becb4105562dc239bd17d09e9033e39b80ce946f28dc4e7495984724aec1714953a46e16821b2c04706c9254601c8068925b254c49682b9056225424a9c959126a0ab44a952d5831613fa608c4cd18212c7e2348b1e963b11d42378b1c92bf05044af52d381e610ea968cfcf0dae10f294ec019004a02728f8c01323e128de15b8b3a85e70bcc51b522f831a0a92863c6d50d9e431a885d10b03b1489e1c2922692d325b41578968a31f) (ReplayFast.packedGroup 6 0x9347c882c505a21e2c9d68ea6914f396419d88a713c63b72789cfc7093d02de05580b710a24b2c46948a78aa622741338e588aa7154c12893aa90bf0f1c9d84553867638fc19d85530a6e3cd22a9c33b04a23a0c19d833d1e26154c01380290042006c45385290a2e149428f81d900ce1d143a38f3510be3e547cf92f7008d36b61e283d31b594ec61ea8daca75f15bc1e3859aa75b3e8c81b53aba11639629b6c23905420a7c369936ca75310dc1fb48c78b8a170c463939111fd011e2a98046a5970cf419f92caa74f06e439b53a58b8a42329d1c1b921194e8626992f2a73f13641f753958b761fac27a490d867a0d0427184e510d64e54486539d88e23dba492d39d12461bd4492539d8dde1bc4490539b84362292714ce6904b238a29ccc5c3170d2f962388be4a72f0cf41a0939582661172348c2f50d2113f637e84fca727022c63c53918bb20cf419f80c908194e3e2e784049f6b34dc7e780f91f694e360a681af0de2119c43787e50fce1dbc8038ff704ae05ca8a3c595211905e60bc828a9ae7451c6b9538b9cc2099c77f53898a8a16d29c3c133029526ce351869b0dc526a64d4847708e226ca4d4cb4b08ea26a29c2c13127070a949c0c5570c96477a9bfc69d169d4df637a855f08e20e3271dc1af095e417a6cbc4bb035e42f26b5cd971ad600c471d4d97805e00dc6cb537b8b9e34328abc4cd22ad4de62bc857b0dc5481e2a19206a6ef09bc1338f068ca3194456d52118a264842722c26d2115390e03d807d0b150ed606183b4995732ac65a8e450a62390a904c7470a1248229bace650cb2399a902d20513214dce09b845ea61f074c026833d00724c3a9b8d3631b754dbe24884daa5db136c2488440a4db2e4c26d408f80de023a935c33d06da383c29652298a6a15441a452038a760d1287dd0fb1e9946d67338e330502374287dc3c91b6d0ed61da8faea0e70f848e94c4d835e12bc27a4b19837249b211ac5fd04b208d23fad07302111e6e2a892288b1349ac4a1433581061624101400f8892153c19a86570bf62c64007800b06c61e6c3cb8799102e1ffc3fa8c4d0c3543962fd91b4963317ec2a785390892195c20a87b90f6e3e7c4128b18a06b06ac04590fa82eb053417a81748f4312d43d047b383fe030c9014783a06a18d2384c06f02da0f3404941e58ec207342fe80e70fe61c240f28c9e81a71e143d985c3015a439405687850f061c9c40e80d325da021c2c683f4a22f13ac88b52fda21e093a8e5c5fb01d2472a0aac15508421282503c3c9068d1a2e169824e82fb2db450340d780764bf2068c0d102fa035a30bc6170b261a2a9b6c19505c54dae376814f096a43fa9b4c1b7257f02b48a78cd8848319cc120486983fe01ec95f486790d2219c0155367a6b240022ffc0eb0bfd47ce07591f30bfd4d9629b81d8a103420472853639e520f547bd53618afa0efa1fcc5270a3216e21e0c3f107820fe25d9c9c3176541d629a9074a6bf0f5472f4f838a6a14fc7c1535d9ee23d341e78db6a6b7461c57f53598a4a145c2d8535795762b7c15c8986a6ab074c10c535384760a7a9a8c02d02ce024a9a7c53d245a48ea551caa315760abc56f534d8aa215924e1c32713854d2e06f89508b3f15c42cf42358aa20a3c2b387ff1f2a1d840f5800b0469310e621843aa693150466a8bf6882f17ec20b5347806e00d46e553458a8e474a04ec3df00820272423c84703b54d0e0df814a817712ec0d780baa68302ac88e45d7864a175c371533f8b5a17ca99dc4fb031610b499d533d899613e299dc4a30d9613e2268c4d122a94cbe0ac932ea62300e498853398d5216e299bc79706bd4cd626981c3838613ea999c5450b6140c68d3803301ce40c2420c8410f0e0ca2998c3e118554c9e19f8545264d28e636786cd14714cbe0aa802aa307106493b918308ba1b4c3238195027614b41db84a6a56f0eb495b52d58db6102a7fdc6fd1ff543460ad90d0a49f1bf426592d5249d19c633886750a594cb62e78faea65702fc20553298cfa15b42d953278afa14b2992c5ef0dc51efe3df882aa647139427080710aee0e92990d0fd0b6d4c7e1388d10a63b1bf427c531b873a4c04986531980f23f7a98bc7cb10094c5603c90caa60f13942709306a62717ec27084e308211f6e27084e30bf64c343ed8410a61b138426f930ca62301e4015407580ea4b047e480dd12a14c3e03b802aa10b138427185fb210a0d32986c683097d42168428410a6171f2c3cd530980e601e47d7439d89ca13842b7839ca3c3139427191e0a60f01bc1cf4f9d9f3a4c0a982c16926061f6c260530389c2138c0748412a6033ea43ec52ff87d6028297ec0f300554bee38084f8a5f31c047fe52f78562159a2ffc5ff04694bd62b783a2a097173c82590a08b331a1429c8598821f02dc0875203a566480c7d752f3837e13ea8dac5412369183630686090dc54bc630186010dc54bbe33782e6999715fc66552ed8b8617a27fdc4d509f128e61b38ffb033a102a38dca390e360a22929c12908de494a972c22d019217649728408a3231bd48c8465f8dde46443f487eb1062207432f86c50bd54bae6a18a9aa5d3115c028837c878315f41e052e78aae1b8a0c2c46b03094b9681f8218990b1114642843ca5c7171440d49d7836e0ca2454c1b70dee33fc194475d8b8a)))) (q (q (q (ReplayFast.packedGroup 6 0x2d4008470f83a20cc419d833f10e621d4438886b121a1bc40d7814f072a31346b587e50f9e1c5c24580b1016a03ac38791b8909b213442bd39710a7216c447847511152146428847308ee248a428d39710e611c443a484d867a0d0422e818d0a011b0e08d828280c7018c43d444b832a052a031c44b10ae1b0c0318885111a00c4428846b068e1e54398885308de12a426984d5098e242c48186e7029e230c21b88d08897214c42b86c308d611bc031844b112221f404584d5118a21dc42682fb214a1c1445248c587860cec19f928326cd21f626984d510fa242a225c2f70895214e42b88530d852146428888507922232461c6630a52145c5d788c30c2a18d43478251107e042c3be80e90919214e23388528d871b0c45948578d86215c48b487d85f6231242bc8d710fa018c26a88571189235e43e806310a2221444683c911ab134c48448c3867a0d0446148d19402231681488a49187379c2248dea91230cec1a08891089235bc8458d9a91230cec19e8d95211635a2446c33b067a0d0476d84491da9221619e83411b0a11246c54883a252275a43fc08b19cd21f6361886186760cf41c888f890af0bec49348538a52145c292851f1171214619e833f06823b9c2248eee8d87018c19e8341040e4a2422e93970d9a0634456461989a6220a0fbd2890d9a0cf41a0921708b902de19e834108ba063494486cd272e081c43088e908ea239428090a509a61354473885310fe237c4758ca722464e6c462406386760d04031825103ee4e5c05b86190d56110230cc5290a2e0cec1a08635088107de03182510a52145c42886c300c60944014833b00360cfc21b811f03ee2214233888b09a613540df8501110622449ac888d0c324b0a0fbc063086e1b0c43e81f70cb614a412880290496230c15588e283ef094400d8029023e04041748529067e0d0482d824d24b607dc48c90d1122643240d5806110ad21f615a88a48e5b198c376868e8d87018c361891703ef14a412885170e5a07da115c06f0aee07d20fbc52904a200a412682d1058a092c1919175004e0cec00d833f0682110408f8f1f03ee21f42248f571b82398c752822b1e6121f619d833d067e3d046d48f151c9e3a6c115c06f079200bc2a1857704563f5a0fbc25110fa09bc0fb422ba43a1e2a0fbc0210a2e009c292833b067a0cfc71c8e4718be385c6b4853f00de0f24385857720fe39343c586ad1f463ea40fb908f04120fec18985b3037a08ac940487d868211241378e568d87018c45986c310fa10dc13788c3867a0d0476884491d852276045911c8d871b0c136887d867a0d0471384491c4121465d7872d8d5618d2361c33d0682378c2248dde8897404c45240b78052006c08f406389520cec19f872d113a018c05b827b089638ac7628d811d7a0f246a6444b8e5a22742548063016e1b0c17481010a4a147c08d85170a5221b4442885104f60cec1a0844b1c3e35ec75b8863805e4392225c33d10c6112c2398383122a35f426983c91201218e29f8cf10bf618848018825000a325a428c1a9095211d448a84c709aa244c48c86e70cb649d2361c89d0e5a12a403180b7023609ec080833d0682081c3618851111e216c158887e90a30cf41a0820710fa218c180830710a2196c8458e2a90fb0cf41a0820706763af4431865b06020c1c428c875124e23cc0d491488d870cec36183831d691b0e225833d06763ac47108d7d0a860f246a3444b86760cf419f8eb307063afa05bc0290036047c9cb88d480c70ba4294802900360cfc1a08a0704f6122443e824d21a2235c031846b1535018e461814f09c6040419d833d068223440318851035602dc0b987330d861c5c2258b091e21230e18b831d2736230a584c33d0682422c72546c38f9e138c224844f0d85281e5848a07067a33c42248e211d8600dc32d8c1a99e30d048458e269613281c19e833f068211ac1c18ebf1c423b046be8ec30a8617ec835907e940f0cec19e83411d6e1124758489d8e5a2eba3b8c77120211cb621b889d04fa0cec1a08b0919e211245038e1f1af6377401792a1102a1cac39687b70e9610542838c76940f2c2467893470706281c8458dca940f0e0c19f8d9d1ac6388c40a902d140d36761c1908a99e30cec19e833f1d7e3ac47108ddf1afa4d1c2a18fed205a2052584c33b067a0d0475b8e271d82378c1c18e44940312a419d83411106240c4858441035a053c7ee81012251236e14083128ec70a3c2ff87631f2e011a1fbcfa90f1641fa0bbc3f706760cf493c40cf82ee06ac06748d3a46220b2456c32f10c5229e2a18b08816f02b405b88d32722230a2a9d2071be50fde1fb83c30aa600a419d801b067e0d044568441023e0524453885f1402236c6789045114a4aa444e4cf18a2e14942dc4a0186820cec21d85170a4a33c2456c3f70786009c19d801b068222b421e80a30786145c292833b067e217c35385b891b70cec19f8a0090bf3d6c42f8f19079e3672456c33b067e10dc4538f331b5a3c641e68d9c914f0f0c94943f787ee22b2437d0510c690fde4538e590aa6009c19d833f068221bc26c843b0d5242ec1fb486f8a52145c19d834110de18d421d486f85d214a428b833b06821334269863508820404753887d11b6235c46c86eb0fa240244374ea78a5200a419d833f04de09547698f5d1e72) (ReplayFast.packedGroup 6 0x7540e9816f20ba07bc3d788ec83df40a40c4c18903aa074c0b7905d0f521aec0b74189916e137c43c81af03aa074c0b7905d114205343618725063a07bc7098e1d041a082c0c488bb0dea0a5c44f8857046106260ea81d302de41744508e1d05961c94709820b041a0a4444f875d09be1c9418e81d50df2427c3c2877f031221843fc42918e4a082c10684df063a216a0f7c8b710f206bc0ea81d302de4174450814d0d8607bc73d84df0e4a0c741058295113e0894451909f0f0a0a440c442958e4a082c112823183aa137c392831d1146427c3c2818902420a7a0f7c8b710f206bc0ea81d302de4174450814d0d861c940f780250032213c04d82310bba0a541668d79011622ac2d6934f1d590b36392820d109e02ac26f831d05960b3444f885b852e1be43aec22711450b3626f8725063a07547e688b1044e228c37c909f0efe216c45e42958bba0064012809b109e21e40b78d75011622ac2d6934f1cfd08c6392884f015622dc26f81af03aa074c0b7905d114205340f7867d041222ec11686f510ae26dc44f8295059a1d74738853d046242ca166c857113e05bc37f86f50e4a171405584df03aa074c82e88a1063a0a5c14886f509be1c5c0c487e510321dd480e85e9059a12a42c686610d690a5639280ab063a07546ba8d79052a4472361c6c302de1c941128227109e21e445b88bb203e171437a875f20161fb440c901d189a17a425488b50b1a19b481246c383aa074c0b7905d0d86228a432c7250d8b082411646c38f5e3a52346c6c309761a32361c887095a2222346c4b5123512f63bf900b0f0a0c7405581b7106a0a6c0c4416f8d86075445188c10dda219c43c81ad1fba1e143c087391052219444c8283050a040430a86c5116a145c4508665029a418c346816f095212f42c68087225a22aa433c8a305f621e2432c52b03aa146412892a690c318dc95a485b8c7a1fe242cc7011c191b0e3618857113d1b0e42c86c3117a0ac442e4859913214ac0ea8519254d215e0ea82a1053e1b3442ac18d065d214e0ea905a90a306f482246c383aa1b0a3d4c89911420bc443c47378b763fca392c8950e4a087442747258e4a225410d88a28e4b1cdc44a87a903721c9484f8cff115d21360ea8121052a1fbe14f889e8f53225419387a88faf1c9c7f947378e6e22da14bc2cb052a0a5c81c47d3a5de0c223e1c6fb267d1ec671282571b9d1ea617487a911461ebe43c82ed11411cde44a873703a61ebc3678219031e3f8a3d7ce0d0e6d1ea60ea81d305be0b840cb86d526a91cde44a88ab043e087439b47698dfa132c336883d093e10b4357473b85de275a39bc5270a3216d494e8ffb11761cdc6de884f011621e239bc59511811c9606485d926a91c3e270814f03562272362c4b50e59145e0ad85168d7718c40ea82848d2b07540e9830520b9174e2e982188d271a5435d86928c7f1b4c3668301225e0b8a200c35d0f5e1f0c20086c522c90cee19d91928c33161c60c4529979e291c25a8bc68a4b154429b85668a3f362477c81691bd1145e0ea81d30cf20b9a253c1af0972022c39b448b8022067406180c701ae052a236c53f06950ffe05687a886831e2486c8834867f1da43a3433d8daa1aca19dcf8f0f110c5e18b814f23910cc6181822c86371b4c35942239b9236cc79083cf1b4907de0de810682ef0bc4257938c820f0c0c82240eb8906131205bc1b90e4902d62e28be480c70bd48304029844e16ca00dc2df05c2062c365832e802305dc014833b00360cf41a0801100c6081c944845d272e1b340c6843b087a047c14088ac8163496c822406380c602c403388f881630d04008833b087a046c21d85290a2e21ba031c0110162018c48a8833114a149428f85170a5221b415c8916816302c429485170a4a147c4368475122d02c6233846910e9009e17d936a8023004401390ba804311fc60e834680230084008844710c10086008806300ce004401080b108d62352058c4d311ed008600880212506018a010c4d507860082031c06308de11ac058406386760cf443a846d072223f2010c33b067e4d9a008c8b3272e0044010861910a500869cb80630042214405880b511f611d447e40b5867a0cec1c840b186760cf41c8886480434e5c0148021004e006c05884d310cd02c605b84d303520cf494486db067e0d0422e819d081a065436984a7063606343668909120623fc48584e1029e1b9c3318501214a241c42a88c7015a47d2031c4d5272e00a401080270036018c26c886680c7136448284751211004619e88b325121b6c19f834108ba067420681950da6129c05b831b02424e5c103806309520cc419d83c3016202d449288570e1e06a426d80eb1246247c4888c4d072a1f946b587cf002103ae0d483c3067e0d04253822f06620cec23a891d121e24840a783950b8635ac008863f0fae0b8c5e1873b05d2041c46c40b583ee22ca058c33d11664a241a0845d031a1b342d080631166213419e92890db60cfc1a0845d033a10340ca86d3094e02dc18d8121272e12a4198833b0e1e06a40588923123e24441ca8d6b00221f4c3e787b10fca444c27a88cf0df24e6a058c12106760cfc23a891d121e0e546b5814f09c206a418d833100221f4c3eb87b10e7a444c05688c904462162008c14f03a21fbc24586c101d646e41ff87c10162)) (q (ReplayFast.packedGroup 6 0xd8c44c887906c60064046809b00520ba429585190a4e1484038878513ae1bcc45f40718d2a22840a6808d060e05cc3928071041208b404682e90a56146429385210b9e0ca445c86f9136e1f0c45543298652022c87488aa86531c9c87b872482e706dc0d58880813700644604029811a226436188a28033213c194822707f20d8c038808d003222641808029116a33b439280ab0a56146429385211176229445c40298e4a02ac04682e9063a138433188bb10f222842e281ab029e026c7fb802920161c5c42688348053023417481d50e6600a204dc08d05d207543ba876f0e7200a641c8173207a04042264019804a006404d867d00e2146429384a910661a341d3802907e90ca633e808d10ca0ca41ff830f0a2e1a321ffc86506520234174852b0a32149c29088a321d622e2194c5dd07f20f0c03883fb011a0ba467688a310f222d40db86ed0652009c25a86630f0a1e04877877d105242e47e183fe889b185414343f98cfa01c4455844f089a21941fc92f8889f089c39288bb224621e2226c8a3011a0ba445b84b721d50ffe1448f991fc10d8e45e82ab056e075444f905b10b90a6e2af84710cbd0a6637a85ea842702ac45241c9831e1682093c3bf1f5d01c63928299109e01c4090c1b90156453a038c12700e2213c457829903721c9437a84df0b8a426466c81c920de04848468b87090a121c2c741218e4a02ac45287250b9206e42578485090e0484893844f0b761fac928412183721c9405586f507fe0d6c37a84df0e4a171418e81d506c617ac7d68821103218dc226892f2016048414d821286c714c42a783871f62202c409880d0f2e1c7c7cf91c50ace000423383628b9306e4055901f19e61d7a2c7c35b0e4a171418e81d521ae17a488d88210c6e1134497812105370a6c151846111c1113e0dc872501561bd426f85c5063a449c88e8723223e113c80587f904260a6c2b541c9909e049c03888af21320a6439286f50b8a163c3af8821203e46ac2f5853103920f2c1e78ce68b2712e443f458f8e4a06e40558cf2862f106422e41c9a3ba3ea47cd4071909e0a640dc81270dea1c9403880ab0b8a42242f440718e4a171405586f5115e0c5c8578725015606e48a7872501560c5c392875f203e4264038833719b202ac2e282130aa2163c2c981b911161bd426f831d03920ffc4528387095a1a048ee91090ff61e8c31c8fa0862f06e4679429990f2213c2e48127062e22bc46086e909ca2284332814d03561c9405585c5063a075439b87730e7e1b24808812105321fba2e4c127062e172445192a5116d17260d587250156023417483270dee2d344eb830f011622bc45b88ab09ae034a18bc725024e0c5c2ee808d04120cc44604317909e172433e808d11320c0418b45c9824e19f4392808d04a20c4c4279123115642b445b4127909e049c45b88bb044e023417487251146427c3c287270f1112f61138308824f22ec25e8725004a006404d8127109e22bc2e4926509ae228c1fa839322261ed439487888b9300940938527077a1722093c0250a4e16b41de924f0e4a0c744278879115622d405581268b93009400c809b0e4a0c744278879115602ac3b488b5024f049c38744bd909e089c18bc08d061e145c39280ab063a22d443c88c1115e228c2708663029e06ac7ee85c90dda0c5c3bf81210ff218dc25e82a5113d231e0288d0a918b1bd485548c38dfe27fa459c0c7005522c626c86b6883f453420f48ad883245e4267929e914b06e483d489d88b63504321824a912b150413788d31a212246000800b0215223e13381d8911b131c27f818d22f1222e25b9146903706c43aad089103515ae3aa80468ad315ac281856881af155497340118022035a443c011262119c60088670910b00448c1487d80224cba43dc01121a921de0088b3e90eb004478d487380223bc2438c01117f121be0088cee90db00448d140b9802202e208cc011023121ae0088dae883f004420f4867802244f2430c0112099216e00890648b9700442e5485780223efa3eac01120091ebe0088f8c825f0044097413b802204ea3d4c011138d00ae008802a8a5b0044296475d8abe467a39dcc9115351c6e1f08cba8d8b21146128c0a8d870c1c46046bb869e136a345c0311ae11796376873a8ba314dc91044cb81f21a2a247c02f0fa90ed62a19074859b14dc63b409d80f20272165c13526a50a5e1ee9344852b0fb40504291860a272a118c5d10769031600882090e4a0312106cc110889082e0d7905e8247074409141ef864e17920d4c1a91fb5062611488ba82df02fc7d7408d90f207bc427820b03de06240ea81d302de417445187af035a07540e9816f20ba22840a690e311561c9428c8527045216d445d820d0dee429c45a87850cce12cc3be848f21fe419c046871b2151082e112884f03df0624814820b114607bc0c4814f09c206ac0b78231024f0754093889f1f9a22c40948290824f049c148c4fd10b9082e148820b03de03340c4816f03aa009400c809b113e22d410685ad1156022c6bc828f1ae90a4645181ef035606240ea8fcd05220a5411884e311610a560b786fd116a22c42658129209e2172148c16f0dfa07540e9905d029a4cf447742318e4a02ac18e87170efe275c37988bc841b1bf4880420b8e4a033436241ef83de082c17688a28417) (ReplayFast.packedGroup 6 0x1fc0d240bb8cca0bd405d43bd959e2b242ca8ad287770ef41dd858509451de636d855702de0dea06bc53d03b1003e00780d687f3003c1fc4773801e4de23b4c00f13651d7e00788688ea3003c97e45d7801e175a03ac00f00e91ce60078d008e6f003c960460d801e1832398c00f25e11c9e0078fc88e3b003c622471b801e443a07bc00f01ed1c4600788668dc7003c88846dd801e410a364c00f106d13b60078ff481db003c07644eb801e3e92274c00f0dc5069600781a4890f1aa446d4415801e231c1bd43998a6628143104395a30a0e6218ac535069504ae03b90ba8217181c3bc400f9a3e34ac0078389001e04ac8458c68813f3f941a2400f813e349427584e909da0c546718c71001e1c6c1f384271a5634d467e8d071a3e346432b844917b22fcc1ca8be8801f338c00783151a6a34bc68f85390216121c68c410b862a338c69a85fb013e34941f48c2318e233f42248435189203a4016810b0829003e6718c71062a13ac6958d1f1a6a33f469786c91a320e1c32b85330892003c5ec46c9890e338a35dc02f0e39139e5a58467168d0c5618a8ce2821703a42fd812b013e349427384e90f821edc3988825021618845fb8b2d0cfa1aea31fc14f1c7517ae2338a9a8a2f0fa47db4487813e109c69244858bfa0a3c87c8751263d0ca61ea89e2862b027c64c4257a2820d2a0e8c3870e6d0686499893108ce24d20c9c03b00ce1222095cc8102561c9c0958c3303a2027c69282510ebe1aac36e81a1054a095c62b843318ba00d46368193029634ac3c7865d137641f45e2822726b631ca0e8c1d118ea09c461941d184da09bc629412b83a2145c36e81a1054a074439c809f1a4a10ac08082511a5604ac32e848504de30c469f8cc301e20ca41258141196e147467c90ed0712258418a8d02890b34ac32e81010256027c692842b0dba06841528c6b1826315c01f80f10912092c0a08cb70a3a3174876838912c2317c18ad3171b45074604f84371a49027e0d084e709d61b7418a8487013e0a940e882a9056e2df45c184690e21074636e81a1013e3204152848708720c540a08d2b09ce13ac388865d13be2a6c1c082810c7e1e8c62e409f862a050404f84a909ce13ac0e8848508760d3c4ef85179a9609bc6364485890e074439c8251020204ac18a8141199a03cc94d8c1683a334ac6258517062a05043c784a909ce13ac2f581d1090a17d44ef83810ace34ac28b809f0786201c4028793102e0d146888cf88bd70c540a0809f09ce13ac1a7877e890f0c5462481451a3d0c5636e81a1090e0a946958c690f1e027c1e18315189210e47c586c90cba17ac54d8255195200dc5e245eb890e139c2748631023625c218ac6dd0342121c1528d2b18d214dc63b826d237e1d34072872f190e322c18a86070ed1121e6958c690a6e027c1e184a90bd61dcc080826d21b6110c66984868ee717ac63484a909d613a462487c304de09543b98cc28f8734ac63485eb0a6e027c1e184e709d2334c67c86591536046c4bb89fd095e280a3b9ccd7087518de13d83288bd71dcc624809f069e34ac634853704da0b3486d91bf0e9a1d2c074872f102e04240b48d350bd619645da86250d0618da3b9c09f069e31a469584e709d6312c3b98a9b02361dfa3d1cd2b0a6a027c1e18c6d07120d143c68f9f1a5632044b08c6c8eff277c68f477d9f521edc5b147758cfa186a3b9c26f1a691da64fc80e5191609f4125475f8ebe09b41338c3c8ebf30cc1348c58862b27e408480e906291cfe14785fe8e73096412a8c748e6f112434691fb23711c9e1368c488e2331b421c8f8b0d93027c1e18ceb0d9232e2387c54304da334a364c54304aa334a08fc03b023d1b0e29a8c408c7f34ac3c7809f078614dc292880710061e4c4078f91198e18fc67a8bbf04e6163a31fc09f07861a247d8859f0c7d1a5601a87f48d1b11244004485895207442fa809f0786352c675848518d91a0697a800d082d188e2a082630c4518fe66d8fbb191d18e65e584af149518de27584e9197e335c69d45eb820209e401981df0e96205c2f58ccd182e352461345eb895210fa2e4c535006a3f5a2c7c03323f1121629f906b2491027e04f84e715b6121404f84e90b01121604f8a4d14a6139c52884671a3d113e25784bb17bd0e6656c84ad15c10e5e29185150b690c560b58cd083a3310c222409f889e341c1e28ce3090a113c68383cd013e13ac276854703a2308c67e85b50a364ae41bf41d1890a113c68383cd066e34ac3c784e909da308c5da83811a3e0c5469a85330cae163c68c842f199a312465881d10bfa352441287f3072e0e645f6458f89d613a42c7431599022efc2168d19090603a422483151001163e2418c88889f3304227409f8b1e13b4274809f0772341a2c7c3cd184614ae11480a0813f12142c783cd18460f1467180410a36148c293885b09d613a41148d3d013e109400e8d19202e33f42958d1e8b1f12142be8d068a57139c27584e9090611245fa84b717e1145e299853718e9121e6668ca8890b113c69783cb1a0d113e27484ed201a34bc1eb8c22889b27244b582ef12d90ffe31f895905461b2c42a43f98be24c921b1c5a50b5614b21a6c0c3018e0462194c0f1253505ce29f83d10d061c441a6409b849e092c13e8ca280e3227409b845c80530f8c0504019909e))) (q (q (ReplayFast.packedGroup 6 0x126c24983f098b3151c1ee91d098af151434f87730b69314e49087fc989702644894c45a40a2bfa479c1d311e5121613884848917063c245407580e601d22cfc53d0b3d113e25c844e8137181c04d475d8dde1d7241cc1af1fcd19d633a8838915705644554135826a430a3bfc6ff0efd0d8e622836298930f8c98a4c4584520062621c05f00b2019400c802a910706ac4414075803a01d230bc6ef0c2d163e2a8858e982f305c5624c41a01e3dc261ed27722a1212e2fe884a9867328c66b49d9845200644ec4c319a9a3c925bac28709960a2a590cb211cb127967a78db907923c9a24ac4db092a110243dc29f054a075449047fd8ffa21ea47ac2b313c9226644c82a716e9178e47a85e2985703e40d241118222052a16fc23f05bd309e09d845e950f380472c90db1d9127662e58a86939f491c4ec89ce984b124c2204aa195722b4415a8a8c91472b4455c82af1541217642e88bd0572228a611d27313262a24562485b8b521bec42d87d5222d30764c78afb05722b0249ac93509d1304e54e8c1315152fb65f69291158d2fe65fc8ac097eb2fd44c14c1989762c0a60bca1d05f62c0a55bc2ed156d304e17d8a0a982319b427446b58daa1ad25fcd27115f92fd64ca82fb12c92fce56982fb14252fb617c82f7143d2fa695e86b0822f045c088802a97bf2b6c4c08aba8fa71f4c1894bcf8a763d642cd4bcb924215624e2d189138a3d7a5e3cab913022b3244fccc9113d17ae54b85eb1525227e86385ca83c3078466f463987ba30aa294c529113e18e25e2c87d09412f0e0ca80850f5d2efe16d830e92071b744814bb9a09642845d7c01d06fd2eb61e98d2096e72ee45b98bbc970700d46ab4a538c8e156209bc13714a52df6296892f8c8e24ba5bdd0811ad92de62a391d096e7119c5dd4b6d864206925b3c6fb0be61b547fc4b4d969a0c4a5b2c6d10dc217ca59ec6cd16792d8e187831304720b9a5abc27d19052d3613d89d6968f22741874b3f869e27a2596c53b0d063f42076c12f005603b40a54b239fde10d41fa4b21a38238f24d5ca9b135611d45a849e793ce361a589c54906b1279e1e78ed693c304cc3264979889a25e24ded28b13ca26f415789ce8c1f183c14249bf8b4616a43ea89b28617090c185496f93ce273c4b7802713c121fe8ff887f137e274243fc87f23f9276623889d8920f241c46dc8db04de3822584c7371e7501fe03f918a950f162c296420580fe0812529c41d08b929361a78440933f267c58e8b208cef0b9c3398676940f08e4187495989da2562502c115005528063698a009407196479645878ee616ca16cc58705b128062c5892093ff19e491249fd8a8a48442d949f38b5e169c49045278e6245da28cc5270a3216ca09fc01d027d190e007837d0c86216a16cc2d90401275e173830e939716b405049c992464dfc1bd445188a22a6a4e3c5a30df616a434e89b3924213a24d4c70520f1004e009892292d735b48458d9880e33e9c038495f8af62566339852c926b445c323852c9267060425349319e723ae479a82351d0524be1b68558924f151c59b46778cee14b2492cf7f0cb23dea43fc87f05622d9a491c00f06f5248632486450a5906864af81a08ce319c448fc87d0949247640b8d10923715fc2964919869e16da09fc023027d245e356831288a326d45ac845116bd245627482e70e36193216bc2d700fe3152489c69d0d4a13a244ccb6505562e72028c051113124464888f0d0cb63c0a488c6590cba3c1a156cb13055a268a485c90b1b11243e4878ee1070e3b52487c38307123baa486ced91df60e1477446698b7219a4296490b9df23bb46f4810d1de908d632c8533046923ee47d8d8e9213142c2b2490791b6373a482c26d237d240e09f81a49203154473c48ff8c560a2a1a4c54f069122ee45d8efe91fb1a7c39843498a6a0d2247dc6591b2523e6078802a81c3038406c81a491ef012492e46af8faa1aba479c24303fa00aa477ca9f150e2a2c1578a9a91db2c8c8d348eb928224fc157894c91d30c4c919828691cf26a454d48e590fa128a471d1631141238613682711ccd143e28791d491bf475414348db84da09c473041d7a3d2075a0becb6d259205f246ccbad055a2dea46bc6890d0e3dfa46ac44909063ea43db92f5001a104a468cb9b055e2dca467c13b08b9023e017808e919317ec8d948c7a61611e2273c4e7153505ee2b7817a9183020403e8726917f39647b982631d9122ee13c8de891731c6c12548b78d121672395ce5f1cb61a24717410d81d205a4016877d0e5604323fbc5fb181d1a067e7850f8d7a335a19bc5390ade0cdc24185fb0fee143c3d287bd0d01139e273847108d62d5a05cc0b90056109404b887d075e021245ac4e90d5e0c8418648af84da09546f048ab875e1282450caeb15a22b2c2338acc913f12ec2568a44913b055c0a9802a9133116489c4803828e0524401488b81020efa440c4fb09f206348d0487f855a0ae45bc4869828a37c2433d1cf24f12196191813103492156112893c909f044408b80c487ff08e418083fe909b119c23a89f29073106495b4837883213348b0481385a23f3a401c7372195200626391790d9a13fa3fdc1bf270d1fd62a192488fdf031410c473f84b21cfa3e1c02d02d23f123d1c5331f251e3e07181a48eff19bc18186b28b0b) (ReplayFast.packedGroup 6 0x306a650ce611e5a32847484e0d8cb21e8a705cf29240e39725b5ce611b7e3d545b58f2c9be738d41378f0a91771b3445d4deb853e269a6f3d38b04d609bc7174de39b862a6a6f0c9b519f2265a431ce5b1ef236e44318f6492d325a41274dc399c64aea69ec4b92725338e32d865d1ef924e60dc89389657257c1724b05960a33e45954a0394063ca2647c6cd2555320e5e1829e9903244454d4a2394460ae44b3499da58a267252cc36d08b528a67008f6301d239646db8a591edd068e0d186e11f5d0da61b485d50809289e51384ab097228a2210cfaf080e17541be43bf804603fc21083be98633de432b8f74982321bc7d748819822109c4404c1188b61174366921697ab2f54601c02d006635b25eacdcf005e357228fcbd50a3d2ebe1a6840a85db0bb45d74c01991e3202525c3c3114d154e00b9238819f022c06741cf9496154c5fe81cf1c7d2f8e459840a848f0c8412349ed9db2229c71749eb98623962239c9eb08e211cc4f647658aae1d925accdc31cb12c7e717816d1ad92c766a68ed88aab15548ef4b119622076252cc53714b1221e4598887080d28ee00c8d3d110d268e00791de933f10ec5af842485db0bb423b8a3a933b2f8c2598c02929f267c4a7899d1345253e4cf8b1d163d24ae54d894f08ea24aa586cb0d23562d625eac16b02da35725afd2d30889096e671827304b637825a8cc0118112676233847513392c3e54d8b0f14562d7c5a88c83129d2e3618f8c11099e0c6a599c4d30889073e7c18035039d292e2a981cf1c7e3ce474c8bd51e31073e903834b1ca6073c70d45538aa63742179cb33171a0bcc5254b8d85fa0bc45c6425d84ba373a6efcf8b1f4e10f2459c0c3116537268d8861e9b87481c7924dc19e4e481c72d4db38816030c9b0433d8d9e0cf26d7c6570c3d0c6e366831a9b5b22ec22f4085810a04ea6d4cb1103bd0cce19983391e4536963ea86b29b3b3b649038e2e812305b40484d9b9c6a481c76f4d958266117c24ec6cd0da61b6c49a440387e2100c1e040fb81f612726c7c31d268133ae04580d0998f33ac71e497f806235b245dc6d30db61b7c49a41e383c6337a445c57d111503e607c824a84ef22ec6638e6104ee373a154c97f05520adc5554d0b951e2b7c15b898697d31bec5f448d191a22f325dbd17d176d0e662fd839896972d2c5e682b517352f864a4808b14312f5e5f0846b17ad2a9e5608aa715f51ac63ea86b09677248486049ff861e09ec4ff4b2791322c9a2c2c07b0b092c9e54d8b27055e2cea371c6e31a15362e5478adf056a2aea2cec59d1fd2035a6c3c0f10e7136164ff833521a136062c48ac8975f2ae455782ef15a508c61188bae9afb45745d940cb803e032c6154d75851e35fa480c54f12012e2e19a83f093b73fcc95680d48c1f183c4ed4a378ae22e2a47aca37258e23d454d497f92fe264c155897c83df07bc517896d0562290251bca37173931462b88c509ae3089c5d94bc3833a2f0a6b7c941129a0ae44944d6b80fa06926b4c36d12be24d26b1c21f0669355e508808b1281300625a8c009a97189c316852c9777110422b8bba9a8f093c8ea9372971714f491681de93b70a1490a828a939b18ac20d844092f343d47b8444d87523eba176c44d12f2276c17689cc947728ec5c54d3f8a223fba69dc65b033534d635385b6867f0b0c19f81de9a5f1bf435684f89a5730ac1254d25837a1c0c1974d2188724ea268fc251062534662b8934e9a230cb416c84e89073244c82241fb83f60862320c6411071343e49082a486ef45741bb8d0f0aae0a92150c5d91a2101461508051053d344606482189a17441c2964bbb8882111422a92d893bb27745dd4b2396460fca683c4e9001e1932681c9210541281621583f08c4b30ac12740a380ee028a30fc6250a0e187a452c11d140913ae2569195114a1f940c087cf2105036606c84ea8b07085c2c14d0190de05ba67ec4311f8133e62e28b86817b02f493d4cf5a6ee38cc1358e6699e7323c1264cf190de1012666c441092211125c5cccd17160bd45db4cef9be638fc1308eb898d3148c6344ceb871239722b5c4490ad5338e75582611bd1331e13a92d6917722ec7174af78a6e154457b49e593ca32666638c9883cf15440f34cdb805e08f266cce51079e397a669c5411f0933466158856999b28ec5204cc98d3e1a5c4d94c9399263942663c3d32249330e37387a099830c8c615916c94031b6c5004cbf8a2241c22edc24d0bb61ce2615c0f5185532e622b8390996f0d8c2e68558861b0b4c186498ba4d225f2237c46f131649044c9498b88d611dc4c54cb18a8a1dcc34b85b299531af47e74b6da59a181c07cc0f901ea2db41244c118dfe3042651c4290781186e256861a993336641e68f16960f3cb44f18e608a4b149429b8b06992f32cc8ef85d502dd2a2615c8a88967f2cfc4ef4c9181e6047a647c0f125b92b2e35389fc88df2b2c4c2846f15a131d601b8c7497e72fcc55c49b3864626ca645cef91b72059c7014c899b86059c7054c8781321da2641c6ef20693206943820c940f0a2c5038286970700c45c14c75805e00cc6ad4c7385722aea638ce011b6e059c77b4c6d8816184e36d86d50c2621ba635c13722a1024629b809098d314542d94c5fa64e0fc2086ce011b6e3d347b6810d1ec53176437840a8927)) (q (ReplayFast.packedGroup 6 0x4e2260dccb9087527be63d85d313dd2e0e63a8b828ee31dc47ee4b118a822c4260ac74b102e18848d685fb1d8d304e9468420855309441544c09a4c2263a4c5c2a913152fee5fd8f808d6b1b3c35a4bfb97f649f479b4c05814e102a5ffcf8f01a12fee1e983d11b8922362638419111a13fc3699258971b2e345f940ff832e03fa4cbc371132d036603080d897e31bc45f84bf597ea46346444bf59bda36340b48f0097e31bd457f4be198623db2595d2cf0eb62caa5e9c6a50d3a169c49a4677a59e151c28c875b0ced2f2e0138af2979329245ce8bc9004e2f4a304c609088108fe011823f18a92eb650c898114212e3660b847717e922161a98884970f4a545614b8589721f12178c2eb05e2382a563d1d9158d07ae2a881ea8c1311542ab86090c992dfe57f8b7d85722b0a088c12d02212dde29e90b124752dae007837c96d3329471e4b5180de4bd2596cbd3173e0abc5bb4b1d963a38ba595c08d16552c5e13e8676961f0abc55e4b0d97da304a585ca1305ee2ae2582c3f320022a3a578ca070625217e11283128447217c1118d3b1ae52ab624f869d24450bc655682f114212b5e26d899e93cf279c7794ad58da61b2c658412f825e04640a54a6b996630fc323903a94632e1451884b516fd29a65338e6b0a7239b2533c5370a6614c473747c595e21f1456d49698b6e0e5c59a896894cb151c59a4a6383be2da46694a438cae39621d7cad715be2b2456e818515a909765ff83ae84b7096c712825d1c5d11ae29484ad148611ac5fd8c1517e103fe0ce80ff116513de37584f694c306c46c74a5994322bf417a8ab094a338441ea8d609477376c1ea8d58883b008c20e8c2680e335040384a338b52168c5e588e2945334bc8098312944f2eb460f49d394c62bf245ccd6d1b7e09e46ae4247848e22e2222c4d9088927063068d06936f19242eb47b1915e1ec2499c9c113a512c649989b6894f45cc5138be6889f03fc0c5814a872b02b49d34181889e0e545288a670962297a0b8c4a7030205c2513d17314d612e46044a239b86379c54d49cb94462a6a427c18f033a213c0a549c394523bda4dfcdf304d6099c7344085810a11724cec5372216159a471c32311c50cde1e5833691b3270c46c499791763d824b5d17f04ed246e8f88a3a889f113c4ce41fb8c8e2962060c0c103f523e60ea88f8922b074c48d418983120062321c32112290996366864283cb09940f248e38df626fa42bc8e3138916fe1e88b2c8a5f08a44e544eb8b7e17043f943af95fa2bc425a8a188637106c5be411d814a0d3c1d780a5144e265c145828501e20c6c63492cf202609441e1838108760474275922b1e7601cc1c8852f24261d446e184ac8a5f27ec1f2852f19d20dfa275ca270876103c4cb80a5075e0a2c14280f106364b3c809838107e225ac9578b59242631146e184ea875f265c142828b144e0294078843b023a475c30883af07e227ec11680c5146606340e384f90d9a1b2c15288569467414c5848cb9023a48ac29786d504310ebe308822d018a01646218083075e086466b86d522ba215a4cbc0a507860e045198de72376265a519ccf513d517b640b861e89d72bec581894d15ea06e427544ad8bda299453584ad14c1289e05283e7144e0a2c12883ed08560e0460d4a2780be378c50bc277091238da4e1c2b914650ab61568b1693571b3c8ce49979e5a415473047519e4e415472d431ba08a063437f831f0efe0cf418d82a50ea102160ca819d010925ae08a83ab1885075e01781d692573b6482a8e2e915b2a7450584bb152d1c5600a87148bdb2d4425d84af180914be1f28c6125bd147e28f8c8a877f15fc83441cf94320bdc56040a580ce16dc0e788ad208a063c0c681a70436028400c9219077e1bfc297901304a20e042c6896b16b245443288c450bda2f840528b6b1932196c84685c315cd029665d80a5171922b62db8ffb077e16dc4cb831b115a151c02185b5166a15f45d980a100322f0c15248ad8b6e265c18d81cf04a20e040508dc116b236744b591510ca222b44954997877e10d40e78251085602841c08b5912d645443288d571f82270a495cbe102da12ac50b47c58966286239dc57f14d243c222cc45903490efe14581cf80ce073c2db858d0e764a9454d821b161e1bc41df8a988e77073c650452f8a8e10d46d241cf839e064c71b4451911604fc9b041cf80ce073a206c57f21e249ec6958a68877f24f45478a6d206a282a0e7c58d0b6e35ac13b81cf1536411481481a704362c3c1df8de105622c121dfca9b161e1bc44d5892b08ea259c4da9035132d073e13b85b71ad6086c8229029034e063c1df8547039d0efe54d858d161e1bc42db86ff063e16d494b857d0ee62e343258a2709ea1fa43f587c5103a0efa0e7c277153616346b5902904362c3c37885b7208a063c0d381cf21e20cd43bf84a909ea1fa43f587c5103a45741dfca9b0de21cec586840d1bc1073e289852f04ee35ac81485b7208a06340c581a70b1a086c58783970702410470b8b0b01fe3f341df840f0e76114467c81ce96170e5c679440da4a60d6c54c9399170e33e42de840d1615385e820824d053d382e1758a8a9ad709dc650488b911635ac9b04cdb8fde08b2650ca9b12fa0ae45454c1b9c16370c6508c1b1b3238f466d8e809837481c6b68e570062) (ReplayFast.packedGroup 6 0x251455d8a7706762b6a3b2c94515be2b2456d8add03724df238ec86100d11b861458117822e45ba2c0d1d1007a4e84034452f8baa05bc7d78409031e1404228d0130459110e2a285b2863700e48484179850e05e48ea417b879e01bc91d817b0ade0f3c42a84b516ed078612a8ece838316b42d481e123a20252093c9df1385025609386ad0636133c26a869b0d4e078429785a90b461bec2d68229003217bc11389b30516025421581c70382277c68d8451233221fa18dc12703c71ab43538a22824f089c0f0831b024e17bc2c0871d03c61a7422141e383c60fe22c0c31b045200642d185a911761b7c36981e10df6268c43344438d2e183c47741278b5208a400c85a312420c8c2d685ef07f2238c33685591a1e43041bb8f3f033a049a18dc52f03c2168c2d486fb0b5a08a400c85ef044e0c6c22189e5124226cc860866d1e7e4d82221c9bd164e046c31882870516110c18291d4863716b456441e18b52168c37d822900321b642f782270636019c0f0869d0b01078611485a3003216a437d876503c21b844b789a68ecb16a42d186fb0452006434d85819366269a18dc2290db23fec2f785a3003216a437d80670c620c6c14582850dc21a6c2158391038226cc3b285810ed11b862d485a30df60784359851d125e19b44cf431b8c62019c7fd85ef0b4608a400c85a90df61b6429785ad0d5a1a744d9839108760c6c4e08d1b19be289c4f446d9845200642f78227071e28cc2fcc067176516068a88d1a89cf353c03b83f0896f06d43e28b850b01128e25687e912e1078611480191a9616b450e413982720a7a0cccc6503c234c404381990bf232b4131819919be150c01b89630e96205c8d6865b1a35068625b88a6833328640f0819f0db20c8437086d10322066419186df063e021c21784351a36117c25184ff0342019c08d8bb522ce22d471b84e68343346c1918325063e277c03281a10bc52866114808716ca286497f85f894332d940f08321064628648e3896b25d528668e181e10db2066418f8a190509078668d843903c210e45cf83c3175b037c0504b9f98ca278c66f4b4195362cbc1578b4084bf00c412f445988b213a207bc6ff01ed07066d6819f126903de0e0832e817303dc05c4b998a3e06d2504c57d141108861108200969b00bc2924a3d84ee2a6a4b7c51b0a22332465f481d850610e4142449d9536207454b40c18a5a21ac060413f827e1612009cb4d0e0216840c882290032004c2d485a30d3617bc49a40138452004c6c09013098e2f2438084c72026004c2d081a7250616341148d8117e6127415c896e893b2e7c5cc8cc31479004e5a6849d098e2d3c38085a1031e4a0c00985ef1759004e5a787010b4206440c78229003216e4334857d265a2ebc1ac801311012ebe61f8866975b08a4289854710ce30fc79f8126893b2d3438085a1032208a400c85a90b461a6c24e83f8969b4a0c2374a39914213f42374a319b6632ea50fc49d08b5287633486b30b7119a62bd86689437063c0ce814a943314bc5a64a1584e63bda509c023002a07e43f745ed8bda1e42508cbc314020a92507c16703692836343861e906300bc13788310a1a42d2505c04d071e01a2504c54707ba16d23cec01900762ebc2a98be281b303643ce49f787ce2de24b2cfb902111e3e06d878e92a70f7c7db494f8a6215948738fd4926f00e49158f3b00e61c9c79f484d926a2daa255c66505ea365a0d0c9f703422cfc4a78ce7095621348ad91f690f31bec2f946b590d608b219ec6db0dc20cf462b86b490ab00bc8f5909a906315041378da8903b308c4be821b14da47bc3f585bb191621520aec30102b91fa61588a308f0f197432d8e6c8deb0bdc0da44f7961a2442278cbf5036908de7d3916122e107264a981c8836b287411b8a11036a259427b8a0b02360abc5068067226a284c0df84f089ef287427b8237943a06d44b29013143208dc64c465f886e20ca2f2c437108513de15a8a1089e3286411bc471046e286c2788a0d044e28441578a1c89e3287432f8a11036a25940308937037213c450f84f70fe21e1c27782b514161bd42f2936d141d1d7602e80c48deb0ba45d6465f846e3292278ca1d036a259411b8a1b044e28442778bad05d20ad41578a0b141a13c4317809489e31bec43c81b512ca04c42788d0f0a3618c435844f18b4616a4687423789e228740da896500c224dc0dc92510fd6207427788790dea28445d682b5055e0ba45058a0d02621d7432f85e70c2a163415282370d9a1924358475d836a25942af8c9889e328742788a0b056a284437ac21b036a25940308937037249443f585bb141113c651c8a0d09e2457450a44f19472283450f8a1d036a25940308937037249443f488310fca1bd427784df0c7a3224509875d0abe31145d686850d0e13c2644c1b500ce2592622c3ff043631145074a39943a06d44b28061126e06e492887eb103a0abc5088a391931311662290a294734b8c64441b5943a28e450c8cb1126e47bc15c8a110fd616ec0da821b141132e605585c5103528e665c8a1c83930d9c51c81c9081528265b78a08880302b47f984010e4532e680982b91421254e1b3895288cf119c58c4cb1943a0ae41128a1092a71b3c36d8952994b089c50d4c9980ce284a645c1b516dd322610d8a08988b17145044c318afa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x137c5d384e3174613845d28701111911de2728ba109be2e9c2718ba303922e540c3847712ae1c744e8881b175511de2728ba109be2e9c2718ba303922e54066862f175611dc68e471d89c22e942718ba309be2e9c0df81331001103638e8e8084030804206875f0a36148c09889e096cb45ac54c46238d06188a597c92107f12c9e3408f7a964b196490685d09117210c44589e4963b37bc1c38df4962f103c96d4b0991820042130c26120612b5629e90b103b52b1e4d9824694c707745314ab7836a06b40d58940952743040344a35812a477c9c7471d9aee0f5474740af815e1c7245ac0af116918960578624817302bc05c48c1815e230249bc0af126d16160578584909b02bc426478f815e1e3a50fc0af143d28ce0578bd2945f02bc5b549c7815e271a445c0af1115289e0578d94944302bc6c34a1d815e341a50cc0af1855161e0578586942b02bc56a4a0b815e321a42dc0af10b5244e057891293ff02bc6254935815e24d2481c0af120503b605780ec8a4f02bc29349c9815e2722491c0af1245038605780e0882b02bc20a400f815e003a1fcc0af07f11dce05787728ebf02bc3af4739815e1ce239bc0af0e6d1836057860c8e6302bc39849f1815e32f23b6c0af0ed91c9e05787268e3702bc38d4711815e1c4236ec0af0db913a605784e8834b02bc0d249e9a2f210648c746c9815e08a400c8feb0d92352a41dc4bb035e20ec804817493bb09541368de4930b2a6c5468a991522061454945db95a20adc4c240cb815e176c01180ca9383018411648f391e6441a4ddc3891c8925ae0da8959956e2b1a499c6d312b118be4e8806112ad18a6314862f0a591e1e057858501d91d76057805d01d91b7e0df88608da30b2c3ae447388e62772139c0af0d9a1b4c36d82e51b0d0586139803302c113fe04880a088bf2c5c1874323886e3c9a17cc9970841049e093844284d3010c244425384ce094c1348dca85ef0be417b8b2505f62cba17bc2fd05ee2dc217cca2f14420be451a431f9dba3c141948e32833f1e1c9ba419180aa017444e40af86460c7c4e080af033e064436f842708be346c0a589bb13bd0c8e499831e86430b343a5881704da1964341861e863f13fc057819f06420644191831f029610e408d8d4312d62a6a27fc9c1015e067c19086d103220c8c36f831f1a3613fc4ef928d08be351c216842f050e239c4b5c30912d524ce21a80ae91b3236449989f093ab07042ea49c186460c7c2fc49bb8da206442d049a380aa017401540af815e349a49cc535216d02be62d8cdf015e31f40188d1b073725841c4839a815f02bc60f45438cb6187a0ccc543006e076c3a68793103d02be0cc80ae926308641508d0c925f22cc20348fd9176309a45fcd9902ce3b6245ad1b701c20282206d2b30819159e2a783870acd221e1f480a0907314e441c47c18a7a47b43e0485384fa34da340cf51078e3ca47b7868108663df472e853d086a109c7028f67107303043f1482389de051423f46819ea20f2c7ba407180e21a02401cfbd0f821d3c3f140c18e96205c3a6803304f217ec61b84dc804b0094060417b8a7a05ea29dc53b275d1fa629a92268fab214c59d441d802e10723e2c065192d1da60cc880280eb066403a473b807a282a16fc3431705054e0a982de812308a404840d983320362383c1bb09de06cc03089388dc70c846b44325864a3342132c6df04c91ac601c888689cf27fc1894459811a1b8a206c31f1a2108860cc8b08827f023435841278a8a332205ec3771a8102664538cee8123024499a80988123089405e875b012215fc03081d3043a43c493783051a06269a048c0bd0eb6026426c806501320f0c03080cd01be271404840bd824e02642d785470afe088403f82250e0e019405e91cd078601842c69137012e020c1f884a901c6087416c926f081a04fc1748dc3137a219c22c85bd137606cc4f589d521d6208c603440d80ca01848ae805113be219c4988e59117e4152110c225024e288c2a38065013216bc1108251078601845c689ea844309442a383c31639080e0308bb2812339646db8f6f1dee02447b640998b6e15fc04c80f70606088204cc1d3040621cc04c42038afe08741004099824e0e5c90c85b7239a1e3c071806516f2018410e83350406219c5d791df08ae05bc8ae8099081a1ab421d420391ea49544de412780ca31ec2a280610afe074c59a906901be47343ad90e30d4e1a5c34f873b122a003c62e821d03a6080c8aa84e7087210b450f81268e77473447e8607042e1cea3b2d26320511c762d787d5126918e622f845d0aae0dea2eac5470c710a6606a902705310f161e285c88a5f380450a8e5886e70dcc37886f317350dce5e686f917390da66c08db68347068c72e85351c79068e29b85431e510256204852f0baa3ebc061818f080a0dc41b9816f06d2146c2888095034645ec290871d07e5068e2ea84050812068c0b78faf031e155c28d85110eca16cc41c822c8ecb14842ea840506d205bc1b98faf031e030c3b2871d807a1c723b2c5110a361754204840506d205bc1b88faf018614bc04a85ad0baa1014204836902de0dcc1b88faf031e030c29785110a36147429080950eca21844ef4765878621848b78553041a18d412889ea812b0d6c8e88fdf0eca16d404a85b88ecb40043b282271142) (ReplayFast.packedGroup 6 0x1562260c1d50c0e152429686990d42126c00a827d06060b448ba822d0b9627642768e4307620a741ac81a500ce3fec0e3449b936e00921d6c27d0d421a64303849b0606318412584c1045a26dc1d68549004a114a1d6c49b0606181c13e8c6104961304168822d0d421a644db80a10d5607543168d4b10da00941d9858b1e76192c1d68c848983126c35081d5167a0ecc27685cd1a95126e303827d18c20932248c5cb045911ee104872510d511de10b92b28147028c530445d814640e2209c0a322350fde0518fac87c7028c85143d381461c5a1e4c0a30e790ee605187f887671a8434c84e8874b012c8b74367845217542be8391009a0e941b28b4f0032017c1b383b906fe306c1d9849b08aa0fe21d9d10311c90d9e2ea857d07220d945a78d1506ce0ecc5af839c87670ecc4cf43a5844e17542be839106ca0e9424c83f91ac60c3c18982e716c609ec30443a58afa16e4369849720560b5426d92830a02404c0c682a317650e7662191de86cb151499c4361845200642f989c70ba90d7e33a88ba83070ac4494417f959a06d425d8ad28217180c1fc40a39a3a060c69481450306028c01a84e309be0e246148314814705fc67d8ce103060e3c051810b0866348c2a484e5176a254c1b28d2d1a0a3e748704183988e0e746948c670712138c26f909d0f221f2c32e847882ff05fc1af80a31a2e10c4623417f86c205fc0c18d4482ff0d8427284e309be0e0c0a2817e86c30d846704365874a028a1b0c0a3074a0d7e1af87b90f320d9463f435f86be4c0c1ce8c4686bf139427084e31a3a0e0c1af8413082200141e4435f89ca138c3dc87bd0f321e441af83610a062fba1e4c00b0a0e487c1b043c78a8a1a7c2d3800f0a590e1644686cd078d08ce22d8c8f08b9042e05183c9188e10dc08541c9809a45ba085c3c9188e07241a180a309c2138c1e9810b1a5a08cc66782810862319c68b87f50f161edc20885f5205d08ce69181c906860f4c61084e109be05b41f1410b83920d0c69183d30792311c61080a3103e1e443ee8385199e042c2188d1682170724610881f0f161edc05184e109c6104c11980e5195e214c08582c50e1632521e4c0a30792345c2148c2103920d0c27084df07a6348c0b483e38ba213021e4cc21039200c498187bd0f2234a418a8d1c839330840518ce1087207241e18c470146138426f8433085a348c9828d168393072467080a30a920e048e843c78d9627a20e4c39d1842028c27084df19c2311c1e38d2302d20724523933b148907266108d2302d2028c27284e10792072499d8a548393308469181690146138427181c92676296a1e4c1690146152427284e109c6137c52b888914be29741b38884878f10cc05143a5885a345a1cec0a3087233821c2c4e109be05b434484c282ff05fc23d8503266e1f1a18ac3890629060e1c284ff193905fe27284e309be0e0c23d87c70f961e5c3c883f681470f241d28c211a6605fc670804107d2060c68b93130f761e940518c9526463e246824183879205fc2138ce082ff0f242548d3302fe34b429c83a5184213840c186bf09be319c01b86231a2e0f1c7eb878b0f2a3ea43a7839d1fb234141f18491149e2f6c87f901308ed188e01b84e12626421489583c310061f046828c4704c609d403c90cb195e333c0308636878f0f0c1e393191a090f26699817f1a5a348c1e48ce107a24c342e8c7dd0f221af21e4cd2302fe34b469983a51842188c62385d109c21b1c288851306a234a463382790e1a0f2c4018d051a2e3ffc20c8d1d0792477c67d470d8d064c343ef882b1b5e34722e8c3c307be1742363cfb71a520e3c68e83c919f5188e1d28c210082348c0bf8d2d1a6610bc68b87db07860f2c84b8d048ba34c6c68243a59a6605fc69686c71a46319c2e88d17074a1f843ee87df0e9e20444159077091e21143118251199e32544098cae8d8f34cc0bf8d2d18ce1b1c67080310a720f547eb87950e9e174468b87e30856311a363c5d1084e345a2e8c5d119c21b1c6918d1d086a311c41c8c668d8f0f5c3ed45d180620f54842436589ca138c1b243c989c6137c1c386c6874b0f5c986417f9a6605fc1d28ce10ba230821d2c3c9069e34740bf8c210a8e0f24699870d1a0a01bc32d838109ca138427184df08f21f1c3e48fa9104e4c8c1d28c950a0a14343ba8b368e1b34746998d290cae175426f8ffb15f51b1e32b88c723c10fde5f7836087930fdc363817f1a6630846828ce10a7e0f221fbc6c702fe34cc61083f71a091b1e0bf8d3318421744670862f93aa28222e8cd2918ce00c4317874b0ba118be27184df0f96347432b838908f10fde27084df16f20f0c1f393071a461e9c3de87dd2626130468b8169085e311a1e4c3c907ee4c1a236c53f08da1c3480143d39842348c1e98ce089ff3f948f040c18a8203020bfc0df02fd061e0328bb482ff13fc0bf84e109be061c31786c70cfa028414a83c3192a348c6829323260212fa363c5b70786325468293231f521e2c35ec7f518cd18be97f8ce089ff08a497f8c6719c234a40bf8c951a6600dc27f8d0526461eac3a785d089ff08a40c3c3e5014105fe85f8091010e163436384e509c205fc0c386bf0d7a13fc1f284090c5e25748198bea8d7b087c85f462f9996024414a86bc873b0f1c1ce44778d8e18bc23b8ba88c5f)) (q (ReplayFast.packedGroup 6 0x36044de82272052086c564925f1492256c58d8bcd0b262f42121c43502fa45bc11dc04d10cd06ce00f81b283c7022c0da41b3a3b6262a00fc6ad011a1a6c00f85a90b462cba00fc1e3003e05f435686a7023a0a5426c808d16f23cfc370915d0516013480c86db09aa133c3ce8a3113be46641d7401f8d5a02342e581b3003e1ab442884d902fa2cd411d87d50af208b436882188477136400f82910d5a21440be86a30d4e2cd42da822d0ee6174c8ae82a120b6065c13982771309007e14884d902621ab4428817d011a1a9c28a85470b5208b4860905b0db64e0402e8055116a007c11d827715360ab401582431c1623ec486871c855b008c509824c847730e450988f8803f430436d905b02620234370828b047605242c2801e8523172c26c817d0d5a023435380a5036717bc471417d89aa06cc03286a30ee6018435680f701221a9c0be864b13be3bdc7b98dc304d62ad41488a9a8367019435680f70d4e06cc2d7854721fa0ab45058a22855b0244030817d0c96277c5118285019a0a743c780df093246643ab41b384521ab407b808d0b6a135c0d9892102fb08740be41b387ce019435680f700c21a8c34d8a0b11ea269c4339019001e45741be417d80c206cc11484a90b1a05f42f193a505591c760528d8084a737a41298e0a8e2f0784714470da0464642385cd09050e2a6a364cec91e863d8c3b18e88870b131c1c246c78266441235fd23d15051aee35d923a8d7b027424f44e989d20b5439c46b5890637f2350d1d10a22477a2edc27b22b1140650a869f0e620f1a0f0c26f03c1033e7fd85db25f6134c2ed8501038a019402c86a107224a0c0c780cf1a2a2d3c00c9327265a35f41bf40cf8bb614040e2805f2506033c35a86bd12d64db45d946bd80ca176c06782510d424bec14a8911070238bc8458e771dc22d346c146b5961a285c64046a18bb614040e292fb019e10cc21a8ffb09ef09dc14584f71535176e03280cf2052017c033822d0bb61a8435a90e90d311ad626985b68d43019400c84f90d9e1bf408e8637075b16dc9678c6918bd033e032801920261a8435686b50b6e2d3c280818b122e033c2a28b3908bd033e35086ad20261ad42db8501061e245c0c585ef0e022d3c0678547071e10d44938881140e0eb2067c6a10d5a019480986b50b6e1404187891706ce063c9969283169e12a41748391255e499c35e8441020207bc43f892d11b202b406746bd8856115414382d507f11ad626986a180ca404c00c92fb045a016451484f909f61b3c37e818f061e08644f78a13114a23a234cc5b71a6a1ab405246498a72187c31086830bf63d92321c6831df118de6308fb30fdd061e1f5818701410a660dc82988c4702ac06a9087222518266ae8df107aa381a301c53d10a9176e7fd89188ba31a7c27445cb80c20064288851b1675162e68a91768aaf0d3c60045078cd20fe2120c96b161a055c120852d03fa441a281c523032a067409d862503fa0b9227fcae713120ae455e44ed836e06c44c144e59eee1a147bc44e3803227cc3fe42ad855a26644cd4401825206c420044e18382227c0e0887889bf135497d444b8316112a261c03b01b2037c79d922b00e61c9a260c1bd226912f632b803304f21f8c8fc874b0a16205c61d44b797fe2c62239c3b30f0510762ab8375083a00aa212c25d1ed904e609c916d0ce21092231cb7317ae11942388bd88807005400e88c100d10eee0a48786830725340c1893e876f1da46a843b187a2396a1d6c229003224cc3214249806609221b0c1691c110cc647590c11add09263f1874d0e5e1d143db827926923ef425a8fc481df3cfc01c8951245603bc36e41d58bb62a3209ec46312a104be12a91f301ad038649e8a9714da06e423890211631032e03b917a802f1aac13e86a90196019400b8ddf25a2090c18182d10c5a0eb435086990c0e038423d805f0fdd038603281d5045a017c62181931422172c8ae8ac7076e3212065c60704fa032c89091750d561aa40978dde819718b407083b3053a181c13e91750d52032c097c78f002d032e070860704fa0ecc14e91750f1e03841d986a903aa1aac13e92d105a2280412183030d421a6406583ad03aa26cc61184fd00ba0154450802b17f60ec46c540e18c5a1aa4070801704fa1aac30381d50b9621ac19892d081c3089413e80611845032e13e8fc10c0e03f492d86a10d323504007864b07660754354813d22ea1aac316841910da10b4364886f1246007411682e900c2424c0708403108611cc5ef401f845a01743f740178d561a8427c860704fa0d84126801f0046005c3558fb503aa032c184832b025e154c1a784b71ed9032e303827d06c2092425e83b30982032c2a481d51f9e3f04126801f0046005c1dd44c1871e4e021ddcc5d031e04bc8a840cb84fa0d8435083bb0196086c18440cb81960cac18444bd8c0e09f41b0824d04921b6c07a82a4892325dc4b682b512cd0eee13e84bd06c309f41b08243060623ba1b0c60704fa092c2a483ad0d561a840ea83bb07ea12442e583608923181c181854903aa1ad4303827d04960eec18182d106ae336a1ddc49104fa0c0c16885490c0e45d435586a10d320754260822d136e0a8423d852d0b1610b41dd44c18a92181c0ea85cb10f1124618185490d421a6430381d50936130400786490922) (ReplayFast.packedGroup 6 0x52c02b82768c073f748a590b88463146c11845bfa2d24302153cb41176e0a9c15a8b88863f0c7c6c641738b7e14340b9460195ba25145648a7719722b7a11ace151cba389411a8e6081c309640704521879e180a16fc53d1fa900b616f802c87eb14841fa4535871e1a82250c01716ad02be2d380ae82e32ab4250408b811605c2132c6d304c914be290896e822f006408b451787022eba288c5af1465140e11c829e89c30c4c18782d5050d042e300810a88f3078c4a6445b83c624f220fc4d9083d114e33684cf118504e62f783f90ab219a209bc1370872370c56f413796f2033c09b85f10a8e1b642dc8773044e0e042ee806702722cfc325887e82733dbc7008e591d1200cc1368af6826f151c8e8845b1412151c94b9219072e16dc229801914ca04dc0218439014a244c35280a10272193423c8c830efe0c1c5104479803208b43f780f1190504e65328453026e02842178043141200641c78084826f151c94b85b708f21aa448981390c960e5c2a3838f1b86241c3858a9b026e132c4b4413988a616dc90c8547252e11e4354891308b628241cb80190c9a017c02c8671087e335c09c447988b6114c26a445b8a8e114c34c91d088a701945bc442380ee114a20ec5410a7a3dfa20dc22900321382203c26d04ce37a21cdc5350735101674080471e1d100642191d313c90ace4bb82b314810fd6288851b1a050ee61dc8037005e36621dcc97f1c790e961d28d9f005e39021d2c0370d1502060a383a4805722cc01580811f5d0ea65868313012d00b663a8d67005a37321ccc54f1271020604081a486f305b40da435187721f92119c22d0432065c22f416f817e406402d915d0ffa0eac210413d958608a44a0413b8de61bbc56140dd8dda21043964097827a10e44888097071e0e042178ee91dfe3bd477d8de70a9e0e6204bc35101ba04f421c8911086a10bc23c803d02de45bc06f813b08de18e40ca818d0466105404b8d3e846708cc4e2435181ba023401e813d085e013400e88cf00a611e421c8435122205bc103caef132625342378ad108022b9a0b7c6b7011a046c02a861b15362f144df81b515ea12d4581413d81ba00f40b7838f009a0fac09e842d14d601a20b7cde91dd23bec77b83870a5d04f606e83eb0a9200f41ac83c3086610b423c8061266a014c04b869b011a081c31c845b143e063436991192422140c141409781ba03341e18479007a02341bc8c3f083a01ac04b8d891dfa1aec71740dd81ba04f46f4838f070214ba09ec43501ba0e3c046803d02de2f8c36784f906a222cc62e813d187a3bda0b7c08d007a03741c78351087210bc09e843501e231b477b818f09f631aa09ec057022609dc497413b9e023c146c68e331e0e244434183d71061037604683a9080e037409d835501be1a8a09dc03d12a6145c43788f7027610fc211841b1166108209dc95311ee3edc36d803d085e184c09e80f10aaa1ac206ec3a92612101c01e808d07ea47442898405009a1a84015813b0d4602fc0b780dd13e23ffa351c3b707d51016202932b12350fd601e83df11ee05bc1fa4407875200f40468439085a15248d2895311ee101c04a91df027a1b6c3bc83f59f5e168c034413da076309c04b813c87530ea42a483f5086a0faa1fac3a90a920d5423c86b71dfa3be46c489111dfe0f5c3418be687530ea421c803d06b20fd41ed8b988d372cfc77b461b80aa09da1d4c08d007a0d641fa83ab07520f6c1f5842f11fa24445688ef715d64bcc23743f5807a0d6423c8b2307ea10cc1f545d18b4621d47d78421251a21ba2dad3350b0111e623c8bb50b6a24441f5842f1df6362477f8ef51c5e379c29984dd005e33522dac47913ee31645da8439085a37a4485826d1c5d15de6098d008ac329ac39d447980ca11e4219843909ab4bfc5cc447989aa177477b838f07023bec77489111dfe153c29985610ffe201c40488050f6e1f343a7881708f237a43f18e2e88f310bc21a8ef51df211242fd84110c3611e226ac065069e02840da80a508661352203ccf1080e181430380fe8a5f3bdc2c9852e87d70a2c1f5452f9df638bc774826d0066492a1f5c91114790bce46487e281c31d847ca828f193e002c0f5407b982e2fcc2388bf880f301ec03c9029037a0cbc36685cb11424914511407b80f606f48148a1b08961db45758079864e40a40de832f0d9e01ec02e805500f2086c03081b518e23bdc72c82670236038203cc06102823ecc8bd922b014201cc03c93090eda1c9c1e183790a5e38047b78e591d3a3d3443380330a6e0cfc2bb83eb0abe25e2070c0e1153501ee10d807b1a4a40a403085b481e712ec109407b85e606f419786cd0ba240ec099846102964e14079807b23aa10c471b82851901174681488a085e7086c0de8d25205201845688943159a2b3c53a82f30e1a172e450811b270d16d64a18acd159e1c3453a407b837a0cbc365808d02960644393871100f60b92179c1bd065e1b2c428808d05e616d40a5805d00aa064439382e305ca01ec47c45b5837a0cbc3658195026204b417192cd1b85168e1a68a1a82ab055478945938cba3bea2bcc14512091456030876889af09bc32c924a89ab10e428f44999b861c2a148c6970ba109de460811884e704c48904243837a130450d8b6c836705f414a801f09b21ab435381b30486))) (q (q (ReplayFast.packedGroup 6 0xc4413e8eb502c609361478e8082c73ad471e812f02c508be0598f2d058a3b641638eb50dae11a20b1c4291e45049671e802f010e3c9c4218fca8167049475a80b31be238f401782c50ae214f466e826f03be406c3a58749102e203c0b18ed905921a142cc85c50c3e079632786550cb20fda0b1c0f104f609348b3860b2182047a0afc8951e51049671e802f0a7a098c0ef87450ec20494791873f1d01049671e8263016637c4017853d03be1d24407884508563c9a059c10108e638f429e8571005e01b413c901b0922057c0b180b30fc61d2c3b5881703ca3c9432d81250c3d079671e87e30e8a09e40808615045e0794143889a83cb07947404125858a3ad43b891d5051a0afa059ce3d0fc61d2c40b87450f6e1d3c3a68279039633741998f230bf620bc0748fbd09ba1d0c3898bf70cc61b9c31d85c7024a02cc22e449594061372248ce3d04f21f8c3a6872f02021236084847390d23c920f9c06d0eb207ca0bec29507da05f48994469941e37c2233c6d71d69113613d8df085f3383c4cb886f089903fe07f8c1083fb17442d1913b0f6607f417c40bf817e15da1dec3bd0abe19c2230c24f23c5114e85f8b8a85a709bc907425985160a1c18091d4834b3d0c7648f631ee63a2412c8762818b051c0a4803b00c208b408d8a23081e0c2407882d3018a0692222c061003203243c382a0881f370c34d8a9a80af01840a481470442185401d8019087210dc218810b081e40a419780790d96015c30988e51a4220f40da8ae1151e2b6c8af8ad8881f2c34085843900c205240a382210032186c69089e71b15042e8bb810b13f903e62ed8a1b01f10ace4e58491056e0aca1f1c66d09a10f6e27c84fb0d9a48ba0ddc1b7037625221d9cc25092a4bb486742499cba3df47b382491ee90d7e17484f0862f28942388a2a859f227417242ab8aa224e2148cc3f1219083e0268a2e835319dc18741898cba12b2086cb3f0219059e7d38fcf22ba30ca034c5531e7e006403488711166013496a415b8a26148c2be8cf082b32a945878ae682a34d9467291a71be9053e474828a825318044c34119829a199422e41138aa6047a06ec3db086a21d40a540a78aa2153c74340a390fa1b1a045c1b5015e022c57680a7132204a406e894b0d422bfc15c82b705622b0c54c8aa907fe086c5598a81029a028a06ecaff014e264415c8452815f03745618113160202bc57c8aff0de2022c576863d014e26442348129056e0ac454c8aa907fe086c5598a81063206d40d484bb029a1f94424876f07c6083c167411395fe029c4c8818909b2037456182b705622a645548307254627cc917904481bb2bfc05382b9132102be0538991215a2dfa053c0af1586029c27e8b01036a01844a593a125e61a842638bca815f404c053caff014e01844a58af901162bb423387eb0b7606e410d8b6f1501029e57c80a71586427c3c287ed00c2252c0458aed08ce2bfa053c0af014e2be2057c2e900ce01e2045c15b1322037404581b51c1e10bc21a8113023610e481d8fc104962a64366904f15f2046438b408b82b62644099808b1fa62b0a045c1b502b6264404584fd15f20464030894b03561be422580af15ba4e5467540af81ba00f40ad899109fa2be408c80611296062426c80af069e0d548ab903b159e2bcc2168aff21d6053c155847102ce12da08cc0dd02b626440c484b9095e2b74579835506be49fa045c15b1322022c3fd8af881bb056c4c880611296046457c81b5035613f41c28b0115e6053c25a815115862e1c376802701ba220c350861502022cca0a8c11920262be208cc15b1322022c030894b036a046426784d915e62b745f88c4d0fd616ec6754119836a12340ad899101160464579814f02b202bc81d840f0522111408082ab0b5e1adc17487d10e66401c3e7878102a2427c559830315850aae0ad8991026602bc230808b00c2252c0c482ab24d62b3c1d98afe8557062428d85a70d5e1adc37286ff05d2220c561429182b62644099846106b640ec2468e0f011601840c4862d0c6210c457f8a9905560c5c14884730cd6409415a8ac288e7022c57f862d02b626440c4926b159e0ece2388f6c862f412491f42ab97e218c4316894b0372062423983b30b7a21bc5408ae50156344a057c08b03121b3436986db0c96191c0578aa915fe2afc1558a9882b312340ad899100c2252c05086a11b7104660ad8991026606243638419062e056421e804d023112360ad8991011606240da84b9095e2b74579927f0cea484c3238d4a81172c0404584bb0369022e0458ac3170e43aa045c15b132206d458086eb00c2252c0998fd30202046c033808b153201e456e82fd062218fc41b8af288a70894561415b95fe2df4809845316022be40da848d15fe06a43f2876f02b60ac4554415b82b63f32246c6a31531114e2298ffb15f1114e57f86a3153206d41588aa923de1f943e782b915860ffc2298ab315e6053433384af091a103c7e046a3856e2bfa0adc22f0472404455940a795861bd454c8973170e2b0c0da815b0316029c4c882b915fd056e561925515520abc57f40a795861be4030894b037206240ca815b15e631343f585bb0322035405381a48d43078c56e445b88b62a3a34dc1e123c91a66195822c8d170f0c05089e48ce34d6c56f43b384121c9443683b28c27) (ReplayFast.packedGroup 6 0x18542078e5904a20384000802f1aee35fc6dd828f000e1d4c0f540e19d9209442a081df0e8a3dbc0708e8882c3150460a81de819710d435b40b38236288a049c4351cb5023e2178f6a807f10b472b40098e06160c2f940038126008c7958e3d019636641dc923b0e8a1d347d4871f00063c5c1f990010ade023c0bd806f07462b540668f27090219f426d84511c7a008c79580cb1b32000c1f9900124761d147d48f1705121d3438f808f1f2a024c045820904363a0455d8c0d26d1000e00480031d2e40fc16881631d6900260118f2b1c7a032c6cc923b0e9a1c7c3a28f950126022c0d18f2900063a5c76c803f1be222fc2908f17066a40fc1048e81058a07a40b080090b2a4d4201fc0231e5638f40658d99007e02cc75a81631e2e05ec191416380463cac71e80cb1b3248ec3a28f951e52000c74b833504123a042a88c4e816702cc0118f2b1c7a032c6cc923b0e8a3e540018e970dae0b747c5827f01e20a3458283350106085410e84050e4e310c0e4403f80463cac71e80cb1b3248ec3a58817140600fa059ce3d016609b46f840b39c7a09bc12a80b308ce3cb2065c00302563a5a049c2290bba000c74b821f066a032c0118f2b1e2e15bc71e8d9920024d3a011cf2904c638f40498023016605ac3a38f9f15363ca40b180031d2e02440d18e8126da154411e8aab0ac60e0414785dd1d6a08fc0e590a1045a01e479f41cb83a6085c10d8a1313462eca0b1c0031d2e02440b1416b9c7a000c74b80910346077c0b1c0cb0771024e01180b31c7a000c74b80910346024c63b81df1be2414c1dc409380063a5c01182d11d6a3ca40d187450e8e3e7c0b185dd012615342b1416380063a5c7948c7b1e5a038474040b380063a5c71e826704aa3b641688eb480473ca471e80031d2e0efc2bf8091199643c481f847718aa08141dc821f1f5e3a04011826704de3b6463d8f2c8047008c00e8a9b047a0e044338f3f06f60ddc393851d08c24b3a049c57f0bba2ec410f8569003a412c1c0837b10cd00fe7968f2b1db21a1471e82750c3d000e794826300063cac01f8ed9012615142508eb51d020a3c71e82551e522a6c1408df10b1e0e0443380511555024e71e8f29034600fc76c8f2d140609bc54d8e8101261ffc40480e10e9e3ad463b844c81273cb40018f2b14063a040498f231e5215440d1803f1db238342b1838110ce177402680b30d4a1a741838305124628bc972845513fd02ce7948e811e5a000c7958e0d10ce013450181a31c7a15442b185dd0702024c791826f007e3b640f68c69259e477c1bd92e922ba0a840598eb502bf038441291ac816709ec26582590f1e08b2049cf291c7a09bc0d1803f1db20bcc6f8827b1d6a038441284dc807f38f4133803f1e5a024c33e8f29140637249b2409380063cac0498d99007e3cb450180b3078616dc1148b030d0e0a5479340b39c7a000c79582671e524d943a58817007e280c0498d991e5a2b7c1f68a0d1e4d024e71e803f1e5a1504001826719ba00bc036848f0e8a1d343a587471f461c7c40b876b1f3e02cc5e0903703e2142428685730aea3ca4501861d0ac61ba434384130bd2208440c87ad20160f64049920b05f620d414982bc81670b140598e3d007e3cb4247874d0e3e1d147d4806d005e0ba40018f2b0b6e022c1e1809321be482c4ac8f2720520f8452c8f172746170c84740b39c7a00fc796848f0e8e3e7c3a588170e8a3e8c2a082670bba3ca450185630a12142c5e0861d05de089c562403f9c7a099c79481a326ca1d143a38fa31f3e00fc6cc80b3178214240af85dd04c6158a0afc0031e5638f401f8d990166057c1338f2926ca1d147d18bc10ada08ac78b83b90e9a1c7c2a285b120e60f0c86f8f2682bf38f41338f2926ca1d2c3bd867d0d4e0bfc0b68f26816700fc16282c71d6a1b5c6f882e9117e06d201fc0031e5638f41338f2926ca1d147d180df06363c5c64690371d6a0b1436b8df1036a0a540b58f26800738f42b8803f0166057c76c816301be099c79493650e8a3e8c0fa9037000601ac78b8c491e4e1a2456a83c32229058e01f8e3d0a7a058a0afc03f1c7a14f40af81639b320ee45c7415f816638f4261827b0502057c75a41258452022a059ce3d1be200cc01f85710a7a09b40ef87451f460e840fa8d9900d642ea01fce3d0a7a0b140b1822f007e02cc79191d5051a38f47968df10fc61d2c3b5826f140611cc16040b39c7a3cb46f887e30e96205c1378494807f08bc7968e3d04de058c16285710a7a072c66e80f1007e459c8ea824f04f60ccc2fa8ed905921a1406b8b110e8a1d2440781250b3100fe0b180f10166366401f822f058a093424481310b7d09367968e3d04de035c3a5881704f63b643428f2d1e4a38f41378542845f38f40b182c50dae37c40198f2904da0b343a6872f045e09840b58f2708520934791426182c60b1436b8df11e5238f4166874d0e5e09b4246424d902a3c92117c2c51db209f40f2c0170621058e71e8eb502c637c4239826082c702cc6cc82c71db238f4261828102bf3cb42fe815e824b13ac0f240b3858a38f40598f2d1e5248ec3a587490ed6203c11781250dae3ad412a824d064e058c131c65d1e49093614080870b1a17948d7859e82c7093415e41259c7a0b140598f2d24761d3438f822f1be2163403681250d56)) (q (ReplayFast.packedGroup 6 0x25c03d835e80230704008822700ea45742fc4075802201645a7836700be019c026822900320dfc996822711662ecc165830b22d90046026937b03a208a400c821f00ea00440a58547176a18bc39d803d03fa15820e8c22900320994489414b843e17c40a580750022089c02689c9209608a40e981d1250616841c28f3f031e4d8499641d38876121c21e41d1861e0c4c26d8d8509ce09f41d9414b80ea00448ae85f126f6089c02682e9045200641e185ab0b4a36b44268a27031a02040e885a10a4e10f412884a90bc627ac87589ce80eb087c2f88227009a28bc65991df0d3a0b6451a8b4f0baa0f841d383c309f219ec16d82d50fa6094403a846b13d501d60018d4d1cb5004622a81c108ae08a4008842f0e7610b47e984e107f1004622a81c103a6089c1ba8371169e08a41fc801112a23cfc0e884931945004622a83f90be207040e985cd044e2d3c1e1837522ba115c11480192506052c0088075034f2c24502414b8cc2115422b82e90b1a052c0d3830f06263fc412881ed165a234429490bc83db000c0ebcd4d02d9074e22a8229003201349bd8c3f0be2089c1fc860d0ee60d8c1b28bbf03a645bc27041d389161c9c27041d18da616b4189830f09c219cc02c8229196e013479f811680b30d3c03381d100b2074c1b680cf04a20f0c8a889ea83a70d3c1c84059869e0e442d68059044e019c0e885f10bde16942d58229003214b4398871b050a017c5a3821f061e1b8c4af8bb905cd07462d285ab045200642f885ef0b5a149c113805f0626074449087fd0e2a13da0e8c227134d072e24c81a981ee043448c80f700ca1a9c35484d4821b03dc1a781c10bde17c439891770506151c07b806500322d3c59b8353044e01645a3845e81ef03fc35485d501ee17c42f7873104520064219854725f62de42d28363012a10b42b08a530ab2340c369849f1ae20504086846b1e8a3a2c7b28f7503a23b2a086ca871edd03fe2198bb5173103de2168433176a072c07b91e30d522a6c7fd89c30a3e0c5a07bc42d01ee10cc4fe881d03a620740d4854700320a5c63485b706ae03fc1e192cf0eb62ed40e5832d0656161c0eb8415010a193489a810c83af00640ca844b053e1cec042864c83a7151c94c92cf0eb6006411941a9906613ec0c581a881ef072c07b881d23c6089428c81a910e60c3a07bc433038601845da81d30d5203dc4738bf50565074e2198bb510be2e620e5c7b1087238dc1a180068393241c7018f791cb63d940cdc54105e505ee19a8e9e82e30d0c037416d998e39620b0c34310ce2c1c4f18e5d1c9219641cc415f9a9a000a09dc9750bcd04be26e87bf082d03ae37b813b1589032e001800700de023c06580a5887203ac0328435069e106c05240eb88720382047c0eb00de001c001815f025e10e404786431dfd057e33e808d0a8e10e41a785b7169e089c5118115012e0904621412f9dfa10e404740eb886a000a037c0070006010e21c804300de0f0c7f784350a8e023c04b406f808610e421a806f01d604bc77c8d890d062ed477e412f811e1a1c5da8db881d701bc21a80430872021c6f380970d0e3db4217865b10c501be21a804308723bfc7bc808f176a04dc6df83dd02da3d540378de703ae3982021c4350872010c0978547176a0d6421783c307ba03ac77f8f791b7e3dac7aa816d090613143ec87e10efa1c84002870881d704bc021854706b20f741e1842f176a03ac77b8f6d1b6e3d8c7a6826b02da120c26287d90fbe3ea44158b910a0a2fda075c12f0086151c1ac83dd078610bc5da84391b86025c135861f104a20ac41387b70fbe3e7c0758d771b7636e46d58db50a661e6c24185fb0822119425f40eb84d6187c416874f10561f7c2478e571cb6394458f80ea825f10e435b80e19b862c0a049c275232d023e46b84e4800f000c0708439000e3a4474686571c2a09bc54d827b1cea17f444a8e8c800f10e4003808f012609ec0af8f7f1cc23b3c147842f025e3daa0afcdc304f60944533815f02c217ec2fe81c882c3370c469862082bf057c7124093800e023c21781610cae05c472b8e5f0bf605ec3d18805102e302c049417b82c205c40478e5f000e195c21c8551039a0e1c724804d085e395c2fd8043098635b4207843511f2396c19b86c51ca2020c70c4171800e058432b819a82c310e46e18161086a3de20b0c4391cc2023c00381611eaa39847bf84c31b7e0f5c5a68381070e3d240268adf117a0d5430d85b5138905ae02688f882c33dfc0bd84c31b7d023e0038551087210d46e1862f011e10bc54d84c302e205847bc8f551ed6120c57a41618a8e05847d487b704de395c72d8e511ada17ec241806f079a2f741cf8411069e0fec2238449196639220b0c5330ffe20942b185dd0a6609bc72b8e5b1ca235b42fd874126523e1a047c27b04a215440478ecf1c4a072c7ca8161070201948fc92ff02d505862178bb502d605820e5c533104a13740e4c42f1d8d023e12881c91cc214dc147808f0e8a077c01781871b7d023e3b085ff011d0726299815e800f10e472e8f7d0a82370c0e4826f04f63b348d6828f104a20b43b0874f000e258a0e4cf7d1b86066a0d2c5311cbd05ae000802f1aea07aa070c00301c210e47b940e18c2a038413d8dc303363962070c00301c210bc30a81a5071e058e06f893681c3) (ReplayFast.packedGroup 6 0xc01e8011167a0d6c026873b26f6089c54985f310f21b9438088eb154e02940dc847101260e32052cac515062c0c19d878915d61c8c099917920761f3c57a8b170369024e32e838b0f3e2c6203ec01300fa00440068031043e17740498e5f18a2386419a8c928127004c453807d80220d0c00683d526c60e247b8401380221774006809300260d0c65a935f26c635543a38f9f269a1032017cf9f1b8615a2009c093005e0e4c001803d00222cf410f82290032089c009838f00ce1afc6b78c23176613b4438862300fa405427f402f802217740068b2719b200bc59887471f3e15a432e935c8127087c0068093002217740528e5d1ef64d3c2b783351ea102960528537005e2cc43a48747101e3e7c9a685650a12166c74740a59cbe14c4052880d1f3e03069a68e14814b397c7f083351ca1024e00885dd001a02940178e5d01263862052c0a51c323a8474f8537166248249a740a58126397468c8f7a8127024c72f894f012b154470a40938a6e426c3a48747101e3e7c7ea934d1d1d00366db8dbb1aee00341a183b9073500366db80931aba05146db80951b7e196c0068dbd0126357404a8dbf1ada1f8c45c8db70e96205c0608db51b32187c34184271b7100360498d5d1b6e02546df8d6d0fc603046da874d0e5e22e44fc80e71afe1844072800d02121d2c3b588170e8a3ea42a08d991806163400885470cb60cfc160861f0c4206b4376828d0cfa0bec286824b052e1e845ba8dab07460f0c4b440959ada024c6ae80951ada024c1368d5c812b025406140939b3210e46df80071b1236dc32d808f1b3201bc0528dbd0a72024c6b64095812a3662061c0c3028a36da061d1bf0a6e36ea04ac0e9085a36d2042c0110b6d01ee00a8013138223c202cc239060a0a0a00ac20900b22b34392805900f6228c47882cb026243040df86db010a00542c287ee810b0b2c4d1407b914623d4860905b0db6191415686df169501663928a75154223c445184ef0262140c51f8bc71146430436986cd05964a144d18ad1093618cc67140138026087c53a4013957201ec02c8013154202144508bc6810b06dc1b9801105d21e242dd87eb159a13d425492a317e501ee114894280b34a0c4784013a2ba228a008c0110026173c205819d045200640ad938f0bba01ec1e185ab07ba0f94687886700060ee404a822700b2226203dc1c10026043400885cf0816031c061818f032e08a400c815b271e1774042807b0b7217542a280030772045c01d871111f245b434d80950b120d9c0338285044e2692086c5cf045200aa042c011271e1754433407b97aa004c008938f00f6151408b89070452360422d8367051501ee0088013045200640ad85b8802707040428545002208a40098391087210cc08684a109a9004e03d801302722b4a009c07b04524bec2698013052a0da209cc07b010a089c30a858d04522fcc0bf8acd0d2643ac383883f172e1f5c4aa4085827202141148059014102166e1807b002202141c88ad0827301ec09bcdc315a102166e1807b010a04dc02c8ad0810b004403d813907862de403380cf010a35048a841399b6e3dbc7a18f731cb200bc26b408580b2151c6e1801103822cdc5a78d150c5e08a400c8139026e00f403d864d010a10bc5ea8479022f369c6dd8d6d09ae36fa059c2510626379a04ad0550166397203dc2290022219c2a3838123a216941a1806f039627dc97d8bb50382316401e85ef0be21c6c04a836314a635c4287843f0942025c4e1807900f50456136816912ca1f8a059d0550692392204ac01916763cfc629404f8702422c001402ba6124452008c095009e01640e08b4f02ca013c02c81c10bde0254008853500560164067822900322d3c33485451a2a17c436980b31222129c1f5803b01420e0456b8227043e019c8258bb31b360a9424b8bc281672b5c7f8822712d500ae0278059012a17c40e08d150bde00441fc80b30a8a287411384f700760dac11480cf0032089c03381c714460454142829d005502ce0278059012a14d42f881c1169e08a405085ef019e0e0400885dd166e16e42be8231265a065c0c7819d08b20cbc4b58c43172649b40c0888b1cfa0e9476f92291e110256027822900320db404a85ef10b5025604a804f00b2033c00882290142045c0598545044e052c6e18c168167013c04a801100b2033c1b68117045202841b780b3045200644528227003209040a5cef71b12164c23c8650822f046c059c58b144502560278067009e016404a836d019e08a400c873b09b62eec21e854508aa141a04dc28b14450256027836d00b2004411491450832019c68a80cf00321cec220843d0a8a162c9938b370cd249b404d8282809f004411485ef0be2087c059814b0b5a013c8ef804d1966083c28e904b146a0eac1f083a70cf6267c293811702a63212027c14b0b5a02cc2f785d5009e0254659414b8166477c0e08b4e81670044113822900324574026814b0b5215140598f3f0dc2269a059c227016613da0a5c04d22ba08a400c814b010245bc01d8149044207442d28a27085e069a0e8c22704520d640f6414b802201348ae82270452052c0e880a103db228c4758aa303c6000c6dd83891b6d074e83c8bb283a321640088227009a052c2d683c30022089c4f6807b17da27aa0a5c229176a07044fb858100eb)))) (q (q (q (ReplayFast.packedGroup 6 0x11444e8b2b11e628541e3833d024d016604b8ee31cfe00dc1cd400180ca3bec04b80590a6e19748f38e770f3608f43ff80011f2a07ac146828f00d73e2c75440659df6025c0298e2d1c260e242a8839b0cba00c43618d531ac9018677d80971bd201840358de91df6025c03280031df60e242a280110c0a025c845825104b610a40b38fa7122a2cd422982170a5d01964dd8ee280c337a404b8efb00c23bec6f4809701d20194035ce2d006a0e6c70940658a6e15e2030cedb137638c202dcdc721e5009e0d680270c060bec1e78c9a80b30e24001405380a6016c02c82292641016603280df044a016402d8061176645742378c4126ad016e99a805380c20164032822500f6219c5d9821d01be014c02c806500c208a4066837722ba4e044ef87c506fa05bc19a92192435016602c80db00b5016603082251846094406a828d00c20344112809d01be0d0c032812500de2f5402c915d13be3dbc72c855d0abe077c55a874b0ed60af44c08c1c80b7016c06a80d1044a027406f806500c20334092800d01c633048ae89df1ede39647b8855f230e217435d806b0f51016e02980d501be00f41a180650452024462c854713ee31a428c8bc3017e0ddc03781cb00b6038c5cc8a1920fa08e442940d5844a080a068d0fd044a070c1d48433086a01845038bb2817313240ae40a19c2a0aac72e409d80ca089403d405b812201948e880db01c6016c0298d41017210fa049c01900723ecc167407d803202040154041970213fa017c1bd040100ae01d83ba805301740df805501d9002610f800880270f7c0014009802200247bd8013005200bc0048e5d00223dec2ee90f5269e0944136800d09863812014c01100123dec340801100123dec11483d707a236ec04e80028027002472e8041044e004c128826706263bea009c009044e004c0088f7b1cba035c29e8749101e00ac7a883351d3e177416f80091eea0044114802908664dc2009c0091cba00447bd853d002617747be826f01ae1d24407802b1ea20cd474f85710b3243ac6e18ac48083004c00480110bba19f437d821f044e3dec72e8f751ffa01045f48f7d05d209bc875859d027a29cc55e868103720e4c3114041801239740088f7b0a7a1bec7fe85f3043e08a400c86ab10ee3bec44782670e9224f45368a91101e06e40158622805f15bc2b8817b1ea1004e11380130df619f400480110452177410f8f7b1cba3ff426f8ac1129206ec53f8ae315f6188c15a8393164e1672009c227043e004c941822900224be40048e5d1ef614f427f8c231ade094406b8749101e00ac35f84ed0c4500ae00880091ef617741c98b271fc1004e53f8afd0452252456080130dda021c5fc90cc8013087c009802f0006002411480410d9e01f4525802a80fb010437d87010dca021c01780030bba00246aa80930e92203c29d822900fa028453f8a85127606841ca40a18012024c11485dd0422354c16f407d94f2251c5718ae9015606849d34041805e000c2ee80091aaa1d1c7cf82270022029411485f31ffa16f40208a79157a251c1a0934d07024dec4334041802217cc2e685bd1ffa00bc00185dd001235543a38f9f0fd2024c3a4880f0a76021c052822907fa1ed439480d11276043c28b934c805f00bc219807d0142106c11382290082004495e922b0a9212844eb40a18022029400480a103b21d1c7cf8749101e00bc21992fb01264af411485dd012e2d9c21686bd01661a244e988b681673db4745865d24ad028601780090142099c04b40a18a920d0c0048007094222ba017c009002202942ee80a1005e09442618906805f0764017874681430e0403e80a1068601bc114809d0012004405285dd120e221c0598e091bb2154416940b38012024c00880a50bba00cc0598ea31eaa3de41e58a36816700cc1908b250aa23a2a050c3810022219c05080b326f621e2050c003071208a405080c3878627aa059c227016501f609580128013004c04985dd00fa00246e7812b1c3215c406a40c18872000a004c009045203044438002818301f42ee80350a560f0c061400980fa00240018035002202941a5878d1f3e004405285dd0181002672d80e7085a396c0498229013a39441e5856f01ce01f400880a50bba395c08685970cfa1cac00487ff0181002624180111f521edc8ee83a3186a38640358e25001209f467b410d901620343db8f9f1212303a073c07d0126004405282290bba39840868003013a039c728410d9cc2040401a890702e5039e341856f0796165c4068f9f148615a203ec16d070201f4008937b0be61c0443c8229110e08a404e804d0072004495e80191cb6247c0c48e5881ab03545e783430126004411480e681ab035400140e796d231241d840938022397c0088f7101ce000c29b85dd1d1e19742a8856310121d3c0498007011e2d9c58140e7802217740098f710712391432e8e070ad220243a78ce504a2130a06ac343011e10e40658e610cb22c0a063c5490941030e9148e14814b14dc0d240939cbe31dc703407d9c920e1c72c4013802601f41c08011167a000c114803d012640645494093802601f410f8093014a089c38081d2814b0e040088b3d10ae089c0088b3d0452029419880c3154e430460e40c383722c643f585bb13b603542e78c04814b2b144a68afb06762a0a049c3810452) (ReplayFast.packedGroup 6 0x4b3c00a8005010209ec0378343076a0a7c018821b0032012628b88a2803302048c080c90542013400c81ba8063058c006806f00620d0c128801101b60c9c568886702da013419f8141037500160218015016601240348005002209640bc815480d3004496780d700d2457401e91df10ce2b42024c01100864b3c00a80b3187e001402480bd01ae081a024c07f0092286c114812e800b00141f3844081af1304578407f8022010c12c817903ba16cc2a3812e8087005405980110b5e13642d386a90086370c03f8fab060a031414387d523aa001203fc0150d52370c54d890702e2005405986a900fe103c6e184d901ae42ec1e08ad1046e0ddc433407f80fe005434e86a50166169c2d791810bb201340d040d780fe010c00880150d4a02cc34e86a90b4e16bc00e821b018a04bc49185d9034101fe05980430022005406d8fab0d52087c08385af0b4e1f5403f9167081d01fe00a86a90022036c0218fab00f9010e00a80110086036c18381130d5201f64838de2808700540bd810f00861aa410d82a11b8601f436d8d0d15a2219c1149019176501f600a80b30d5205ec08780430542370c0c0820680871a7435280b30b4e16bc834807f2142085c10d81810296035c48140158166063c008811f01b6136400a805500fa04340b1804304060fc2086c4d914362e6410c810d11b901f6008811f002a017402a80db0166063c2d384d920d201f410b81fd17310056008811f01b604ac02181bb009a219c00a412b833a02cc0c784d902562e620cec10f0022047c06d80b3031e13641e1819d21762e620cec10f02f600ec0b180430fde04340b0411f8166063c26c83c300f205ec08790bb1732010c08f863102c1063e0088c69039a151431a81cd0a8a07240088c6901660f0c128828303e2065c0c7819d0092286c595822902f6093c152938313ea1b3443391a9065e2fca0f8c1c904a200440e6854525321d6c05983c30432036c03c810f21762e6421989c513d507762e980da839b026c0e4c011259e066c0e481630166010c1f881f1035b288c6e181ad04762b420e4c0b300220f8409b840911ee036c03c81ba826f02cc1f38517026d066e0b18011087210dc113416180460ee45118161009a06b20aac2a101b504be05983c310ce008c48380a1a1ba41540cf80a0816f02dc8c840b3975a02cc00681159b86084456f40b381d22eb45bc80850d4e02cc042863101d21aa43538115001a2e6423184311f82377c7578200822b003477b83791ed903f658f8e5a81d303a400885b70d522eb469a8c31173210e411040e9802216dc31880671a1502ce5d68011001a08841088c311b8501de654815480e7070c30a8dc300e600cc0808907176a298c3a58817083a1884285861f0e8e3e7c3a6872f0e8a3ea485d8f8901de01dc0a092f3021222445d683c301d23a2c7ba80b3108e2bec109809c81d31a0c25a8f5323ba3a82039c101120e370c0048e5b1cc2397400980e9176a397c341861f105a209c38c8f9f1c2a38342428e2501fa39641c381451c920b0c85d930f064e01cc49880da81d33974001803502da11b2009cdc3000b241c00281151cb6398472b8e5d0a66137419c85fb01d220944158827025e1cbc3c98f9f0902120c3e18e51001a48d472f8e15039a15442b187f30b2215b42e480131ffd04560028249000a00cc48381c903ba1d3439781151ed620547b94115806607743a588170e9a1e4c0cd86491ed208c40068115028a3d8a118c039176a424400183c51e9500164838e091c0638146ff8dcf0a661374412882d0f6e1d3c0ee8cc5000a2f5400184171f121ad20c1c31d01560f22029c053030508be02991528127014c049407d80a601f2015c0530661006600c802a80530064014422d80320be2034c05300d108ae00c89a28453014c72a422780320eb2089c0530225049e00c812681bb006406e40a38032028a112c0190c510886029868a843f014c34c412980a604a210ec0190c35081e02982068423014c23c420f8032107a102c0530845080e00c82768403014c22d41fd80a618da0fac0190a0107c6029840283db014c1db40ef80a603ba0f5c05309c50206029808083a7014c55b41d180320f1a0e3c0190eb9064600c81908387014c44341c1803222720ddc05322dd06b602980190dc1069e0298580834b014c39d41a1803221320c4c0191421060600c851082ff0064681411d80a604720bdc0530aa505ce00c88b282df006445d416980a631820b3c053044105960298d6e82b7014c475415780a627ea0a9c019119d052e00c89b2827b006449a40ed803203b209cc01913e504ce00c834c8263014c62441258032122a08bc0192335043e0298f3e821b006443640e780322182071c05320ad037e00c87ae81b7014c11640d780a6071a06ac053127903460298948819b014c49440bf80a6250204ec0531299024600c852c811b014c49d406b80a6250a032c05312890066029801880b3306457d40459bf22c741c183891bf500060008431012e014c77d80450702243c1c4808104aa4e0c035404580b2151401d80970cba0954022803700ca0e6c7384065807602347c586070dae03c48ae909d0f1a3e7c6d8854d12020e74296804d02ae23ca022c545002214dc0468edb1cee3aa43cd8f8b0c0e1b5c21b87ff051a3e542b581eb1daa)) (q (ReplayFast.packedGroup 6 0x235201cc09f00063e2401c8e5d1cc2027c0018e590cae373c0c38e5f0a663944039838f1c92159c3ff88050f6e205c6a48e250386396c34187f70c3e395c128807080e7027c00180391cc201cc6e7409f868605b401c8e611cba067c86e890708d900e6730816f0686396401c816b013e06ec03f8e5f1cba195c07f813196d204c41d840ff812a1b0a04fc16f068600e40b580ff1cae3964730853f009a385472492b90d1a0f0c04f416b8702008c590403981fe395c72c816f068600e40a08149028e145439b83c302da398432d85fb0a7e0d143c888170f9618846d1869b02d6392207fc0ff192210ac1288e5902de398432d81631cb60e0403f8e5f07621a0c2f6920282df3984001808f000e01bc0c3838f14d2396472e8e490cae159c40288171bce187a0b3c2090151057e2578212818b278c0014017802e416a004c0090189055600483bc829700243384129801204a2045c009011502460048090827b00245f8413980122d9209bc009130904ce00483ae825f0024516412d80122682095c0091369049e0048b14824700245b0411f8012233208ec0091195045e0048b52821b00245ae410b89f626ac27c40658012022c56d8a770e1a019206fc0df053d041e019865d221903fe0a4814702cd03e65c0815881ef0694026803d087210b42a48b13143629ac116842081eb0f3c5a840f1823606fc27d843501e21c9c28a842b026610dc535821d1b8602844338bbc81e341e438286fd037e13ec08d8437081e0c3451140ed898e4bca06dc393273d02a600480da811312ec80e87e71052401c3f2876f0fe21bac18c8691202205340ba86650eee022434785fd0246060c1e980a903e503ae5d681e3001903a6096844e8107286c04140278966009a06bc5dd01d5030e3b28004802300443ad40b380224cca058c011246d02be0088c7a80870044967400f84a2003a00ec547002200140678043007a0d0c03789f709f21b340d3801d009a045c50486cb09f6062c2528cd7087e061c80c901325e607bc250851e8143007c111409187861002041c055038d01fe06780048033102404180ec802b06bc0d580d0800b007c00280b3069e0e0412883c3002a01fc1f68437005a000c00c913f068d01fe050801f000a019c05980af002200541a7915d088619d412883c300fe02c4251407f803e0014059834f070209441e18750802b02cc002834f0702007c12883c300fe024413d8014816327ac057897108ea12b2057c0110186028405980af0cde169c2d7801f22ba05bc06d80b10d3a183a061c0d7003e046c06140d781ae0044352801f0166169c05085af02de02bc06d80b10515035e00f80b30b4e02842d7816f002202bc06d80b109b204f43598005015e007c059801101b616bc23d80a101ae09ec94740d781660d3c00f89cd0141030e05080af1af902c634f86970bae0892057c01f0c62007c18380111f56047400240a1803e00140598067069e09448a880c3016502460088067023901fe050800280ef0f0c0af40699066134c042401580061a6c82a8234801f003c00a869a80870d0c03781ca803f003c00a840e801f003c8098005002a007c00889fd001e404c00880b3142a189c0e88390801f151400a810b001e03a42d3806702fe269a00fc4390351003e08586a70086003c05990510225003e008810b0d52005400f86970d3e01a417880db00f6243400781f50bb20a42034c2e3031644c4002404382161aa400f80430786005412d8a9b00d2411c17882531df61974719870f1db901a60ca844b1bd5010e00a810b0d52096c00f86970d4e15140088b35175a080417084f105e2094c77d8d651376360a00fc43901fd0056034801f0086092c0088c69003e010c12592cd00ee3e9c00a407780220e5a034c01f0086092c0088069037e01dc898839680ef00446344069800a02cc00f804304964b347d3801118d21364862404381e203d40218005268605ea021c01f0086033c0598011069e2b2c6ef4043819e02cc078801f1f4e2932018c8e111b6374200fc01f019e019c018915d04d20e048a88b588063007c06780b30062010c034907d22ba155a034c5af0b4e21ec0c680f50161010e00f8067019e02cc0088c690c0e184400ac4d9002900c600f80cf0166010c03380308087004406d85450c0e11ec02f82ad024e07ac90840318022033c06d80b3023a0c2418982450cde16bc2d381390d4a175c048401f8062021400286fd003e13e2018c00509a60f6a00ac43b04d210fa002c0b3002200540218c69000a00c40bd811306260cac03b806922ea092c36e915d0452300203bc015000a00446374069800a103a018c015000a010c189832b002231a401880f918de103a018c015000a00440218c6f01ae00c40348015000a00440218c69062631bc195840f1b8645d425686dd040601da034c015000a004402192cf18d20c4c1888c6f065604dc02e819100d203e42074069826a05cc4324031802a0014008804318d20c4c637832b016606d401883e7081e370c13980f915a24e0c4334031802202cc05782e90b1a31bc5f0809d16062bec9d186c11a71008e02681ba800b094400a80b3078600146e1827d050203dc0d1802321ba3f5c3c68f9f003327ac6a68e5d12c23852002c251002a02cc1e1800504fa0a0407b802303ae2b42002c0110086) (ReplayFast.packedGroup 6 0x2a14277800500c2009c7d580630046006a031c061004e023423a84ef000a06d404580231a7a0192030c2b7036a1bc44bd81bd10a207dc174806114e229f431f817702024e1c53d406190a20ba40de808d010e12c453b405b811a06d4054805b004e018c54184bb0116225c80e80610fca1f9c3b78829012229c41808067016629d2048c4bb0dd6199417a883b0eee12ac808868f0c2e212a031c05b004e024454180bb12f6225c4498a7105ea018a05dc11d023e04b409384750c8102461ff8a83012225ea02dc08b15060adc4bd81b909760bf402d86c117ca019c53a40b3870201e2058c11b004d02be2e58026814f026c970807c80c7053437484bb0e6a018a052c3f501be4a14012409f860e009a04ac305004d024e0c8821505a207e43938499045610b407440238c62008a043c3e301cd01f6141825b004d01ce80980a880e32b3455780bb15a5006e02489868023006c18084c300360c0403e801b060201c412180ef175a0e0406383c3002101c600d83010f62009a00dc21b2052021c03880730da61b2c36a86790c320cbc00d818d037a024c1ff808b04ba014c63c8c08812705a4152824681230ac453740898516009a039c157012501c67fd8005060619bc117902480db0ffc0134069a546009a024c0cd078603aa013c0271516404c024402795122a6c19380491ff6007c013806d1371009e013804900d2007c37980d5036e01c44b38fdd194e261c269834f01a60fbc4d68393074e180c4d840718092007c193806d837e3f8c036402780923fec091812b025e06fc7f18117004e03b4086406d80923fec5868313027208045d68d9080d32a6c06a81b700da01c40348b45144a33fc7ee406980da022c19382b900d226b40c289a7017a26ba034c06d011601a419380d500923fec03988a9055e0bda039c2af165101a6024806d00d204da038c06d01160c9c0248ffb15a62d5415c818513720a9c0348b5a80db01b40248ffb153901b6045807100e60ae42af897d0092035404581b702763fec036813880e703540458049144a329c5a184d319da2d243018393021501c619380491ff62c32036d3a1009101a60df8fc1017a4ac402a812500ba0704432406380c6040c1054063a03a1f9c80381b901120414031404980922a5c06a808b00da084c536404980d20122036ca97036a22b425c84af152a2a3c1f1849d00d22a2c0de80e680d30c9c65080d5064e2a5c034905902ce29b417588ef21821b6c5098135045501a625488ad000a01a488c8327218223ba034c327152e0ba44c085eb036a0c2425c84af151e20dc54a40618ab61704616404984362a2a01cc98702522b7c10d8c72806b237c21f40218066397448380330086067c03f8a690702000c6e78e5f1cb2318c01c8e61011600d483684f30bbe17840a291430d0619fc2fb869500420d4446240438066067c03f8a69071e010c6e789071c92397401c81450ace003403388070e5e0d3c071810880873964019cdc311b601fc1c08043006601248458f3480932ff446d91f9047a298c285874b123a3a4a019c04307020e3c7b98f6f1e86380401984d680870124021807f083a018446d8a9b051601fc03483071c0e0d3c0a54069871e38241c080a9041237dc6ec86b909ad01860218e048093010c46d83810092422c6fa40498702479c6eb85511339010e0a2803300fe107446d838100860e3c02481df0e9a1d2c39787cd102e042423f8f7d067e434c30f4049820e12f40534043828a00cc46d8a9b050e10740ef908b0e8a1d347d4872f0f9a20544fc847d01ca111c0218f3d1e5e184466b820d090233345d68f1d01ea3682021c0330a4a12f47424023860e22c200ecf7f1ed2249413884dc80230314038400f800a033c002800f263a13f40d9400f801e007400f800500d240a42c6817d004615140089331008610dc141842909a6270c5a780b1016601842bd82ed04720b940cb8faf0091010e01185450022007c0348005037e41e43658043050623fc50d844b226a0b9431240438336008e0078023003e01a41458005274203c2011c069003e0a2c0be801d000600140dd810f02c2013426984c726c243ec5bd8f47240d003e0348005001e4bcc00e810f0359003e00284f90d961b3427d818d03164bcc00e800f003e01a4814854500220b940118c2f0442042c021896b0a2e24aa011c1a300060244036827f054607bc07e90550046219a036c00d0a3e353412f806d1c3101a60028073018601a2039c005019e0254039804301520074150851700f502561df80af05ae007c6e1801d00e62b44433814f009a1c9c0dd40739a5e0012038ce5900e6373c72e865d00e101ce01c80c1007e01fc72c8381012a397432e8072812b00fc03f8381013d00fe01f8343014a07b41e1816d0129029670a8e5d007e43741cd8e58807f000c72c8e5d0cba00fa04fce5f21ba027c04ace591cba197407f4073812a01ca04fc343026101ce052825680e3040401f800321ba331c18a87910f1a1f2c7cf807300e246f4724407390460012038c04d00e2396c01f8003198e48045b480fe80e300fc0018cc7095201c472f83d101fd01c6002807f25e64d2a01fc039030e10cc72f80a51cb2396c7c48e51007e10b472b807101ee3922038c56700e21ffa01fce5b1ca239641c78e490ace1ffc01f80718796))) (q (q (ReplayFast.packedGroup 6 0x2403380068013059c003805d00aa004c00681470292002401184310c7228e4008400d8116000400b800d01362c2c37a81cf0c2a02fc14d8ac4802f004c00080171142457454f40178002001c0188017153d004e000800f9a3e003a000c007000201540b3803900ba00a405881bf007a00e489a8013011201f40538607006e1b5402040139ff60c3c84a80408003001c0338019000a001c0318dc3001200ec04d80950002004a00cc019036a022c00d8aa7003e00862af939c803f2b148698b0280372ae456690d315a500668ae88a10021001e01a8bb3003201fc003801b005e3fec4b5800c80372ecc8ae9151002100665d9915d08de0042009c49902820064146938505821d9c7ca8021008e004a00cd1d50036007c00c8bd5239500760a2865d0039010e1048048807f08240304001800200fa011c4450045009e92680268083284c011403d8222009a01dc00114d100e6011884f004d00de1928022806b09446114033804e00048da402fa6da009a016d243004d00ae7d58026804b000473240218002385200fc0011b9d00760008dd28037000472b401980023982009c0011c91001e0338c2300be019c0548007002609ec140854b014a2eca009c05f004209f45d9928507ea037c3198024800f000403383431cb239740038dcf0cba05144c9401180023962007c00117da38ba006c0011c5d002e67e915080071bfc09f40018016019c0018027001a101c06c800b0006009c006840704ce025c12a826f00fe0e0418f8001012e01fc1c08d931efe0ca477240018002064c00983291af100360068343000e003400c800a801b002c0338003001a130c013800b1846086c02482b70326078421b865f0006009c12a807f07020aa4007915d13c645445fd400d8016019c0058003004e236c13682550702006c10d8049056e003400881e513ba37746ea80370a4900360058003004e006c10d8049056e09b403f8381001900660018027003a010a007cebb1af62d34739400d805a32ac0ed87471f3e00344f1800f1abd00366ad8df5169a375a005c003004e002c0b1802f0006002c0b1801901de009c00682430f61003600580ef02c600aa005c00b02e2002c01d80810006009c089814900aa003403c80a9088a288c21880570c7228e41338ef6801b002c0198003003e0032019c0030016044c01d80550066028446088f9081d00ce00588a7000d002e0018027001600be46d8407003b031c3d8400b8006009c2038003004e006400e802f0486286c22581bd0eda404c00588a1013100be00e802b8006009c13688ef00f64e14022401d80360cb40bd8003004e075413682a9008a45749c0855509d2014200dc0031845006600188db004d004e001802704ce0954754400d886e210c453806e8017000c00f802704da1822001c0030236000c00583430872023c06580e08017002c001825103760134433908b00dd000e00180670006003403f80330026006c3188019028a3814703865d029500662168433071e09445d684f1018e1b22009c003069e0032007ca5112c228ea006c00300170944027400380063fec005803d001a2c4c00787fb2026281c0a780a90542004a007c00300160694809888101524604007401380f60564045815b03a6170c05692bf0eaa0d74577400d8006002c9d0800d0452043c0bd8bb3038a40a441980b90db90036114804b0a060032007c07b09fe022c0b282070b8602b42768754801b3fec809896b061e025a005c003202600340018ffb00ee02a4104808b010a1fec0df8141195609445d6802d03be1d147ca800f081a4dc40f48155001623b4703400f80aa017400c8132801b000c809800300ee3fec0428cab04a22eb401681df0e8a3e545d980a9041200e45d68ffb010a0a3420681e726e1000e0098003007a2c4c6e18adf01162bec04e8d3d0369000e0098003175a003431881148007004c5d682510006001400e800f0055007600982510039003e0018ce50e9a1cbc007401d82a21d2c40b8003000a00ac0068003000a32ac4538199200218249b7801c8057210c6a6400f801a000c01b80050852229c0cc800f18822054304401380ee004c1f4802b002203bc0de8fab000a022c2e581b51ee238047b78f6d00b20c842af807080570f7c01e80a90116102406b8041143608140fe89310db6430442b802b01f22a9a009c07700ea00d40de8fab002610b421980831156172c212401380ea01dc01a81bd007a086c1458301005e0374002841d02820c9c12881d90e961dac15d828d04b2004a01ac03d021e069410d8023006a10b4219815313be13c413e80df00a500d6114810f02f600f4002828b06020cac0ff86dd02ba0d54266843f006a03ec0c4407580ee02a4043808d0a9218c4219862b143611ec10c80750152024c187408d800a094420e81d90e96205c14582e904a206d40068dc3158a2bec86990eb0c3e0d82043c0a900ee06948c08041938a022c06b81650082307203bc25100ed014e0298c0900e71c3404540658436008a00cc0c900320a82031c631004d0186054804980ce01840248023019a022c4c78121003600140da815f131a083c1a7898901b64262030c0490046019c066808b131e265402dc0f30369012602d89a90091016e38290ad20f2261a011c0730045003e0078f68804729fc54180a900b6) (ReplayFast.packedGroup 3 0x11d40008005005a004c581809f00c601a40138003085607ea009c05b0115002e000808b000e1c340324007800201940068043000e050457d8dc3003a002c604400780020194006804300022bec0d88065004a4aec0318001036a2bec32c8141181201b404586ef14b2001c0a18032801b022c00680d100d6008404e400d800201940078141005606f4057800d0369003e4e2807301162b344c78cb915f50036000808b008600540048acd00d603cc56940098116171400480d117ca0272004c08b0b8a02ac05b875515f5001e000808b0b8a0c740688afd15f63024055865300da046455840018002001c7fd800e800f)) (q (ReplayFast.packedGroup 2 0x40400a800b027a0a64109863f0952028c32e8af48017022c57d8755159900260008065011606d400a870d000201940048acc800f00040078064800b00040a080650116000c15b82a915f645748a8870c80070004809800100ca0034021800301a2027423a801080070004032800d00860504003800b22a2) (q (ReplayFast.packedGroup 1 0xadc01f806b016a00540da40058002001c03280050085001e000800900f2001a004c00100ca02ac04585c505d20cac00380550012228402e9387036a) (ReplayFast.packedGroup 0 0x2404c000800501a2022c0018065013a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27945 : (runProg 6 (evenMask 217) (s27945,get4 s27945 0) p27945).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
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
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4253 := (m.poolC true [21, 22] [16] 0 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6205 := (m.poolC false [17, 39] [30] 0 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h40 h68 h78 h82 h84 h86 h88 h92 h104 h106 h108 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u83 := (R u88 (R u84 (R u68 Z1002 68) 84) 88)
  have u116 := (R u88 (R u84 (R u68 Z1015 68) 84) 88)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27945 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1071 u86 86),Z5051,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨(R Z2002 u40 40),(R Z5864 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u113 Z2940 113),(R (R (R Z7153 u40 40) u104 104) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4146 u78 78),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1333,(R (R Z5324 u22 22) u86 86),Z1333,Z1333⟩,⟨Z2295,(R (R (R Z6268 u40 40) u83 83) u104 104),Z2295,Z2295⟩,⟨Z3185,(R (R (R Z7355 u40 40) u83 83) u104 104),Z3185,Z3185⟩⟩,⟨⟨Z459,Z4600,Z459,Z459⟩,⟨Z1527,(R (R Z5416 u22 22) u86 86),Z1527,Z1527⟩,⟨(R (R Z2505 u104 104) u108 108),Z6588,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3298 127),(R Z7723 u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4940 u22 22) u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1818,(R Z5645 u124 124),Z1818,Z1818⟩,⟨(R u113 Z2738 113),Z6970,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R Z7844 u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3831,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1216 88),(R Z5102 u78 78),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R u106 Z2116 106),(R (R Z6075 u40 40) u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R Z2989 u42 42),(R Z7218 u82 82),(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4266 u22 22) u86 86),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R (R Z1389 u83 83) u92 92),(R (R Z5342 u22 22) u86 86),(R (R Z1389 u83 83) u92 92),(R (R Z1389 u83 83) u92 92)⟩,⟨Z2343,Z6346,Z2343,Z2343⟩,⟨Z3216,(R (R Z7472 u40 40) u104 104),Z3216,Z3216⟩⟩,⟨⟨Z512,Z4712,Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5504 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2533 113),(R (R Z6638 u40 40) u104 104),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3380,Z7747,Z3380,Z3380⟩⟩,⟨⟨(R u79 Z753 79),Z4963,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,Z5717,Z1894,Z1894⟩,⟨(R Z2779 u22 22),(R Z6998 u116 116),(R Z2779 u22 22),(R Z2779 u22 22)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3879,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1268,(R (R Z5146 u78 78) u124 124),Z1268,Z1268⟩,⟨(R (R u106 Z2186 106) u108 108),Z6132,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨(R u63 Z3036 63),(R Z7253 u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4310 u22 22) u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u28 (R Z1418 u20 20) 28),(R (R Z5369 u22 22) u86 86),(R u28 (R Z1418 u20 20) 28),(R u28 (R Z1418 u20 20) 28)⟩,⟨(R Z2370 u42 42),Z6446,(R Z2370 u42 42),(R Z2370 u42 42)⟩,⟨(R u63 Z3238 63),Z7599,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z565,(R (R Z4788 u22 22) u86 86),Z565,Z565⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5541,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2550 49),(R Z6676 u108 108),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3465,Z7775,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z792 79),Z4983,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1923,Z5775,Z1923,Z1923⟩,⟨(R u63 Z2811 63),Z7026,(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3706⟩⟩,⟨⟨⟨(R u84 (R u68 Z184 68) 84),Z4072,(R u84 (R u68 Z184 68) 84),(R u84 (R u68 Z184 68) 84)⟩,⟨Z1296,(R (R Z5185 u78 78) u124 124),Z1296,Z1296⟩,⟨(R Z2240 u108 108),(R Z6204 u82 82),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3124,Z3124⟩⟩,⟨⟨(R u88 Z393 88),Z4446,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1495,(R (R Z5389 u22 22) u86 86),Z1495,Z1495⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6543 u40 40) u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3261 127),(R Z7694 u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z677,(R Z4892 u124 124),Z677,Z677⟩,⟨Z1787,Z5585,Z1787,Z1787⟩,⟨Z2668,(R Z6898 u116 116),Z2668,Z2668⟩,⟨Z3553,Z7817,Z3553,Z3553⟩⟩,⟨⟨Z934,Z5016,Z934,Z934⟩,⟨Z1958,(R Z5812 u124 124),Z1958,Z1958⟩,⟨Z2870,(R (R Z7100 u40 40) u104 104),Z2870,Z2870⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3800,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1129,(R (R (R Z5073 u22 22) u78 78) u86 86),Z1129,Z1129⟩,⟨(R Z2027 u104 104),(R Z5871 u124 124),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2952 113),(R (R Z7157 u40 40) u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z249,(R Z4174 u78 78),Z249,Z249⟩,⟨(R Z1339 u82 82),(R (R Z5328 u22 22) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨Z2313,(R Z6288 u83 83),Z2313,Z2313⟩,⟨Z3197,(R (R (R (R Z7378 u40 40) u83 83) u104 104) u108 108),Z3197,Z3197⟩⟩,⟨⟨(R Z482 u42 42),(R Z4616 u124 124),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R (R Z1547 u78 78) u86 86),Z5420,(R (R Z1547 u78 78) u86 86),(R (R Z1547 u78 78) u86 86)⟩,⟨(R u49 Z2514 49),Z6608,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,(R Z7727 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4944 u22 22) u86 86),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1832,(R Z5652 u124 124),Z1832,Z1832⟩,⟨(R u113 Z2745 113),(R (R Z6985 u40 40) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3847,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5110 u78 78),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨(R u106 Z2168 106),Z6088,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2998,(R Z7223 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4276 u22 22) u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u28 Z1397 28),(R (R Z5349 u22 22) u86 86),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2348,Z6412,Z2348,Z2348⟩,⟨Z3221,Z7578,Z3221,Z3221⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4735 u22 22) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1630 u24 24),Z5513,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2537 113),(R (R (R Z6643 u40 40) u104 104) u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3399,(R (R (R Z7751 u40 40) u104 104) u116 116),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z759 15),Z4969,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1900,Z5722,Z1900,Z1900⟩,⟨Z2790,Z7008,Z2790,Z2790⟩,Z3668⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3884,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1283,(R (R Z5155 u78 78) u124 124),Z1283,Z1283⟩,⟨Z2191,(R (R Z6144 u40 40) u104 104),Z2191,Z2191⟩,⟨(R u127 Z3062 127),(R (R (R Z7258 u40 40) u82 82) u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4356,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1456,(R (R Z5373 u22 22) u86 86),Z1456,Z1456⟩,⟨Z2376,Z6500,Z2376,Z2376⟩,⟨(R u63 Z3247 63),(R (R (R Z7613 u40 40) u104 104) u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u68 Z602 68),(R (R Z4795 u22 22) u86 86),(R u68 Z602 68),(R u68 Z602 68)⟩,⟨Z1735,Z5546,Z1735,Z1735⟩,⟨(R u113 Z2575 113),(R Z6686 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3491,(R (R Z7781 u40 40) u104 104),Z3491,Z3491⟩⟩,⟨⟨Z811,Z4991,Z811,Z811⟩,⟨Z1931,(R Z5781 u124 124),Z1931,Z1931⟩,⟨(R u63 Z2826 63),Z7036,(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z189 68),Z4088,(R u68 Z189 68),(R u68 Z189 68)⟩,⟨(R u28 Z1300 28),(R (R Z5190 u78 78) u124 124),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2249,(R (R (R Z6208 u40 40) u82 82) u104 104),Z2249,Z2249⟩,⟨(R u127 Z3151 127),(R Z7289 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4464 u124 124),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1500,(R (R Z5396 u22 22) u86 86),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6550 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7698 u40 40) u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z689,(R Z4908 u78 78),Z689,Z689⟩,⟨Z1797,Z5600,Z1797,Z1797⟩,⟨(R Z2672 u20 20),(R Z6908 u82 82),(R Z2672 u20 20),(R Z2672 u20 20)⟩,⟨Z3582,(R (R Z7821 u40 40) u104 104),Z3582,Z3582⟩⟩,⟨⟨(R Z940 u20 20),Z5023,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1968,(R Z5826 u124 124),Z1968,Z1968⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z7121 u40 40) u104 104),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3814,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1153 u24 24),(R (R (R Z5077 u22 22) u78 78) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2104 u42 42),Z6032,(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2958 113),(R Z7170 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z271 u22 22),(R Z4188 u78 78),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u28 Z1349 28),(R (R Z5332 u22 22) u86 86),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2326,Z6320,Z2326,Z2326⟩,⟨Z3201,(R (R (R Z7382 u40 40) u83 83) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z488,(R Z4644 u124 124),Z488,Z488⟩,⟨(R (R Z1551 u78 78) u86 86),Z5432,(R (R Z1551 u78 78) u86 86),(R (R Z1551 u78 78) u86 86)⟩,⟨(R u113 Z2525 113),Z6626,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3324,Z7735,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4949 u22 22) u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R (R (R Z1865 u104 104) u108 108) u116 116),Z5697,(R (R (R Z1865 u104 104) u108 108) u116 116),(R (R (R Z1865 u104 104) u108 108) u116 116)⟩,⟨Z2756,Z6990,Z2756,Z2756⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3860,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1236,(R Z5123 u78 78),Z1236,Z1236⟩,⟨(R u106 Z2172 106),Z6100,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R u106 Z3010 106),(R Z7242 u82 82),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z4290 u22 22) u86 86),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u28 Z1404 28),(R (R Z5359 u22 22) u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2356,(R (R Z6424 u40 40) u104 104),Z2356,Z2356⟩,⟨Z3225,Z7588,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z544 79),Z4745,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1659,Z5521,Z1659,Z1659⟩,⟨(R u49 Z2542 49),(R (R Z6650 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3420,Z7758,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z763 15),Z4974,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1907,Z5742,Z1907,Z1907⟩,⟨Z2800,Z7014,Z2800,Z2800⟩,Z3684⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3996,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1288,(R Z5161 u78 78),Z1288,Z1288⟩,⟨Z2212,Z6166,Z2212,Z2212⟩,⟨Z3079,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3079,Z3079⟩⟩,⟨⟨(R (R (R Z376 u4 4) u24 24) u40 40),Z4384,(R (R (R Z376 u4 4) u24 24) u40 40),(R (R (R Z376 u4 4) u24 24) u40 40)⟩,⟨Z1478,(R (R (R Z5380 u22 22) u86 86) u124 124),Z1478,Z1478⟩,⟨Z2382,Z6512,Z2382,Z2382⟩,⟨(R u127 Z3252 127),Z7622,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4827,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z1752 106),Z5555,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u49 Z2598 49),(R Z6702 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3498,(R (R (R Z7800 u40 40) u104 104) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5003,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1941,(R Z5786 u124 124),Z1941,Z1941⟩,⟨(R u127 Z2846 127),(R (R Z7048 u82 82) u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4104,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u28 Z1304 28),(R (R Z5315 u22 22) u86 86),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2259,(R (R Z6222 u82 82) u116 116),Z2259,Z2259⟩,⟨(R u127 Z3162 127),(R Z7321 u83 83),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z440 65),Z4500,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1506,(R (R Z5408 u22 22) u86 86),Z1506,Z1506⟩,⟨(R Z2475 u40 40),(R Z6558 u116 116),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3270 63),(R Z7707 u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z693,(R Z4916 u78 78),Z693,Z693⟩,⟨Z1808,Z5607,Z1808,Z1808⟩,⟨(R u49 Z2707 49),(R Z6913 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3591,(R (R (R Z7825 u40 40) u104 104) u108 108),Z3591,Z3591⟩⟩,⟨⟨(R Z1044 u22 22),(R Z5034 u124 124),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨(R Z1972 u104 104),Z5853,(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R u88 Z2900 88),(R (R Z7130 u40 40) u104 104),(R u88 Z2900 88),(R u88 Z2900 88)⟩,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3826,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1181 u83 83),(R (R (R Z5084 u22 22) u78 78) u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u106 Z2110 106),Z6064,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨Z2978,(R (R (R Z7195 u40 40) u82 82) u104 104),Z2978,Z2978⟩⟩,⟨⟨Z286,(R (R Z4258 u22 22) u86 86),Z286,Z286⟩,⟨Z1357,(R (R Z5337 u22 22) u86 86),Z1357,Z1357⟩,⟨Z2330,Z6328,Z2330,Z2330⟩,⟨Z3210,(R Z7448 u108 108),Z3210,Z3210⟩⟩,⟨⟨(R u106 Z500 106),Z4692,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5463,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2529 113),(R (R Z6632 u40 40) u104 104),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,(R Z7743 u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z749 79),Z4953,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1879,Z5712,Z1879,Z1879⟩,⟨(R Z2775 u22 22),(R (R Z6994 u40 40) u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3644⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3873,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1262,(R Z5134 u78 78),Z1262,Z1262⟩,⟨(R u106 Z2182 106),Z6120,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3019 63),(R Z7248 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4300 u22 22) u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u28 Z1413 28),(R (R Z5363 u22 22) u86 86),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2363,(R Z6432 u108 108),Z2363,Z2363⟩,⟨Z3229,(R Z7592 u108 108),Z3229,Z3229⟩⟩,⟨⟨(R u79 Z555 79),(R Z4757 u78 78),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5531,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2546 49),Z6660,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3456,(R Z7762 u108 108),Z3456,Z3456⟩⟩,⟨⟨(R u15 Z767 15),Z4978,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1918,Z5755,Z1918,Z1918⟩,⟨(R Z2804 u86 86),(R (R Z7018 u40 40) u104 104),(R Z2804 u86 86),(R Z2804 u86 86)⟩,Z3699⟩⟩,⟨⟨⟨(R u84 (R u68 Z177 68) 84),Z4036,(R u84 (R u68 Z177 68) 84),(R u84 (R u68 Z177 68) 84)⟩,⟨(R u28 Z1292 28),(R (R Z5170 u78 78) u124 124),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2235,(R Z6192 u82 82),Z2235,Z2235⟩,⟨(R u28 Z3086 28),(R (R (R (R Z7273 u40 40) u82 82) u104 104) u108 108),(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨(R u88 Z382 88),Z4408,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1482,(R (R Z5385 u22 22) u86 86),Z1482,Z1482⟩,⟨(R u106 Z2391 106),Z6536,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3256 127),(R (R Z7690 u40 40) u104 104),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4857 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1761,Z5574,Z1761,Z1761⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6885 u83 83),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3524,(R Z7808 u108 108),Z3524,Z3524⟩⟩,⟨⟨(R (R Z886 u20 20) u22 22),(R Z5010 u124 124),(R (R Z886 u20 20) u22 22),(R (R Z886 u20 20) u22 22)⟩,⟨(R Z1945 u40 40),(R Z5805 u124 124),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2852 127),(R (R (R Z7061 u40 40) u83 83) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3742⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R (R Z4126 u22 22) u78 78) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1308,(R (R Z5319 u22 22) u86 86),Z1308,Z1308⟩,⟨(R Z2263 u42 42),(R Z6256 u83 83),(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3166 127),(R Z7344 u83 83),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z449 65),Z4568,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1513,(R (R Z5412 u22 22) u86 86),Z1513,Z1513⟩,⟨(R (R Z2501 u104 104) u108 108),Z6568,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3274 63),(R (R Z7714 u40 40) u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z697,(R Z4920 u78 78),Z697,Z697⟩,⟨Z1813,(R Z5623 u124 124),Z1813,Z1813⟩,⟨(R u113 Z2727 113),Z6960,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3601,(R (R Z7829 u40 40) u104 104),Z3601,Z3601⟩⟩,⟨⟨Z1063,(R Z5045 u124 124),Z1063,Z1063⟩,⟨(R Z1976 u104 104),(R Z5858 u124 124),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R u49 Z2917 49),(R Z7140 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z1072 u86 86),(R Z5052 u124 124),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2015,Z5865,Z2015,Z2015⟩,⟨(R u113 Z2943 113),(R (R Z7154 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4156 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R (R Z1335 u82 82) u92 92),(R (R (R Z5325 u22 22) u86 86) u124 124),(R (R Z1335 u82 82) u92 92),(R (R Z1335 u82 82) u92 92)⟩,⟨Z2300,(R Z6272 u83 83),Z2300,Z2300⟩,⟨Z3194,(R (R Z7357 u83 83) u108 108),Z3194,Z3194⟩⟩,⟨⟨Z460,Z4604,Z460,Z460⟩,⟨Z1530,(R (R (R Z5417 u22 22) u86 86) u124 124),Z1530,Z1530⟩,⟨(R u49 Z2509 49),Z6600,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3299 127),(R (R Z7724 u108 108) u116 116),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4941 u22 22) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1820,(R Z5648 u124 124),Z1820,Z1820⟩,⟨(R u113 Z2739 113),Z6982,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3617,(R (R Z7847 u108 108) u116 116),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3832,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1218 88),(R Z5104 u78 78),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2119 106),(R (R Z6076 u40 40) u104 104),(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z2990 u42 42),(R Z7219 u82 82),(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4270 u22 22) u86 86),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1390 u92 92),(R (R Z5343 u22 22) u86 86),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2344,Z6406,Z2344,Z2344⟩,⟨Z3217,(R (R Z7473 u40 40) u104 104),Z3217,Z3217⟩⟩,⟨⟨(R u15 Z513 15),(R Z4716 u124 124),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5509,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2534 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3392,(R (R Z7748 u40 40) u104 104),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z754 79),(R Z4964 u124 124),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,Z5719,Z1896,Z1896⟩,⟨Z2781,Z6999,Z2781,Z2781⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3880,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1273,(R Z5151 u78 78),Z1273,Z1273⟩,⟨(R u106 Z2187 106),Z6140,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u127 Z3056 127),(R (R Z7254 u82 82) u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4316,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u28 (R Z1420 u20 20) 28),(R (R Z5370 u22 22) u86 86),(R u28 (R Z1420 u20 20) 28),(R u28 (R Z1420 u20 20) 28)⟩,⟨Z2372,Z6448,Z2372,Z2372⟩,⟨(R u63 Z3240 63),Z7604,(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u28 Z568 28),(R (R Z4789 u22 22) u86 86),(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1712,Z5542,Z1712,Z1712⟩,⟨(R u49 Z2551 49),(R (R Z6678 u108 108) u116 116),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3467,(R (R (R Z7777 u40 40) u104 104) u108 108),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z793 79),Z4987,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1924,(R Z5777 u124 124),Z1924,Z1924⟩,⟨(R u63 Z2814 63),(R Z7027 u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z185 68),Z4080,(R u68 Z185 68),(R u68 Z185 68)⟩,⟨Z1297,(R Z5186 u78 78),Z1297,Z1297⟩,⟨Z2241,(R (R (R Z6205 u40 40) u82 82) u104 104),Z2241,Z2241⟩,⟨(R u63 Z3127 63),(R Z7282 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u88 (R u68 Z396 68) 88),Z4448,(R u88 (R u68 Z396 68) 88),(R u88 (R u68 Z396 68) 88)⟩,⟨Z1496,(R (R Z5393 u22 22) u86 86),Z1496,Z1496⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6544 u40 40) u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3263 127),Z7695,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z682,(R Z4899 u124 124),Z682,Z682⟩,⟨Z1789,Z5587,Z1789,Z1789⟩,⟨(R Z2669 u20 20),(R Z6904 u82 82),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3555,(R (R (R Z7818 u40 40) u104 104) u108 108),Z3555,Z3555⟩⟩,⟨⟨Z935,Z5017,Z935,Z935⟩,⟨Z1959,Z5813,Z1959,Z1959⟩,⟨(R Z2880 u40 40),Z7101,(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3810,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1141,(R (R (R Z5074 u22 22) u78 78) u86 86),Z1141,Z1141⟩,⟨(R Z2028 u104 104),(R Z5886 u82 82),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2953 113),(R Z7163 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z262,(R Z4176 u78 78),Z262,Z262⟩,⟨(R (R Z1340 u82 82) u92 92),(R (R Z5329 u22 22) u86 86),(R (R Z1340 u82 82) u92 92),(R (R Z1340 u82 82) u92 92)⟩,⟨Z2317,(R Z6292 u83 83),Z2317,Z2317⟩,⟨Z3198,(R (R (R Z7379 u40 40) u83 83) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R Z483 u42 42),Z4620,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R Z1548 u86 86),Z5423,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨(R u49 Z2515 49),(R Z6612 u108 108),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z7729,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4946 u22 22) u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R (R Z1840 u4 4) u40 40),(R Z5661 u124 124),(R (R Z1840 u4 4) u40 40),(R (R Z1840 u4 4) u40 40)⟩,⟨Z2750,Z6986,Z2750,Z2750⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3848,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 Z1228 88),(R Z5111 u78 78),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u106 Z2169 106),(R Z6090 u116 116),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u106 Z3001 106),(R Z7226 u82 82),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4278 u22 22) u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u28 Z1398 28),(R (R (R Z5350 u22 22) u86 86) u124 124),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2350,Z6420,Z2350,Z2350⟩,⟨Z3222,(R (R Z7581 u40 40) u104 104),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z530 15),Z4737,(R u15 Z530 15),(R u15 Z530 15)⟩,⟨(R u88 Z1646 88),Z5518,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2538 113),(R (R (R Z6644 u40 40) u104 104) u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3412,(R (R Z7752 u40 40) u104 104),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),Z4970,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1901,(R Z5723 u124 124),Z1901,Z1901⟩,⟨Z2791,(R (R Z7009 u40 40) u104 104),Z2791,Z2791⟩,Z3670⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3885,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1285,(R Z5156 u78 78),Z1285,Z1285⟩,⟨Z2193,Z6148,Z2193,Z2193⟩,⟨(R u127 Z3063 127),(R Z7259 u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z349,Z4357,Z349,Z349⟩,⟨Z1465,(R (R Z5376 u22 22) u86 86),Z1465,Z1465⟩,⟨Z2377,Z6504,Z2377,Z2377⟩,⟨(R u127 Z3248 127),(R (R Z7614 u40 40) u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),(R (R Z4796 u22 22) u86 86),(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨(R Z1736 u42 42),Z5547,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R (R Z2593 u82 82) u116 116),(R Z6688 u108 108),(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3493,(R (R Z7797 u40 40) u104 104),Z3493,Z3493⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4998,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1932,Z5782,Z1932,Z1932⟩,⟨(R u127 Z2834 127),(R Z7040 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3729⟩⟩,⟨⟨⟨Z194,Z4092,Z194,Z194⟩,⟨(R u28 Z1301 28),(R (R Z5192 u78 78) u124 124),(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2250,(R Z6212 u82 82),Z2250,Z2250⟩,⟨(R u127 Z3152 127),(R (R Z7290 u82 82) u116 116),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u1 Z426 1),Z4468,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1501,(R (R Z5404 u22 22) u86 86),Z1501,Z1501⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6552 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7702 u116 116),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z690,(R Z4909 u78 78),Z690,Z690⟩,⟨Z1798,Z5604,Z1798,Z1798⟩,⟨(R Z2673 u20 20),(R Z6909 u82 82),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3585,(R (R Z7822 u40 40) u104 104),Z3585,Z3585⟩⟩,⟨⟨(R Z941 u20 20),Z5025,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1969,Z5829,Z1969,Z1969⟩,⟨(R (R Z2884 u24 24) u40 40),Z7122,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3816,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5078 u22 22) u78 78) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2105 u42 42),(R Z6036 u82 82),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2961,(R (R Z7177 u82 82) u83 83),Z2961,Z2961⟩⟩,⟨⟨(R Z272 u22 22),(R (R Z4253 u22 22) u86 86),(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u28 Z1350 28),(R (R Z5334 u22 22) u86 86),(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2327,(R (R Z6322 u40 40) u104 104),Z2327,Z2327⟩,⟨Z3202,(R (R Z7391 u83 83) u108 108),Z3202,Z3202⟩⟩,⟨⟨(R u106 Z489 106),Z4676,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R (R Z1552 u78 78) u86 86),(R Z5441 u124 124),(R (R Z1552 u78 78) u86 86),(R (R Z1552 u78 78) u86 86)⟩,⟨(R u113 Z2526 113),Z6628,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3325,(R Z7736 u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z746 79),(R (R (R Z4950 u22 22) u86 86) u124 124),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1871,(R Z5707 u124 124),Z1871,Z1871⟩,⟨Z2764,Z6991,Z2764,Z2764⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3861,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1248,(R (R Z5125 u78 78) u124 124),Z1248,Z1248⟩,⟨(R u106 Z2179 106),(R Z6104 u82 82),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3011 106),(R (R Z7243 u82 82) u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4292 u22 22) u86 86),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u28 Z1406 28),(R (R Z5360 u22 22) u86 86),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2357,Z6426,Z2357,Z2357⟩,⟨Z3226,Z7589,Z3226,Z3226⟩⟩,⟨⟨(R u79 Z545 79),Z4747,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5522,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2543 49),(R (R Z6651 u40 40) u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,(R Z7759 u108 108),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z764 15),Z4975,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1912,(R Z5748 u124 124),Z1912,Z1912⟩,⟨(R Z2801 u86 86),Z7015,(R Z2801 u86 86),(R Z2801 u86 86)⟩,Z3686⟩⟩,⟨⟨⟨(R u84 (R u68 Z173 68) 84),Z4000,(R u84 (R u68 Z173 68) 84),(R u84 (R u68 Z173 68) 84)⟩,⟨(R u28 Z1289 28),(R (R Z5163 u78 78) u124 124),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2214,Z6168,Z2214,Z2214⟩,⟨(R u28 Z3080 28),(R (R Z7267 u82 82) u108 108),(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4392,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1479,(R (R Z5381 u22 22) u86 86),Z1479,Z1479⟩,⟨(R u106 Z2385 106),Z6520,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3253 127),(R Z7626 u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4836 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1753 106),Z5556,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u49 Z2610 49),(R Z6706 u116 116),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3500,(R (R Z7801 u40 40) u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5004,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1942,(R Z5788 u124 124),Z1942,Z1942⟩,⟨(R u127 Z2847 127),(R (R Z7050 u82 82) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3738⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4108,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1305,(R (R Z5316 u22 22) u86 86),Z1305,Z1305⟩,⟨Z2260,(R Z6228 u82 82),Z2260,Z2260⟩,⟨(R u127 Z3163 127),(R Z7322 u83 83),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4508 u124 124),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1507,(R (R Z5409 u22 22) u86 86),Z1507,Z1507⟩,⟨Z2477,Z6562,Z2477,Z2477⟩,⟨(R u63 Z3271 63),Z7710,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z694,(R Z4917 u78 78),Z694,Z694⟩,⟨Z1810,Z5613,Z1810,Z1810⟩,⟨(R u49 Z2713 49),(R Z6915 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3594,(R (R (R Z7826 u40 40) u104 104) u108 108),Z3594,Z3594⟩⟩,⟨⟨(R Z1046 u22 22),Z5042,(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z1973 u104 104),(R Z5855 u124 124),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7132 u108 108),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3828,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R (R Z5085 u22 22) u78 78) u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R u106 Z2112 106),Z6068,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R Z2986 u42 42),(R (R Z7197 u82 82) u108 108),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4259 u22 22) u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1361,(R (R (R Z5338 u22 22) u86 86) u124 124),Z1361,Z1361⟩,⟨Z2338,(R Z6330 u108 108),Z2338,Z2338⟩,⟨Z3211,Z7460,Z3211,Z3211⟩⟩,⟨⟨(R u106 Z501 106),Z4694,(R u106 Z501 106),(R u106 Z501 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5471 u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2530 113),(R (R (R Z6634 u40 40) u104 104) u108 108),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3372,Z7744,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z750 79),Z4955,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1885,Z5713,Z1885,Z1885⟩,⟨(R Z2776 u22 22),Z6995,(R Z2776 u22 22),(R Z2776 u22 22)⟩,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3874,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1264,(R (R Z5136 u78 78) u124 124),Z1264,Z1264⟩,⟨(R (R u106 Z2183 106) u108 108),Z6126,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨(R u63 Z3023 63),(R Z7249 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4302 u22 22) u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u28 (R Z1415 u20 20) 28),(R (R Z5364 u22 22) u86 86),(R u28 (R Z1415 u20 20) 28),(R u28 (R Z1415 u20 20) 28)⟩,⟨Z2364,Z6434,Z2364,Z2364⟩,⟨(R u63 Z3232 63),(R Z7594 u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4784 u22 22) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5532,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2547 49),Z6668,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3458,Z7764,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z768 15),Z4980,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1919,Z5757,Z1919,Z1919⟩,⟨(R Z2805 u86 86),(R (R (R Z7019 u40 40) u104 104) u116 116),(R Z2805 u86 86),(R Z2805 u86 86)⟩,Z3701⟩⟩,⟨⟨⟨(R u84 (R u68 Z179 68) 84),(R Z4052 u78 78),(R u84 (R u68 Z179 68) 84),(R u84 (R u68 Z179 68) 84)⟩,⟨Z1293,(R Z5178 u78 78),Z1293,Z1293⟩,⟨(R Z2236 u108 108),(R Z6194 u82 82),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u28 Z3087 28),(R (R (R Z7274 u40 40) u82 82) u104 104),(R u28 Z3087 28),(R u28 Z3087 28)⟩⟩,⟨⟨(R u88 (R u68 Z385 68) 88),Z4420,(R u88 (R u68 Z385 68) 88),(R u88 (R u68 Z385 68) 88)⟩,⟨Z1483,(R (R Z5386 u22 22) u86 86),Z1483,Z1483⟩,⟨(R Z2398 u78 78),Z6540,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u127 Z3257 127),Z7691,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4866 u124 124),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1765,Z5576,Z1765,Z1765⟩,⟨Z2652,Z6891,Z2652,Z2652⟩,⟨Z3525,(R Z7810 u108 108),Z3525,Z3525⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),Z5011,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨Z1955,Z5807,Z1955,Z1955⟩,⟨Z2855,(R Z7066 u83 83),Z2855,Z2855⟩,Z3745⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R (R Z4128 u22 22) u78 78) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1320,(R (R Z5321 u22 22) u86 86),Z1320,Z1320⟩,⟨(R Z2264 u42 42),(R Z6264 u83 83),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3175,(R (R (R Z7346 u40 40) u83 83) u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u65 Z450 65),Z4576,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1516,(R (R (R Z5413 u22 22) u86 86) u124 124),Z1516,Z1516⟩,⟨(R (R Z2502 u104 104) u108 108),(R (R Z6575 u40 40) u104 104),(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3292 127),(R (R (R Z7715 u40 40) u104 104) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4937 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1814,(R Z5630 u124 124),Z1814,Z1814⟩,⟨(R u113 Z2731 113),Z6961,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3602,(R (R (R Z7830 u40 40) u104 104) u116 116),Z3602,Z3602⟩⟩,⟨⟨Z1065,Z5047,Z1065,Z1065⟩,⟨Z1977,Z5859,Z1977,Z1977⟩,⟨(R u49 Z2920 49),(R Z7142 u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3797,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z1074 u86 86),Z5053,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R Z2024 u104 104),(R Z5868 u124 124),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2946 113),(R (R (R Z7155 u40 40) u104 104) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z244,(R Z4168 u78 78),Z244,Z244⟩,⟨(R (R Z1336 u82 82) u92 92),(R (R Z5326 u22 22) u86 86),(R (R Z1336 u82 82) u92 92),(R (R Z1336 u82 82) u92 92)⟩,⟨Z2303,(R (R Z6276 u83 83) u108 108),Z2303,Z2303⟩,⟨Z3195,(R Z7361 u83 83),Z3195,Z3195⟩⟩,⟨⟨Z470,Z4608,Z470,Z470⟩,⟨Z1533,Z5418,Z1533,Z1533⟩,⟨(R u49 Z2510 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3300 127),(R Z7725 u108 108),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4942 u22 22) u86 86),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,Z5649,Z1821,Z1821⟩,⟨(R u113 Z2743 113),Z6983,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3618,(R Z7852 u116 116),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3842,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5105 u78 78),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2135,Z6078,Z2135,Z2135⟩,⟨(R Z2991 u42 42),(R (R (R Z7220 u40 40) u82 82) u104 104),(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4272 u22 22) u86 86),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R (R Z1392 u83 83) u92 92),(R (R Z5344 u22 22) u86 86),(R (R Z1392 u83 83) u92 92),(R (R Z1392 u83 83) u92 92)⟩,⟨Z2345,Z6408,Z2345,Z2345⟩,⟨Z3218,Z7478,Z3218,Z3218⟩⟩,⟨⟨(R u15 Z517 15),(R Z4724 u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5510,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2535 113),(R (R Z6640 u40 40) u104 104),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3395,(R (R (R Z7749 u40 40) u104 104) u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z757 79),Z4966,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1897,Z5720,Z1897,Z1897⟩,⟨Z2782,Z7000,Z2782,Z2782⟩,Z3665⟩⟩,⟨⟨⟨Z88,Z3881,Z88,Z88⟩,⟨Z1274,(R Z5152 u78 78),Z1274,Z1274⟩,⟨(R (R u106 Z2188 106) u108 108),(R (R Z6142 u40 40) u104 104),(R (R u106 Z2188 106) u108 108),(R (R u106 Z2188 106) u108 108)⟩,⟨(R u127 Z3057 127),(R Z7255 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4320,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1447,(R (R (R Z5371 u22 22) u86 86) u124 124),Z1447,Z1447⟩,⟨(R Z2373 u42 42),Z6494,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨(R u63 Z3241 63),Z7611,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u28 Z581 28),(R (R Z4790 u22 22) u86 86),(R u28 Z581 28),(R u28 Z581 28)⟩,⟨(R Z1733 u42 42),Z5543,(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u113 Z2572 113),(R (R Z6679 u108 108) u116 116),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3488,(R (R Z7778 u40 40) u104 104),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z794 79),Z4988,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1929,Z5778,Z1929,Z1929⟩,⟨(R u63 Z2815 63),(R Z7029 u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3719⟩⟩,⟨⟨⟨(R u84 (R u68 Z186 68) 84),Z4084,(R u84 (R u68 Z186 68) 84),(R u84 (R u68 Z186 68) 84)⟩,⟨Z1298,(R (R Z5188 u78 78) u124 124),Z1298,Z1298⟩,⟨Z2247,(R (R (R Z6206 u40 40) u82 82) u104 104),Z2247,Z2247⟩,⟨(R u63 Z3128 63),(R (R (R Z7284 u82 82) u108 108) u116 116),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z406,Z4456,Z406,Z406⟩,⟨Z1497,(R (R Z5394 u22 22) u86 86),Z1497,Z1497⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6546,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3264,Z7696,Z3264,Z3264⟩⟩,⟨⟨Z683,(R (R (R Z4905 u22 22) u78 78) u86 86),Z683,Z683⟩,⟨Z1791,Z5598,Z1791,Z1791⟩,⟨(R Z2670 u20 20),(R Z6906 u82 82),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3559,(R (R Z7819 u40 40) u104 104),Z3559,Z3559⟩⟩,⟨⟨Z937,(R Z5019 u124 124),Z937,Z937⟩,⟨Z1960,(R Z5814 u124 124),Z1960,Z1960⟩,⟨(R Z2881 u24 24),(R Z7104 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3811,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1142,(R (R (R Z5075 u22 22) u78 78) u86 86),Z1142,Z1142⟩,⟨Z2029,Z5951,Z2029,Z2029⟩,⟨(R u113 Z2955 113),(R (R Z7164 u108 108) u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z265,(R Z4180 u78 78),Z265,Z265⟩,⟨Z1341,(R (R Z5330 u22 22) u86 86),Z1341,Z1341⟩,⟨Z2318,Z6300,Z2318,Z2318⟩,⟨Z3199,(R (R (R (R Z7380 u40 40) u83 83) u104 104) u116 116),Z3199,Z3199⟩⟩,⟨⟨(R Z484 u42 42),Z4628,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R Z1549 u78 78),Z5425,(R Z1549 u78 78),(R Z1549 u78 78)⟩,⟨(R u49 Z2518 49),Z6616,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3320,(R Z7731 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4947 u22 22) u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R (R Z1843 u4 4) u40 40),Z5671,(R (R Z1843 u4 4) u40 40),(R (R Z1843 u4 4) u40 40)⟩,⟨Z2753,(R Z6987 u108 108),Z2753,Z2753⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3849,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5112 u78 78),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R u106 Z2170 106),(R Z6092 u116 116),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u106 Z3008 106),(R Z7238 u82 82),(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4280 u22 22) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u28 Z1400 28),(R (R Z5352 u22 22) u86 86),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨Z2351,(R (R Z6422 u40 40) u104 104),Z2351,Z2351⟩,⟨Z3223,Z7586,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z539 79),Z4738,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u88 Z1647 88),(R Z5519 u124 124),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2540 113),(R (R Z6647 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3417,(R (R Z7753 u40 40) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z761 15),Z4971,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1905,(R Z5730 u124 124),Z1905,Z1905⟩,⟨Z2793,(R Z7011 u108 108),Z2793,Z2793⟩,Z3677⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3976,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1286,(R Z5159 u78 78),Z1286,Z1286⟩,⟨Z2197,Z6156,Z2197,Z2197⟩,⟨(R Z3068 u124 124),(R Z7263 u82 82),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z353,Z4359,Z353,Z353⟩,⟨Z1470,(R (R Z5378 u22 22) u86 86),Z1470,Z1470⟩,⟨(R u106 Z2379 106),(R (R Z6506 u40 40) u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3249 127),(R (R (R Z7615 u40 40) u104 104) u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z4797 u22 22) u86 86) u124 124),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1737 u42 42),Z5550,(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨Z2594,Z6696,Z2594,Z2594⟩,⟨Z3495,(R (R (R Z7798 u40 40) u104 104) u108 108),Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5001,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1933,(R Z5784 u124 124),Z1933,Z1933⟩,⟨(R u127 Z2837 127),(R Z7043 u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3730⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4098,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u28 Z1302 28),(R (R Z5313 u22 22) u86 86),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2251,(R (R Z6216 u82 82) u108 108),Z2251,Z2251⟩,⟨(R u127 Z3153 127),(R (R Z7291 u82 82) u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z434 65),Z4470,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1503,(R (R Z5405 u22 22) u86 86),Z1503,Z1503⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6554,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7705 u40 40) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z691,(R Z4910 u78 78),Z691,Z691⟩,⟨Z1799,Z5605,Z1799,Z1799⟩,⟨Z2700,(R (R (R Z6910 u40 40) u82 82) u104 104),Z2700,Z2700⟩,⟨Z3587,(R (R (R Z7823 u40 40) u104 104) u108 108),Z3587,Z3587⟩⟩,⟨⟨Z1023,(R Z5027 u124 124),Z1023,Z1023⟩,⟨Z1970,(R Z5830 u124 124),Z1970,Z1970⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7123 u108 108),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3817,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u88 Z1158 88),(R (R (R Z5082 u22 22) u78 78) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2107 u42 42),(R Z6040 u83 83),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2965,(R (R (R (R Z7181 u40 40) u82 82) u83 83) u104 104),Z2965,Z2965⟩⟩,⟨⟨(R Z273 u22 22),(R (R Z4254 u22 22) u86 86),(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1355,(R (R Z5335 u22 22) u86 86),Z1355,Z1355⟩,⟨Z2328,(R (R Z6323 u40 40) u104 104),Z2328,Z2328⟩,⟨Z3203,(R (R Z7437 u40 40) u104 104),Z3203,Z3203⟩⟩,⟨⟨(R u106 Z495 106),Z4680,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1553,Z5451,Z1553,Z1553⟩,⟨(R u113 Z2527 113),(R (R Z6630 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3326,Z7740,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4951 u22 22) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1873,Z5708,Z1873,Z1873⟩,⟨Z2767,Z6992,Z2767,Z2767⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3866,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1259,(R Z5126 u78 78),Z1259,Z1259⟩,⟨(R u106 Z2180 106),Z6112,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z3013 u124 124),(R Z7244 u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4294 u22 22) u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u28 Z1407 28),(R (R (R Z5361 u22 22) u86 86) u124 124),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2358,Z6428,Z2358,Z2358⟩,⟨Z3227,(R (R Z7590 u40 40) u104 104),Z3227,Z3227⟩⟩,⟨⟨(R u79 Z550 79),(R Z4749 u124 124),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5526,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2544 49),(R (R Z6652 u40 40) u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R (R Z7760 u108 108) u116 116),Z3452,Z3452⟩⟩,⟨⟨(R u15 Z765 15),Z4976,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1913,(R Z5750 u124 124),Z1913,Z1913⟩,⟨(R Z2802 u86 86),(R (R Z7016 u40 40) u104 104),(R Z2802 u86 86),(R Z2802 u86 86)⟩,Z3688⟩⟩,⟨⟨⟨(R u84 (R u68 Z175 68) 84),Z4016,(R u84 (R u68 Z175 68) 84),(R u84 (R u68 Z175 68) 84)⟩,⟨(R u28 Z1290 28),(R Z5167 u78 78),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2229,(R (R Z6172 u82 82) u83 83),Z2229,Z2229⟩,⟨(R u28 Z3084 28),(R Z7270 u82 82),(R u28 Z3084 28),(R u28 Z3084 28)⟩⟩,⟨⟨(R (R (R Z378 u4 4) u24 24) u40 40),Z4400,(R (R (R Z378 u4 4) u24 24) u40 40),(R (R (R Z378 u4 4) u24 24) u40 40)⟩,⟨Z1480,(R (R Z5382 u22 22) u86 86),Z1480,Z1480⟩,⟨(R u106 Z2386 106),(R Z6522 u116 116),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3254 127),Z7688,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4849,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z1755 106),Z5565,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2632 113),Z6710,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3505,(R (R Z7802 u40 40) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z5008,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1943,Z5802,Z1943,Z1943⟩,⟨(R u127 Z2849 127),(R Z7055 u83 83),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3739⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4116 u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1306,(R (R Z5317 u22 22) u86 86),Z1306,Z1306⟩,⟨Z2261,(R Z6232 u82 82),Z2261,Z2261⟩,⟨(R u127 Z3164 127),(R (R (R Z7325 u40 40) u83 83) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4548 u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1510,(R (R (R Z5410 u22 22) u86 86) u124 124),Z1510,Z1510⟩,⟨(R Z2478 u40 40),Z6564,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),(R (R Z7712 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z695,(R Z4918 u78 78),Z695,Z695⟩,⟨Z1811,(R Z5615 u124 124),Z1811,Z1811⟩,⟨(R u49 Z2718 49),(R Z6921 u83 83),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3595,(R (R (R Z7827 u40 40) u104 104) u116 116),Z3595,Z3595⟩⟩,⟨⟨(R Z1048 u22 22),Z5043,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R Z1974 u104 104),Z5856,(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2912,(R Z7134 u116 116),Z2912,Z2912⟩,Z3767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3829,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R (R (R Z5086 u22 22) u78 78) u86 86) u124 124),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R u106 Z2113 106),Z6072,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z2987,(R Z7216 u82 82),Z2987,Z2987⟩⟩,⟨⟨(R Z295 u78 78),(R (R Z4260 u22 22) u86 86),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1383,(R (R Z5339 u22 22) u86 86),Z1383,Z1383⟩,⟨Z2339,Z6336,Z2339,Z2339⟩,⟨Z3212,(R (R (R Z7469 u40 40) u104 104) u108 108),Z3212,Z3212⟩⟩,⟨⟨(R u106 Z505 106),Z4696,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5495,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2531 113),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3375,(R Z7745 u116 116),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z751 79),Z4960,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1892,(R Z5715 u124 124),Z1892,Z1892⟩,⟨(R Z2777 u22 22),(R Z6996 u108 108),(R Z2777 u22 22),(R Z2777 u22 22)⟩,Z3649⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3875,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1265,(R Z5138 u78 78),Z1265,Z1265⟩,⟨(R (R u106 Z2184 106) u108 108),Z6128,(R (R u106 Z2184 106) u108 108),(R (R u106 Z2184 106) u108 108)⟩,⟨(R u63 Z3024 63),(R (R (R Z7250 u40 40) u82 82) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z334 79),(R (R (R Z4306 u22 22) u86 86) u124 124),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u28 (R Z1416 u20 20) 28),(R (R Z5365 u22 22) u86 86),(R u28 (R Z1416 u20 20) 28),(R u28 (R Z1416 u20 20) 28)⟩,⟨Z2368,Z6436,Z2368,Z2368⟩,⟨(R u63 Z3234 63),Z7596,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4785 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5538,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2548 49),Z6670,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3460,(R Z7766 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z790 79),Z4981,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1920,(R Z5759 u124 124),Z1920,Z1920⟩,⟨Z2806,(R (R Z7020 u40 40) u104 104),Z2806,Z2806⟩,Z3703⟩⟩,⟨⟨⟨(R u84 (R u68 Z181 68) 84),(R (R Z4058 u22 22) u86 86),(R u84 (R u68 Z181 68) 84),(R u84 (R u68 Z181 68) 84)⟩,⟨Z1294,(R Z5179 u78 78),Z1294,Z1294⟩,⟨(R Z2237 u108 108),(R Z6196 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u28 Z3091 28),(R (R (R (R Z7275 u40 40) u82 82) u104 104) u116 116),(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R u68 Z390 68),Z4428,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1490,(R (R Z5387 u22 22) u86 86),Z1490,Z1490⟩,⟨Z2401,(R (R Z6541 u40 40) u104 104),Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R Z7692 u108 108),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z669 u78 78),Z4878,(R Z669 u78 78),(R Z669 u78 78)⟩,⟨Z1770,Z5578,Z1770,Z1770⟩,⟨Z2659,(R (R Z6894 u40 40) u104 104),Z2659,Z2659⟩,⟨Z3536,(R Z7811 u108 108),Z3536,Z3536⟩⟩,⟨⟨(R Z888 u20 20),Z5012,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1956,(R Z5809 u124 124),Z1956,Z1956⟩,⟨Z2859,Z7097,Z2859,Z2859⟩,Z3746⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4136 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1321,(R (R Z5322 u22 22) u86 86),Z1321,Z1321⟩,⟨(R Z2266 u42 42),(R (R (R Z6266 u40 40) u83 83) u104 104),(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3177,(R Z7349 u83 83),Z3177,Z3177⟩⟩,⟨⟨(R u65 Z452 65),(R Z4584 u124 124),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1519,(R (R Z5414 u22 22) u86 86),Z1519,Z1519⟩,⟨(R Z2503 u108 108),(R (R Z6576 u40 40) u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u127 Z3293 127),(R (R Z7716 u40 40) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4938 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,(R Z5641 u124 124),Z1815,Z1815⟩,⟨(R u113 Z2732 113),Z6962,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3613,(R (R (R Z7831 u40 40) u104 104) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z1069,(R Z5049 u124 124),Z1069,Z1069⟩,⟨(R Z1998 u40 40),(R Z5860 u124 124),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u49 Z2921 49),(R (R Z7145 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3799,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1075,(R Z5054 u124 124),Z1075,Z1075⟩,⟨(R Z2025 u104 104),(R Z5869 u124 124),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2947 113),(R (R Z7156 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,(R Z4170 u78 78),Z247,Z247⟩,⟨(R (R Z1338 u82 82) u92 92),(R (R Z5327 u22 22) u86 86),(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨Z2304,(R Z6280 u83 83),Z2304,Z2304⟩,⟨Z3196,(R Z7369 u83 83),Z3196,Z3196⟩⟩,⟨⟨Z471,Z4612,Z471,Z471⟩,⟨Z1539,Z5419,Z1539,Z1539⟩,⟨(R u49 Z2511 49),(R (R Z6604 u40 40) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3316 u124 124),(R Z7726 u108 108),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4943 u22 22) u86 86),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1826,(R Z5650 u124 124),Z1826,Z1826⟩,⟨(R u113 Z2744 113),Z6984,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3843,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5106 u78 78),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨(R u106 Z2167 106),(R Z6084 u108 108),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u106 Z2997 106),(R Z7221 u82 82),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z300,(R (R Z4274 u22 22) u86 86),Z300,Z300⟩,⟨(R u28 Z1395 28),(R (R Z5348 u22 22) u86 86),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2347,Z6410,Z2347,Z2347⟩,⟨Z3220,(R Z7482 u108 108),Z3220,Z3220⟩⟩,⟨⟨(R u15 Z518 15),(R Z4732 u124 124),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1606,Z5511,Z1606,Z1606⟩,⟨(R u113 Z2536 113),(R (R (R Z6642 u40 40) u104 104) u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3397,(R (R Z7750 u40 40) u104 104),Z3397,Z3397⟩⟩,⟨⟨Z758,Z4968,Z758,Z758⟩,⟨Z1899,Z5721,Z1899,Z1899⟩,⟨Z2787,(R (R Z7002 u40 40) u104 104),Z2787,Z2787⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3882,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1282,(R Z5153 u78 78),Z1282,Z1282⟩,⟨Z2189,(R (R Z6143 u40 40) u104 104),Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R Z7257 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4336,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1452,(R (R Z5372 u22 22) u86 86),Z1452,Z1452⟩,⟨(R u106 Z2375 106),Z6496,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u63 Z3244 63),(R (R Z7612 u40 40) u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u68 Z593 68),(R (R Z4791 u22 22) u86 86),(R u68 Z593 68),(R u68 Z593 68)⟩,⟨(R Z1734 u42 42),Z5545,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u113 Z2573 113),(R Z6684 u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3489,(R (R (R Z7779 u40 40) u104 104) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R Z810 u78 78),(R Z4989 u124 124),(R Z810 u78 78),(R Z810 u78 78)⟩,⟨Z1930,Z5779,Z1930,Z1930⟩,⟨(R u63 Z2824 63),Z7032,(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3725⟩⟩,⟨⟨⟨(R u84 (R u68 Z187 68) 84),Z4086,(R u84 (R u68 Z187 68) 84),(R u84 (R u68 Z187 68) 84)⟩,⟨(R u28 Z1299 28),(R Z5189 u78 78),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2248,(R (R (R Z6207 u40 40) u82 82) u104 104),Z2248,Z2248⟩,⟨(R u63 Z3140 63),(R (R Z7286 u82 82) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z414 1),Z4460,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1499,(R (R (R Z5395 u22 22) u86 86) u124 124),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6548,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3265 63),Z7697,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z688,(R Z4907 u78 78),Z688,Z688⟩,⟨Z1796,Z5599,Z1796,Z1796⟩,⟨(R Z2671 u20 20),(R Z6907 u82 82),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3581,(R (R (R Z7820 u40 40) u104 104) u116 116),Z3581,Z3581⟩⟩,⟨⟨(R Z939 u20 20),Z5020,(R Z939 u20 20),(R Z939 u20 20)⟩,⟨Z1967,(R Z5816 u124 124),Z1967,Z1967⟩,⟨(R (R Z2882 u24 24) u40 40),Z7119,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3813,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1145,(R (R (R Z5076 u22 22) u78 78) u86 86),Z1145,Z1145⟩,⟨Z2083,Z6030,Z2083,Z2083⟩,⟨(R u113 Z2956 113),(R Z7165 u108 108),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4184 u78 78) u124 124),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u28 Z1343 28),(R (R Z5331 u22 22) u86 86),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2319,Z6312,Z2319,Z2319⟩,⟨Z3200,(R (R (R Z7381 u40 40) u83 83) u104 104),Z3200,Z3200⟩⟩,⟨⟨(R Z485 u42 42),Z4636,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R (R Z1550 u78 78) u86 86),Z5427,(R (R Z1550 u78 78) u86 86),(R (R Z1550 u78 78) u86 86)⟩,⟨(R u49 Z2524 49),Z6624,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3323,(R (R Z7734 u40 40) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4948 u22 22) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u68 Z1848 68),(R Z5696 u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2755,(R Z6989 u116 116),Z2755,Z2755⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1235,(R Z5116 u78 78),Z1235,Z1235⟩,⟨(R u106 Z2171 106),Z6098,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3009,(R (R (R Z7241 u40 40) u82 82) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4282 u22 22) u86 86),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u28 Z1401 28),(R (R Z5353 u22 22) u86 86),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2352,(R (R Z6423 u40 40) u104 104),Z2352,Z2352⟩,⟨Z3224,Z7587,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z543 79),Z4740,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R Z1655 u92 92),Z5520,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨Z2541,(R (R Z6648 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3418,(R Z7756 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z762 15),Z4973,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1906,(R Z5741 u124 124),Z1906,Z1906⟩,⟨Z2796,Z7012,Z2796,Z2796⟩,Z3680⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3986 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1287,(R Z5160 u78 78),Z1287,Z1287⟩,⟨Z2198,Z6164,Z2198,Z2198⟩,⟨(R u28 Z3075 28),(R Z7264 u82 82),(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨(R (R Z375 u4 4) u40 40),(R Z4364 u124 124),(R (R Z375 u4 4) u40 40),(R (R Z375 u4 4) u40 40)⟩,⟨Z1471,(R (R Z5379 u22 22) u86 86),Z1471,Z1471⟩,⟨(R u106 Z2380 106),(R (R Z6507 u40 40) u104 104),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3250 127),(R (R Z7617 u40 40) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4822,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z1749 106),Z5554,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u49 Z2597 49),Z6698,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3496,(R (R Z7799 u40 40) u104 104),Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5002,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1934,Z5785,Z1934,Z1934⟩,⟨(R u127 Z2840 127),(R (R (R Z7046 u40 40) u82 82) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3733⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4100,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u28 Z1303 28),(R (R Z5314 u22 22) u86 86),(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨Z2252,(R Z6220 u82 82),Z2252,Z2252⟩,⟨(R u127 Z3154 127),(R Z7292 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z437 65),Z4494,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1504,(R (R (R Z5406 u22 22) u86 86) u124 124),Z1504,Z1504⟩,⟨Z2454,Z6556,Z2454,Z2454⟩,⟨(R u63 Z3269 63),Z7706,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z692,(R Z4911 u78 78),Z692,Z692⟩,⟨Z1800,(R Z5606 u124 124),Z1800,Z1800⟩,⟨(R u49 Z2706 49),(R Z6911 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,(R (R (R (R Z7824 u40 40) u104 104) u108 108) u116 116),Z3589,Z3589⟩⟩,⟨⟨Z1038,Z5032,Z1038,Z1038⟩,⟨(R Z1971 u104 104),(R Z5833 u124 124),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u88 Z2889 88),Z7128,(R u88 Z2889 88),(R u88 Z2889 88)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u88 Z1159 88),(R (R (R Z5083 u22 22) u78 78) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2108 u42 42),Z6052,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2976,(R Z7193 u82 82),Z2976,Z2976⟩⟩,⟨⟨Z277,(R (R Z4255 u22 22) u86 86),Z277,Z277⟩,⟨Z1356,(R (R Z5336 u22 22) u86 86),Z1356,Z1356⟩,⟨Z2329,(R (R Z6324 u40 40) u104 104),Z2329,Z2329⟩,⟨Z3208,(R (R Z7446 u40 40) u104 104),Z3208,Z3208⟩⟩,⟨⟨Z499,(R Z4688 u124 124),Z499,Z499⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5462 u124 124),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2528 113),(R (R Z6631 u40 40) u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,(R (R Z7741 u40 40) u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z748 79),Z4952,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1874,Z5709,Z1874,Z1874⟩,⟨Z2774,Z6993,Z2774,Z2774⟩,Z3642⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3868,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1260,(R Z5128 u78 78),Z1260,Z1260⟩,⟨(R u106 Z2181 106),Z6118,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3018,(R Z7247 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4298 u22 22) u86 86),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u28 Z1410 28),(R (R Z5362 u22 22) u86 86),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2362,(R Z6430 u108 108),Z2362,Z2362⟩,⟨Z3228,Z7591,Z3228,Z3228⟩⟩,⟨⟨(R u79 Z551 79),(R (R (R Z4752 u22 22) u78 78) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5528,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2545 49),(R Z6654 u108 108),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3455,(R Z7761 u108 108),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z766 15),(R Z4977 u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1917,(R Z5752 u124 124),Z1917,Z1917⟩,⟨(R Z2803 u86 86),(R (R (R Z7017 u40 40) u104 104) u108 108),(R Z2803 u86 86),(R Z2803 u86 86)⟩,Z3697⟩⟩,⟨⟨⟨(R u68 Z176 68),Z4028,(R u68 Z176 68),(R u68 Z176 68)⟩,⟨(R u28 Z1291 28),(R Z5168 u78 78),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2230,(R Z6184 u82 82),Z2230,Z2230⟩,⟨Z3085,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3085,Z3085⟩⟩,⟨⟨(R (R (R Z379 u4 4) u24 24) u40 40),Z4404,(R (R (R Z379 u4 4) u24 24) u40 40),(R (R (R Z379 u4 4) u24 24) u40 40)⟩,⟨Z1481,(R (R Z5384 u22 22) u86 86),Z1481,Z1481⟩,⟨Z2388,Z6530,Z2388,Z2388⟩,⟨(R u127 Z3255 127),Z7689,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4850,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 Z1756 106),Z5573,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R u113 Z2634 113),(R Z6884 u82 82),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3517,Z7807,Z3517,Z3517⟩⟩,⟨⟨(R (R Z885 u20 20) u22 22),Z5009,(R (R Z885 u20 20) u22 22),(R (R Z885 u20 20) u22 22)⟩,⟨Z1944,Z5803,Z1944,Z1944⟩,⟨(R u127 Z2850 127),(R Z7058 u83 83),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3741⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4120,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1307,(R (R Z5318 u22 22) u86 86),Z1307,Z1307⟩,⟨Z2262,(R Z6244 u83 83),Z2262,Z2262⟩,⟨(R u127 Z3165 127),(R Z7343 u83 83),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z447 65),Z4556,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1512,(R (R Z5411 u22 22) u86 86),Z1512,Z1512⟩,⟨(R Z2479 u40 40),Z6566,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3273 63),(R (R (R Z7713 u40 40) u104 104) u108 108),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z696,(R (R Z4919 u78 78) u124 124),Z696,Z696⟩,⟨Z1812,Z5616,Z1812,Z1812⟩,⟨(R u49 Z2719 49),(R (R (R Z6925 u40 40) u83 83) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3596,(R (R Z7828 u40 40) u104 104),Z3596,Z3596⟩⟩,⟨⟨Z1049,Z5044,Z1049,Z1049⟩,⟨Z1975,Z5857,Z1975,Z1975⟩,⟨(R u49 Z2914 49),(R (R Z7138 u40 40) u104 104),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R (R Z5087 u22 22) u78 78) u86 86),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨(R u106 Z2115 106),(R (R Z6074 u40 40) u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R Z2988 u42 42),(R Z7217 u82 82),(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R Z296 u86 86),(R (R Z4262 u22 22) u86 86),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R (R Z1388 u83 83) u92 92),(R (R Z5341 u22 22) u86 86),(R (R Z1388 u83 83) u92 92),(R (R Z1388 u83 83) u92 92)⟩,⟨Z2342,Z6344,Z2342,Z2342⟩,⟨Z3214,(R (R (R Z7471 u40 40) u104 104) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R Z506 u78 78),(R Z4704 u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5497 u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2532 113),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3378,Z7746,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z752 79),Z4962,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1893,Z5716,Z1893,Z1893⟩,⟨(R Z2778 u22 22),Z6997,(R Z2778 u22 22),(R Z2778 u22 22)⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3878,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1267,(R Z5144 u78 78),Z1267,Z1267⟩,⟨(R (R u106 Z2185 106) u108 108),Z6130,(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R u63 Z3025 63),(R (R Z7252 u82 82) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R Z4308 u22 22) u86 86) u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u28 Z1417 28),(R (R Z5368 u22 22) u86 86),(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R Z2369 u42 42),Z6444,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3235 63),Z7597,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z562,(R (R Z4786 u22 22) u86 86),Z562,Z562⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5540 u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2549 49),Z6672,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3464,Z7768,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z791 79),Z4982,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1922,Z5774,Z1922,Z1922⟩,⟨(R u63 Z2808 63),(R (R Z7021 u40 40) u104 104),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3704⟩⟩,⟨⟨⟨(R u84 (R u68 Z183 68) 84),(R (R Z4060 u22 22) u86 86),(R u84 (R u68 Z183 68) 84),(R u84 (R u68 Z183 68) 84)⟩,⟨Z1295,(R Z5183 u78 78),Z1295,Z1295⟩,⟨(R Z2238 u108 108),(R Z6200 u82 82),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3092,(R (R (R Z7276 u40 40) u82 82) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u88 (R u68 Z391 68) 88),Z4436,(R u88 (R u68 Z391 68) 88),(R u88 (R u68 Z391 68) 88)⟩,⟨Z1494,(R (R (R Z5388 u22 22) u86 86) u124 124),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z6542 u40 40) u104 104),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),Z7693,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z676,Z4890,Z676,Z676⟩,⟨Z1786,Z5581,Z1786,Z1786⟩,⟨Z2664,(R Z6896 u108 108),Z2664,Z2664⟩,⟨Z3542,Z7813,Z3542,Z3542⟩⟩,⟨⟨(R Z889 u22 22),Z5015,(R Z889 u22 22),(R Z889 u22 22)⟩,⟨Z1957,Z5810,Z1957,Z1957⟩,⟨Z2860,Z7098,Z2860,Z2860⟩,Z3747⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z4140 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1324,(R (R Z5323 u22 22) u86 86),Z1324,Z1324⟩,⟨(R Z2268 u42 42),(R (R (R Z6267 u40 40) u83 83) u104 104),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3182,(R Z7351 u83 83),Z3182,Z3182⟩⟩,⟨⟨Z455,Z4592,Z455,Z455⟩,⟨(R Z1525 u22 22),(R (R (R Z5415 u22 22) u86 86) u124 124),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2504 u104 104),Z6580,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3294 127),(R (R Z7717 u40 40) u104 104),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4939 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1817,Z5643,Z1817,Z1817⟩,⟨(R u113 Z2733 113),(R (R Z6964 u40 40) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3614,(R (R Z7832 u40 40) u104 104),Z3614,Z3614⟩⟩,⟨⟨(R Z1070 u86 86),Z5050,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R Z2001 u40 40),(R Z5862 u124 124),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2932 49),(R (R Z7152 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27945 ok27945)
