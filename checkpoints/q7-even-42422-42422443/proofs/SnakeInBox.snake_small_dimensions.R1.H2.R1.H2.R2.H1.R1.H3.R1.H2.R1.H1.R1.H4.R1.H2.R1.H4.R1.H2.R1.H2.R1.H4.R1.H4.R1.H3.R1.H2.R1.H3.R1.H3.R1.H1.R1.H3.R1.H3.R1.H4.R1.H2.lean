import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s28307 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658683621420) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 9298086840443081441308) (lf 1368103) (lf 1368103)) (node (lf 647185) (lf 1098983323445657636) (lf 647185) (lf 647185)) (node (lf 8389566525) (lf 107762072485908) (lf 8389566525) (lf 8389566525))) (node (node (lf 13490004101) (lf 131954482479188) (lf 13490004101) (lf 13490004101)) (node (lf 1466419) (lf 1080983764853276716) (lf 1466419) (lf 1466419)) (node (lf 990912328639266970) (lf 115455701016658) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3293449) (lf 972885282792341542) (lf 3293449) (lf 3293449))) (node (node (lf 14161240211) (lf 9150512881256066826256) (lf 14161240211) (lf 14161240211)) (node (lf 66524816023577) (lf 8043744288718243676218) (lf 66524816023577) (lf 66524816023577)) (node (lf 876587) (lf 111059802062856) (lf 876587) (lf 876587)) (node (lf 3375425) (lf 1098989372370223164) (lf 3375425) (lf 3375425))) (node (node (lf 103914386186389) (lf 113255335444504) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564847) (lf 1080983764853276756) (lf 1564847) (lf 1564847)) (node (lf 16980549875) (lf 891816089708183612) (lf 16980549875) (lf 16980549875)) (lf 3187075))) (node (node (node (lf 1335431) (lf 1080959579020197934) (lf 1335431) (lf 1335431)) (node (lf 1351817) (lf 837769590141796396) (lf 1351817) (lf 1351817)) (node (lf 1089990970752647314) (lf 801734198536060970) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1056879) (lf 7969741127546529169444) (lf 1056879) (lf 1056879))) (node (node (lf 702640716170477700) (lf 1135043456478969976) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12416606357) (lf 1117002670428586030) (lf 12416606357) (lf 12416606357)) (node (lf 17181671584) (lf 846753704886894600) (lf 17181671584) (lf 17181671584)) (node (lf 3375389) (lf 828755796904312874) (lf 3375389) (lf 3375389))) (node (node (lf 3691192343) (lf 927827290380009496) (lf 3691192343) (lf 3691192343)) (node (lf 94902964506261946789871642) (lf 9150512907644345892928) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1957999) (lf 81373256548372) (lf 1957999) (lf 1957999)) (node (lf 3162451) (lf 118760409989208) (lf 3162451) (lf 3162451))) (node (node (lf 8117414157133615939724) (lf 1135039055815114776) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1728707) (lf 115461539487826) (lf 1728707) (lf 1728707)) (node (lf 16577880279) (lf 1098987170125742150) (lf 16577880279) (lf 16577880279)) (lf 734172510832263184))) (node (node (node (lf 11074117765) (lf 1135009371618508858) (lf 11074117765) (lf 11074117765)) (node (lf 8633913991695749628042) (lf 1080966172666970156) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 135804250415255) (lf 105015709335608) (lf 135804250415255) (lf 135804250415255)) (node (lf 2023663) (lf 990895283120865316) (lf 2023663) (lf 2023663))) (node (node (lf 11745222795) (lf 7600761199080276983824) (lf 11745222795) (lf 11745222795)) (node (lf 846777896962130068) (lf 8855301946572114755638) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1925315) (lf 6272631650169745866760) (lf 1925315) (lf 1925315)) (node (lf 3162407) (lf 1098989371699134514) (lf 3162407) (lf 3162407))) (node (node (lf 31338296188937) (lf 138546786959384) (lf 31338296188937) (lf 31338296188937)) (node (lf 1548349) (lf 1080977173689270350) (lf 1548349) (lf 1548349)) (node (lf 16040714415) (lf 828753600296976422) (lf 16040714415) (lf 16040714415)) (node (lf 3440987) (lf 134153975529576) (lf 3440987) (lf 3440987))) (node (node (lf 1237135) (lf 8855220867485170778140) (lf 1237135) (lf 1237135)) (node (lf 127008023109831) (lf 81373256474644) (lf 127008023109831) (lf 127008023109831)) (node (lf 136905775554777) (lf 882795696850501652) (lf 136905775554777) (lf 136905775554777)) (lf 1116999919636250640))) (node (node (node (lf 13355835527) (lf 119860190797914) (lf 13355835527) (lf 13355835527)) (node (lf 11745419407) (lf 136352864600108) (lf 11745419407) (lf 11745419407)) (node (lf 14564384969) (lf 13154902120) (lf 14564384969) (lf 14564384969)) (node (lf 2105593) (lf 120957285761060) (lf 2105593) (lf 2105593))) (node (node (lf 10805715081) (lf 9150404794865009737744) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 9298140897932261146678) (lf 101717107957927) (lf 101717107957927)) (node (lf 7047274567) (lf 882806691161636872) (lf 7047274567) (lf 7047274567)) (node (lf 3162419) (lf 972888582535184440) (lf 3162419) (lf 3162419))) (node (node (lf 14698127515) (lf 1135009369000722456) (lf 14698127515) (lf 14698127515)) (node (lf 12685107357) (lf 1135039060915486832) (lf 12685107357) (lf 12685107357)) (node (lf 16443662515) (lf 93467884453930) (lf 16443662515) (lf 16443662515)) (lf 3195245)) (node (node (lf 319523) (lf 7600923335263932383260) (lf 319523) (lf 319523)) (node (lf 1053962173398212802) (lf 107764958527508) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 8255266875) (lf 801722104512135188) (lf 8255266875) (lf 8255266875)) (lf 878307490923020316)))) (node (node (node (node (lf 90119) (lf 138549404860460) (lf 90119) (lf 90119)) (node (lf 10847144912192639614982) (lf 8855401011470265925660) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 1728595) (lf 860285396503117862) (lf 1728595) (lf 1728595)) (node (lf 141304224719069) (lf 945866982354993172) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 9597722763) (lf 981902377450422358) (lf 9597722763) (lf 9597722763)) (node (lf 11289920815357227327522) (lf 1135039055815114796) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 16980353243) (lf 118754235899992) (lf 16980353243) (lf 16980353243)) (node (lf 3457297) (lf 990900780813303846) (lf 3457297) (lf 3457297))) (node (node (lf 15944596496403) (lf 1134986279256752144) (lf 15944596496403) (lf 15944596496403)) (node (lf 1515703) (lf 9150666026733141884986) (lf 1515703) (lf 1515703)) (node (lf 16846250155) (lf 738671712144752660) (lf 16846250155) (lf 16846250155)) (node (lf 3506497) (lf 120958896373820) (lf 3506497) (lf 3506497))) (node (node (lf 88521223348365) (lf 1117005965339246616) (lf 88521223348365) (lf 88521223348365)) (node (lf 96718788228421268288241696) (lf 8855419057754612645974) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1135043461982863588) (lf 103363489103932) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3416479))) (node (node (node (lf 1597579) (lf 1135014320159031342) (lf 1597579) (lf 1597579)) (node (lf 32438747504683) (lf 100061195714604) (lf 32438747504683) (lf 32438747504683)) (node (lf 64327135158293) (lf 107763548807210) (lf 64327135158293) (lf 64327135158293)) (node (lf 1007711) (lf 7748398213060121411620) (lf 1007711) (lf 1007711))) (node (node (lf 85771370446980) (lf 864770297587499024) (lf 85771370446980) (lf 85771370446980)) (node (lf 16443220147) (lf 1080959575597416494) (lf 16443220147) (lf 16443220147)) (node (lf 942183) (lf 945832896689225736) (lf 942183) (lf 942183)) (node (lf 3522845) (lf 990895283523518506) (lf 3522845) (lf 3522845))) (node (node (lf 14429642899) (lf 1134992876326060056) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 1135012667535818816) (lf 103916399648939) (lf 103916399648939)) (node (lf 7584210991) (lf 801730903021076516) (lf 7584210991) (lf 7584210991)) (node (lf 3342675) (lf 134153572876392) (lf 3342675) (lf 3342675))) (node (node (lf 221207) (lf 837755296490553372) (lf 221207) (lf 221207)) (node (lf 1026930679425286276) (lf 860278797419986952) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16577650871) (lf 134153975726196) (lf 16577650871) (lf 16577650871)) (lf 819744752043212816))) (node (node (node (lf 7231862348606289805445) (lf 107215269298240) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4094009381) (lf 927847081589604396) (lf 4094009381) (lf 4094009381)) (node (lf 1108004270019068102) (lf 972880879981101116) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2105473) (lf 945863684893851684) (lf 2105473) (lf 2105473))) (node (node (lf 13892968591) (lf 819734300642869264) (lf 13892968591) (lf 13892968591)) (node (lf 1098981675118133396) (lf 981894682144096310) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 8929278100447367282850) (lf 7305649318299359805448) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326247) (lf 7305757431078695960632) (lf 3326247) (lf 3326247))) (node (node (lf 84628054252200188107210772) (lf 1116988373152940056) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 33539064438813) (lf 119860189937748) (lf 33539064438813) (lf 33539064438813)) (node (lf 925801) (lf 111061815623718) (lf 925801) (lf 925801)) (node (lf 3318163) (lf 1098993765584797778) (lf 3318163) (lf 3318163))) (node (node (lf 2214830097) (lf 7896026204447548293148) (lf 2214830097) (lf 2214830097)) (node (lf 8486466154191170060422) (lf 13154902156) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 141303956054201) (lf 738671709728833556) (lf 141303956054201) (lf 141303956054201)) (lf 1135014318145765392))) (node (node (node (lf 7305658333200028598407) (lf 131954818703472) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131403384971431) (lf 981897974504865836) (lf 131403384971431) (lf 131403384971431)) (node (lf 1794139) (lf 111063963525190) (lf 1794139) (lf 1794139)) (node (lf 2105537) (lf 6936741474914936373286) (lf 2105537) (lf 2105537))) (node (node (lf 3422724115) (lf 900825488254566416) (lf 3422724115) (lf 3422724115)) (node (lf 135801968418983) (lf 900825491073138746) (lf 135801968418983) (lf 135801968418983)) (node (lf 16040911015) (lf 882808890184925192) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 9002956965054864048184) (lf 3326259) (lf 3326259))) (node (node (lf 14698111115) (lf 963875879145439256) (lf 14698111115) (lf 14698111115)) (node (lf 16980123837) (lf 1080977167783460942) (lf 16980123837) (lf 16980123837)) (node (lf 16846315699) (lf 97865930965042) (lf 16846315699) (lf 16846315699)) (lf 3482023)) (node (node (lf 1368227) (lf 9150449837458353291292) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 120956211945492) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16980599003) (lf 7969822183543728963604) (lf 16980599003) (lf 16980599003)) (lf 95668450738220)))) (node (node (node (node (lf 77978150488493595035746308) (lf 878304193596047406) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12282290311) (lf 9150566931048665137180) (lf 12282290311) (lf 12282290311)) (node (lf 102158438002440724053245970) (lf 891817740720455718) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1153060609606975708) (lf 945837292588253204) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 11476787339) (lf 1135024766928781398) (lf 11476787339) (lf 11476787339)) (node (lf 12282388627) (lf 8043618181331607306286) (lf 12282388627) (lf 12282388627)) (node (lf 778331) (lf 134153237332072) (lf 778331) (lf 778331)) (node (lf 3277077) (lf 120957419978790) (lf 3277077) (lf 3277077))) (node (node (lf 10182981044251920580612) (lf 9298140877041540218896) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711622839) (lf 109964048367680) (lf 16711622839) (lf 16711622839)) (node (lf 876589) (lf 828743704692326420) (lf 876589) (lf 876589)) (node (lf 3211591) (lf 14765605060) (lf 3211591) (lf 3211591))) (node (node (lf 121506840682637) (lf 138546787287064) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953559201) (lf 9298239994716249522262) (lf 12953559201) (lf 12953559201)) (node (lf 8121147479) (lf 115461875400786) (lf 8121147479) (lf 8121147479)) (lf 3383707))) (node (node (node (lf 1089541) (lf 1135014320695902262) (lf 1089541) (lf 1089541)) (node (lf 90068884532266470469812234) (lf 1116992771199516716) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 48934106587207) (lf 107764958773298) (lf 48934106587207) (lf 48934106587207)) (node (lf 115457138689183988937637950) (lf 882806693040685092) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 5301739535) (lf 963849490866044944) (lf 5301739535) (lf 5301739535)) (node (lf 12685090965) (lf 7084387493895012302902) (lf 12685090965) (lf 12685090965)) (node (lf 1990885) (lf 1098955284020101128) (lf 1990885) (lf 1990885)) (node (lf 3490079) (lf 7969822200036403380274) (lf 3490079) (lf 3490079))) (node (node (lf 963870385950048390) (lf 105557411594264) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 138001394393259) (lf 9298122889031309770816) (lf 138001394393259) (lf 138001394393259)) (node (lf 16175194347) (lf 891802895568650276) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 990907380030652486) (lf 3424599) (lf 3424599))) (node (node (lf 86441664369572614215221262) (lf 85767544471580) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736550504854511682) (lf 891817738707189768) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 70926621122665) (lf 120960775716952) (lf 70926621122665) (lf 70926621122665)) (lf 878307490117713936))) (node (node (node (lf 4764803079) (lf 1080971125838446656) (lf 4764803079) (lf 4764803079)) (node (lf 61026049810471) (lf 1080969471201902636) (lf 61026049810471) (lf 61026049810471)) (node (lf 1108003719927611542) (lf 13557596351) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8658034801) (lf 1098986072224727076) (lf 8658034801) (lf 8658034801))) (node (node (lf 2214731785) (lf 79170474704912) (lf 2214731785) (lf 2214731785)) (node (lf 31339772796951) (lf 9150512902146787754038) (lf 31339772796951) (lf 31339772796951)) (node (lf 7047258149) (lf 6936723444023752441864) (lf 7047258149) (lf 7047258149)) (node (lf 3375405) (lf 111063829250104) (lf 3375405) (lf 3375405))) (node (node (lf 3959660571) (lf 100061195714584) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311917) (lf 981902379933450326) (lf 68723839311917) (lf 68723839311917)) (node (lf 7852679251) (lf 91268861198374) (lf 7852679251) (lf 7852679251)) (lf 3309923)) (node (node (lf 4362346513) (lf 7084387479601361141788) (lf 4362346513) (lf 4362346513)) (node (lf 119310502125705) (lf 13557137503) (lf 119310502125705) (lf 119310502125705)) (node (lf 1121531563521802424) (lf 747678908983590932) (lf 1121531563521802424) (lf 1121531563521802424)) (lf 13423370264))) (node (node (node (lf 9739988966106397196292) (lf 963883583041880142) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1433745) (lf 117653516222508) (lf 1433745) (lf 1433745)) (node (lf 1558312547588464666) (lf 1098987168514957382) (lf 1558312547588464666) (lf 1558312547588464666)) (node (lf 3219847) (lf 882806693174902822) (lf 3219847) (lf 3219847))) (node (node (lf 5570453523) (lf 9298023783451228373008) (lf 5570453523) (lf 5570453523)) (node (lf 9076653869361651925158) (lf 9150449853951027707962) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1108016365720617126) (lf 990895281241817096) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3277113) (lf 111063829282876) (lf 3277113) (lf 3277113))) (node (node (lf 33537319477269) (lf 1135012667535654936) (lf 33537319477269) (lf 33537319477269)) (node (lf 1564735) (lf 8855401038958056620110) (lf 1564735) (lf 1564735)) (node (lf 68727597867123) (lf 891813890684928056) (lf 68727597867123) (lf 68727597867123)) (lf 3342709)) (node (node (lf 1315075282931302404) (lf 963880281889751068) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 131405532717199) (lf 860285396368900132) (lf 131405532717199) (lf 131405532717199)) (node (lf 16846250203) (lf 909830488754454548) (lf 16846250203) (lf 16846250203)) (lf 105557613084716)))) (node (node (node (node (lf 1335429) (lf 927837191689322542) (lf 1335429) (lf 1335429)) (node (lf 1368229) (lf 819750793317302316) (lf 1368229) (lf 1368229)) (node (lf 120410953375891) (lf 120959098208294) (lf 120410953375891) (lf 120410953375891)) (node (lf 1139548161054572732) (lf 9002983966861419020308) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 13624500363) (lf 1135026965952036954) (lf 13624500363) (lf 13624500363)) (node (lf 102816619585683) (lf 9298023799943902789678) (lf 102816619585683) (lf 102816619585683)) (node (lf 14832836769) (lf 747674513084563464) (lf 14832836769) (lf 14832836769)) (node (lf 3424537) (lf 9002812842170206535722) (lf 3424537) (lf 3424537))) (node (node (lf 85771907383428) (lf 85764859985944) (lf 85771907383428) (lf 85771907383428)) (node (lf 16711688377) (lf 1117002671636545600) (lf 16711688377) (lf 16711688377)) (node (lf 8389435437) (lf 111060607664148) (lf 8389435437) (lf 8389435437)) (node (lf 3342663) (lf 120960373522514) (lf 3342663) (lf 3342663))) (node (node (lf 121508719730829) (lf 1135024762163740696) (lf 121508719730829) (lf 121508719730829)) (node (lf 680003) (lf 105015306608690) (lf 680003) (lf 680003)) (node (lf 16712130803) (lf 134153573073012) (lf 16712130803) (lf 16712130803)) (lf 3539327))) (node (node (node (lf 9463472261) (lf 963872585778118714) (lf 9463472261) (lf 9463472261)) (node (lf 837765199679471754) (lf 927843783054671916) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804250415315) (lf 105015306682418) (lf 135804250415315) (lf 135804250415315)) (node (lf 2105535) (lf 882808892063973412) (lf 2105535) (lf 2105535))) (node (node (lf 9731956875) (lf 702640709660016656) (lf 9731956875) (lf 9731956875)) (node (lf 12684927125) (lf 900825490804703286) (lf 12684927125) (lf 12684927125)) (node (lf 1990887) (lf 882786899952041992) (lf 1990887) (lf 1990887)) (node (lf 3227941) (lf 107764085751858) (lf 3227941) (lf 3227941))) (node (node (lf 31338296188949) (lf 117653515894808) (lf 31338296188949) (lf 31338296188949)) (node (lf 9224227824150620029098) (lf 9298276011418640646208) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16040943823) (lf 120957286055972) (lf 16040943823) (lf 16040943823)) (node (lf 3277145) (lf 115462277759058) (lf 3277145) (lf 3277145))) (node (node (lf 1564833) (lf 1116978477548273692) (lf 1564833) (lf 1564833)) (node (lf 127007486189767) (lf 105012488110088) (lf 127007486189767) (lf 127007486189767)) (node (lf 66527500640313) (lf 134155183685748) (lf 66527500640313) (lf 66527500640313)) (lf 107212048072720))) (node (node (node (lf 10134560903) (lf 113263121031246) (lf 10134560903) (lf 10134560903)) (node (lf 11142328850567594819598) (lf 13422460972) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 66526426882073) (lf 118760410701912) (lf 66526426882073) (lf 66526426882073)) (node (lf 17249050865) (lf 990907377748951076) (lf 17249050865) (lf 17249050865))) (node (node (lf 9731956873) (lf 1134986279256424464) (lf 9731956873) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 1135007169977679926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16443547845) (lf 7969759126551875895304) (lf 16443547845) (lf 16443547845)) (node (lf 3359023) (lf 107764488405048) (lf 3359023) (lf 3359023))) (node (node (lf 85232590957988797898440714) (lf 864793387331960856) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 11658900736126696767532) (lf 1080983770759037018) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 7718199347) (lf 846770197829746730) (lf 7718199347) (lf 7718199347)) (lf 3260777)) (node (node (lf 1319057) (lf 8855274910680699322396) (lf 1319057) (lf 1319057)) (node (lf 118760746303624) (lf 9396093023) (lf 118760746303624) (lf 118760746303624)) (node (lf 8389615731) (lf 882798995385434132) (lf 8389615731) (lf 8389615731)) (lf 89620667007004))) (node (node (node (lf 1188963496839159812) (lf 1135020368882270286) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 1974465) (lf 138546787287084) (lf 1974465) (lf 1974465)) (node (lf 138003542139083) (lf 13556842591) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326211) (lf 7969840207837843128358) (lf 3326211) (lf 3326211))) (node (node (lf 14161191059) (lf 1117002668415320080) (lf 14161191059) (lf 14161191059)) (node (lf 1515577) (lf 1135017069743407162) (lf 1515577) (lf 1515577)) (node (lf 1621361843598311524) (lf 945863683014803464) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3473723) (lf 7748524327043827548220) (lf 3473723) (lf 3473723))) (node (node (lf 1279055281669775386) (lf 119860189937688) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 516143) (lf 9298276019115222040654) (lf 516143) (lf 516143)) (node (lf 13724936103172250681444) (lf 120958628233272) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3424633)) (node (node (lf 10773348923200854310916) (lf 7896134290838605381660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130855776895118) (lf 111061681037348) (lf 130855776895118) (lf 130855776895118)) (node (lf 2072701) (lf 846758100785922068) (lf 2072701) (lf 2072701)) (lf 113260637044780))))) (node (node (node (node (node (lf 90117) (lf 119857706909740) (lf 90117) (lf 90117)) (node (lf 30239724199943) (lf 1080949679992766492) (lf 30239724199943) (lf 30239724199943)) (node (lf 7583948817) (lf 1098968476817285156) (lf 7583948817) (lf 7583948817)) (node (lf 14020102025499227619388) (lf 1098986071150985236) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 13490069641) (lf 136352529055828) (lf 13490069641) (lf 13490069641)) (node (lf 32439284424723) (lf 1117012562409111596) (lf 32439284424723) (lf 32439284424723)) (node (lf 1126020867820241050) (lf 1098993770618060882) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3326217) (lf 107763280445478) (lf 3326217) (lf 3326217))) (node (node (lf 14161436819) (lf 963849490866536464) (lf 14161436819) (lf 14161436819)) (node (lf 1405158271937331224) (lf 9298122885732774887482) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16040943819) (lf 1098989368880562184) (lf 16040943819) (lf 16040943819)) (node (lf 3408193) (lf 945859282820808764) (lf 3408193) (lf 3408193))) (node (node (lf 121506572230805) (lf 963883575726948376) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581121) (lf 1117024657037197396) (lf 1581121) (lf 1581121)) (node (lf 16980582645) (lf 111063292018748) (lf 16980582645) (lf 16980582645)) (lf 3219847))) (node (node (node (lf 1597575) (lf 1080971124630487086) (lf 1597575) (lf 1597575)) (node (lf 1515657) (lf 864791188308672556) (lf 1515657) (lf 1515657)) (node (lf 8929206034056095482002) (lf 828755796300333098) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1056863) (lf 6789167521225479897124) (lf 1056863) (lf 1056863))) (node (node (lf 702640716170477700) (lf 702640708586242064) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16443187379) (lf 1135017068938100782) (lf 16443187379) (lf 16443187379)) (node (lf 17181638816) (lf 107761535877128) (lf 17181638816) (lf 17181638816)) (node (lf 3391773) (lf 9002839863767970807850) (lf 3391773) (lf 3391773))) (node (node (lf 5838675991) (lf 963856087935844376) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550665770) (lf 9298086860234290741312) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 7584211051) (lf 1098959682335047700) (lf 7584211051) (lf 7584211051)) (node (lf 3195219) (lf 1098997069488488536) (lf 3195219) (lf 3195219))) (node (node (lf 270363) (lf 1135043453861691416) (lf 270363) (lf 270363)) (node (lf 125907571875973) (lf 76974941528072) (lf 125907571875973) (lf 125907571875973)) (node (lf 16577880247) (lf 118760812937304) (lf 16577880247) (lf 16577880247)) (lf 89619861700624))) (node (node (node (lf 13221601413) (lf 1135014320964337722) (lf 13221601413) (lf 13221601413)) (node (lf 33538124898341) (lf 1116994970222805036) (lf 33538124898341) (lf 33538124898341)) (node (lf 135804116164807) (lf 107764958855228) (lf 135804116164807) (lf 135804116164807)) (node (lf 2023615) (lf 846766896878944292) (lf 2023615) (lf 2023615))) (node (node (lf 13892706443) (lf 7895909104260166680592) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675520901284) (lf 9298023804341949300790) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1925283) (lf 6789140484234552836104) (lf 1925283) (lf 1925283)) (node (lf 3211559) (lf 1098999267303784498) (lf 3211559) (lf 3211559))) (node (node (lf 48932092846089) (lf 864786790262095896) (lf 48932092846089) (lf 48932092846089)) (node (lf 35738222026797) (lf 1117005970708299854) (lf 35738222026797) (lf 35738222026797)) (node (lf 8855513644349823500462) (lf 846767998806491174) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473755) (lf 990910679370891346) (lf 3473755) (lf 3473755))) (node (node (lf 1564815) (lf 9150368772665060474908) (lf 1564815) (lf 1564815)) (node (lf 8486466157489772093634) (lf 90169349496868) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905775325369) (lf 909817294614724628) (lf 136905775325369) (lf 136905775325369)) (lf 1134986279256350736))) (node (node (node (lf 11208417415) (lf 131954818023459) (lf 11208417415) (lf 11208417415)) (node (lf 16040452263) (lf 138551887888428) (lf 16040452263) (lf 16040452263)) (node (lf 16711885015) (lf 13154189407) (lf 16711885015) (lf 16711885015)) (node (lf 17249018049) (lf 1098968476817358884) (lf 17249018049) (lf 17249018049))) (node (node (lf 720655664502898824) (lf 9297978747454954586128) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957911) (lf 9150666024534118629430) (lf 101717107957911) (lf 101717107957911)) (node (lf 7047274535) (lf 909828288925859848) (lf 7047274535) (lf 7047274535)) (node (lf 3195187) (lf 111063023288376) (lf 3195187) (lf 3195187))) (node (node (lf 12550627475) (lf 109964048203800) (lf 12550627475) (lf 12550627475)) (node (lf 16980091067) (lf 1135043458961997944) (lf 16980091067) (lf 16980091067)) (node (lf 16577880275) (lf 1098971776962953258) (lf 16577880275) (lf 16577880275)) (lf 3244397)) (node (node (lf 352291) (lf 864776895999770652) (lf 352291) (lf 352291)) (node (lf 981897982089117834) (lf 107762072412180) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8255135803) (lf 9002812830075578630164) (lf 8255135803) (lf 8255135803)) (lf 109964250284060)))) (node (node (node (node (lf 155655) (lf 819750800632234030) (lf 155655) (lf 155655)) (node (lf 12282355879) (lf 9150548916650155622428) (lf 12282355879) (lf 12282355879)) (node (lf 50033618231379) (lf 860288695038050342) (lf 50033618231379) (lf 50033618231379)) (node (lf 141304224719037) (lf 111060607369236) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10403029131) (lf 981902379597906006) (lf 10403029131) (lf 10403029131)) (node (lf 11289920813158002606098) (lf 1135043453861691436) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 14832853149) (lf 1098997064119607384) (lf 14832853149) (lf 14832853149)) (node (lf 3490065) (lf 9002902911963730853926) (lf 3490065) (lf 3490065))) (node (node (lf 15944596496389) (lf 8043744265628499492880) (lf 15944596496389) (lf 15944596496389)) (node (lf 16711622839) (lf 9298239979323086733370) (lf 16711622839) (lf 16711622839)) (node (lf 15772246187) (lf 747678911399510036) (lf 15772246187) (lf 15772246187)) (node (lf 3522881) (lf 1098981670956892220) (lf 3522881) (lf 3522881))) (node (node (lf 103914654638229) (lf 1135020364117164056) (lf 103914654638229) (lf 103914654638229)) (node (lf 11806492703664705601568) (lf 9150566962934502342742) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 2023543) (lf 1098981672567603260) (lf 2023543) (lf 2023543)) (lf 3441021))) (node (node (node (lf 1335443) (lf 109964250497078) (lf 1335443) (lf 1335443)) (node (lf 32438747488267) (lf 963870381587218476) (lf 32438747488267) (lf 32438747488267)) (node (lf 64327403610133) (lf 111063493591082) (lf 64327403610133) (lf 64327403610133)) (node (lf 974959) (lf 990885387516067876) (lf 974959) (lf 974959))) (node (node (lf 85771571798148) (lf 109960826650640) (lf 85771571798148) (lf 85771571798148)) (node (lf 12013838485) (lf 1116988373153251374) (lf 12013838485) (lf 12013838485)) (node (lf 106994141370981130044981282) (lf 972854494453497864) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 107763548880938) (lf 3359007) (lf 3359007))) (node (node (lf 12282159239) (lf 95660598984728) (lf 12282159239) (lf 12282159239)) (node (lf 103916399648923) (lf 8043744292016778559552) (lf 103916399648923) (lf 103916399648923)) (node (lf 7449960527) (lf 828752500785348644) (lf 7449960527) (lf 7449960527)) (node (lf 3375445) (lf 945866985710436422) (lf 3375445) (lf 3375445))) (node (node (lf 221199) (lf 864776894657429532) (lf 221199) (lf 221199)) (node (lf 1026930679425286276) (lf 860280996443275272) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 9150697582724241866934) (lf 120960373063762) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 878301992559493136))) (node (node (node (lf 1105927) (lf 963875884313002048) (lf 1105927) (lf 1105927)) (node (lf 1351112876580225060) (lf 105558753935404) (lf 1351112876580225060) (lf 1351112876580225060)) (node (lf 972895731106496662) (lf 103361073111100) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8658067577) (lf 972885282658123812) (lf 8658067577) (lf 8658067577))) (node (node (lf 7600842263877932630150) (lf 837748699420786704) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1098981675520786580) (lf 1080973873946427446) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1876069) (lf 909817293809418248) (lf 1876069) (lf 1876069)) (node (lf 3162411) (lf 7969840217733447778360) (lf 3162411) (lf 3162411))) (node (node (lf 84628054252200188107210760) (lf 837769590141796376) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 68723570860077) (lf 131954818023508) (lf 68723570860077) (lf 68723570860077)) (node (lf 8657969257) (lf 945847190608822310) (lf 8657969257) (lf 8657969257)) (node (lf 3514795) (lf 120960775422040) (lf 3514795) (lf 3514795))) (node (node (lf 4362346525) (lf 8855256896282189807644) (lf 4362346525) (lf 4362346525)) (node (lf 8486466157489704943750) (lf 13154484319) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1153058410315284696) (lf 9002749779680795328532) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 10939105304))) (node (node (node (lf 1122313) (lf 136352865214584) (lf 1122313) (lf 1122313)) (node (lf 131403384971407) (lf 1080977167783411756) (lf 131403384971407) (lf 131403384971407)) (node (lf 67626072694811) (lf 111063962738758) (lf 67626072694811) (lf 67626072694811)) (node (lf 3162371) (lf 765703203097755686) (lf 3162371) (lf 3162371))) (node (node (lf 5570207763) (lf 7600923328666862616592) (lf 5570207763) (lf 5570207763)) (node (lf 135801968418967) (lf 7600923351756606799930) (lf 135801968418967) (lf 135801968418967)) (node (lf 16577781959) (lf 909830487949148168) (lf 16577781959) (lf 16577781959)) (node (lf 3359031) (lf 990910677626060856) (lf 3359031) (lf 3359031))) (node (node (lf 14698373275) (lf 981890277923356696) (lf 14698373275) (lf 14698373275)) (node (lf 139101174472861) (lf 1117005965339295822) (lf 139101174472861) (lf 139101174472861)) (node (lf 16309182643) (lf 1098976175009464370) (lf 16309182643) (lf 16309182643)) (lf 3178869)) (node (node (lf 1400995) (lf 9298023790048298139676) (lf 1400995) (lf 1400995)) (node (lf 1695823) (lf 81370840555540) (lf 1695823) (lf 1695823)) (node (lf 16980598971) (lf 990893083023835156) (lf 16980598971) (lf 16980598971)) (lf 100066497314860)))) (node (node (node (node (lf 1106053) (lf 864786796906020910) (lf 1106053) (lf 1106053)) (node (lf 15503646887) (lf 9150666010240467468316) (lf 15503646887) (lf 15503646887)) (node (lf 102158438020455122562727954) (lf 111063493558310) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1153060609606975676) (lf 9002956945263654748180) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 13624270987) (lf 1080983770423492698) (lf 13624270987) (lf 13624270987)) (node (lf 16308953267) (lf 8855274920576303972398) (lf 16308953267) (lf 16308953267)) (node (lf 778327) (lf 134148204068959) (lf 778327) (lf 778327)) (node (lf 3293461) (lf 1098969576328986662) (lf 3293461) (lf 3293461))) (node (node (lf 10182981046450943836164) (lf 9150666003643397701648) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581241) (lf 963880284305670208) (lf 1581241) (lf 1581241)) (node (lf 1024113) (lf 846758103201841172) (lf 1024113) (lf 1024113)) (node (lf 3227975) (lf 13557596264) (lf 3227975) (lf 3227975))) (node (node (lf 103914386137229) (lf 981902372551442456) (lf 103914386137229) (lf 103914386137229)) (node (lf 17248559293) (lf 9298276023513268551766) (lf 17248559293) (lf 17248559293)) (node (lf 8121147447) (lf 118760410284120) (lf 8121147447) (lf 8121147447)) (lf 3408255))) (node (node (node (lf 1409359877) (lf 864793393975787578) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649227) (lf 1135007169977434156) (lf 102816082649227) (lf 102816082649227)) (node (lf 103367511432038939215151126) (lf 107764085678130) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2105595) (lf 7969822192339821985828) (lf 2105595) (lf 2105595))) (node (node (lf 3154239499) (lf 1080943082922508304) (lf 3154239499) (lf 3154239499)) (node (lf 16443220153) (lf 837769591886659638) (lf 16443220153) (lf 16443220153)) (node (lf 1876163) (lf 6051198663690790535176) (lf 1876163) (lf 1876163)) (node (lf 3522847) (lf 9002839868166017318962) (lf 3522847) (lf 3522847))) (node (node (lf 13745439023113) (lf 13422133272) (lf 13745439023113) (lf 13745439023113)) (node (lf 102816351084699) (lf 8855419045659984740416) (lf 102816351084699) (lf 102816351084699)) (node (lf 16175194343) (lf 111061681405988) (lf 16175194343) (lf 16175194343)) (node (lf 3490135) (lf 972886378143219782) (lf 3490135) (lf 3490135))) (node (node (lf 1319067) (lf 963856087935975452) (lf 1319067) (lf 1319067)) (node (lf 12027736546106338197510) (lf 891787499385962504) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 66528306077785) (lf 118756651892824) (lf 66528306077785) (lf 66528306077785)) (lf 109964250185744))) (node (node (node (lf 4764852231) (lf 1116999922857476160) (lf 4764852231) (lf 4764852231)) (node (lf 11142112669538808283150) (lf 1116998268757737516) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1777753) (lf 13557596255) (lf 1777753) (lf 1777753)) (node (lf 8658034753) (lf 945866983428735012) (lf 8658034753) (lf 8658034753))) (node (node (lf 1224996691971784712) (lf 963849490866208784) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 65424767508531) (lf 9298086854736732602422) (lf 65424767508531) (lf 65424767508531)) (node (lf 958565) (lf 6789167505832317108232) (lf 958565) (lf 958565)) (node (lf 3391789) (lf 945863686236028984) (lf 3391789) (lf 3391789))) (node (node (lf 6107144219) (lf 981884780365135896) (lf 6107144219) (lf 6107144219)) (node (lf 68723839311901) (lf 1080981571735781462) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852679219) (lf 1098969577939697702) (lf 7852679219) (lf 7852679219)) (lf 3342691)) (node (node (lf 10805813393) (lf 900822190524940316) (lf 10805813393) (lf 10805813393)) (node (lf 119310502109321) (lf 115458116935762) (lf 119310502109321) (lf 119310502109321)) (node (lf 1153058410315055288) (lf 9002758786880050085908) (lf 1153058410315055288) (lf 1153058410315055288)) (lf 138549404860440))) (node (node (node (lf 1188959098322862084) (lf 981897981551394894) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 1974447) (lf 119852807913516) (lf 1974447) (lf 1974447)) (node (lf 121510733439179) (lf 118760812568664) (lf 121510733439179) (lf 121510733439179)) (node (lf 3260675) (lf 7969822193439333613606) (lf 3260675) (lf 3260675))) (node (node (lf 10134659219) (lf 927851484065415184) (lf 10134659219) (lf 10134659219)) (node (lf 9076653869361651925142) (lf 9298023806540972556346) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66528037642343) (lf 846751503716155400) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 972885284268736572) (lf 3359035) (lf 3359035))) (node (node (lf 10478020867438799962132) (lf 113263120072728) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 532543) (lf 9150548944137946316878) (lf 532543) (lf 532543)) (node (lf 66528306159701) (lf 111063023583288) (lf 66528306159701) (lf 66528306159701)) (lf 3252619)) (node (node (lf 1315106069726666786) (lf 981894680399265820) (lf 1315106069726666786) (lf 1315106069726666786)) (node (lf 131405532684431) (lf 107764958658596) (lf 131405532684431) (lf 131405532684431)) (node (lf 16846250171) (lf 7748479269057321205780) (lf 16846250171) (lf 16846250171)) (lf 13423108140)))) (node (node (node (node (lf 1597573) (lf 927848737299611694) (lf 1597573) (lf 1597573)) (node (lf 1515687) (lf 95663149137964) (lf 1515687) (lf 1515687)) (node (lf 1089990970954113218) (lf 105014501376038) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 1153060609204125884) (lf 1098959680724336660) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 7453250302387237781643) (lf 1117024662070427760) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 133603213631667) (lf 927851486078681134) (lf 133603213631667) (lf 133603213631667)) (node (lf 17181671640) (lf 765688911594078216) (lf 17181671640) (lf 17181671640)) (node (lf 3490073) (lf 6936804527508742930474) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 819740897712504856) (lf 1237015) (lf 1237015)) (node (lf 1531963) (lf 1135017070146060352) (lf 1531963) (lf 1531963)) (node (lf 827437) (lf 945837295004172308) (lf 827437) (lf 827437)) (node (lf 3211601) (lf 115461875105874) (lf 3211601) (lf 3211601))) (node (node (lf 6936696433977169445004) (lf 1080983764853276696) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1614019) (lf 105015709261880) (lf 1614019) (lf 1614019)) (node (lf 16712130791) (lf 111063963107398) (lf 16712130791) (lf 16712130791)) (lf 89619861889040))) (node (node (node (lf 10000343173) (lf 981886984287633466) (lf 10000343173) (lf 10000343173)) (node (lf 1053944579064422562) (lf 102260219002924) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 119311441748119) (lf 1098983324385181746) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056439) (lf 909830489828196388) (lf 2056439) (lf 2056439))) (node (node (lf 9731956871) (lf 6862891436130552741904) (lf 9731956871) (lf 9731956871)) (node (lf 16443220133) (lf 7600923349557583544374) (lf 16443220133) (lf 16443220133)) (node (lf 1892547) (lf 909808497716264968) (lf 1892547) (lf 1892547)) (node (lf 3260709) (lf 1098986073164251186) (lf 3260709) (lf 3260709))) (node (node (lf 31337759285257) (lf 119852807585816) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029082) (lf 113263120121934) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16040943791) (lf 90169349570596) (lf 16040943791) (lf 16040943791)) (node (lf 3293529) (lf 1098993771356258386) (lf 3293529) (lf 3293529))) (node (node (lf 1269911) (lf 1134992876326191132) (lf 1269911) (lf 1269911)) (node (lf 113812943986823) (lf 1098983321566609416) (lf 113812943986823) (lf 113812943986823)) (node (lf 113643749955258445950943288) (lf 134149814780008) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 963859940119330832))) (node (node (node (lf 11208302727) (lf 13423370324) (lf 11208302727) (lf 11208302727)) (node (lf 11745452199) (lf 117661166649388) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 118760409915480) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105597) (lf 945846088681275428) (lf 2105597) (lf 2105597))) (node (node (lf 88520417976457) (lf 6862972500923845558288) (lf 88520417976457) (lf 88520417976457)) (node (lf 93696104730989123407855654) (lf 8043744286519220420662) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 16443547813) (lf 882803392626704392) (lf 16443547813) (lf 16443547813)) (node (lf 3408175) (lf 1098986073566904376) (lf 3408175) (lf 3408175))) (node (node (lf 10537361555) (lf 109963645501464) (lf 10537361555) (lf 10537361555)) (node (lf 11658900734477227884572) (lf 1117012567778066522) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 16577896691) (lf 107763549175850) (lf 16577896691) (lf 16577896691)) (lf 3309929)) (node (node (lf 1581217) (lf 9150422815860589019164) (lf 1581217) (lf 1581217)) (node (lf 118760746287240) (lf 134149814779999) (lf 118760746287240) (lf 118760746287240)) (node (lf 8389615723) (lf 7969759133148945661972) (lf 8389615723) (lf 8389615723)) (lf 85766403620892))) (node (node (node (lf 9731907719) (lf 131948912214051) (lf 9731907719) (lf 9731907719)) (node (lf 1974417) (lf 1080981565829988396) (lf 1974417) (lf 1974417)) (node (lf 121510733373595) (lf 134153975529567) (lf 121510733373595) (lf 121510733373595)) (node (lf 3350935) (lf 846767996390572070) (lf 3350935) (lf 3350935))) (node (node (lf 12013723795) (lf 1135017066924834832) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 9298086856935755857978) (lf 35737953558553) (lf 35737953558553)) (node (lf 1621361844068098150) (lf 972885280779075592) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3506491) (lf 945866985039347772) (lf 3506491) (lf 3506491))) (node (node (lf 1279055281468424212) (lf 131954818023448) (lf 1279055281468424212) (lf 1279055281468424212)) (node (lf 1581247) (lf 981902372551442516) (lf 1581247) (lf 1581247)) (node (lf 13724918087124272316500) (lf 101164465848376) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3449251)) (node (node (lf 1351813) (lf 8043708243428550230044) (lf 1351813) (lf 1351813)) (node (lf 130855776862350) (lf 120957285687332) (lf 130855776862350) (lf 130855776862350)) (node (lf 8389615733) (lf 945863683820109844) (lf 8389615733) (lf 8389615733)) (lf 113254932701228))))) (node (node (node (node (node (lf 155653) (lf 131952334995500) (lf 155653) (lf 155653)) (node (lf 10847144912193109418018) (lf 1134992876326518812) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 925713) (lf 860280998456541222) (lf 925713) (lf 925713)) (node (lf 139105067245789) (lf 909835986312675348) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 900799099506311300) (lf 138549404860500) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 63225878437907) (lf 1135026961187029036) (lf 63225878437907) (lf 63225878437907)) (node (lf 1126020867820175514) (lf 1098993765584724050) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3375377) (lf 1098986072358944806) (lf 3375377) (lf 3375377))) (node (node (lf 7748434236364146507923) (lf 981863889644453904) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405189058732695606) (lf 8855419042361449857082) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 16040943787) (lf 990907375869902856) (lf 16040943787) (lf 16040943787)) (node (lf 3440961) (lf 972880880585080892) (lf 3440961) (lf 3440961))) (node (node (lf 103914386186381) (lf 981897974504865816) (lf 103914386186381) (lf 103914386186381)) (node (lf 11806208975238779568160) (lf 1135039055815114836) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16712114405) (lf 972880883000999996) (lf 16712114405) (lf 16712114405)) (lf 3375485))) (node (node (node (lf 1204363) (lf 1116988376039227438) (lf 1204363) (lf 1204363)) (node (lf 101166211170440) (lf 109963377033260) (lf 101166211170440) (lf 101166211170440)) (node (lf 64327403610195) (lf 846770194809847850) (lf 64327403610195) (lf 64327403610195)) (node (lf 1007735) (lf 882798996459175972) (lf 1007735) (lf 1007735))) (node (node (lf 79174300680324) (lf 79167790186512) (lf 79174300680324) (lf 79174300680324)) (node (lf 12685041829) (lf 927837186387722286) (lf 12685041829) (lf 12685041829)) (node (lf 843877) (lf 891789701160681480) (lf 843877) (lf 843877)) (node (lf 3440925) (lf 882808892466626602) (lf 3440925) (lf 3440925))) (node (node (lf 5838921751) (lf 1080949679992307736) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665754) (lf 1080969471202066496) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7584211047) (lf 747687707492532260) (lf 7584211047) (lf 7584211047)) (node (lf 3277139) (lf 14765555816) (lf 3277139) (lf 3277139))) (node (node (lf 270351) (lf 783712100156801052) (lf 270351) (lf 270351)) (node (lf 125357748953282) (lf 860268901815189512) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577781975) (lf 14765605004) (lf 16577781975) (lf 16577781975)) (lf 783715955024183312))) (node (node (node (lf 13221666949) (lf 109964250579008) (lf 13221666949) (lf 13221666949)) (node (lf 3020251173) (lf 1135009369000722476) (lf 3020251173) (lf 3020251173)) (node (lf 118211661586583) (lf 107764756766780) (lf 118211661586583) (lf 118211661586583)) (node (lf 1958079) (lf 9002857874867945439268) (lf 1958079) (lf 1958079))) (node (node (lf 11745222791) (lf 8855139796094808195088) (lf 11745222791) (lf 11745222791)) (node (lf 1098981675520901268) (lf 109963377279030) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 1990851) (lf 6936714436824497684488) (lf 1990851) (lf 1990851)) (node (lf 3260711) (lf 1098976173398753330) (lf 3260711) (lf 3260711))) (node (node (lf 84626873552489231146975240) (lf 109962840096792) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 35738222026781) (lf 1135020369217814606) (lf 35738222026781) (lf 35738222026781)) (node (lf 1974385) (lf 107763280740390) (lf 1974385) (lf 1974385)) (node (lf 3490139) (lf 120960372768850) (lf 3490139) (lf 3490139))) (node (node (lf 855771900466610318) (lf 7084369465202851627036) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 7896134315035445444742) (lf 105014501670950) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 141303956283609) (lf 7969732111551181389844) (lf 141303956283609) (lf 141303956283609)) (lf 1134996725959720976))) (node (node (node (lf 13355901063) (lf 131954818441328) (lf 13355901063) (lf 13355901063)) (node (lf 16040452239) (lf 113255335444524) (lf 16040452239) (lf 16040452239)) (node (lf 16711885001) (lf 134153573490804) (lf 16711885001) (lf 16711885001)) (node (lf 2105585) (lf 6567806593440074252326) (lf 2105585) (lf 2105585))) (node (node (lf 1204243) (lf 7084387473004291375120) (lf 1204243) (lf 1204243)) (node (lf 101717107859607) (lf 9298239977124063477814) (lf 101717107859607) (lf 101717107859607)) (node (lf 6912794663) (lf 7969822176946659196936) (lf 6912794663) (lf 6912794663)) (node (lf 3227955) (lf 1098989372101787704) (lf 3227955) (lf 3227955))) (node (node (lf 14698111123) (lf 927847081589604376) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021021) (lf 963883575726997582) (lf 139100906021021) (lf 139100906021021)) (node (lf 16577880243) (lf 846774595876257842) (lf 16577880243) (lf 16577880243)) (lf 3260781)) (node (node (lf 417827) (lf 7896071240443822080028) (lf 417827) (lf 417827)) (node (lf 1053955576127045770) (lf 945837291984273428) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16980599027) (lf 882806691966943252) (lf 16980599027) (lf 16980599027)) (lf 1134996726765027356)))) (node (node (node (node (lf 286727) (lf 878301994572759086) (lf 286727) (lf 286727)) (node (lf 11745419399) (lf 9298122869240100470812) (lf 11745419399) (lf 11745419399)) (node (lf 102158438020456222141603906) (lf 860290894061338662) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 141304224522429) (lf 1098989369685868564) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 11476770955) (lf 1080981571400237142) (lf 11476770955) (lf 11476770955)) (node (lf 11289920815357025861650) (lf 819750795330633774) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 16980353181) (lf 14764802143) (lf 16980353181) (lf 16980353181)) (node (lf 3178773) (lf 972868785957175334) (lf 3178773) (lf 3178773))) (node (node (lf 46731190542357) (lf 8855401004873196158992) (lf 46731190542357) (lf 46731190542357)) (node (lf 12953526455) (lf 9298276008120105762874) (lf 12953526455) (lf 12953526455)) (node (lf 1126030764498567338) (lf 765693309909024788) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3547567) (lf 115462278512722) (lf 3547567) (lf 3547567))) (node (node (lf 121506840682645) (lf 131948912214040) (lf 121506840682645) (lf 121506840682645)) (node (lf 11806492703664705568800) (lf 9298140915524447191126) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 8121147507) (lf 108864805634118) (lf 8121147507) (lf 8121147507)) (lf 3539325))) (node (node (node (lf 1597587) (lf 927848737836482614) (lf 1597587) (lf 1597587)) (node (lf 58827831894059) (lf 981884780365135916) (lf 58827831894059) (lf 58827831894059)) (node (lf 1531287650886656082) (lf 111062083690538) (lf 1531287650886656082) (lf 1531287650886656082)) (node (lf 974943) (lf 9002812838871671652388) (lf 974943) (lf 974943))) (node (node (lf 1171471) (lf 927820693310210064) (lf 1171471) (lf 1171471)) (node (lf 16443138213) (lf 1135002771931168814) (lf 16443138213) (lf 16443138213)) (node (lf 1892581) (lf 120955675410440) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 945866983831388202) (lf 3408159) (lf 3408159))) (node (node (lf 14429642887) (lf 100059182366744) (lf 14429642887) (lf 14429642887)) (node (lf 138001394393267) (lf 8855401031261475225664) (lf 138001394393267) (lf 138001394393267)) (node (lf 7449960495) (lf 846766899294863396) (lf 7449960495) (lf 7449960495)) (node (lf 3359063) (lf 111063962812486) (lf 3359063) (lf 3359063))) (node (node (lf 778267) (lf 109961632120860) (lf 778267) (lf 778267)) (node (lf 125357547602052) (lf 860285394489851912) (lf 125357547602052) (lf 125357547602052)) (node (lf 2039929) (lf 115458117009490) (lf 2039929) (lf 2039929)) (lf 837759150552727568))) (node (node (node (lf 1006706695) (lf 963877535526600768) (lf 1006706695) (lf 1006706695)) (node (lf 1433647) (lf 963875879145439276) (lf 1433647) (lf 1433647)) (node (lf 1108004270019068054) (lf 108864806051910) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 8658067569) (lf 120959433736228) (lf 8658067569) (lf 8658067569))) (node (node (lf 1187857) (lf 864770297587662864) (lf 1187857) (lf 1187857)) (node (lf 1499191) (lf 1117002670965456950) (lf 1499191) (lf 1499191)) (node (lf 860261) (lf 7969732104954111623176) (lf 860261) (lf 860261)) (node (lf 3195179) (lf 846777891995222072) (lf 3195179) (lf 3195179))) (node (node (lf 1269787) (lf 109963377033240) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 136352864600148) (lf 68723570860061) (lf 68723570860061)) (node (lf 17181843694) (lf 972868788373094438) (lf 17181843694) (lf 17181843694)) (node (lf 3162467) (lf 1098999269853921368) (lf 3162467) (lf 3162467))) (node (node (lf 2214797329) (lf 9150404801462079504412) (lf 2214797329) (lf 2214797329)) (node (lf 119310502125765) (lf 108861047169094) (lf 119310502125765) (lf 119310502125765)) (node (lf 1153058410315284664) (lf 6936723450620822208532) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 95668450738200))) (node (node (node (lf 13745036271623) (lf 138551888470140) (lf 13745036271623) (lf 13745036271623)) (node (lf 8781505959233624260750) (lf 1117005965339246636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1558312547588464722) (lf 972886377539240006) (lf 1558312547588464722) (lf 1558312547588464722)) (node (lf 3187075) (lf 9002812839971183280166) (lf 3187075) (lf 3187075))) (node (node (lf 3422740499) (lf 8855301925681393827856) (lf 3422740499) (lf 3422740499)) (node (lf 135801968320663) (lf 7896071256936496496698) (lf 135801968320663) (lf 135801968320663)) (node (lf 16577781927) (lf 7748479262460251439112) (lf 16577781927) (lf 16577781927)) (node (lf 3424567) (lf 972878681561825336) (lf 3424567) (lf 3424567))) (node (node (lf 8043618171440365453450) (lf 1080969471201902616) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980091037) (lf 1135020364117213262) (lf 16980091037) (lf 16980091037)) (node (lf 9224480056519836713138) (lf 846777894411141176) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3277173)) (node (node (lf 1466531) (lf 927851484870721564) (lf 1466531) (lf 1466531)) (node (lf 131405532717255) (lf 1098959680724262932) (lf 131405532717255) (lf 131405532717255)) (node (lf 16846315739) (lf 9002839851673342902292) (lf 16846315739) (lf 16846315739)) (lf 102265520603180)))) (node (node (node (node (lf 1138821) (lf 109962841055278) (lf 1138821) (lf 1138821)) (node (lf 127005875364007) (lf 9298239962830412316700) (lf 127005875364007) (lf 127005875364007)) (node (lf 102158438020456222074355730) (lf 945860936248999974) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9445872513900345000124) (lf 990910675210141716) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 11476885643) (lf 1117012567442522202) (lf 11476885643) (lf 11476885643)) (node (lf 12550824083) (lf 900825490267832366) (lf 12550824083) (lf 12550824083)) (node (lf 778319) (lf 666609719791747080) (lf 778319) (lf 778319)) (node (lf 3326229) (lf 6789203553321033809962) (lf 3326229) (lf 3326229))) (node (node (lf 10537312403) (lf 9298239956233342550032) (lf 10537312403) (lf 10537312403)) (node (lf 16711688377) (lf 981894682815184960) (lf 16711688377) (lf 16711688377)) (node (lf 8389533741) (lf 107762072780820) (lf 8389533741) (lf 8389533741)) (node (lf 3260743) (lf 134153976184948) (lf 3260743) (lf 3260743))) (node (node (lf 121506572181645) (lf 1080981565829988376) (lf 121506572181645) (lf 121506572181645)) (node (lf 9445602264933595545760) (lf 9298276025712291807322) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7986798679) (lf 14765555852) (lf 7986798679) (lf 7986798679)) (lf 3473791))) (node (node (node (lf 2483101701) (lf 109964250529850) (lf 2483101701) (lf 2483101701)) (node (lf 129205167055019) (lf 864793387331960876) (lf 129205167055019) (lf 129205167055019)) (node (lf 103367511432038939215052822) (lf 891817741525762098) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2105591) (lf 828752498369429540) (lf 2105591) (lf 2105591))) (node (node (lf 3154239495) (lf 1116971880478343184) (lf 3154239495) (lf 3154239495)) (node (lf 12416491669) (lf 7896044233139708969014) (lf 12416491669) (lf 12416491669)) (node (lf 1876131) (lf 6272559592575707807752) (lf 1876131) (lf 1876131)) (node (lf 3178789) (lf 9002857882564526833714) (lf 3178789) (lf 3178789))) (node (node (lf 31337759301641) (lf 113254932512792) (lf 31337759301641) (lf 31337759301641)) (node (lf 138001260109995) (lf 9150666030031676768320) (lf 138001260109995) (lf 138001260109995)) (node (lf 16175194319) (lf 945846091097194532) (lf 16175194319) (lf 16175194319)) (node (lf 3539287) (lf 9002983994349209714758) (lf 3539287) (lf 3539287))) (node (node (lf 1319063) (lf 981870486713892892) (lf 1319063) (lf 1319063)) (node (lf 12027736550504384708614) (lf 945860934235734024) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 66528306077753) (lf 1098997065730392152) (lf 66528306077753) (lf 66528306077753)) (lf 927848735286345744))) (node (node (node (lf 4765048839) (lf 1135012670153392192) (lf 4765048839) (lf 4765048839)) (node (lf 11142328850567594852390) (lf 1135012667535654956) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 66526426882133) (lf 115461875818578) (lf 66526426882133) (lf 66526426882133)) (node (lf 8657969217) (lf 111061681111076) (lf 8657969217) (lf 8657969217))) (node (node (lf 79724190736521) (lf 1080943082922672144) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 1080963973643927606) (lf 31339772698647) (lf 31339772698647)) (node (lf 827429) (lf 6936741458422261956616) (lf 827429) (lf 827429)) (node (lf 3457325) (lf 972885284000301112) (lf 3457325) (lf 3457325))) (node (node (lf 3959644171) (lf 1080963973643681816) (lf 3959644171) (lf 3959644171)) (node (lf 68723570745373) (lf 1117010368754810966) (lf 68723570745373) (lf 68723570745373)) (node (lf 7986896947) (lf 801734201555959850) (lf 7986896947) (lf 7986896947)) (lf 3178857)) (node (node (lf 12953329821) (lf 7600896313666168111132) (lf 12953329821) (lf 12953329821)) (node (lf 118760746303684) (lf 118756651819096) (lf 118760746303684) (lf 118760746303684)) (node (lf 1153058410180837560) (lf 6789167512429386874900) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 138551552344088))) (node (node (node (lf 1188963496369373188) (lf 1080977173353726030) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 12953444497) (lf 131948912214060) (lf 12953444497) (lf 12953444497)) (node (lf 138003542139091) (lf 14765604959) (lf 138003542139091) (lf 138003542139091)) (node (lf 3285391) (lf 882808892198191142) (lf 3285391) (lf 3285391))) (node (node (lf 10403094675) (lf 109960827142160) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 981894682412531770) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 13282196226605860044900) (lf 9002857859474782650376) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3391803) (lf 120959433932860) (lf 3391803) (lf 3391803))) (node (node (lf 1279039888305635348) (lf 13422460952) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 516155) (lf 9298122896727891165262) (lf 516155) (lf 516155)) (node (lf 68727329415253) (lf 945857086213472312) (lf 68727329415253) (lf 68727329415253)) (lf 3375481)) (node (node (lf 10773348923200854310916) (lf 1080973872201596956) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 130855776895174) (lf 107763146154020) (lf 130855776895174) (lf 130855776895174)) (node (lf 16846119099) (lf 7969840197942238478356) (lf 16846119099) (lf 16846119099)) (lf 13423370284)))) (node (node (node (node (lf 1138823) (lf 95668451049518) (lf 1138823) (lf 1138823)) (node (lf 1368201) (lf 1080959575597105196) (lf 1368201) (lf 1368201)) (node (lf 981902380672499858) (lf 1098983323579875366) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1056891) (lf 6936723459416915230756) (lf 1056891) (lf 1056891))) (node (node (lf 86321394720907) (lf 1135039058432458864) (lf 86321394720907) (lf 86321394720907)) (node (lf 8929061901273685835922) (lf 109962840408110) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 14765719712) (lf 801717708613107720) (lf 14765719712) (lf 14765719712)) (node (lf 3522841) (lf 882806693443338282) (lf 3522841) (lf 3522841))) (node (node (lf 1677910035) (lf 864776894657298456) (lf 1677910035) (lf 1677910035)) (node (lf 33539064487979) (lf 7896134310629814681664) (lf 33539064487979) (lf 33539064487979)) (node (lf 1024045) (lf 972858892768444436) (lf 1024045) (lf 1024045)) (node (lf 3244369) (lf 1098993770953605202) (lf 3244369) (lf 3244369))) (node (node (lf 8117288054694580748428) (lf 1135026961187029016) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630403) (lf 105015977697340) (lf 1630403) (lf 1630403)) (node (lf 16712130775) (lf 120959567757382) (lf 16712130775) (lf 16712130775)) (lf 10939293740))) (node (node (node (lf 13221568645) (lf 1080971125435793466) (lf 13221568645) (lf 13221568645)) (node (lf 1053937981793255562) (lf 963872580610506796) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 135804250415303) (lf 107764958822456) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056431) (lf 7748479277853414228004) (lf 2056431) (lf 2056431))) (node (node (lf 11745239183) (lf 7084252365015470014480) (lf 11745239183) (lf 11745239183)) (node (lf 16443220117) (lf 864791189650931766) (lf 16443220117) (lf 16443220117)) (node (lf 1892515) (lf 7969660047360073564168) (lf 1892515) (lf 1892515)) (node (lf 3309861) (lf 9002902918560800620594) (lf 3309861) (lf 3309861))) (node (node (lf 48929945329673) (lf 131948911886360) (lf 48929945329673) (lf 48929945329673)) (node (lf 9224227824150619963546) (lf 963883583377424462) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16040911055) (lf 1098968478428069924) (lf 16040911055) (lf 16040911055)) (node (lf 3359067) (lf 118760812642392) (lf 3359067) (lf 3359067))) (node (node (lf 1269903) (lf 900815593455075356) (lf 1269903) (lf 1269903)) (node (lf 127008023060679) (lf 1098953083654496264) (lf 127008023060679) (lf 127008023060679)) (node (lf 113643749955258445950812216) (lf 6272631656766815633428) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 1080953530431176720))) (node (node (node (lf 13355786375) (lf 117661167542358) (lf 13355786375) (lf 13355786375)) (node (lf 11745452175) (lf 119860189937708) (lf 11745452175) (lf 11745452175)) (node (lf 1549304248486510676) (lf 14765555903) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 17249050817) (lf 972867686445547556) (lf 17249050817) (lf 17249050817))) (node (node (lf 9731940489) (lf 783705505637187600) (lf 9731940489) (lf 9731940489)) (node (lf 93696104730989123407855638) (lf 8855401025763917086774) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15369543845) (lf 9002812823478508863496) (lf 15369543845) (lf 15369543845)) (node (lf 3457327) (lf 7969885253729721565240) (lf 3457327) (lf 3457327))) (node (node (lf 10537361547) (lf 1080966172666970136) (lf 10537361547) (lf 10537361547)) (node (lf 12953559227) (lf 1135026966287581274) (lf 12953559227) (lf 12953559227)) (node (lf 16846332147) (lf 891806194103533610) (lf 16846332147) (lf 16846332147)) (lf 3342697)) (node (node (lf 1335331) (lf 9297996768450533867548) (lf 1335331) (lf 1335331)) (node (lf 129207314800843) (lf 860277698713649172) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389615707) (lf 990885386442326036) (lf 8389615707) (lf 8389615707)) (lf 783715955829489692))) (node (node (node (lf 13490004103) (lf 131952334995540) (lf 13490004103) (lf 13490004103)) (node (lf 16174817425) (lf 1117010363385823276) (lf 16174817425) (lf 16174817425)) (node (lf 138003407855819) (lf 972892974609006674) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178761) (lf 9002857875967457067046) (lf 3178761) (lf 3178761))) (node (node (lf 14161207443) (lf 927820693713305616) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023607) (lf 1080966172667183162) (lf 66524816023607) (lf 66524816023607)) (node (lf 1621361844068098148) (lf 107761267179528) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3277117) (lf 120959836586044) (lf 3277117) (lf 3277117))) (node (node (lf 1279055281669775380) (lf 136352864600088) (lf 1279055281669775380) (lf 1279055281669775380)) (node (lf 1564859) (lf 1080981565829988436) (lf 1564859) (lf 1564859)) (node (lf 13724936101522781798484) (lf 1098979473544347704) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3506553)) (node (node (lf 1876133) (lf 8855364982673246896156) (lf 1876133) (lf 1876133)) (node (lf 1071970524325265550) (lf 105014367158308) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8389615677) (lf 972885281584381972) (lf 8389615677) (lf 8389615677)) (lf 10939433004))))) (node (node (node (node (node (lf 286725) (lf 136350381572140) (lf 286725) (lf 286725)) (node (lf 10847144907794593103878) (lf 8043744272225569259548) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 184725470298128) (lf 765703202493775910) (lf 184725470298128) (lf 184725470298128)) (node (lf 139105067049149) (lf 9002902902068126203924) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 2885902347) (lf 138551552344148) (lf 2885902347) (lf 2885902347)) (node (lf 11289668611578869858322) (lf 1117024657037197356) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1126020317460381850) (lf 120960775348312) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3408145) (lf 7969885243834116915238) (lf 3408145) (lf 3408145))) (node (node (lf 1220629) (lf 1080943082922999824) (lf 1220629) (lf 1220629)) (node (lf 12953526455) (lf 9150566947541339553850) (lf 12953526455) (lf 12953526455)) (node (lf 16846250187) (lf 120955406712840) (lf 16846250187) (lf 16846250187)) (node (lf 3473729) (lf 9002983988851651575868) (lf 3473729) (lf 3473729))) (node (node (lf 121506572230797) (lf 1080977167783411736) (lf 121506572230797) (lf 121506572230797)) (node (lf 11806492703664705601592) (lf 1135043453861691476) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16980549861) (lf 120958896668732) (lf 16980549861) (lf 16980549861)) (lf 3391869))) (node (node (node (lf 1335435) (lf 1135002774548742190) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 927841584031383596) (lf 1400875) (lf 1400875)) (node (lf 48933972369429) (lf 107764958707754) (lf 48933972369429) (lf 48933972369429)) (node (lf 1007727) (lf 909820594223398948) (lf 1007727) (lf 1007727))) (node (node (lf 85771571798154) (lf 819734300642705424) (lf 85771571798154) (lf 85771571798154)) (node (lf 12685041813) (lf 963865983540953134) (lf 12685041813) (lf 12685041813)) (node (lf 876647) (lf 111060070760456) (lf 876647) (lf 876647)) (node (lf 3490077) (lf 909830490230849578) (lf 3490077) (lf 3490077))) (node (node (lf 12282159251) (lf 1116978477548142616) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 1116998268757901376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7584211023) (lf 765702106002047012) (lf 7584211023) (lf 7584211023)) (node (lf 3293523) (lf 134155184144500) (lf 3293523) (lf 3293523))) (node (node (lf 778273) (lf 819740897712635932) (lf 778273) (lf 778273)) (node (lf 109964384813188) (lf 860277697908342792) (lf 109964384813188) (lf 109964384813188)) (node (lf 16577781943) (lf 13557137512) (lf 16577781943) (lf 16577781943)) (lf 878297594512916496))) (node (node (node (lf 13221798021) (lf 927848738507571264) (lf 13221798021) (lf 13221798021)) (node (lf 4094009387) (lf 109964048203820) (lf 4094009387) (lf 4094009387)) (node (lf 135804116066455) (lf 111063291650108) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058960071049406) (lf 111063829086244) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 13892706439) (lf 9297861653864642740240) (lf 13892706439) (lf 13892706439)) (node (lf 1098979476094877844) (lf 963880283634581558) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 1990819) (lf 882795696045195272) (lf 1990819) (lf 1990819)) (node (lf 3309863) (lf 882808893406150712) (lf 3309863) (lf 3309863))) (node (node (lf 84628054144109948558278664) (lf 95663149137944) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 68723839311931) (lf 117661166649428) (lf 68723839311931) (lf 68723839311931)) (node (lf 925807) (lf 891803995080278054) (lf 925807) (lf 925807)) (node (lf 3539291) (lf 1098999269451268178) (lf 3539291) (lf 3539291))) (node (node (lf 2214830105) (lf 900819991501651996) (lf 2214830105) (lf 2214830105)) (node (lf 8486430125394151096454) (lf 103363489030204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136905641107641) (lf 990882087907393556) (lf 136905641107641) (lf 136905641107641)) (lf 1134986279256612880))) (node (node (node (lf 13356032135) (lf 131954818023491) (lf 13356032135) (lf 13356032135)) (node (lf 96218744414351) (lf 963883575726948396) (lf 96218744414351) (lf 96218744414351)) (node (lf 136354006221000) (lf 134153572876383) (lf 136354006221000) (lf 136354006221000)) (node (lf 17248952513) (lf 6789167522324991524902) (lf 17248952513) (lf 17248952513))) (node (node (lf 1812111379) (lf 9297996761853464100880) (lf 1812111379) (lf 1812111379)) (node (lf 100617327796375) (lf 9298276005921082507318) (lf 100617327796375) (lf 100617327796375)) (node (lf 16040911047) (lf 828737105206640648) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 7969939296925250109496) (lf 3277107) (lf 3277107))) (node (node (lf 12550627467) (lf 105558753935384) (lf 12550627467) (lf 12550627467)) (node (lf 12953559197) (lf 981897974504915022) (lf 12953559197) (lf 12953559197)) (node (lf 16846315731) (lf 972875385442861106) (lf 16846315731) (lf 16846315731)) (lf 3285391)) (node (node (lf 1351843) (lf 8855301932278463594524) (lf 1351843) (lf 1351843)) (node (lf 1053962173196812426) (lf 972858889748545556) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980599019) (lf 909828289731166228) (lf 16980599019) (lf 16980599019)) (lf 1135014318951071772)))) (node (node (node (node (lf 155659) (lf 837765199141748782) (lf 155659) (lf 155659)) (node (lf 15503581351) (lf 8855419025868775440412) (lf 15503581351) (lf 15503581351)) (node (lf 102157552558725185994768402) (lf 107764958674982) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 139104664395965) (lf 990907376675209236) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 13624254603) (lf 1117010368419266646) (lf 13624254603) (lf 13624254603)) (node (lf 12550856883) (lf 7896026214343152943150) (lf 12550856883) (lf 12550856883)) (node (lf 138553297944732) (lf 134155183489119) (lf 138553297944732) (lf 138553297944732)) (node (lf 3195157) (lf 9002983976757023670310) (lf 3195157) (lf 3195157))) (node (node (lf 10182728842672787832836) (lf 9298122862643030704144) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136902151184567) (lf 927851487286640704) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389484589) (lf 801722106928054292) (lf 8389484589) (lf 8389484589)) (node (lf 3162439) (lf 118760813396056) (lf 3162439) (lf 3162439))) (node (node (lf 103914654638221) (lf 136347495596056) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953559225) (lf 9150666042126304673878) (lf 12953559225) (lf 12953559225)) (node (lf 8121147495) (lf 13557596300) (lf 8121147495) (lf 8121147495)) (lf 3359103))) (node (node (node (lf 7158066364012550996100) (lf 1135007172595253302) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267570048622626) (lf 1080963973643681836) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1761367) (lf 1098983323848310826) (lf 1761367) (lf 1761367)) (node (lf 909407) (lf 6936804524210208047140) (lf 909407) (lf 909407))) (node (node (lf 3154255887) (lf 79170474541072) (lf 3154255887) (lf 3154255887)) (node (lf 16443138197) (lf 9150666020136072118318) (lf 16443138197) (lf 16443138197)) (node (lf 1925349) (lf 76974941601800) (lf 1925349) (lf 1925349)) (node (lf 3473695) (lf 6936804531906789441586) (lf 3473695) (lf 3473695))) (node (node (lf 14429905047) (lf 102258474057752) (lf 14429905047) (lf 14429905047)) (node (lf 103916399583387) (lf 9150548936441364922432) (lf 103916399583387) (lf 103916399583387)) (node (lf 7449731119) (lf 107763146522660) (lf 7449731119) (lf 7449731119)) (node (lf 3408215) (lf 1098989373041311814) (lf 3408215) (lf 3408215))) (node (node (lf 778263) (lf 927827290380140572) (lf 778263) (lf 778263)) (node (lf 1630279) (lf 107764958429192) (lf 1630279) (lf 1630279)) (node (lf 66528440393833) (lf 1098993767195508818) (lf 66528440393833) (lf 66528440393833)) (lf 864780748316999696))) (node (node (node (lf 2617319431) (lf 981891934036115520) (lf 2617319431) (lf 2617319431)) (node (lf 25841409253391) (lf 981890277923356716) (lf 25841409253391) (lf 25841409253391)) (node (lf 1108004270018969750) (lf 108864805265478) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8658067521) (lf 107763146227748) (lf 8658067521) (lf 8658067521))) (node (node (lf 1140973577) (lf 109960826814480) (lf 1140973577) (lf 1140973577)) (node (lf 31339772796967) (lf 1135017069474971702) (lf 31339772796967) (lf 31339772796967)) (node (lf 7852597349) (lf 738665112659066888) (lf 7852597349) (lf 7852597349)) (node (lf 3244331) (lf 9002857885863061717048) (lf 3244331) (lf 3244331))) (node (node (lf 1946378251) (lf 927841584031383576) (lf 1946378251) (lf 1946378251)) (node (lf 35738221912093) (lf 138551887888468) (lf 35738221912093) (lf 35738221912093)) (node (lf 1990771) (lf 120957420273702) (lf 1990771) (lf 1990771)) (node (lf 3195235) (lf 134155183489128) (lf 3195235) (lf 3195235))) (node (node (lf 4362346521) (lf 9297978754052024352796) (lf 4362346521) (lf 4362346521)) (node (lf 110514274869385) (lf 13557555340) (lf 110514274869385) (lf 110514274869385)) (node (lf 9445854497302812229816) (lf 882796796362145812) (lf 9445854497302812229816) (lf 9445854497302812229816)) (lf 107215269134360))) (node (node (node (lf 13745036271621) (lf 113262784577614) (lf 13745036271621) (lf 13745036271621)) (node (lf 1581231) (lf 1135020364117164076) (lf 1581231) (lf 1581231)) (node (lf 12765696389844703002650) (lf 1098987173548294214) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 3195139) (lf 6936804525309719674918) (lf 3195139) (lf 3195139))) (node (node (lf 3422773267) (lf 9150449830861283524624) (lf 3422773267) (lf 3422773267)) (node (lf 7010591510958326464662) (lf 8855301948771138011194) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15503777959) (lf 7969840191345168711688) (lf 15503777959) (lf 15503777959)) (node (lf 3506487) (lf 9002983986652628320312) (lf 3506487) (lf 3506487))) (node (node (lf 1286173) (lf 1116998268757737496) (lf 1286173) (lf 1286173)) (node (lf 1135012671898730652) (lf 8043744299713359953998) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 2007157) (lf 107764488699960) (lf 2007157) (lf 2007157)) (lf 3309941)) (node (node (lf 1351717) (lf 109961632448540) (lf 1351717) (lf 1351717)) (node (lf 113813078204559) (lf 860278799299035172) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846315707) (lf 882808890990231572) (lf 16846315707) (lf 16846315707)) (lf 105564055535660)))) (node (node (node (node (lf 1204357) (lf 109964250431534) (lf 1204357) (lf 1204357)) (node (lf 8486322024707295297670) (lf 9298275991627431346204) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361377491) (lf 972882534013272102) (lf 133605361377491) (lf 133605361377491)) (node (lf 1153060609606779068) (lf 972858890352525332) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 13624369291) (lf 1135026963804553306) (lf 13624369291) (lf 13624369291)) (node (lf 16308986035) (lf 864786791604420654) (lf 16308986035) (lf 16308986035)) (node (lf 17248788697) (lf 738667313829806088) (lf 17248788697) (lf 17248788697)) (node (lf 3375385) (lf 6936777505910978658346) (lf 3375385) (lf 3375385))) (node (node (lf 10537312389) (lf 9298275985030361579536) (lf 10537312389) (lf 10537312389)) (node (lf 2039993) (lf 1080973874617516096) (lf 2039993) (lf 2039993)) (node (lf 925741) (lf 891794099475628052) (lf 925741) (lf 925741)) (node (lf 3293511) (lf 972892981387001938) (lf 3293511) (lf 3293511))) (node (node (lf 121508719730837) (lf 1117010363385823256) (lf 121508719730837) (lf 121508719730837)) (node (lf 581699) (lf 9298276037806919712880) (lf 581699) (lf 581699)) (node (lf 7986667575) (lf 13154484328) (lf 7986667575) (lf 7986667575)) (lf 3506559))) (node (node (node (lf 2483200005) (lf 927848738104918074) (lf 2483200005) (lf 2483200005)) (node (lf 129204361715851) (lf 109963645501484) (lf 129204361715851) (lf 129204361715851)) (node (lf 119311441748167) (lf 945860937054306354) (lf 119311441748167) (lf 119311441748167)) (node (lf 2105583) (lf 9002839860469435924516) (lf 2105583) (lf 2105583))) (node (node (lf 5301985295) (lf 1134986279256260624) (lf 5301985295) (lf 5301985295)) (node (lf 16443187349) (lf 9150422830154240180278) (lf 16443187349) (lf 16443187349)) (node (lf 1925351) (lf 6936642379230459625480) (lf 1925351) (lf 1925351)) (node (lf 3195173) (lf 120959433850930) (lf 3195173) (lf 3195173))) (node (node (lf 18143619751945) (lf 5637505048) (lf 18143619751945) (lf 18143619751945)) (node (lf 7010609527555859234970) (lf 9298239982621621616704) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16175194287) (lf 972867688861466660) (lf 16175194287) (lf 16175194287)) (node (lf 3178841) (lf 1098987168515031110) (lf 3178841) (lf 3178841))) (node (node (lf 1319055) (lf 1080949679992438812) (lf 1319055) (lf 1319055)) (node (lf 118211393167559) (lf 972852292678778888) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528305946681) (lf 14765097064) (lf 66528305946681) (lf 66528305946681)) (lf 89619862028304))) (node (node (node (lf 9597689991) (lf 1135014321366990912) (lf 9597689991) (lf 9597689991)) (node (lf 11142328850567594852366) (lf 113263120072748) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106603545) (lf 115461875032146) (lf 48934106603545) (lf 48934106603545)) (node (lf 17249050873) (lf 1098989370759610404) (lf 17249050873) (lf 17249050873))) (node (node (lf 9731956877) (lf 1116971880478507024) (lf 9731956877) (lf 9731956877)) (node (lf 30239992635415) (lf 1116992771199762486) (lf 30239992635415) (lf 30239992635415)) (node (lf 7852564517) (lf 882798994580127752) (lf 7852564517) (lf 7852564517)) (node (lf 3506477) (lf 120959433900088) (lf 3506477) (lf 3506477))) (node (node (lf 6107389979) (lf 1135007169977434136) (lf 6107389979) (lf 6107389979)) (node (lf 11658630518499585654812) (lf 1135024767264325718) (lf 11658630518499585654812) (lf 11658630518499585654812)) (node (lf 8255332403) (lf 828755799320231978) (lf 8255332403) (lf 8255332403)) (lf 3211625)) (node (node (lf 1319069) (lf 7896044218846057807900) (lf 1319069) (lf 1319069)) (node (lf 110514207752328) (lf 14765097055) (lf 110514207752328) (lf 110514207752328)) (node (lf 2056315) (lf 6936741465019331723284) (lf 2056315) (lf 2056315)) (lf 85764860043292))) (node (node (node (lf 1188963496839159814) (lf 1117005970372755534) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 1581201) (lf 136347495596076) (lf 1581201) (lf 1581201)) (node (lf 121510733439131) (lf 13557555304) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293443) (lf 7305757421183091310630) (lf 3293443) (lf 3293443))) (node (node (lf 12013707411) (lf 981894679593959440) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 1080973874214862906) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1621357445551800420) (lf 111063828856840) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3440955) (lf 107764756840508) (lf 3440955) (lf 3440955))) (node (node (lf 10478020867438799962132) (lf 117661166649368) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 516151) (lf 9150666037728258162766) (lf 516151) (lf 516151)) (node (lf 68727597867093) (lf 972878683977744440) (lf 68727597867093) (lf 68727597867093)) (lf 3408249)) (node (node (lf 1315106069256880132) (lf 1135017067730141212) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 113813011087502) (lf 891817740586237988) (lf 113813011087502) (lf 113813011087502)) (node (lf 9298289549712696230074) (lf 990895282047123476) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 113254932512803)))) (node (node (node (node (lf 1204359) (lf 963865988708352046) (lf 1204359) (lf 1204359)) (node (lf 1515685) (lf 1135002771930857516) (lf 1515685) (lf 1515685)) (node (lf 1089988771729391762) (lf 860285396771553322) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1056887) (lf 882796797435887652) (lf 1056887) (lf 1056887))) (node (node (lf 86321394720901) (lf 1135039060579942512) (lf 86321394720901) (lf 86321394720901)) (node (lf 12685090995) (lf 1080973873409556526) (lf 12685090995) (lf 12685090995)) (node (lf 140752254075040) (lf 828739306377379848) (lf 140752254075040) (lf 140752254075040)) (node (lf 3277083) (lf 7969822195638356869162) (lf 3277083) (lf 3277083))) (node (node (lf 1677910023) (lf 109961631989784) (lf 1677910023) (lf 1677910023)) (node (lf 32439015923739) (lf 8855365002464456196160) (lf 32439015923739) (lf 32439015923739)) (node (lf 13429788193594113032236) (lf 120956212314132) (lf 13429788193594113032236) (lf 13429788193594113032236)) (node (lf 3293521) (lf 120960776175704) (lf 3293521) (lf 3293521))) (node (node (lf 8117414157133615939732) (lf 1117024657037197336) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1663171) (lf 13154902111) (lf 1663171) (lf 1663171)) (node (lf 16712130743) (lf 108861047242822) (lf 16712130743) (lf 16712130743)) (lf 89619861536784))) (node (node (node (lf 10000375941) (lf 1116994973108994106) (lf 10000375941) (lf 10000375941)) (node (lf 1053944578863022218) (lf 981886979388424236) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 119311441649815) (lf 972882535221231672) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056383) (lf 7969840206738331500580) (lf 2056383) (lf 2056383))) (node (node (lf 13892722831) (lf 900805697044971536) (lf 13892722831) (lf 13892722831)) (node (lf 16443023509) (lf 8043645207327418089526) (lf 16443023509) (lf 16443023509)) (node (lf 1990891) (lf 9002677715489687502856) (lf 1990891) (lf 1990891)) (node (lf 3326245) (lf 111062620635186) (lf 3326245) (lf 3326245))) (node (node (lf 48932092846101) (lf 136347495268376) (lf 48932092846101) (lf 48932092846101)) (node (lf 9224227823600260169882) (lf 981897981886939214) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16040911023) (lf 765703205513674790) (lf 16040911023) (lf 16040911023)) (node (lf 3391835) (lf 14765604968) (lf 3391835) (lf 3391835))) (node (node (lf 1564827) (lf 7600842270470639566876) (lf 1564827) (lf 1564827)) (node (lf 118210990497927) (lf 105013293711380) (lf 118210990497927) (lf 118210990497927)) (node (lf 113643749955258445145505848) (lf 6789140490831622602772) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 1080971122617221136))) (node (node (node (lf 11208351879) (lf 119860190535770) (lf 11208351879) (lf 11208351879)) (node (lf 16040452267) (lf 131954818023468) (lf 16040452267) (lf 16040452267)) (node (lf 1549287205854937112) (lf 14765555807) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 17249018097) (lf 9002983975657512042532) (lf 17249018097) (lf 17249018097))) (node (node (lf 10805715085) (lf 7084369458605781860368) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407757334) (lf 8855419040162426601526) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134155788124324) (lf 6936804508817045258248) (lf 134155788124324) (lf 134155788124324)) (node (lf 3506479) (lf 891813888269008952) (lf 3506479) (lf 3506479))) (node (node (lf 12550643867) (lf 1116994970222805016) (lf 12550643867) (lf 12550643867)) (node (lf 106115557187741) (lf 1117024662405972080) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443662547) (lf 972870987396349994) (lf 16443662547) (lf 16443662547)) (lf 3178861)) (node (node (lf 303139) (lf 900825489059872796) (lf 303139) (lf 303139)) (node (lf 120410416439435) (lf 860278798225293332) (lf 120410416439435) (lf 120410416439435)) (node (lf 8389615675) (lf 9002776801278559600660) (lf 8389615675) (lf 8389615675)) (lf 837759151358033948))) (node (node (node (lf 9731907717) (lf 131948912214083) (lf 9731907717) (lf 9731907717)) (node (lf 131954281660560) (lf 1135024762163740716) (lf 131954281660560) (lf 131954281660560)) (node (lf 1126020867820241098) (lf 120960372695122) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211529) (lf 945863685028069414) (lf 3211529) (lf 3211529))) (node (node (lf 12013756563) (lf 7896134284241535614992) (lf 12013756563) (lf 12013756563)) (node (lf 66524279136281) (lf 1135009369000935482) (lf 66524279136281) (lf 66524279136281)) (node (lf 1925227) (lf 1098986070345678856) (lf 1925227) (lf 1925227)) (node (lf 3350935) (lf 111063291723836) (lf 3350935) (lf 3350935))) (node (node (lf 86322065875085) (lf 138551887888408) (lf 86322065875085) (lf 86322065875085)) (node (lf 1564855) (lf 1135024762163740756) (lf 1564855) (lf 1564855)) (node (lf 16712114419) (lf 107764757135420) (lf 16712114419) (lf 16712114419)) (lf 3539321)) (node (node (lf 15369281669) (lf 9150512887853136592924) (lf 15369281669) (lf 15369281669)) (node (lf 925775) (lf 90166933577764) (lf 925775) (lf 925775)) (node (lf 8658067517) (lf 120959433605140) (lf 8658067517) (lf 8658067517)) (lf 13086916652))))))
set_option maxRecDepth 524288 in
private def p28307 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3b9a758c3751d613bbe1cf8eee8cff0e5c33f4fa780863e9a1d4c39b07513e461be8f9084db0e04136423983d608e211ec1eb047908ee0f5823aa01b0e7c7a943a587360e921f4c39f07d10f8e1cf83e287c30e7c1f042f186fe0bc217ac37f05e90bde1bf82f688370e8420d433f86fa0cfa19cc37d06710cde1be8336842f07a410b423f83d608fa7b1c0911ec53d9e0f58f6688470e84211441d874210721e4c39d07910bbe1bf82ee85e70dfc179429d83da0a72120c1eb04810f2e1ce83ca878f0e741e343c3873a0f0a1e2c39d07890f961cf83e487cf0e7c1f34421874210821cac37b07293d7e1cf8f5ea00f0e748034fdf83d63f7a7d4c37f1f51402e0228f748d331dec34c46ad8d5a06c2740ce811d091cce3a587328ddb1dec3764e7f9cfe3a123b7c6930edd402627685cca00f019c27783caa00b07b42f585e505393c5e06280c1005d37ee78b8425085637ea78bcf17085237f220fc3a1083d3a06740842b1b9d39fe73f84291b9d400e0e5834502a205da78cc4291e3140062148f1a8d531c343544fff82ae178c205846e9ffb17ac19c4ffb846a0ce21d5c03d07553fe6299853109911de63bd87789fef2c94596840b16653c767018f23084e3c727fac6350c76184220fc56b083d290e52189e913b60d0c4dc441f8206107a4b7c96f12be0d0c49f4fed873e142c2644a439fda294c1a28a429fe700fc7cb433b86fa0cea1d6c04707593fc607c84209fdf0a74017823302ce0cf2274c4ed09d2191a145c1e505153fb61a4834f15e12a0e53e840b15053fae1d080f9083d3fa62f5833a9bd319646f4465d8cba0e527f3c3a1083d3f9603a875b8eb61a063a486809fc702bc12c433d86fa0cf27f0c37d0bd60cf27efc50b013208fa7eec53f0a7613227edc66509453f667ec8143027a34427eccd77027634726eaccd31baa04f474f4fd78c7618cc2e94fd58c9a180a349c7490d251a5637f86948bef12dc25c85f69fa702fc1fc4fd186f619a40ed83949f9f19a42504fcd8a520de405782569f97193c1c441f989a600d40fc4fc58cd23f127e4c143027a37927e3c13d08560442370c7810dc13f160ed84a29f8702fc0714fc189a639427dfc10308450b761bb82dc9f7b0e7403080c907953eee04783e29f6b05840ae83e29f673db4017815b03893e7e38086d98f221b627c4c1b90386038a351c7890d4502ae2f385e50991029e053801501553bbe04783e49dd703247c44ee7811e0f9a76ec03f1f1a00ba758c5e302ae0c926f4c5310c8d1d5e1be85f50c8d07de26881f68cff139402a83b48ce307d4336c0730bab1adc1d3c7830cfd07e60ef824903f1035677680d519ca19b41d38ee08ba3175431a85d08cdb00d433643a7874e12cc257867107323b9c1f384731dd519ee32c86108ce3132c76a84dd1c6635dc02186c10d7e19ec3948549096612bc1d383e708d23e7c77784cb096a1adc338875709ee12a427084e31dba39cc033802f01ca3bac2398ee7082610a46f48c3f832a02a2392c0cd01491b060ef81f68ceb1cb43c886968cdb3eec71940d59dc203541d3c08f1aed03567cf8eef096612bc1108e331daa03546f48037043a39cc7da86bb0cea3b8439283e681ab3ecc25a84b31f3e3bbc1108e331daa00f401780e503be132c25780f71d62154c06a86b50cda1b84146831b187e3a7c12083a704b639ca1d3c4af1f3e3bbc7d982211c6612d42598ed5007a00bc07b8eb101ca077c2a984cb01aa1ad433686e1051a0c6c61f8e9f0482093436084e3040e015476e83cf074d30fe1108e3303be3e7c7778fb3096a12cc76a803d005e03dc75885530996035435a866d01f23b9c3a683990a0212ac271821d1ce503560ef8c3f1aee07cc12480d51d953ec601c8fb081ab036c0c98f8d01aa02827ddc4dd1da93ee619781c48ec71dcc3b140db831e036c0504fb7831e06140e24fb583c2132c26e81f71c653ece0098d771f6303740524faf8c0215f27d6c4e11f57152427b4f9f89b23b52392c72508523bac2398ee68e4b1c947cf8eea9f5316a409782f29f4f131425883ac9f4b10a407581129f47135c0fc4fa18b5204bc2264f9f88d211cc77383990aa203ac2094f9d8d761a463b386908753010c1d44f9b8d361d2c3be4f998bd2120a7cbc08d01413e561cf850b01320f927c9c2bb054a378a7c8c5f30671129e25384f69f1f023412d823c9f1b03d407981c49f17138c00384f91eff3dfc3604f898a820fe27c3c54107f938ae1238e2a9c4f389c1238e3a8c370e6c1d346198c3218cc30d4f8580ca00ba364c67b0d911b1e36387178e921c5a7c1c39b07591c3e336870e800f001c00084e3040d3e063878f7f8f021d527bac39b1ee91b2e3c086ca9efb19d43924f7b89c20eca7bcc6710ead1b9e33a86e68e2319c43884f7787360eaa361c7830d853dd626c83ac9ee719442de4f6f9ede34ea372c7810d811b3e37287730d9d3dc627184f89edf13746cb46898ed21a227b6c129025a00ba7b5c12b024e00ba7b4c16109050e2e1b9838a9ecf024412e82409ecb01ec03f802e9ec707a413382389ec306d40dd81a09ebf05740b083e69ebb060c0c681c49eb706dc0de81a083eb077c0fa4f598c7218cc0af833a9eaf15247664f5580be018c0e24f5380860eb27a8cf511ea600d46844f53992a3d460198037192d) (q (ReplayFast.packedGroup 6 0xbfc4b84ba98a0243b460246cf8ec6147a001c003000a08c4367828c92df2cd417f8ac092930df41bd8a3521e243424a1cbc521e2301410f8c0b06fa18e41bf864306f6306c4a18bdf057e0aac15c8c1d0b9a302460685b5063a2adc57882fb12dd250e5e290f1180a087c605837d06fe0dec4a18949055a0aec6048c0d063a08845d4813b129624bc17e835112de160c4b0494998362f148788c05043e302c1be86390c860e0460e85cd0b6a08845d4813b129224fc114895e928708845e290f1180a087c605837d07020dec5d4813b12b2250c1148930a1e30df41c090e89463294c17d8a30a1df04443b7857aa1db0df41c084ff0482026460950eb87f20f2a874c08d04713e760888f9d03ed439e27080510769439626c83aaa1c700dc08890e19f3a1b0286fc6390c8617342e990d9044943761c0837b04fd436e2ac80f10821436626c90d787a60eaa86ac1f50af6434e3b686baa1a30c7460250cf8abe3fc2858c459216143361ba85df0e99432e3758700a19300dc6ec504b8ad2412a863c1c902f143160ec8fdaa18706ec24350c180ea17543604f85838a03f47c250bf875e0f5a85ec0b9017600ba7e3cfc7071942ee0a78178a17305442ef83249f9f076c7e750b783ae127a85ac1d9094542ce2cb812505bd40fe1aa8229207d42c60918591086542be37686f6a15b1bd43a850ab850215bc16450a99ed600bc14882f29dbb02340f58edca14f0bfc090859305bd42960978450820316442de40fd820203f40e250a38a2e144c54550a18a2e268284fc15f06c2066a84ec37d02be071284dc48b094142660af833ca12f23e45af840316854256105826ca0df08f429c906ea127150406483fa9fab04947ea5025868608a48125091864e41441c5508f864e414637a870286cb0d94828508d8e020e32845c039014142260278208a10f142411f5027a04e05f283dd07b02ed421601d8084a107049c177508187420e7c240507f82be067a7eac59705b91e163c28fd4a0fb1e340bc507b8d4e1bea83cc78d0c0541de0eb903ca06340c41c6507580761e640175073807a186a838c6990e0a0e32837c50b07f141b627583c8a0d709c411e506982c2122c0d0506782d60cea832c4610835418e31e854c82eb04340ba5061843e0e5282fc38b20bb05e482dc6a70e1115962b285aa9f67056c0ae8f64823f027c7d9411d823e047414586e70ce541660ad815d005d415e090814aa0ab05840d050538abe3faa828c15f1fc1413e31a863b0c2d41362d08646a097159432350498a5e095a823c4f9208b3de435b50438bd2122430b504182a20d140bc501d86a6407281fc1510bbe0c9a81ec665094140ee3b38702a07308a4193501b8cb6406a81bc0430c3540d62f18470a0670e24818cf8f029540be7b582f4a05b17d4243502b821a0522814c03f0145409e352869902911e36354878ca04b055c2f1832685330a6417746ef8d4e1bba811c23d067d408629b854ca03f048c0a5501d8c9e0e2a80dc1d7091a128280cc1610909405e27783c8a02b06f4071501382a61774238501183b212827ffc10d02ed3fee1db83fb0c82113a7f7c1cb1fc719541c54fcb8452095a7e3c68b0e113e8e04780a89f2718741c54f8f8d361c227bdc19909413c7629782589bf717742374de9824605223ccc05700b207123cbc1b10e9d1e5629a854c8f270edc227479183da3fba338c0350ce11e3e6fd8f1c8f1300cc7e347878392034a3c1c4911ffd1e061c08ffa8ef7179c6f4477386f23f8a3b4c3731f951d2e1cb8f7a8e9300dc7d141f783be07da06dc03901b51d1615c8f928e1b07ac7c7428783ca0a1a0f8c1df03e10e361b9838c84af0de412b422f83c608ba118c1e304610ec61cb83b0876b0e5c1da42df86ee0b7a104c1e1041108160f08204840f0784103425986f20962129c37904a50b6e1bb82da85b30ddc16c432386ea0c8a12ac37904a907ce0ef81f2851b0794146428983ca0a221c4c37307110e1e1b98386870b0dcc1c24411873210421d9c397076510361cc840c882b0e6420a440f8732103a238c49108e111b6248846c8d3f1c3434f470b8e1a1c2a34ec70d0d3906c63a581b08d4f1d2c35346ff8e961d12345c74b0d151a6e3a5869a80231bfc00846bf8dfe1afa341c6ff0d051ba637f86e88cef1d2433b473b8e921cea38fc7490e3d1c9e3a487268dbb1da436e46d58ed21b52398c77b0e611d9e3c487868e7f1e2439f46f58f121bd2369c7890da51d363c8874c8cf31e4433c473d8f221cf2396c7910e591bce3c886f28dd71e4437541598ece05623b6c7670ed91ce63b387388dfb1d9c37e46f18ece1bc238ec7730e391c6e3c1871a8d671e04359466b8f0219aa390c7810e4118c63ca86308ea71e6431847518f2618c23a7c7970c611d363c7863089571d3c25546b38e9a12aa358c75309551abe3a884aa83631ac40d846ab8d5e06c234fc6b3036119e635581b082b31a7c0ac40118cf2004233bc677002119ce33980108cdf19bc008466b8cd60042807c0451f050c861ba8320864b0dd4192432786ea0c9a237c49108dd10ce2498432886b124c21a44138732104a7fec37d1ff90eae1cd83aa8cbb0dec32e4f5387363d4a1d6c39b07593fb60f58fec9fd30df47f44ff187423fc27dac39f1f693eee1cf8fba9f7f15ac7df4ee7873e) (ReplayFast.packedGroup 6 0x2694086892a84072ec4618805b059e30f45e490f1184e03a45f98037068207841be837b04060acc63284d70aa61b0462e86b50d720664370876306de0a342fc831f045608a4116866b0a3e1f6c1ad87f084a32ec461880e91792016c12882cf187a0d5c2a98a8c86b32f245d88c3117c203a43cb83590dfa0d5e1ab8a8d856631921abc03709ae0d5a128d0f104a2309a1accbe106fa0dec21583588f2f0df41bd855306b331941ac8c5c8dfb2f8402d837f187a0b3c09f895086af0d5c36045ffa03a17f633c87008aaf072c82f435b8396195482f43598332442a1abc37d06f61af435d86930eda044c87a857c84a30df41bf838115662a341148a2882b34384089410f81e2156420940ef98862f245f98bb117c200dc6188b9f0582135412486c10d6a1af435d86b90d961b84349876306ae1bf417c80e900b60dc418e850102b20a34143822f046217fc2fe855505ae094412780870e9e043c0d881c701dd0d5e8788c2682e304f403a415981d2016c1b8831d0a0208bc118828d06b20d6c143851f04a2093c04385550aae19540b882d70f2d003e007828c81df0c7437e8357039e193c1c687090e0206c43a680ef010e17740ac410f86fa0dec087835312b144e6385877e8d631ba435851378ca644d62de877f0e160e32899c653071944c61a98a44a25f11cc1f1512d807e449e07c8118a24b12bc25f858897632ec45f99125054a0aac89390f900b607845e48c5517c2310c87883990aa23ebc613876b0a021acc895c4e318c144a63728206a24f44942678c60a24b2ec45f982ad18c92ec60f78c831761448e00b9121804a029288fc039010a447600e80a4981700e4605511b802e00940515119802e00940544abd85fe0c0455e4bb1976231827d7c4290aa23eba637c5b50af52ec65e48bb103ee07cc01b8be121e20a9c6374bb197921adc7bc8bb1175e016c27184f70a8a0e041bd80dd04fd2ec635b8f790d7a1a0402d84e307020dec02780351761445e6048718a22b30243ae511380e61d6c27b4003863a000a888c4e109ed2f3e02884e1179d2e9601b8bdd1749443e2af8fe69f372ae417f8b188c8712fc120405b8c86086402d46af8e2e1aba648c2ff0602288a606c37d06fe0e045f8c23b181a08e202dc05b17e2320e63084d117e52fc602d8bf10c8531be6138243188531a607b829c9873048c0808c359f360522617c3d708cd30ae239841a983f014403a4c15806e04ec8604c1380a204ec03a4bf198c22fc410e8bae97e3304c5f88c4c98031afc0fb4bf197e61384028803503ee1ad435e86b70e1e1a047bc8bcf8e9601cc20184f6976301cc27b80cd0a8a09fa5d6c50b0132090202dc64318260df41bf8381179e12b426584af0962137426c82170096007400f805b04820a745d68bb118de324461d8c01185e0e5c27081e5006a140412281f50d6a1c3c35983b50ab210bc7f38c8297630df41bf829d070209045d88c3517e230e460f839709c2077c01a8501048a07d435a870f0d660ed42a88c14976319140e18bb118560fec1f28c769857154c0f2837d07020904270910f0e1e31a43a583eb07ca30aa887c7551f55443601a81f698d313841cb9102976319140e183fb07ca31a25d6cbbb17622ee45d38bab175a14041cb84e103be09142a986b30d6a07ca883d04509ed440e28086b297bb00d40198bdca1ff3f9c00b8f82a11b1bac8464bcf979e190a87dc0e9182e1dbc3c450f39ef21c8a60bc4cf182d411e1da84a908213e767be8714986f134482381f6983b135c3604c1b8baa07d260cc495016e06c2453c8a705fa22a260bc553221130562178fe7186d2f3e609864503860dfc1c083fb1f06004c00a8043042e12dc1f28bce8cef19dc35e4c1386fe0e04608c4ef00ce085a607c03702763e72606c4b7003a085a321c6431831302e0428bdf803a028a5e2c6bf0d81190e3218c0e928700fc0ca8fa28c87250c5ef8645038618e432180452016403c60e84af0c36306c2a68549178a304c7778ee707f611cc1e68c15182e172c21285b31705302635f81f2876313841d849439286302460e90ff095e30642148c15178a304c602c4731dcd2fbe02e83c8975313644a4c03d1f05250e87d8ba90d6a1b8435d876d12862fbc01b86bd0d26044c0888c0512923074604d107178925264a481cb21e615f42bd83530c9e0c04606838918161c1414f86ed1812429c1454ba992862fbc01b8ba9180b250c5f784d118352ea64a186c117dd252660c8bc512862fbc60d84d1180a252401b81f50d761db435a81df220630748799109182e303c021861b079a2ea4608839709c21aca881d103181a2f140cc837d06f6442e307836ea21316cc215857aa1eb05bc87a5103978a440c60e9107981e441626c8f52a2070d044a18bef183613446028949006e07d435d876d0d7a1a4c083837d06f615bc87982c921f230547d284290afa437e1a68a34929330145ef90df05620a846068c0912922f12876c6bb0eda15e286fcc0b21be301487650dfa206250c86f8c0ea20730141bd8a52980b250c5f79103048a3012881d0f1178944061b689aaa1ff2f147a98c0ea1fb157c2c450f38aa643cc60450fb81d603a460a8c0921f30df41bf90f7820615ac14e50f58bf20dba879c37d06fe153c2a8829d02063052876c37f06f6288c17f8930a1a3))) (q (q (ReplayFast.packedGroup 6 0x10ca8eecb5f23b7116c5a54ae386020bec57151d988ca172a8ebc309059504a60948420a3ab0a3c7b751d3851e3dbc0dd82f68cdf048416e43a780e60e9c33751d18b2210d28e7c121029147362448484a397401c1eb42df8dda0b7a8c3c051230e44428e4cf8d0261471e07f81c4a38b02fc045808f22ba467c1fb51c382d6058c21051c18eaa1b9468c43599a320d6436051bf825e0bd28dec4630ba544a689486b48d9f0bec51746b98d9e1ae268cc4e51a3146ee0da844ea37306d425151b783960d4c3b451b581fa10820bec329058d05ee0bd81a302f946ce01b81f4a3630a047ea47f18c7a18dc3f841a9835205da8d7c32906dd46b658b8acb05f625ea8d5c1631ec946a61b080a8a067073c819519d811646728d3c03d010946960b5833ea347138c2d891a19efe13da8cac653039e46528cfc065087e0f225efc01317bd46760c280a0a337116480f519981160614054517b802a45ea8cbca610602291a8cad0a721960e228c9ca770602292a8c8c2fd1259463e31b86410b0a17328c6c033198d462e197823ea313066405351878eb601ca813c1c7204d461610582f4a307164c2df518193760d14522517f82be0cea8bec08d01491dd63758774a2f700740425179867a42640b380a8a2ef00e4052517583a6066a8b9c55301d20a323bac7750b7945c604a823c80e300d4038476f88521dba116c559045930e622c8c3898df133c6374f9f83a23e7a7bdc1d71ef53eb62668faca2030da48804c1986f2306281ac1572069458609591609fdf0d3c7f7516f806a300285cc34d21712e960f78ba4a137075c84d501d83964072834c1d720d11e062f987808e93077c3a4516d80863e8a8a6c429229945ae23983e685bb164c16e5169891641da8b3c1d70939459603283c4a2c7139c1e3406180c207128b0c21105e93e7e1c28f9f0ee5457e0e980bb0389306e0748158840f138c1034071983601c28aec0bf0389456e0e781489147072c0e881cf1145456629c84c8a2af15842c45155812e11ec1f35153811a08fa8a8c6370c7a18428a7c1d5072941060e59040875b13741d6514d806e1dba8a5c5530515436e21890daa2930d040cd4159806e05628a3c32905e51cb639687748e2f1c5c35e4c138066304a8a2d1070d81450e01b86c08af710a42bd5141806e044289fc6e50cf944f602784f91efe081a89dc08d04791a0e3418718a18300d402790c0a2071d5427a41e383c613348814f9784e23e5a890c025002a0462338c04f0ce1442e13f821b04d93eae2668faaa213138c27b50f580aa13941d9476f8aa23e943b7857ca1c30bcc17a829304261322852c0b7209140ee32a8386a02f40ec30140f981f210727dfc3a11f7d40562fa816b06793fc603390169edf0d8c7f44db181fa3f9a69cc1b320291c9e267910888231a4c393811108b2104268cc055040d345e32f85cb189b19042a64c1f88ca3f6a607c5b308b911fe2f4847e980313440fa4bbf8a160f9a562c4cd1f5a1a4682281f4826f010c01e8047008a00c400a801309b20e8c09b8691085232c4009801500621a442148dbb0852132c69e84af158a07d435b8f79095a313456281f50d6a1c3c35e86810d6e3de45e78da1079210bc39080eb082a11a41f38da8958b03ac12282491ac6362c11f831b065235ac2ac86fd05191a46690869119292ace36286e705192a360b084868f13196c309469584b608f2348c4af099612b46848d23084a07dc68e86b50d7a1adc68f870f0d023de43488bcf1a2d1a465df83c7079210fc68c83e708f60fbc24c81c4826f12bc2568031002a004c5598137192a3424691855103ee1ad438787211a320f9c1f2846907d61034170842f0792345a2d8c4e3009e081a09bc4af0062005c00a8013181e04dc64b855101d616c4209846907ce329a346c5f902de123a2d8cc010e5104de25884cb095a04da170c4e100a20eca09bc55101d604dc17086c10d6a1af435d87210d261db420884130f123e942be857b085e11a40b785f90b5a123c2338db085c30b842a887710af63ebc2da8d2d053e34aa170c55101d61a5436487891f4a044469b816f027634ac170829d053e34b47d7876b1a721c842098469091e125c2f5861285c30b341708d250b5f138c84441378aa203ac09b81110d1a1a3c3488721074e1aec20881f7085e0f2460f8d30826f154409e81371a6e359c54686c1021e1af435d84690d261db47d2857d02de17e42478db0826f04dc09d81330aa203ac16382c9062e0c4c184834108ce2d345888ac5085e16c42d7838908221c1438487290dda1a9c34a86e905ba3e94820828c981f132c0188c0f1961316627084f8981f03ac69e8c0f1afa1b0435a86bd0d6e1c843498f79022204f46da831708ce10bc2088c4d89523eaa5e2c6c30cdd2ace6908dbb006200542a880eb095e132c7b78a8d082611a41f38da6951b2f14394492b8c7618d43f8c5870c251e5e2d490a48ec70f0c1e5805d07b508b6078828d045a07d237ec22d0d810d6636186b686af11cc7f84203871244e42de40ef97e62ec40778c3117922f8401b80e906b2316410183570d6a320c360435780b61b94370828b0952153c2ac820918aa013c02a8baf189a00e406e843722423f9a128c4d70aa61b04145822d8dc21ad2101cbf304a22f2410190f1184e31740cc8381048a) (ReplayFast.packedGroup 6 0x3d9419e809925964b3495a52cf85fe48f2966cd6f12c6145c4b752cb9b064b26493834f256b465c6b749279ade246e48d8926a50f1be436e90a4a48f15246c449c7938e09ec138863703b242d4230848d01c6128492f8489246a4ad492352819fee4a0470446ef92da25bc3775247a50e183c923927925223d4c1eb52478a723b9c1fb83cd233e4564923829f054a0a4c9348224a56b1914856c0fd0839283e3298373141e27044db8a0913b212442f190250b2242b2943d23524be18f431b86130fe21604882915925220f5a925d2b5136e0d0c4ec491b8602246a91ac019004e02a24e3c9c7168d46d611490a4a33f07f426f4b4783b2038a55cd287168e2d3422b8b54891b18f431b848c938f09c491280df04f609dc31b8641203642d4250846708a6122492f924b0c1e161c2c091b5233e458c2288797023606ec7f089c716322c445748a4712c6277c55c8349021a4b2a4e3c9cd24a619544de927f0a2e465a4dec9cd148626f41c6919705fa0d3c4e349bd8e121c0437f86f30f1a0d3c4de519f8a7248d48cf524ba036497c31b84a1091242d422984670c7a1904309834106c6467c9209163236a11443cb811b25922ae458c896313be492c965c2ff204d4b2631e86370c260d8c1a089cd24fe465c28b9252a36b19148da5197a32e24ca929cb5f169627d44bd925314bd49fe1c287090e021a9c50886f30ca626f42ab904102a62bd28cfc6450a7214f477391c507ee02a48cf801724fd4a064b6928113cd491e31e8641248d4b1e32a838c85b7164c16d52c581ee0462961c6370c820c5c95c52c183d2079c112523586c648d496081ed22b14b061b1829724694afe0ec8fc2a57b043491e4175838e05d2377cac113ce2c9433781c70dde05d295dc6370c824ae62c185cca56f138c61b52b5869e0d1452050e18612489c87052359ffa48d47f452b3836a070407149bd93e6274c4de902513594ac61a78345125d2a4612c8a90a55f24cc0868a58939b073c0e5891e924f273417d8926a55b4a6c14e52ab839e072c4934a118dfe1a9c55b89db206a284255bcb0702f1257e4af82fb156d2c36586834706a6276a586ca17068a2c32573c9a305f62b9a954c8bb11e122f602a8208917722ec45e834d11c922ee1a3835311754a9e0e781c711794a9608c82c0a5474a6c0175261820610828ddc4890c2123be1479261067523868dd84a291bf00e404248a791c2229c18082ff11bd238647788b505f62382950c1b309414a7e0eb84a2a53b006401380a287770eec034491b923a0bf448d494b92b20bf44a5529b8c8a471e07d91c6a357059c8d552998caa0e2294bc0371bf94a5625e84c30a854a4e3298388a51f0e7494742d982420b62948c4e707954a3e1cf9231251b02fc1fb4ae3817601a24aac95505fa25b24b7cae312dd4a2e58b8b5f060225ea56ec5910b262b72944d16121512d1e22d8459168d4a1e4ba897708aa25f2942c505048149e62569278a507008400e801304223dac0345281821a2c92584cb3713ce0d345774325864a2c2293fc16d22b949f61808b42958f048c0908ac6a3fb32448fe527b8b221d42743c4e31d0d49e62578542960f054c0a88b06a46312ec91852698c8a18f431b9268a4ef140c1f252758b261d42939c08b01120712938c043014149be322925523ee3ee2936c505047949ae04a81c4a4d313a410b5267854a0cfa932c17f0151498e1478f6f24c306ec179525f80260074054525d807e496e05480250231496614b91a4a4930bfc924525788b6494a91fc30108b648fa92ac5050475494e1808653249d49463998708a49f0d3c0d4c10d035149360869026a4972c4408689dea493192c0e3845b021a15dc91e517f86c20a5c8bf52478b0215b23b1c76307a949163fa87f30991490e01083c68ed3072c1a987692272486a30bc14d067d1236246836d0c2d490625c84bf0a851d4624a90350bc61d420d4c1c703520e2291fc10d039e0d4c3b481a98e0a1c2434c86a7035148f60908593186948ee113833ea47306d4226523782a23062833c29720cd45c619c9171067548d60b3823ca45b48b417b52338c8a18f431b8641244e0bd485484e9246313042a1522f88ca42d2916c1bb067d48ae0868c34a453057c1b0828f0675489e0f481ed05e14896282913a835306a40a447518e7e1d42911c6450306045c85e81c4a0f742e41a6815120f5488601a866d22dd456629e9158a43f0a5c19d521d936e0d4c544521b8c9615dc2de5219803600a40544a3385f628ca90bc645242b3e3408c521382d60dba908ca611266116c52c520d8612082c906520f807e0462906c29305e1482e31b8641062e15fc2e65209889a112409683c6a40f291c17d8a2499230e841ce844894633244518520583da0e842b584c8809b01340395203830e02a2900c29305e547fe17e918288df178c0ab846ea3fb3db422751fb868e177c8fcc5770c0504a62278129089147de048823ca3eb3f9c243478d946e40d452e41778c061e340bb51f3824640ca356c6f50d590c8e2ef8322a17f01ac85f415981d605628f8c10d02f5463e18b918ea3df0c248f44c35986a16f28f6c329047547ae2308fdaa3d30a3c7d451e7825e0bda8f2c1250865476631b864123b1478e31b8641062a1732187c30f0b99478602890e70d071a0c03951df8816)) (q (ReplayFast.packedGroup 6 0x12442498b4916ce2dec1db846107a9103624884930aa2103238cc19503322f8c7d78c44881f319c207903717b5103e7ce8bbd19264b9c5f68c7b190a103c64583cd21ce31c497884cb09ba1c64601440f892604f4213845f081e323e390873698f74bc42578bdb191e301463d52f19ea62f6a7cec03d1f06324c9738bed095e2f6c6478c7b180a321483983d3079e322c638842707623e7420752ef8112023c1fc43b1892a124c1d8440f8922124c075840ea1cf124c1e983cd177a439c63852ed860230d2975c66509354ba63328794a5cf31ec5ed808f25ce065464752e798ce011405452e58ab20a2a971c5b909f91c6638c870f0d7e1d548b7851722214b862448fcea5bf0dfc2cf8646977f02645df52d580ce4b5296ec59d0b994b6e3328535094206dc1fd52d98032009c05252d79eaa085a96ac4ef078d4b4e2d2844ea10f0cc484350d589ae43522b1c5670ac6191a7c0cf8122214b462ae855b0c8d4b360e892cb86a20e2a78ec115022e3c5a33ac0b71e3910ce0868457029219d421952c98d461c0c1c252c58b36166426452c38cc60c5495845bf8b2211642df4793876e1e4c0e083faa57b048c2c88653071a1c1434c87310ef2456c85884290b794746091845923a14ad623083b707b14a0613f80c90a824a02958c367229d3e3e7c792c688d714bc1bc84910e0a1c24380873118321d342358432a55b009c1f3407980563f9a03bc079000201da953c36121314a8e330846509354a6e2758646a52b13747bb528f83d209b2940ceeb24ff3f7c136527b83a20e2a93ad017071549a62af841aa48712f492152618fe61fd401752598ac20a72929c0450c35424628383e0864f0da40d2c3131fa1068e1a182290caa14a40d18257034a06ac84841a38db61b6437a8701064e068c7f146778cc2128a0f8c1df009e19dc0f8523393c22bac1a68b22942b0d1c50a514d89ae45327d7c4d31f5d44b60ca912ca45f073495351cd8bd24732900c5a3240148362d1920c8cdf0bfc33752178bde4962833c5f520cd46fe330922ea2ff17bc8bf4f858b5246fa6adc39d1f0910460758410823b048408e4893832a4972446cd5b048a34ba440c88d1126102c44051dfa42e477a911c50307c1485e12382491a4d477e69682451ab1476e1ff8b3aa323052c7c783849b2310a46c84e09821a102c7045163851e3ff2750ce35048a3a82812c4d11f9701443364abb957634da7b2c0bd01c53d1e2138f469c1f10ac2128e0e9eb7492c5284ed385964b141614dfd9db610a47694cf9997233fc2148cf89b8b15442be4cd39c9237042148e50993713443384c398b0e30e23f8c63d0c6e184c3f88c398b023fe230ec3450c392c1e29c8ee725192c1664d8245192d2bd617e894e95bb013c3364abb848a357a55bc04f156909a6134926c956b13543364a919b8a04ec719466d806a19b43604a8f9bfa04ec76a4a4383da4a8a51fc56b24c128f601b8cb8945713543604a138582183c1634a118e1e1d547d64a0f99a6091466149fb9d3a091471849db96be476c4bd49d383fa27362c384de938f0dd43a846ef8dde277c523834915d126f631e86370c261fc44de49bf946224c24dec58122b10c969618324936b0ffc52b46ef8dde0d3c1a28a368ddf26b41a189d28c3b05442ab448d83ce07ec017432584f609c4947827b04e212340de81b7038202fc06b9295064a0db47ad819b022a488a192c48d037a070405c80bb017e036406b861d0c7a09c493686ef04f649dc05682770c6e42d423091cd25220c94920841b24f20f5c80792810a2e0ffc524492785fe2aea192c45306491e365189191127d0c9694885210c820f5c1d6878d044a080493482f3050226d41a0892703960c94329838b0aae1c040a981510db22a424dac63d0c6e1484309856f124e360c0e58a4325620d3c1a28653060228ec51e810d1871249e1b989270caa145c4d789a9136a26cc93d89b88f1b148417c83090f1a0d044de8655070e1c1438487010e621bcc4df81cb14221a9c28b89c720062734539810d1275273637f9034938f28ec5108a3d147e24bc2c9812123bd26fe4df89c387fe26ba4dfc3ff13f6275481289be937b249c0e583850e121a9c50886532082155c0a98b048f1b18f431b85210c2615bc3c689bd03960e1438287090e021de437989c30caa28442de81010b262b6c5478ab5204a28aa4e1ca110ca62b742de49bd924e19541c387050e021de436c89bd138626e47e589da937b16f408085931391249e5078a128f1b290c92586530f1a072c958834f068a28ec95e8a208f1b194c1b9878d135e26a44da9275134d1e361a183ff13a91bbe1b1833c8c3b458c138827b248249dc13b863d0c6e190485a91cd08a6119c228926108423dbc00b861d161e0ffc58b461da4f20e944e6861d24664b249298fe30e121bfc28b878c8c3b273417c830924a619544de927e891b271c07080dd0442020c03f821d044609ec13b86370c82123485a84a10c36485c2338489237e3d9494d83410c1e0b1c140861d148e277c28b8b351666054c377461d924e0c94329855702a6054457a432583962c1c55b85570d42187432a86f306494a6e31e86370c260b042c092ac9ecb19044e38223043a020c31b90b508ce46fc070807f091a485c30d80dd044209ec13b863d06c60b040f6929b2356) (ReplayFast.packedGroup 6 0x110c1808b1503b60aa41ca4719892204a4203897908c62d6c229856f0c5a069c0d7862307f61e5c29c85350e322b240da82ff0b7a1df434d814b1dce23dc03580e28f7314f41e083fa8307060c08c47b782521edc2308623035e069c24886290c5a1ee4203485f84464afa3dcc561097e114c2b7846312f22d6c2218c350b7a041c086877713e61d9c2c081d716ba3b9c7af91490c051ede24883f907ee14d41db8c790a922d62221c2f905fe3ea45644129880e110c3dc86410252157c8dc844c825319046488129076e0fb43db8c0f22b11ee6221849107f60edc2a690b511ed1ede248885e8b4313641d244438f6e0fe41fd83b70f72101c1fc83fb076e0e941e0839f173e4b442d08fed03ce07b46148bf51866091426a8c2d18ae110c23e8646985b1244249855901e2105460487288f73101c26c854d18b6318c2a4849b08e625ec5fc91dc8f6f1ee43db8c0f08e6126a3dbc4070f72157c3208c910a7214f43db84c8981f101c26c8c528f7319046078bfe8f6f190400c8f83216a4a7c251929d036a113c1f68d8e882f1ee43db8c2d0b4219048ac8417089916862f6864707f216841ee84c897a706b43118bd291fb101447e47938c6e18d43c94c2d897212f41e08c2c988f2df42898b7e988b18dc1fa47598eb23e0a0b2c165005d30b68ac83f507f60f740e092d30991303e31e83ed21861132602c1bd07de121a5ffc44b0892070432083fa97f7074c7e14bf98cee167491c4389a0b60e225f3d2ad09912f667e2849309222cac94f8a0706a62f64351870320392f662488493132606b40d38fff16f52f5e1dc853d07f52f4e1a9855691ef23dc5ac4b3f892a12445e98b3f017e23de20288f697a712445ac4bcd87ea0fdc3208b51838211422f8c16b205915e65a8840f8cb617c2203c4070af2103c7a98bd896a3124c5ab45f189124a848e645ed8bda17c426443df8922124c2338661094240440eb8b5107be2f5c8148be89787124c24a846516792d9e05f83fa8e7301147bb47238ac6106a38ecf8d241d1c6e248849316a11c6632083ed08a11c5e248846116911c4e00c802b0231103e6318407881e152439c87130e2e2f4c5cf8c531796023c2068c57080e1c6421e871b0a0e140c24b86468e3710fc5cf8eef1dce0fbc23d81c50322029a38ccc53011e103462b87191dde3b9c1f68493092e122c601854d17c610a45be4719896e140c38c83dd0796122c5ef47198922124c6428b88881b10dc239916b097e106a203c549080e065438c8be30ed610a46224407819a125420687230e36101a206c40d0852324a38bc7130e7215e462f83cd07522f5a38ac65b0a991c4e3898c5f0e2615e47c1804317ad1c4e39c85790e261c5c62747138a921ce420784cf0af212541cb84e107621c54389870f0e221db47be871d0eaa101c27a80cd16ce1c5c62b8c531796023c6384b67899e1c5c6298bcb08e6301451f8b6709fe30cc2b981e509551c5e86b8f53075a1c5a3acc03d07b11ce6207875917861ce45e64bc38926316c62b85b3084a2f0c22e47398eb215242bc840f092a1ce463e8c73201e2f9c214840d0e461c8438d876b080e3ebc0668c4917aa06645f2c043011e028a39cc579081e1ce42158425201e2f9239cc40f0b6615242678739181d2f366438c7f084a2f323acc54917f2103c2d984cf17a6314c62f8bcb180a12fc63d87398e721d6427e4bd38a92103c267857917f60eb45e983a497f715e47a94bf98af2316c7a98bd497a301040504b6f96de118459f4bcd990e31fc6078bc3991e103238bcba3179a1c5c5e14bb78cb642d25d9d01b04f6029a392c0dd223d1c7e32d849a83ef00dc0fb4579a33e1374257840f17fe2f442bc87250e3e2fe4773848b22da2fe2508c19922d91c7e886854917a2010c26584950d6a1af435b870f0e3e3de41d8840709fa03342d98c6718d62ecc63947258a92010c24a8bfb18ea023c88686bd0e3e1c9420349ff8d7e44322bcd19f081e2ffc50885790b66114c5e88495035a188c3328fc5218a153424d929f0c8218f429a91890b96184c5bc89ff164218042ab4b8f8a6a1d9632f854c8ec316742e5457997fe103c2d98453233e15245e884ad0af2010c81b83d90ec247648df86770cc206dc0eb85cb01462f7c2ce808f21d51d8624a849316ee4ad45c74579881e132c257919f09ba2ffc5e88bb70b6615246368c7501ba462462382490c023ec40468c2d0a02147c3b287610eda3de42bc84a909e931b60478fb0976f010c06e8bfb17f2023c773848b014528465088bd097670f3430d4a11976628441d84bb3976e32345d983cd206d2ede5db8c6d079e40da646c3d3206d312e00f81188e2f1c5c8864c0f8926303a5e8c54909ba132c5e88bd398962f0a5e8c4af17ae2f4430d8015026e45ac5e94c4b98962e8c01a8a2b0d6a1adc3878f79076213f45e685b3079a2f52625c3cf07a62f345ea84e1076216cc387910297ff2f648cf84dd17fe12bc2078f9d02de323463c8c05032a06646408beb189618048a64f9da33e010c054808f18f1324e5f1803f1f45322e2a48c6298e31c6420680a3085231c2642c4970a9931ee24985b308ba10ac2128be306ae315a638c03f17c51c5e38b83b098cf023c0524c458e421032601c03f223604625f6c4611f892f6e0ca9028977b154c1444b67892a)))) (q (q (q (ReplayFast.packedGroup 6 0x105e03c849700f2101c30486650cc219a420b848b080e15bc3148491035a069c0d78623092615e422186e9132a2cb45048b9108b60d4c180924c8dd3101c2a486e90e2e116c62d4717892627c44cc46e98abe402c5f58c89084e32022bcc493188d105e03c84070abe18dc31a8129076e125c33084158cca101c2d08c8b13b6316a094cb5107f501e620a812900f212442498b7b09122dfc3ca851316f9105620b8461082a01e420287951695105e25181b5036e3fec94f8fc5025201e424889ef16922c442448bd3169d105609480790922105425190b5036a06dc0dc8905082e303c23988f5076e2ffa20ac0790e2e118c2308453025201e4203856f0c5a18a4311909b091227bc47a8975169a2d3c20a830104ee2c4220ac5bd0eee1d9c301835514b104a6094849b08c2101c1d8c5a118bd04a680880790252124c481412980f2124c202879516f901e624884930252105480d8079140e122480887b680f304a41d884150dd2101c2b780790c7a15e42508fcf0366212c84084830abe3f9c015915909b21d5a425c62d0922069c0d7862309261e2c91589928af301e420a8129080e124424984890c1e222c44489bc80f310541d88129080e15e417c80790912183c7e8878a80f315e409483b1082a16b4203849b09423f3c0d981b703720fe41fd92d108ce0e7c1dc83cd0eae1e2c2f483dd090601e4264478b8922124c595830113251d5e20384db139915e62bc8415080e136c26c89cc8af3105409484070922124c2bc8fcf25c2183c7e882b71326043438d4579882a04a4203849109261d5c595884d10961224207857907ba12842ad84c9036e13ac1fd47578c5a0ec431184070ade04a420a86e90b7a1dfc38581a707191ba6248849308a6116c24d8489132510562498415025212445c6909b141a0ec4203856f0c5a069c0d786231332116c0868c350e360be418082bd1fa22cc220ac407076216b445f85890ab6157409484931216426c20a86e90a6a230a374d09b0c5a188c24986470eae0dec1bf81b913ae27944e484a323f60bf4229878b0ef2486a20ac407076216b445f85890ab6157c2ae854f22ae124424989970c8e016c5d08b9901e2105439486e905160a34167834d17360acc5ce49f385fa1da24cbc90b0a6a22fc20383b10b5a1624094856f0c5206b40d386230926265c4f8923f11ee0d041a6906715d9242e20383b10b5a22fc2c484bf0252124424989f30b423e0c5ec8015008600f41e683e7257e0fd44858535080a2e224f9c129080e0ec42d688bf0b12156c2ae89f30a6a2e7c32349f38922124c4f948bf825212442498795117e426c5c689f38a262e2245fc7950252124c45f8a0d1187144c50448bf918622fc203879509b20ec4094849313e6282e6458b9093e7101c2b78629035a069c3118493132e303c23d847913e248fc08688f70e360d041a682af06762bb24f8c4930a2626524cbc4070ade18b431481ad034e06bc31184931f8a114c4b48995080a09dc4584969821a23dc61a834105f23f42461c407076204a42b78629092206b40d3862309262e344618b2b1326492447b8adb0682248e1838fd0918748fc4c948bf880e136462f47b98aba157c7b447599f06363a38dc407178244145f143df82d617d419d43b18252101c2b78629092206b40d3862309260ec41ef8fc509364a7c85a84430e362f642c18b8c8e3704a4203856f0c5206b4311849309121d6438d892312d222c41a99079218d1c6e09484070c5206b40d3862309261c6c3dbc8c3080a1e5450447598926243c202879517211c6e2b788f706a60d5452644439716265c5978a0b09120fbc5c943df8922124c2328b8b132e426c505810d07be12242508be90366414c7cc43df89262e4c28e8a7c876304a41d8909b07be110a2bcc5e90912191c0dc84a087bf101c2b78629035a069c311849316aa27c42e38977021a1c6c2bc8b5709120f7a38dc8f706820d4c7e88b128887426c203856f0c5206b40d3862309263f1424d8489162627c44bb8b5707df0d4c47b43b18e3604a62488129036e0ec41f784a308c2118c5ad43f38eb20f521f7c129036e128c22984610762101c2b7862d0922069c3118979088616f43bf870b071a2cfc13c8b14876304a40e181b7080e0fcc96884a308c2118c25084890b12132c26d854d181e101c2d083ef076116ee1c691390b750fce09481c10c820fcc22784630c8204a40e083f308a2101c2af83f1037a473460785888e3312d4263858882531c640948453080e426c23084630b421ee445f8c5313e60fec21e8b9f0f6d27ce20385a10a6a0fb44f985890996136c1d8cc8b189e318c5fa8b610762147488b49f387da14d4203856f0c5a069c0d786230abe1e5c64589f512f62b2c08682ff186923de83c8ffe917f1ee420387190252118484d84530ade18b40d381af0c46122497084a1202206cc7cc843725b622fc20289f512f623dc58b48bf917e22ac47488f7821a4bb23dcc7190252118423187b90912128480881b31f3210dc96d8b5f080a23e23dcc12908c2118c5b1851d14c11ede323847918bd1c663dc84070f6e1c641fc83f70a7214d41ce83b711ee13647bb8019099123de24888f68e3304a42308129080e12442d08719086e0fec29a88f799162d6238cc4070b42124438c83ed191615345ac444385f2) (ReplayFast.packedGroup 6 0x101445748bf8bde487a444c2791319212e11c87b9812249aa3dbc5830ba11e362cf85d28f1728fc3cb476987a641ca3abc1cf20e11cfe1cd8d8e8e5f03c4972472b89a207ca38dc5b51b411bf68e481c48d8b18ec228462d947e433c1614407880e26fa314c4d11db1188e311845508b62662311cb7f08b226421f7c51706e314745c2431fa1462a1c28e8b96851329b41ff8a86850f07ac94742858702199429b8646849f167c179420985220bba076d05903350016002828517e62f248788245184d0016002828517e62e7c02d837106fe0e041bd8bb11862082450c8a23179203bc8788107184e0c7418f824f18860af40c98c65134e135c2a981cb03e605cc35a86a10dc219e4076828a84132ec4618828500b60b3c61e820918860ac40774209800a0c743118c26800b0a1407780050412016c1428bf317922ec461882cf187a088c6418baf006a08b462a912d18b9082602d828918862ec461882cf0c5100161428bb101de30c4002837f06fa28841448c43050a2fcc02d82bd050e319437182510d8600048958208800b0dfc1be8a210512310c1f78005186118a61588c3c87df0df41bf90f7054e31540758be0800b0a145f9800501d22f8415e8c6509ae1bf45de4289850a09245f9428580b62ec46188221043e31845d78c3d09c6013c16782090d8a1b9c1428287051203a42a98be1057e3192142cbc921e2309c02d8c6109c62ec4618821f187a0b3c1108baf009e082436286e7050a0c7462182bb22963192142c05b18c22ec4618821f187a0a140748be1057e31942da84cf07dd188e1be8fdf18a116ee17d893c880f0e0c3c643ef89c60b3c27c87550dca1b84104800b0515011e0239294876303ac2148551082509f689481f484eb075c7ed420382c2075c245819e835f1cf439541a78e7e1cba0b4c367034901e60b48493092201e424a8b6f04ea09f403c8407034e075c80d909b02c21ee431984850b1212bc7779069057a06720d3c27502d2101c0d3865b0bd212840d9848318be157c26c8f830b42005c0d6c4611fcd069e13a816900f2101c2b7862d0c5212540d681a7035e188c2498203076109f60b4807908c62f0a13ac16900f2101c2b7862d0c5212540d681a7035e188c249848b0912080c13a8463167909d620384930c4606bc0d381ad092a18a4316856f00f205a42458489040627b40b4848b09121c6c20384930c4606bc0d381ad092a18a4316856f00f2080c2d0845304ea16ec8ab827d1302262c4c489650ed227cc17c8fa9129d09f620384890926188c0d781a7035a1254314862d0ade01e40b4848b0406168413a85bb0b1209f459d83ef11ee0d04833923284fb2db45bc8b230602105213ac169080e124c31181af034e06b424a86290c5a15bc03c82030b42125c1bd85bb0b124b4413a80a7179509d613a827d24811c6e20384930c4606bc0d381ad092a18a4316856f00f205a459e820388a611842328b7513f22d944c18b7312d20fbc58e416982d2101c26c871b1f0600f4882900b0eee1ba47e280790ade18a424a81ad034e188c101892112ca262c1a981288e3705a420384d90922125403c8f83007a402c8828203130905a60b4807918a63eec5e5416982d216ee25780790e36303a0b4c7770dd23f1403c84070c5212540d681a70c46124c0b48757163a16ec4fc47778916459a2ddcb7516ca15bc2dd4757880e156c2af855d097e01e422681bb090e1c6e7778bca82d305a4374c65b0912126a0b4c4930c46069c0d684950c52101c03c81690b12198424d847318a516ee1f7898282d305a40eb81b31f8a15bc2bc858917f22d9458e8b7513060fbc4fc457989123e620b4c4a3093a19dc304858882cb05a40b24415821a116c61a42038e362e8c09e8bd4825341f43014079825201e420386610cb6080c24b8c5f09b21622101c415040601e4334865b0cca198409484070926162426c8c0f18be122c505840718be11cc2b78629035a069c31184930af2144c5048b2d18ae316c1a9842702ed105603c86610f261052101c0790cd216ec10184910eae1e2c23086e88eaf01e433485bb040612443c586690f261ba64bc8301162916ee101849300f2199424886e9171219a42dd8b2a8e2f088c1ed46e980f2199424886e916b211843c946e980f219a410184070ade18b424886230dd2114c23085bd0efe1c2c58a81a70c460e32374c0790cd2080c2488793162a16ee203856f0c5a069c31185490b75080e03c82030922124c3308b8a840701e4248866104061e4c5ad441783b21272101c0790cc212442308b5a825301e431b8635080e15bc24885610abe105c330865b0cd21ba4229820302520edc5ad86e9080e15bc03c8561082e198432d866908a6080c248871705f23ea43ab830105fa254a3abc96b05fe2afa38bc0790cb6198420386e90ade158420b866908a6080c31a86370abe04a41db84910e2e2c52101c62d0922069c3118493171a2cac5c587770f16080a374c0790cd2198420b86e90ead1dde248849306820d4c1a38a071eb22c023abc49309222e2c59589930f16124c248875708b62dea3abc4070e2f15bc31681a70c4644d2374c0790cca198420b84070abe18dc31a8129076e12445a48b5b16b225e422d85491911105e03c86330c6e101c2af8417090606cc0de83fb093a317c221c3cd0b41)) (q (ReplayFast.packedGroup 6 0xa3c17c83650b3e498c12781bb0bb61d04397820b073a0e843cb87430bfe00a4260823d066e0cfc1b085d70fce193c1b2859f0cc20a3c397820b049e06ec0e78029098208f42e683370ade0d0493a45ff87420e7c2f8888b109a21b40e7811b0bfd1d0e33084650ba517fe1b981530bfd1d062ed81cf05f60be41b2874116e61d3c058874310591d3e2ed82fb039e1d043a782710f551d3e2ed82fb039e1d0417c83650e870a3c105872e8e830be41b2874f0b3e1d0c93187408e8702b41b2802909820e741cf80af0162206c127828f0f911d063a780ad05f21f043a08b6504f61e9c05b87b48e831d3c05682f906ca00a4260839d073e1d043d387bf10d6093c14787430f9306ec1fe863d20451d061b2874f0f621d043a191bf102d1d0e327836503560e841cf85f1016e21cc438824f051e06ec397886f0402102c6fd87430e8e1b7438582550716089c1a083368f830d9401488290f9202dc127828f10f206ec3978b9b0c7a09a419f474f873a0e7c40680af016e1eac946882c8cbb167c17a45db85f2212423f45d98b3e1732293c27b10d112ae2ed85d9095512ce42e840b0cb90d9629387c1098a12cc1cd839f07421d3c441858906ca17c442185771e290d963a78365098a12cc44185890ffe19943e0848f253e0e6c1cf83a11e1a3c542bb88990816223c43647ff87360e7c78847d5849208b23e7c59305fa16f21b2c36507420e7c293883d0be2112c3ea88810f9e211a3eac3a1073e0e6c78647cf88c221a21b2c73f0052006c05485270f9e215c1ce839f251a00a426087d520d60d923eac3ff106d1f3e289802900360e741cf873f07fe21e494680a48e9f2d3c5c845278a4e1ffc3e088830a4e131425985890aee0e6c1cf8f148e83208c43a881a8a4f220c1ce83a10a4e1e5c44887c1110e1d3c44c878308161d0439890b10fa91d3e4418b9916ae1f9a293c88317321f9c5ab88990f820dd4443889b10621d3c43c81d70f9e112c81a87410e6221dc4488527113e47ac436452786ea1944293474f89221f3c225839d073e0e845b98b8d1052227c44a86510e9e1ccc43b8bcd1121226e1cf83a10bae178c5468898912b14bc2948879171a227a447c46111211d460e792c68353194c18081a88a4f149c3a8488380520e6c00d839f203602a46c7487788164792435c5270a521ed45b987a69047149c29788228f831f0444a8b5717211f0644d87c1218a220c1cd839f07423c34435840b111d1f0644d8b8d10ee10043e0488f88c2223a44dc89b073a0e7c5d8928d07fe21da5d8c89b080a1f025cdc39d073e2e6a408c37506f220423e7c39d074216443e7435f86be22f25d7c2010ce92e8e1b0907e9117124c248888a97430c048db4b9f851e0b12438c39d074220b43cb8870973b164c3378a190b791f3e2c987ce91eb0d4c47a4b9b817e0ff2225cb9b08951cfe1cf873e97372e6c3e8845710b52e6e22988508897112c229885110b9112e2298c910c6a0e741d091b9089521d629488748c07177432786029717414485c4903889618d48dc472f8b3e0bc2371c2cf0e5e1b8c3618844917b057c19b477198121dc224fc633093d215e00d80290149214e0db84a290a30e6c1ce83d4909f0a3c17882ef0c76240a426c31b0cb921261ae8fd0908f0e6c1cf8f0e908b139445e47e18c76184a3e7c8310f2e22423d8c39d073e4a3223fc8470f62215c016801b073e0e8432d847f109e211485a84611092406c3e78119109a38243f0484796f609fc5c68b8b108d1ec64298b9b10a20e741cf87b0973721441ff884690a72e643f0884916ae213c0eb85f9098a12cc1cf83a1108a47ac60f884d10a6162420585771e751ec694684050f612e660b78b9187360e7c90c8d8e971b0e741cf8b5488ff122423f4b7b84e22dea32ec39f074220d42f8886086d707541b5865c96f709bc5bd447f873e0e8423f4b8b88021ec25c4c28f05852dee13987b116e6211c201885096af122c5ab4b758b3a118c6484b738a820e741cf80c907f92dbe0dd81b5033d2d961ce839f0a6a0ff25aecb5b1d5209147204b5b849238aa5acc30125792d5e0b0908096ab14d41fa4b4fa0362d3a5a8c0c91f0d2d3e44387ff8a3a1ffa127c28f049d2d26139823c82b7056c08a819e967f159c20d4b3d8aee116c91e472d8b220c04858872d0b7905f60be82ca88fb191c23e89cc961716142e84b0983b219da50ac58509bd27665848a1513b20d4c5854a15868a2852597c19522cd040e0818fa0965b198494f4b2b8abe108258ec6410c6e174a58ac4d5099a393a580ce5d0b6a397a576c23d04722b6e284833a95933de48844abf9c0210ac7944a7da2ae0b02510c0bf01720f9250cc5530519282e71a85b31c6d259e15f82bb1be9222644489668823109c208400f863a003c1184a098a6a4a4209bc61b026e0e92503c66108c642d24fcc5a923cd27c62398a3e93cb13bc10d8fa9042d276e283847907cd275e04c850b047927362b18420939311e484849bf88d22efa4dec70f05c1265e2398420932705441a68178930b0bec82b4983a20a066a4c0c21f058925ae825829c8643054419049698aa203ac8774953888e0f2a4a7c32b053924860ec808f1fa618dc322853d238a42d2485c1d3033d24164b7899e920706ec19d48f58c9e054c2ab48c388ca3f12444c88904ee) (ReplayFast.packedGroup 6 0x8b2015c1a5019a07b40f581451ffa079c0138019014200ac8ef87ec805700ac3ce873f0f82054c2488287039202bc0f681eb028a3ff41bc822b0cf206c43d987010dbe1bec3f5927b070a3ac431082cf0ee508ae0f681e90f9a1fac4fc84c680571cfc0668027003200ac05087c9061a08ac3f587cd82421f2a3e4c14503da07ac7fe883b0912361a115c79d0f82054401582870e7e072405780cd06f207b401381e9003202843f58d651a862f1c167822a8f830334013801901420c32015c79d0e7e072406681ed03d605147fe8287004e07a400c89f9014200ac3e087b30926309441c822910011f0618684c79002048c3e5430d83ce07ac8ef402b828a07b40f58ffd098e00ac18647b3850e02bc1bc81ed03d219e40d887010dbe49ec1c286210ca60be412b872f0f6620fa186c14d02a20c3441d47bf8cb6410a3cec0cd03da07ac0a28ffd10660a1c013801901421fbc116c22904591cfe0d2873f068a0d243f7473f83da07ac0a28ffd034a18544194283850e093413f422d83d60d246ac4145828a14740a281a503da07ac42a822d06860d3c42088bd0fc908b60d2885503ce08b417c8309062e20bc3e988a1039e194c94987050742116c442422d83da07ac1438145045a08a4420833702be00ac0f38019254908b60d2885503da07a40f58e691d2e3a6c167882f0622228418087d2845717f41c241f18cc212820a2c1a503da079c3f788090c9e08b40a287d903964074381876703e20b0416181070ade180c40180290fda177c0a8817683e3407438087090e0a072c327822305f20a1c26381ed03ce12d426184bd03d60c2418b87eb0f96201c0908593074211644009245256a1fe424a852f183243340a683370fd905160d28809045a1fbc32781e7028a0be41c3870506120c5c3f587cb100e073c1d0845b0ff9051639f87ed034a202411687ef0c9e1e7414381ed03ce07a40f582c10586041c3e58719039e1cbc1c587eb0e0a0bec09086991d5e38bc7378e9b028a0a0c115803503e11cfe0f681eb117908b63f781ed03d608b41a9833702be1f62188c1ed03d20c44397422d8e7e1fba001c559000608b23dace69048a38723d9c229100d1ec60ea90548f570c2417747a78c9e4b323d2c7af0f5a0d143d0473f868e1fb230ac6150fb20d143f6461586860d3c3ef45ff83a24b1a186cfe70af10a1e143830c8bb70704136428784e20a1c1ca44c1868e49ea1cac4c3096a4b6401383e500321d62143c0c90a820a1a0d3c1a70f050c3600d85db246a1304186839504fe3dec31b863303b2066424e80d71042131c01584b5098612f41ff8819102a0fe42308be71fce3da22edc30d072a09fc41083ff1032205404192be872b0e5440a86650f9a176c22990c50f4a10043ca88188bb70c3440981cf0fd2079c0f58abb08c2119440e881f16b220922e2c6590f29149e91a91de89831fa428b81eb0fd2079c8ef8821072b09ec96c436b8bd21852186c7e9072a0dac186435f8cde42bc85c430d861a202c3e68395104a0bfc1af81e703d60c4c25dce2f048a3a6a1cac30d10160d7c0f6802703d20064331831904ee0e548a780a11a8635b41678d64872b09e441083690a2a209a1b5c825061a202c3e6836906ce209c25d87dc861b0c340f681e905e20bbc31a81b5072a0dac1b4882686d709e441085150fd10d7e189834106be203c0f681e705860b041b58827069a1f74961871886d70dac389435f83da07ac1af87dd06ba0cdc0d983390c660e543e681e9037618ec17b880b0966209c18a88250977492440e402982d600a2259c1ed03d60d8c7fe447f8a7609b2225c30725610e862c981210d321bb43bc81490cde16f408390aa873f0cec19b839d8a1244ea0d1c5c10b8a191a0a0c4e309a213e2016c64f202e0e1a014c1ed03d617d419f4023880a0ffc456401b8346050401680230052006c930439b9a72066a1b2c1cf1f1e456a0a0c5db06ca119401484c107362dec11e847f073a0e7c0a0836500360e8440b92c301422dd46ba8d5710b608a4259439b873e17fc0a081a30a4e073c96387050d3217fc0a0836508960e6c1d08b7510ba216c091915b1bfa160c28a886c873f0c5c1b2439d8e7e12ec2ff839d073e4a341ff88588e9f167c0a3473f81ba1cfa2ffc1a310d22e3442c827b08021eca2edc44b108d172e32f85ca8baf165c43b41418282149e3e881a38bfe0d920a0c14103460d948df8526834705041b2827708fe0bec3d891bf0cc2176c01680230052006c2a28835105609c4918881725be175c0d192608e8f167c3a1414182820e6c1ce83d5028211941b2474184321a7e156872e89770e741cd83d6828f195c95c414182822dcc3d9885904e6100c43441418896176c1ce83a1102212ec3cb8141106a1ecc40b885d0f4e07340578493024619e434f86970e8e051c42d810d0fc62d5c3c188608283205c3a08201026a05041ce83a109761e5c2ed8811106a1ecc42e80af09261e9c0d886df005a008c014801b0e9e094a3d3c15702a221845ab87e28e830d9425d859f0046006c04282f90e5e089415685cd098b198c32f827e8977205c2ed874108fe20ac1b280230976085c01684c5053a00a42608241003620d496180a10fea08a46aa82cf1a7d1d3e11492608e830bec41545db86ca176c2ffc46510a1176e2ed82fb1056))) (q (q (ReplayFast.packedGroup 6 0x10ac79345a38b4e168c264495382ca12124a7c23f097e0a72283c5070c8d246e22d921a92171db46374905849a0a1c194823502ae0b1a472c4bf0b5522b6012813091430d544b8444780ca111a44fc9e706922bba44dc89b113e3c2c2db8f04913f16d42dc8f06913b202c2e6489b9d9e3b342d98eca913323941a588f0912f0f5c21f83da912b10e42d548919bb204ec74e488f9f2a363a438c8710c76051a445c5eb10e1221e046839f047122166688dcd027a39e2441d0d1158522060a1813b12cd21e666c813b1bb521de045920290eb07f43d684c90c76190428648738402016c0e287c125ad21c62c186570c2519ae01581fd0cd521be406890a90db18ec31985cc909b21ac42689de90d70d441a789f690d306440c381c488831104176813090c321841a8834f14092186594835513c521764fa834f162d216e09881c490b3138c73b4857a22221564ff875c90a3010c052484d86aa2c6a423c04f09c6444a421ca95128a0c045504841a4e6029241fc0f7005d20f606f80d7038920ee26a84cd1a7520e68d782c6906f03ec098483592de2554482483396420bec568483189ae450a417c59d241120b669882451ab920ae0b3882982c600ba223c44720d9209e8af925e904b1f8c0714823a02a28fa410cf250ed2341a40ac1e504d9202612d89d6900b133c3364539837a3ed47af853907f51fa62678f708fcb03840e247d39f0a107a3e2c17f03891ef622d902a861f167c18747bb8f76297c2898a628f77145c3d7c51d16c11eb618487e88f570f941f1850709051ea63d487ab028604f46df47ab998604fc65947a9952233323d1c4d503e51e8632591f8825305442ef81288f3f043422d92ce8713072c1a2838920051e6e775906e8ec3198423187608e6f139435946ad8d6e3de48884687806a30da335c8bf099118be2a881e2863b009411f4003863a000a218c4310cfd17f602781708b8b0dcc05887a703a217f2259c6ad20710e56009911c816b014405a42d78c360e9400984ad078d0b562cb8fd503ba10d42ac8ab31a310b4605890488507122480841dd8b2e47920abc5850afe132205ac431027a03ac22f87370e1e1c8482340b3827625a2050c29d05524052014c02b06820a1c3de80290f8a0da4259836d0f5e1eb43d087a30396054405086fb0e123e4c81c40a1850e055c05980b5005200ac3de87c506da1e8425987ad02a21e8c11483690f5e072c013801901421e6c1a081ed03ce07740f586a71a4e35540b9803701d219ac35a8a2a82af00a401587bd0f8a0da43d1836d0f4212cc3d68151050e08a43d781cb06820de4402815705f20c241c2879f0f521c0409086d9036218bc12b4157805200ac3de87c506da1e8425987ad02a20da43d18805050e08a43d781cb06f207b40f481eb02ae1ea41418e6518423a5416a81b085070a1c1bc81e903d60a0c0d882d705a2399a141c1e903d6301c1678c2282af00a401587bd0f8a0db43d084b30f5a05441b487a3100a1ebc0e5828706f207b40f489f905de1eec08d8493036100a6015802906d20a1c1ca824d0b8a09fa014c7bd005600a40e881c910aa0d9c3f240298f7a00ac0ab884100520d841ae88970fca054c42a8287015e00ac1a082830f0e01ac82e802b0682079c0f4838505f20892141c8970fca054c01583410d0e1a8c0bc41578f7a202401587ab02a2055c3f2889706ce45a414147ab850e02bc4028079050e0de40f681e90362046c3e987ab105d2016143822900560d0436f86fb0c4f095c31390388fa704843e947bd900a20543de85150f4520569748394900b0e5440292e90505201613c85f9080a205440245cf8b3a173a40fc45923e520761c7827e903719841fc83f5036e128c2328463079120660e48992902f08a4943903e902b147444e406180ca0182409c63320c52046063802e901f0d845cf477189ae1dc463741118002002c08846af8d5e0eca27ec08b24c913ee32086370b99129627e84a509f505c6019817089cf139c94d472d88b6102c39641a7834e175a00dc01b17cd17b600d85ec82cb006c0b240ed803603b208fc01b023d203600d90589017006c962480380363c72400c01b205d1ffe00d8a428ffb006c61c47f180361fc23fcc01b21c1123600d848c8feb006c8d547ed80363eca3f5c01b25051fa600d92888fcf006c8ac47e3803642f23efc01b21511f7600d8edc8fa3006c7ee47cd803641d23e4c01b1ff11e4600d87908157006c05547c180363daa3d9c01b1ed900be00d802e8993006c26445558aa6435208ec55502391e961228d3e8f3b073c8c8473f83a20e32260c64f09811a2603389e48923097c248424f8616093a342c4eb12a519e607f894e8413049c104461586c6458a0f2c01b049a0a1c78b411d83ca04722f1cb0716cd149e1c1891a898f071c7ff44918a0a49ba238c64f23f50eee2158f46861b031c1dd42df85f64652116c65323fd08ae16f8704828b074434286890db21c1c3b98621071900ae015901b028900ae01581e703d6149c3ec402b805607b40f581451ffa0a1c0138019045608b43d187a50f5a02841148d58845b08ac0f681eb028a3ff411687ef0c2a072c0f681eb028a3ff43f6815104f620143df8fe310061c242f186ff08e108b691a830c845709dc01581ed03d605147fe8287004e00643d187ad0142) (ReplayFast.packedGroup 6 0x388c25d49619ade3b440208c6692b325844b8834b12b13b967f284f698d349cc0514b0d858631a4165476f8c021dba35cc6b903e90d36586834c8ea33b8c2d98ee4845708ac3a84f6b9266296c22b8a589ecb07647b24f5f8cca40827adc195014d3c7696a8f1c9e8f0e4c1988646877f0efc0344237846e09b279dc54116a2032493f4edb9bca10ac76d4f278a92129278fc5a305e93c767c283c322ca13ac17a4f198a823c62223c2f1088e0bba78cc0c904d925861a8834312c13c5e32384e70b55312e0098c4a9e2b168c1784e23848e092471147d38fa643da788d20f224203d4079883d20513c3e4bd851512fd2fc61c9839106622fc492a8f630c8e0bb45d84f0da38e0a72783c08d01512fce5f98d2a9327264c6be4edd84be49b2767c7e71fa5199e333914e9053198c8a7433986720cec11988289cdf123c0b589d0869b39bc578834d16713b267c592b68bef17dc1e44eaf8072087440a4ea98a9a1e5493b4e9d89a2138c8a248fd87fe23f2708ce111e92109c70d4e11884a10ac7084e9b8fa209b2102c4e304093a5e28a8b28877328242a6401b8a0e006c1dc8dfa9d2b15247274e79a38e1e42430c86114f2292c1a989b09cdf2c344f445f78bee139a734c5412521399e5df8eea8f3f06ec3cf4e659dd6401a0b2c165090d1c4e01581930e25397e2f684829c5f07b44064e2ba54e0a725ccc6411731227e925889f1eb51e36330878c9c13154c0f14dfb8a0e0f824cbd16b097e265a6fac50707cd376e32b85cc9bb3490496845078a06141a348c473083905060a084d10d2136fe84983e49b43296c499845914c135666ac89d69b0f31745234d6d9fce1e3a6b2d2771abf276c32346438666190c14e4bad975a35668498f9497870b2c5e182c69aaf00dc68a4d55927a29ec22b8a749a7f2efc1ef8bac9a0f190431e856d0fcd2396472864699b31f9c1fd4cd58c7a0fea40fc653103d330e2d188008f3f06d40cd444180c611022e2c1c70f3d125624a85c4816710a4059481f8602207a396c6530e592cf63258b3c81db00ac0764cb3839e32ca219c1c708652d3e1338b4e8f9f194c3e740a18ac20282644c5ef19110a6609382988507196c141468580ca1a12660c473095e0f9c01284b1084132d6040807d010600a401744e9840213a247bc1c711ed10560e38414967b0bfc59e4cb388aa4af2219c1230865324e1a785568353116c0d447dfa44e1f7a3f8c02b0fe132469098c22991f31d45294c6b98d629324aacf1f12aa37fa33cc2c70cf20b2a4fcc9f903d20bba400d227100132365b1897f06022c6a645c30105fa255a644c2970671321e01587e2990b0a5419b417ba0b605ea641c7b3089932067938f191bfd201e3d9843700d11fbe07e89cc8f971f2c40383010fdd31fe9248a22952b2a543234c6f98de24c263ec09707c531ee8c08a5498f3027404f802e98bf317c4984c5798ae29da63ac9b906a62a2a639c34522612f862f58be088d7073c329838d02464af42c8846b14e531c61d791d08f7b071c3de4c6f92820d1c4974c6b93660d4c53f4c65822a045c0174c638ca6193c5454c61824640c262fc94106a6246262eca6306a626b262dc653070d315e49f810d137131560218876980f20346034c538a6214cc0ab84fa89d3016c2744a83950629da628c185107929765318a47135a23d452e4c4f80862dea626c4cf108d31260b28480988f009404b885a8dfb203437e4c43851e0e7a61ec28f066d30e67648cdf1c5e40947664c358bea47d2619cd851abe090c69b4b599a722d625bacd391f123f0c5ba485b8f32216a30ec6530c3930c696885888b4b16942784c2d8c7219142a64c2989c646842d74c278c6a3132612c4b70795308e1b7828f067d30861228d60983f173486c85d2981b13446064c19983233041238cc4983309141248cd4981f0614195836e981b00d48c34c099a6e09246c24c0790560dba5ffcd57048e35b25fcc4ad097216225fac4af1eed02ce01980b295e70dbc14f8b9093bb142411d49d195e627744e8834b13d52fce1248d6c97d708e4456884a97d30a945c84be79a5609146ab4be3825e16a414782f693bb0d0c1a889dc95e70d3c1aa834915e52b365668b1b06962ba25f0c6590c252b361a8834315f12536566897d129a0bf44b14bd9a5a2412c1644acd9f360bec1808acc97ab49f44b94bd3827e050c65a49f98b460bca4f1c9f913c52f36933836e979702548c54b9f973e0dba5e4c095047d2f1e19f85ef13fd13f601f84fc97870a3c1b74bc1811a46a48744bbd853e0ac4082410382063ea25ccc63b17312ec67dc884a973f0a7c19f4b9ba01217342cf8216823f027408f43318a120cc25ccc50d0b452e462fa91a4971b0a9419f816702c612325bdd273015122b600e88ac96eb01841e54331866208ea5b9cdb30b6a36d2187c663061d2d9625685aa96b3074c0ce4b5789d24b5a4f9c59313e5279630389e4969f30340db91f7096e4b5a590c63b065a0bca583c30b02ae1732577c06107892b4644b81c49567167c185814695433e343e64a95a09a1694264488391062ce2548d13f00e92a36020917c948730ac28649ff8be61322472c4b711c927e67ec8c95027e32aa4f2c60d0c8d278e7ec8c9e932735dc2d98d7a92df14748504969865e06141b74967964a263417d8ad492ab)) (q (ReplayFast.packedGroup 6 0xb241a080d701be010c8cc8bc1107a046c02183d92022118432486330c6e3e0c19f8b67099612bc2588eef1b621214229827b019a271c4b78d05104215247fb83870f3a073c3828699029200cc8c388471d1120867308821048a2b7473549c784f603341448e910a92271a748ce61104219c47484a6b8a2e2cda4dac9b514bd271e50e8a2f14d6290454085930a5e271a309c65b200a184a575c82d18424784582496f84f625ba472c331176222b476e88e5047927864168c21160a409469249d5823e1ecc0468b9e929f48745284349929e0d244ea834313c10d261a4834f15d5309604e811f0f662b8a510c0bb017e30945104c4d8066313282bc43b1b61415686f8a54874f0e5c02883a69d1b13842728e8c9f27141c5104f459f262e62798cfc324862092643c197190e3d7272cc6370c7a184a682cf311a0a3d148128e589d2f3a5c592505384f61eea402c04f10092b6e8fb8adb10954146676842519e9413627383c8a097476c5a55049817228843d584af097e43fa7b3c65b0c2614242f58f6681df40dc077883c9623107c1634a738b6a34f23c5c78b1f5127ce53c8a4b14e623d44d849ef94b228945238a61135a27cc53145579622155c4f74ef983d2019c0174e3d9df233b471e90251e051f9e905918f0fcd2f1e04b83e4929f29244d7834514710cce1548bc6812b02548e38333129d3e461ff8b3699133e446444fe98dde3fa44264c7d88f631f2823c01d18492bbe69c8f8915dd31d67f8822486a331d41a8834f142d410e26684d31cc5000e2808002991332242645039981236242d98d8a9843308469d5035838a471c3214eb78d321cc480f90bf23a1358e1228d629d4b13ac1e54711848a3a92347c7110d1d37fe2008a648323029c0c8884096ff37fc7268c1b1d6d28d65268a23149e069c51a4991970e26448e88b7ea0630e843824fc795e6123a7d9c0a7007e3eca240c7ab09012bd645284011269247646888b91192236446b92491149228e451891c92cb2bd44b244e989d2085a6c8cbf921fa36427d7c1d11f8e034a53eca7d0595388e0498cd899671a04005807498bb134488a84f8969f08741ed4b07808a3b4a493c311160d209e41383949067249c41940b5884e02d2001c2430005060e0158fae81eb03d40c14643812a190a29ec30119650f0629e83c095631984558487d8c9e4b2a11bc0c1046d14160de8b4e84d71414135483f83da20fa432c02904f62192235c02904f621f216ac30108d5049609282d490eb079c43a4b9d85fe2e721d0c2ff0741201e0098806960f167c583487383d221ca435c86b18b9149614b83388a47148c29286b29b733b7480b45279c46149a2edc2930b460bd43e885da924f0c044934dab84420f5a68fcd1f1b7210a46d5502f841e09b2816d18503824252815c20b10293c6610d8f1904fd40a676e8646a047088c1eb50219dd609fa80bc31d0c8d399e7338f1882bb057413f4fbd841609fa1b5c65b09120daa135c26b23ed3d3625b85aa9e87082c7c24e15843a472a186c07d042204ac18647f98b461fe25bbc64110291d463a88ee096e30f5c596cc110449239e2328b2c91774aa445d88e7068a231a0aecfbd200e09b204dc15d013524361fc83f70a7a0f22481c8ff08b22406480840508022dda480c91307fe240247fc8ff080a10045b848ff921a0ffc47f4449920611220c5ce151e9a10a47a14181831606043cc4fc189aa3f02804c81107f515962758564a0070a5465a500183ae066a7ffd0ed03e52bbe8ae8aee9ff7196c8084ff991fa241c2008b68916311544584faf900633e237ec1170df9357e24b8d5e9ccb39941eb4e7f9eba312a67cc1bd036e066a669cb1716c20d4c4fa43ed87da0f5a408c0c3102116968e3896a87830f042d24c9b9cfe3ebc67c8c9b19a500b61a3802c9fdb138c13e4b3f8bd22cfa7f2c8fb080a2d827eed25123a1208e89083e68e470a844118c808837106c92087229fb349045ec46c78d8e2112411c82321ed3ee65378a49068e28e27d9c18910813ebe79490011c010c762848335063a25aa6c8c5ed090d345668a8d911b3130d680a90671f2a30d27cec23b13ae08e425f802523e93e6e32c87f10a9930d60b583df052a30d2772c04f09c63b927ccc5b70b7236ea7c9c3dd0b453df687b85f5147d15f628e857c9ee347dc5d845f19722275c2f84ab18b3a46f2450c8a11efa2472450c34f1141282617f8ab092c3089413c89610cca204c2a68795184e30b44478d951b1e3aa4911801d213612245c68f7114121bbc6bf4a099b2a30b433283db093228224b0c9610cca09ec014854d0f2a14cc7c98279014e4a7c62984671f0a25327c9c27b07b611841eb83950795361e5668a47146e0d1c531484d909a361a4b0c22504f62582593c46709452b5e56b82fb164d13ee27d87649f1f0aec1124a33928228cc52a4f8792320bec4d3485989c2216258dcb1b12fe0bec5674f7d86a224a25a6d2071265271647c83011155149e29389c5123a0bfc4f44975969a25d41808b109eef024c1f34e2386aa0d3c4414d65919a235c18088a49413309c6ca8d8f0f2a37ec6b2847b14112e365c6836e913322641a88e2295a30b148e3848c941328240498ad09ee340546fd8d8e9edb464c49b4e2391e20d0c473434b86960d445754a098a9a0f5c0308a088977) (ReplayFast.packedGroup 6 0x238c478891705be22da144c51d14d5069e039875b18b1012618b860d00920ac49598d39034218341388d3900920ad415082b1034e477c8908aec834f183402482b106260c248908c4b06be069c1448d8f13b61e22144d2bf1b1e0f9425b82890e2e0f1c1eb4289a42227ba0d3c35f224209c469c92b305620c4c150830905f20114929900f224e12bc11e8337051239645db892b08a60f345b3845106d6069a144cd39091e4afc1f284870c6642d422983c505110d7e625912104e2086c18982b505620c2417c86191b2a0114929900f224e12b426584af047a34e495f841707ca12041e3845308c212441af41a183a6068408a8117190d0bde5cc82f68c1b012427e8313056a0a84184860d005600fc17c81d9043609c406b883d110e0e7c7c6925d165e027480d8c79032a114c3d980612022119c1eb86330c6e3e0c80484cb095e12c47778feb23ea0d7c5ad83c5878a0ffc7dc460d856201222abcd8f13ae2232222d1bf206d0e6e1cd8e38809702348374049843e01240258445176e0a7c1388313062e0c2422982830c262d1c95f8017004a0a547b383e323be363c30d8461034d11160258049053e0c240ec861301ae471a1cdce7515ba33a2077c1d30735012e1848049053e012c0ec8417216a18d40778203147e414c1ec839b03da035c04f809d10d2471c641806481df012c85a8635082e087c18483170626012414f848f01de4acc5a392bf20a60f64222855710c2368c2fac5f51142116c1a8c35116720d544f445f5991e116c62f455784f625a481c831e888b28844f8844c81df42d4319841703da497c82983d907b6010c8b688e502ca111441b404b80920c4c18b8309043e09c410d829f03b203bc1cd829f01de080c0ec81ed05f2033406b809f013a471c63c804b0aae01840c3815f053a12fc25883e71f063f04726866d19ed155e0f681d9238e31e4025809f040609ec0668ae30bc630945b78fbb1f7e125c23383d71f061cb42659279202e155c60c866d1c4d155e13d8453019a20842ab8549078b09ec1e28a868aaf155c72d8e63085237222abc66d1a010d7e0668e3d06be1ed460c8ab71c750d7e0668a8306be15241e2435f9cf633cc3388e4281df0a7c17c80ef06bd1246248886086bf4afc1af905308c2107c430849113a230d42478d1e8923317c6478c6b0a7a26ac63f8a5486bf2d1c05c92bf08a6414c230828923be275c11c8c35091e3692144c27b05120f141ff8821149224d40d489ae81df076414f80cd01ae497c0778491109a11841e68837083e20f481a88610e4639bc64d40efa4be035c0ec845309220ebc8298461079a20dc41e9035083e446414f82f906be4054247872301de27ca1afcfc1053e0a04066829d097e155c8aa835f0f6a306456e8e3a86bf033464d8a79126e28a451d8a7706be26c22abc29f1de90f1e1e384610795124692f81d920a611841eb8837189d12163d083878c4a486a077c27b1d2e03bc382838518b64aaa077c27b0e62264428a898d16fa2e0c0e78eb68093121402483db176e414a024c21f090a0e1c13882c90092137c0778283257e2d1c05c849081df181c19289e506c60db4306923524be43a4192831706120a0c0778b671fa610f478b8331897e3b9a077c3171f76143454a84671d4a408a024c21f090a0e1c13882c906260c5c18480ef0092076424b92bf168e02e41988fc7213612461f18d8e866334e495981eb06623dc42488825096e12fc3238895177903be0cc849706de037c324848f08c217c40b5843b01dd12161c3821b043e0c4c1848485176e0b242ab92b3019a42d495f8b470c6a02e42fa844d138e122c1f18804938f03342478473100925be5c183ff16d525a613d82891b46208422d893d0a2625022fad05307b22d1c51080cd1009155e06b80df008621dc0cc923524be4464472813113aa18cc85a4485870e086c138821f05920c4c18b83090aae0f342fa8363064a27945b3848491cb010c43b883c890b0f3422980cd03b211841418beb0e5a3d4424281a784f6208451a81a707fe29ec50e8a8705aa24f20d3ca691472289c0d38a66904329d41ff8a64900b35246d48da7194e2014699472d9f4e2d947a945f588a60b2417c80cd03b2118424b86491ea24acc95f8b470bea02e484d909f0472121413d8289078a0ffc5378a69149224d45328a670aee1cb22fac36f091e2e442f885f51ee212442b18f4d0c8d192606b819911ca3f1a2abc317019a40dc30d83a508ce3d4400a92bf095e10bc16b823d15d609ec4da43c584f629d45288a2f127a2a242c981cf0aee44da1c3cffb070e09c410f82c906260c241e2855716b219241ed8d392566076480884610c662dd45cf84b71ee119261e6841680cb019409845578592105c23083cd1f82037c06b855702de3edc032813101fa32045bf455784f60dbc92f9119026220f40b5841d19020fbc4f943c5870e087c16483c50aae012469c92b303b2105c5778f31086e2ef22abc3c5070e4afc16b43c5870e087c1648313062e40dc13d83412022105c3248637104205348cc818512d2004c57983c51fa63b9c25b83c9086e32042ab43c5878a10dc640904a904320f421f8466870f3fec1c34485960a278461084cd0a92211a1c3c21b04e2087c189831706120be48299023070e34e41ec92bf168e11848248da4870f))))) (q (q (q (ReplayFast.packedGroup 6 0x468c364824d0b5e09fc1678745034910c67018d230862377c13d867f808645f2218c431197e09ec01485450cfe08646e58e1b048a1ab47038e0d1a46019c0478043224600ba33fc431197e19fc6e5882b1c3519fe69184dd201a3832218c43120e6380a27cc03d0c3610c670183d3079e386470384f90eaa1c3c3728223043a37b46e9867f0862211421788871c2513e670d8e03079e381c27082211b960f4c70c84d109f216e41118dec910f107c167800690ab00e463348539ba6138c3ae8faa904b134401a804f24422094600482b9ba6138c42a8faa904b1adc2028ac886bf0d7c54a480580d220aa2afc55f20ad1cb680382f084db300c1368b2e856b20144ce412b82560bba136c2b505723f4415a826d04421cb413f426d807e09b4052462b95b20bec594453792b231ba136c0291006023429b863d04d914de0468029100614dc136c21904d914de046801d031220840bf80291006071415582b5057e190431b82630a6e4ac417886fd03fa10ec2b6862a904318e40dc8893094120165ca82ff15c11fbe13d8f0f12651f5669d8d691b121f546d6419ba2a62f240cd45358a6a392a135c3f504d60fda3f2c25b04491f860dd81bf17611f6e04183da8fb30c945ec47d78dfa48523dac2491a851dd62a48e348e3b0ffc1a44233838e48da042c08504660a3c320863d2459175626487d1046d170e45687b88af7170c233454b8aa215ea29cc583062e376a162c3170ba1021601280150466205203bc6891fe101d60fb813b0baa01da003cd6b010a378c03a8e2d1d8a1c7473684e3000e337426882c51d6a14e42a284f70eba1afc124916e8a733b140038cdd010a378c03a8e2d0e3a39b401a82c51d6a00fc02787b509a214e41268fed048645f474c4539800e01d438e87b504fe0c4c11240cb832a3f3a042c0751c5a3b1438e8e6d000e337402784d1182a138c88690c10d0e1ad435b813d0dca3de484484f70cde164c2a5877480bb00f402e400780ea38b43eb8d6b006e378c75d800100621ed4014871d1cda3b1427184d11876152427b87550e1e1b94003824d00ba3af41d98ec107d6023c5f280cb0a720624550405d80ba0f3c04247d78e3a39b476284e300ea38b4268854922891ed63da80dd1ad51ed6762871d1cda033403a8e2d09a22b7466e46ad89a21ab48b7471d9ad601d438e821b05851e4e65986bc8e3b086c03a82c7058b064c61d8f1080eb35ac16287450e3a087c75980dd00e90b1610f82c503fa403c75d478589c616c437287551f551c7638e8de30442087c759807599ba00cc09d82191d8a39b4271804f00ea1d6c7d5473f843e0884396c2190e470eb44b0471d9eb63b0a375c0d90fc9124613d84908d9b140475646c58c6a1f82361c6c31df91ae626a86b88c3f454c30f46c38492393234bc58308cd19c6106827e8cdb09fc317c261044918ae0f3827f04323a6a30fcbcb0339172e82b81c48b2f21b43084595941616e42db8e628b17224466b45359c92109c6e04399873218ba249c5490cda34ea1f9c3f3074910d636285ca875f11943a18b0b101508be3778fe11099081e0ca871c81cf11d43f74087923226b40438383040e269433889b30a6a230c07386971371039e334854c810f26b44d586c30ce226cc117856f0bee26e42c588b90cc214d404385ff0a9a26da043c671136608bc2b789ab0bee26e42328785010e1b0c0e781230e0a1a64398901f086a01ac1d783d8810f1b0c10389a50ce226cc117856f0bee26e42c588b9015e073c1bc812309261f6c3eb861f0c5616542cb873f0e0a1c24380869903621b643b98257010e1c8c0e7812322b6407c073806d00de2f1484446c38ce226cc117856f0bee26e417c8f870b3e1d0c4d645f7839e11642c88301226d0dfe33092df06fe46fc7e9901116ce11e47f885f7109e0cb4397422f8ce226cc11789b91362081c4d2853d135609e434bc9b70a521cb22c5d1bf135908be18b89ad045711942e842078ce226cc13789ab040e14f44d8420793720c5c4d689b908ca1e4c13888b904de26ac0e786711366048c3ec87430ba21e342c5859b134e2c2c2c18157040e26c44dd806b08ae193c0a587b520661a5c11a83410dd646c46444207937226ac12681230fb2160c0ab89b109fe115c7768ce500da1ed418d82351d3e08bc36686c31ef2081c11584a48f6b26ec4d589a906de0d1c7654793935a09bc4d582f906023e1c3a389b88f0b19c44d9872388ae26c2338c723136e19944d68461216a22e429a85cb0ce11c8e29a89ad1386172e23083b70f26214c1fd4535935a18dc48c85cb136214d445c90b508c21c8c4d945358a6a19c620089ae8b9719043ec89b90ce21194298853302ae172a338c9b7137246fc45c8535080626ba29ac6c5123214d44db89b30ce21e144dc47238a7a1c8a3c2c521136214f439646718a6a150433846c5876e1b12396c591092619444d589b1034a0d04880835d137626a42bb85df219a1e12391c27713551b1631b864108c22382338d1bf118609fa336c249248d192684390288c1b36643008d7e8b7734341228d0889af2e2c80e449189222942259c4d71ffd124613d85bb145d121e1ba80af09650ff624590b6878b065c8b34065887e0192065c05701950f067468e871e650dae5a883fd037a06dc0e086c516ad0d7e1e085ec85bf) (q (ReplayFast.packedGroup 6 0xe7e015859f109e2e2447782130b0a15fc4ff42ed800a3d5410e821b038a038c87487dd0e1a0e74912808d096e12bc25f887325ae027c17382ed073e191c2d7865b107116be30586610b1115f669e82491b151556002874489cb0a0430b43818b2a2c04719437d86fa2af44a882fd11110df656b898e8207040c77c41bf8b6a10c202dc4e31f5500160df805b0c3600120e1c75722b506fe6168005007a010c7c490dc837320cc4b2898880b7001431c81b909460f4c1e6837d0c8a070c1c0854d037e437402d80cd168e0be410f882121d23d4c88282c9099643e427241bf8c7200140dc84a307a606fc02dc00500b60804211c3ad044906fe31c80050372128c322854d08c20f4c1e684a10c7e070c0df82f905620acc10f90dd019a2d1c8788a111ef63d4c7d39119099647d421184e589ca2ff45d38bf70a922f748c344e580b62e9456e86c109ca2eec5d58bb50d6a138c1cc454b88ae2e4a288c5af245e228a272cbb904463102234c5b518b1091e12482471b79117e02781710b661d6c3f4440d886e1032209c0411e0d1036348802508191026114917286f7072c89941a780a2069a0c8c877107a0642194cbbf07be3f7a007c6cb0dc2154c0074259872e1cda128c041015107e60fc82490e2107e671282471c7107d6113901482eb49541bd4113813a05fc3e0883c822314a412c410f82a605d202ac055075a34ea02ac0711b6e01546d680e599823e0c00a8017132d015602a8d2100e203946dd8f75007a04446d98427195e00dc0878a2a82233dd401e8caf081200dc26a81ef0886367c0288c151af60acc6c482a31ad21f54001831b175a3582087c0eb0d6a1af43908693228204ec6bd82b3054636246b48003021e26fc6b040e580aa348401b8db709aa07bc0388113085211a45df8c210e921af435d86930eda3e943468dc480ab36dc03880452016494c8078dbb095a12bc6608dad065235a407880e5032e04446cf80551b660f4c1588caf1af600d412886e3059a35448908c4b1b7e085a02ac1111b3e01148058db724a6403c0388cc1065235a46d68dbb00aa109486d87290d7e1e8a088cdb700e2494c8058dbb008a403c6608dad065203940cb8d6901e2154425783cf079a32bc6d98035084a044420984691045044626a87290e421afc3b5811103e903966b484d51b1218040018d611a7e3e5484983cd079e36cc65780e521a607e2001c4d500050ca60f782a71b1209240388db7095e12c415382a11b1236ec300832901ee36b46db84350232122c80d8a79150a102c53f43299f2a0f844e49015161a248c3c4848b18f501561cb84d503de077c03885110492308422f8d891f2a3f7c6a883eb0652139402a8d690aa61aba22fc8091841104601b88310f26438a088c51d1b8903962128dc480e33c4c6d390371e26369c79f85d5220a3d0408880e51c1601c40b78eff0c020eb47d38e550492453479c84111e7a117610190648823369c2ea842b14f103960158043032a123c20880e5014d10460ca804318ee126408c921501ae446a088cf131b4e3cfc021819900e2496c70540e5a16a44b4625863302c901c67898da7220a3d0426985d508223cf421580e5019a09ec1f783ad206e3954041803703ea340435e813d0d26044403844119e26369c79f91051e8217540218c770c360eb47d3848f1caa118424c846902263ce423b8db11fce070441e911a8227134c2a8842907621ca439086bf0ed615f43a440e59e26214c78980431e7e03941228249231245f475340e5806e3c4c79f91051e8210ac26981f50d7a1a4c39d84111e723e9c22e85b71dc6117c0b7811301ca122c210445fa2363f9c217845f027a088c680445da20a3d0426981f50d7a1cec2aa8ebf083e10bc22e44118d761db435e80370aa210442a545d59e7e224c79f8f1318aa17541928fd3019a44147a084d318ee037406f80d7107a1a144f283ad05920b2c8e382e30c251a1668086851e5a3f2c429c3ad1ca917567898f3f220a17548c48e588bab1c5480d91051e82010c63b911b01464bbc207865b139a3fe479c84290232382a010c01d00410c461888852804f009c2ea47e1837a1f8245cc1c31f2522a64108fb2863b18cc18e47dd90421f722f4c65b0bd122860b18c848c8703fc32142378a7608da3e2c18910421f1244acad10595049609290b291230e0473c487583f621d22edc1ed0bb514960158524900f27747ce437b86f63d1a08fc1d3023d00860108806863b18f418e433980560ce2446c8a118bd1b1e36390f4910f10142008b408bd317a48dd48538b3e1eb2415c31718a51d163dc823c8d930f9c71183e08b5f071c0e481cb11510b5653289371496286c53b82d514e113e61228ea2877319941dc43bb8776062a248cfd7163a1432218ce03086213e465f44319a4610c42a48e1a88630eb470d849108621b240358dcb044a010c2d783cd1c0e303406680a5011e3832218ce1b08621b2610f821b1056372a218ce191c3610c46f685d10b72050c4cf45af8752011c2578dcb0e1a09146ef44918862297c70d84310922381c1e68e190b5e372c10f8ded028624f22d7d16f1056134435b8f7925c6086c6f644919c3610c43568dcb043e08646f68dd30d9209dc49e849114a20c0416684a51efe16ba364ce1b0d5a372c10c8dd3043e37b421884cd10a6) (ReplayFast.packedGroup 6 0x12c425a82ed0baa0e5489181ad18910bb60b080d701be02741768f6919aa1202045c043246a029c054925f22da035c06f808b12a631242b382ec8e931d240c78826888716bc11244378c6e0fe209bc3cd008e110c81b83a50c3604dc92987691ea212b400983c9086e34d46d68ca90a9236bc88686b71d3a3de46a584a50b6a086c6ba49b384c608924d8c8a7080206e21a8c351191d257e0198ca09297252c4af49879bba09146e349039206008e0118987080222ca4d7cb9905e126b678e87ea866b0cd411f488b9a2237946f59105075a0b2c5088de68ccf0d8c445417b82f6407208fc043011e019c27781e922da029408f880d01be2884138887281870eb43b482cb201e12b425784b1102609cc11280c3161a085c84c801d1691030e1658c27201e12bc92983d3008a2e24161866704f600a413982250f5a08ec17388a923be41dc4198093018635cc4d5cd651353100449aca6d126a0c0452449a783a20734498472d9f520f2c275872c9297252c1808a0892bf257c57849a5891a284a4cec187013e02743e0871084231814304832e82570844095462782a208a43134997844616ba40dd09f06c2310a063c3f9018e206a491c369124520c62e8898e8823133c20847278b6600dc4188c370d7612a43b6872680b3015c02c883c932309ec4e5892505f6279a391c723044926267da87aa930b325c1248ca088ef11dc60548df806a28f21e1c2c706c21aba06dd17b0072237c8ce80db078508c60a8814f0461150e1388542930310f4410496b84ba08e24b4d1532215047e06b811e8f9309ec01487c892cb3dd400b910e92572d9c49547d1849a0a1c3e8477b84be4952243c50d0ef501e603c848692c301e486646ab80f21aaa0d8c079036118c603c86308ea701e43a9474d80f21d322cbc6570b2d25661e9925292a301648424871862e21c24a3c1b320791f162e6886d0b3e38aa2f6c24522dd11de23b9084833b122c0b081d7033911de02c80570f8911d60c9925c86d711dc176435f8ef60d7c23c85ed08ea13bc1b545cf88c619842e74797817e047c5fd436b8f2e0daa33dc8130cf524ae849827e923318f44ed83f891bb15bc3b042e185c2239446e840508022aa45c78aa485c32464495895911ca23740e88aab0ca6254448c8a9d071a1c143bc87310d32251c2a28aa5086a2a9c22c85f723a216fc80f84cf1f020b824acc8e5080223724a8c9191556251c180892a92332464472827e92332464554492b84f22a5a48cc1a506d2286c28a8aac91cb09c447291bf153923964958a9d128e2464555830104f62aa432a81cf019a0ffc1c688e50e0a116409186990e62456c0a591d100661a0a495ca9d1556251c48c830104f62aa432a81cf071a1c143bc85bf07fe239248cc27704e22a5a472c8e5086a09c455248e584e22a9a341c2e100a21a0a470c7b51a490eee131827e8317062c1dd8e0f086114fe13f853f205d1c3613f8309205911468bd822482271c342284005800a044a0c8c005032122ee0028f0c8abf00142af435f800a0d7a3ebc0050fad228e00292148b8700142e14895800a311a3ecc0050fb1081e0028206830300140c047b9800a1ee2073c00501cd1bae00286ea911300145f84649800a19220d0c005034121a6002904c86d700141b5485b800a2b6a04ac0050129106e002841a90a700145f5484b800a36e2420c00518d11bf600286fc907b001473f4839800a3f6241bc0051abd20ce0028f5c8b4b00142d2482f800a21a2413c00510810c76002831c9047001444a4821800a3c5a402c0051be91f5600291c6823f001408f401b800a006a3e6c0051f6d141e00285068f3300146fd4793800a37623bdc00515291dae0028c308eaf001442d4749800a31423a2c00513c91cee0028b7a8e6f00145ab4729800a3d52390c005104d1c46002883c80c3001403044e7800a139a0d1c005034511f6002847c8e1b00144e646e3800a212a357c00512d51a4e00290ac8c8f00149394563800a158a321c00525ad172e002915c8aff00146ad40fd800a03f2262c0050f990f0e0028798873f00143bd439d800a3e32197c0050c8d071600281c485db00142e5424f800a05fc632818900c107ae002808d0d2607ac3f28225227608e425b824f073e085c03182ed02be209a176d13b096e49741e186430581093e89d84b7011a08e41ce8edd065e0d741b083c325be093c26281b503820bb21e1c005042e4b5c06f8bde83d7441435783db03d50d2e1a58afb06862c8a0f5c219055a010415d83c3151a02340f5827101ae08e457681bb10090f0e34986af055a15fc15d8a8d011a09c406b913b04722bb483784b7238620bc1e146af800a023476e869303460e741388a8c8d2702345fc912522a608f43f281fb057619ac0af8f968d230ae48304241800a1ee4120464593a21912346c1cf13091a1680a87bf20d219160438c7320a918fe0e391ce8c730c049494049800a020c02446178b02161c264461393b2101445d460b98223e84803433386660dba164c981059109ae84989d704d50e666898df11bde0e642eac04318cd0e666898df11bde37dc06e80e5220a32dc6f9843109a617546e68df90a92138c8d184f7049a1d544eb83991bad17560028def1be237dc68991050056023c02188e50f821ecc10c8063106e0b222d7c0050091))) (q (q (ReplayFast.packedGroup 6 0x73c092901b151229d40bb834714820c1c543830108b615dc89b859323de28ba183c12503ae118c33b4177824a406c544864f039e0e2c38287030ef21d9c0bb8307150e19841fe8a8111ba180a183c3010f42116c1c34177824a406c544864f039e0e2c38187670e0a1de42298463150e0c042424125810e0dec544812514a2253c80e87090d4e29d48f88086824b0dec5448087060e3f441a0835d148205440bb8a2f024a1bec35384c714e905de04383071fa20d74520815106f62a242ef8341038e0c5454385cf14ea09dc2b782bd021a131c83d88d502ee222c35082cf0c4209bc36c877314390c561bd8a890c7e021a183c37b1512021c1838315145e2a1c31fd24914e904960928fa886f70dec2c1876086f729d45438087021a116c3d88a2f05fe18fc34c870506f60c9c52847b18cb62a1c3d8808704d2248c528924b035109a62f591d523a61854197816704d118fe17f863e8f63021c2d4859d145e2a1c09082ff064e29441bd87050d321ef453a412585020a3c85c8a4081e33f540ee80f10249174e1f78a7507de144c53c41f79016174a0eac8b3116e1454452419f89c213440fb41619fa207540b087b10146067a390c0cf103d172604583d6898b46dc1a9905c896716cc25940a3965e065483b8721032a06247e784a10c6e028c044808d2215028e04585c9014606240c9802b02fe0454262824f185d1c8606e82b70b5d17262e4819503121282051c1950e42027483b81951f9e028a390c193005605fc01f87b30e423192413c6350941028e0ca8189007e22a48be81c1014612822d2c5a514251f7e10f91de8eb7304c3ad91108e371c6c6cf43bfa2c21f7a096c12d077d11a6267846884b3078412c40e78c66039a313c25b111112f600a8626842b12f410a41598caa0562048c09112d518e60e786388fc306cc3f04095837a02523ebc2b9057610c22b4d09902be15a419b461f8c3e066a3e4c85b03891dbe1a08fe88e331c646c845ef81262252073c63d01cd06860d091748a4b17bc292434b86963ee22afc1c10abd02560d980948ebf0a3c177432d86de0cb416341818302312a0fbd10703ed1d261a081a48e8b311494f46cd960a2f9c09d85ba8d5b3a746a1462d811a49c2313c025011a20522ecc0dd014d07360e881cd12d915d6325857702510b9633085d8842b12b425b82151e29099e1728267038915ce76d80d48acf13642b087c88a87355c697451f8db21bcc3134509802e004c184813089f722b40e241039f0a040c8fe44f587c2411c1f144b585d2089219ac50906690f06329865114a10a16466840514a109ae2b785ae831b41cc04184b5031a0f4c59780a6831b41cc1e98223129213642e8889b09ba12bc25a83cf01060f048ef826b1202309c40992eb050a3f6c11e818d224112d61108223007a3dd416544499eea17421e0d073079e0f4c01e8221044608747ba82cb11361744041802b05863b4c07b83c1165e075c834929f1fb618b431b84492012240a1e0c3c11e0a317471f44819b1211761248d3a888304fc8714411827a10ac20843a98d561b7412b42ed836a07047b088a282bb3c640ae42e38e3a227a14ec0a9115a1cea06acd771dc23b5406a85d50752020c1ec83db053a08946bb811f1dc10a7604183db1dda339406a80cd043239cc2668549108e00cc0efd00f111506b65c081531925056e01b918c82b3194c3278b9681e72c3c20088e8818702743e087cc8117010c07980c302b206b411190370116056c0e08b6f036a00ac1848461072a1f5a0adc1ad02b2030c07980431eea022c7a984b10612056c0ef88a90591077e150829d03ae2e8a0adc1d702b506b606e80c300863dd42d741598186010c7ba82230b5e030c02180f30e9207041c78199031e3d4c257836120ee128431b8968818703cc02181591eea06b427d80c2835b05640218f530ed20eb47ba80f30596062404584b1035a45f47e784a10c6a18cc31b90990e1a2c320d6c0dd01e6027406f815900560eb40218f75059605fc6328729044905661d680f30086064c0c7874903823d4c3b48f7509620d8416387d5053a0b1c07ac2e7044903ce1d680431e0e029c06e80df206e022c2308fcf09423fec3198f7501e6466492f91190e76308c09840f381ba16bc76940a38c6e442a045c08b02b21264247804301e63d4c25784ad1f4e3dd41d68137014646242f1873b223209ec07a85430e8903d622084428147010c3c485eb01ea028c4208089035905660cc819501163d4c2578ee709963e9c0218f75075a40dc09b846508ba406c0ef8159006e00cc66541df873201c42a48dc31976077c70241599dce010c0ac8f0100e2152472b8f2f1a06077e12486ac82b305bc77381df0ede10a40ac8e3a83bf0b8c0ef80710a920bb43008efa85db24245c2840116aa2db2171c27b05c6152403842e39df6180454482491ca5077e8be81df0d6a1d543af80710d9a152479584e109ea15dc28f8c19221a394a0efc0710d9a1524795839709c20b8c0f186b303be38a2171c5750ae6245c5cb840116aa2de207ac5af0595022e045848b01e906b616582c90faa0b8c14e40f5814e010c045887701160eb40218f7501e6446406f90370e2203d4394846102620b9417382c681eb010c7ba83ad088503ce08c80f5180603cc388408ba06e022c02181371ea6) (ReplayFast.packedGroup 6 0x2bc0588a9a8dff1cac6cb46fb89de019c1e346e783f61eb2367cb2315a60bec4c546898d12401a35cc2fb21650b6e86582da8d5b05440d84427884e1094218469b957e3c822bdc57b1c951a2e7c2841f21063f9a341c51500d919de13d91ad0a2a2c6a210cd350aa2078c693436b86d6108233ac82d160a1a0c610467384320bc21e0c6550782294a0d3cc21099a069a31fca5713da493c59d46218f4a34920d3cc21160a20b48128a73034d180e23083b88bf7079440681c48a032edc7ad44a7899a129c35c4207808a403c0ca84af091e3d6c85a8207225a312c3198eef02c9003e280800e8be71d942b38d1683bf316c38287790f9d02d66b98c9f1af203940ef8d75016a35c22bdcdc108563942121c2fb139d003e121800e8ae344448c38755080226f22adc405114d142e16582c706ba43da26bc2711821131e06a888b084e10ac77444c589d200bc01e82248957142c23f449b833206541604455932a11544cf4495916222d221ec4c712fd0dc687e85890ab611321aaced1011e35ba1a7c7bf14f90c9e5e9887882872c1455d814317cd091e06483f8846709246634213848e0e620d6c08f17a1056e0ad8dc082b3240401183ff080a0c04475414f84f6101c28b883482673f3c3078fd082170d8c5f041099afe3b9c77840799f9a0b82036c12500da0c5c5a584650f6e0dc2036c98d0426280c09281ad06aa2e0c03c8b2506020424036817a821305644838b250f4e1c243458213140607243c381ab098901b64c68213140604240858125035a01e41198159120e2c943d387050ef21bb4398870b17060c04325887b10fe01b409e8133169612ac5be843508c22da406a84950612053c56a86730dce2e72119c159120e2c943d387090d4e084c40c8a0280f306b44c68213140604941aa8159120e07240d2835d04de2bf417081510bbe40fc05780790df61a9c345817302661e1a0d6cb85170626340d68327164906b65c2865b024a194c0d6849b024a194c1098a03069e0564483927b0e120c041b981c908a62d2c2308b7d02461c840d88153046506b61098a03091206b21d8c7050e161a6439887790866466c02884aa8467056448381d122661c143bc87310d32194c858812323a217dc2df8149099e0ec48799110842729d480d83ee82b329d408e901b06e10476109843d140604745be81591696020c4c691bf176e2e0c5c291b70e0a1cc463883d882b3263408e8b7d0246280c0e38b4b08a604941a783850f3a1c1434c87790292042c8df8b830ca603342fb84330b7e133c8c3411d94062d2c2308343237e10d45db848f16d22e141a9898d038e2e0c5d087090d4e42ec38086d90e0a1bb4472852f02b221fc8528675044e08042b88afd0712135c1198961021604722b8cb831696020c4c6901517220a043378ad51f0a11ae15985ae8427084c21ec2771649084e1c18212840f02fc0ec8207114600ec95f437f887a15ea109c21312cd0d0e23084168427263417c88e504ee2c9418381cf06022e0c235821314060dfc5b4834315662e121a1c87d102e1c0457e86d9051e19d4100872e842726341808b83039e0be4109901b15fa2e141a1822910fa1c0436c86f304a60c8c10082810e5d11ae4c68277164a0c045c181cf060e239417c81ab016e2da41bf8a030426406c57e8b85068608a42ef908f10f90dfe1838277164a167c8b0898d039e23942358ab30fce2e1443e87010de640fc57e91e906fd14ae8c787d08957193c1b985bf23a217dc2c884cf222213842b887551ef21c3c35984ab0e9614ac3a945dd91ae229429e88d28b934abc043459d9a5a1ab46c445759b6634dc74e8d4c8a8f16cc3f444c792c6135c4ad448580460a1447e88ff0a7a2402237c5c907b111b62a385fb0ea5118e5f4836e83ef198c0fb444b81463fca219c1cf1fba44ca1fec2910209016602c9084870f365463e8d8e86f7443c58843199ac634f218ac4e309c23a2a185cc3d0c8908b65af8301162d049652f8161024a29ec49e8a75045a294418b84570e8611942cf86cf01a90c1e0b091bf14bd08b60b088c314bd0586543893d14ea049453d853d14a21644080810d08ae071c091816108660524205869b15021df448d92e11511058649e8a75024a29ec29e8a510202071c17c8fd106820da41ae8a890aea2902094c64b025104060438101150e05849618a5082c329d4043816120362a240808a8705f224f417d8a2f042629041a3864f039e0e2c38486ff024a29ec330878321362a02109c361109e0a3c91482131eb217cc4934161927a073c043812514f6048c1168a890c9e05841c687090dfe29d46aa81c3020e00b4520836104062a042ee840b08d900b62ef802c845b406c04341618ade24f40e78101150e021c0928a7b0246193c1c687050e121cc437f816114ea355424581c31502041c214846f0bae2904517830b101d05860808a87010e075c0f84101824a29ec49e822d010e040433482f925610406043810109160d9c0b04101810e406c5448a81020215dc53a4101810e19a42258a2f20362a24325812514f624f422c81010efa1ccc2eb8a74845b294429e8a74824b049449e41778602048411687cf0d1a429c626915a824b05dc52f81250b3a0c643a1412582ee049452f84610cd229d45438307089628ba183c45b05fe0c4c06a417794a2)) (q (ReplayFast.packedGroup 6 0x32441858ec685bb01ec141865b096a20120c6c18d203649741288a12831b276c076848b24ba094464882c081db3b9c261899d091d038613b807b04e20364523809714c24b0476b8ed1133a275c043861d146e0a3c30a8b9114b903761ff893481b309dc03f808380f6076407180bb1f864acc96083d707b60f1c25684b709de3c7a03fc0971add01ee1118083203601ec0ec81f10cc201fc06c822111464aec3338ab30b49020e041905280f7020c13b809700f603746b7407b80d609dc07080dd00f50386041809701ba03844ac80d481c3114c06c80e1073a00f41108083242204641e28bf280f7020c04b807b1116088413d80ed02de063452f87f3148e29841e087ed0756132c26c80831266073c1c587050dda207c52d821d0dd63e1408d8a2520660b7422d8c1b0b29063611082710106025c5f383ab095e13640be823a81db020c110809700f60634076827121ca0eac5f382c7095e47b2076c083012e1724445407b80f603841a0802b007a088404180ed109a1bbc3fa85eb067a43940be434ba4ba0274127846e840f34b4720834b005644141c38501040d0e1e72280b3069638fc0c68cc507320b2c22f821b1c390d2e0458d2c8643088c05b407180e20152059cd891dee02cc038c5d500e102ce77b818d19e60c8402180711e120d2c04580e51eea3c0c78584d3070e0e640248ecd113602ca1c3cef70642022c784802b176e081a1a5cef7206e0c8602a8ef68557197c13d802910561532143c23b073e0dba12ac73f17cd08f61a08645111a23bc2938a308453114c4f74183889e060a05bc22920e608a4332854d043a309c05b92e9044209e413d83d31fb64a7c97581b3036a2ea417a80a7136235cc07292771f2a1e642bc912117ce24742638dfe845308a411e86650a9a14c47af8c271026118423292e904f209ec040825522ee029c42a913b06aa406c83b81991de245e41a584011132359212ac6651b1e36541c3888f07ca1e6424c9169091217bc648830b1afd08f611492e90cca09ec7ed929f25d606d403e8c2707aa029c1dc8d8f089a11cc3cc422984f6447c332827b1b1e45ec754418381aa2f9c6d041678052254c80c8bde818b028c92e40c1827a3b9205bc65f183d025e060894d05f2210c8cb81430a5208f40c18c8d2036031406d8097059a258c4ef81c715d208a40a880b705020c8437b86f90e621b7412a90a504021b1c7c291d1162502de1148fa902562c4c09180b7161e058c05788e9064a2d9c7f883c909d60bc20b1c379075102de1bc80b7236a1b7435540c5830632344a682f9051e3dbc1b19263025606ec0b38163209e03144d241838982050e191928a81b71bbc80d8acc818b0be44a680c50556086417740c5818a036c27e871081b7060c06d8143232d08f604b8b188287253417c91df054e025c7d4896308ce050a0c1c2f901b60314060894d13ae060c21e81d3050e12bc890823c887b275c2aa84af050f1ce46c7418381ae037c02589ad0fb9036e062807f00f6253417c821d01b21bac07082ef1c5e228a062c0c1064609fa060c94d241a082c126828705f2060c062822503fa07ec3e880c11985031617c894d030610f4105847f01b6213c11f80c488ff09c48bd443d84160824138824d050e172c1128951007646143af81e50c8242548bd823e8307253417c820b041209c47a18323096e08dc0c1822d044a25445f78477232e0bbc3af82a7055e3cec2be84810b6a425a116c48d055604aa0c1c94d041608dc17c8209049a0a1c0c182250dce1234228812b055a1b141164183929a082c11b82f904e23d0c110919701b608b48eb901b0d2e422c55c8c08818b0be44a6824d087a465c105820904e23d0c290853b08fe40ac06281fb044a421475780db045a060c55c872e8a430be44a6824d087a0a1c8cb82711e86082c37980db045a148480d86ef073204fc397822503fa07ec661472f8442422c8eb869718651bce105820904e2093414385cb044a421401d8b7722c1172e0fe82ab1e2908b61168521812e258a116c323045a3234260c515232d036e17c894d04160824126843d04e2114406d8225234e00f48b0812b00ae1904147909517ea08fa06dc2f9129a082c90682711e86036a228c48d054a04aa06dc2f9129a08244ba846715723f9c3c782bb044a036c6c9443d85f22534143920d04e2082c8bd80c1087a1f42060c94d04160be4138917b010a0054104902b1fbe08dc060801d241a3d0c260845103fa009c278890d1e39114617c84508983168c21ec1fd04490c8e13d809725d203ca04bc373129a0be404b85cb0602194c4bf872f11561ccc4ad83470bbe130438086f30e9a25147a1876112ee0a042c8843d1d620c8c4b0891f12f2089c290909b0c6a40b23a6c6d9129a0be4057876512f614a4088874d040216447c289768ecb4ba44b991b5232d1cce2e58301012e1cbc455897f129a0be48f4828f0ec2210c39991968ec3082c17782f1036a18d459347338f4e1c0436c830105f214544bd92e9184e25cc5d782f08e5f0c043f745cb812e2d8c2e588f904f6144c5af45cb92fa1014200822d25d22d0a04bc65b129a0be439789c51ff62edc19281d90506119c7c2878b0b5204bc96a832f0b963f4c05f809712311cbe397840525151cbe32d879508022f52395c36d1f351c863c5894c8163) (ReplayFast.packedGroup 6 0x25ec0a191dd021a14f40e18b5302422b2c8f4838915ed04ae0958b61029b02b41b48fd0824f02b4093814306ce3f42093cb5f00da02b44bd91dd20362d842bb80d508ce05347e88b17039e44dc0938593068e2b2c8f48af6829b25ec8ee901b16c22d7c1a0812706ce2c5a093c06d0aee25ec62d81cf226e1c0c31287670f4102b618b8b5f015a01b40938b17029a0db44fa8a5f24ae25ea0a6c0ad05660a7c5af806d16c215dc00382b1086203a417c8341024e2c5c62d87050ef2218c4338a5f12f6477448d81df0b1e163428785190d620a2a093c0ad06d204ac5b040ad824e25ec18b8b5f015a2d8480d89f500da495c09240ad815a049e1898b16815b01b44bd821f05f2073c327838d0e0a1c0438186d90ece049c0eb831716be477429e83a108e22d4c5658af7051e04bc0af8be3117a4274100822704ce02b41298a9e8273073c1d891328257147452f4127839e193c2fc838319a60e2c38486a713ea47c403641058106038c07ec07b0449038e03d80e323be4acc69c82710b5e0a8c0ec87c881c701ec9598d39034209dc13885af054609ec092807b1a724acc0ec87c9066e02f403d92bf04f61c7409240bd8a9202ca041c02b09ae0c24015807b017a038c03d92b30056135c9008d390342020c05483cd09b22edc2c440e380f600ac8df80bda57e4b52015c21b017a01ec69c92b303b22d1c7b287290172038c08280fd237e020c01582c120160b0a015c02b05220ba40178045059629f419282111ff504163e4828f0dc503f603d8fd1256634e40d0827b019a03f404b8fd115660c2c8ef80b30a920492071c07b03b2086c7e88d390e523d945a392b30342033410b8505096e13b407180fd23be3f445a640fd845e30e2071c07b168e02e47e892bf04f61d0c8ef8125080e3d5c34283e91ae502f610d80bd095a01ec69c81d91eca190c50a80d8817b01ec9598d390342136405484d9132d02a658382ca804309c405e80df008202a401081e7064a0d8c1b681fd21d23fec32d8fa30c0e121c14e40bd83b201ec69c92b30042079c07180bb017209dc10f82b905760a941928363091a07f40488105017a06346b7865b004203f43038ffa81fb18440728d72817b195c44e859710da4b742b18a428153087c10c812701ae079c02080c3054a3c1c054808f03fa26ba010c0fd00f62d1c15d80fd0042087c13b80bb017a07f40fd818d10da04ac5c689d70eb104ae1d6807b01fa4acc15c82a51a7202e405d848d020a2d6405f912f1b1d03f6152804101ae079c13b812b06360dbc061819901be008407e81f1080d03f60f3827700420aec02080d701be0ae4095831b06de06640c280c301fa147404e807b146604e42bf846f163504e613d8c8107dd04ae06f80d70082008413b81e7025606641b080c303e2252a095c2bb0042087c13b827b068207bc1b7812b0376053409c81530826118c5e6819110da145441a415384f625c451989a11252255c7f782fd0e06268c369886d2476092a09cc12b029a06ec06b802104ee09ec1a081ef027228cc1218271038e054c113804b04961b3c36886d50db21c1c85282dd1531054e13b802104860ae415d821f0682118c5e681ed10da0b3c0a982b4829b06ec020821f04ee3c1c5e6863b0ce504e613b81390826118a09cc02104ee09ec09c814d1322054c59982fb15bd053609c8277004205340a98515149e0bec516414d8a2a021a09cc277057200841a0813902e61f5a095c27706de0ae40208021043e0d040f38711029a05ac60381b9025604e43eb82cf02e708f413d81c702e61a8c381901d05a6288c28a8ac085a7071c0b986a10e7a1aa413d82d320262cca169c64d06ee11b42a482d31bc10b3e13d82190486071c0b986a30e060b7459b8ac30a9237841678dd085bb0bec7f18ae4827304e40f68243848627aa0f6c10d0c5504e613d813903da043413d8683149507b6043851513cd04e609c81ed047b021c28a899083db193c82f41b984f606e44b689a1124a23d44cd41b9832214544b8835b12510646043893b126223d44a04021843e008207ec4dd1ea5039e0e983610dc500861d68d6f01ae09dc03d80df04e20ae410c819111160aec76b8dfd0ae6066407e80e706d612fc89d8463171a008420e419184f601b42a48ed8831b063413d883500f64afc1ff81b8831b0be4093c07b168e02ec05c80f58432082424640ed83720ffc41a4005807e0e74002811880eb101c07687cb024e03d403a8195105e061c04f80bf0fc63eec23983fc80eb049c07a916d00e9049e00a819081eb03d401f8c3e81eb09c490087cb01ea074c4178187013e206c3f187ad21d20a442d38875093503d638881bd04f6049406e8c551fa62464320832505e608f46078ef081db076420b84a1011618d431b80e105ea0d0c70a8fd300eb09dc0c687cb01c201ec0ec827104f6049406c808f13ae0b741ff8935061a10d403a81bb024e31e424680ed13b607b40dd8c2301ea0b02076c1d909423fec31a863318462f0c1bd823d224a120c0844075831a09dc3e581d901b2023c16e80d700f603340e280ed09423fec31a82f3077e1b9c726828f181e027c792864519e201d41cc42dd807e00143e0873a81db023c4ce847b04a203b40f6c2dd1425063606c82711da2275c76b835513b609dc0c681ed133a094416e80ed08f6)))) (q (q (q (ReplayFast.packedGroup 6 0x19147638ef100ea45545ae400981ae027c4ce80c310dd000604180f3010609dc02f807b019a025c0318549001a0024000800b19ce0e9c76f4083805601ec237406380f603342a48775156a339a02fc08303b209c407e866103e2036431d859f0b321704274873700c6017c41e867881b300ac22281d903e246fc330827701fa035c44985cd01e6036406e807b028e0b0424d81eb06de2e4452e867713f503760f487d5028e0aa405e884d18f2018c41740d984f62acc3dd4083976e01ec1ec9052805703f403d8b4700be09c40158661237e2c245cd85c10b4222e46c7402b80f603f45a380b900be4afc13b827100562edc85a8635010603641ec809681b307a480392d51822182c3968103169e28fc1d1804521fa1ddc5e14083805642d431a841700f603f45a3805f257e09c40418c110c161cb44f88d72810701ec06a92b307b2113c0c18da11ec614148a38bf2805703f403d92bf168e017c0a6827704e200ac32d8ffb0506036404184610e41020e13d841b0106037409240838106183c03d80cd06c602444168b0518420c641cb902509c211a4210875481b301ec5a380b9257e00ac141816a805709ec3dd80fd00f64afc5a3805f029a00ac1eb815300f603f495f8b4700be053401592b304e205cc06c80e717cd036607e807b257e2d1c02f814d04f60364092417380f62d1c05c92bf20d205ae1f18d7282a703f4041801901fa01ec95f8b4700be053405c827704e207a403d92b304f6033463280e71ea2054c1ff81a7060d054e03d80cd0cea24d20a6d00725aa0ef41e3402b8056036603d827b0f76152402a83d6805703f413d830700562f9c4048d72805701ec5a380b91a724acc13b80fd04f620d401580d906de00641478b2117860cfc80784af0d2904a60ec899d013e0274094400581ae1c4c0024129904e2002077c6231346152c5c340b584f63e42018c3750d59004e00c84d920163e0c1d691250b12455c5fc8013002a00c444582b307e604141cc80ef07964ba47e280b5025206cc0de83e7086e128a05ac8bf2002184a018c4d90b12157489290fd003202d41d682b3020a00c4077c01909b20fcc1598f83002a0e94892900b076e0dc41f281bb036a1e7c38c848f093900c600c84d907e60acc7c1803d002a004c5fc9157224a402c1e58fc525d203bc01880df02520f9c810412984060f7c30940ef9f8a368c1f3820307be184c6c24031827a00c205acf83007a00541d28d7301aa327c1f383e5016a04f41db8c05168e4ba4018c031080a11544c64031892a22ba00cc4d90b4205340778465092e1dac8ab9125093211842478f750062006400a83ad0116435c09b900b02520d3c1ef823f02a645541f283f10a1207120a9d15707be1c640dd81bd1a720fdc0a9854504361674189864482a71dac8ef91570b1220e40b0826305ee101448e41298b4205340778465224a123c09b84d9025235645e5871882530534159834109b216840778465092e162424783ad0116435c805921706de09bc13c856f0f264afc0a981d5080a24944d0899f12ba072409441538d9a0584202851311b103be0a68f75002a0eb404584d921ae1684229900b02a6119423081d7033a125c892909f07ce1dac077827b1ebe4ba4942816b05660d9c6b986cd135505ae974827b03ae427c0ce8a7d23be06940afc2f905aa0c2451a8c63039e0e342ee870508021cc45338a690bae289a077c14d092e13642d084651eea0054892808b201606741f3813721ae0eb40af82b319f20fdc07781d7213e11840cd91df034a12140b0415f8ed6162495889b304fe2fec3c941538b4211940a685a11eea00c400c8017002a004c1d6808b09b2435c09b8453201615bc892858922ae15748bf846103ae067424b83e70ed6054c1598367047e26cc26289f903824acc1fb827f0a8a2bd44168c21160a146c2b841538f3e054c12f824082a7477c49b892f127224ec2058783035e10b20a6c5a108ca3dd400c80150116136487e912517f236941f38e5f0b424a8c8928f75002a022c09b81b3037a128431b83fb07ca369208ec51501e702c409340df81be33141d68ce881bf03cc06f827313ae33aa06fc0df016603cc674854903de049433f898481bf09ec05980f319d2152409280b30a9207bc4c280d701be086c6688443056e0e6401b8e9c81bf037c046804303de09c4112913b21d212dc439815f1e0d03ce67481ef183202cc6788ca119d60394882808b19da33d46778551084a1dc466f8cf5016633a42a4808b19e233ac67780e5011e1c9c828839901462f6c13d811c81631cfc058851d01e5050e0cc907681e709ec46792e901e502c6974827b0162233c079c40114ad02c60a1827b01621c542a288650ffa45443f8918910764ba42f49223184e09cc079838302160a1c155832304aa3084111821b05622c147a886211b1e15c474e82d71a6102c60a1827325d20aac079838306460dcc13d886b11f6298c5b189f715462d1462d81d10162194c29787050e121c047d78f9f0dda1b6428f806b04020b4457c8813044a089c1848acf12fe048433784e50361050e974827b203623ec2008b4481e709e4974827b01e504ae22b8de8824f04943d78125029a406c42e8b1712f627d40e38127015a01b48f886a30e060e143a791ac824f2d7c0958b170ca6049c4fa80ad00da) (ReplayFast.packedGroup 6 0x34c42a4857084a7152441d85f904a609242b88d8084a745bc82284a6830b0eb4045883b0032183c80584d921ae3d4409b8055009636742b88cac82bf406c053415b91be056a0aec2b304ce022c0af814304a6086c094816d04460e3c05381850332028c0c7846108de1284734863304fe3f9c25c84bf02ba0d8430f427f89063204733819084cf057c11183db0286094c10d80a70332099c25e827b8c6e42da04ec88707fe02720afc143014e406c3dd41438286029a000c00102bd09de0008af484e300042254071800201c2136c0010a7d000e00185ca82cf00040b3426b800617ea0d6c0010359099e000885084c700042ad4059800201620fbc00303ed0566000815884af00042ee42558006185a129c0011039093e000862c848700041424241800217520aec00102b908f600189ae845f000423b421780022542108c00306bd080e00083ba83eb000438640238002008a0f6c003066507ae000851083d3000c63241e780061b220efc0011f790766000908483ab000413641d3800219b202ec00100b9072e00086708383000c1d741bd8002442a0dcc00105bd06c60018d06835f000478c41ab80063d120d3c001123906860018f14833b000c3fc4165800605920cdc001120106460008ff8831b000c408418780061bf20c1c0011fc905ce0008d6482db00041ca416b800633620abc003180d054e0008a8c829f000c2d1414d8006055a0a3c00122f904be001880c82530004891411f8006200a084c0012501041600187fc820700048c44101800245ea055c003015503f600187c0814b000405240a78002029a077c00104fd039e00088b281c7000446d40e180021f1a06ec0010f8500be001802e81b7000446840d98002236206bc0011149033600088cc8187000446b40bf8002232205ec001119502ee00184c88173000447540b5800222da056c00111f5027e00088ce813b000447940838002242203dc00111d901de00088e280eb000448b406780022312031c0011225017e00089148057000446040298002231a010c001121d003600088f08017000448840038052000601091bf005600340058001014600ac0e9807b0006017c20b400381ae00ac00580010146080c10f901b03a605bc03d827b08c2022c34985af04e244941518109227607e4001810080bf061c2d789830e2d01262bb88f6801b0034000400b80f60124005800080930124000807b0b5e2edc7fd82b30116087c15b86050b8e196c010846107ae0c9418487d91041000e2a48eb91e36393c0018eaa809309dc024802100be000410f802b202218cc0ec81f1082e01ec06682710b5e0a8c89291710c8a037c05984cd0736081c1e68add204a39da02fc21b00010086000827b004202b2025c54900a90126015804904f6012c4ec807b0002087c08280cd0b5e441458a821b0735012e000807b0b5e000415183df091d01260108513009227ac8df8a1712520ffc5008435141a14f45024049a37e000417c804b12e22ce432880b5164610d459881230b222ca420a856f0091012e8df804b1346072c000807b05f20ffc4c5843501de26642c8826b226d012e000807b00960d14247805f07be0a8c2d7405fa37e0d3457f83ff15f610d429e8b02809700040e582f925321c2438086a70db241048f881790356123c4728aff0a5207d412b402b80020acc4cb80008017087c0054021a0a6000432d8bb71ff60a0c010885f017e24842f1891906fe0c94197402187fe406c5db8453000209dc17c8973161e195431f400d843e038a005c46b01c5002627c8e36800b152477140018002001402380091ade002c000807b001200847e88219168e02e405d8d392566001404b865d169a068424680db052a1dba005c00504f6049c0008021017900260028001004209ec004812701ae00ac7ab8001008200140108fd103ce0764005901b013a361c127909d001a080c3d99165177e1e6a015c00901ae001413d8127000201040108fd11eae002c80d809d1b0e00346ac8ed0801b0014000802103ce076445e92a7213a15a445082ad0c661ecc3e284672169002e020884d0dde17ac20991788013001400080211fa2025c0048b4d10e219da004c6610002167c3a085cc800b01ec0048b47017202ec95f8005000236ac1ed83c7096e0f946c7400980020864002807b07ae000400287db03fa00242308001008200140108fd103ce076413d841304a20a7404789af0526213c76782e31de1002600081e700f60d2c06b91bf0042406c0948203001244947738005237e00040108fd1029e3b42004c001000a1f6c23081d90042080c349809d203609ec4118061030e32042e94005875a00060ec80fd03d209c413b802b0002304406b8009000a047c021800b079a105c5db899d114644145e1400b81ae019c0ec92d500ee24843ff8fd28013000403d91bf140e31d2002c0fd005601ec0ec827101ae0004608806704ee07a400292d518ea01dc04b89210f2e012c09787d50e22038425d8c0f06560a0c0b6400581fa076413880011822019c0158b4f029a00140048ffb14260c941748fd325de20da004c0fd169e11840ec827100023044015800503d2019c004911906f6035c0a6804b04ee2f0c892800d00be0aa4005405f858217c41b7400d83b2123c77384a10c6e3f4a005cbc3224a0b04173828f0e22)) (q (ReplayFast.packedGroup 6 0x3848ef8d8301ca3aa441282770c16448444240118cca153400084a303661cfc058827506420f6c07980cd102609cc070854513ae093c3bd8edd067644842f985671ea20b2c266821b1b46004409e80c1111a350a008c399086216cc1a84001800202dc00080b125d21c8c00886fb07ad004604580010e7e004405b80f2802303842a2805309a2215c029873f016201ac00883d7000203341398d71019e275c6cd40cf81c215146ae85ed0d6e3de425280190e35014e39f806b0022000413980e10a8a20ec6958d31072e444427080510eb61d54684870f076a34cc21789d71a4e078c2a78feb1a6a15442ac8d3d055e34a2008c0010e464ba437d40018e7e02c407085450436088c079810500020a7c15882b31ea2133402981e109c6468c6149109009e3b944238e9d0eaa1d7409080d1019e34a469e86e11a1203a42a991731a5e0f34698839704b200440f1852d02aa058a029c0e1099a34940708545221a1adc7bc91111a8e0f346a24001820a000439f822301e6086c05880e1099a151402991090eba1afc8868d2c820b000439f822301e6086c05880e10a8a050c266805322121d7435f910d01b9014e07084cd0a8a387488686b71ef213dc73a83cd10b100060588465044602c497486650a9a14cc000808b07ae05b41e3400190261cfc06686650a9a14c405884610682114c9748273020a15bc15191710c8a014c84d8000820b19942a685310682204c13981050476042c15091708217199439f80cd0162041418484610682309c164841f012a212c80088ad0f72218424c8d1e820b1cfc05884610682114c97480cd102609cc3ef81810002426419e848f128d0006000853680a7477c029857c81e70aac06681050cca0514974881304e603cc08584a3036604ac09c8b05173e073409341398cca03cc08581050a9a051413980e113ae3b7400a91211eea32ec6558c970e4e32c2095d2e901be26144468645039a021c19e833b0096275c1508cbb021a2182085c12b004a02c42308105002a3e0c2588fe701e60074066814525d2204c139854502162c144eb8165091e32b2085c1cd0216012a095c0b108c2041406680f30cca15340a292e90a8a3b7493b8b05039a35cc085c2770612069c20087fb14da292453387f7027229ba079c0cd01620414332854d028a4ba4409827320ee4a7c84d81d701e6114c230810b1dba04aa085c453021604ae58292a7039a35cc00082768217495491485c2820b02c41ed83d70c0605b465140cd8cb21e5438a8bb3184e03842a285390e5604143f8810b099a0d043bd812b0436088c14f82b11ea2033418c8621160a16ec88491a31d3a1d546938d290dc21022066c08704ee03345258a770c3a28ea095c715020a19ec61385390cb21e541cf8bb3025612241f08d73039b26a40b9412b8e2a0414085877b0cf6309c32c8795073e2ecc070854517ce0c642da84a50eba02dc24486bf160a0f848868d3281c302c407081cd03d6088c0b6812a83d707ac0708717016107ae0a281cd80e2365a079c66525d2122c613879881c3151407980e100aa03840a2c0a7011609d2070cd97016e0f6c0b6860301c104ae301846e81c3151407980b708dd0236046900321d1014e892823a80970014093804b00a5034e0798405013d014e10e8ed90a9238c43148e7122121d746b786bf0072051c4fd91b31da23b5c4a1888a809708840934005824e1da4002804b048200f47ba80e0809700f47ba8750800b049c025800501e635cc05b805300c744142e84053879e17643a2819a809709040258127007a03cc1e780b71f8a1124031819b166a10040e69093155e015479387551ae21c3c87a874b028a014c069412799c2327c1208ce2817f0afc112402f861a1504064820b212a3bac5eb81090956026414c802f196a02fc0ff87e4817f02ec14d81a0817b049c1c1816f01ae03341a08353068a036405e86670bd6030c32980bf04ae196c2d48268817f030c06b80bf0b8a15bc3c4412782de0e0c202812525d219942008277021a03340938341069229bc5f081050a990336043810d03d60be414591f10d4a1a640958a4d019a10045248435148d0a2e04381eb05f24b248f842879a7634f46848c9708be3492142c1d304d90a0e1938dd484ff15141e04267860210ca0dfc1b50abd06e61e182ca83030d04342417b93020cba0bbc5db0341049e1a9817a813b0274093416180ea34820a5c7e501dd05260c081d881f3312c0ec40e193263e645b940dd840e38e205cc3d1212502b62ef86308093192c024407787fe02e203ac1bf111501ce7a5842b1e9d017e6c78c2b1b2900ce0b08405034a05ca010c47306ae03e425f843b22d63ddc4199120801b01d405a807300ee02d4006827f04ce01d402f85930efe02b47b981210e6a0d041c780d508c2020c01081dd06ce10a48138028801b02d403a80dd01c201dc133827f001a0d040dc86390e0a00cc039c45b010500ce376866f0d3204840e786530efe164c1bb81490296460c2de817701d2013c01984e3099e154c039867d0dc2148c3598a190bc21d4a13fc07506821c2c13f800d0c7202d202fc27900bd09fe03b826700ea02d41b38029024202d434e87bd0105099e03a82ff0169094e04580552016022c09b84d921ae0eb40c28f510032094c4c28ca5158a325a129c83b04a6) (ReplayFast.packedGroup 6 0x492055c0cb24b9028e1ae81a480ef01dc09280150a3a03f203dc661213501de202806f802a02d406b4067814607540c982c280a307441c687050ef21cc434c84590246466c2df85f704ce42c41b2805100de13cc1d9868f1f49017e18786ae80570054461814480474b0c15e8c4b173500762d8804f1521006e73380ee802b005400d801d0c1e406c0d280a701de3bac2c18d8f04a6060c011819108b6368a00dd01b00be006c3c4834106c60da40158087024a07fc20280d301b6035c05e81a90456030a015c0a700ce02ac0c8818300460304015925700ee01ea060c4050802041492b81428113008c0c88301011102ae0778eeb019204242a08bbf212a038410c803917cd019e18b85cf0456011c04e402b80560ffc033404781de424c7f881088037011c00a86070bca17ac2f3863d0c76406c053805f0cb6069400d83ad01520c2405580c123be06f404381b70946114c09b846107ea060c05e8a34818308fc18e9121059102ae7bb80e08037274c6c7801b03cd011e00a86070c76406c053805f0cb6011c8909253100a363a023c87101563f441658047014e01fa055c2c9014e087c06991df23ae0c7200ac65b094206d438f805f2036029c00a84611b2a168430d81371fea454400b8112802b1c7c06084671f9e196c25081b7019a030480d80a703661c7c02f80151fea45446ca83cd03c206f40f58799007235ca00ac0a70b02161c9348d951eea0f340778207002a05ac3e887ab0155033680d865b094206dc38f805f177e033405382531b1d033605386190c2245448438b3f07f2448468f81828183196c25081b70e3e3f3c2c184650cce45440608fdf07f20272060c58322a206f42cb408d947e2cac163405fa036029c32d8489094206cc2bc86e90bd21604046846112ca017a046d2e10cb61224250840f0dd217a42c181b30af2119c04e80c10a8203ba03ac88319162b9a039c073006600dc110857b1d2a01b2039c221006600dc1c0808c806f02e4019807300ea033401b83cf00e216d42a4819f1e6900de05c803300e603340ac80b900e616e40198221019a0f3c2db8f3700ea00dc26a8441145603ac35a8f490dca08747498d19108a0934166850b01dd033606685b70b723ca2066cf210b6a3c8a039c0b9006601cc0668f21252e30dc95b8a2b0952087435d8e8112163a3a066c033011b17441e780330322424c7e280ee80e7088405c80330ba20b1c1658073011a0874066856b0fa61a2c1ae817d080e16ec0818986819b109c0c581031a35023604683cf006617447e280ef2126066a046c07304420b1c26a8e01043a373c27192b718ba355c7c58245049a02348644073817200cc01b81f900e61a6c95b821d1d0101ce019842b079e0334708807301ca3d020fcc0b9027e00cc41840cd819a1c9c10e831482b316dc2dc8e111e8203947a740b980d6012a03ac88b086201d42db8e168067088c0ac803307a608746a283d11b5634bc6cb8d8f1b2a11940fc85b51b32007489280b907c20f9424591210a86152474e40b980660f4c10e8d4507a236ac69783eb0172155c37f86b50e1e43d46c641f987a600cc6cb821d1a8a138c1e88dab1a5e064462e80b90aad056601983d31add05066cb8d2f02823512097cfd10223040c7e7408982b2050c200807a8073098c0aa403380d600cc111804a806701f401c80a7025e3ec404483d10252075c230875708ca051c1e98111020600cc6d581f882233f3c25086350c6e0782026c1110ee601320b1c5b51e4d039e0fa830102c502d605a851501cd090e8e08fac82f704740b2415f8a2e01b20a5c0310dbd04ce1848f8481e7093407740258a92333a00ec4890c0a18242c38581003a095427381e6803b16040af80f3026612245df86050c12183c2c184b70a06141c0a582ad23be2efc077801d02f60f8a00ec015003a0094815879082f7424c73382e902f5052e30485070a0612dc2c0815f01e604cc2448bbf2036181430785831ffa090c8ef8a1322420f8c077909302f6077c0a5417b8b56101c0bd83b724220352121c219029703bc084823707c503ce2448bbf0c1e03cc1f181a5035d0006000814a84770004142402f800200ba019c0010065081e000826c82b300040ac406d800201b2101c0010ba503b600080ec824b000409241ff8002090a0fac001063d07ae000892a83c7000410141e1800207d2011c00100450276000809c83bf00040ef41d38002074a0e5c0010395073600089b4837b00040de41af800206ba0cdc00112dd0646000819a830700040c841658002060a0b1c001051105560008834828b00043dd410980020422077c00101dd039e00080e68287000458f407b800201ea033c00100cd04e60008aae82570004549410b80022702082c00113f903f600089a081e7024c18980e180022efc0d79223037902ae055850d0175034607e82ee819f152425340cd806e16e461b40c1883210e423e40b788ce3f12058c5b3131d014e1248d2e8023029c0ae87cd087e31d2000c27901c2151413988130e7e033405892e900020c8407983d90cca09d4251854d036614c4053801100a63b748f691210d123d4439182b30aea0a1c74e8d0b0822354a029cb9f18462cb2008c0010e7e02c419083db04ea4bac0538665094606cc1ec80f325d203344098011067a191439f820704e6))) (q (q (ReplayFast.packedGroup 6 0x93400e806100d2008c0458cc70082387a034c2b32085008e0308069001a002c077824d0066008c0208cc680470184034800b001a00cc077824d079a34ec0118243199101a600680011a49018600e8001001a00cc112806100d2351464c8d51079a0acc01a8d471aa63eb43ae86bf183901a600580ef09aa0184019824d00d2328c0118d9680d3018426a800b006603bc12683cd00d232bc6cf803506b101a62a491a322124704652406180c2007600e800100d2350c0458e7480d300cc00e80df0166133400580ef049a008a030c00d000200cc0ae8224803b0034019801d01160184119406385460ca2030c01d0116000400682491c3e0924006801d0116002c077824d00832c547278e952345007600580ef049a0d04006800111c200cc4c2845d1076124c8d1400d801603bc12680330082087c030800d002a007409380011af635046be84cf0045003600a803300c2002c031800d0c8a03bc00e821f00822ffc11a81fb04ba136c058800108ca2fe42c4876b0cd6149424b81bb00d20f3476b4061801603bc02080be805301841e5400d811e03ba005c31308c205a400080331fa2002c0618224801700047e88033014600540b480bd0682076c28e826f08c200341138239012205d43f088070dc6214c890869305d60b1c0f7824b0dae1b4435386d9001600a41d68d14805301e4036400b805201bc041810f0015003600080330846000401982251b1e3f4415281db08c20004019800d0c82140c1f682f107ca2f1c04984fa801b3f4415c81fd000200cc00a8169017a19a40ed802b0a3a3f3c1eb848f08f211cc23d84e7065e01841e381ab001a3454202806c819307240e3806e81870e44137800124be446405190e904a206b432382a503fa08f409840c1a41614aa05fc0bf075a365205fc3ad02d203bc0298033000211842458e6707ae13d46c74097829e13c2028c40300a1023e02082210166037c12680010f0a350a011c5492345007610f800103fa008c04b8001043e008c00180530e8e023c059801d0731000e1048003046e08b200ec22101be0104126800112be04ec00e4023843e08840298001004602f411580be8047087c020822100a6093400080bf045611940e08023055a1e0432280b301be22041cc895f003b00746a140bf80ea0552058c0b104be14ec2a0821f000207f43e88177241603b2058c01504be087c0208bff04ca18f4320822100a600045e68463171a0dbc031801f025a0cac0fe87d1083a15b2031c00101790106020806300a602fc0298461016102fe0458daa81630004094814702da39a440a4063843e075403180d5009603244454063843e02fc0608063048209bc05840c1817e137410f80410002483410487d102a640aa05fc22107b6014a04bc2a5012d01d628a8074817b0acc7c740978412114411b81a0811f087c0008645109e149a01fc2c105960cd40d14023800202fa008c0ef049a138c89e40018436004410d8053007e15bc04b822b01de086400080231dd6023a04bc015005600fc10c8001017a30842da81f480a700540bd403f8002086410d8053002200fc18c405380220864000831900a60aa400882190002477a008c25b002202367e880ee80a708641608001043a0304008c25b01de0d74313400980a635fa000c0c3022203bc130821d0186000404682190046029c3e68009112e3992004c01116a20272000c001011a2d3a000c219043a086c004825b0002028c8744009843a086c00482190046025c2488b0b029a07dc11d40978186086c00482bd1f8a032c04b888a8197087410c821b1f8a025c50780d5019304f403b40c384363f44077825b043212ec10e81df011a008c77580ed1562399404e408da20a002610c80230436002416580ab01de077c12d808d011612ec2e880ab01de02c677580ec811b086c10c80090596008c92e82cb032a1b0a004c21d04360864011811101de078c0ef81d3041e096c004819303321f3416380fb037218cc070808b058e143426f92051902057a004c4750206086410d82c7022200541b78297065a008c077825b03be0874046808b00110236077825b041e08640f180230a1a137c05d4009a2320b1c00489550316010c0468f7d02cd00262e8837d141e222c0048ea101aa04f4058408f83be03b405e403f857a477a011c2191012023c0538023043a00fc10d80c8811f086c04786372562078a047c03f0432087410d808f06ce074a047c0c3007e086410e821b00462024065808f0252064c3e680cd03be035c070c0770f52091414140d7837e262403283fa819b0d9c01f40cb807e086410e821b00462024064c077057a1b32061c03f0432087410d88090332065c060403f8432087410d88091832477c25d808f014a00fc109813b00ed008e10c821b0046023c052803f014e04a463688090596040c0c780c303c6077c0e981b90c664a9c16390f711763da419840c3825e008e40491df063202f40618c210b6a087458282a7004620b41cb84e108d21a1c3aa8d271c1234a2011c809017a0c6461085b5004600540fa4023901202f401181cb03be032417c85d125ba21b423288688193198401c40239012477c1b48319017a30842da81f51012030c13780bd05f2477c1c980228187087440480bd05f203063668076817b086c5f3405f8cc6478c02f40b58a92) (ReplayFast.packedGroup 6 0x5e002802f03de005c150821b06120c4c7a880ef1456093435a86e50042006467c801f200202540de8637253d007e1898309062e0be4140802901190066002801704360c4c077824d054600bc0f782a11ea228ac35a86e500420c5c00c8087002a008c02280df01660e6400f84111cf901162fa8860804709346a6801f10c222340868e170b6232f2010c02f03de12044c285b10f69007e06f85b10165006600684530626022200bc005007a00bc0f78225003e0abc26c8021203629f441480ef03be1f9400c8fd7254e008c00b8f74804307bc01e802f044a007c26c8005004209bc3f2820b008a00f401781ef044a0004100828110e201749518f75002e02842474045802a455a010c0050095007e0f7803d005e089400080050596011400f8021058a012c13787e50c5e0834105804d107e035404d921120d2075c8078187095e10d41f04021800a007c0f782cb01ee00f4022802f044a008417681a501de072c0eb826a803f00140f780a9007900160f7803d053e00bc112800105520a9c1a08281003e174402880051116035409e893f1f8a0004092820103be24c449682db2075014601785d103de08947e2804d800201a200fc1ef053e00bc11282a700be01841c9835d06ce0da4137801f005e07bc01e822500020494024852906f2021c445800501163d4426a81f30d7a1a041008c570ca2014403b8bed009a043453886dd147629e42c880ac80a3222c0f7802f00a20892030c1ef053e00bc11280ef03be024a02fc29f00c202641b383690139007e154829f003e017a04ec1ef005e0894000802b0161026603080ef012700a401781ef053e0894000820105020172030c2a7005e07bc01e808b053e089400082a909aa07cc35d86f1059a077c1c1836706d20c1418180870406015e0868160803f007c5cd404d8a52013201ec061007a015c38b805280af00f402b826f00c20c2418b82f905021c5c046c12504fe027c5128a4714c224cc4d3908d0cdd00f60068453007a015c137806101130c2418b81ef05f200a403fc12504fe027c5128a4714c224cc4d390310bfd018602b828103de00bc112800104160804137805d00522d3a02ec125013e28945238933169a17fc86582d880b3289402c81211265015e02b831301dd015e01e808c80970694077403d854e0aa414f803d005e00de03b8037024e33ec09f8cb8807b0a7c0f78fc1005e056c36086bd0d021ad436583410502137c112820100020494025803d014609bc1b383690c4e01240438529009a1b7c36d86a70dea015c5b8807705ce06742c581c709fe08c40bc4057946e42e40b2403d807a07bc0178225000203bc02080d2809700bc2a48cfc807b0a7c0f78fc1005e056c36086b71ef236646b781631b2d00de7e48a8e805f00bc01b89591f8a00e64ac822320161744035800500ba03bc8498088806f00dc0198fc5006e00cc10e802f01de00e4053809d112609ea01cc0ef007a088c0358037009600cc03e821d005e00ec01c81e90eee08dc73383e11b1d00e608c8209007100f601b80330446026201bc223005e08bc01b803d02923f4201ec22300fd00de0ec8057042e018407c402f8446024c017803d1eea00da017c09300663f1410e803300d6012c07780b7007200bc04440b7849a07bc58a85ad163a02746a28ec91b2d027625e8fb0813307045588b1d096e005447392a30ec6123c1ee80c6812741cc0f78093013202747e88367002a014c058c125080a069a04ec09903de024c10e8f85016d02660f78093162a1c942a186c10d6a1b940298099080e35ba04cc0ef049a087439282cd1a8a08146cb40938b5a1c94029821d0a86050201fc6610056167c01f864903c102460438a630192296453089330b922cf4512403f80561e342cf803f03c1017e1ae805e811f278c03b4011800215f44c288e1181220ec24085b30021020e137804981de028c024407981aa04f4025406f85f61ae486585fe809301dc0248015143e01e40b2404980de144c01581390e92177c0b4810b05c20544024407980163f12037c0e3080a04aa010c1a500da006c2298107004208640d2805301de047c0018833023601660928a47169a0d94499402180360164112809d022e04540c68833034a077c07780652125006e037809d0042122c10d83130035008600a83131126008403692531b1d0086189806d0042125c247831705420adc10f846724a6137c04e81b107ba0842037c31300db00a40774063948e24cc56381c280b300cc02c406183ae20f40f8402380460b2a028c0010b9100a6006846508c209bc014854100a100a60148015001a1194137804100c601b40f5824700c20f346b78d950562103468a820280db0034232846104de0142031c00d08ca1184137804100c601b46ca4063801a1194230826f00c601b61e6909300a301440c14063801a1194230826f008200cc6c783d71afe018c0c084f500c206bc6b7406388ca118404c83291fbe20dc147856480530054006846508c209bc020803317f2449400c8d951b1e0f5c24c9155005201846b782b300c606ba034c1df080d0106232826f08c20034053816f00a20102030c2f9005e101a028c12503fe101412b404180da3db453b8a71149624dc06d827f00a10036006805280474964160401d81ce01da006c00100160034019822501de)) (q (ReplayFast.packedGroup 6 0x36452280af02961dca003c5130249001601980048007049401c80010006089410080831fa20d9c0438849013e001406481250a5202bc3b986df126628dc09a8030800b0014092400380023f4410e8367000200ac00a800302660242001c0010056119a000c0070006000400480f3004a003400b822480070024079800d0006049401c81fd004a01dc008900f07b5000e00480f3004a0034007804d080e089401180130412000c0fe81fb00320ab47b683ad1ad9006601b802701a1003e0078009001a119400bc3ad07b5003e0068009045611941ed858500ee403c00c400980a6002400a800f080e298c4998a2514c2014c2c98125148e027c2ff87050ef2246c52c400f801e086400680f30046005c78e8447051e011a00bc1fb0432082400b81fd002600d43f580f50036025c013400f801200340078053024a089410081df148e24cc5128a61039e4b1c86590a6801f0024006804d04490026029800f156200247b580d48013014c092800f00120054531864d156200f40798453148e24cc5128a5b00c629640e792c70e0a1cc437681dd01e210a4016400f8012014c01e8b4c801300340798ab100a604940048029005e08940108201148e027c4998a2500de296a006c015001a02e400e800d017204942028172801b00ec00682210066020403e821d01e617447eb87b70382006c65a803f055e07a400f8645001d00fe160800f052a03fc32280a5200100ee10e806b00a60494523809f1266073c01d919714c217fc38286992336296c7c28a2524221a3201dc0531266291c0e781250caa0404110806b01e600a45588a5b14b2115c6308b4d062200ec01f403d84321a7c172402981820122001c003009100960148048800b00140124039800a1dd201bc215009100d63e88048804f009c024402f8c5e0122011cf430091008684a8048803f0ce4024401b846e012200cc0050f51005e0f2804880274834024400d800e0034009808100660b1400b822100fa1edc0ab8005057a2c2c3db80ef0e862ac42cd82030a6a49a403d836f120a07b200bc0331eea0b12009c00d043a03bc0038013000a00cc1108015002e0af41c081f4802f001400a8221010202e403982a9002e082406882f103ca021432090951fbe391a00bc15500ea101a009c00d000e02047ba803900e50036077802907b60eb4006401180f2222a006c00d08ca001400680070ba20af43d48076801b001400382250002077c09284070ee9001e1898011000e0c5c00b4007862e004c10d8007001a0d8400881090399005e1848007001a114c10f82f900fd004e0088309000e003400a8228802301b4003c3130446001410f80ef043609340038e211cba1e14666400780ee0c5c00a8006801f001406e400783ea116c10140058022003c0f78007005e08940028b4e801f001c01781ef044a00040694005800a114c0088107000e00bc0f782250002003c92e80ab02fe04540c481df03a6071403283d700b1003e008800f1b2d0046038800f83de001c0178225000202d2004c7e500910016003802f001200dc00381ef000a0b1c8828009000e00bc0474009800e07bc017822500020024092854901a6101476c8d9708ca04bc0b9400983de001c00282c7030a0b02003c011056200bc00480df04921e8c35a82b7000e001466d8cff001e335c1388011056200bc00480df0492001c15b8cff000a336c2a9860119fa32b4259801b19f5002600882b7000a0024033925c8013004415881ef000e002401a8a2b0d6e3de415b8d970c1a033a008c013005e001c00882b319fa152400381ef005e037c119812480230014008815d0591004e009800709aa005c09e80192182086c74140198026005c0f7802f000e056c51586bd0d0205c4208804f000e086c74282b31cea092405a4017800e005c00c8013043602d47418f21009e001c0028eb901d2086c741801103de00bc0ad8a2b0d6a1b8426a831301de093413e84a9051a0c6c084804103990066124800d1de5005e0ae80108027001c0f78e01005e056c51586b71ef2086c02d8dce8023001c0f7802f02b628ac10d86b71ef2365c02d8d44800f00440628011000e001488282c8802300bc0088caf000e00bc0f78011130a02d2008c05500260adc00c910d0d6e3de4003821b062600bc0f78017002200d406788250c02354a009c005000e0b2418b82f9002a004a00cc0070436001400682530592006c4128d4e802f350c6c285471b15001e0ae8007005e32bc15882b3005e07bc7a88a2b0d761db40038017000a00bc6588c95193a305c6554017800e00bc6578007056200bc0f78f5114561adc7bc8137005e3eb4652400780aa0064158802f03de3d4451586b71ef21af434086b50dca0acc158821b00420ac4159800704360c4c00b4007800a007c003401980aa086c1898137056200bc0f78f5114561adc7bc86bd0d021ad438784d500322f3c6a340198dca0062010c4311b6a17f46a94017802e43ec00c8d4c803f001468784111acd006607985b0802f342c2a38d1c800b001401e8017008600640d280ef003e086c18481d7028e04a40b68f53102a0794258863d1121007e0f7803d000a005c00c81a501de022c021802f044a074c3f2820f0416072c00f8189032a3e0c258849f1121007e120808b0596406c2b084d9017612448924019814e) (ReplayFast.packedGroup 2 0x418980011f8a0004001800b002a0594000800300160472001c0011fa20d9c043866903b600ac00a80030d220aec03b80a7000e2a2c02b8a78800700047e88367010621240018077006608941008087024a001401c80c9024a14a400a8135000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28307 : (runProg 6 (evenMask 217) (s28307,get4 s28307 0) p28307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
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
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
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
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4281 := (m.poolC true [21, 38] [16] 0 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4283 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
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
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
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
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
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
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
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
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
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
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h36 h38 h40 h54 h76 h84 h86 h88 h90 h104 h106 h112 h116 h118
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u26 := (R u90 Z1288 90)
  have u102 := (R u38 Z1924 38)
  have u37 := (R u54 (R u40 (R u38 Z1927 38) 40) 54)
  have u34 := (R u54 (R u40 (R u38 Z1936 38) 40) 54)
  have u46 := (R u54 (R u40 (R u38 Z1938 38) 40) 54)
  have u6 := (R u54 (R u40 (R u38 Z1940 38) 40) 54)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s28307 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4290 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,Z5171,Z917,Z917⟩,⟨(R u40 (R u38 Z2034 38) 40),Z6230,(R u40 (R u38 Z2034 38) 40),(R u40 (R u38 Z2034 38) 40)⟩,⟨(R u54 Z3195 54),(R (R Z7134 u34 34) u116 116),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4664 u106 106),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1235,(R Z5409 u86 86),Z1235,Z1235⟩,⟨(R Z2343 u111 111),(R Z6663 u116 116),(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨Z3357,(R Z7357 u34 34),Z3357,Z3357⟩⟩,⟨⟨(R u65 Z450 65),Z4881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1413,Z5693,Z1413,Z1413⟩,⟨(R u54 (R u49 Z2707 49) 54),(R (R Z6860 u37 37) u116 116),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,⟨Z3614,(R Z7711 u37 37),Z3614,Z3614⟩⟩,⟨⟨Z703,(R (R Z5029 u76 76) u106 106),Z703,Z703⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5844 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u90 Z2998 90),(R Z6983 u6 6),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4358,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R Z5340 u86 86),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨(R Z2134 u106 106),Z6299,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3234 63),Z7183,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z294 u86 86),Z4730,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1317 90),(R Z5471 u36 36),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u112 (R (R Z2504 u104 104) u111 111) 112),(R Z6720 u6 6),(R u112 (R (R Z2504 u104 104) u111 111) 112),(R u112 (R (R Z2504 u104 104) u111 111) 112)⟩,⟨Z3451,(R Z7431 u116 116),Z3451,Z3451⟩⟩,⟨⟨(R u15 Z518 15),(R Z4913 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1468,Z5730,Z1468,Z1468⟩,⟨Z2806,(R (R Z6898 u6 6) u116 116),Z2806,Z2806⟩,⟨Z3697,(R (R Z7760 u34 34) u116 116),Z3697,Z3697⟩⟩,⟨⟨Z721,(R Z5055 u76 76),Z721,Z721⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5931,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u127 Z3056 127),(R Z7008 u6 6),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3978⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4510,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1075,(R Z5360 u86 86),Z1075,Z1075⟩,⟨Z2225,(R Z6482 u116 116),Z2225,Z2225⟩,⟨(R u127 Z3257 127),(R Z7244 u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z340 79),Z4760,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1335 90),Z5605,(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u113 Z2535 113),Z6749,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3498,(R Z7611 u37 37),Z3498,Z3498⟩⟩,⟨⟨Z582,(R (R Z4951 u76 76) u86 86),Z582,Z582⟩,⟨Z1500,(R Z5765 u36 36),Z1500,Z1500⟩,⟨(R u127 Z2852 127),(R Z6920 u6 6),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3737,(R (R Z7816 u37 37) u116 116),Z3737,Z3737⟩⟩,⟨⟨(R u79 Z751 79),Z5099,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1808,(R Z6031 u6 6),Z1808,Z1808⟩,⟨Z3100,(R Z7043 u34 34),Z3100,Z3100⟩,Z4044⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4572 u36 36),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u88 Z1161 88),(R (R Z5380 u36 36) u86 86),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u112 Z2273 112),(R (R Z6558 u34 34) u116 116),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u127 (R u112 Z3296 112) 127),(R (R Z7287 u46 46) u116 116),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u88 Z396 88),Z4836,(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1369,Z5646,Z1369,Z1369⟩,⟨(R u49 Z2597 49),(R Z6819 u34 34),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3553,(R Z7662 u37 37),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z648 79),(R Z5001 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1532 90),(R Z5787 u36 36),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2947 113),(R (R Z6943 u6 6) u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3811⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5140,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1918 u102 102),(R Z6130 u34 34),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z3139 63),(R Z7104 u116 116),(R u63 Z3139 63),(R u63 Z3139 63)⟩,Z4148⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4310 u86 86),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z941 u20 20),Z5180,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2083,Z6242,Z2083,Z2083⟩,⟨Z3215,(R Z7146 u37 37),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z221 65),Z4674,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1257 u26 26),(R Z5416 u86 86),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R u112 Z2377 112),(R Z6679 u116 116),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3395,(R Z7366 u46 46),Z3395,Z3395⟩⟩,⟨⟨Z460,(R Z4888 u106 106),Z460,Z460⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5705,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨(R u113 Z2744 113),(R Z6884 u6 6),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3618,(R (R Z7727 u46 46) u116 116),Z3618,Z3618⟩⟩,⟨⟨Z708,(R Z5034 u76 76),Z708,Z708⟩,⟨Z1629,Z5854,Z1629,Z1629⟩,⟨(R Z3012 u106 106),(R (R Z6989 u6 6) u116 116),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3875⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4368,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,(R (R Z5345 u86 86) u106 106),Z1025,Z1025⟩,⟨Z2146,(R Z6311 u34 34),Z2146,Z2146⟩,⟨(R u63 Z3239 63),Z7196,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),(R Z4740 u76 76),(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1321 90),(R Z5491 u106 106),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u49 Z2515 49),(R Z6725 u6 6),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3458,(R Z7440 u46 46),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z551 79),(R Z4920 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,(R Z5737 u106 106),Z1478,Z1478⟩,⟨(R u63 Z2815 63),(R Z6904 u6 6),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3706,(R (R Z7767 u34 34) u116 116),Z3706,Z3706⟩⟩,⟨⟨(R u15 Z731 15),(R Z5076 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1761 u102 102),Z5966,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u127 Z3063 127),(R (R Z7015 u6 6) u37 37),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z3998⟩⟩,⟨⟨⟨Z87,(R Z4528 u106 106),Z87,Z87⟩,⟨(R u54 Z1094 54),(R Z5365 u86 86),(R u54 Z1094 54),(R u54 Z1094 54)⟩,⟨(R Z2236 u111 111),Z6515,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨Z3264,(R Z7251 u34 34),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z346 79),(R Z4786 u86 86),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1339 90),(R Z5612 u36 36),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u113 Z2540 113),Z6755,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3506,Z7634,Z3506,Z3506⟩⟩,⟨⟨Z588,(R Z4964 u76 76),Z588,Z588⟩,⟨Z1508,(R (R Z5769 u36 36) u106 106),Z1508,Z1508⟩,⟨(R u54 (R u40 Z2871 40) 54),(R (R Z6924 u6 6) u37 37),(R u54 (R u40 Z2871 40) 54),(R u54 (R u40 Z2871 40) 54)⟩,⟨Z3756,(R Z7841 u116 116),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z760 15),Z5121,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1815,(R (R Z6062 u6 6) u34 34),Z1815,Z1815⟩,⟨Z3116,(R Z7050 u116 116),Z3116,Z3116⟩,Z4048⟩⟩,⟨⟨⟨Z139,(R Z4580 u36 36),Z139,Z139⟩,⟨Z1168,(R Z5392 u86 86),Z1168,Z1168⟩,⟨Z2295,(R Z6570 u37 37),Z2295,Z2295⟩,⟨(R u127 (R u112 Z3300 112) 127),Z7296,(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4849 u36 36),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1382,(R Z5653 u36 36),Z1382,Z1382⟩,⟨(R u113 Z2633 113),(R Z6829 u34 34),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,Z7677,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z659 79),(R Z5006 u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1539 90),(R Z5820 u106 106),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2956 113),(R (R Z6968 u6 6) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3830⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5146,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,(R Z6155 u46 46),Z1923,Z1923⟩,⟨(R u127 Z3153 127),Z7113,(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4324,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z951 84),Z5185,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2107,Z6258,Z2107,Z2107⟩,⟨(R Z3224 u118 118),(R Z7160 u116 116),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u65 Z232 65),Z4692,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1264 90),Z5449,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6706 u116 116),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3417,(R (R Z7392 u46 46) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z483 u26 26),Z4897,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u84 Z1429 84),(R (R Z5710 u36 36) u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u54 (R u38 Z2763 38) 54),(R Z6889 u6 6),(R u54 (R u38 Z2763 38) 54),(R u54 (R u38 Z2763 38) 54)⟩,⟨Z3644,(R (R (R Z7744 u34 34) u37 37) u46 46),Z3644,Z3644⟩⟩,⟨⟨Z712,(R (R Z5041 u76 76) u106 106),Z712,Z712⟩,⟨(R u88 Z1646 88),Z5861,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u63 Z3024 63),(R (R Z6995 u6 6) u34 34),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3881⟩⟩,⟨⟨⟨Z35,Z4468,Z35,Z35⟩,⟨Z1048,(R Z5350 u86 86),Z1048,Z1048⟩,⟨Z2191,(R Z6410 u34 34),Z2191,Z2191⟩,⟨(R u63 Z3247 63),(R Z7228 u34 34),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4745 u76 76),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1326 90),Z5587,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u113 Z2527 113),(R Z6730 u6 6),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3465,Z7573,Z3465,Z3465⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4941 u76 76) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1482,Z5742,Z1482,Z1482⟩,⟨(R u127 Z2834 127),(R Z6908 u6 6),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,(R Z7783 u46 46),Z3719,Z3719⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5081 u86 86) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1786 u36 36),Z5994,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z3082,(R (R Z7027 u6 6) u46 46),Z3082,Z3082⟩,Z4008⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4544,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1142,(R Z5370 u86 86),Z1142,Z1142⟩,⟨(R Z2241 u111 111),(R (R Z6538 u34 34) u37 37),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3269 63),(R Z7256 u34 34),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u40 Z371 40),(R (R Z4792 u86 86) u106 106),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨Z1344,Z5630,Z1344,Z1344⟩,⟨(R u49 Z2545 49),Z6768,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3527,(R (R Z7644 u34 34) u37 37),Z3527,Z3527⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4984 u76 76) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1515,(R Z5774 u36 36),Z1515,Z1515⟩,⟨(R u49 Z2920 49),(R (R Z6929 u6 6) u116 116),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3773⟩,⟨⟨(R u15 Z766 15),Z5127,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1853,(R (R Z6071 u6 6) u37 37),Z1853,Z1853⟩,⟨(R Z3121 u116 116),(R Z7065 u116 116),(R Z3121 u116 116),(R Z3121 u116 116)⟩,(R (R Z4084 u36 36) u76 76)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4628,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5397 u86 86) u106 106),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R (R Z2319 u37 37) u46 46),Z6599,(R (R Z2319 u37 37) u46 46),(R (R Z2319 u37 37) u46 46)⟩,⟨Z3320,(R Z7333 u34 34),Z3320,Z3320⟩⟩,⟨⟨(R u1 Z426 1),Z4858,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1389,Z5661,Z1389,Z1389⟩,⟨(R Z2645 u116 116),(R Z6835 u46 46),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3585,(R (R Z7689 u34 34) u37 37),Z3585,Z3585⟩⟩,⟨⟨Z683,(R Z5011 u76 76),Z683,Z683⟩,⟨Z1553,Z5825,Z1553,Z1553⟩,⟨Z2966,(R Z6973 u6 6),Z2966,Z2966⟩,Z3849⟩,⟨⟨(R (R Z885 u20 20) u26 26),(R Z5151 u36 36),(R (R Z885 u20 20) u26 26),(R (R Z885 u20 20) u26 26)⟩,⟨Z2019,Z6182,Z2019,Z2019⟩,⟨(R u127 Z3164 127),(R Z7120 u37 37),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4271 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4338,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u88 (R u84 Z997 84) 88),(R Z5314 u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2122,(R Z6278 u46 46),Z2122,Z2122⟩,⟨(R Z3228 u118 118),Z7166,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u65 Z239 65),Z4708,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1273,Z5463,Z1273,Z1273⟩,⟨(R u112 Z2493 112),(R Z6715 u6 6),(R u112 Z2493 112),(R u112 Z2493 112)⟩,⟨Z3434,Z7422,Z3434,Z3434⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4905 u76 76) u86 86),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u84 Z1438 84),(R Z5715 u36 36),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u54 Z2771 54),(R (R Z6893 u6 6) u37 37),(R u54 Z2771 54),(R u54 Z2771 54)⟩,⟨Z3651,(R (R Z7755 u34 34) u46 46),Z3651,Z3651⟩⟩,⟨⟨Z717,(R Z5046 u76 76),Z717,Z717⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5903,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u127 Z3045 127),(R (R Z7000 u6 6) u34 34),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4490,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1070 u86 86),(R Z5355 u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2218,(R Z6438 u116 116),Z2218,Z2218⟩,⟨(R u127 Z3252 127),(R Z7238 u34 34),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4752 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1331 90),(R Z5598 u36 36),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R u113 Z2531 113),(R Z6738 u34 34),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3491,(R (R Z7594 u34 34) u116 116),Z3491,Z3491⟩⟩,⟨⟨Z577,(R (R Z4946 u76 76) u86 86),Z577,Z577⟩,⟨Z1495,Z5752,Z1495,Z1495⟩,⟨(R u127 Z2846 127),(R (R Z6913 u6 6) u46 46),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3729,(R (R Z7805 u37 37) u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u79 Z745 79),(R Z5086 u86 86),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1797,(R Z6018 u116 116),Z1797,Z1797⟩,⟨Z3091,(R (R Z7033 u6 6) u46 46),Z3091,Z3091⟩,(R Z4024 u106 106)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4560 u36 36),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1154 u24 24),(R (R (R Z5375 u36 36) u86 86) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2252,(R Z6550 u34 34),Z2252,Z2252⟩,⟨(R u127 Z3292 127),(R Z7279 u46 46),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u88 Z385 88),(R Z4798 u86 86),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1362,(R Z5637 u106 106),Z1362,Z1362⟩,⟨(R u113 Z2575 113),Z6788,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3536,(R (R Z7649 u34 34) u116 116),Z3536,Z3536⟩⟩,⟨⟨Z643,(R Z4991 u76 76),Z643,Z643⟩,⟨(R Z1522 u26 26),(R Z5780 u36 36),(R Z1522 u26 26),(R Z1522 u26 26)⟩,⟨(R u49 Z2932 49),(R Z6935 u6 6),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3797⟩,⟨⟨(R u112 (R u79 Z793 79) 112),Z5135,(R u112 (R u79 Z793 79) 112),(R u112 (R u79 Z793 79) 112)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z6091 u6 6) u116 116),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u63 Z3125 63),(R Z7072 u34 34),(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R Z4126 u86 86)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z4648,(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5402 u86 86) u106 106),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2329,(R (R Z6619 u37 37) u116 116),Z2329,Z2329⟩,⟨Z3327,Z7348,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z441 65),(R Z4866 u36 36),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1394,(R Z5671 u36 36),Z1394,Z1394⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z6842 u34 34),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3594,Z7699,Z3594,Z3594⟩⟩,⟨⟨(R (R Z695 u6 6) u46 46),(R (R Z5016 u36 36) u76 76),(R (R Z695 u6 6) u46 46),(R (R Z695 u6 6) u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5837,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2987 u26 26),(R (R Z6978 u6 6) u46 46),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3860⟩,⟨⟨(R Z889 u26 26),Z5166,(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z6203 u37 37),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨Z3177,(R Z7125 u116 116),Z3177,Z3177⟩,(R Z4282 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4294 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z934,(R Z5175 u106 106),Z934,Z934⟩,⟨(R u40 Z2040 40),Z6231,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R Z3200 u46 46),(R Z7136 u34 34),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u84 Z186 84),(R Z4668 u106 106),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1247,(R Z5410 u86 86),Z1247,Z1247⟩,⟨(R Z2344 u111 111),Z6670,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3359,(R (R Z7359 u34 34) u116 116),Z3359,Z3359⟩⟩,⟨⟨(R u65 Z452 65),(R Z4883 u106 106),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5697,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u113 Z2738 113),(R Z6862 u37 37),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3615,(R Z7720 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z704,(R Z5030 u76 76),Z704,Z704⟩,⟨Z1606,(R Z5850 u106 106),Z1606,Z1606⟩,⟨(R u90 Z3004 90),(R (R Z6984 u6 6) u37 37),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4360,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R Z5341 u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2135,Z6303,Z2135,Z2135⟩,⟨(R u63 Z3235 63),Z7190,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4733 u76 76),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u90 Z1318 90),(R Z5472 u36 36),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u112 (R (R Z2505 u104 104) u111 111) 112),(R (R Z6721 u6 6) u34 34),(R u112 (R (R Z2505 u104 104) u111 111) 112),(R u112 (R (R Z2505 u104 104) u111 111) 112)⟩,⟨Z3452,Z7433,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z519 15),(R Z4915 u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1469,Z5731,Z1469,Z1469⟩,⟨(R u63 Z2808 63),(R Z6900 u6 6),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3699,(R Z7762 u34 34),Z3699,Z3699⟩⟩,⟨⟨(R u15 Z726 15),(R Z5056 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1754,(R Z5955 u6 6),Z1754,Z1754⟩,⟨(R u127 Z3057 127),(R (R Z7011 u6 6) u37 37),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4512,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1081,(R Z5361 u86 86),Z1081,Z1081⟩,⟨Z2229,(R Z6494 u34 34),Z2229,Z2229⟩,⟨(R u127 Z3259 127),(R Z7245 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4762,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 Z1336 90),Z5607,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u113 Z2536 113),Z6752,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3500,(R Z7629 u46 46),Z3500,Z3500⟩⟩,⟨⟨Z585,(R Z4955 u76 76),Z585,Z585⟩,⟨Z1502,(R Z5766 u36 36),Z1502,Z1502⟩,⟨Z2855,(R Z6921 u6 6),Z2855,Z2855⟩,⟨Z3738,(R Z7833 u46 46),Z3738,Z3738⟩⟩,⟨⟨(R u79 Z754 79),Z5100,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1812,(R Z6035 u6 6),Z1812,Z1812⟩,⟨Z3107,(R Z7045 u37 37),Z3107,Z3107⟩,Z4045⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4577 u36 36),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1162 88),(R (R Z5381 u36 36) u86 86),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u112 Z2274 112),(R (R Z6559 u34 34) u116 116),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3297 127),(R Z7291 u116 116),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4837,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1370,Z5650,Z1370,Z1370⟩,⟨(R u49 Z2598 49),(R Z6821 u37 37),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3555,(R (R Z7664 u37 37) u116 116),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5002 u36 36) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u90 Z1533 90),(R Z5788 u36 36),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2952 113),(R Z6945 u6 6),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3813⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5141 u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1919 u102 102),(R Z6131 u34 34),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z3140 63),Z7106,(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R Z4152 u36 36)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4318,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z948 84),Z5181,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2084,Z6246,Z2084,Z2084⟩,⟨Z3216,(R (R Z7149 u37 37) u116 116),Z3216,Z3216⟩⟩,⟨⟨(R u65 Z225 65),Z4676,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1259 u26 26),(R Z5417 u86 86),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u112 Z2378 112),Z6687,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3397,Z7369,Z3397,Z3397⟩⟩,⟨⟨Z470,Z4889,Z470,Z470⟩,⟨(R u90 Z1424 90),Z5706,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2745 113),(R Z6885 u6 6),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3619,(R Z7731 u116 116),Z3619,Z3619⟩⟩,⟨⟨Z709,(R Z5035 u76 76),Z709,Z709⟩,⟨(R Z1630 u24 24),Z5855,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z3018,(R Z6991 u6 6),Z3018,Z3018⟩,Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4432 u36 36),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1037,(R Z5346 u86 86),Z1037,Z1037⟩,⟨Z2152,(R Z6318 u37 37),Z2152,Z2152⟩,⟨(R u63 Z3241 63),(R Z7198 u46 46),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),(R (R Z4741 u36 36) u76 76),(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1322 90),(R Z5492 u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2524 49),(R Z6726 u6 6),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R (R Z7450 u34 34) u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4937 u76 76) u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1479,Z5738,Z1479,Z1479⟩,⟨(R u63 Z2820 63),(R Z6905 u6 6),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3707,(R Z7770 u37 37),Z3707,Z3707⟩⟩,⟨⟨(R u15 Z732 15),(R Z5077 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1762 u106 106),Z5970,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z3068,(R (R Z7023 u6 6) u46 46),Z3068,Z3068⟩,Z4000⟩⟩,⟨⟨⟨Z88,Z4530,Z88,Z88⟩,⟨(R (R Z1097 u6 6) u24 24),(R (R Z5366 u86 86) u106 106),(R (R Z1097 u6 6) u24 24),(R (R Z1097 u6 6) u24 24)⟩,⟨(R Z2237 u111 111),(R Z6523 u116 116),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3265 63),(R Z7252 u34 34),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z349,(R Z4787 u86 86),Z349,Z349⟩,⟨(R u90 Z1340 90),(R Z5614 u36 36),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨Z2541,(R Z6756 u37 37),Z2541,Z2541⟩,⟨Z3517,Z7638,Z3517,Z3517⟩⟩,⟨⟨Z590,(R Z4979 u76 76),Z590,Z590⟩,⟨Z1509,(R (R Z5771 u36 36) u106 106),Z1509,Z1509⟩,⟨(R u40 Z2876 40),(R Z6926 u6 6),(R u40 Z2876 40),(R u40 Z2876 40)⟩,⟨Z3763,(R (R Z7843 u46 46) u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u15 Z761 15),Z5124,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1817,(R (R Z6063 u6 6) u34 34),Z1817,Z1817⟩,⟨(R Z3118 u116 116),Z7052,(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨Z141,(R Z4584 u36 36),Z141,Z141⟩,⟨Z1171,(R Z5394 u86 86),Z1171,Z1171⟩,⟨Z2314,(R Z6571 u37 37),Z2314,Z2314⟩,⟨Z3317,(R Z7304 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z415 1),Z4851,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1383,Z5655,Z1383,Z1383⟩,⟨(R u113 Z2634 113),(R Z6831 u37 37),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3572,(R Z7678 u46 46),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z660 79),(R Z5007 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1542,(R Z5821 u106 106),Z1542,Z1542⟩,⟨(R u113 Z2958 113),(R Z6970 u6 6),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3842⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5147,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,(R Z6159 u116 116),Z1977,Z1977⟩,⟨(R u127 Z3154 127),(R Z7114 u46 46),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4262 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4326,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z952 84),Z5190,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2108,(R Z6262 u37 37),Z2108,Z2108⟩,⟨(R Z3225 u118 118),Z7162,(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u65 Z233 65),Z4700,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1265 90),Z5451,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6707 u116 116),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3418,(R Z7396 u116 116),Z3418,Z3418⟩⟩,⟨⟨(R Z484 u26 26),Z4901,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u90 (R u84 Z1431 84) 90),(R Z5711 u36 36),(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R u54 (R u38 Z2767 38) 54),(R Z6890 u6 6),(R u54 (R u38 Z2767 38) 54),(R u54 (R u38 Z2767 38) 54)⟩,⟨Z3645,(R (R (R Z7745 u34 34) u37 37) u116 116),Z3645,Z3645⟩⟩,⟨⟨Z714,(R Z5042 u76 76),Z714,Z714⟩,⟨(R u88 Z1647 88),Z5862,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u63 Z3025 63),(R (R Z6996 u6 6) u34 34),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4470,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1063,(R Z5351 u86 86),Z1063,Z1063⟩,⟨Z2212,(R Z6411 u34 34),Z2212,Z2212⟩,⟨(R u127 Z3248 127),Z7233,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4748 u76 76),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1327 90),(R Z5591 u106 106),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨(R u113 Z2528 113),Z6731,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3467,Z7577,Z3467,Z3467⟩⟩,⟨⟨Z567,(R (R (R Z4942 u36 36) u76 76) u86 86),Z567,Z567⟩,⟨Z1490,Z5744,Z1490,Z1490⟩,⟨(R u127 Z2837 127),(R (R Z6909 u6 6) u37 37),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3722,(R Z7788 u116 116),Z3722,Z3722⟩⟩,⟨⟨(R u79 Z742 79),(R Z5082 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1788 u36 36),Z5995,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3085,(R (R Z7028 u6 6) u116 116),Z3085,Z3085⟩,(R Z4012 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4548,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1150 u24 24),(R Z5371 u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2242,(R (R Z6539 u34 34) u37 37),Z2242,Z2242⟩,⟨(R u63 Z3271 63),(R Z7266 u37 37),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4793 u86 86),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨Z1345,Z5631,Z1345,Z1345⟩,⟨(R u54 (R u49 Z2546 49) 54),Z6781,(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,⟨Z3528,(R Z7646 u34 34),Z3528,Z3528⟩⟩,⟨⟨(R u15 Z622 15),(R Z4986 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1516,(R Z5776 u36 36),Z1516,Z1516⟩,⟨(R u49 Z2921 49),(R Z6931 u6 6),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3774⟩,⟨⟨(R u79 Z786 79),(R Z5128 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1859,(R Z6079 u6 6),Z1859,Z1859⟩,⟨(R Z3122 u116 116),Z7067,(R Z3122 u116 116),(R Z3122 u116 116)⟩,(R Z4118 u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z4632,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5398 u86 86) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2326,(R Z6611 u37 37),Z2326,Z2326⟩,⟨Z3323,Z7338,Z3323,Z3323⟩⟩,⟨⟨(R u65 Z434 65),(R Z4860 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1390,Z5662,Z1390,Z1390⟩,⟨Z2652,(R Z6836 u116 116),Z2652,Z2652⟩,⟨Z3589,(R Z7692 u34 34),Z3589,Z3589⟩⟩,⟨⟨(R Z692 u6 6),(R (R Z5013 u36 36) u76 76),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5826,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2968,(R (R Z6974 u6 6) u37 37),Z2968,Z2968⟩,Z3854⟩,⟨⟨(R (R Z886 u20 20) u26 26),(R Z5152 u36 36),(R (R Z886 u20 20) u26 26),(R (R Z886 u20 20) u26 26)⟩,⟨Z2022,(R Z6194 u34 34),Z2022,Z2022⟩,⟨(R u127 Z3165 127),Z7122,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R (R Z4274 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4340,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R (R Z5320 u86 86) u106 106),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨(R Z2130 u106 106),(R Z6282 u116 116),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3229 u118 118),(R Z7171 u116 116),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨Z244,Z4724,Z244,Z244⟩,⟨Z1274,(R Z5465 u36 36),Z1274,Z1274⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6716 u6 6),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3437,Z7423,Z3437,Z3437⟩⟩,⟨⟨Z512,(R Z4908 u76 76),Z512,Z512⟩,⟨Z1447,(R Z5716 u36 36),Z1447,Z1447⟩,⟨(R u54 (R u38 Z2772 38) 54),(R Z6895 u6 6),(R u54 (R u38 Z2772 38) 54),(R u54 (R u38 Z2772 38) 54)⟩,⟨Z3690,(R (R Z7756 u34 34) u116 116),Z3690,Z3690⟩⟩,⟨⟨Z718,(R Z5048 u76 76),Z718,Z718⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5907,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u127 Z3049 127),(R (R Z7001 u6 6) u37 37),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3895⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4494,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1071 u86 86),(R (R Z5356 u86 86) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2219,Z6446,Z2219,Z2219⟩,⟨(R u127 Z3253 127),(R Z7240 u37 37),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z331 79),Z4756,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1332 90),Z5600,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R u113 Z2532 113),(R Z6740 u37 37),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3493,(R Z7596 u34 34),Z3493,Z3493⟩⟩,⟨⟨Z579,(R (R Z4947 u76 76) u86 86),Z579,Z579⟩,⟨Z1496,(R (R Z5761 u36 36) u106 106),Z1496,Z1496⟩,⟨(R u127 Z2847 127),(R (R Z6914 u6 6) u116 116),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3730,(R Z7807 u37 37),Z3730,Z3730⟩⟩,⟨⟨(R u79 Z747 79),(R Z5087 u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1798,Z6026,Z1798,Z1798⟩,⟨Z3093,(R (R Z7035 u6 6) u116 116),Z3093,Z3093⟩,Z4026⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4564 u36 36) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u88 Z1156 88),(R (R Z5376 u36 36) u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2258,(R Z6551 u34 34),Z2258,Z2258⟩,⟨(R u127 (R u112 Z3293 112) 127),(R Z7280 u116 116),(R u127 (R u112 Z3293 112) 127),(R u127 (R u112 Z3293 112) 127)⟩⟩,⟨⟨Z390,Z4801,Z390,Z390⟩,⟨Z1363,Z5638,Z1363,Z1363⟩,⟨(R u113 Z2576 113),(R Z6808 u34 34),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3538,(R Z7651 u34 34),Z3538,Z3538⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z4992 u36 36) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1525 u26 26),(R Z5781 u36 36),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u113 Z2940 113),(R (R Z6936 u6 6) u34 34),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3799⟩,⟨⟨(R u112 (R u79 Z794 79) 112),Z5136,(R u112 (R u79 Z794 79) 112),(R u112 (R u79 Z794 79) 112)⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z6099 u6 6),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u63 Z3126 63),Z7077,(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R Z4127 u86 86)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4661 u106 106),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z5405 u86 86),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2330,(R Z6627 u37 37),Z2330,Z2330⟩,⟨Z3328,(R Z7350 u116 116),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z446 65),(R Z4867 u36 36),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1400,Z5686,Z1400,Z1400⟩,⟨(R (R Z2672 u20 20) u36 36),(R Z6843 u34 34),(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3595,(R Z7706 u37 37),Z3595,Z3595⟩⟩,⟨⟨(R (R Z696 u6 6) u46 46),(R (R Z5018 u36 36) u76 76),(R (R Z696 u6 6) u46 46),(R (R Z696 u6 6) u46 46)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5838 u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R Z2989 u26 26),(R (R Z6979 u6 6) u116 116),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3861⟩,⟨⟨(R u90 (R u84 Z904 84) 90),Z5167,(R u90 (R u84 Z904 84) 90),(R u90 (R u84 Z904 84) 90)⟩,⟨(R (R Z2028 u104 104) u111 111),(R Z6219 u46 46),(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u54 Z3182 54),(R Z7131 u34 34),(R u54 Z3182 54),(R u54 Z3182 54)⟩,(R Z4283 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4302 u86 86),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z939 u20 20),(R Z5177 u106 106),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u40 (R u38 Z2046 38) 40),Z6234,(R u40 (R u38 Z2046 38) 40),(R u40 (R u38 Z2046 38) 40)⟩,⟨Z3209,(R Z7137 u37 37),Z3209,Z3209⟩⟩,⟨⟨(R Z189 u76 76),(R Z4670 u106 106),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1254,(R Z5411 u86 86),Z1254,Z1254⟩,⟨(R Z2345 u111 111),Z6671,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3392,(R Z7361 u34 34),Z3392,Z3392⟩⟩,⟨⟨Z455,(R Z4884 u106 106),Z455,Z455⟩,⟨(R (R Z1416 u20 20) u26 26),Z5699,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u113 Z2739 113),(R Z6870 u46 46),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3616,(R Z7724 u116 116),Z3616,Z3616⟩⟩,⟨⟨Z705,(R Z5031 u76 76),Z705,Z705⟩,⟨(R Z1627 u24 24),(R Z5851 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u90 Z3006 90),(R Z6987 u6 6),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3873⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4362,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5342 u36 36) u86 86),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2139,Z6307,Z2139,Z2139⟩,⟨(R u63 Z3237 63),(R Z7192 u34 34),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),(R (R Z4735 u76 76) u86 86),(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u90 Z1319 90),(R Z5481 u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨(R u49 Z2509 49),(R Z6722 u6 6),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3454,(R Z7434 u34 34),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z531 15),(R Z4918 u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1470,(R Z5735 u106 106),Z1470,Z1470⟩,⟨(R u63 Z2811 63),(R Z6901 u6 6),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3703,(R (R (R Z7763 u34 34) u46 46) u116 116),Z3703,Z3703⟩⟩,⟨⟨(R u15 Z728 15),(R Z5073 u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R (R Z1759 u102 102) u106 106),Z5958,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u127 Z3061 127),(R (R (R Z7012 u6 6) u37 37) u46 46),(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3990⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4516 u36 36),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u54 Z1083 54),(R Z5362 u86 86),(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨Z2230,(R Z6495 u34 34),Z2230,Z2230⟩,⟨(R u127 Z3261 127),Z7247,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z343 79),Z4765,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1337 90),(R (R Z5610 u36 36) u106 106),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u113 Z2537 113),Z6753,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3503,(R Z7631 u116 116),Z3503,Z3503⟩⟩,⟨⟨Z586,(R (R Z4956 u36 36) u76 76),Z586,Z586⟩,⟨Z1503,(R Z5767 u36 36),Z1503,Z1503⟩,⟨Z2859,(R (R Z6922 u6 6) u34 34),Z2859,Z2859⟩,⟨Z3739,(R (R Z7837 u46 46) u116 116),Z3739,Z3739⟩⟩,⟨⟨(R (R u79 Z757 79) u111 111),Z5116,(R (R u79 Z757 79) u111 111),(R (R u79 Z757 79) u111 111)⟩,⟨Z1813,(R Z6038 u6 6),Z1813,Z1813⟩,⟨Z3109,Z7048,Z3109,Z3109⟩,Z4046⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4578 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u88 Z1165 88),(R (R Z5390 u86 86) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u112 Z2285 112),(R Z6566 u34 34),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u127 (R u112 Z3298 112) 127),Z7294,(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z406,Z4838,Z406,Z406⟩,⟨Z1375,Z5651,Z1375,Z1375⟩,⟨(R u49 Z2610 49),Z6824,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3557,(R Z7666 u37 37),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z657 79),(R Z5004 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1536,(R Z5817 u106 106),Z1536,Z1536⟩,⟨(R u113 Z2953 113),(R Z6960 u6 6),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3814⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5142,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1920 u102 102),Z6147,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z3151 127),(R Z7108 u34 34),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4186⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4320,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u84 Z949 84),Z5182,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2104,Z6250,Z2104,Z2104⟩,⟨Z3219,(R Z7151 u37 37),Z3219,Z3219⟩⟩,⟨⟨(R u65 Z226 65),Z4684,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1260 u26 26),(R Z5436 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u112 Z2390 112),(R (R Z6691 u46 46) u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3412,(R Z7389 u116 116),Z3412,Z3412⟩⟩,⟨⟨Z472,Z4891,Z472,Z472⟩,⟨(R u84 Z1425 84),Z5707,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2750 u118 118),(R Z6886 u6 6),(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3620,(R (R Z7742 u34 34) u37 37),Z3620,Z3620⟩⟩,⟨⟨Z710,(R (R Z5039 u76 76) u106 106),Z710,Z710⟩,⟨(R Z1631 u24 24),Z5856,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u63 Z3019 63),(R (R Z6992 u6 6) u34 34),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4440,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1038,(R Z5347 u86 86),Z1038,Z1038⟩,⟨(R (R Z2157 u34 34) u46 46),(R Z6319 u37 37),(R (R Z2157 u34 34) u46 46),(R (R Z2157 u34 34) u46 46)⟩,⟨(R u63 Z3242 63),Z7226,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z300,(R Z4743 u76 76),Z300,Z300⟩,⟨(R u90 Z1323 90),(R Z5493 u106 106),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u113 Z2525 113),(R (R Z6727 u6 6) u46 46),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,(R Z7462 u37 37),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4939 u76 76) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1480,Z5740,Z1480,Z1480⟩,⟨(R u63 Z2821 63),(R Z6906 u6 6),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3716,(R (R Z7773 u37 37) u116 116),Z3716,Z3716⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5078 u36 36) u86 86),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R (R Z1763 u102 102) u106 106),Z5978,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z3071,(R (R Z7024 u6 6) u116 116),Z3071,Z3071⟩,Z4002⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4532,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1129,(R Z5367 u86 86),Z1129,Z1129⟩,⟨(R Z2238 u111 111),(R Z6534 u34 34),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3266 63),(R (R Z7253 u34 34) u46 46),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z353,(R Z4788 u86 86),Z353,Z353⟩,⟨Z1341,(R Z5615 u36 36),Z1341,Z1341⟩,⟨(R u54 (R u49 Z2542 49) 54),Z6759,(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,⟨Z3519,(R Z7640 u116 116),Z3519,Z3519⟩⟩,⟨⟨Z618,(R (R Z4981 u36 36) u76 76),Z618,Z618⟩,⟨Z1510,(R (R Z5772 u36 36) u106 106),Z1510,Z1510⟩,⟨(R (R (R Z2906 u104 104) u116 116) u118 118),(R Z6927 u6 6),(R (R (R Z2906 u104 104) u116 116) u118 118),(R (R (R Z2906 u104 104) u116 116) u118 118)⟩,⟨Z3765,(R Z7845 u46 46),Z3765,Z3765⟩⟩,⟨⟨(R u15 Z763 15),Z5125,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1846,(R Z6067 u6 6),Z1846,Z1846⟩,⟨(R Z3119 u116 116),Z7057,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨Z146,(R Z4588 u36 36),Z146,Z146⟩,⟨Z1181,(R Z5395 u86 86),Z1181,Z1181⟩,⟨(R (R Z2316 u37 37) u46 46),Z6583,(R (R Z2316 u37 37) u46 46),(R (R Z2316 u37 37) u46 46)⟩,⟨Z3318,Z7331,Z3318,Z3318⟩⟩,⟨⟨(R u1 Z420 1),Z4856,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1387,Z5657,Z1387,Z1387⟩,⟨(R u113 Z2635 113),Z6833,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3575,(R Z7679 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z669,(R Z5009 u76 76),Z669,Z669⟩,⟨(R u90 Z1545 90),(R Z5822 u106 106),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2961,(R Z6971 u6 6),Z2961,Z2961⟩,Z3847⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5149 u36 36),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2015,Z6167,Z2015,Z2015⟩,⟨(R u127 Z3162 127),Z7117,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R Z4266 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4330 u36 36),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z961,Z5191,Z961,Z961⟩,⟨Z2109,Z6270,Z2109,Z2109⟩,⟨Z3226,(R Z7163 u46 46),Z3226,Z3226⟩⟩,⟨⟨(R u65 Z237 65),Z4704,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u90 Z1267 90),(R Z5454 u36 36),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6713 u6 6),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3420,Z7411,Z3420,Z3420⟩⟩,⟨⟨(R u90 Z491 90),Z4902,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u90 Z1433 90),(R Z5712 u36 36),(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u54 Z2768 54),(R (R Z6891 u6 6) u34 34),(R u54 Z2768 54),(R u54 Z2768 54)⟩,⟨Z3647,(R (R Z7747 u34 34) u37 37),Z3647,Z3647⟩⟩,⟨⟨Z715,(R Z5044 u76 76),Z715,Z715⟩,⟨Z1655,Z5868,Z1655,Z1655⟩,⟨(R u63 Z3035 63),(R (R (R Z6997 u6 6) u34 34) u46 46),(R u63 Z3035 63),(R u63 Z3035 63)⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4476 u36 36),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1064,(R Z5352 u86 86),Z1064,Z1064⟩,⟨Z2214,Z6414,Z2214,Z2214⟩,⟨(R u127 Z3249 127),(R Z7235 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4749 u76 76),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1328 90),Z5592,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u113 Z2529 113),Z6733,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3488,Z7587,Z3488,Z3488⟩⟩,⟨⟨Z573,(R (R Z4944 u76 76) u86 86),Z573,Z573⟩,⟨Z1491,Z5750,Z1491,Z1491⟩,⟨(R u127 Z2840 127),(R Z6911 u6 6),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3724,Z7790,Z3724,Z3724⟩⟩,⟨⟨(R u79 Z743 79),(R Z5083 u86 86),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1789 u36 36),Z6006,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z3086,(R Z7030 u6 6),Z3086,Z3086⟩,Z4020⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4550,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1151 u24 24),(R Z5372 u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2245,(R Z6546 u34 34),Z2245,Z2245⟩,⟨(R u63 Z3273 63),(R (R Z7269 u37 37) u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z380,(R Z4796 u86 86),Z380,Z380⟩,⟨Z1349,(R Z5635 u106 106),Z1349,Z1349⟩,⟨(R u54 (R u49 Z2548 49) 54),Z6782,(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,⟨Z3531,(R Z7647 u34 34),Z3531,Z3531⟩⟩,⟨⟨(R u15 Z632 15),(R Z4988 u76 76),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1520,(R Z5777 u36 36),Z1520,Z1520⟩,⟨(R u49 Z2927 49),(R Z6933 u6 6),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3793⟩,⟨⟨(R u79 Z787 79),Z5130,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z6083 u6 6),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R Z3123 u116 116),Z7070,(R Z3123 u116 116),(R Z3123 u116 116)⟩,(R Z4120 u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z4640,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R u88 Z1216 88),(R (R Z5400 u86 86) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2327,(R (R Z6615 u37 37) u46 46),Z2327,Z2327⟩,⟨Z3324,(R Z7343 u34 34),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4861 u36 36) u106 106),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1392,(R Z5667 u36 36),Z1392,Z1392⟩,⟨(R Z2668 u36 36),Z6838,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3591,(R (R Z7693 u34 34) u46 46),Z3591,Z3591⟩⟩,⟨⟨(R (R Z693 u6 6) u46 46),(R (R (R Z5014 u36 36) u76 76) u106 106),(R (R Z693 u6 6) u46 46),(R (R Z693 u6 6) u46 46)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5827,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2971,(R Z6976 u6 6),Z2971,Z2971⟩,Z3858⟩,⟨⟨(R Z887 u20 20),(R Z5154 u36 36),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z6195 u34 34),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z3166 127),Z7123,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4276 u36 36) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4342 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R Z5324 u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R Z2131 u106 106),Z6290,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3232 63),Z7177,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z275,Z4726,Z275,Z275⟩,⟨Z1287,(R (R Z5466 u36 36) u106 106),Z1287,Z1287⟩,⟨(R u112 (R (R Z2502 u104 104) u111 111) 112),(R Z6718 u6 6),(R u112 (R (R Z2502 u104 104) u111 111) 112),(R u112 (R (R Z2502 u104 104) u111 111) 112)⟩,⟨Z3439,(R Z7424 u34 34),Z3439,Z3439⟩⟩,⟨⟨(R u15 Z513 15),(R Z4910 u76 76),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1452,Z5726,Z1452,Z1452⟩,⟨(R u54 (R u38 Z2773 38) 54),(R Z6896 u6 6),(R u54 (R u38 Z2773 38) 54),(R u54 (R u38 Z2773 38) 54)⟩,⟨Z3691,(R Z7758 u34 34),Z3691,Z3691⟩⟩,⟨⟨Z719,(R Z5050 u76 76),Z719,Z719⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5911,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u127 Z3050 127),(R (R Z7005 u6 6) u46 46),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z3911 u86 86)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4504,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1072 u86 86),(R Z5357 u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2223,(R Z6454 u34 34),Z2223,Z2223⟩,⟨(R u127 Z3254 127),Z7242,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z334 79),Z4757,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u90 Z1333 90),(R Z5601 u106 106),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 Z2533 113),Z6743,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3495,Z7604,Z3495,Z3495⟩⟩,⟨⟨Z580,(R (R Z4949 u76 76) u86 86),Z580,Z580⟩,⟨Z1497,(R Z5762 u36 36),Z1497,Z1497⟩,⟨(R u127 Z2849 127),(R Z6916 u6 6),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3733,(R (R Z7809 u37 37) u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u79 Z748 79),(R Z5092 u36 36),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1799,Z6027,Z1799,Z1799⟩,⟨Z3094,Z7038,Z3094,Z3094⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4568 u36 36),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 Z1158 88),(R (R Z5377 u36 36) u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2263 u36 36) u48 48),(R (R Z6554 u34 34) u46 46),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u127 Z3294 127),(R Z7284 u116 116),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4806 u106 106),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1364,Z5640,Z1364,Z1364⟩,⟨(R u113 Z2577 113),Z6817,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3540,Z7655,Z3540,Z3540⟩⟩,⟨⟨(R u79 Z646 79),(R Z4999 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1527 90),(R Z5782 u36 36),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2943 113),(R Z6937 u6 6),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3800⟩,⟨⟨Z811,Z5137,Z811,Z811⟩,⟨Z1911,Z6102,Z1911,Z1911⟩,⟨(R u63 Z3127 63),(R Z7078 u46 46),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4130⟩⟩,⟨⟨⟨(R u84 Z177 84),(R Z4662 u106 106),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R u88 Z1228 88),(R Z5406 u86 86),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2338,Z6655,Z2338,Z2338⟩,⟨Z3351,Z7352,Z3351,Z3351⟩⟩,⟨⟨(R u65 Z447 65),(R Z4876 u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1401,(R Z5690 u106 106),Z1401,Z1401⟩,⟨(R (R Z2673 u20 20) u36 36),(R (R Z6845 u34 34) u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3602,(R (R Z7708 u37 37) u46 46),Z3602,Z3602⟩⟩,⟨⟨(R (R Z697 u6 6) u46 46),(R (R Z5019 u36 36) u76 76),(R (R Z697 u6 6) u46 46),(R (R Z697 u6 6) u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5840 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R Z2990 u26 26),(R Z6981 u6 6),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3863⟩,⟨⟨(R u90 (R u84 Z905 84) 90),Z5169,(R u90 (R u84 Z905 84) 90),(R u90 (R u84 Z905 84) 90)⟩,⟨(R Z2029 u111 111),(R Z6222 u116 116),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u54 Z3186 54),(R Z7132 u34 34),(R u54 Z3186 54),(R u54 Z3186 54)⟩,(R (R Z4286 u86 86) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4306 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z940 u20 20),Z5178,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R u40 (R Z2055 u36 36) 40) u48 48),Z6235,(R (R u40 (R Z2055 u36 36) 40) u48 48),(R (R u40 (R Z2055 u36 36) 40) u48 48)⟩,⟨Z3213,Z7144,Z3213,Z3213⟩⟩,⟨⟨(R u1 Z211 1),(R Z4672 u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1256 u26 26),(R Z5415 u86 86),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2347 u111 111),(R Z6675 u46 46),(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3393,Z7365,Z3393,Z3393⟩⟩,⟨⟨Z459,(R Z4886 u106 106),Z459,Z459⟩,⟨(R u90 Z1421 90),Z5700,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u113 Z2743 113),(R (R Z6878 u46 46) u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3617,Z7726,Z3617,Z3617⟩⟩,⟨⟨Z706,(R Z5033 u76 76),Z706,Z706⟩,⟨(R Z1628 u24 24),(R Z5852 u106 106),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u90 Z3009 90),(R (R Z6988 u6 6) u46 46),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3874⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4366,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,(R Z5344 u86 86),Z1023,Z1023⟩,⟨Z2140,(R Z6310 u34 34),Z2140,Z2140⟩,⟨(R u63 Z3238 63),(R Z7194 u37 37),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4738 u76 76),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1320 90),(R Z5488 u106 106),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u49 Z2514 49),(R (R Z6723 u6 6) u37 37),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3456,(R Z7436 u37 37),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z550 79),(R Z4919 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,(R Z5736 u106 106),Z1471,Z1471⟩,⟨(R u63 Z2814 63),(R Z6902 u6 6),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3704,(R (R Z7765 u34 34) u46 46),Z3704,Z3704⟩⟩,⟨⟨(R u15 Z730 15),(R Z5075 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R Z1760 u102 102) u106 106),Z5962,(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u127 Z3062 127),(R (R (R Z7013 u6 6) u37 37) u116 116),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z3992⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4524,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u54 Z1085 54),(R (R Z5363 u36 36) u86 86),(R u54 Z1085 54),(R u54 Z1085 54)⟩,⟨Z2235,(R Z6503 u37 37),Z2235,Z2235⟩,⟨(R u127 (R Z3263 u111 111) 127),(R (R Z7249 u34 34) u37 37),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4767,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1338 90),(R Z5611 u36 36),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u113 Z2538 113),(R Z6754 u34 34),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3505,(R Z7633 u34 34),Z3505,Z3505⟩⟩,⟨⟨Z587,(R (R Z4959 u76 76) u106 106),Z587,Z587⟩,⟨Z1504,(R (R Z5768 u36 36) u106 106),Z1504,Z1504⟩,⟨(R u54 (R u40 Z2862 40) 54),(R Z6923 u6 6),(R u54 (R u40 Z2862 40) 54),(R u54 (R u40 Z2862 40) 54)⟩,⟨Z3741,(R Z7839 u46 46),Z3741,Z3741⟩⟩,⟨⟨(R u15 Z759 15),(R Z5117 u36 36),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1814,(R Z6059 u6 6),Z1814,Z1814⟩,⟨Z3113,(R Z7049 u46 46),Z3113,Z3113⟩,Z4047⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4579 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1167,(R Z5391 u86 86),Z1167,Z1167⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6567 u34 34),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3299 127),Z7295,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u1 Z411 1),Z4848,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1381,Z5652,Z1381,Z1381⟩,⟨(R u113 Z2632 113),(R Z6826 u116 116),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3559,Z7673,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z5005 u76 76) u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1538 90),(R Z5818 u106 106),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2955 113),(R Z6966 u6 6),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3823⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5145,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1922 u102 102),Z6151,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z3152 127),(R Z7110 u37 37),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4188⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4322,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z950 84),Z5184,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2105,(R Z6254 u34 34),Z2105,Z2105⟩,⟨Z3222,(R Z7159 u46 46),Z3222,Z3222⟩⟩,⟨⟨(R u65 Z227 65),Z4688,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1262 90),Z5437,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6699 u46 46),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3413,Z7391,Z3413,Z3413⟩⟩,⟨⟨(R Z480 u26 26),Z4893,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1427,(R Z5709 u36 36),Z1427,Z1427⟩,⟨(R u54 Z2762 54),(R Z6888 u6 6),(R u54 Z2762 54),(R u54 Z2762 54)⟩,⟨Z3642,(R (R Z7743 u34 34) u37 37),Z3642,Z3642⟩⟩,⟨⟨Z711,(R (R Z5040 u76 76) u106 106),Z711,Z711⟩,⟨(R u88 Z1643 88),Z5860,(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R u63 Z3023 63),(R (R (R Z6993 u6 6) u34 34) u37 37),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4466,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1045,(R Z5349 u86 86),Z1045,Z1045⟩,⟨Z2189,Z6346,Z2189,Z2189⟩,⟨(R u63 Z3244 63),Z7227,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4744 u76 76) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R u90 Z1324 90),Z5506,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2526 113),(R (R Z6728 u6 6) u116 116),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3464,Z7567,Z3464,Z3464⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4940 u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1481,Z5741,Z1481,Z1481⟩,⟨(R u63 Z2826 63),(R (R Z6907 u6 6) u34 34),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3718,(R Z7775 u37 37),Z3718,Z3718⟩⟩,⟨⟨(R u15 Z737 15),(R Z5080 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1765,(R Z5990 u34 34),Z1765,Z1765⟩,⟨Z3073,(R Z7026 u6 6),Z3073,Z3073⟩,Z4006⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4536,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1141,(R Z5368 u86 86),Z1141,Z1141⟩,⟨(R Z2240 u111 111),(R Z6535 u34 34),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3268 63),(R (R Z7254 u34 34) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u40 Z360 40),(R (R Z4789 u36 36) u86 86),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1343,(R Z5616 u36 36),Z1343,Z1343⟩,⟨(R u49 Z2543 49),(R Z6761 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3521,Z7642,Z3521,Z3521⟩⟩,⟨⟨(R u15 Z620 15),(R Z4983 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1514,(R (R Z5773 u36 36) u106 106),Z1514,Z1514⟩,⟨Z2912,(R (R Z6928 u6 6) u46 46),Z2912,Z2912⟩,⟨Z3767,(R (R Z7850 u46 46) u116 116),Z3767,Z3767⟩⟩,⟨⟨(R u15 Z764 15),Z5126,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1848,(R (R Z6070 u6 6) u37 37),Z1848,Z1848⟩,⟨Z3120,(R Z7058 u34 34),Z3120,Z3120⟩,(R Z4080 u76 76)⟩⟩,⟨⟨⟨Z152,(R Z4624 u106 106),Z152,Z152⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5396 u86 86),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨(R Z2318 u46 46),Z6598,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨Z3319,Z7332,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z423 1),Z4857,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1388,Z5660,Z1388,Z1388⟩,⟨(R u113 Z2636 113),Z6834,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3578,Z7681,Z3578,Z3578⟩⟩,⟨⟨Z671,(R Z5010 u76 76),Z671,Z671⟩,⟨(R Z1550 u86 86),Z5823,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2965,(R (R Z6972 u6 6) u34 34),Z2965,Z2965⟩,Z3848⟩,⟨⟨Z864,(R (R Z5150 u36 36) u106 106),Z864,Z864⟩,⟨Z2016,Z6170,Z2016,Z2016⟩,⟨(R u127 Z3163 127),(R Z7118 u34 34),(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R Z4270 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4332 u36 36),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z969,Z5192,Z969,Z969⟩,⟨Z2121,Z6274,Z2121,Z2121⟩,⟨(R Z3227 u118 118),(R Z7164 u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u65 Z238 65),Z4706,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1268 90),(R Z5457 u106 106),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u112 Z2492 112),(R Z6714 u6 6),(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3432,Z7412,Z3432,Z3432⟩⟩,⟨⟨(R u90 Z502 90),Z4903,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u90 (R u84 Z1435 84) 90),(R Z5714 u36 36),(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R u54 (R u38 Z2769 38) 54),(R Z6892 u6 6),(R u54 (R u38 Z2769 38) 54),(R u54 (R u38 Z2769 38) 54)⟩,⟨Z3649,(R Z7754 u34 34),Z3649,Z3649⟩⟩,⟨⟨Z716,(R Z5045 u76 76),Z716,Z716⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5872,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u63 Z3037 63),(R (R (R Z6998 u6 6) u34 34) u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4484,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1065,(R (R Z5353 u36 36) u86 86),Z1065,Z1065⟩,⟨Z2217,Z6426,Z2217,Z2217⟩,⟨(R u127 Z3250 127),Z7237,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z320 15),(R Z4750 u76 76),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1330 90),Z5596,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u113 Z2530 113),Z6737,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3489,(R (R Z7593 u34 34) u46 46),Z3489,Z3489⟩⟩,⟨⟨Z576,(R (R (R Z4945 u76 76) u86 86) u106 106),Z576,Z576⟩,⟨Z1494,Z5751,Z1494,Z1494⟩,⟨(R u127 Z2841 127),(R Z6912 u6 6),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3725,(R Z7795 u116 116),Z3725,Z3725⟩⟩,⟨⟨(R u79 Z744 79),(R Z5085 u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1796,Z6011,Z1796,Z1796⟩,⟨Z3087,(R (R (R Z7031 u6 6) u46 46) u116 116),Z3087,Z3087⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4552,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1153 u24 24),(R (R Z5374 u36 36) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2246,(R Z6547 u34 34),Z2246,Z2246⟩,⟨(R u127 Z3291 127),(R Z7271 u37 37),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4797 u86 86),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1355,(R Z5636 u106 106),Z1355,Z1355⟩,⟨(R u49 Z2550 49),(R Z6783 u34 34),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3533,(R (R Z7648 u34 34) u46 46),Z3533,Z3533⟩⟩,⟨⟨(R u15 Z634 15),(R Z4990 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R Z1521 u26 26),(R Z5778 u36 36),(R Z1521 u26 26),(R Z1521 u26 26)⟩,⟨(R u49 Z2930 49),(R Z6934 u6 6),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3794⟩,⟨⟨(R u112 (R u79 Z788 79) 112),Z5132,(R u112 (R u79 Z788 79) 112),(R u112 (R u79 Z788 79) 112)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z6087 u6 6) u46 46),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨Z3124,Z7071,Z3124,Z3124⟩,(R Z4125 u86 86)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z4644,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5401 u86 86) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2328,(R (R Z6618 u37 37) u116 116),Z2328,Z2328⟩,⟨Z3325,Z7344,Z3325,Z3325⟩⟩,⟨⟨(R u65 Z440 65),(R Z4863 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1393,(R Z5669 u36 36),Z1393,Z1393⟩,⟨(R (R Z2670 u20 20) u36 36),(R (R Z6840 u34 34) u37 37),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3593,(R (R Z7694 u34 34) u116 116),Z3593,Z3593⟩⟩,⟨⟨(R Z694 u46 46),(R (R Z5015 u36 36) u76 76),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5835,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2977,(R Z6977 u6 6),Z2977,Z2977⟩,Z3859⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R Z5156 u36 36),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R Z2025 u104 104) u111 111),Z6198,(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨Z3175,(R Z7124 u46 46),Z3175,Z3175⟩,(R Z4281 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4346,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z5326 u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨(R Z2133 u106 106),Z6298,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3233 63),(R Z7178 u34 34),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z284,Z4728,Z284,Z284⟩,⟨(R u90 Z1315 90),(R Z5470 u36 36),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u112 (R Z2503 u111 111) 112),(R Z6719 u6 6),(R u112 (R Z2503 u111 111) 112),(R u112 (R Z2503 u111 111) 112)⟩,⟨Z3446,Z7429,Z3446,Z3446⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4911 u36 36) u76 76),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1464,Z5729,Z1464,Z1464⟩,⟨(R u54 Z2775 54),(R (R Z6897 u6 6) u46 46),(R u54 Z2775 54),(R u54 Z2775 54)⟩,⟨Z3694,(R (R Z7759 u34 34) u46 46),Z3694,Z3694⟩⟩,⟨⟨Z720,(R Z5054 u76 76),Z720,Z720⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5915 u34 34),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 Z3051 127),(R (R Z7006 u6 6) u116 116),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4506,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1074 u86 86),(R Z5358 u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2224,Z6474,Z2224,Z2224⟩,⟨(R u127 Z3256 127),Z7243,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4758 u36 36),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u90 Z1334 90),Z5603,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2534 113),Z6747,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3496,(R (R Z7609 u37 37) u116 116),Z3496,Z3496⟩⟩,⟨⟨Z581,(R (R Z4950 u76 76) u86 86),Z581,Z581⟩,⟨Z1499,(R Z5763 u36 36),Z1499,Z1499⟩,⟨(R u127 Z2850 127),(R Z6917 u6 6),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3735,(R (R (R Z7812 u37 37) u46 46) u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u79 Z749 79),Z5094,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1800,(R Z6030 u6 6),Z1800,Z1800⟩,⟨Z3096,Z7041,Z3096,Z3096⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4570 u36 36),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1159 88),(R (R Z5379 u36 36) u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R Z2264 u36 36) u48 48),(R (R Z6555 u34 34) u46 46),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R u127 Z3295 127),Z7286,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u88 Z393 88),Z4827,(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1366,Z5644,Z1366,Z1366⟩,⟨(R (R Z2593 u116 116) u118 118),Z6818,(R (R Z2593 u116 116) u118 118),(R (R Z2593 u116 116) u118 118)⟩,⟨Z3542,(R Z7657 u116 116),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z647 79),(R Z5000 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1529,(R Z5786 u36 36),Z1529,Z1529⟩,⟨(R u113 Z2946 113),(R Z6941 u6 6),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3810⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5138 u36 36),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,Z6106,Z1912,Z1912⟩,⟨(R u63 Z3128 63),Z7081,(R u63 Z3128 63),(R u63 Z3128 63)⟩,Z4142⟩⟩,⟨⟨⟨(R u84 Z179 84),(R Z4663 u106 106),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z5407 u86 86),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨(R Z2342 u111 111),(R Z6659 u46 46),(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨Z3352,(R Z7356 u34 34),Z3352,Z3352⟩⟩,⟨⟨(R u65 Z449 65),Z4877,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1404,(R Z5692 u106 106),Z1404,Z1404⟩,⟨Z2700,(R Z6847 u34 34),Z2700,Z2700⟩,⟨Z3613,(R (R Z7709 u37 37) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z702,(R (R Z5020 u36 36) u76 76),Z702,Z702⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5842 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u90 Z2995 90),(R (R Z6982 u6 6) u34 34),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3864⟩,⟨⟨(R u84 Z906 84),Z5170,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 (R u38 Z2033 38) 40),(R Z6223 u116 116),(R u40 (R u38 Z2033 38) 40),(R u40 (R u38 Z2033 38) 40)⟩,⟨(R u54 Z3192 54),(R (R Z7133 u34 34) u46 46),(R u54 Z3192 54),(R u54 Z3192 54)⟩,(R (R Z4288 u86 86) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28307 ok28307)
