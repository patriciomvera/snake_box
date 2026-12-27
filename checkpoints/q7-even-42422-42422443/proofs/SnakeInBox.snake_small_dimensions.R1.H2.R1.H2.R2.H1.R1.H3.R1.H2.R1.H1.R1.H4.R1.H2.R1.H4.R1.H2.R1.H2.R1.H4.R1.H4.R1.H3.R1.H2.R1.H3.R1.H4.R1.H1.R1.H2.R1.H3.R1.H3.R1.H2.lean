import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s36221 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 1062968271261499442) (lf 57349)) (node (lf 8117414155484147122316) (lf 837753097467363352) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 14698537163) (lf 122609640030271) (lf 14698537163) (lf 14698537163)) (node (lf 62129856946281) (lf 1098971775351734280) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 2885902347) (lf 3482023) (lf 990902975675990090) (lf 2885902347)) (node (lf 837765199679471754) (lf 900805692213428252) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 64327672045651) (lf 860290892853379092) (lf 64327672045651) (lf 64327672045651)) (node (lf 9150697582724241866934) (lf 7305676342096147333132) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1812111379) (lf 102259078152236) (lf 1812111379) (lf 1812111379)) (node (lf 12282388631) (lf 1135017065582231596) (lf 12282388631) (lf 12282388631)) (node (lf 6241869909) (lf 1004418177570586674) (lf 6241869909) (lf 6241869909)) (node (lf 9445872513900345131228) (lf 7453286327881157722132) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1261025489527685128) (lf 7379382255796850196496) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 516143) (lf 981884780365381686) (lf 516143) (lf 516143)) (node (lf 6912794663) (lf 122610043732050) (lf 6912794663) (lf 6912794663)) (node (lf 3440913) (lf 945864778902454310) (lf 3440913) (lf 3440913)))) (node (node (node (lf 1204363) (lf 3342667) (lf 9002902924058358759484) (lf 1204363)) (node (lf 1564827) (lf 981868287690801176) (lf 1564827) (lf 1564827)) (node (lf 1613965) (lf 107764957872136) (lf 1613965) (lf 1613965)) (node (lf 7986896947) (lf 103361072824328) (lf 7986896947) (lf 7986896947))) (node (node (lf 24740957921293) (lf 3375485) (lf 1099008065946943596) (lf 24740957921293)) (node (lf 1433647) (lf 1116978477548601372) (lf 1433647) (lf 1433647)) (node (lf 1540295949585891398) (lf 1062972117538930708) (lf 1540295949585891398) (lf 1540295949585891398)) (node (lf 2056315) (lf 846753702739410956) (lf 2056315) (lf 2056315))) (node (node (lf 14161436819) (lf 10939269172) (lf 14161436819) (lf 14161436819)) (node (lf 103916399648939) (lf 1116988373152989230) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827031) (lf 118760075132988) (lf 1827031) (lf 1827031)) (node (lf 2105567) (lf 8117450179329202356244) (lf 2105567) (lf 2105567))) (node (node (lf 6107389979) (lf 79170474704912) (lf 6107389979) (lf 6107389979)) (node (lf 1663171) (lf 1117002666804314176) (lf 1663171) (lf 1663171)) (node (lf 7449960523) (lf 122610311299164) (lf 7449960523) (lf 7449960523)) (node (lf 3522845) (lf 7748479281151949111338) (lf 3522845) (lf 3522845)))) (node (node (node (lf 565253) (lf 3490135) (lf 9003074060844199149628) (lf 565253)) (node (lf 270353) (lf 9298140881439586730008) (lf 270353) (lf 270353)) (node (lf 13893165199) (lf 1004384090159480844) (lf 13893165199) (lf 13893165199)) (node (lf 68727329415253) (lf 990907372917112840) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 3154255887) (lf 837759150552727568) (lf 3154255887) (lf 3154255887)) (node (lf 63225610018867) (lf 5637570604) (lf 63225610018867) (lf 63225610018867)) (node (lf 9076798001593970114710) (lf 14497079334) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16846119099) (lf 8117513225325939146764) (lf 16846119099) (lf 16846119099))) (node (node (lf 86321931657363) (lf 113260637044800) (lf 86321931657363) (lf 86321931657363)) (node (lf 35738222026797) (lf 102258876825652) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990885) (lf 118760410701892) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 118757188763668) (lf 8658067521) (lf 8658067521))) (node (node (lf 51129505521685) (lf 1080943082922835984) (lf 51129505521685) (lf 51129505521685)) (node (lf 98531217821732469624815622) (lf 1080983764853276736) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 62129722712109) (lf 882782497342062600) (lf 62129722712109) (lf 62129722712109)) (node (lf 3326247) (lf 990910676686569514) (lf 3326247) (lf 3326247)))) (node (node (node (lf 108861718642823) (lf 3195235) (lf 9003002007648207601732) (lf 108861718642823)) (node (lf 56628003266567) (lf 85766202359836) (lf 56628003266567) (lf 56628003266567)) (node (lf 50033483997203) (lf 122610043158540) (lf 50033483997203) (lf 50033483997203)) (node (lf 138555110105316) (lf 7748299120674179547148) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 9346855575561) (lf 89620667072540) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074931) (lf 1116994970222805036) (lf 4094074931) (lf 4094074931)) (node (lf 67626072694859) (lf 1004418177033715754) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067245805) (lf 891794094777745428) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10268893331) (lf 927851485340483656) (lf 10268893331) (lf 10268893331)) (node (lf 68723570810925) (lf 1080973869248479284) (lf 68723570810925) (lf 68723570810925)) (node (lf 7315693637) (lf 1062958376529264710) (lf 7315693637) (lf 7315693637)) (node (lf 3260675) (lf 891810587452260390) (lf 3260675) (lf 3260675))) (node (node (lf 121506572230797) (lf 702645109048705048) (lf 121506572230797) (lf 121506572230797)) (node (lf 57729259986953) (lf 981902372551442516) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584211047) (lf 990873288056143880) (lf 7584211047) (lf 7584211047)) (node (lf 3506487) (lf 9002857882564526833714) (lf 3506487) (lf 3506487))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 1062947375842918450) (lf 155655)) (node (lf 270351) (lf 83568521281560) (lf 270351) (lf 270351)) (node (lf 1663173) (lf 105012755791880) (lf 1663173) (lf 1663173)) (node (lf 1657395039200723052) (lf 909824986230177800) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 10403029131) (lf 3195253) (lf 118761349513298) (lf 10403029131)) (node (lf 8633913991695749628042) (lf 981870486714056732) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158293) (lf 1004411578487455764) (lf 64327135158293) (lf 64327135158293)) (node (lf 1693423836756623476) (lf 8707628891700623392780) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 5570224147) (lf 113260637044780) (lf 5570224147) (lf 5570224147)) (node (lf 1499289) (lf 119852807913516) (lf 1499289) (lf 1499289)) (node (lf 68725718605853) (lf 1004423675128807474) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 8707664924895688933396) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 14563877015) (lf 8855121781696298680336) (lf 14563877015) (lf 14563877015)) (node (lf 1441187619047702560) (lf 981886979388473402) (lf 1441187619047702560) (lf 1441187619047702560)) (node (lf 66528037642343) (lf 1062964973599031378) (lf 66528037642343) (lf 66528037642343)) (node (lf 3178773) (lf 1098993765584617510) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1597587) (lf 3490127) (lf 8117513251714218213436) (lf 1597587)) (node (lf 1826967) (lf 900803493995544600) (lf 1826967) (lf 1826967)) (node (lf 15906611397) (lf 122609640030216) (lf 15906611397) (lf 15906611397)) (node (lf 16577896691) (lf 118760409694216) (lf 16577896691) (lf 16577896691))) (node (node (lf 9887652997286160605194) (lf 3539325) (lf 1099008059235991656) (lf 9887652997286160605194)) (node (lf 11142328850567594819598) (lf 95661001654316) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 119311441748167) (lf 105015306240038) (lf 119311441748167) (lf 119311441748167)) (node (lf 8255332411) (lf 7748515293456293724172) (lf 8255332411) (lf 8255332411))) (node (node (lf 46730922074131) (lf 138546787147828) (lf 46730922074131) (lf 46730922074131)) (node (lf 138001394393259) (lf 900815587818078254) (lf 138001394393259) (lf 138001394393259)) (node (lf 193522637176864) (lf 103361072848956) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056415) (lf 972886381095862292) (lf 2056415) (lf 2056415))) (node (node (lf 14698127515) (lf 79170474770448) (lf 14698127515) (lf 14698127515)) (node (lf 11953868501719538221060) (lf 981897974504865856) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040960235) (lf 1099000919389798492) (lf 16040960235) (lf 16040960235)) (node (lf 3473695) (lf 8707709972986590625834) (lf 3473695) (lf 3473695)))) (node (node (node (lf 107762072780933) (lf 3440987) (lf 972888583340376132) (lf 107762072780933)) (node (lf 10805780625) (lf 837755296490553372) (lf 10805780625) (lf 10805780625)) (node (lf 1974479) (lf 1004396184787566604) (lf 1974479) (lf 1974479)) (node (lf 68727329169461) (lf 129756868476936) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 5301723143) (lf 927831143100301328) (lf 5301723143) (lf 5301723143)) (node (lf 63225878470707) (lf 136347495333932) (lf 63225878470707) (lf 63225878470707)) (node (lf 136903761928345) (lf 12818645030) (lf 136903761928345) (lf 136903761928345)) (node (lf 68727732084829) (lf 118756651892748) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 85772108734610) (lf 5637693504) (lf 85772108734610) (lf 85772108734610)) (node (lf 33539064504349) (lf 1116994970222805044) (lf 33539064504349) (lf 33539064504349)) (node (lf 1892515) (lf 107764958167108) (lf 1892515) (lf 1892515)) (node (lf 1056881) (lf 9003001981259928535060) (lf 1056881) (lf 1056881))) (node (node (lf 51131384569877) (lf 8043681215233716191248) (lf 51131384569877) (lf 51131384569877)) (node (lf 118210990497927) (lf 1135039055815114816) (lf 118210990497927) (lf 118210990497927)) (node (lf 110016824881924623630630956) (lf 118756651139080) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3309867) (lf 8707854088174666743850) (lf 3309867) (lf 3309867)))) (node (node (node (lf 40133852274697) (lf 3211625) (lf 972888583474593862) (lf 40133852274697)) (node (lf 1324114368627269638) (lf 981870486713958428) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 102158438020456222141603906) (lf 122604942589964) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8121147447) (lf 8707529812508821061644) (lf 8121147447) (lf 8121147447))) (node (node (lf 1224996691971784716) (lf 107212853215260) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 7852171315) (lf 5637668908) (lf 7852171315) (lf 7852171315)) (node (lf 12765696388745191309338) (lf 105014769811498) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 139105067180221) (lf 81370840088596) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12282159251) (lf 117660831105108) (lf 12282159251) (lf 12282159251)) (node (lf 95509714816837451367415836) (lf 1117005965339246644) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 827461) (lf 1004418179181199434) (lf 827461) (lf 827461)) (node (lf 3326211) (lf 882808885621522470) (lf 3326211) (lf 3326211))) (node (node (lf 121506840682645) (lf 8855139800492854706200) (lf 121506840682645) (lf 121506840682645)) (node (lf 14564270279) (lf 1117012562409111636) (lf 14564270279) (lf 14564270279)) (node (lf 7449960495) (lf 93461307244552) (lf 7449960495) (lf 7449960495)) (node (lf 3473723) (lf 882803390479368242) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3227975) (lf 7748515319844572790844) (lf 1106053)) (node (lf 10551816850932691550222) (lf 8855256894083166552088) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 14832722117) (lf 12818104328) (lf 14832722117) (lf 14832722117)) (node (lf 1974511) (lf 1062947375842476040) (lf 1974511) (lf 1974511))) (node (node (lf 11476885643) (lf 3252619) (lf 9003002015344788996178) (lf 11476885643)) (node (lf 33538124898317) (lf 900805693018800156) (lf 33538124898317) (lf 33538124898317)) (node (lf 64327135043605) (lf 1004418175557320724) (lf 64327135043605) (lf 64327135043605)) (node (lf 136905775554777) (lf 8117369110137863028748) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10134659219) (lf 131952334995500) (lf 10134659219) (lf 10134659219)) (node (lf 16644489368) (lf 1080981565829988396) (lf 16644489368) (lf 16644489368)) (node (lf 68725718556701) (lf 1062972119552196658) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 972880883537641492) (lf 1056879) (lf 1056879))) (node (node (lf 14563942553) (lf 702640710196887568) (lf 14563942553) (lf 14563942553)) (node (lf 1441222253865320480) (lf 9298059835337991585850) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 66528037642313) (lf 120960776134748) (lf 66528037642313) (lf 66528037642313)) (node (lf 3375385) (lf 129749620686886) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1409359877) (lf 3227987) (lf 118759873118268) (lf 1409359877)) (node (lf 2214830105) (lf 9150512885654113337368) (lf 2214830105) (lf 2214830105)) (node (lf 1062970471896088716) (lf 122610311200776) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 16577880275) (lf 1098986069003108360) (lf 16577880275) (lf 16577880275))) (node (node (lf 10537246859) (lf 3473791) (lf 10537246859) (lf 10537246859)) (node (lf 1071961176664260750) (lf 900815587817930796) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 119311441649815) (lf 122608163455014) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980599027) (lf 8707745985290935238668) (lf 16980599027) (lf 16980599027))) (node (node (lf 46732801155093) (lf 102265520652346) (lf 46732801155093) (lf 46732801155093)) (node (lf 138001260044443) (lf 1116988373153087534) (lf 138001260044443) (lf 138001260044443)) (node (lf 876645) (lf 1062972120223285308) (lf 876645) (lf 876645)) (node (lf 2023615) (lf 9002902902068126203924) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 837748699823554576) (lf 14698111115) (lf 14698111115)) (node (lf 13490495621) (lf 117653516222528) (lf 13490495621) (lf 13490495621)) (node (lf 16040943819) (lf 134155384815720) (lf 16040943819) (lf 16040943819)) (node (lf 3195173) (lf 882798992432857130) (lf 3195173) (lf 3195173)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 945863680867319876) (lf 2617319431)) (node (lf 6778429485) (lf 981870486713892892) (lf 6778429485) (lf 6778429485)) (node (lf 1974473) (lf 882810539720867852) (lf 1974473) (lf 1974473)) (node (lf 112434676543674628493180980) (lf 129749620686856) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 13892722831) (lf 1134996725959720976) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 900819985864507436) (lf 102816619585683) (lf 102816619585683)) (node (lf 1117012018962432152) (lf 134153237332006) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 68727329366109) (lf 8707854071681992327180) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1237015) (lf 119857706909760) (lf 1237015) (lf 1237015)) (node (lf 68723570860061) (lf 5637668916) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 1098986074036666436) (lf 1990819) (lf 1990819)) (node (lf 17249050865) (lf 846770192460890150) (lf 17249050865) (lf 17249050865))) (node (node (lf 85837127663781805736280084) (lf 1116971880478834704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 8486466157489772093634) (lf 1080973869248577608) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 13429788193594314358828) (lf 1098955282677071880) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3457327) (lf 9003074050948594499626) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9740205143287027277828) (lf 3195245) (lf 1062968272603676742) (lf 9740205143287027277828)) (node (lf 32438747488267) (lf 819740898383806492) (lf 32438747488267) (lf 32438747488267)) (node (lf 133605092909203) (lf 1099000914021089292) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712130791) (lf 846753699786440716) (lf 16712130791) (lf 16712130791))) (node (node (lf 9731956877) (lf 1080953531236483100) (lf 9731956877) (lf 9731956877)) (node (lf 64325524299797) (lf 136347495432236) (lf 64325524299797) (lf 64325524299797)) (node (lf 138003407855771) (lf 1098983323848310826) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719037) (lf 6936741465019331723284) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 14429905047) (lf 1135039058432458864) (lf 14429905047) (lf 14429905047)) (node (lf 138551150198940) (lf 138546787287092) (lf 138551150198940) (lf 138551150198940)) (node (lf 134156258156740) (lf 1004423676739420234) (lf 134156258156740) (lf 134156258156740)) (node (lf 3227913) (lf 103361072824358) (lf 3227913) (lf 3227913))) (node (node (lf 103914386137229) (lf 83567179038744) (lf 103914386137229) (lf 103914386137229)) (node (lf 58829979639883) (lf 8855419057754612645974) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 115454224154632) (lf 16175194319) (lf 16175194319)) (node (lf 3350935) (lf 891810589734125618) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3162443) (lf 8707746011679214305340) (lf 1597573)) (node (lf 1564833) (lf 900803493190172696) (lf 1564833) (lf 1564833)) (node (lf 14832722061) (lf 105015306240008) (lf 14832722061) (lf 14832722061)) (node (lf 1990771) (lf 909830483788398600) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 3506553) (lf 1062970472834891868) (lf 1155085)) (node (lf 7315365933) (lf 927827290783072284) (lf 7315365933) (lf 7315365933)) (node (lf 12544308434414017740820) (lf 1004423673115541524) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 17249018101) (lf 7453331359479384997900) (lf 17249018101) (lf 17249018101))) (node (node (lf 12013723795) (lf 95662008336430) (lf 12013723795) (lf 12013723795)) (node (lf 67623924949035) (lf 837765192095268910) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103053766813) (lf 1004410481660166204) (lf 139103053766813) (lf 139103053766813)) (node (lf 14093889000144529899582) (lf 9002857866071852417044) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 3959660571) (lf 79168327221264) (lf 3959660571) (lf 3959660571)) (node (lf 614467) (lf 927851479636181056) (lf 614467) (lf 614467)) (node (lf 13282196226605860028488) (lf 129757339123820) (lf 13282196226605860028488) (lf 13282196226605860028488)) (node (lf 3522841) (lf 9002812842170206535722) (lf 3522841) (lf 3522841)))) (node (node (node (lf 106501) (lf 3424597) (lf 8707854098070271393852) (lf 106501)) (node (lf 2214797329) (lf 1116976278525345816) (lf 2214797329) (lf 2214797329)) (node (lf 13893198023) (lf 129757338238984) (lf 13893198023) (lf 13893198023)) (node (lf 16309182643) (lf 118760812396552) (lf 16309182643) (lf 16309182643))) (node (node (lf 702640716170477700) (lf 10939293740) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 16107552912) (lf 102258474123308) (lf 16107552912) (lf 16107552912)) (node (lf 9076798002144061571270) (lf 122608834625574) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16846315739) (lf 8707754992490189996044) (lf 16846315739) (lf 16846315739))) (node (node (lf 83418980732527781374738436) (lf 1080966176089964602) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9224227824150619963546) (lf 100059853537332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942187) (lf 909834889686761540) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 8117513229723985657876) (lf 2105473) (lf 2105473))) (node (node (lf 51129237069845) (lf 927820693310537744) (lf 51129237069845) (lf 51129237069845)) (node (lf 47834058006599) (lf 138546787287104) (lf 47834058006599) (lf 47834058006599)) (node (lf 15772246187) (lf 76968364179464) (lf 15772246187) (lf 15772246187)) (node (lf 3326245) (lf 909820590197129258) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4764917767) (lf 3490145) (lf 1062968272469459012) (lf 4764917767)) (node (lf 160535408967684) (lf 783712101364776988) (lf 160535408967684) (lf 160535408967684)) (node (lf 1728595) (lf 1004413776973873164) (lf 1728595) (lf 1728595)) (node (lf 1135043461982863588) (lf 6272559594774731063308) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 13892706439) (lf 107212584779800) (lf 13892706439) (lf 13892706439)) (node (lf 1089973376620322978) (lf 900822184887795756) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 51133398278219) (lf 882810541734133802) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 9003074034455920082956) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 5838675991) (lf 136350381572160) (lf 5838675991) (lf 5838675991)) (node (lf 35738221912093) (lf 136347495432244) (lf 35738221912093) (lf 35738221912093)) (node (lf 7852597349) (lf 122610043633734) (lf 7852597349) (lf 7852597349)) (node (lf 3187075) (lf 1062942977795899430) (lf 3187075) (lf 3187075))) (node (node (lf 86322065875085) (lf 9150666003643397701648) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486466157489704943750) (lf 9298276015816687157320) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16980484325) (lf 882786895388639240) (lf 16980484325) (lf 16980484325)) (node (lf 3522869) (lf 972880885550907442) (lf 3522869) (lf 3522869)))) (node (node (node (lf 2885787659) (lf 3285391) (lf 1098987168515031110) (lf 2885787659)) (node (lf 10994736874783114616842) (lf 837755298235498524) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 1089988771729391762) (lf 1004396185324437524) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16577880247) (lf 1062926485121449996) (lf 16577880247) (lf 16577880247))) (node (node (lf 1187981) (lf 4496719916) (lf 1187981) (lf 1187981)) (node (lf 30239992635415) (lf 963880277192015916) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 1004410480989077554) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104664527069) (lf 9002776801278559600660) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 18143619751945) (lf 684626311687372816) (lf 18143619751945) (lf 18143619751945)) (node (lf 1564735) (lf 837769591886659638) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 1062972121162809418) (lf 7047274567) (lf 7047274567)) (node (lf 3244301) (lf 118760409694246) (lf 3244301) (lf 3244301))) (node (node (lf 6936696433977169445004) (lf 981868287690637336) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12175256455500754599946) (lf 14965792806) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911023) (lf 891806189405683720) (lf 16040911023) (lf 16040911023)) (node (lf 3473729) (lf 972892980178993202) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 1098997068280528946) (lf 90117)) (node (lf 8117414157133615890572) (lf 83567179104280) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 15772377291) (lf 14967046207) (lf 15772377291) (lf 15772377291)) (node (lf 70926084186217) (lf 846774590507466760) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5033385995) (lf 3506545) (lf 1062960569982451786) (lf 5033385995)) (node (lf 1053944579064422562) (lf 927827290380304412) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 51132995624981) (lf 1004406080929234964) (lf 51132995624981) (lf 51132995624981)) (node (lf 2039929) (lf 972870987395973132) (lf 2039929) (lf 2039929))) (node (node (lf 3422724115) (lf 10939269164) (lf 3422724115) (lf 3422724115)) (node (lf 16577388723) (lf 113255335444524) (lf 16577388723) (lf 16577388723)) (node (lf 8389369947) (lf 118760075051058) (lf 8389369947) (lf 8389369947)) (node (lf 9445872513900345131196) (lf 972875385979420692) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1261025489527668744) (lf 684626313834856464) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 1564859) (lf 900822184887844922) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 990907379560972370) (lf 16040911047) (lf 16040911047)) (node (lf 3457297) (lf 118760543928358) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1335435) (lf 3359055) (lf 909830485801779260) (lf 1335435)) (node (lf 1826971) (lf 1080947480969347096) (lf 1826971) (lf 1826971)) (node (lf 1941725) (lf 122608700391432) (lf 1941725) (lf 1941725)) (node (lf 8255332435) (lf 1062952873400696840) (lf 8255332435) (lf 8255332435))) (node (node (lf 80999653353768227677749252) (lf 3391869) (lf 1062970465587101788) (lf 80999653353768227677749252)) (node (lf 25841409253391) (lf 1134992876326518812) (lf 25841409253391) (lf 25841409253391)) (node (lf 1540295949585891350) (lf 1098983322371915796) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 8389615707) (lf 8707709956493916209164) (lf 8389615707) (lf 8389615707))) (node (node (lf 7748434236364146507923) (lf 4496818228) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 1135002771930906670) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827023) (lf 122610043551804) (lf 1827023) (lf 1827023)) (node (lf 2105535) (lf 882786897804951572) (lf 2105535) (lf 2105535))) (node (node (lf 10537361555) (lf 783705504295010320) (lf 10537361555) (lf 10537361555)) (node (lf 1728707) (lf 1135017065582231616) (lf 1728707) (lf 1728707)) (node (lf 8255266891) (lf 1062970471157170268) (lf 8255266891) (lf 8255266891)) (node (lf 3359007) (lf 972880885014036522) (lf 3359007) (lf 3359007)))) (node (node (node (lf 10000375941) (lf 3539287) (lf 972886384317087812) (lf 10000375941)) (node (lf 532513) (lf 9150666008041444212760) (lf 532513) (lf 532513)) (node (lf 131405532717255) (lf 105012756004876) (lf 131405532717255) (lf 131405532717255)) (node (lf 68727597867093) (lf 1098993765584617480) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 5301739535) (lf 89619861864464) (lf 5301739535) (lf 5301739535)) (node (lf 32439150206995) (lf 117653515960364) (lf 32439150206995) (lf 32439150206995)) (node (lf 136903762043081) (lf 14967046182) (lf 136903762043081) (lf 136903762043081)) (node (lf 9298289549712696230074) (lf 945832894541742092) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 86321931657349) (lf 113254932701248) (lf 86321931657349) (lf 86321931657349)) (node (lf 35738222026781) (lf 900822184887795764) (lf 35738222026781) (lf 35738222026781)) (node (lf 1876131) (lf 122610043617348) (lf 1876131) (lf 1876131)) (node (lf 8658034801) (lf 1062968269248233492) (lf 8658034801) (lf 8658034801))) (node (node (lf 51129505521677) (lf 1116971880478670864) (lf 51129505521677) (lf 51129505521677)) (node (lf 118211393167559) (lf 1117012562409111616) (lf 118211393167559) (lf 118211393167559)) (node (lf 68727060930605) (lf 891789696731021320) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162411) (lf 118758665158698) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13745036271623) (lf 3309923) (lf 1062957271447568452) (lf 13745036271623)) (node (lf 56628540137479) (lf 900805692213329948) (lf 56628540137479) (lf 56628540137479)) (node (lf 63228026216531) (lf 990896930777956364) (lf 63228026216531) (lf 63228026216531)) (node (lf 2023543) (lf 972858892767887372) (lf 2023543) (lf 2023543))) (node (node (lf 18143082815497) (lf 837759151358033948) (lf 18143082815497) (lf 18143082815497)) (node (lf 33538661834773) (lf 1135009369000722476) (lf 33538661834773) (lf 33538661834773)) (node (lf 50033349713947) (lf 118760074985514) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245789) (lf 945837291111497748) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10268893319) (lf 1117002666804314179) (lf 10268893319) (lf 10268893319)) (node (lf 68723570810909) (lf 1117002666804314164) (lf 68723570810909) (lf 68723570810909)) (node (lf 893029) (lf 1062972120894373958) (lf 893029) (lf 893029)) (node (lf 3285391) (lf 118759201587238) (lf 3285391) (lf 3285391))) (node (node (lf 121508719730843) (lf 7379400274593406222360) (lf 121508719730843) (lf 121508719730843)) (node (lf 57729259970569) (lf 1080981565829988436) (lf 57729259970569) (lf 57729259970569)) (node (lf 7584211023) (lf 81370839941128) (lf 7584211023) (lf 7584211023)) (node (lf 3522871) (lf 7305793456577180106802) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 1098976173398753330) (lf 548871)) (node (lf 221207) (lf 981868287690702872) (lf 221207) (lf 221207)) (node (lf 1810635) (lf 122604941836296) (lf 1810635) (lf 1810635)) (node (lf 1657395039200723048) (lf 118759201587208) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 11476770955) (lf 3277173) (lf 1062968273408983122) (lf 11476770955)) (node (lf 4094009387) (lf 1080949679992602652) (lf 4094009387) (lf 4094009387)) (node (lf 64327672045637) (lf 909832138022010900) (lf 64327672045637) (lf 64327672045637)) (node (lf 1693419988264583272) (lf 9002776796880513089548) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3422773267) (lf 10939433004) (lf 3422773267) (lf 3422773267)) (node (lf 2039991) (lf 131948912214060) (lf 2039991) (lf 2039991)) (node (lf 8389369941) (lf 105015306682418) (lf 8389369941) (lf 8389369941)) (node (lf 9445872510601273245884) (lf 9002812830075578630164) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 10805780629) (lf 9150269686876188377104) (lf 10805780629) (lf 10805780629)) (node (lf 1441222253865320508) (lf 1080966172667019322) (lf 1441222253865320508) (lf 1441222253865320508)) (node (lf 66527500755017) (lf 1062972121699680338) (lf 66527500755017) (lf 66527500755017)) (node (lf 3277077) (lf 14496366630) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7158066364012550996100) (lf 3539279) (lf 945859282820808764) (lf 7158066364012550996100)) (node (lf 1564815) (lf 927825091759816728) (lf 1564815) (lf 1564815)) (node (lf 14832672909) (lf 14497079304) (lf 14832672909) (lf 14832672909)) (node (lf 16846332147) (lf 990899676335603720) (lf 16846332147) (lf 16846332147))) (node (node (lf 9887652997285959254020) (lf 3359103) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11745452175) (lf 819750793317302316) (lf 11745452175) (lf 11745452175)) (node (lf 135804250415315) (lf 122607492284454) (lf 135804250415315) (lf 135804250415315)) (node (lf 8255266907) (lf 972885281047347212) (lf 8255266907) (lf 8255266907))) (node (node (lf 46731190509587) (lf 100066497396790) (lf 46731190509587) (lf 46731190509587)) (node (lf 138001394393243) (lf 927837185984954414) (lf 138001394393243) (lf 138001394393243)) (node (lf 193522637176864) (lf 105015977771068) (lf 193522637176864) (lf 193522637176864)) (node (lf 2056383) (lf 8117459186528457113620) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 963849490866274320) (lf 12550627475) (lf 12550627475)) (node (lf 11953940559313576148996) (lf 1080977167783411776) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16846266603) (lf 129755190755432) (lf 16846266603) (lf 16846266603)) (node (lf 3490079) (lf 9002857878166480322602) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1105927) (lf 3539291) (lf 909834883848290372) (lf 1105927)) (node (lf 88521156264080) (lf 85766202294300) (lf 88521156264080) (lf 88521156264080)) (node (lf 1695889) (lf 860285394758287372) (lf 1695889) (lf 1695889)) (node (lf 112434676557187077582389332) (lf 134154915053576) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 5301985295) (lf 89619862028304) (lf 5301985295) (lf 5301985295)) (node (lf 11289920815357227335731) (lf 138546787024940) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 136354006221000) (lf 14966128678) (lf 136354006221000) (lf 136354006221000)) (node (lf 70926889558125) (lf 1062968268711362572) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 83572884127876) (lf 13086916672) (lf 83572884127876) (lf 83572884127876)) (node (lf 68723570860085) (lf 1135009369000722484) (lf 68723570860085) (lf 68723570860085)) (node (lf 1990891) (lf 122608700686404) (lf 1990891) (lf 1990891)) (node (lf 8657969217) (lf 1062930883168501780) (lf 8657969217) (lf 8657969217))) (node (node (lf 51131384569869) (lf 9150485859658302554128) (lf 51131384569869) (lf 51131384569869)) (node (lf 127008023109831) (lf 1135043453861691456) (lf 127008023109831) (lf 127008023109831)) (node (lf 13429734148749317144620) (lf 990868890009567240) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3391789) (lf 9003001993354556440618) (lf 3391789) (lf 3391789)))) (node (node (node (lf 9739988966106397196292) (lf 3309929) (lf 972892981521170502) (lf 9739988966106397196292)) (node (lf 1324114369164140550) (lf 1080949679992504348) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 102158438002440724053245970) (lf 1062954524816015372) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7986896983) (lf 9002677717688710758412) (lf 7986896983) (lf 7986896983))) (node (node (lf 1224996691971784712) (lf 927831143905607708) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 64324987412501) (lf 117653516058668) (lf 64324987412501) (lf 64324987412501)) (node (lf 121510733439179) (lf 122606955855914) (lf 121510733439179) (lf 121510733439179)) (node (lf 139105067049149) (lf 1062930883167961108) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 14429642899) (lf 119857706909780) (lf 14429642899) (lf 14429642899)) (node (lf 139100906021021) (lf 117653516222516) (lf 139100906021021) (lf 139100906021021)) (node (lf 16443613413) (lf 118760813355082) (lf 16443613413) (lf 16443613413)) (node (lf 3350935) (lf 891816085010481190) (lf 3350935) (lf 3350935))) (node (node (lf 103914654638221) (lf 9297861658262689251352) (lf 103914654638221) (lf 103914654638221)) (node (lf 14564270277) (lf 1135026961187029076) (lf 14564270277) (lf 14564270277)) (node (lf 7449731119) (lf 97859890626568) (lf 7449731119) (lf 7449731119)) (node (lf 3506491) (lf 8707746006181656166450) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3260743) (lf 972885284268572732) (lf 1138821)) (node (lf 1319067) (lf 9297978751853001097240) (lf 1319067) (lf 1319067)) (node (lf 15906463941) (lf 14965587976) (lf 15906463941) (lf 15906463941)) (node (lf 17248952557) (lf 1098976173398310920) (lf 17248952557) (lf 17248952557))) (node (node (lf 13624369291) (lf 3375481) (lf 1062964968028962898) (lf 13624369291)) (node (lf 59927477723179) (lf 8043681221830785957916) (lf 59927477723179) (lf 59927477723179)) (node (lf 12544308438262509879364) (lf 118760074805268) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16712130805) (lf 801717706465624076) (lf 16712130805) (lf 16712130805))) (node (node (lf 10403094675) (lf 136350381572140) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 1117012562409111596) (lf 1531963) (lf 1531963)) (node (lf 12839492372788973043740) (lf 1098983324385181746) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1007735) (lf 8117414150532183326740) (lf 1007735) (lf 1007735))) (node (node (lf 972865490711134356) (lf 702640711002193936) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1597507) (lf 927843783457488954) (lf 1597507) (lf 1597507)) (node (lf 13282196226605860044900) (lf 122610312216668) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3424537) (lf 1099008059235991590) (lf 3424537) (lf 3424537)))) (node (node (node (lf 73733) (lf 3277139) (lf 1062968271932588092) (lf 73733)) (node (lf 2214830097) (lf 9298086838244058185752) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 12818645000) (lf 1695823) (lf 1695823)) (node (lf 16577880243) (lf 118760543928328) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321394720901) (lf 3506559) (lf 86321394720901) (lf 86321394720901)) (node (lf 1433745) (lf 927837185984806956) (lf 1433745) (lf 1433745)) (node (lf 135804116164807) (lf 107764957872166) (lf 135804116164807) (lf 135804116164807)) (node (lf 16980599019) (lf 9002893890470824935436) (lf 16980599019) (lf 16980599019))) (node (node (lf 29139004465157) (lf 107214866481210) (lf 29139004465157) (lf 29139004465157)) (node (lf 7010609527555859234970) (lf 1135002771931004974) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 876647) (lf 1098983325056270396) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 909808495569223700) (lf 1958111) (lf 1958111))) (node (node (lf 14698373275) (lf 7379535378184181071888) (lf 14698373275) (lf 14698373275)) (node (lf 15369543813) (lf 119852807913536) (lf 15369543813) (lf 15369543813)) (node (lf 16040943787) (lf 1099008064269221996) (lf 16040943787) (lf 16040943787)) (node (lf 3227941) (lf 8707746001783609655338) (lf 3227941) (lf 3227941)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 9002956971651933814852) (lf 4764803079)) (node (lf 160532187676676) (lf 1080949679992438812) (lf 160532187676676) (lf 160532187676676)) (node (lf 1646737) (lf 1004410478438940684) (lf 1646737) (lf 1646737)) (node (lf 112434676557187076642734132) (lf 134148204068872) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 11745222795) (lf 89620398571544) (lf 11745222795) (lf 11745222795)) (node (lf 133603213631667) (lf 100061195714604) (lf 133603213631667) (lf 133603213631667)) (node (lf 1117012018962432152) (lf 134155384815654) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 68727329366077) (lf 9003001976861882023948) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1677910035) (lf 119859854393408) (lf 1677910035) (lf 1677910035)) (node (lf 35738221977645) (lf 117653516058676) (lf 35738221977645) (lf 35738221977645)) (node (lf 8929278100447367282850) (lf 1099000917779185732) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249018097) (lf 882798990016725030) (lf 17249018097) (lf 17249018097))) (node (node (lf 85837127663781805736280076) (lf 1134986279256752144) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 7896134315035445444742) (lf 1117002666804412488) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 139104396091627) (lf 81366410756104) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506479) (lf 7231970451485188653106) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1138699) (lf 3244397) (lf 1098997069622706246) (lf 1138699)) (node (lf 58827831894059) (lf 819740899725983772) (lf 58827831894059) (lf 58827831894059)) (node (lf 133605361344659) (lf 105013292875796) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130775) (lf 882782497342275596) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187983) (lf 1134996726765027356) (lf 1187983) (lf 1187983)) (node (lf 7852171285) (lf 138546787123244) (lf 7852171285) (lf 7852171285)) (node (lf 138003407790235) (lf 860290894866645042) (lf 138003407790235) (lf 138003407790235)) (node (lf 141304224653533) (lf 972870987932844052) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7896026202252887867526) (lf 1135043456478969976) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 138551150198940) (lf 1135026961187029044) (lf 138551150198940) (lf 138551150198940)) (node (lf 1892455) (lf 111063493050442) (lf 1892455) (lf 1892455)) (node (lf 3293449) (lf 1062952873400696870) (lf 3293449) (lf 3293449))) (node (node (lf 121506572181645) (lf 900803493190008856) (lf 121506572181645) (lf 121506572181645)) (node (lf 50033081278475) (lf 9298140915524447191126) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943823) (lf 129749620146184) (lf 16040943823) (lf 16040943823)) (node (lf 3375425) (lf 9002902918560800620594) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 9002893916859104002108) (lf 1138823)) (node (lf 1826977) (lf 927825091357048856) (lf 1826977) (lf 1826977)) (node (lf 15906463885) (lf 122607492284424) (lf 15906463885) (lf 15906463885)) (node (lf 7852679251) (lf 945859281344233480) (lf 7852679251) (lf 7852679251))) (node (node (lf 15944059559947) (lf 3539321) (lf 1098999269853921372) (lf 15944059559947)) (node (lf 7315234829) (lf 7896134290838605381660) (lf 7315234829) (lf 7315234829)) (node (lf 12544308438262509764628) (lf 105013293416468) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712114393) (lf 7748479264659274694668) (lf 16712114393) (lf 16712114393))) (node (node (lf 14161207443) (lf 95668450885678) (lf 14161207443) (lf 14161207443)) (node (lf 94905178124558541550665770) (lf 95661807009838) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 16980353181) (lf 1004413780195098684) (lf 16980353181) (lf 16980353181)) (node (lf 2105595) (lf 7305793440084505690132) (lf 2105595) (lf 2105595))) (node (node (lf 6107144219) (lf 79169132527632) (lf 6107144219) (lf 6107144219)) (node (lf 680003) (lf 109956800512064) (lf 680003) (lf 680003)) (node (lf 1925227) (lf 134154915668084) (lf 1925227) (lf 1925227)) (node (lf 3391773) (lf 7231970447087142141994) (lf 3391773) (lf 3391773)))) (node (node (node (lf 4630618117) (lf 3359063) (lf 9003002003250161090620) (lf 4630618117)) (node (lf 4362346521) (lf 1134990677303263256) (lf 4362346521) (lf 4362346521)) (node (lf 16040714443) (lf 134153237331976) (lf 16040714443) (lf 16040714443)) (node (lf 2007157) (lf 111057654333448) (lf 2007157) (lf 2007157))) (node (node (lf 1171471) (lf 734172510832263184) (lf 1171471) (lf 1171471)) (node (lf 1466419) (lf 4295393324) (lf 1466419) (lf 1466419)) (node (lf 8191327264458147414166) (lf 122609103093798) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16846315707) (lf 909804097522712588) (lf 16846315707) (lf 16846315707))) (node (node (lf 83418980840614172431630340) (lf 1135009371618508858) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9224227823600260169882) (lf 100061195714612) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13060808272824844976194) (lf 1004413780731969604) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 8658067577) (lf 945837292588253204) (lf 8658067577) (lf 8658067577))) (node (node (lf 33537051025421) (lf 79170474868752) (lf 33537051025421) (lf 33537051025421)) (node (lf 56630687948871) (lf 981902372551442496) (lf 56630687948871) (lf 56630687948871)) (node (lf 9224444023324234301610) (lf 765688905285599240) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3162407) (lf 8707773023381373927466) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4765048839) (lf 3514795) (lf 1098997069488488516) (lf 4765048839)) (node (lf 1315106070263595012) (lf 7379481341585722294300) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 50033618231379) (lf 945860934504169484) (lf 50033618231379) (lf 50033618231379)) (node (lf 138555110105330) (lf 6567707499954620760076) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 13892968591) (lf 1134996726496591896) (lf 13892968591) (lf 13892968591)) (node (lf 1089971177395601554) (lf 102260219002924) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 51133398278171) (lf 1004410480452206634) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658419772) (lf 801722100888158228) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 3691175955) (lf 136352529055808) (lf 3691175955) (lf 3691175955)) (node (lf 68723839311917) (lf 138546787123252) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258181) (lf 1004423676470984774) (lf 7047258181) (lf 7047258181)) (node (lf 3195139) (lf 1098971775351734310) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186389) (lf 702645107706527768) (lf 103914386186389) (lf 103914386186389)) (node (lf 1646665) (lf 963883575726997582) (lf 1646665) (lf 1646665)) (node (lf 1135039063399416036) (lf 891794094777597960) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3359031) (lf 8117414167024857743410) (lf 3359031) (lf 3359031)))) (node (node (node (lf 5033271307) (lf 3375473) (lf 118760812642378) (lf 5033271307)) (node (lf 10994736881380184383498) (lf 8855274910680699322396) (lf 10994736881380184383498) (lf 10994736881380184383498)) (node (lf 1089990970752647314) (lf 860285395295158292) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577781975) (lf 1098955282677284876) (lf 16577781975) (lf 16577781975))) (node (node (lf 1319057) (lf 100066497314860) (lf 1319057) (lf 1319057)) (node (lf 65424633258023) (lf 981894675969933356) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 1004411580500721714) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664527037) (lf 6936777493816350752788) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 10330320810210796666888) (lf 6715299469142098378768) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 532543) (lf 900819985864589366) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 1098989372571549770) (lf 7047274535) (lf 7047274535)) (node (lf 3293453) (lf 990899676335603750) (lf 3293453) (lf 3293453))) (node (node (lf 8117288054694580748428) (lf 1080947480969183256) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12175328513094792527882) (lf 122607492390962) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040714415) (lf 118758664650760) (lf 16040714415) (lf 16040714415)) (node (lf 3506497) (lf 9002956961756329164850) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 990889781536456754) (lf 155653)) (node (lf 270363) (lf 900803493190074392) (lf 270363) (lf 270363)) (node (lf 14698504331) (lf 122610311200831) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323242088) (lf 882803388063301640) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5033517067) (lf 3539313) (lf 1098989367538286666) (lf 5033517067)) (node (lf 1053937981793255562) (lf 85767544635420) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 64327135158341) (lf 882810540257738772) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528440393833) (lf 8117333081340843999244) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5570207763) (lf 4496818220) (lf 5570207763) (lf 5570207763)) (node (lf 16577388695) (lf 963883575726948396) (lf 16577388695) (lf 16577388695)) (node (lf 6241869853) (lf 122610043469874) (lf 6241869853) (lf 6241869853)) (node (lf 9445872513900345000124) (lf 8117369114535909539860) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 10268893333) (lf 7895891089861657165840) (lf 10268893333) (lf 10268893333)) (node (lf 1564855) (lf 927843783054721082) (lf 1564855) (lf 1564855)) (node (lf 16577781959) (lf 1004423677276291154) (lf 16577781959) (lf 16577781959)) (node (lf 3490065) (lf 990900775847247910) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1597579) (lf 3440975) (lf 9002920938456868274236) (lf 1597579)) (node (lf 1237135) (lf 1116976278525181976) (lf 1237135) (lf 1237135)) (node (lf 1810573) (lf 111063492804616) (lf 1810573) (lf 1810573)) (node (lf 8255332403) (lf 1098981670956531720) (lf 8255332403) (lf 8255332403))) (node (node (lf 9887580933094851559428) (lf 3416479) (lf 1098999263142936668) (lf 9887580933094851559428)) (node (lf 61026049810471) (lf 9298140883638609985564) (lf 61026049810471) (lf 61026049810471)) (node (lf 1540295949585793046) (lf 1099000914557960212) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 8389615675) (lf 9002857861673805905932) (lf 8389615675) (lf 8389615675))) (node (node (lf 1220629) (lf 13086752820) (lf 1220629) (lf 1220629)) (node (lf 138001394393267) (lf 819750795330633774) (lf 138001394393267) (lf 138001394393267)) (node (lf 23623368796) (lf 990896933999181884) (lf 23623368796) (lf 23623368796)) (node (lf 2056439) (lf 8707745989688981749780) (lf 2056439) (lf 2056439))) (node (node (lf 10537361547) (lf 819734300642934800) (lf 10537361547) (lf 10537361547)) (node (lf 1613893) (lf 113255335444544) (lf 1613893) (lf 1613893)) (node (lf 8255266859) (lf 1062972122370768988) (lf 8255266859) (lf 8255266859)) (node (lf 3408159) (lf 8117414162626811232298) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 8707755023276515573828) (lf 13221601413)) (node (lf 10805813401) (lf 9298239960631389061144) (lf 10805813401) (lf 10805813401)) (node (lf 8781650092016033906830) (lf 122604942049292) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68727597867061) (lf 120960775323656) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 3154239499) (lf 107212047908880) (lf 3154239499) (lf 3154239499)) (node (lf 63225878454323) (lf 119852807651372) (lf 63225878454323) (lf 63225878454323)) (node (lf 119311441666201) (lf 120959097602086) (lf 119311441666201) (lf 119311441666201)) (node (lf 2072701) (lf 9002956940865608237068) (lf 2072701) (lf 2072701))) (node (node (lf 702645114753925252) (lf 113262784528448) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 68723839311931) (lf 102260219002932) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925351) (lf 990899682979577924) (lf 1925351) (lf 1925351)) (node (lf 1056889) (lf 1098997066267262996) (lf 1056889) (lf 1056889))) (node (node (lf 33537050976269) (lf 1134986279256588304) (lf 33537050976269) (lf 33537050976269)) (node (lf 127007486189767) (lf 1135026961187029056) (lf 127007486189767) (lf 127007486189767)) (node (lf 68726792429613) (lf 909804095508938760) (lf 68726792429613) (lf 68726792429613)) (node (lf 3195179) (lf 1062968270724628522) (lf 3195179) (lf 3195179)))) (node (node (node (lf 40133315338247) (lf 3342691) (lf 1098986069003403332) (lf 40133315338247)) (node (lf 1324087980348203014) (lf 927827290380206108) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 50033618214931) (lf 1004423672578670604) (lf 50033618214931) (lf 50033618214931)) (node (lf 8121147507) (lf 8117234002149041668108) (lf 8121147507) (lf 8121147507))) (node (node (lf 10035172900632860393480) (lf 89620667170844) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 64325524299827) (lf 109955995140140) (lf 64325524299827) (lf 64325524299827)) (node (lf 67626072694811) (lf 990896932791222314) (lf 67626072694811) (lf 67626072694811)) (node (lf 139105067245757) (lf 118757188222996) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 12282175639) (lf 1080977171206242382) (lf 12282175639) (lf 12282175639)) (node (lf 68723570745373) (lf 1135017065582231604) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852564549) (lf 1099000917913403462) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 1062947375842476070) (lf 3293443) (lf 3293443))) (node (node (lf 88521223348365) (lf 7600761203478323494936) (lf 88521223348365) (lf 88521223348365)) (node (lf 13490512069) (lf 1135024762163740756) (lf 13490512069) (lf 13490512069)) (node (lf 7584210991) (lf 1062930883167813640) (lf 7584210991) (lf 7584210991)) (node (lf 3359035) (lf 972885283597484082) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 9003074055346641010738) (lf 155659)) (node (lf 221199) (lf 1080947480969248792) (lf 221199) (lf 221199)) (node (lf 1941707) (lf 105013292728328) (lf 1941707) (lf 1941707)) (node (lf 1657395039200706664) (lf 990889780730806280) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 11476787339) (lf 3309941) (lf 1098997070428012626) (lf 11476787339)) (node (lf 3020251149) (lf 1116978477548437532) (lf 3020251149) (lf 3020251149)) (node (lf 51132995510293) (lf 1004413777510744084) (lf 51132995510293) (lf 51132995510293)) (node (lf 1693423836756623464) (lf 6936777489418304241676) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 5570256915) (lf 117658683621420) (lf 5570256915) (lf 5570256915)) (node (lf 16711606425) (lf 136347495596076) (lf 16711606425) (lf 16711606425)) (node (lf 6241820701) (lf 122607492726834) (lf 6241820701) (lf 6241820701)) (node (lf 1056891) (lf 7231970434992514236436) (lf 1056891) (lf 1056891))) (node (node (lf 119307817394325) (lf 9297843639466133225488) (lf 119307817394325) (lf 119307817394325)) (node (lf 11806492703664705601568) (lf 1116994970222854202) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642341) (lf 1098993770618060882) (lf 66528037642341) (lf 66528037642341)) (node (lf 3293461) (lf 129756868476966) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1089541) (lf 3162451) (lf 9002956967253887303740) (lf 1089541)) (node (lf 8191210140627507527822) (lf 7896134288639582126104) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 15906414733) (lf 14967046152) (lf 15906414733) (lf 15906414733)) (node (lf 16443662547) (lf 107759119400968) (lf 16443662547) (lf 16443662547))) (node (node (lf 9887652997286160605188) (lf 3383707) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 16040452267) (lf 837765192095219756) (lf 16040452267) (lf 16040452267)) (node (lf 119311441748119) (lf 103358321360934) (lf 119311441748119) (lf 119311441748119)) (node (lf 8255266875) (lf 8117450174931155845132) (lf 8255266875) (lf 8255266875))) (node (node (lf 29139004497941) (lf 107214598045750) (lf 29139004497941) (lf 29139004497941)) (node (lf 102816351084699) (lf 95663149285422) (lf 102816351084699) (lf 102816351084699)) (node (lf 23623368736) (lf 122608163815484) (lf 23623368736) (lf 23623368736)) (node (lf 2023663) (lf 891794097059708948) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 1116971880478572560) (lf 14698111123) (lf 14698111123)) (node (lf 97926681115941660810297348) (lf 1117005965339246656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15906726091) (lf 129757338239080) (lf 15906726091) (lf 15906726091)) (node (lf 3522847) (lf 7305793452179133595690) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1006706695) (lf 3277149) (lf 972892981386952772) (lf 1006706695)) (node (lf 1400995) (lf 900805692213264412) (lf 1400995) (lf 1400995)) (node (lf 13893181585) (lf 860290892316508172) (lf 13893181585) (lf 13893181585)) (node (lf 112434676557187077582389300) (lf 1062970465587003400) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 9731956875) (lf 981874338628845584) (lf 9731956875) (lf 9731956875)) (node (lf 11289920813158069854226) (lf 837769590141796396) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 119311374549144) (lf 129755190755366) (lf 119311374549144) (lf 119311374549144)) (node (lf 70926889558109) (lf 1098997065730392076) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 85771907383428) (lf 117658683621440) (lf 85771907383428) (lf 85771907383428)) (node (lf 33539064438813) (lf 109955995140148) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925315) (lf 1062957277017636932) (lf 1925315) (lf 1925315)) (node (lf 1056833) (lf 1098959680724336660) (lf 1056833) (lf 1056833))) (node (node (lf 85835946946058649289785356) (lf 981863889644453904) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 118211393151111) (lf 8043708267617806041160) (lf 118211393151111) (lf 118211393151111)) (node (lf 13429788193594314407980) (lf 76972793364488) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359023) (lf 1062942977796407338) (lf 3359023) (lf 3359023)))) (node (node (node (lf 9740205138888510980100) (lf 3342697) (lf 990910678565617734) (lf 9740205138888510980100)) (node (lf 1400875) (lf 1116978477548339228) (lf 1400875) (lf 1400875)) (node (lf 102158438020455122562727954) (lf 1062972117002059788) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7986667575) (lf 765688905285812236) (lf 7986667575) (lf 7986667575))) (node (node (lf 1224996691971768328) (lf 89620667334684) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 4094074901) (lf 119852807749676) (lf 4094074901) (lf 4094074901)) (node (lf 138003542139091) (lf 1062954526829281322) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719085) (lf 1098959680723795988) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12282159239) (lf 1080983768276009050) (lf 12282159239) (lf 12282159239)) (node (lf 12685099164) (lf 119852807913524) (lf 12685099164) (lf 12685099164)) (node (lf 15906676933) (lf 122610043666506) (lf 15906676933) (lf 15906676933)) (node (lf 3178761) (lf 118759872757798) (lf 3178761) (lf 3178761))) (node (node (lf 121506840682637) (lf 83566373732376) (lf 121506840682637) (lf 121506840682637)) (node (lf 118760746303684) (lf 1135039055815114836) (lf 118760746303684) (lf 118760746303684)) (node (lf 16175194347) (lf 103358119854088) (lf 16175194347) (lf 16175194347)) (node (lf 3522875) (lf 9002893911361545863218) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3293511) (lf 8117450201319434911804) (lf 1204357)) (node (lf 1319063) (lf 837753097870065688) (lf 1319063) (lf 1319063)) (node (lf 13624713357) (lf 105014769303560) (lf 13624713357) (lf 13624713357)) (node (lf 1974509) (lf 882808885621522440) (lf 1974509) (lf 1974509))) (node (node (lf 13624500363) (lf 3424633) (lf 1098993765584797778) (lf 13624500363)) (node (lf 59926403964941) (lf 9150485866255372320796) (lf 59926403964941) (lf 59926403964941)) (node (lf 12544200348022960848916) (lf 122610043224084) (lf 12544200348022960848916) (lf 12544200348022960848916)) (node (lf 16712130777) (lf 9002812825677532119052) (lf 16712130777) (lf 16712130777))) (node (node (lf 12013707411) (lf 138549404860460) (lf 12013707411) (lf 12013707411)) (node (lf 33539064487979) (lf 1135026961187029036) (lf 33539064487979) (lf 33539064487979)) (node (lf 16980353243) (lf 1099000916571226162) (lf 16980353243) (lf 16980353243)) (node (lf 1007727) (lf 846758100785922068) (lf 1007727) (lf 1007727))) (node (node (lf 1269787) (lf 702640712344371216) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 9298086856935755857978) (lf 565315) (lf 565315)) (node (lf 13282160193960349040712) (lf 14967046248) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3473689) (lf 6936777505910978658346) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 1098997068951617596) (lf 4630585349)) (node (lf 4362346525) (lf 981868287690965016) (lf 4362346525) (lf 4362346525)) (node (lf 1504262753983479822) (lf 14966128648) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 16846315731) (lf 1062958370958917640) (lf 16846315731) (lf 16846315731))) (node (node (lf 10537279629) (lf 3539327) (lf 10537279629) (lf 10537279629)) (node (lf 1974447) (lf 95663149137964) (lf 1974447) (lf 1974447)) (node (lf 118211661586583) (lf 122608700391462) (lf 118211661586583) (lf 118211661586583)) (node (lf 16980599003) (lf 972886380558991372) (lf 16980599003) (lf 16980599003))) (node (node (lf 46732801187861) (lf 927843788759089210) (lf 46732801187861) (lf 46732801187861)) (node (lf 9224227824150620029098) (lf 9298059828740921819182) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 942183) (lf 1099000917242314812) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 9002920916466635718676) (lf 1958079) (lf 1958079))) (node (node (lf 8043618171440365453450) (lf 837748701165731856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1026930679425286276) (lf 131948912214080) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846250187) (lf 1099008066416705644) (lf 16846250187) (lf 16846250187)) (node (lf 3260709) (lf 891806191687614506) (lf 3260709) (lf 3260709)))) (node (node (node (lf 2617368583) (lf 3440993) (lf 990910678431400004) (lf 2617368583)) (node (lf 160535408967724) (lf 1116978477548273692) (lf 160535408967724) (lf 160535408967724)) (node (lf 1974417) (lf 891817738975625228) (lf 1974417) (lf 1974417)) (node (lf 139104933028083) (lf 1099008059235991560) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13892706443) (lf 107212584615960) (lf 13892706443) (lf 13892706443)) (node (lf 133603213598867) (lf 963870381587218476) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354006106264) (lf 860285396771553322) (lf 136354006106264) (lf 136354006106264)) (node (lf 68727329235005) (lf 1062926485121990668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 1677910023) (lf 131952334995520) (lf 1677910023) (lf 1677910023)) (node (lf 35738221977629) (lf 119852807749684) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 1004413780866187334) (lf 1876069) (lf 1876069)) (node (lf 141304157634800) (lf 891806189405683750) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 85837127663780156267462668) (lf 8043744265628499492880) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486430125394151096454) (lf 1135017065582329928) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980484331) (lf 801722100888010760) (lf 16980484331) (lf 16980484331)) (node (lf 3162419) (lf 7453331380370105925682) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1006739467) (lf 3309933) (lf 9003002008747719229510) (lf 1006739467)) (node (lf 10994520702001000833034) (lf 837755296893321244) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 1089990970954113218) (lf 122605478920212) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130743) (lf 891789696731234316) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805715085) (lf 95668450738220) (lf 10805715085) (lf 10805715085)) (node (lf 11363716799950764785684) (lf 927851479636181036) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 9224371956933029675210) (lf 1004406082942500914) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 141304224653501) (lf 765693307493105684) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1253401) (lf 5756068777307456864272) (lf 1253401) (lf 1253401)) (node (lf 138551150198940) (lf 1117024657037197364) (lf 138551150198940) (lf 138551150198940)) (node (lf 7449944167) (lf 122609103339594) (lf 7449944167) (lf 7449944167)) (node (lf 3326217) (lf 1098981670956531750) (lf 3326217) (lf 3326217))) (node (node (lf 121508719730837) (lf 83568521216024) (lf 121508719730837) (lf 121508719730837)) (node (lf 58829174300683) (lf 14965792776) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943791) (lf 846770192460890120) (lf 16040943791) (lf 16040943791)) (node (lf 3408193) (lf 972888582132416562) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 8117459208518689669180) (lf 1204359)) (node (lf 1269911) (lf 83568521379864) (lf 1269911) (lf 1269911)) (node (lf 1810629) (lf 105015977410568) (lf 1810629) (lf 1810629)) (node (lf 7852679219) (lf 118759872757768) (lf 7852679219) (lf 7852679219))) (node (node (lf 24740152582155) (lf 3187075) (lf 129756868477032) (lf 24740152582155)) (node (lf 59927477723149) (lf 981870486714220572) (lf 59927477723149) (lf 59927477723149)) (node (lf 1761367) (lf 122605479460884) (lf 1761367) (lf 1761367)) (node (lf 17249018073) (lf 972880883000770572) (lf 17249018073) (lf 17249018073))) (node (node (lf 12013756563) (lf 107214061174830) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550665754) (lf 900815587817979950) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138553297944732) (lf 945860937725395004) (lf 138553297944732) (lf 138553297944732)) (node (lf 2105591) (lf 7748515297854340235284) (lf 2105591) (lf 2105591))) (node (node (lf 3959644179) (lf 900799095143497744) (lf 3959644179) (lf 3959644179)) (node (lf 1614019) (lf 981894675969933376) (lf 1614019) (lf 1614019)) (node (lf 7315742795) (lf 134155385634932) (lf 7315742795) (lf 7315742795)) (node (lf 3473693) (lf 7305757423382114566186) (lf 3473693) (lf 3473693)))) (node (node (node (lf 172037) (lf 3408215) (lf 1062952873401057340) (lf 172037)) (node (lf 270361) (lf 8855401009271242670104) (lf 270361) (lf 270361)) (node (lf 13893197967) (lf 134155384815624) (lf 13893197967) (lf 13893197967)) (node (lf 66528306159701) (lf 1098989367538040840) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1140973579) (lf 89619861700624) (lf 1140973579) (lf 1140973579)) (node (lf 32439284441139) (lf 109955995041836) (lf 32439284441139) (lf 32439284441139)) (node (lf 9076798002144061571222) (lf 115461539381286) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16846250203) (lf 9002920912068589207564) (lf 16846250203) (lf 16846250203))) (node (node (lf 83418980840616371454885892) (lf 109962102112320) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1548349) (lf 963870381587218484) (lf 1548349) (lf 1548349)) (node (lf 1892581) (lf 945863686705791044) (lf 1892581) (lf 1892581)) (node (lf 8658067569) (lf 9002956945263654748180) (lf 8658067569) (lf 8658067569))) (node (node (lf 51129237069837) (lf 963849490866372624) (lf 51129237069837) (lf 51129237069837)) (node (lf 47834057990151) (lf 1080981565829988416) (lf 47834057990151) (lf 47834057990151)) (node (lf 1941613) (lf 801717702841434120) (lf 1941613) (lf 1941613)) (node (lf 3211559) (lf 945849387216158762) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13355835527) (lf 3539297) (lf 990899677141106756) (lf 13355835527)) (node (lf 30239724199943) (lf 819740897712701468) (lf 30239724199943) (lf 30239724199943)) (node (lf 47834460741651) (lf 1004418175020449804) (lf 47834460741651) (lf 47834460741651)) (node (lf 136355885498596) (lf 6936642381429482881036) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 7600842263877932630150) (lf 89620667007004) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1089973376418857106) (lf 981886979388424236) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 67626206978123) (lf 909832139498405930) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672658288700) (lf 846758097832951828) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5838659603) (lf 138549404860480) (lf 5838659603) (lf 5838659603)) (node (lf 68723839311901) (lf 109956800512052) (lf 68723839311901) (lf 68723839311901)) (node (lf 860261) (lf 108864469794886) (lf 860261) (lf 860261)) (node (lf 3219847) (lf 846774590507466790) (lf 3219847) (lf 3219847))) (node (node (lf 121506572230805) (lf 702645108243398680) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259987013) (lf 981897974504915022) (lf 57729259987013) (lf 57729259987013)) (node (lf 1957999) (lf 945837291111350280) (lf 1957999) (lf 1957999)) (node (lf 3424567) (lf 846774593460338738) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2885804043) (lf 3441009) (lf 1062968272872112202) (lf 2885804043)) (node (lf 102816082649227) (lf 9150422815860589019164) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 1004400583371014164) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577781943) (lf 6936741460621285212172) (lf 16577781943) (lf 16577781943))) (node (node (lf 1204243) (lf 100060054863916) (lf 1204243) (lf 1204243)) (node (lf 11437512784544503578646) (lf 1080973869248479276) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 9224371956382669815962) (lf 909832140035276850) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664395965) (lf 7231925398996240449556) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1261025489527685140) (lf 6862873421732043227152) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 516155) (lf 100061195796534) (lf 516155) (lf 516155)) (node (lf 7449927719) (lf 1099000918181838922) (lf 7449927719) (lf 7449927719)) (node (lf 3326221) (lf 1062957271447273510) (lf 3326221) (lf 3326221))) (node (node (lf 8117414157133615939732) (lf 783709902341521432) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 12175328519691862294538) (lf 122608700391487) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 8855513644349823500462) (lf 93465468026888) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3522881) (lf 990910677223440434) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 9003001997752602951730) (lf 90119)) (node (lf 270359) (lf 927825091356950552) (lf 270359) (lf 270359)) (node (lf 8634058124478159274122) (lf 14966128703) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1657386792662171752) (lf 891810587452260360) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 9597722763) (lf 3178869) (lf 990910679370924114) (lf 9597722763)) (node (lf 1053944578863022218) (lf 963856087936139292) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 46734814781461) (lf 1004410478975811604) (lf 46734814781461) (lf 46734814781461)) (node (lf 70926621122665) (lf 765688909446594572) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 3422740499) (lf 13086752812) (lf 3422740499) (lf 3422740499)) (node (lf 1107989974220161174) (lf 117653516222508) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398294557) (lf 990896933328093234) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513899808129212) (lf 801722104512135188) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 119307280507029) (lf 8043465042451602014224) (lf 119307280507029) (lf 119307280507029)) (node (lf 1564847) (lf 102260219052090) (lf 1564847) (lf 1564847)) (node (lf 135255904018630) (lf 122609640210514) (lf 135255904018630) (lf 135255904018630)) (node (lf 3522833) (lf 1062958370958917670) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1335443) (lf 3457359) (lf 972892980850081852) (lf 1335443)) (node (lf 1564823) (lf 1134990677303099416) (lf 1564823) (lf 1564823)) (node (lf 1941645) (lf 122609103093768) (lf 1941645) (lf 1941645)) (node (lf 7718199347) (lf 945863679390810120) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887652990688889487364) (lf 3506557) (lf 9003074078436385194076) (lf 9887652990688889487364)) (node (lf 11142328850567594852366) (lf 9150666010240467468316) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104419007622332438) (lf 122606955348006) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8255332443) (lf 7305793435686459179020) (lf 8255332443) (lf 8255332443))) (node (node (lf 29138736029715) (lf 138549404860468) (lf 29138736029715) (lf 29138736029715)) (node (lf 103916399583387) (lf 837765192497971246) (lf 103916399583387) (lf 103916399583387)) (node (lf 23623073824) (lf 1004423675799896124) (lf 23623073824) (lf 23623073824)) (node (lf 2056431) (lf 9002893894868871446548) (lf 2056431) (lf 2056431))) (node (node (lf 12550643867) (lf 79169132593168) (lf 12550643867) (lf 12550643867)) (node (lf 11953940565910847266882) (lf 963883575726948416) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 7181262891) (lf 1098999268176199772) (lf 7181262891) (lf 7181262891)) (node (lf 3440927) (lf 846770195413827626) (lf 3440927) (lf 3440927)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 9002902928456405270596) (lf 13221666949)) (node (lf 10805813393) (lf 85765396987932) (lf 10805813393) (lf 10805813393)) (node (lf 1695945) (lf 860280996711710732) (lf 1695945) (lf 1695945)) (node (lf 66528305913909) (lf 14496366600) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 5301723147) (lf 900809545336029200) (lf 5301723147) (lf 5301723147)) (node (lf 32439284424723) (lf 131948911951916) (lf 32439284424723) (lf 32439284424723)) (node (lf 136903762043033) (lf 122610311200806) (lf 136903762043033) (lf 136903762043033)) (node (lf 68727732084845) (lf 990910674673303564) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 702645114753925252) (lf 10939433024) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 33539064504365) (lf 1080966172666970164) (lf 33539064504365) (lf 33539064504365)) (node (lf 1990887) (lf 1004423676336767044) (lf 1990887) (lf 1990887)) (node (lf 8658034753) (lf 990873288862040084) (lf 8658034753) (lf 8658034753))) (node (node (lf 51129237020685) (lf 900799095949033488) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023060679) (lf 1117024657037197376) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314408036) (lf 945832893064773640) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3244331) (lf 990885383489945642) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13745036271621) (lf 3178857) (lf 9003074065242245660740) (lf 13745036271621)) (node (lf 1324114369164197927) (lf 85767544537116) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 63228026183699) (lf 105012756545548) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 666609717644263436) (lf 8121147479) (lf 8121147479))) (node (node (lf 1224988445433233416) (lf 85766403784732) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 3557187605) (lf 113254932676652) (lf 3557187605) (lf 3557187605)) (node (lf 12765696388745191374874) (lf 1004423674591936554) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139105067180253) (lf 990873288056291348) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14429659287) (lf 117658683621460) (lf 14429659287) (lf 14429659287)) (node (lf 95509714830349899919687724) (lf 113255335444532) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 958565) (lf 945866985240674378) (lf 958565) (lf 958565)) (node (lf 3318163) (lf 1098976173398310950) (lf 3318163) (lf 3318163))) (node (node (lf 103914654638229) (lf 702645110390882328) (lf 103914654638229) (lf 103914654638229)) (node (lf 119310502125765) (lf 1080983764853276756) (lf 119310502125765) (lf 119310502125765)) (node (lf 7449960527) (lf 1098959680723648520) (lf 7449960527) (lf 7449960527)) (node (lf 3391803) (lf 8117450195821876772914) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 9518817189505810874372) (lf 3211591) (lf 7305793462074738245692) (lf 9518817189505810874372)) (node (lf 188431) (lf 819738699360550936) (lf 188431) (lf 188431)) (node (lf 1663117) (lf 122605478772744) (lf 1663117) (lf 1663117)) (node (lf 16175194349) (lf 97863514603528) (lf 16175194349) (lf 16175194349))) (node (node (lf 13624270987) (lf 3342709) (lf 990907373722501202) (lf 13624270987)) (node (lf 7315234859) (lf 1134992876326354972) (lf 7315234859) (lf 7315234859)) (node (lf 64327672045589) (lf 945860935041040404) (lf 64327672045589) (lf 64327672045589)) (node (lf 1693423836756607080) (lf 972875385442549772) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 5570453523) (lf 119857706909740) (lf 5570453523) (lf 5570453523)) (node (lf 2039961) (lf 138546787287084) (lf 2039961) (lf 2039961)) (node (lf 8389369885) (lf 1062954527366152242) (lf 8389369885) (lf 8389369885)) (node (lf 1056887) (lf 7453331363877431509012) (lf 1056887) (lf 1056887))) (node (node (lf 14563877013) (lf 702640709660016656) (lf 14563877013) (lf 14563877013)) (node (lf 11806492703664705601568) (lf 1135009369000771642) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66527500738633) (lf 1099000918718709842) (lf 66527500738633) (lf 66527500738633)) (node (lf 3326229) (lf 134154915053606) (lf 3326229) (lf 3326229)))) (node (node (node (lf 872488965) (lf 3195219) (lf 990910677894529084) (lf 872488965)) (node (lf 1318945) (lf 8043708241229526974488) (lf 1318945) (lf 1318945)) (node (lf 15906611341) (lf 120959097602056) (lf 15906611341) (lf 15906611341)) (node (lf 16443662515) (lf 1062957271447273480) (lf 16443662515) (lf 16443662515))) (node (node (lf 86321394720907) (lf 3441023) (lf 86321394720907) (lf 86321394720907)) (node (lf 16040452239) (lf 95661806960684) (lf 16040452239) (lf 16040452239)) (node (lf 135804250415303) (lf 105015977410598) (lf 135804250415303) (lf 135804250415303)) (node (lf 8255135803) (lf 882782499758440460) (lf 8255135803) (lf 8255135803))) (node (node (lf 46731190542357) (lf 1135007172595253302) (lf 46731190542357) (lf 46731190542357)) (node (lf 138001260109995) (lf 1080959575597252654) (lf 138001260109995) (lf 138001260109995)) (node (lf 843877) (lf 1062954528037240892) (lf 843877) (lf 843877)) (node (lf 2023647) (lf 8707754996888236507156) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 819734301314039824) (lf 12550627467) (lf 12550627467)) (node (lf 11953940565910645915652) (lf 1135020364117164096) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726059) (lf 134153237332072) (lf 15906726059) (lf 15906726059)) (node (lf 3178789) (lf 972885283060613162) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 8117513256112264724548) (lf 1543577607)) (node (lf 1466531) (lf 85767544471580) (lf 1466531) (lf 1466531)) (node (lf 16174932113) (lf 1004406080392364044) (lf 16174932113) (lf 16174932113)) (node (lf 112434528969722038816768052) (lf 1098999263142838280) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 9731956871) (lf 1080953530431176720) (lf 9731956871) (lf 9731956871)) (node (lf 11289920815357093109778) (lf 100059853537324) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 136354006220952) (lf 129757338239014) (lf 136354006220952) (lf 136354006220952)) (node (lf 70926889492573) (lf 990868890815528972) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85772108734596) (lf 117660831105088) (lf 85772108734596) (lf 85772108734596)) (node (lf 68723570860077) (lf 113254932676660) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925283) (lf 1062972120760156228) (lf 1925283) (lf 1925283)) (node (lf 17249050873) (lf 9003074038853966594068) (lf 17249050873) (lf 17249050873))) (node (node (lf 85837127537679366701088780) (lf 1080943082922999824) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023044231) (lf 981894675970031688) (lf 127008023044231) (lf 127008023044231)) (node (lf 13429788191944845590572) (lf 1062926485121237000) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3408175) (lf 1098971775352242218) (lf 3408175) (lf 3408175)))) (node (node (node (lf 9740205143286557491204) (lf 3178861) (lf 118760544206918) (lf 9740205143286557491204)) (node (lf 32438747504683) (lf 1134992876326256668) (lf 32438747504683) (lf 32438747504683)) (node (lf 120410953375891) (lf 1098983321835044876) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712130803) (lf 801717702841647116) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956877) (lf 981874339434151964) (lf 9731956877) (lf 9731956877)) (node (lf 7852236853) (lf 131948912050220) (lf 7852236853) (lf 7852236853)) (node (lf 138003407855819) (lf 1062972119015325738) (lf 138003407855819) (lf 138003407855819)) (node (lf 141304224719069) (lf 6567806583544469602324) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14429642887) (lf 1135026963804553306) (lf 14429642887) (lf 14429642887)) (node (lf 16912982202) (lf 131948912214068) (lf 16912982202) (lf 16912982202)) (node (lf 16443547845) (lf 990902981514461258) (lf 16443547845) (lf 16443547845)) (node (lf 3211529) (lf 990895278289027110) (lf 3211529) (lf 3211529))) (node (node (lf 121508719763613) (lf 819738698689380376) (lf 121508719763613) (lf 121508719763613)) (node (lf 1663051) (lf 1135043453861691476) (lf 1663051) (lf 1663051)) (node (lf 16175194343) (lf 111055640772616) (lf 16175194343) (lf 16175194343)) (node (lf 3277117) (lf 972886383109128242) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1335429) (lf 3342663) (lf 882808888037507132) (lf 1335429)) (node (lf 1319055) (lf 8855274908481676066840) (lf 1319055) (lf 1319055)) (node (lf 15906611403) (lf 122606955347976) (lf 15906611403) (lf 15906611403)) (node (lf 2105585) (lf 891816085010481160) (lf 2105585) (lf 2105585))) (node (node (lf 7453250302387237781643) (lf 3449251) (lf 120960775422044) (lf 7453250302387237781643)) (node (lf 4094009357) (lf 9298059818845317169180) (lf 4094009357) (lf 4094009357)) (node (lf 12544308438262509879316) (lf 990896931314827284) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 141303956283609) (lf 7231970430594467725324) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 14161191059) (lf 95668450787374) (lf 14161191059) (lf 14161191059)) (node (lf 32439015923739) (lf 1135043453861691436) (lf 32439015923739) (lf 32439015923739)) (node (lf 14832853149) (lf 882810542942093372) (lf 14832853149) (lf 14832853149)) (node (lf 974959) (lf 8707709960891962720276) (lf 974959) (lf 974959))) (node (node (lf 1946378251) (lf 9150287701274697891856) (lf 1946378251) (lf 1946378251)) (node (lf 581699) (lf 9298276008120105762874) (lf 581699) (lf 581699)) (node (lf 13282196222757368004680) (lf 129756869156972) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490073) (lf 8117369126630537445418) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3391829) (lf 990895279094595644) (lf 1409392645)) (node (lf 270365) (lf 1080947480969510936) (lf 270365) (lf 270365)) (node (lf 1504262753983447054) (lf 129755190755336) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16846315699) (lf 1098987168514752520) (lf 16846315699) (lf 16846315699))) (node (node (lf 10537246853) (lf 89620667195420) (lf 10537246853) (lf 10537246853)) (node (lf 1974417) (lf 100059182432300) (lf 1974417) (lf 1974417)) (node (lf 135804116066455) (lf 108864469516326) (lf 135804116066455) (lf 135804116066455)) (node (lf 16980598971) (lf 891789699013197836) (lf 16980598971) (lf 16980598971))) (node (node (lf 83417800140907063963435012) (lf 102265520816186) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9224227824150620029082) (lf 837769590141796404) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843843) (lf 1004411581708681284) (lf 843843) (lf 843843)) (node (lf 9445859000902036996286) (lf 972892978165727252) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1286173) (lf 900799095143661584) (lf 1286173) (lf 1286173)) (node (lf 1630279) (lf 136347495596096) (lf 1630279) (lf 1630279)) (node (lf 16846250155) (lf 666609712007053320) (lf 16846250155) (lf 16846250155)) (node (lf 3309861) (lf 8707755008982864412714) (lf 3309861) (lf 3309861)))) (node (node (node (lf 2617434119) (lf 3473761) (lf 118760409989188) (lf 2617434119)) (node (lf 160535408902148) (lf 1134992876326191132) (lf 160535408902148) (lf 160535408902148)) (node (lf 131955221397648) (lf 909832137485139980) (lf 131955221397648) (lf 131955221397648)) (node (lf 139104933028069) (lf 666609713215078412) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 11745222791) (lf 89620398735384) (lf 11745222791) (lf 11745222791)) (node (lf 837769598262853778) (lf 102258876825644) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1794139) (lf 860290894329774122) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 1098955282677825548) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3691192343) (lf 131954482479168) (lf 3691192343) (lf 3691192343)) (node (lf 68723839311925) (lf 131948912050228) (lf 68723839311925) (lf 68723839311925)) (node (lf 7315726437) (lf 1004418178912763974) (lf 7315726437) (lf 7315726437)) (node (lf 3162371) (lf 93465468026918) (lf 3162371) (lf 3162371))) (node (node (lf 85837127663781805736230924) (lf 9298140877041540218896) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8486466154191170060422) (lf 9150566955237920948296) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980517101) (lf 846758097832804360) (lf 16980517101) (lf 16980517101)) (node (lf 3227955) (lf 7748479285549995622450) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1812045835) (lf 3342701) (lf 1062958370959196230) (lf 1812045835)) (node (lf 10994736881380318609451) (lf 7379535384781250838556) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 981902380672499858) (lf 860280997248581652) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577880279) (lf 118756651352076) (lf 16577880279) (lf 16577880279))) (node (node (lf 10805715085) (lf 10939170860) (lf 10805715085) (lf 10805715085)) (node (lf 1499191) (lf 109956800512044) (lf 1499191) (lf 1499191)) (node (lf 8191345281055680184474) (lf 882810542271004722) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224522429) (lf 8707628896098669903892) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 13745439023113) (lf 684626311150501904) (lf 13745439023113) (lf 13745439023113)) (node (lf 16912982172) (lf 1135043453861691444) (lf 16912982172) (lf 16912982172)) (node (lf 7986815079) (lf 1062960575552520266) (lf 7986815079) (lf 7986815079)) (node (lf 3178765) (lf 945863679390810150) (lf 3178765) (lf 3178765))) (node (node (lf 121508719730829) (lf 963853888912719896) (lf 121508719730829) (lf 121508719730829)) (node (lf 58829979607051) (lf 122605479125012) (lf 58829979607051) (lf 58829979607051)) (node (lf 16040911055) (lf 882798990016725000) (lf 16040911055) (lf 16040911055)) (node (lf 3440961) (lf 9002920932959310135346) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335431) (lf 3293515) (lf 891816087292264508) (lf 1335431)) (node (lf 1269903) (lf 963853888912883736) (lf 1269903) (lf 1269903)) (node (lf 1941701) (lf 122608163454984) (lf 1941701) (lf 1941701)) (node (lf 7986896979) (lf 990895278289027080) (lf 7986896979) (lf 7986896979))) (node (node (lf 24740152582149) (lf 3219847) (lf 134154915053672) (lf 24740152582149)) (node (lf 11068532865973856059404) (lf 1080949679992766492) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 65426781003847) (lf 1062954525352886292) (lf 65426781003847) (lf 65426781003847)) (node (lf 1153058410315284696) (lf 8117414146134136815628) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 14161240211) (lf 102265520603188) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550600218) (lf 95663149187118) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1827035) (lf 1004418178241675324) (lf 1827035) (lf 1827035)) (node (lf 2105583) (lf 972885281584218132) (lf 2105583) (lf 2105583))) (node (node (lf 3959644171) (lf 927820693310373904) (lf 3959644171) (lf 3959644171)) (node (lf 1630403) (lf 1080973869248479296) (lf 1630403) (lf 1630403)) (node (lf 7315742763) (lf 120959097700444) (lf 7315742763) (lf 7315742763)) (node (lf 3490077) (lf 7453331375972059414570) (lf 3490077) (lf 3490077)))) (node (node (node (lf 4630683653) (lf 3424599) (lf 1098981670956892220) (lf 4630683653)) (node (lf 4362346513) (lf 8855419023669752184856) (lf 4362346513) (lf 4362346513)) (node (lf 16040714439) (lf 860268902083624972) (lf 16040714439) (lf 16040714439)) (node (lf 66528306159669) (lf 118761349333000) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1140973575) (lf 79169333854224) (lf 1140973575) (lf 1140973575)) (node (lf 30240126951443) (lf 113254932578348) (lf 30240126951443) (lf 30240126951443)) (node (lf 9076798002144061472918) (lf 122609640030246) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16846250171) (lf 972892977628856332) (lf 16846250171) (lf 16846250171))) (node (node (lf 83418980840616371656237060) (lf 109964249595968) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 35738222026805) (lf 1135007169977434164) (lf 35738222026805) (lf 35738222026805)) (node (lf 1925349) (lf 1004418178778546244) (lf 1925349) (lf 1925349)) (node (lf 1056893) (lf 990910675210174484) (lf 1056893) (lf 1056893))) (node (node (lf 33537319477269) (lf 981863889644290064) (lf 33537319477269) (lf 33537319477269)) (node (lf 98531217785703672605851654) (lf 1135024762163740736) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 68727060930667) (lf 846753699786227720) (lf 68727060930667) (lf 68727060930667)) (node (lf 3309863) (lf 8707809052178392956970) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13355901063) (lf 3162467) (lf 8707854102468317904964) (lf 13355901063)) (node (lf 56628540203047) (lf 837755296490618908) (lf 56628540203047) (lf 56628540203047)) (node (lf 63228026200147) (lf 118760074739724) (lf 63228026200147) (lf 63228026200147)) (node (lf 138554908754148) (lf 7231790286609372577804) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1187857) (lf 85766403620892) (lf 1187857) (lf 1187857)) (node (lf 8929061901273685835922) (lf 1080966172666970156) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 945860936517435434) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852675792889672121417788) (lf 882786895388786708) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 5838921751) (lf 138551552344128) (lf 5838921751) (lf 5838921751)) (node (lf 33538661785629) (lf 981894675969933364) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852630117) (lf 122608834904134) (lf 7852630117) (lf 7852630117)) (node (lf 3227907) (lf 882803388063301670) (lf 3227907) (lf 3227907))) (node (node (lf 103914386186381) (lf 6715317487938654404632) (lf 103914386186381) (lf 103914386186381)) (node (lf 40136939708425) (lf 1135020364117213262) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584211051) (lf 118757188075528) (lf 7584211051) (lf 7584211051)) (node (lf 3473719) (lf 8707709977384637136946) (lf 3473719) (lf 3473719)))) (node (node (node (lf 5033287691) (lf 3457393) (lf 1098997069891141706) (lf 5033287691)) (node (lf 129205167055019) (lf 9297996768450533867548) (lf 129205167055019) (lf 129205167055019)) (node (lf 51132995625029) (lf 846758098034458644) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577650871) (lf 7231889365801174908940) (lf 16577650871) (lf 16577650871))) (node (node (lf 1543675923) (lf 102265520603180) (lf 1543675923) (lf 1543675923)) (node (lf 11437512784544503480342) (lf 1117002666804314156) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1810525) (lf 1004413779524010034) (lf 1810525) (lf 1810525)) (node (lf 139104127525053) (lf 7305712375291212873748) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1261021641035644936) (lf 684626312492679184) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 516151) (lf 1080963973643763766) (lf 516151) (lf 516151)) (node (lf 7986798631) (lf 118761350226002) (lf 7986798631) (lf 7986798631)) (node (lf 3375377) (lf 1098986069003108390) (lf 3375377) (lf 3375377))) (node (node (lf 8117414157133615939724) (lf 7895990173451506008088) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 99740291233317385788735498) (lf 122609103093823) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1974385) (lf 1062942977795899400) (lf 1974385) (lf 1974385)) (node (lf 3547567) (lf 118759202029618) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p36221 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19861278660860f0e141834475874611d219dc38306750cd61c1833486670e0c1994287849a0a1a16bc24f05ad0b6e12782da88fb0e8c23e4477874611da1ebc39f07ad130629084c0897f148425f44bd8a4212f216fc24f05bd0b6612782d885bb093c16e4289849a0a221ecc39f07b10f561cf83d487a30e7c1e843d3873e0f4a23dc3a308f512e629084b88977148425d44fd8a3e13f227cc51f09f113de28f84f689f7147c27d519f8746467a8c2c24d230943de29090f6a25f093c89751e983ea05228f3c17d23cb21543c9c8970f251e963d28210a3c7142c8e151e183b608b28efc03f075947762a386589083216c42047dd912e1f728edc1a703f13e2632783ad10122232771cee31f114766155808d0509475e06b80d300550eb61ca83aca3ab1d3429451d38686473a7bbcf770912121478f4f779e6e12448264479874611e2771d1d31dc612447bb51d38912121476f51d186b2473e28691c2a09f122482751cd8922122482851cb8e8a470422d8845108e22b44528851107a14a48e4c2070945471e3a2850d2362471611b885d03a21e863ff87a0839f074414e81cea387090c8cd51c183421abc8dfc45b09cd46f635b8334a377028489e81cea37309fc19a51b78a42132a8dad0571e82123484b45ed8bde17b42a951b390aa225644b8894a36308dc2868528a1233d248308487212146be38e87250e0146b61ca803f0276457c1d644798c7211e253ecae1151a29f41a08a549f133bb47c484871efd46ae6528d8f090e354a816cf19205a121c80d4479824211e28d4c3ed08720f628d3ce9b1cba121c74b519b8e9a14a489c838e95c3466c578834315c1469602185d0866f0e0c19b51a3822e11ea8d0c521099d467e28f852108e946762438e28a3370d341ac8b8ca3330e8c08b8478a32f1adc19b5195874611e28c9c57900a6165c8c8c06f21c321ac3b9c84f0ee51f3687087cca31f0304154518d8afe188417d853b04d61dac432518b848e0dac28d918686730e0c19c518987061adc19c5187834e07fa8c2c5b9012a0a1a8bad17522fd460e2ad8596a30301e413a45f58bf217d42a943a9872a0ea28bfc07904f545ee1f6843f07b1410e8bd905707c2410a3e1c2950f8545f685c83eca2f70f8c1ef906ea2f30f8c2ad83aca2ef10ec2035175a1b61dda8b9c73d0db945c60b384bca2df00ec8b3516d842608740c9516b870618ac3178334a2d3021413d51678ac20eba3e1c5610b3e0e5403c803b04f61f0c1d74809909e202287cc105007a0bcc24490f921e604ea3c6c84f0f1945962b586fb0cb1458e37e865aa2c30e540e390ff225a457e405878f8fe21e3a720ce411c9e1214715515da2ba123c2418e42a2bb39042448e4ea2b704d40e851598bca0e0406082a6871b1d041c6452b8e9214aa8abc55f0da6173a8aad1410e9e1cda8a9c39f0a4614841ec5151810a09e23eac89d0fa9419e2b3856320cd453e090847c85fb0dfc17e514d8ede200a89bc37b226d452e01a83aaa2930e7c02e80db07b1451e45687cca28b214c3cdc8a50f35450e8708822a2831acc3588552a27f16c42fe513d841a03a289dc6b50a321c1a89cc7fb10b3216c42c513784860e4289ac6af03420c72899c3830d7e17b439b51318a3e0e0c3608736a25f18e409082da840718a42a986710cb9080610082130405445629d91150b9d44b61758491020604f2895c55d04b144a62c0805b0781449e036889f8f621dbe44f876ea24b010c0f8814ca247014c0ba806ea2431adc39b511f8ea21c0288ec2570b9a446e43987b2a233037c03651178da2173a88ac86f113a217a889c0390536096a888c59d0b95443e2cf82950b95443605c81d903ca08b2885c3ab0b9e44264028873912221ca881c6d30ca11f0e88187c2a20f0a3c12b476790121d9c882c7b704ad206640c9103913a2002880c819113a1eba87fc565007e12441d750fd8c6e1b0416e50fb8912041409e50f98ace0bcc12d50f78cfe05c425e50f5827a43ce3da878b90f21e2a878c0ab103222743bb50ef8f2e216c44c414f8d6a13e20a4c14f002a05222e8c08b017117362e885310b9943b6876818b028943b6873822d030a0512875c59d0b9d43a62a985fd0c561cda873c113022208b286ec4b70d0100062bd8001216f165c3ddd0dd0f751c2e29185fb08891c26384871b0e151f0612790b68ed71dac3e050e58f7e20564278814a1c71c6430588ab21c322b443d480d913a20623acc7591019000600090df8af609a286ec89d10cd436e44e87c29067059c11647638ec620ca86cc579077d21a62cb875d8eba21a2407c75d101d435e0c784d4876b0e741da50d58e7a182a3dec89f0f79434e08a814c903f1d9c40f47c58f7a227c3e250d18e861a22867c18f02891f5e44e87ba8f8f1f5c44887c6a19b045c0a650cb81da432642b878391021e0a863c16b02de00aa862c16d02d200aa861c16302c200aa860c6b5035213e285fc0c101d542f63f288ad11410e3e1bd838e8cc3045416d465b8cc2150432d4adda17a0d4c19f8add0a022b6a85ed0bd217e0d1c2808aeca17f14045c450bd95d242ee1a38b86a1730f5c22383d8a16f045431782daa16b085410e81fea167085c10f81fe9c670f741f18e32a1633a341748ea4a15f1c8c38d81a7066d42b6021814ca15700cc01e80391b6d) (ReplayFast.packedGroup 6 0xe8427b52c78cda0bf2202c405036213ea932c01d02891e1e0508786904b4994412482b8f4e20aa962c7930f454b0e0c78148a437170c90d52598bc64962960c04301714afe3ae853aa57b10dc21a8579250e0ff295dc77d10151d7e40d875ea573165c95bc75d10054ad681a8f110922404a959c359254d4ac63c987f7072148ae35a922aa55f14fc2a5865ca47b0a1414085b924794ab641f8854a557211c42952a7871e074c3cf87faa4d7030c0744b77a4a60eb25bac5e301861e1a5acc83b10a214b2536c6330d0126b64d6845514d92d263e686089593068c0d2802a94db29b41218b5894db26b45ba926b254e29b412380b516b20e245648b77169149e60ab818094db2dd49538a6d16b249e41c452a78e924842951c62d23311ea63c187a896d321ec3044b63a4ae03aa590c1a7231126b69518b21135a4a8c2248b6908a22d8c5648615048249ac95392a90e9a2d62954c2410a594a9e2f580c310a2215c8a388230f064a3421b80e901d60a541f0829120794a9692880e8a5472dd43a489ad048248448f58b58a54314b48f28182a53f15bc32e529d8e3a1c94383529b81564a662e792978efa21da94ac741068a485a5bbc4ff0a36466c1ad8b76a52719dc39b52918bd610d2947c6330e6d4a362f582a6a517165c944c75d0f614a1e40f87aaa50b00ec0554b49a30e0d045a452838eae1ebc12d528186ba0dea8fad1f501d149fe06080e8a4fb1cb4158527b8e7e14a293cc3591591491e1ae9246a4ef0664352831ea4eb16bc14152738ade0ed2419c521106549c63a0838f0dbe222c3fa526f828605040154b21856a2c82936c26f063d49ae19e921516b149a63f88864a4cf218c932c83f0949498e03480eaa4c31ad492fc1a9245547ee8fd8608a4bb0904034925b8a5a47940c0523f8bca48fa438c75d10e149661f78434a47f1d2c91f52578f261e0292ac25924a71ee44055251a19214b2927d1470efd49360658436a497170c3c352498a1e482a923c2350a1e466a922c6c109f9482e11b80a123da482c42b820d0f0603a2921c66d02be1292904c5e3241149060609217871e485c07442d58d7606ac16a833aa47f487c8ff8608a47b06cc27d48a98f361e923d0c7a1115148ee0d086af063d48e6741829b1f8948668a387e524320a9a91bc1d323e203a291ac217044a064a919c159030148c60d484faa45f178c21a522d8d4613a2915c40109f548a62b192278536444c912d11b0b9d482e11b920aa41b483421a521b8e7a486c8f65223880248860d986c109f5183639684be8c0f18343888606a43f08d490e521b90a6215c445887f243548763a5838ea4371b7c38a8608a4331c5418f52178f0a1fea90ac24324271d341c792118ff6483e42c852ca41b0fbc218520ba3da45140e95209818610d2903c78301d5481643f860aa4071ad427d52018bc60ee421b51ff8ffa22128fec757100147ee8fb852ca37f066c35191bea3f314a48fbc859110547d6411877ea3e717ac15451f18f061e728e5c763100d46ee29486df2373222c42951a9a3da464e86480eaa31f02d40fd517982b205f28bbc7650f55432e86591eca2cf0844432478781d218243c38884a2c3030c07551518e7e143c294514b90fe1822896c121222f18e416e510d802200740a6510b846646ea86cc043221942e61d091a8916b0e848bb48b3872a442a458c667239522be1f09192915b1d1429448a58abe445a451c3872371227601a9178871b0e048c7437b86f60e3244bc39522cd22461ca914a910300fc8b0485b8b4e4542427c39721b120a601f912c87230dec1c842a787020a9a1ffc39907fd0f061cb83c085ff0dfc17f42a987020aa21fdc39907f50c6e1be831a87170dec1c5438986f60e223ffc39f21710eae1ca83aa874f0e541d343af872a0eba235c39b08d50efe1cb83be88d30e6c23447a78ffe1e9a3fec7ff0ff91fb63ff87ec8fc71ffc3f147d98ffe1f623ccc7ff0f311e1e3ff87868423216c108479f90b61e7a3f8c85b10511e1642d87848f2f216c3cb400f8fe2003a3dcc7f10f711df63f8877c8eeb1fc43ba4765909e1d923bdc84f0ef521fe440887e904f220441347d191021f4241cc897107120fe44b883e911722944514847914a211a41bc8a5106d1f9e45287e68f9722943e54861915a21823b4c8ad0ed121164568844907722b441d4823915a208a3f2c8ad0fc91f6e45687da90f321e4445484d90f221323f7c8790fdd206e448881a8ef322443bc485f913a217a3abc89d0ead20b644e882c8e3322c438c48ab916a1c62432c8b30e31218e457871890c322ac38c453b90c214ea42fc85f0a751eb6432853a8f57218c29d42118f5608423d4c7a904211e9e3d682108f471e9c10847698f460842007c769001d1d963b2800e8ec31d84007475f8ebe003a3adc75b001d1d5e3ab800ea3df10e4203431d86fa0c7218fc37d063d0fe61cc83f887fb0e641fe446d873611b28ecc24d23b1475612191d4a37b0e0c8de414f8a3e053a8b8c52122e1465e1c19196a31702d48c551a38746468a8f6c2410a5547ae3a69136a2d3169c8b4514f8c72453a87fc39521fd444e2b19112a1fb093c87e513586fa44d2894c3972251430628c90c085630e1c15844458a461112140c24d05010a1612682848507093414144f58a3e13d2203c3a1080d)) (q (ReplayFast.packedGroup 6 0xb64010854b0c5e0a246378cf11b1a121ca008257051e4e7c6d954018f6e20241d74d3985760e0c1c28d3925a24efc1798c849a734e2c69e839b18a230442bd8383070a0e1c16b92d105b2008464286190a9600f4144912b19b21ebc42f859f0b4e353420d8d38a7ff0e0c1c385af27794ff607c936aa7f70a6c12b48a58b3e22929fcc4d907f94fde1f183aaa7eb446c2e553b98b964ee443b53f38156142487553f181be4daa9f7c06d21c216529f6cc51051a33629f5d25322554fa666c828f084e35329f3c5630066095a9f2c59f0b3a33a49da8d72a7030c549c053e3988e4ed462b53e187d60ed29efc5790b294f7600883b48f931f243bd8cc0a7b700f40198c0ca7b318b48ca53d784b2494c1d553d580f201ec66c93b51a714f4e01a83ad229a01b29e8c8150f554f3e2ae85691a914f361f19182a797043c3ab53c982b24c5c877d0ef02f94f1e029806ea78b152c32c53c38df64d4a9e0c011003a052a5bbcb7704b14efe1c183851aa24d5c67b53bd81160a229ddc079014d4ee63dc8256a76f0f843db880911214ed61c18387276716e404a8288a763210443253af80660ba489552bfa57e165a9d6c59f10bd4eae2d383faa7531d5c3d78258a41f483c3f0528b8aba4a2c89553a78ace4e961748258913f227c12b480f901e1d6a657c10305ce32ba9d1c5671b5d4e863b287b6a73f0e1c30a80f905714e763dc8258a7371a0c26a539980f64e5e3db877b01554e5604285a707f94e4e03d80aaa72312a4266538f83ee0e0c9c6c6fd06e54e2e1c183852713048431c82dea70f1b141b9538590e617229c1cc73014d4e06001800504f61f1c167537f87060e1c662537d87060e1c93a535d83e20db29abc62f05b133461c1836c998301e40554ca9862a167c8bf4c738ef21eca608d357195230441738c7305d233446608cc9870a063c659c69b0621310e9ae8258982333242ae8c431966010489587b710120eac1f18c10a6f707cc85653798df2196a65bc62d0df2197a621cc1118860f6c664855d070a00cc89587b70f621dcc3ae8cb70d060c440ba9378996f0f6c2cb8579196d4de60378053196f0f9465b537783f207149aaca6114be0d14537535387060dba666c6ff06e133160458280997b16444d64caf827643cc8954c4398220e149aa8311199215749ab8ca904320884019912b0f5e1ed43ac8879195e0ed420e8047008a33140fd8c731886071c533848f19821a6c6684caf8d0632bc65e8cc90e461cc42b7869f26ee1332657c3830c4e4de42b7856d19a23334327864d0da6122424086c5195e31cc9a98cc4a6f3086411083b5008e01146398c43083a33140fd8483038e299a9aaccc902ea0c3c608803322561ebc3db87590f1a4d54668856f0cb619741da862d008e011465e8c731886041409b81c5038e32bc37e8cc4a6ab33241878c1102ea33040c78c7326aa04ec2448cbd09964dde24e84a9196e4dd61f0857900a60f029b9c03d26e304ec9b7d0f304b14db61ee857923054dae1c382b8a6d312a48cc53678c4e043c2355365822e052a9abc383070a0b6416b912f25a218bc07e8cbd18e6334424482f3007a159c12c87b70f6a1e3443c813b26ae4d8e0ba93618d060c429afc25b26bb193c9adc8790f694d6637d836ea6af0e0c1c282d90c3218bc3278cd0a6ab0e0c1c280fd02060b5c654535383ea0dc29a8c62d23454d3e2f28608a69b0df4352886096874d345a6834516854d361a5835717054d2e3a59349847e485a238c54707aa11c42605347848609044dc528f8c6e4a3a9a2c6a50dbd4a460659290a687059c0c95341841a03aa96cc24101864b64296533f816a091c0ff533d80de4cee44f82588753014401a806f229a0ea299cc1590e8a4cde11e817d0f262154296533583661b0427c51b98e7e46e2066c0cd019e00aa999c6a506394cc633e8306a65f1cfc2818528a65b1d34954526b848249aa17fc66d02be0bfa995c36504de49da994c1590cce128a993c60510fe1c62992c5e30c111e7643f879ca647055c33482fea64307240e58e62a393199c98b889910b221048e4852ca63f140c2878a50a63b05c4260531b8d4646ea98cc23d03014c5e333868895ab055c0ac8ad4a62b068c0fc411b823e046c116531383fe461c0d28286a6231d1492dc23d24b50dee11d835706f54c3e1c181a704594c360d38338a61706a420184faa4f301a493c530984861fcc1c452c782be4b1a983c26f24754c160f390e6a607011c0a55301863e4bf41c752ff848609bc1a086af03420e2418f92fd8fce1fd297dc08b25f14ae695c83aaa5f316bc1424b2186d62c8297bc2430711498628a9260a5eb069c8cb52f38c5e1972978c19b0a0e456a977c405036648f419c52ed843e476419c4b6990c22da28a8d15125d7432407452e98a3606a435a81ff081e13ea5bac74904822dd2973c15f0cda08443f082fc8f531ea40745251848249440754b63846604b40348b6303054b6e96d81ad05ad4b96028826aa5b744bc96d82d8a5c716dc14352e1846e454296fc6a30dbd4b7608a82dd21fa18e427c52db8c6e13e296cc435104f209c42b52d7857a44d296ac2bd06394b4e285823d23711f663ec885ca5a3045416b52cf82e212fa966c50b243546e629491b90db91f8e17e87e311554b2e11c8b74a3771cfc8dd52c98746) (q (ReplayFast.packedGroup 6 0x510e35a84f4a883157412b50f585da071487a825aa87f4a2412b543182ea133a164c2c9059d50a603180a2a80b01ec05340778736043403b8756a80313549c687530e6d4e3e0c8818904594e3626a867309994d6672b931d8af6014413451cb86420b726a2c07b1a8945fe2bc83e100a60efa6a2c59d07f535062cf829522fd34761f090709a2715ec9724cf18af20f842cb4cdd8f7a1d6a668c67f2639328e020825a991f00e40198dc098ef043c17082cf0592096a5bcd1cb075d2c663de87b092330e0c0fa938c91bf332462f48b38c5a13ac8d144198ad2010412c4271a8521a220dfcd39037e106467b8c85007a0b9c081827111661ebc9e78258916730443eb87d5059a14d4135805118410c5e2b3861d04b20b34164c7d50f5d09c65bc8d4118a24dfc66c8d3919ee0b9c01e8c1107060de41c382fb04e20c5c6a8869b12322c6458d865b135a0c6416486fb0e8e353434485630b3e224c12c88610f5e15f442f4317891e22cc6a242719a7233dc6088c5126fe336408182e7007a0cf41c1825d18ee35442b3861d091e09646a287af0f6607dc3ea887306e60b3c36286ff062e09c413782731a9a1d5c2e488df19ba241263bc03d07060e1434d836d062206dc0ba8137279e4dba5bccd3919ee0b9c6288b791a7233dc1738387163d2de69bf8cd907064d645a24419837e34e420c8c3f18ee34e46258b79188e040c173856900820e541c18385070e2cec5a28b1f059209643d787b914b92de608182e718ee2de263dc7690fe52de66088383070a0e1c59d8b4516f22c7a63bc48d0922318c62f8c6f164b1a6c8b1441987062c9420c8c7b091a12446838d1d1a2510665928c770832323c2468c9a991f2c9463b84191b3e22ce0fb8cd0883330442bd8cf11166325c20c938f194510662b48041072a187417482590f5e217c2d38419191522ce245847f1946323c649862d11654a9e22482b8916715a4020869b0cb645943628c9f181a0a3c2cf83e3116533c62b48041070a0b9c081848d092209643db878d19a206dc0fb81371b4e36440ba8cb299cb08d49534cdd846a1d2c9534c77a6fe0e0c63b848d0922339468e8cf0964b4dfc2b48041164a335463b82e728012c9666e8b251a1631ec68982f30ad201041ca82590f6e202444e8c1899bb2c9466e93a896f309c45bc53a98ad20104a0052558ad2010492a4cdd85d20b9c6514b258ad201041c18cdd164a0ebc40587b928760a3c1b786fb193d4d661378ac0964b0214608838728624d641738103164a2c7c5bcc56900820e5412e93a8964b0e0c1c2838716f22c941378ad2a6b30e0c9ac8d0e99bb33742b48041072a33f464582e7020650fc6bb828f280950fe2b4804107061beca1f4cdda862106c64f8d0f0ad201041738259072a3372a1fc373036e50f69b7813c996f043c65b543b8ad2010412b5431851e4ffaa02c25b19bb33743d753ff8ad201043b383ae9a3b07dc9c64cb78c4e11b20dfcd39037e33cc68b8c81189a01042b482e704b21edc4048cb71a5e225c68e937f19ad34766408cb71a5e01042b48cf305ce09643d98873051e167c2e786c5092234cca198d20996f01042b48cf319020b9c12c87af072a4ffc66b8cdd090e12342488d1d1a4a32dc69953bd8ad6197a66ecc1107060e141c38b3b168a2c7c1649404837f34e410c822119ba31446258c3f03f201042b482e1277a096c3d787b70f721e340df4a5d98220e0c1c3943a837f040c1ca8c1114ba0beca1881bf062a50f462341bf87062d045a28491025e06fc500543d98220e0c1c382c906862c6ca1dc25f04ba1eb43ab859b00e60a22a18c103070a04dc414817518de32cc62f542f87062ae455d8343148d4ef61458299188e4df46354cdd9a723374a17828b277950be69c8cf705c20e0c9bf942b19b14ef69bf8cd899bb0e0c66e93bd18f60b845a2831528614ef61c182ed168a2d441a08ac099bb337463d848d084a341a66fc59f0b9d3376170942f2862121c248848d19be15a4020838319ba4ef414c859d04b61ecc43985cf157250e61a28aba99bf4ffc6788cdf19ca32de2b58cb6a77b36cc6c48d9719da18b434d94352779337666e93b5277a35ec6b5853f0a9650de34d865c99bb339420c8cdca86b14fc32e54338d36196aa18d37f18ed50be1708383285b0a2ca15c315157106fe0ba830f026e26b40df9426a8531ff444d54278e8e1a24a12c89b28471ff41c854218e8e0e42a0fc1b706d9507609e878b100e0eba03ec07d00aa003aa0dc38306e5506629f93c494bb0e0c1c28b3716720d0c52e5417822e4deaa0ac4d908d94a5611f9294a8231dac405540b8fae09a269cc2bb1a7215a42b393be9a73502ca038d3919365054179804128215056a068daea827167c2e5541184b21edc40490fea81f0ebc88485caa803500412c540d87060e149ab540b9a723522a04c2f3277d440e244861b2205501e1c1838525a1501612f827310bd500e2cf85c8a73b4e7444753bd87060e1c9de4d8d80a201ba69cc383070a4b4469c938b07060e146c68c8f280a1214a01540580820e54608857b070a303402883e3113a202c40187750eba01bc9b19182a8074d5c6514d8d9a720104a01912b0f6e202487f804122564e2c1c18385280a4d5c6c654058f6e202424383aea80734e4020938b07060e141c382f305ae) (ReplayFast.packedGroup 6 0x109c6d6413f9b5a1f0c6ba8653027e108c6d0946b1b0e27fc3c5c0990436088c28f8125038e07ec26c8483153904fe6d68653027e36849028db1193a00dca428d87288a1e2c40390ff26dd5116082947b006e147c09c9445036e34b437f851ca90b51ec290851f0746453c23b8d0d01fa0bac214813b1a961e2c40390fea8f712449b7c4291a9504fe6d6813f0076107c6a5413f9b6204fc9028652827f32740e3848f0ace0bcc9b7813ea8f30ebc9298ca2a8ef51bc64e48a5852a22923e1c5210a3e1f0c6c3852328ee101c0108476a8ef1f0c6c3854b233d1f0e3e1840f18d12a8e28f8aa30a0a2faa3e1c40d1b5a0a6c3e1840b1a5a36b404c87290e42086c1118da10e0e07fc36b81cb14ad1f0e01c840d1b5a0a6c2b18c3519d601e43e181b7220a02aa3e1cc350f8633aa61ac51f0a462fce04a85b9080d1f0e2068dad17e60e6c28f87c308fe121461a8da08f87167c14d856322de1f0c402831310e64e1c2e75475822a51ce31782dc9abf00dc082839b090e457c8b74c359b622c1637e851c94831b1428e49e7803602e2329cd950a4213343298d7513ce0fa46af46538816194a4f3c9d513ce361c5828d4b148231a42908d95099a0f6c3298c35084636b261ac07b00760e6c2b0859d07562004404880d1a8a0ff41dd84630f552c1620e865293cf279c5208c6893cf147c8cf854b0a46148423b8021080e35d41cc8547003a454c6af946f193a18b46d884791a1a0bac07e865313ce1b1428e81b7006e01ec09b87890eae014c61a4a41884a194a505d46f1b0d279e32994730a36290464e8a0b1b5a13fc291840b084a10746ba8c691a96167401b807b0ac22fc41d789e71456202c40281c50efa21cc87585c72416178c5825473948232743298a3b17e210746a55327818e03243ab4a4193aa147ca378d87264e290422d8a3aa64f194c28d81489417108c329c6531b42147c2819478940f0c841b746539b42147c32994771481194e4468da114163274329947505ce3434a418d8709064c9ca3d836b0c5e0b641858a38911b1a0ca394653a64e51ec0db8a0b193a00f43628da113aa301c39487211b621c042b3848f05e604fc501878d0e9a223450386670ca551ee5058c9d1b4251d41738d0d2906361c241851f28f5520e290851f28c95206290851f0a460f441e985450036101a505ca0b029151f6190836ca22f0c1c1884a0ba22e343499381f118d20dac19e8da10a3e282c1748db10df651f46d6829b0a0227e2505c51f1416280450189ed03421abc3a68243051a4c02a3ec1f118d21bec6d6829b13e9445e99381f118d20dac3628da1022a0b7488b86190c5e361c6d884810ace00e4a3986830c96223440483af2606352a993c21b044634b4a3a932728fa07fc02182e11a1a51fe08a814aa8fb0524993d4751a5a0bb464e4a078b7a147c2918a0b140e14144ee836b0bae280450686af0bc64c9a90bc2410186485aa3dca350a0a279aa3cc50b146951de2808a3aa8eb368428f8a0b0a022822a39c52128e3133c6ca528d81964a32996c5d708ad2fce2048d4a97cb109c3804b058e9202944fbc237162214a24eac52113ee2c142ff947113aa13fc211840b083a10946d68d751a9631a401d8be528b20a748e18bb097cb48145f88c9c93ab17fc6d089d5084e10842078dad1a9635d42b080410b3a2fcc2e3887510120ebc24689ff9b2a063c64e49d598d236842908bf317ca175c6d6829b13fe1fec42c89d50a022c1a4eac5210a3e27549968bba97e7148428f85030a162f825f2c5210a3e2f942808bf2a2bf457c09c5471856e2c12902c18f1b292fc624884871b6251ac6c347718ef21dc2516ca2d07212f8e3a491ed162347dc3054b058a42148c5f18b11160a1d242f1860b110a1ff48f58aea97c72f8c6d6829b18d203e42108d4b0ac2148c22b83db186a332c019889100a24534a384be38a42147c2de84231b4248145f8850117c5481630388850ffa27fe290851f23d62eec2808bb093ef14844ff89f6945b48143fc49ff8a42148c51689ff147a178c3a4860b110a1ff48f58a1e93ff0adc15a8a1f130a27fc3a682430722030c3fd87f30f0a451c93f828d251951c6291806f00d61dae1ed80df08ad163e1ed85210a3e148c6ca8c2d0b16163c1f183e11a8635641e983d11986012c00d801d0a8a151c203847d1ada360420e841f08420e646c98d9918c213642ce802f00f60ff4410881f0ed6003c3d58d13020a043c30d82f7192a34143e08d9ca8c3518463052cb90161dd496593c6a8c35184634546f8a42147ca34546d820646b40ba91a0a8d718b48cf5469822e11da7c4c5211f121a0c26754678d36133aa32c3a3229d518e1798258a8c35184020855b0756200c3ae94630d06202c3ba852128ca133a965c8030eba202c3ba88010eb215e48bf80530b2a4b2c036546582ea302c03780511889518e2ad8c450af6165ca30c3e31815517e551945d8a062a72a2dc6c103660ce2a2cc59d281f1584a0746258c4a1a9416754578a16190c45691b30d1144863a89120874f156c22b85ff074e515695b8594a8a7016c13447e384d209ac2f486690fc54fe603d93f8a8a30a346ff544f85d20bcc6ea544d8a7211b287ac29721e9512e2a58286a20b1dec88254498642461288ec6d12239511e177829704b5511617881c521f5)))) (q (q (ReplayFast.packedGroup 6 0x17fc2ed86fb1a4d119e04c800514a2127c31185131a8e10c401d855b28d6361403d821b0446147c1d78801101a20b423383fd196e169c6848ce728ea0c845b681ff1a4e21241af8a9c88cf15ac002855b28d636141cc85210a4620d44b48bdb12ce0fc43f6810f08ce342442f862f0ae6197c2ea8552906b11943f6c757198e014461845138c4601ec04c84310a26212c23f850d184600bc23f883500f61fb405548358ad60a3414b8cdb106a34623f6c47f0ad61ddc3bd880d0f6e4fe4298859b04ae0a5c3f68d18909751ac69f884b0ab600ec28680ab0efa202c1d583e31851144e04c84310c4601eca35851309b234fc2ad803b075e202c3be884b015606dc0e585091a3e1bec551484b8ad60a5c1468d1f19c220d637d8615103716bc2ed4513813210c42b5862300f651ac41a8d3f0ab600ec1d78801100e203442683fd0b36206c28986c50ee120d604c84310c46086c111851f109620d40ff8d1903962a7241ac51f0a422f842918bdd0ad601ec1cc86fb0cbe00e42a3862f19f227540878835001e012c1de91531a6d212e291851f17ba0264218856b0b7a188c03d863b0436088c2ad803b075e20044058807101a20b43be884d27f2275429c85a308da0424086881b153a144c05281ff0d8a1cfc0618241067a1b6c32f88a70c5e2fec108481b8c46168428f8099086216f40db81c30a1e2a8c2eb8be710231d248fd4779a3ee1822311d46b1ad235c469d855b007611fc1d78801105a188c6bc856b102232dc67f862f0cbe1bec3bc81cb1a3520466b8946b1ad211fc6bc8d710a0a1de432d869b1ad91de604c821b04461bec0ff8d1b052e293a311c0990b7a10c224fc0050ade011c1da83db083e0fac1f2845308a235b4a35839900f6364c6c0849f1b3230b46ac85570b3a00bc029857927f2188c410881107821174007462390361de4425449f80f6148428f852309b22f745f089cd17ce090406185e30e9235641cc849f1806366429685570b3a214441188610c464af2528d46b0132086c111851f193232340fd8c9109b229446038a9d08fe321c9028c94980f323464c946b1922136428f81cb190614342878beb0df60a6c6504a5189b2147c584850d14a1282e01c825693ab136465b484b90e6212a446c11505b9212e03d859d07fa0a6c03d93f2909300e4414c55d0ecd1fb637d87718c2a176a3b0c569194501f63b8806c800b01f400281750a42519c6ca46258f4e2174293407d80fa352c6ca800502ea04fa2d6c7630ec104fe29083eb099901f66d88a0b008236c42b283af100e21e403e861b027e16b4179864e8b5b00140ba888c885f46cc346413f800a05d44468c9d1b6201f430d813f0aca0ebc403887910161df400281750c96193c2d68da1085e36b436991e91a5910be64e8da1000a05d421781b7029110be362842f082e31a46ba807b01560d8469681f506ed16b628f852309b214243688d751b5a30d420d85ad080e33ac6348073051a02aa03ec13f1b6215941d7880710f220043ea880b000a301c290851f1b0e0e8c8a78d0d28ee18743c78565072a0bac41481030ca2193c118819b0c4a0b3c166850909ce0d440ab884910961f743f687a7264601f493b413f9b6215941d7880710f2202c3c785210a3e04fc6c383a3229e343430e89d51b4251bc64e82eb1052143c3284bf1907e1e8a4eacdb1100e21e4405878f0aca275436285210a3e0e8c8a78d0d28de147464e81b7105127566d885210a3e0e8c8a78d0d0c3a00140ba864b0d0651c209fcdb10aca0ebc4038879100220b400281750c3611a42368105027e2754446864a93ab00143e1c159047a1cfc114d1e70a5104fe6d88565075e2004416861b08da041464e810d01fa0034002846902b2201c43c880b0efa05d4603851f0a462f746ca823d23421a0c325850f02fa05240a58791016e1da463480c3014900163e18d75027e16741148d4b13aa36845f88d8709b211fc4188d5f1b62186c236800d000a0ff440c88969063167441887631036201c1fe8003112d357e6af8c9d0452352c4ea8da117e2361c23f87c31aea136409f85610b3a010444b8801100a2034416887307fa32dc0428d0d19d618bc08a82dd064234b436b82990b9d357e1148d4b13aa36845f88d8708fe1f0c6ba84d9027e167401f8105112e2004405880d105a1e3c1fe8cb70272021468681b7039233aca3e8d2c97e327546d0813f0452352c290851f0746453c686946f193a00fc2468103112e202c3c782e70275275609f87c31aea08a46a5859d13aa147c2128c6900f600ec9b7851d036e357c5f88c9d28de07d46c38d2d08b60a7487883fc9abf147c9b7851d036e08a46a5842518d200ec3e18d7500f604fc290889710161e3c3be80ab053a34b40fa8c9d1abe04e46c380fd08ed4dbe1148d4b084a31a401d87c31aea04fc2b0859d0d8a4dbc37e8db11416225c40288730536173a505c491090a282c64e536f8d8a08a46a5803b0f8635d403d813f0ac216742de89d50e521c846968703053a51ac2e78d8710de21d4406880907fa116c44b4229883a08a46c3936f1b6204fc2de87c31aea1ca4390851f1b421c04240944589b2194e3688bea845351bc32982290a42086c28f8477233e00542a083b507d6064a9b7cd95240b1a6c1f591b6a1ff011c9f049ff87ca0ed209fc13f18d2) (ReplayFast.packedGroup 6 0x1d341c8913923a9056e6a18d9d1b0212141d740c980b23234064841d190e00ec002855b07ba0eac2118ca100f62014439851f02b606dc28e86c5053643aa0adc4231942321c01d80050ab60f741d5880b0efa0a6c05540c980b2032420e8c8681930164646815b07320014355855b0076070c1d58809084632842ce87ab0c32467c648845f00b232340ad80050d5600ec2ad83af10120e643d586a70192070e1f18c0e81931aac01d855b075e20241cc87ab1002203403d83fb10061d742ca8c750d562fdc300860310061d7440087d70b2e199443287f1086e0324065826882b710746438005181e00ec2ad8c7500f60e643558bf700a20f8c0e183ab194a2004401946b0fae20343ab875d192209ac1fe815b021e165c2ca85a30e861f8a0e1c55900a200bc03d83e30756200440187d7101a1d74135826907fa0fe42cb85950cd2032c2f285a30d0e01f6934843680b30264002821b0446118403e8c99191a2fdc0fd8ca5073201ec2ac85a7190e00ec24583af1002202c40187d7101a1dd43be875d0d5601641fe85a10b4631d4607805107c6070c3ab918300de09ac0ad86850d0e11a40be40598d56122c2ac803b075e201c43c88010eb20e645fb85210a3e136426e8c910746453c63e861d0c961a14343885f0b420fc443288410d92128425183dd00b20efa364c5210a46141454d46ab8af631d2325c61d1069179e2f38be88b4f329400285a71929188e3ca85e78a0a2a822d3c5590b4e324430d83eb0c4632242bc85e68c47148429183d10ae6179e40e841f0b3a32822d3c5210a3e467c23b8541093f00549f043a78a4203860c784cc80fb127c230807d01c251bc2898d9d0e521c8428f8d810902136420f87010ca636620dec18f234103862898d6c80fb127c2308005074e51bc36483950ab600ec03e80e11ad235f423f861b075e200442f810d8af632ea070c0050ab60e54a37807b037a30046c7810d09160f8c44e80e11002202c40187d7101a1df43ae83fd038632fc2bd80511a2609a41d485970b2a19a42f281570d0e188a0dec03b08fe4fe440c83ae821b51bc61441098d064db203ec49f08c20e9c364800528de14cc03e8d691b1e01ec2ce85a10b46362c614803b0ab6122c1d788030eba202c3ba88010eb251bc600852307c6042406f861508ae0fa46ab80530782165c03786850d0e4ec499441098916038401d855b075e202c3be81c307c6200c3ae8c01014a06f49e693d30d0a1a1c027916681c30f8c2ad804d01c101f629c849f08c20e9c364803b000a156c23f83af1002202c3ac882d0efa01f45ff8d7d184e0f8c325846d001a0024084810d0b4e179c0e186ab01c303849e946ab905610d20e1c03b0386038c05245a78a3e148c8bf85a71799192e1f18bff0076156c23f83af10061d7440087d70a661aac26d8cbb00a2344c13483a90b2e4f4c2ca86690bca055c34380e101c6459a2d3c3e91aa911a63cc88aa877b11941de875680fb127c23083a70d9200ec002855b08fe0ebc400882d0a7214cc03d84d908d211b400485a7187a200c3ae880b0eea00ec2ad83e3279a165403e806f0e864f222d3c53908c2127c1d386c908fe00ec002855b075e200441684d908da0434234815d01fa0024406807b07f227542d388030eba201c43c880b0efa166c299881f0c961b540c793cd1836307c60b86cd0642004c143481f8ab60ebc4058775031e1a1c341852109a6114c1ed851f2672261c06182410a5a01bc4288bf50ed11b3632586cd028a06dc052871981864942364d46f000a148469d8d531a7e156430d86c90d06063c26987ed0e3220761cc928727f11fb62bd8cb48e332ff42d080050d0a1a1c2d1871910fe1674299803907b6120430d855918461fb4417875d0c1216523f6c5a10b46219442c83db09b201ec23680090a5a01f60e180e300fa0292364cd5328de34fc240861b000a15645fe87ed109233e436485330b4e336c40e88691111207632586c50daa281c68c46c98902136430d855907324fe440e881f10f21d8c3d5864b08d211b42ba85770af21b24366815d24cd2126240861b13aa20b4443883585d2193a3f6cd5328de34fc24084d9000a0f6c3ca87ed1a6e0f8461147eda8de34fc03d85210a460f441e985470096308c01785ad19f20c2c33045ad8732275408785ac874f0e9c6a147958a3e2fa2311c4df09ba459a1d3c72f08c21c8434f849f000a148c2ad803b0fda0ebc400880b10061f5c3ba875d1b3a1e543438cc30af630b40288d1304d2188c2c783a68c4730b401d80050ab602641ed859500de4f4c0ab823902fa10c42f28622874f0e9c06f93d28fdb122c6ce47959b3a00ec2ad87290e42147c24583af100e21e43ca8be90a0614143258bef1542186430e861b0e0a0dac4468d008f2b122c2ad85210a3e0e8c8a7811708fa186432782e91a09127e230849e8c471e542de914a893f127c0178c30893f36a40028099093e10c46c98513831e04fa24fc49f083e351a24fd46f1b0a186c23385591ae201ec1cc851f090a0ebc400885f093e2c2414b91c31765127ea378d8507321484291883507e22f6a233c57b198d118604c800528d6294424f8623073201ec2898d851a8e156c01d843108ce30c41f183ab1002202c401880d0f721d7442483fd08c21fb2424c56b0a66166c12b8595052e)) (q (ReplayFast.packedGroup 6 0x364c2418d8088cf51ac24192051b0104e609c81c308ce51bc65f4467873604e402c8c4508ce108465a44678272119c6098033113a1f8c40587b9288204e40e18059188a010c667828f0532329c65880f903e21742233c1c328de32fc65c846719a612146618cb507ce0e9a233c1c328de32fc02c8c450086119c65a847f084a331a233ccb90ade0ed41f38cc28273304c019855d0a42148c661813908ce32fc24484870906334c2348cb507ce15bc272d3dd07a511a669b8d5b085610442148c451aaa358c14d93fb00f6167436444678a42147c23b919f003a151c8a98cb8827311a4661813908cd11a6082810309ca32fc31c8caa88cf32e41cf8c130066157412c87b10eba1ed443c87b7101214849b8817508d20f6c26986830d36334c233864e88d3031c29083ad0b2e32d434183e709a504e66618c1317f20bcc17682e719a632ac317869b09ca32c48b29163199e331c29b8469027205d45bb45379972304c019855d28824fec1478c45194e022c190828705ba151400e9152827300cc3db878d0ee604e4038806f0466071c0dc804d809e01343d4451387ca115a272c5210a3e03f4082847d197d136e37d85da88cf148428f861b0c3a32fc8a78caa882f00f4a3141278912193a086c1f10291031e2bd8c13018e15ec3558cd3021a01640e18c4505d20bbc6558115153504362bc857b0d56334c66185130fda0f8c01a80c717f215dc297853509220bac1d68801101620b43c787751956520c65f810d020a2f32086c57b0d56334c06382eb1956520c65f8cc30a261fb41f180350a5e12441d68801105a14d4093846d02f215e42bd8cc30a261fb43558cd3018e1244093853717f205dc2bb853507c600d429783ad100220b41758cab290632fc23584a510861e9c41f88030eba15d426d84e309ca119c0868863082e1a1c3ca86030b3114de1f180350a5e0eb44008537009a1d5c05e93d28d5715e42bd8cc3037a1aac34d85130fda0f8c01a8bf90aee14bc29a852128d6133c65f8175090e04141d68801101620b43c78775179b11ac2368139033601c40378233009e01345f884a48a272f3428981c2979b15cc2c580c70af215ec5e68cd30d3615bc32e862f05ce33ea5e6c2f3018d2dde2909466818f15e42bd85731986031c3f68cb90b17148429183e707a1031e2bd8b77018e12442438bef19a5031e5bb803f0af215ec6618bf90aee14bc29a85370ae6162c669869b17ea0eb4400880b105a1e3c5fd91530096304c5fb8cab290632fc082846d08d646b409e8757033605642528179179a031c5f84bfb8af215ec65c4bf7a8da330a5fac57b07c6304a2c5cb77007e14bc2c54b778af6330c29781c328de06f40208cbf19a612142c5cb770a5e14d42c58c4297df51ac65f4bdb90e6171a5e6c52316cd2c1615a8456953744946584a518fae1db24b4c0430295259e0208b76915701442cb87bb04d121a60458284837b1a6c0de484d8eea205a3f1c059084e1f8a425c03300a24cf2424c04127ad20bea308c528b4f15ac32e41c380b231040e184271941070e02c8c411092001402c8c410b4e070c42545a790d2169c652882f000a1aac2ae83990f5620244268c87111301041d5484d80b2108462045a780b2310400285a7038621342b78c868b4f21a4002855d0d56016462085a70a7e15bc643839500820eac400880b0fae217c3dc888918f2510414c8c8318ea09640458287050a0a841908c7d0582099a444c55d220d21a62ce859f191a30d463c484d87b6070c6438835808a0ed22d3c5a700b231040028835109710846434849881e323241ac55d0d560e6c02083ab1002217c30c88030eba460c341865c905f148428f861b0c3a3244a328c7c9057312461a8c589053167442f481f8482432a40ec557275920666bc84d91b151f8ea30841f18a51e6615b85da85230a442e5c1cb0155169ea358c9081934adc8c1405980b2001406485a70b951e562bd8cce8b97157461a80e10b9600e412b87b710120eac2048d4e8ed700840a245cb87b652046b183e11871169e2d38059186a03240708039000a15742e581b719821dec3db93fa8b97016406485a70b3e01e461a80e1007200142ae85cb0d924fea2e5c59f186a038401c855d0a461e542e585cf0bfe1e642048d4704ae1edc3bd880927761dac1d54795807215743ca47998a3e4c7a2d3c059186a032463c8c35000a102c20485a68f2b21dc3dc93fa8b4f339c67780390aba336c3cc87b710120ebc23f946f19c1128615882b881c30a6c1468cee8193103402cc0590192128407085a7000a155c01c879500f616743f186c98a3e1edc3d9877b0d911f8e00285a70f3300e42ab93fa8f2b00e400285a70aae4fec0028c270f6e20242ab841d1a761b361f188908d9321cc05585cf036e29022d3c5a7005e30e22d3c0051052169a342c7b92881169e61c8d79000a1a142d3807b073215743ab825701fa1edc3bd864b008e4fdc6a746858f5e5102325c14d036e02aa2d3c051199d0386250805901920a6c07082971a610386a37803903ea168c20e8d8b1b6a186c0028d4f0aba0a3467780e1090a201c43c8db506ee0db436283210ca20ba468845a383ea147c58245a18af61652250c42300b1056e2d7828681c31c84290872f02b60eac34f83db01c1056e1d5815b08d30f6c8db44618486) (q (ReplayFast.packedGroup 6 0x181611e8604a89b05ac23d4f299e3e3ca41ee8f40987300840d28c388edf0874183475b8ede1d6aa22c4fb09ea06b48ca543d86a64852a18c667094950a63a4852ca82b055c0be53fb8e921492991c3552429483e1078436a087483c9914e33a08638ca9fbc35f15154cee99d806aa7e715e494553e1a1ce05ca302c7490c0a14b2962d2c502f94f7608e822ca7af0d548e153b7836606ac23d53ad806633ac1f08053224d4e169858b1904b14dc6a0587aea6df00cc01c8dcea67b394483183df20ed4ce6393871f263f0dac38352b380824aca98dd3850f654c2e2c09452a5df1fc421b52d39dca4b3e1738f62a41b21643f885250a5a13fc104920ca57b3d041738ffea35b04748d652b7823611ea959c76711114a8601c910527754a1e01c910500054a066f282e71c210b2630e82c89bd70b9c6f55101a89e379c1738e128307060c6f1437586ea13ea0ebd10107f907560ea820503ad49e601e825683070b9c707417f8306081c0bf527784160742933c2f324cd49a63ee8ca2a4cf124454d525f83ee0dda924c745085d490628a8700a29b06cc19d4071a29a01c2915c0511e61477e2bd931d0f7616528ead2151769391e90a8b569c67391c7198e289c6f38dc72983dd1c610dd60d981a906e946fe02f84b107ad46b619182dca33f08f433481570e8a14b442a87930fba2254651817d05d61a228cdc76d00d9460e7918c271e9945be09889baa2cb1cec3228688a2a71a6c2b8514f8e8a44a611e852c93cf00444f350cb8086432a3e2c7c504d120563df88152251452e02993d2a24b0f7c7985123864e0a1a890c23b2425441e1dc84a4a20704c40be50f5a1ce0512822c3e107c64112878d0e100d9433e5608b0f0c8a2c32865c1f1028a430601080b89fe715dc5614f89a63a3baa217c42f0a59293e0988a4e815b1a6c26a40a98cd21a32001c0ad000602a2798c03500da3bfe8a688909b6b46cc2964db1912a21f2302c85710fe18126d6c8090d992b8e6d68357067e2b8a6d6cad706962bca58bc6490c8e2c5a6d0c3011b2b046416d4d9380a24c74528806c9b17091c0fc4d8782b2496a6bcd455075535d63eb82f704cd358ea0883aa980300cc6004c778c4e31da6afc23d254122d62d888b48f2b14043ca429180f20a423c5c4ff0f15356e1789102862f0ba418b4d59807243d26abc73b28ad35562b093b69a97140c98d4caf807a32ba69bc73f25a534b611c92789a231b049774d0d847e49025fdc23717f52fbe1208bee953715a454d47a78a0a1e9a680c03927f5136e2b584da8a6f120c29b45758ab615d267fc383224133ee01d83ae995315848754293852632a267cc365249133be120919a8a0f141c8df48898ad2222265cc295197133ae0199440991f01046474ce18a2e4c2a669c2352501333e28a922a9147145c92f46bf8d7e228a665c39522dd22761ca889c9987147c86041098212332a65fc36f06ee069c19d46cd8ab61b3265dc569091a2a6a65cc0790b3e09e265ac39900f650a43ab4cb183ea0532655d0e70299329e33f92ce994719a417e4ca18a52209c21b4c9d835213e2646c05f07a531e610e821503f511c600e816b08e131d62d8840698d3145c23d4c498b060f52622c7350e5a14840b784bf188701741164c4185da0b847814c39829607ea613c48b09223d1a60bcc1705d20b9c7984c179dfe0bcc7f94c139826402c1798f0698270ba41738f4c980f411c1748fe29803227c0354bffa51e0b72068c52301a208b25fec23b02f92fee282852897ef2fdc5fc8b51025a28725fcc135025e280a5fbc9e114c204c45424bf59c160b8470e4bf188b6141c79c45f38be6154a5f7c0c125d647b25e6c2370e9a4aca5bbc5c30e7a18225acc0c30bc610da54dc04128f1218e045828690871c7c39387008fdb1d3c34f47e38bc62f8a3d3c19b0d551e568e092ab0a4d1b2611b81d08d5708dc0e946878e8a4c5a2ccc61d059915de3a2823d16b24ca22bac3dd23bd14de082941487eb00f4a1e413f8ad616bc26d413985ce0bb467a41099986042402c81c3188a51bc65f8139037a334c2428481196a10ac6634139998604240e18059188a04fca378cbf0aba04e429b8cd307ea186c0ba8575196a0f740208f888aeb334ca378cbf0e521c8428f8415085610b465d8cc7199e1c04a2245378212330c0de81c287eb330c08481c300b2311409f818f141104fe02181bd19a60ba41778cab196204540f890ce821304e41fa813f196a156c1ee8041075a202c3ba853707ea04e409f8cb507ba01042ad83ad10061d7466181750212468229bd3c71825127e26c944d27f104fe6618521027e0fac18784ca88d31a0ca1843f5827211a41fa849f05da04c429b946b091a121c6c08d85164a347a29bd46b007a157469f8c231a32120c4578d470d06458a24fc3f5007a157423481390a4214dc61183e104b2127c6a14537a8d600f42ae8521090e0f746c08c2904b2127e34d87b7099e1dcc89143f588d232d401e8469024a04e406385210a3e148c24891ab0746453c23b919f1a2a03f401086190a960b9c2038d7d187a15741cb805304b21ebc3ac875710be0fd48bf446988d215048cf856f083a14da234c41d08d2127c90285378a6e36a42448d848a6f123c2418d8e893f11a4290851f093e11da234c46928d6364c2478d9c88d3) (ReplayFast.packedGroup 6 0x1f9c3f9831f040a4872ac5d28d252256263f887d2ab0f01449d0d3a104a527de3a489f6a0e7427c1f09072aaff0e7cabf55858e921cfc5e455838a1a14045444d5b8abe356a458c5011161545611c9514a93b19fca4e524d8bd64932238c67708e15606019912a9a03158c68052318d6a48c2670c6bd19c14bd61b592f4a5970f849654cb5805e32d21dec397077945f6a8f917ca2f7547c8bd553baa7650a2abfc5830aa5494e9299112a94708f4a514ea3aafa3a8a73fc29b051e39faabec2992af95536aa68ed4aafb0a6c1478e7caaf7212480955799d420a347d35577950a14145d955758a0a2e72424c569109155ce2448ea8aadb42542438f4ca47348e4ab653fb846a47fa3bcc7490ef24fea8fcc74923f218228ffd1ff2a51508e3a5823b28462212ab8c46115c955be2ae83e100a6449aaa7c29b2a9d55b67e2828d1d9555ae2c1843f0bf955a68ff921caacf370c1ee8dcca0f30f8c1ef9078aa43118457451ffa3fe54829d5c0852755559614b828b1cd9558e74e828d1f4536ee1458dbaaac3122c23f8e428ec31d849298888aabf157485443f5890e0fd2aaec55d0ac615a4831555baab637646ee84851bcd556eaad8491090e390aaadce310912389aaacc831196d194630e8650aaaf186c3285555846e1aaaaa9c0511801554626a84cb02ce1302a9cc3432a71553e1478dbaaa9b0a347e65451a8a2373aaa5c051224d48e61479238a24f00cc8938258aa93110c89f55479f660a2c80c4071912200d40385545851640caaa1d05921421214845554185364892326c61b0c99542631c9508aa7f00f46ec52998b3e0a5403c9299014d4fae01a93eb0d9954f68e189f094ef29dc5408ae5069a2e0aa9dc74916212b668a3928c94ef29dc1ac834315b129de526834114ed54e60cc8ce4aa6f0a6c7504ea39d460a347d45535823611daa99c26f251954c6a148591162154be2c8860aa56f1cb42c1949729d11cce39a8733256d3ce679c84851e411b260cd85050d9148ae2b4922aaa5b1574950552b91e214144b655298e960e42a93c569256547de8fb86069d6f0f7c75b5525847a2042908d21123d5548e2bd928aa5430a3495054ada37a52b48cb55218e961822a8fc39f073a0fb29eec72703564f7419d4b97867e2e5a6dac7451b6a1a1a105c20b063946e6321850b23715476260894eaa37016c135417f80d205faa86c3572a1954662c185fc87870f0c260434b86920d2c547551786ae0d2c5c647df8fa21f7aa8ac23b0462264aa89c6a317115446121852caa1f0f54260550d86962e2aa85c88b0db110be3a28667085d5426090847aaa0f0f34030489f913e01baa82c6d706d1540e75a83e11d9154061ee8c16a9ff00e473153dd8e6a1ccc08c93dca9fb045c0a354fb8cba1c02a7cc12d24ed5326a648c12a9ef2d4c5a08b5523822d42a7ac62f05b529ee53d8b5717160d245454f0985d23c22067c0cf00c109c633382709f07014c0288f82a9e7090c11b823d13c153c682d82e91fc953be818901307c63872a76c5b3051153ae282850d179d53a62c183d0a9cb14f4a724a7f867e0d541ab8a7ea9cf15ec7c1517ba2f6160c1f654e58a7e17f259ec6671679538e2b08f3094f729ec5358343168d29ee1aa833f14f5538604480870459537e02280b8a9bb004400980dca9b7047419182d6a9b301741ea520f8cce0ee490784a4a9af16cc14254d5812208b2a69d1f727f553462a8847aa99f0f8c6e454cd94c2191c54254cb849a093c4a8914d1261532631d868aa98f006c1ea54c59b621a2aa61c5b30505530642087faa93f0564333949ea38f293c105812f238d52fe1278306a97b0d5497842298e7e08a2a5dc7f10ff552e61dc852d104e493200fc01f07a952de08a937aa96b08d41aa838ea8f7142ca3d4ab381822acaa59c5470a9617f2a58c1570cd243ba524ca49148e0d0c55c4a4986aa0cfc52454ad835e0a12934c73f025a143c93b47a3a4d21e8a1bdd4ad060d09c61bd864504e11e8628887a0a95f0fa42604229847a04c42858228a95b087419d54ab8b52176aa54d1b30d1549de118852910aa214c3c9879b24ee05f22f9c5f70be5529e39d86430d115296286812f0a4e528e8f2817aa93b05c4a4e8cd0a9430d8c525549f8262191c877549d8c720c1aa4dc043028d52662808ca0a92f12f425c816f07a952561d1839f0971524e19f8ad8a3cf093c1d186390aa5235646988d50aa5293e11e812f23ce46c24edc6af0342139a387ca4f13da27d409a89da8d1f18b432e468b8d1e1c3c3455491876e3282a47c1a903f5523606e822ca91708dc4c954898a2a13ea054c66901520af42178893040e1f6c65146ab8d56149aa43c36b0e05513625f944d09715216046828497b32f645ea864716c9518e11e815728c52096065815f10491e8636e87a103a14086810903f20363dd498587bb26d9520632489ac8f4b1f9c3d24825877219b4412547b86ae470aa3cc45919a134de11e8d570c861c4c69b54778352145c27d52318a3248c2877d0ef0d1151c61908282a8db1d1429654678042007406e5145a28a149aa31d1e70a4d51866098c1707c24402a2bc15f094551561748e5a949f51545278a46a8ab04b40978ac0a38b471429446aba28a1aaa426c05326ea21340365453902a4c2aa27c73f0a1614a2412c825086d))))) (q (q (q (ReplayFast.packedGroup 6 0x36969688d029b0b14849494d71a51e0b7a6a8c1710cfe0c1a6a6d0e7029605340c391e09a93159ca23420988fe03b62b48cfa81cf039c10480ec906f1d0c3fb87f9112a21fcadb868c81531d24054449b8a52126c41b88529a8f1d040cd850919c934f621387069a4f0fa42224d1780a2156c1f193d299ef14f42a3865e99cf0d8490d4cdda3ee47b266cc281011a5352588c749162256ea663d50919a132669f0822c990b0a2c7444c73a5760292628c11f29a22b22610d5d51fda0b9c7934b378ac2156c2b290a8955b00e412d8c7301452aae12682b0859b39fc7d9828d1d61041e66e8268801700e412987af21b632e4151859f0ac61ecc43987d50fae1ee4950941304661cf4083826b0016015c64c87ac820f14d42bf82cd10ca041c10848fda1f212240ba936126bd0afe15f8b3718a24f5401c88fd190a2aac67b93bf05e62ab2555cc11070a0b9c5558cc7156d23f6628803927aa2cdc15f8c1107060e149688cf71556331c47e8ab705863524610805119ba344a663c2c7057a097447c93a095570e141c38aa9057a2aaa628c2bf0706314469c81bf26fe33dc66c831526ba345a59bcce718a24dfc9f44aad870a0e0c9c48d3d0736304469c803927aa0414ac38c20857f0afc0df8ce7190a0e0c55c82e728110afe59b8c1107060e141c38cc7155a240412e8d2727aa00e49688ab919ee0afc3ab87af279e095a693c383198e314469c8cf71a12345c1708ab89a130e0c9ae4cc78706331c6738d1726ba314259bc383070a2b346738d39037e2cdc67b4ce781320a6c9f6937d1a992cde1c28383159a331c68b8b3706da0ba40f88d5118a24f0c14d8d4c998f0a641458d4d26fa336264cc62122cd31962b193f51a0130c67a19059090e422a602c7452b8920962f588248ef34a5c660447780f21d5a041c5e30ef101fe03f80830842351a041c083186101fe6188c65007201fc290851f193230146d48567198e35c461a8ce700f2095c3d787b7101210246a383952bf20eb43ab848501fa11dc6c24cc7980a36a42b38c6500f60e6464c803900fe095c3d7875729060162602cc05193301446634c0598ca1ca41118c051ae230d467380790106351c2b7946b1b0a0e6c69380fd2906043c6848c98980b31941cc807b1a4e520c6024d099a12011ca3a862f029a0ce41b5865e9a4f00e403f87650f6e33ac0024c0580b23192041c07f0ad257e4959407fabee351c1ca80410ad257ec61895fd1ae201fc632805900f6520c44895ff23f901feafe8d71186257ecafb8d470ad201041ca8c050132109c6d282991122349c400880b0eea57fc07c806f29c605d411c90cb1932520c0bb8757010601fc3d455ff80a20422afecc3519ce0a3c1468da508363192afdd5f71a8e30c4afcc3e3000957de2108c650536107c6d2539d8ace4e74aab55f581f24b02a41c10502063424a418d848f8b01e413cd5f50a6214bc3e28278abeb095c9b887af0a66436c13c52898aba33ac9448cf0a6e34dc412b5139ab7644e4a9448478ce612e241ec847107957ce1c385f90e6d57c66de82e91ba157be3169170abcb06c4af255ed82ce57ae1228192abd3542487b55e78ade0ed400b8552abcb06b401552458366491235cc6b90d7a154aaf1c56709021b541779556abc3011c1da476b80261daa307c60f0e6d577e3a986730d3d455e14c9156abbb167c91255db85e6560231fc63f10bd0b2e30e82e90595576600e9194833b436c040827b033a1d5a956c47f153527de2ce83fc8f47178c28689f6894b131cad74101a8524ab425240ff820203fc08187a2abaf195432b85f28ceb0e1433a8736abab0bcc1748efc9f5b3eb47d883e11bed3a461748e90aba719ec25f52e386524b8aae8d28f05b12f665ec948116ba19145e9535f8ace4d7aa40c6432901573e31a86310e6d573633b87370c6a130285ed0bd063d572e31586290e6d572611f942483a708cc1b280a103a5571e35b833a8f0f08cc3c351f3819647ca908c74d242157163fd88592551570e3cd87f5071157063a59210ab7f19c43378552a56308fc9588d2ca8630564a1855bd8d6a1ac439284c30fda195ca2683c7228156ee3a492a8a84b1d14a128686ab731d3c38055b78e2e182aadac563253156ce32a87ecab6312d402f83d6ab5f19cc25f54978a7a1504a4b944d08f600741ea55ad87a253a4ad5c5850e6d53ee29f854b29f52e465a18b90ab5315b41da55a799861ad49518700a12b11fc2459094ab4b050c0a0838723ae08b40d2926ea9f71acca7d55a3a30a0ac2a62c20103f6069c1b7520f8b22531490755a187420e74218527da4fa0c1aacfc05d07a556768b681faaa5f08fc1c74b9197460cfc5c8520f8e8654ba43ec5e30e861644305887d110620fc907559b912a1e02accd01120560f8c70d50f3807a09648798136ab2f41742419050a41f1fc490753c58ad64f142ed50bba176565c560833f15b5565e1a98341168942ee57490bb16a155b6ab69064803f152400f5595ab262af457283571601564eac98b4d06b62d92ac9c35306c22e8aac8c5e32ad14d2e061934aab1f14f42a285daa99316443a194c91b62182aa1ccab928722b2aac6c5ab0bb5082e3fb87f30fba1f9410582fcaa631d0ca9853018e8e48461219210a43b0d04137874b0bca48741538209041a4c0290ec7cf228e) (ReplayFast.packedGroup 6 0x14fc2a5865e8017002c6cb807d1a4204ec62f937f19c60a3c2b1825f07060db41b781f10d8a324c01e922504ad04ee1c382c319c601e401c800b1b2e0a6c13182c50f6e1dec05180df070601f4690825f0ac61ecc43982b90bfe04ec2e442c5801634046cb42c38016365c14d80390ac6097c131807d1a420e0c1c393b31ad60dbc03d86c52535002e03e8d212786366c2b3807d1a424df4671800b057e0e1c9a985d7085a0ae462f80df2541098e03e8d210706507a12fc383070e167c2ce8ce3276635aa03ec00b057e0864110833d00fa324c131825f038a072462f842b1b21098e0fe842b03f1097e12f838314be29841a0942e84bf097c03e8c9305c650346814261a6aa29fc1a58a7484bf01f46498383070a0e1c6cd82f1007a159c13182590f5e1ed43dc887904be365c3698d5b169624a459f8b231afe4e2c68181030c3a0c54161425f80fa324c6cd82f104c6098412f42638e560cf439187030e0a002c21482be84bf01f4649833d07060864110937718bd01f61c1838525a2340c00582bf04c601f46c88429085610446cb8c5f1ad6158c01c825e80fb002c15f82630ade0e0c1c292d11a060b8419e872b0432088427f807d0cbe0b1431686d71afe13e46cb842d0826317c0ff8d6b03961364534407d80160afc1c1838525a2340c170833d0e561c8c10c82210e0e10b403e81ff285d0b1627f865f16e218b428084f916e5098e1c1838525a2340c170833d0e561c8c6cd82631b221c1436a829196962d6c1a08aca84c7002c15f82911afe045c6cd856707060e149688d030c3a0b8419e872b0e460e1c214937b1b2e1c0c62f86d3169600e46a4826312522cfc59182c70f5e1ee4161ca5d19c50a466cd8383070a4b4468182e1067a002c15f872b0e460a446c884291b2e1c0c369829915950a462b3833d09fe1b54af1870516b6223c5a587b906820952130c00b085a0afa03ec29905160b0c6cb400b8016365c03e93c304c101f6130807d1a0601042b4800b1b2e3484162829105860b8414b825b0f5e1f5486d8079062a09ec63b91690a7235fc6b582cf0c5a13ac07e847a858b0b1403e8d031a42002c6cb82610ad601042b4838718be4bec6718315051631dc6bf82cb8c5a197a162c07d1a0634841708261008215a40058d97074a0e1c36286f90522317c0df92fb04b2338c3da831505161fbc63b83691afe06dc08b90ac8523364403e8d0305c2098402085690e56088414b825b255a32ec3db8d7f19261dec9a8829109f64ed4671426184c2366a161d37d19c50a262458cfa84c301f468182e90016365c1c1838704c20a2462f92fb19c63424a168d208513002c6cb8383058a122c6c8828905863482144c2c5090a35fc08b807d1a060ba4020800b1b2e0e0c1c382971a921edc3bd82cb19c616bc144801300e6192a165c38328550b1603e8d0305d2002c6cb937d19c60a3454d42c383ea3332130c07d1a0615a40058d97074a324c0df8491020622046ac8d911a421bfc9a9407d87060e14a068d9b00fa0bcc9688c9280fb4e2c6bf940d1b36186c1d28d3900820e0c1c2838725a20b6416b8c930a9600841448ce3051a23f2005c383070a002c6cd807d26ae340a03ec26121b61ebc03e8ce30ac2010414782c304b50986130809900fa338c2b083a500820a3c0df82c304b61ed43f782c5036e07c40f98d211b220c54a8242c580fa338c147856100820b0c12d87b310e6098404c83a5037e002c6cd8cdf051e1b14a0d8d21062a1b5c63b91691b2235fc4598d6a8587098404c83a5037e01f4671828f008215841c182e11a4207c41b886c50527577412b426180fa338c2cf8561072a304462f803b052a01e414981b719821ddc3bd90db0f6e350465c826104b50a4e03e8ce318be098c6908079052a00ec2cf8561072a30441c1829321b6350465c8261270e489a130c2c50586217c130875685270e0c437938719bd098e14982e121b61ebc889413b8d8a0dba03ec07d00764dfc62f407d80fa34841c38383276635ac0058d9b0ac204ec9bf8c5f04bf01ec14e859d05c2444c91387af0f6e20343bd83fd0156135c1a8935118ee35fa09dc07d1a420e1c1c193b31ad6324c081937f072a304462f829d00f6071405587770eae0144615407d870e0e0c9d9800b1b3616f41d2937f00fa506c37e843080fb002c6cd838707064ecc9bf807d043208840fd86fd06dd01f66b5800b1b361cac110891909f636449a88d7f09b211fcaac400b8ac20e54608838306f20e1c09d84851afe4e2c681861d05d201040058ce327664dfc6b58c5f0b3a01ec889829b244e1ebc3db86c70d96203442f877b1a8a16042bf857d014e030c03e400b808204ec2488c93091636442428d7f022e4e2c68182e90c3a15841ca8c1106f2167c147825b0f5e1edc3d990db0faa217c3bd88730afa097c2cc82cb02160c64a0b8c5f1982002c2e7425f9822097c65c937b18bd04ee2b0839507060e141c38da919c64ecc6b5859d26fe317c01d8ccb00f620044058807101a1e3c43c83fd1a8a3694649813b05d60bc46818d2105b2152ca38413b905a1674608837904c6340c9c58d7f0c360414235955709c20ef442f864f0276199ca1886cb0afa4ec2131c7d50c3a040c42f875704c616626d2c7b907060e1488982e91b4936a61c18385051e2a6c17982e91926)) (q (ReplayFast.packedGroup 6 0x56ea1ffc00f10420ffa270c03900f64a0a24ac777101a4fe222ec2ef05da3d1222ac5ff0866115a1d1c0390f890e86019856327710e7e2bc80c8873b037c15c43938a061f0a1a8ceff00dd03962c0951a80533ddc82d8f45090e4232012c7250e050066014895f003203944a9401988ba24741a88945019617ac01288e9046e0e4c00c8381073e0e8c0cd85050a4e2144411924d0ed20ee40a8894f08aa13044ab867309290d462258018804b00641a8802912be11741ce802512650e7622e891d019617ac014895f0032115478589570b7a1d24483826f16920a9a012c0250a9a0a1459043938032114c49f40e58a2a369200cc45d0572117448e88c5018200a44af8381073e0e8c3a887a1072613fc28d851511d2254c119819b003211242288945127e35ac428885710b2208c3b48783086e10d40a883b9129e148426086630e4a1cb4312895b0e8a219427080e50142241a072c39d074603941ef8ea8803300a44af8019004a0e4c28d80b88727252c014895f0bae1e8422e891d118a03041c0839f07463694ad089530132112422882410a02251449f839311d2149c0cd86ab10a20cf44118769253a10dc0a883b92a390e4e04c88c50052257c22e891d004a153414289071642317c1378932805f09040744029805223a446c8517124a141c22a8953114e1cfc46282410a52215442887930afa229c39f88c5048214a442b878310a21f948a3845d123a030449284e30abe1b4c01483a107020e4c4ab85e50b8616fc5f7915901d621841c6802f00a2463489a84ea91b3249481c88a7805223a427f85031afd138e49285bd0e7e117448e8f2b0e7e138c46282410a5221543c98851114e15f6462824108ba247439f83a107020e7c1d187a110c211242288d97128a24fc4ad94b9129e33442be892d1a5a2362453c9250a0f255c2e1890689c7252c49285bd0e7e00a447483a108ba24741c0839d073e0e8c649845512ae1794283851712a6114c225893f128a1494906885510a2229c4328839104645cc3318d97240248bc19e895b129e15f426088d902a2087411e87691b16138c0928496a07316f439f845d123a3caead0809919263cac4624c93805202d44744925929600a447490391926254c281873f07421494429888b124940e639f83a109fe252c81c89258db21924492503989fe1cfc7f0c8a710b21492795c0c11e43090497585289a4317948fc43a187420e8c3528d2080531e84014895b0e76365c22e891d07020e841d182370a1e14a4428885910ca4d3469047a188ba24742f285eb12ae11244a2450788ba247406080cb118a0d462258944805308dc39f83a10746252c0149245126606641a886a50f422492014c94b0a1e08dc0db86c500520e7400c839f0746254c28e8507129e3344339857d125a525446c814702ae130c0978f2b1e4224fc1ef94a48a0f143c11b873f0a0e4aac2944fb3899a4e342604f1986be456a22ec2b308b93c2e1ce83a1016a0d2e28d8430858b0d2c1624efb848247e275fd1f10f4d3a462e193449d131d142924e7f85ce401a6ddcdbb1b7d36a67488ed29b4b0e841d194429b37178c4084d97873e0e8c3348667125a33444a746258cea19cc496894f02be18926c8c8570f0649aa6bfcc9312a535e614e926a9ad713fc293445d856a11723d0c1350c921e82684d02b206e11fc80b4867904648ba24ad53112b511764ab8d09128a23141508d6b08ae1d2412085e307260e741d083db1af21a0ca8f84c3099214b48fd92d9129e23644a5885510a2215c2de806300ce20e4411878310fe2d64935860b0776026403d85570b2e0324218886709fe1d5c094845d092935e61ed87490482178c1c9895b1af205d46bf894f0cce14b496c885510a2215c41f88230f062d64935805300f600bc037876d12961d5c0aec15d08ba128a6bfc39f0746059c26284ba9af3256c1ed874904820e741cf83a311b2453c428882316b20fb4267849d19a2514c821892c9ad723144ab8d09128a030c6adc24101d635663c188572b7534262fd8d089a4324cc351924512a534261cf83a101b61112681c21d042a07f2671d08f090e3d1a666d08720aa121484d4ccb999640e41478fa499970a2c14c8fc89977120c23f8dd8992706a49644c5fa4d6493c946470b81b61c2a615c2b505092d2ea39912d023a053a59fc63508e92c8e122930e95370914a4746f39e2e0bcc82044ef8e6e13bc1de46e78de61b9c39b4a7f847a090c5114a698882537252ec2370a0a47124b3c345268924a628782372375246604984068b5716a42d5873691fb5384a4648b386c649a23b3c5690ecd0f1e1e3888fa1ee479c6a848819e8a0ba4781486f9aa2048487b48078a2a053a3eac16b0b911f26316847a8f1f195432b85528ecf01043b383ac8daf3d0c24890a08d973afc2428ecc8d8f0a1414085b7066d192e1ec8545080d172633984bc8b73156c2bd8d788b3305c41ec457f8ad2259a2bec1670ce6131c25e413b833604ea29cc8272b7514ae120946c81930f8c06486cc89d71f246a040a98b2202a2235c43b227d10b68708596882345fc872931c812b02542dc8284877b573c23d43698ade197a1a5c2e905de0bcc77d42c5858a0b9c1768fe0858b3c641708f0a858740ec248901484c71434230425f8686487a09dc2370a0a14ac95584e680fb) (q (ReplayFast.packedGroup 6 0x343446343f58cb20734102850b126d081632c831d040a470c4984205840a0c740ce88cf049a09bc7d283f508463ea21fac24d063a233c0ce826f049e3e540db81cd0aa2009cabe85c503e63bc408182e7085631a47cd83f51f41081632c831d039a06744678023049a005c22788e511c609bc352921d11e2081448b957c840b1a943a08967040a49c2227c659063a07340ce88cf0f3224c41378199089d1e6618e91c2889f4cac3f587e90fca1e7c3e888a103a62ff44618955089e4a344a04659849e093419981a71076073432c86df8a1e1e6232cc24f049a0ccc0d386590132218436f81cd066a1a8441d831d11520adc4b748a9848649c232cc65910c30674127824d0666069c18e85430046153c00b80b90ee23a8a3ccc50311dd1b7e127824d066606540d3895310760c740e6819d119e0e04011801712a224ac47285090dbe230c05c8bef014222a473882f91d191b7e127824d0666069c47281cd10762544284895312560cd4350831d033a1964213894d063a07340ce824d0dbe3ea42e182b712a91b7e467831d039a06741c0824f054a0adc4aa873d0b861b7c7ef8aab1141196618e819d0a86153c12687991d450c760e6819d049e09341ad83651eee13ac47241cd833a093c126895d039a0d041ac893b09d623ca0e6c19d119e15441278543049a249c0e6893b04de3e5415e82e9125e3eac1858658839b249c18e88d1033a257412785430a9e093419981a7032a23cc11a83890ff61e7c4308f95056e0b9c2ed81cd01323a8a430c95d119e093c1268333034e23cc11a83890fe61fec4a9892f032a0cd4350831d11a20e0445c830f12e61d1c33488610bca0adc4b848b992ba23cc11a8927119e0e04013801711b605140ab812d04220a8c76e431d919e0674126895d063a24ec1a0826f117224bc185824f1f2a15442a18659124e0ba47d548b9919e0674126895d063a24ec1a0826f049e23847ca431d92ba08fc46780c101be06741c0824f0046093400b833312a6069c0ca892f017223cc1ac80a11ce23a3417c8c7b071109c63a0952f19a622ea0cec903122a25b413888dd19a61fcc3f287fb0f3e08d447b819d11fe20ec48792f1121509c648a896d12061d0463b88ff07161fcc3f288f7033b1a943a088b9049e067447d8d5106160c24486891304e2234a0cec8cf049e093415e8f951eba3f7418e8e0304e609746758033033a1eba63bc24f049a13aa4b6c903049e09344b6835d0666069c46e4aab85f621824b6cce51205256633388608c4f189c9c08c7692a7093c126833506661c943b7494d9ea20a3c7b948f5919e0934137834f1ea1238615e8926919f23d415988ce91af235c47088ff06be238a470c3470692237246bc8f7123e0d3447044a582ce1292467c8d70486484c46788f511ae246c121833d155623044a988bc9237090c89c48d7919e23d448d88c31282240c46b85e304821d24126942923f6215c2de87832472026493548d791ea246c15a8457119e230c4a0890311ae25b44ac8241098650a44a3894d10aa05643c9817d026224824b6c5e304821d24126914f25b247ec42b83ef0b7a170c3c1895d24d60264050923911ca0d2e1f5834a91af235c187895911ea235c481891b128224844b684c51e560fb41db853916b13cae1268421083e48e24b6c241129a36d43238946919f23d415a88cf11ea0ad412789551e5620ec555896d067a470ca95850325ea25c2795c95504823cac909503986320be417d91669a8f351c29448cb8a16232a814c3772b8e0db25bac5c316e93a4628688ca9a8f142c4a3437392aa1d344b889391222150c2a785db049a0dcc4788ea30a1e3a42476cd4711de14044764d478a0a14344b54ce5868a23fa4b7c96f11e225c46a3896c92df1d2c81488f312de066c67250298b8623746a3890e9f973f2c46e834311fd3f2e1a0835911c53e5e11f952889a335442684f77920625741a789309e5724444aa834112712aae127824d06660cd410f872715553c2e00b854307693bfe2f193fa9df308fcac8491b81b617ec555483d907a470247acef911ea484c48d4ef98486246a777c6150571245e15b80b891eb23d448d8353122d3a4604c95389b4b40ec1748fda9b2f1cf42e186da97fb1cf4748483b83662ff221bc3b9104620ec21b8717220d364619b83330d2f16dc43446918d221a5c39b4d8b86d607f26bfc57b0aba165a6b5c72d0e3e1a7a696c6710b0d324e01f810522be0eb25fec24f049a1b0419d4bef846a08cc4614a2d8e9628b25bccb791c2a0f8480b4b7987be0f747104625a846189252ec749266d257e3a592b092b73084a808c128033484400c48d98cda23624abc2852471254e1a09212929f553ca28494b8e4e1c124a2c3e31f6922a606088a903a524fe14283389267191cae44351806a0d42496ccd1099524963348688923b40542429028920f1c9438248e9847252c2102c20521791d6e3ad806e91b3116ca2b48c590a21492232cead1d82121476943bb877611948bb48a7817603a2432c24328491f1e8f288ac8f8b3bbc1748ef88f873e5c1748fca8f430d5c97b476982b22ff2365c35b23851aaea858852859f189c16746258e96182a2bec19b14b9157e11187368a0f01042b485068a9b1b2c755450796f22752167c10f062a0b3c3e3916889d7069c19944e39b22) (ReplayFast.packedGroup 6 0x9c19e88d1242a240a468c027067a233c1378c5f251a02848a3930911c9232e013833d119e235446488c325ee470c3fd87f125220fbc46b88cb11a1235e01388cf06d648c446088bd25fe233246ac8d511ae009c46dc33d2429235e013833d119e25044ae836b1262240c137958b251a0fbc3e792310fce4c1c4a848d5804e0cf490a8241004e0cf4467894111aa24c441d890312a24cbc6a5885110ae451c3c1928d052a49aa46ac73f0482351c4678851228e4a3413789029153145c0d488a891a7017c62148c781424d2245cc79903f522de0d38d8a9153091c8c748a181b200aa442c359238502ce12091b8815f091410e81f9015e02cc2f44861848246a225cc4b9194e19dc16d43bfa7a20efa236c10508d9213635a8702907b2c6c5a68b4f167220945a94815808e4d923fac81501c91fa62c195aa8f1f20f446c401980321e3a3e8c01918a11ef600c95e68d73006435c47a9803257923ccc01915911e1e00c95bc8ee30064adf47658032569236fc0192bad17ce00c85f2819b006406646db803249ba2fac0190be917b600c85ec8d5b00648aa42038032080a354c0192281196600c90e88c13006486245e98032430a2ebc019218d00ae00c802a8aa700642a945c78da217322e2c03b18e60eb22b2c6490a161b722afc28f053639b22a4c505179914ee7ac828d1cf10b1e16389368a0f08842af444f869e2ff2215c47f0a0d0ffe06b806087eb1d34a88438d8d6a52221c0c0391a910a262b2828886e719bcad9431d8e9a561218cc08b25c50c5e00c82a1119e475a17cc237238909ce3a291c684e30f84426425f86fe4b9a12ec7452391067611a94bc821715842e34027849a233c12f810b04de097401386151f4e3a8c04c80f908a21124210801f1f363e741ee88c718be2582085c02704be09740ce810b119e0e04127851b0bae09cc94e81a1062e22f4060824104e2026418c89090bd649ac3d4877f02a2451c3f28307071a44d417c88fa8633112401342718216067401387510bae44ec011854f04e211242034271804e042c2eb845104e10c5e15b802784be09740ce8205004e0c5c18c890311f64bdc3f987e5267e06a448792d711ed0c66126825d119e097c1378f51040a037c0ce80b51d46112c229841f003e3e6c6fa8f9d0ad201448924317833a146c08542c7919e25ac4a392ff1215009e102819d016a06740858027002e146c10083090295097e46782a104be0ae4085861504be093412791bd11fe097475180991182233c498874d1a19097e127824d021646f447f824f049a042c8de82c712721d2446785e5033a02d412e957d0c1222143fe825e858f067405a825d049e093408591bd0bae3a8c47f4271833a042c28d8543002e0ed4218425d84ba09c419f834111ed09ce0858751033a175c89d890e84e30974481834712410976127824d021646f4498891f06a623fa0cfc2e11db506760cf827111ba08dc127824d021646f447f8199033a09cc12e8903119e4bdc3f9914723e60b1a12ec0df049e093408591bd11fe233c1c082a505460c5c47d825d12061d3497b90390ff608440ab8e031fba15746004317919e0a8c1278d51121a233c1c085510a86153c2a4890325ee1fec108815906122352139c27111ba08dc127824d021646f447f8199033a233c1398023002e02e410285ff062e0c6474685d718ca3f7a18cc8cf054a22f4060838106320c7447d90390e9a240a18ec8cf0702093c6a8890d12061d3497b830b0fe6256448943178bfe005c01180b9021639c42eb8c651ee509c60ce824f049a042c8de88cf0046005c13788e3033e0a341478271017223047518e7101820a9430a89390e921e1a138c2b7049e093408591bd11c6093c126810b237a24c4467824f049a042c8de923f1271097e97b8930833f093c126810b237a235a0cec19f033a233c13882b712062374488825f0fe6451c94682c788962422138c24f049a042c8de88cf1206237445e8fcb0332030497b92190fe5081646781cd85420ae20cfc19d049e093408591bd11fd0676127824d021646f4467819f12623f2c0ce92f70fe6451c946844b1269067e0e6819f01f2093415b88cf2afa08144aa85e50e92112c4a08b4925190816126834d2afa08dc0cc92f70fe61f9418f87150896233c97b87f3228e4a3415b956912c907360cf824f049a042c8de88d7049a233c15b88f11ea2179445b88e51bea4bdc90e80510fe61ab435481cd228e031415341cd849a093c7ca8f511f4e37d42bd855d00661eac29d87650f7a0b1c972419f849e093408591bd119e008c00b80b92afa06740cf88bb039a23c446b810b049a175c75141cd8bca1d245a49158833f09341a68e7d0142230a0cec017004602e4127824d021646f446782a11f963bbc751410b919e093c011824d002e06740e6831d0cb208141fa8373017255f436f842b089e135c3a0827104de23d435287f30fea3e5473e91470fca222c01c928d26560c7c36d88b711d60834085819f062e1004153825d1f3e17a41ff437387ea081432c81cd033a233c227826f056e0dca227c50f11c510ae28788e486e70fd432c831d039a06742a1854f049a176c7d485c306e50fd62a1854f0ee2093418e88cf033a0fd41378205039a0a847518fa9013202d436782b908a21124210801f1f4e3e6c7ce83dd127a)))) (q (q (ReplayFast.packedGroup 6 0x5d42b786531a321dd4243880b113919463288d3505da04e468a8ca5022a020403f937b00b231c2328c2ef0ca1194e0198d8c8ca304e467a82f319060454040807f00b24dec627421b88b251aca37821a8c4f0454658425f80420a1a09cc2e10576097c09c825f024a0aec040807f11ba2c94471458f890e360212fc2bb04be163c0e14623802249922c7c2e9010201fc2d181f52586367212fc25f190606f4691449f810201fc8b1865d0c5e33d2233c80d105a127a20ac28f19bd097e12f8d3505c23452209c3150c4d097e17482ef19e9088e56285031595086e28f852111ba51944708c908417159c174865081c3156c01f83ae81030204105869b2342097c10d863b01c2147c184957704461d1c492889b057b1ff48f542238436038428f8a730a0a2e02040c2bd04be082c0848005018e088c10d863b0b1e350c6018c2d072a22742ad8051006a0ea4400880327a61f5c3ae82391a264c742ca81570cd203043a190ef0d1203fc44c88930eae08448a3808122b10af63418005018e088c6a180c91859097e10d80e10c45088e111825f03861024210820b28d636046b6878b18c1097e12f80470446082c2b7946b01c2147c291814d00420af4187865d0a96101c47542bd81c2082c12f821b0a3e2a7411b830f0a3e14845f0863b1b6a2fa212fc0e10291088e902820a8437082c111821b090601640e181bd08423182111c21b08fe120c1058c87037a350a10dc20b28d6086c69f848d192206f46c0421b841651ac10d84210ed1086e233820b8e421ca427f821b04161c0210dc0e10446086c55142238a02147c286850b1549082e10582bd044651bc12f848f0385097e652848d04bd0af6240847f04bf107c6a942239b1e122c20f8d3e8417038410d820b1545086e070851f0a1e5172105c4ff0e521c84382833d01c2147c90a957681c313fc39487210436088c28f80e103f6082c209870d04be082c3298d7d05e620ba105c25f105e13fc111821b01c207eca35820b090612346b484151a7d082e27f8223043603840fd842709fe088c10d80e103f60af4a35882f016a0264105852311e61e943f98785081e20623c2c0990f4a148c1478bb9067a0dac5c389bb174a1abc0d08785063d1c365b6850317ca2dc212fc25f09fe088c10d80e103f602d415e833d0a3e14043869215137d1c3628082bd067a147c291870d242a2ea2386c4ff0446086c07081fb01320af419e80c30e1a14044178483091e148428f8b5502622eec510825d061e2f0a12fc4ff0446086c07081fb016a026415e87a511e620bc27f8223043603840fd80b501320af429184df0fe6097a3c2c7eb0f0a49aa12fc5210a462ec45d28b5113760bcc17382410186097c6da8b7d06162eda3f9c33d0e9a1fcc5b3921713511fce19e82e725ee1fec3f987850fca44d447a926b13a60dac4da48f597be0dac5c948f389fe088c10d80e103f602d404c82bd067a147c29185030e7e2f744e680c326922eca418c0c30bc6492a417c0e103851e9619e851f0a462f744e680c30e1a2eca329c0e109fe088c10d840f03f5104e27f8223043603840fd81c3091e12342108d5281c30af4105946f03e2049427f87290e42147c02c87a5105e0384418856f0ada1c04638865318d9038620980e0906343fc630482f89fe20ba3d2d46f024a016462e848118c206f4638441380b21e9427f8059105e104c62c476980b23172105c20b0a3e140457688db0579082e28f8b090a062c3c15e833d09fe086c111852316062ba43a6820b03f6026405a92171341082e15e833d15d20dac56d81250a422c1c560874d0d5e090c1058ad325ee1fdc3c98769061227d215ec51f057a20c4478c8ef161e140c58448ef8a16140458a4831844613fc10d81ff03fa02dc15e883111de142c280851f16e60d4c5e248ef844613fc10d81ff03fa02dc15e883111de140c5b88353177123be28f8beb06c22db2418d46f0a3e347c210840f084e346468d8d3108fe13644188beb196e1b4467a8d35022a1f040a5830d0cb520ae4e6850b13ad0af627f821b044607fc39487211a79082e33682bd04160e3a070c82b11de30d407048ef85362062415cc6d18ba0a3c26c882a8f4b136462e437d86fa032c3d2926c91d735b426c8d80905f086c11181fb105e049402c48e582b24cda471c2e71a0923861798d8e91bb237465282e918f9237617982e71a29235eab28f51051a39c2309c73f24b9183e309860e91ab0bcc78448d185e639a2466ced9051a3f42465c5d50bb21dc2464c1eb0ba112e625c816b0975231e05091508e1b1d349a442058e1a0812461c6b52481230667580330f5e1edc3d887d70ee622f63ae87e79a260bdc3f348bbabba3402430cd5106211c36224870c907708cc05092368c171d2430547f9818221823f3c59726c601ba3e7c15702b21fd2386c7cf0e1a232c013833d0fce485447247e78482009c19e88cf0fce20ec050927f0f06215c3fc92e125ee257449886b729951f9e013833d0a0a1f9c8e1890283a71e6c0e9483b91fe20ec48747e78482009c19e88cf01423afc93f47cf8e1a232c45d88c1107623342828027067a470c461470d918e232c013833d119e22ec46488bd046e0664137928d0fa61f3c42c87e724da1c347488528918f233c06088cb004e0cf446888eb128224243a688c691a3) (q (ReplayFast.packedGroup 6 0x307e7338db707c6397a60dc48709223b12607c58f1817046c8ca4c039cbe39ac2428e6098031bdc0e14bff83de092a5fec24503f52fbe248848f20a92fae3f483d497d32fa47918de307be3cb25f4cbe907c60f746ed4be99bb20f8478d4b7ba8c62dea33cc67d0cf2154a5f2c2a1119e0e1c13e83270bd206f25f0c6b9179b1ea427d42df8a960b7a5ddd4a322512e4e35b8aaa8daf1b5c82c4b818d261a640e14b498922123c82f4b23984244041f18c12962b16bc2a94173804205ca1cfd12f182e30841cf910092cf127c0f381db12cd2c3e26d866096130c9c1b64b07864e02440ad4adb864e06f2569c2a1119e0e1c37a85d50bb2163c2a94ac98dd21bd40e14aad8e5e0c44555c6950d3a070a4aecea112ba3a5a551c24503f129ce15f8c1d07c634aa520d02f091a3c424fac3e31bf5275e99e89b5a08a38bc1ee8e34928b3eb44da89451bf126d61ee83df1bf925e60508a8092c32de44b0900e92e73b24a678eaa90db21b42ca49718b0e1aa205cc08b1b220a02044c089017125be245903e92db1d3c38141ed843e085c0fe41e183da07840de452f806a0144297496baaea2a02297c06d1e621db4297940a92cf05cc0de49658af63daa4b0d01f07c6385a2bfc49105e615fa4aec3e31b7d25663b8841492ab1bb42c544b189620f4a4a9c2f31d492546028857b27dd25363cc81bc928f0454015494181ea03bc0de42cb8ade0b2a49ec93d128225e409a8974928304bc0988990927b260c4d4812d132924ee2ae85631da924e68ba93ba926f091c0d381fa926b1aa438049318bae130227cc7a909f124be35c84f492574e5c12949278e5613ea20bc567082d2496368939c924300e488280392809247e14d859d18c9075e2ce81d691a3234476c491785e640d248ac4db05b5244e17782e11ff513ce27985069223244475c828d1f6d2446147829b1d01141e2da840689e313c4283490f86620a1a486c6b909f5242e910847c801b01ec00649098532240e14b8eca91ff070c380941a9103220417982e7200523f62878503152523ee0d5802a8fa306a43e848f78682485247ac38502ca06f2479c24708d123ae190912c91c70c5c15848e18ab20ba489348dd87c615fa469c69b0a7a1972457c0210295224e29081d9037920be69982e919e5206640c882f1e7a122c78e482f88fe120479348199e723d223fdc09103791e2e0de87990f151fce2b593bd00fa18a4315860f0bb509562b182548007000c46947e980061fa2307c0030c1d1a4600186908f4b000cae8478b800643d23c2c00311f916ae00185aa89df000c27743bd80060ef23b4c00316451b9e00186e68ecb000c64c473780063532397c003271d1ca60018cd88e1b000c6b846ad800657ca33ac0032a6919ae00195cc8cb3000c5ff465180061d922d1c00329c1163e00195ce8b17000cae54575800656b2291c0030ce914860018caa8a3f000c67f44e58006500226dc003251d127e001930488d3000c987411b8006046a231c00321b1105600186ac8753000c89943a7800643b2116c0030cb1086e00190e68387000c39b41bd800608b20cec23506aa570c0ce40ed8006234c1ea40c7812a4882040c62f239501fe231866b094500f60e28297155900368898039270500162c0885e800703b4001821b0009000e0768033037a00f400180050386031c0c791a107520e9a001c469037a03b40018081084601fa001c08100fe000c20e8c528007020403f8003083a353a001c033007a1484889829b0f6e1e343bd8415036e000c055800d026e05d403484cf0d060014063928a882b020403f841d010201fc28f8a41007a444c3d988730ac610549148cdb0b3a30d469d4139a3862aea076c08100fe04e424f8469181600f426d925501d9127e234849e89b712442438c3d28d630a2234c081084a01fa1d4c3db0d064a2a10dc3e3075106f610d8c2d006600f4040807f037a15a42128423075631849298d98875300f442441bd810206f403f421b985a020403f800507c606f620e8d428273107461140598a8e197201ec1bd010201fc02c803d021307d4961403d807a0bcc0e1403d82120edc02c821b09b614843978ca5007a00142ae81392aa213343418175115e163a09cc13907d6016209cc4db027200140848ca5043646ac2ba880b0eea200c3ae8c3d02120f7406384db194a00f402c8521279a11a49e3410980b2086c26d85a3021200140e1858f018e0bcc2728139235622741f183a91002200c0ba87d70eba344c9e682f726c1139629085230b160f9c29e84e48b47136c64482f31ac9163e26d8c3d05e6303a09cc4db1aa60bcc64340598272020403f8d050b1e325408a937b00b231822c7c4db05e6367226dc1bd010201fc59280050e1a136c6a183e31859136e0de808100fe2c946a185a3037a020403f8b2528d6163c328808100fe06f459285a3000a0424394855d018e00f437e83ad10061d746bf85950d0617fca0c84da8e53350c6308d990e430a6ca93470d837a020403f8b250dfa04e42b7865f0c5e3412328c08100fe147c0de86fd03ee14722d1c1bd010201fc2d181c2837b04e4040807f037a307c60d82ed181e04549bd849f80b2302a0dec6510212001409c808100fe127c02c81c3037a3414a5b8c60893f194410d81390a420bb468f8d230d3646dc267849f07b6) (ReplayFast.packedGroup 6 0x3cfa520ca41202545de241904ca2eb0a5c76a5169a4222bba8b3cec9053642728afd5372079456e757829b20c5422e2a5908a952f0d5c1aa8a9697232e8c2818b9c968711845cd490996862e445b2490392060a6c484515585ce3d928a8cf4305ce40028a6c0392a4525c64218970a297130cad74c85aafa3212830c47910310ca6194836e9fcf41841748fe6a2834bf491d513f86020c8c0de5139a1520a6c76b504985de0b847f642cf9fca413482482cf1f5d44d61129331229144ce37686e118ed085610e8214a24b07bc0f181bca2471cc4391869ea22707ac0ef81bc99cb1cb46724cc7998e133a81cc2dd29661962630c1192071317e10d814a9033317c40c848f18c1441e2b585ab0dc2176a882d2111699440e37186b50a0e10c287fc6e50cbd3fce2788ff2a1f348848964e7da9ea18bc69dc11d023239f416c4c27a306309c69d4a2994522d740968a90a1eb52cc2c550ef8a0e31d429150ed88c22d422dac5b10b6a2aaa49cc59f127143a66bf855d287d439e37290c2a1cb1b8c86150e1882a2b2401350dd86ca0d645ad4e918b6e16cc5c0460d8c1a3a42613d183184e123485250d98e9e1c1263bc38518ed071676381c51e7d431e28c8200a18b48444f850c38e4a1c6c34f50bd88fe4232856c55d250d429e3b0901299eb1d3c67a509788c226ea848c5e52a49422e2a085da9e0f1d8482a4d3ba0ca123c82e4c9399260bb41708f0699273f741738f14842b08540fc4a5f80664e9201ec2ed0079121e2438c928acb1cfc2b2437f847a440a11dc23b06fd0e8e14683a28ca309143284a4994be292252bcd3b14ad41c62c290dc94bf0d4c52f4cdf844e337a057c027015d3e9631b8fa487ff1d148d8416382c60ffa270c39909c10dfe2f291fe81ff0dfc07f43c7878e329a632c29b18c941b628c95a6a0bf0914ace505385d23e3a827d05520b6123c78f4f5f9dbe0b9c7af4d15856e081468a50458e8a1cfc5e54c618906318482950438c724edc8965039823a06f2819c027019911c616b847105b1407e6208f1105ce3f627fdcffb1c3d40462eb84bca01f425c83693ad1c8934562f68d1498bf424462f904f10310d765318b4d06ba2d927fdd037251240727f9c11b07791aae39f86ab0a513dde5728f771e113fae1f0924c98b331640e14f2b94ae3caa7e8cae32871295e52b94a115e52b464f98aff15a2467c55e4fcb949a2c049238ae49f6f1d443834fad97d20bb44b04fa9a4222b9267ac77119ea1b840e14fa5864a0b627cec9ad1fe627b2479c37711e60dba1c8d4c107213dde526835515793dae3a28647295246c256cc26d15b13d6639387069e7b2b540be4a5786ae0d5452b4f39892212248084f2da42a2aea795cabb1596491c5234f1d82622ba2589d33508f21b0252acaf114aa2c340ce8b129e37484455d4f09a42a2b921d4c5450a961a041d44eefaaa63b8a49bc93706dd249e11089269d7f0a346fa4eb7852e0a2c7424eb5ab0655da537cd3b14c20d6c5374a3ba6fa28ea1a6c34d14c13a9e23c802894bf0d041ac8a5e9d3f3e941468e9e91bf237c0df4ea3870a182401581bd023a0c1a741d563052e0a2c7414a3b989a0a3466b4393976228745dc8393176528d651a850314753a4633595d30aa519ee33d858688e711cc0a74e81851a3eba73ec383037937fe01380190e0537ee14c828f1f4d37e6019933a91fb23f4a758a96954b14045524ddb80be059c1ec4d9d851e0a647a84d819b0237fa6ccc29b1d91364602085b89b1f0a3c14d8e869b1b0a3c14c8df4990b3a8c14b8c849b171ca404888fa9213242474e4d858a7a47726c0c28b1c4535f6aa28fc49ae33d641458f729adb16dc1414d6980a601447b54d658b6e070a481c903206535268e18b4c9a7b1d4c34f87311a910cc669e838309620cc455544b1800612c40de4d498ea61a7caef8d489aa7406471183e32079353e6368945052a275a6a6cc6d13ae0a744b04d498e4a15d26a3c29b1b91350e724909d2ade41c2193ccab1a7a0e0c3f48d3d064e03b269fc9d7053631b2130c26106b20d941a68b8e9a7b0a0c1408545298d34ee1a9835f06c22a3a69ac4d3110134c6137831a9a47011cad44d1f8122448a68dc32105b2152c4314d198966070a68ac5bb0aa5343604882869a0b46b40de468d8e861a324adcc17184244044ad914a99ff210c20a4c5d8706070c1d48c5c99cb1c946724adb95b61ca267ac7710d3d32ae2db8caa99cb16ec33c4cdf82322452360c6c12299336e0ed81bc99b305c40de4cd38bb2175433c454f8a9e150c2ed4173803605ca65bc4af09a532c62b48c2099570ca41414ca58b1e465264cc191031e07ea64acba3169a19145d04c9180060f5a644c58b0cba14f43404c87848e07ea641c725064a0c1a600c6eb180131f6a22847498f715748794c778cf2070a639c4c52bd931b6636956707c63ada638ce4920b20f8c84e4c6d9d4e3abc1f08dc0897344bc25c4b499692429a630c48d1031317e40c84912121317635d855298b3361433d855298a73fac1738f2498a312447664b89a68a4b7c5c440b3848202cc3898d5694a329440374c4faa063722621c3e11d6930f625a81bc978b14042858bc4905720ac280850313a530d611e897e85ab0b5419d86c108e930b61c387e9229130a6a298f2e98473d2c79283e31bc9))) (q (ReplayFast.packedGroup 6 0xac211fca8d047e2a9a81dcf1305e640ea48bc9171e214cae0a3912ca63736dc1798dd09cff39fc7a449d3953e143c4e9478f96822d5459c878f16a54c3e79f909b0912421a975d46903524baa839d0731c9513462688310a583123c9605015a7524052984c303064a070a983cf0d05e6406a3d4c38305ad13f63d484fc963b046c58e4a6d8b0a29b2938cfe505c2404a8cbcf2305ce3fa28acc71d24e216143ff50f99a5a4382233c82d08ce4d9c7ea500385e62fa259ec6691679381e1ee8e068227044c10047cda69e1f348ac4fd9811a3d1602e80dc80e701cc05544859c96121471f476f8622331c77c46798cf20b4c3b7919680c301840154f038e2a47e2175c2eb206a3d14171900285e3334487c8cc685d73c0c17882eb1fb13c0e78182e51e214ad63a286889a33163c68c528f82924ad213ac31504e9044e0a5811303fd2f569478bd4a33f467c5ab53058dda4bfe87a865ca5ef197440c52f196a22e1c1a48a84996332c44ad4b7b96f62862975d19928d2151c48652e7895211e2972d21516a14b7e90a850d0a162a3a964c18f28fd4b062458f0c9df321842674be7a822344a4e6cbdd139a2ecc77c8be6a14f48545cd4323843a0c8c1834db1915e052c3048115060d181e2c886071b621a327eec38304c1252e7ee902a91431b549ce40d581aa228212dc71f1295082e647856704b64d6c10549078e3a241a167d0a70ec20b3a95dc88f060e05b48be43cb879619ea959c18503794ac6001865083d307a40ee81bca55b132c18684cca557354475e90f6a5370bb41778f26872326b45048b6f16d62d44a8a8743072250c2457c013115d47fe6a88ebd19a134668d184ed1a32423a4e7c9bb27f6273a11fc23f23fd025e04b85d6a52f01441d1529380f2037c01e4ee390963b8a945c57b26e141e69088b509fe741e461ed28b205d2c7658e872d0966329258ec5ab2ad632947f98c3c8477281458e8b6104762d3284acfd305d2406a60fc63726192a7e54f8a85132a3be454c4bed8952483259fc6b5167d2f7e2b485670aba41924e9cbb917da2f7c77c89d2839307240e58c1ea11f163c8cc4fdda0463f742159016a0a3387c80a83e3206d413684a9050999b41346665051a0a21204832496f92de405a82ed0a520ba1214847491d923a40ea713d5611c4e120471850fda1fa327285ecb710a062db2826d0bd0916413285ed0bd20b52dce280850b16e54a3e2818bcea51740d42459012a513059c25e871d24e118d6a2d9509066a0ccc31a93b685870b0c7895287847a366a941c1a909ed49fe35b87a4a4e31c943968c5882c3198416d816103253af675e9508a4df08048c3888ca39b0f8ca934ebda8b644b26d2d1cd1b49244e170891305de11fc7f64e999d320bbc75e526da4da49c4937526d85da49b2938c2e72a4e3f4a937d5271e1949b617095271df949a689782c4a39b0bbc17090069a7734ec83cc2ef05c2400a69dd03505d23f6247ecd3b05b50d765ec865b06ba23f428e903aa09b120482650478fd2154a71bd56d239a3cec2428f22921f38dc83c904707c24192386c091121d097e2db832f04be1c3227ec6b909f9306e28d81fa9807300c60d95731d654996557924d15cd25ae90a896aa32301442bd9190a4bb0a6c4eb48c78482231a92ad0c90a55494e22080eca49f00fc01a8dd6a237000c0de80ed01aa00aa3fdc003037a023401540618bd201822e6c08d0ff509562e6911b04a92f6e5ed87b2a1830054860524ba90a2b6a923c0b7016217a20c3c187247f168c9605237822a1962085c48b0da2042a277c4ab09dd48be2668beb098148a600e80dd18c1489e4eb828f128909861308fd0a327055c30941f983fa10940fc43c5878a0f2c266497992f226da559c0690482464c89449658af22592361d21115e519c619786c281d7458455980ea8cdf19c43374d8d9e1a032478a4d819b1a3602912c095086103660b780d88447307461d86d3186d04e67e88223027131466ef84911c950d8e6288e628217042c44b40d981b2541a1aec36306b935969bf8d6510c5487e908899aa43b1adc1b6521b856a025290cc58718b9485e1a7835b17094426120823712e9042e884810aa427087c0305191a32216524facfc313ea3eba906c58f08e9481681a9013090a409a88ec5632239480698d82568d8716dc36151fd98c20b6a8fdc16718b2183439695ef2afd47de023852099131b9464481c2a3eb0f8c39047c3851a1f0a337c7250cde34528f8c59f18c9118e126804301164dfc2f4846287930f2403051e78e9215f28f2c5fb0e16036cad15055909241528f0d2f91d05477698e8dad9b5a1efa8ebc29b1d55471e2fd91c6a3970f8c82c4fa3856e279c22483d49afb35f414c828f1f4547261478fae9a3b427468e8e489887310c6e451c781b60ac28e2c44907a147060e187e90d011dae22580fb01d9051e910950881eb526c3b581130222250496040ef828e03bc07a821aa2874c948a18b58a3730a5491d51b796b2030c8fa51ab811646a615694d6a3430d4c8e14d9786c22ddc38a8d96a33f179440847a781421e9a8c7cc6105b92a9616d912f0fa923ee19a833704fa23ea54bc50d0a162a921b1ca9717460d8c5404ff9820604147fc518da31a3c7a7ccc2e71fa51f163e282e705e63e628c6c2e71fc9460e78f8f3708fe) (q (ReplayFast.packedGroup 6 0x1fa46ed8475225e2b4c2ee84fd20be09140ed92b089fb0cf41b68a9f2442273c4e685052a4202846d44475867a081494483d91226417c12281db00050e4e2de861505e20fb41db82c30846051c184844706ea241c1c99171225e34ea1c9c6150586108c12d85bd05e20fb41db8147088e0dd415c83930a8e376c1ec9149265e006c0ad8769221a11721c9c5bd0c2a0bc41f683b7028e0c24223847506eb26b43a2876e828f0b0c30a81470dea1ba415c83110cfa0cf417884230b7a08142ea85d9088e334c44793a5257611e466642f18c2a0ae4161842326d616f410283e909fa0cf437a86e907260bc42628191031e058c213840d0092484c5e6891306ea2062489ca9f242a08dc9c4439387d20ae49b58997238e036c1908b070e5e3be21bad20d269219d2161c61507b6422c2138447081a108c161830b061e0e4c1f690c3076e0dd448993b71999244e84585bd08eb274c94b43758b7a11d4666912f21861a0c84585bd250e2994339869f12260dd452f9054922755ec7418915215e1d0683c820088eb2dc45a887410edd0e4e30a82c305720a84187830b0d06108c2068447084e422c2de83db07d2130c532839312260cf41b7922108ea20643308a6f178a3f9a537c88910061d74537904d08fe35fc9b68f8094df41746bf936d1f09244e934866123323694824848b122640821c9c5bd0726274e19e93b88727422c4e9812502920e4c8cc9282872748441c949d38402274a532d28707222124532836f2442297c23a905d08ca45347bd4a65a50e0e44532814923324a0c52f8a6e94cb4a1c1c88201186a4744532439196e22d441ad92e4858718542118447084e563c8458bdf26d6081416183ed05720e4484a83091bb64a5c1b78377034e417c12292b0a52f34ec330845ca12b18541618423081a111c845814706224ed41b78ccd244254246a8847487230f6c1c881751933212494b476f96de26a48a18b668723108c2068447211616f41ed8147276a0cf41b78ccd072248848d142c38c2a108c206842707d20b0c1b78377034e488464c876ea093412484a52979c52212c7bc4faf9c523ebc75592971ef14ee690a89bb04824e229dbd12f1fe60dd48d18880a4d349a440c53b58b7a051c9d8c33d27490e461c893a5a74a295e1218a56a74b48549c44d8d8d06256437385731b4a389c82689130192425261ac377122a2fdc78a8dd71dba15ec6c6473b8e261cea537c465052e247252bc2411869245652b8a6e8f531ea448a50478b56411a9d0c46115754e7623089a6a72f076c0a2499f8182032c4cf538f810e03729a2d21113751ab62c791c08cfb19f43565323a42a2ba2909c04918f207ec90988b8a5830c0c8985271aa4e3eba706ce4f05d2383285ece4b05d2382a84bcecd05d23a3a5e2d21517893eae00c87710d593bfe264865a8e771cec36c46b98386161c35c4dffa06215ec7b64db1a09a41725c7c423081a13da5b9cb73038e2e3a5f0cb731e252e3e1738e8c96e70b9c7ed48c18aba2302571d52724e1297e5b990bc90631cf441844138516104a08fc479023d13ce2b38a5e801b0a6c0064473971e2b8a0d6c1ad08e50f2e2fb83ca8127024c2794947849e251a58ac24d16290eee1cd83ba877f0e5c1df48bb8ac622ea449c0431125104e170841285ab1d3c6ff411f823e0b5227ec42709f92a5e54b945e89fb107c161c42305720e1c0a384c502ea0f6c2de8205088e0fa42068163031e0644184820100922f7c27e8eff131e3b8c23c82c30bb2241c12d85870d522f8447d8675069a1e3c15592c11f550b0e4c78a6f25be0b0a4c7ca6716a20d6497244fd8b7a0814162912f1032274c2ec890704b6161c27e898f1b6250f4abb4db1a12e09046d8498f931e4c8c57449d38b7a295c4e9903aa5d7177c2f0885e9f573eac752490b9216056a937d1a904bd41e6457815a9b6348449c44cd9a4421ad4202815a828f109c20f840d088e108c0a343919092413a0a3c2f107da0edc10282b90622051c12581490722116466c82c51aa24d144d64391829200a487b845d0721051e1888201115e36c479592ab1aa2051c0ad4f2ba5d615048cc4db18402049418885bd199a43dc9ad874520f234ec1818db1002245f42a3926f045e3caca1e9389974a366c5da4fab851a3eaa167ce83059d025e10e8225012d3b4e12d94aa9d8355bc70f4e659cca3b4c2448ec0925700e44955387a4222aba86ec0a11d4929d61af8a49068e29d2795d21113e223945754a6f9e5643745375383a38e0ae29c0d1a903850bc61888423081a0fa426782f11aa12e3e1a9834706c22e3a884c2331b3529965358a652212366a86ed0dd1e554dde9fb8aee85e30bc42674a53822a198460f82d6931f292c529891b131d4d9e754939d1d654d7e2d794ad24e94d769088ace932f479415c44b7896e06f211fc23f132d097e12f81c2a6b748445db5355a65e0ae277fcabb158e291c77f8abea69f2b0455d8263148d3b8e771955aa21308f4884518985b60b6408e9188869b29245a0834d157533661c28ebd08f2410c1558cd8a6930abc15c478fa1da48443c75345a422280c2bb8b529d6f223433081650ed13a7e75b8e9ea50f27b45639287157d467e908919f16354cf612089a6a6770fa46634e418482522a713ce271c81245e63082d688bb117448b532fa292) (ReplayFast.packedGroup 6 0x2c5c565400d81f2003246ac8d5201a0b9c7a7411b82362952760d01d1d8240da751c0cf1d453b8e1478fc69d3f20841fd4ddb9bb63b8c9724e7f8ade57826c5cfdd058a297c6924cbb8bfa4382605c94f059a15a40384a47869a2b0452391cf15752f3690a8b9e972748545d14ad38e02487438448edaaba23b2535c94f059a0f8c25c4a55981652cc65240598a7a0162476cc8f15a51dbe35a94448ddf0ddc1b6832b0e0111c632d82b70ad6112c98241c981220cb4a25918e835715bc979400d85660c3c18480f314aa06ac0e484ff031e09240ba80df0896114c211840b09965574006912f08e239f41c1872f1d163214a908eef2ab5003622584ff0312063c15b800d0cb61bbc535876f14ee29bc53d8a7d069a23b49c3476faaba09240ba82b701be1dbc39482bf14e62e4a535c383295a43d4a1a476f990a46f49a780a91eed00362658027031e01240c48249056e037c1628737135a44144c786bd190a164471b800d095229bc06783830edd07260d582b301e62954187830903911dbe0c48d8b0e5d07260c78249056e112c22981c90cb629ac2b585d5260a4bcc32e94ad279e4df43168bcd14ee29bc3b79386979b28ec5398f7694d7196c36284cb031e42ac06f955d086202546428f77270e2b4c254876f139f18bc8c4476fa69e05d415b80df237a1dbc53d8a7d11db1794a64476fa6464144acc847f1976554c7af41c98996063c0e482c524d211c43b783830e5e3a2c9088ae92aee3a7a0e4c4cb0e6e26b4882898f1032309c254859112c21af40e48a6a8357063c0c48249056603cc52a830f061205d415b80df06ee0db45e683830e5e536c0d584ff22c61bfc22987c30e6e26b488289cf0d791f0e5ef8b231bb506ae1b680f307061cbc0d981ab0612536c0d7824903120acc5e68a55061e0ddc1b686b707060cf40c7804903120adc225845309961f0c37d86f50bb2175473f88ed00563164ab580ce9cff05d415b80df1cfe26b488292e50d7a16446134e7f97be223c6ed47c388621f0c957840694ab0c3c1848a55083a0fac2658189031e092415b844b0812107c7bd87091cfe1d5423883831a9f31846a74f7b8ade196c1da865d253a00442a3862d2a1d39fe15b80df0e120b1448a89ad220a4b94006859125be1af252ac18904920db45e683830e5e536c0d9841d06da0e0c1bb833d07d6063c15b844b083e1f0c4b5c6f121ea4a7a3e1c2b712d63dec3e1934f14aa191c73f47c389721f0c4d691050b221af27bdd2112b0525ae9ad92e523aa4c8c60987c30b2225aa751d4bf1d452cde59b90669d170cb448b4e1185c20bbc7094a4d9c1a29341aa8ae49c1b0d4c1af8a80815348545778acf15e202a456b488f911e3f9c1f18e0c9beb2d345af8abd0a92298a6edcc2100e244026c7d35f1035353e8fe94b30f51345e4a2828d18d9336e56b83491495326653788d72af230d41468dbb1a2e3a5a61acdf51a2e3e6a5f2d2a113e9082e174820a979b0db41c18ada978b38cc94b9104972701c460e4b718562471ca744ae398da2fa401b89399a9e2514636893913ad2b4e4eb8c6d2532251253ac221043e29d254fc7250e36441a53acc6129e929be53a834c94cb3ddc9ae938724222b9c4128aea945b12e44a783e112210b7e19082df28e1274e25c859124222d5a468c28d051e23424e7c5910971273670882e91ca9265e839891305d2382c1f08fee8d7b11845ab44139f8240bc7fe9099210e167c20944f5a66a461414386bd09e9244e1748ffe911f42941749004907b3ff4174909a8f871f0c6d44837a4724844525857d15d91fce2c888368edf344496d4737958e291c55e8abb155226b42f28591046a28b225ccd8f2a9911d672982f31bc50e7e440921110790036811903d001a3a821c9cc5d246d0e461478e8a86e70aac5f242f18e7e14b2167c9bf0a062712161c28f1f3508fe65384b8845b0e4456041478c2a08149b581470ad61fcc37686e1045a1a6c3498655208e0fb2116c1470c2a4dac3f986ed0df615ac1ed82050cba4bcc2a3854b0c5218b44aa8427088e103411682ad047e0b3c7418ae2847f051c2b5865d0c2a4dac3f986fb088e151c102854b0dda18a41168955055a45ac2ee840d084e18b497986f90b7a0f6c1f48ef90322063c909823f06e649b474f8a75234e0a347ca8f9f1f4210ac7cd423fa176244a0a3c23f084618540a382b905861d3c9b582f107da35ac8618ccd0fd22b4c86c42f1847e108c0a3830f06161a0c161861526d616f41f484c30d2a176420690f90bba096c9a482f106e60dd40f387370022259a1bacc27073e20621b9d21116ae4cf440842f1a586092c1b68819244219d211fc4230c2a051c15c82c30e9e4dac11f83ed1ad6430c3f683730fd219cc8a482b10bb22c5211fc2b9061e4dac1f48695047e17ec5c98996847f16f42ec90f92762096a0a3c2c30c2a4dac2de83db08460ae415082f107da051c0ba8309088e109c1ba8ccd225e0e4c7f986f50dd21fa46ed8ad30bba4d24156823f20be091466d423f82ea0e4c7f98bdf06da0c4c19d821322da148401690971f5e0eac40090db08ea13f403883510142014411f86471f1d13f6725848b1c8911d68c0927087272f7c64c43758c2a4dac16182f1028e0c24211840d084e111c2ec85d507da0edc15c85bd040a0dd41c986f50dd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x485453f8b7f1756288c597837d17151bbe10e84b90aba253c23486b70dde2fac20e804b14d63cc4166496b8e9e0c9c461833d076e48444b588d191a21f124b5c749169e4b945018b1b16aa178c065823d29310b7e479844b06ee0dbc0d38c79191a12c420e816b096a48e401482df110208b249fc139064603ec07c82b301e6256c225893f15b627ec646495b801a0c421bec15706f924fe4ad923882730cf4159800d056e04e41858f1b26ba43140ab916914ba04c49914139867a25ac09c432381f603e415980f3064624fc185845314ca240c53282b701be1a742258d4f058a441469f841d04021c2448a8b6725be263a532cf1b08ba0b1415b869d0896353a49fc32301f603e4079800d062224fc64289fb08a629224e9c30113a52926269890293f735440b889d3839206f249fcf1b08a60034306c4d508b90c8e07c80fb056603cc00682b70c1a0c2c4e9893f1492113419189fa9493209418081bd15b646b491c949d09a524fe15b8a49089a24fc191c24f06020c0c16981bd15b61bdc191923906da0fac909493f801a037c77c893e9493003406f9105145a2b6c0b884d3127d274e19e813908a6274a4fdc00d1df222024e9c33d12d73c6c9c385e5122323b478493230c8e483a412cd511a690b4e1808c6120720b4c6824625801a0adc4d68aa915762af456389ed0b221794312460d867a03e485580fb056603cc00680df06221a0c412842d0c1a32ac56d896b043a244427f8453083a34fc6a44971801a11845018b1b047a3482488c1fb2b720dda216ca2d122212e4216894e904b114c00683110d0642ac06f8f1b12d6093ca6d88fd0a8e1504319882509fe55c420e890fa006243a412ccff104925ae60b910118265184216c57900a601b42ae842c92b7003426a493f9a8624fc360cd990536310a063c0c70d8124fe6a18563053639dcaa58dc891db48445784837922212e4138894e904b321c1bb47d18ce61fb23e1c4cf181e00a23b5c34906aa2b5a1a6ca4914de336c1a64671955632da26dc4db0ce2070a39bc00d056e2aac188875518ed19d603d80791f7518c62bc85811f15141e38091af12e111c62bd826a8827230c2838700858f12cc2c286310d0109264218d2d19fd04e600682b713f64484577411ba1e2165a00fccc90015003600f800b031e003400f822102362a8c04c8421037d046e00680b5003e089c0068221190e08ac28d88f2819b076c95940afa44a48e200fc0f908a60034124801f0286050405795e11a4639fc20e85550a7e15042a180cd1d6e04e40c28769037a076c0d281a90e12468c14384131a76297a057c01f023603cc09c800d028605041248185015e1da40de947303b606a49a8845304920acc187872908e23214aae8f1b1f52104c56e94ee82cb468ca5983bc8237003400f80f304920acc09c830908a6037c0c28769037a2f7c968872903b6046c69d91048273063c00f40af83ea40cc0f4401f861e0034124801f268648d482f844b1152146c20e8675001a09240c98165015e0adc82f86f7246a05d406f9163056600a46a787c30459033e477932281531c7c3938702803f0624006824905660c2400f8aa3262a06a40d382d70e52080428d84230cb632141628138803f092418482b30312114c00682b7067a03cc3b488f315b6245c00f844b083e25ac05489ad220a274c79640a98f8a23440548fa8803f092422980f3061200340c48769122e23cc89281bd067a0acc0ba82b701be012422584cb019e007c25484af11720f3c16384710de21b94218954903850b1e40c87c325c9033e024800d0352092490980cf0fa2150c2a892f7058d183619089168a43343415840178ac65504680400d802e0034005439f922e198431b854b127d0d763f483d68123354499883d8802f03e400683090492114c22582b3002e107c04880f323ee4d0c3b5409188a6005c20f82490566112c187800d06120adc079837723ee25ac9a18a65247251f41cf401784920acc2258453061e0034184801701e61834238842306ba4be493a80130122344429088330cea00a4532845d131d0d76013824905660034184835d02c244bc2a5854125123a0c532435d85660c3c00682b701be1cdc5b58d11237a0d72306c00d01be183412482b3061e0034184882522da024488682850a8a14fc2a583d50cba2f12412c8330ed7240c532460daaba32147bb811b97ca25ca00bc37706da1adc19e844b08a60c3c006830904920adc06f80f30ed611c4211840d0baa1bd42ec8bdf2442353c00b8833037a323433a81851049005e10e916d024a44342908beb002e183408d8e33199a256a3b5c453089603cc1bb833d061e0c24124817501be55743b58adb012a2c24a3e8167030a10c41c68c8d14ca19d48b18d3f1bb51dae229844b01e60db4189830f001a0c24124817501be20dc0b0912f29b6151c3199171037a1dac532818515c6302a41bc37706da0adc81486c1106e458c378843125fe14fc48c4837801a40a48b6910d024a0db436083770d6e0cf40ba80df11da1ce441b48ed8d8a1c045f584ff11da302cab847379a761cda1aec91529de0d725b5ca6f187a326237bc6f70ea92d9e5f08ec08d1b46cc346411b8442087c08d495b97a22a448f38bce904b20644ad8b5d16d62cec58f882516cd1a2e2c8868a962f0d545604a55a902) (ReplayFast.packedGroup 6 0x71610081c5126127ce897933525b525c638492e32b71259e41192088c271cfc4b3861292d7215c107920692cf083c92849539912196a21bc0c322c210dc3bf493fa4aa00ba498d2111495244660291ea91fb3ffc17090308f8f08f43e3817c9173055c52e489f87c636c23e1d1e112051bfe339912f0faa1fb484582da8deb0b5c16c802128951ba697193808d8f167c13d46b19cb20a3c734449189224ea2356c673126119ee38f8f58828b010c00680b5028918c6a7292fe8c4b4324073460d891a4ea22f4c1c306061e922e2c033113d11f612685e9050e0a1418b876885bf1854306937d0b8a1ba437a86fb0dfe16bc126833d05be2b2463b847d11962064312870b088e29b48ac84cb00364c8c0ad836b1102263a312c5af049a4be4a42801b22b2111223ec5c5160e1bfc90186f50dd216bc9be824d05be2b2463b847d11961ab4010870b25f118362fd844b057111f62c78c5908f91716224881a8b07146c10044fd8c2a4daa216c4a90cf5104e31894e720dd0e7e9ff8e2a864701a48624271a09e309c9f584fc84774c74714420ba9de0a5c4b941658916082a0a5cdbb052e3afa09cd185086103be26a94af099d02be7b991dd2031008e01185bd015e0c2c09c8423083e052c013823b0baa18342ec825b0b06436448386b10d6e0acc077895321f225ac82493691b1a4ffa077c14b015e008c211830b0476160c15b841f0272096c159935f120e1d3c2ec85d5004e03bc22985bd0f8606dc12390b312a6059487c8b1d1b1908ee0a5802308460adc09c80ef0b7a003411d8915048e461c1598473127d08ee09c80af06160adc011908b0cc2563c0a5841f084603bc22584530b7a003415987c3036e091c99f90b50dde06a40b28c3d2782468c34a950f099905965ef80df0646244411d90b1209201e42e2414b8272008c15b841f081a108c05780ef0896114c2de830b0d06049400680df067a0e7c2ea86e90bb21bd415988b9048e076c918918b25a20a0c079821b037a054430293c1029605944b38beb005a12743398d171976429c11d85731b62389c13880c9180d0e7e09c8023056e107c2068423015e03bc22584530b7a0c2c092800d2b1e0ddc1b7824703b6488415980ed01e623cc0a888af25f2254c3028d17287a2e445bd40cf8c4a55c2011c0231172092406743759c4a406c1f1903e8493146c38440cf804623f445c8247056602bc1858139001a03cc06784ff03ba07a44578151073e1b1c64283331e363f441ba40cf804623f445c8247056602bc1858139267e461c37781a925a2321478d8fd1019e3692011c139117207d421691af015e1d3c34f81db0896091c47e800d08a603cc24f84b1260615c421882490046104a49cd5e1086110b6057836f062604e445c81f511fa091c159844b06161a0c092800d08a603cc24f846902a222bc9e0814b12ce00b40238431012a10b41ea84b50a8a4cd48f7442d801a0adc06f8939085a27cc52e8afc8c4b2c042818afa8477003415b823a8c0b003415b90c514ba45a2077c00d008602d407740af9172091c31282b311fa02bc2de800d08a6108c8c386ef09aa3a0c4b886051e1125c64a9896b0c0a524c572496b801a0adc1a98347164e28548488b8a8c0b003415b88ed22d243149c385910bca18124a9c00d056e24fe1be919e92230c8c950895c8c4b003409c80af0292091c22581db001a0c4406f845301e6107c0de8bdf02e20c042698c8d1c664414a7890bd1f063cc2057c8fd02720acc0068149048e0c4415b845301e6135410d814b008e02bc481862522d24e1c69d85e50602274c75e891103d211a466690ba815f00340a482470436052c02384d508960c4419e91e903b602bc0de86251e1205c41808c8d132d23f605a8139001a03d245cc1390f8700340a447378b6e0a12377d0b5230e1ca235ec9531cb9071635e932103891af67888e9d038e40ba35dcea7214d18ce38b92488c1b009c3f690c3119625b22c1c74f04b649fc86c454f8e9e02a493f896c86eb003415b953d2a420cc68b4813114b90c8e7a88c351f4d0b7e37a86e90baa316216ac5832a910b4e77190a28273003415b81390b7a0b4c16a830b056603e42298423040253cc26a845d233d0b5616a8139001a0adc07982b301f60c4447e85470a961504319908b089632ea16ac2d3058a04e42de800d056e0acc07c82d509fe0804a79919e85ab0adc4b886bc85a704e42de800d056e0cf421182b301f203cc07d84530896107c198830b06460b5437a86e918f20b4c1838d510e5a135416f43318272107c225845301f603cc07c82b3056e108c00680df06221a0c19186f50dd2353c198837506fb08f41218a0286632f7c8808b2318420cc4798804b17d50dd62de919e86630dd4658432380920adc2a788f306ee484c02f88b885bf15d43e18e33214d0b5600682b729e60db489f8d5109a622048cf413981e60acc07c80fb064604e416a82df08a6321448182b708960cc42d9951885bf0b7c1f4890285bf3214006831113f6292216ac139064603ec15980f305be0c2c01382b71e360b1448b88fd0a8e152c2a086bb2ad60b5439b845c85bf0b7c1f4845d1e350b7e006860d1e3504e6229832301f603e415980f3027224fc18582df08961d3c19e800d056e037c1938d4f247212c40ca86ef06da25ac28d95b90d42)) (q (ReplayFast.packedGroup 6 0x224e00f8892961f501c58745a98df616a2070c48d01c129be1cd93ca83af158c0eb49ed843e29ba443c01f110d1e5600f89ec849b09343ca4463801a118a5b5c737247928d63968a3494eb084c53a45af8b5e476209fc2b7027d2d9e12194f3001a390233cd38d245d15462a8867889df13bc6524b438dc2440a45dc28f11752c9e28a8cd8963b007c91f40f5803e03d247dc02711f52c6e2b5913296030d1c91d4019803256e257fc5cd05092bf64b593109357011c86649a59cca269403684831d892696240848f1cc125562408ddc827f4df409f8022920316bc9be924a91d3366c5a745a9a6fa255431782ad26bd04fe159813f0ad6206c2d492f31b1d16a6126856b0e9e16bc3708fab1b1e0a14010830b29e916162d485fc897712f425d858507a9234e2a388d286470c8c90f48bf8a162e6a382c2412549180e4d5924313491426179906487fb014401a85610d9a0f8c2bd88010b723cc41a880c90fae180c11c94b11a250e76a08889084d70a6c9ff406d9bce01b47a641d780f634040eb859d05360efc284801680db3bb41ce826b1cd601b42108f2684d70e7401994410f5e20342ae88bf1e9e09ac8fa8f2684d7102479a859d00f60efc00b83fd083a14247a4406d8af6014401994410f5e1f5c13587b10eba1edc3b9855d07c64f3403685a10e0a1d0c47448bf873a00cca2087b710121b3420f8f26873b3bb445f8e6b05363d3c30a841f1e4e0f8c8ee922b05420e7245fceed0aba00cc028857b08423c9c1f185950d99203e029880f26e922f68358e3f07c2422238ec21f042e07ea381c18f01591bfe8e3959f16e11a463938c9d18e9175e01580030bae31142a145959002202c40187d70eea22f2239c1f30e11106638e87250e5a1a42111c00d26d5007e9fe937f056e17fc00f872b0e460264a03939f0016063c865870308e61bfc21082bf008210641118ce90e9636ac57f8afc84471574608857b0f661ec4439875d0b2a0f8c61b8c1504463604a0146ff98220e0c6998d2b19e634bc66b8c1d275e00cc2ae857b0c3a167c14780510f5e4dc437f885f054624144809295117d2bfe6d786d31b552bf614586fe905f167c37f4473870611cc417474ba7ca36aa1b3c73d0e960d9a571d0b71a252b7601f941c95af45b45514acba5fa4b5a148c47305220d3e3628fd1069e0d6c5a04ab9801a08149234ab7a38626ea554c1a714a60cca53fcba516ea2ee2537c21d04422b6a25bc4b7038529b6082880e837706ec9624a6594ca0a6c14c8e7094cb3dcc14b8e78949700e4874400f935a003c561417382e6173251ac71d06061ea2093c61b024d27b60f98187830e03d2499c04728fd24462bd855d006601442cb886b05721dcc88c47e78ad65634a558b81278906363f3818d13da4034499856312221ecc43987af101a102420e8ff7200e01ec87583bf0a1227da4f6c41f0fcf3fb43f3900a9223244480547e7946a1f9a488c91112663fb44f68a3587c6384a4f6c91112663fb43f3ce13008215741d588030eba202c3ba88010fae3d9c2bd80510fcd24ce2108e950536107c80649118aba50ec5058fed031b108474a4187831a061a03bc841042201dc25148f981ea0b120c3c00d030d223e0f592532225221e86581f10316061491f482b9c96209682d83e3213d205e8968d5090272adc55e8acb1332464c4f6469183861a4495782028ff70fa426a47958bea53b23c4d4a9229d009638e80248edb2d0499e8b550f2a2d4a3b1d29b260d1c1602885c48dff158c90045b395ee2be44ce8ae512662bfa2b6c6b7263d12264d3916f12fd11b64d68bb70262289220ac5450a7e4abc49a43f79ea60a3c7be43f38bea0ae21f8c287050215142d9838708290efe01c939914150eee34d92f2801f27b411e87450d0623e424e866702b215b4563914f1f3a04046da8d87085e4cdc42885790ab2122430d83e100a600c40828823108a10d43b68789110e01b487d95570a1e0eec8bf83bf102e204c0078763032e11b41fb922c877711642f192d9269a0fbc55c9245158a0fcc1f883ba886b041401885790eb220b4975885f22fe11b41f89327086915b615b899912222aea1ebcf7505d23d720b6c56b0ada0f5c0b685d906ee108c48a8c3d0dfe051c213891506ee0c3ca778bd915ee271c86e8a908dff15b41eb814702da109c2b586ff0bb20ddc48a928f29de2bdc5ae89c71522028435e46ff82da052235dce830389150e25f84bb0e3a1c9427d83bc896b4654666416d82da0f5e006856b004615ac1c29123062109c6391872b0e0905b630a856d028e10342ec8423084e15ac2a0853f0a7a05b422b82b926d64e0c06d870b07ae09c491181a909f64a0c8968725218656c488b4271896a33348d1854304e112d625a85432782468c3ff90f70cc2223c4158a3500d242f22a1c201140e220225aca5f21d905b630a82b926d615b40a3840d0bb2108c213856b0a86150429f853d2b2a115c9c180db0bf61c2c0b683d70622430c45184b50cc21bfc35d44b58ada15ac29e87fb06de2c1c25a81e71496220413844b588d2324425a8ccd14951fee2b595950ada30f452543d7848a417c066931282db0c2c184875514ca35441eb9105104a004400e816d1a764e5c0f387fa94cb0c0c0e184db065e44b49414a4b97aa2d0a524c241217d148610f81a70a41) (q (ReplayFast.packedGroup 6 0x1dec2ae803307060e1c03a8d071896071c66083bf19aa4ecc67e407599d61ebc416801f00ea102400f856f00f220d463183b5002a1cac1108c5709f61f2462d848313a901d608182e719d61edc3c6855d003e01e42b783b5002a00cc60880510e56088427082271ade13ec0e387c9027a120c6b3406b8066007c03c8e7f07060e1c64d8d0b18ce0b9c08182530f5e1edc3c6877b02ca367c0e38cc1026e32d467493b31ae5002e138800b057e36cc17d8c6f00d6007c0eb841d1b4d01ae00f84091af5002e1518271001630cc01982bf1b561d2c03a806b04ad01d61c1838705360a3c6338cc519d101ae15187b310e6007c2e786d1083a367a005c271003e0e0c1c382fb0016302403a8c0d082e1edc3d9877b10e601ac01c801f26fa3054214828d018b33040e38c2e80eb00e4a038c19274e1ecc4398079003e0e0c1c395a900d7107461b8c2f03ae229461293b31829002e17d82a304e201e400f803300160c541f080e300d601d417495a9018a327c204841d01fd031600f9407083a10246878c4b1a0e075c67e4075982215ec12c87af0f6a1ec443c875d0b26031415f807500f2007c3958221076a150420e840909f603fc0c791a30236359c0eb8d8281ff08ac61f40c580f2007c1cd861b0c9a193c42f84810b7e56a420e8da280eb01e400f8c9f1ac23624af0854126d101ae1f0800b00663044028857b054601e400f82f32bb61ebc3db87b50f621f5c3b9877b10f21d7498e81270b2603fc035817502ee05e4ad4811b00ea35849c88d8880eb17941bc829b014e42b403a8197018a08443e9411b80f231549c88c5a80eb0a6c03a40ff81be046a071c2fb062a00cc6088051054616441a78223024a0bccaed8df90f5e1ecc3eb88731a264c74060838504f6038c1798c110af6007c0df840926e6315c31e882881c700cc092827b05e6304402882a301c60a6c07f84e1003e107411385c71add0e161798367a6022d5a111c2fb0d06002c019838506ce088c188436780f2435c00f8c3f04f6102420e822a869f1a0c1c2817506210c560198c1100a20a8c18a8259224e1ec406f875d0236168204dc09b0ead0c560198c1100a215ec1c282f305d20bbc18a8683062205d4006806f26d61dd42ff886c862b3044028857b118200cc03c8383070e2b8c2cb891110d617fc3b9895123be01bc11c815702fa1e443c987db0fca1fdc17e83890e2634c45c142fb8842007a15fc0792b52007a151c55d274509ee00f8c110c2a31ac61b8c9f1b66014420b87af081235dc1cc807b0eae040c0828d0f2716362213cc01f008a004c1c1838705360a3c1408c4684eb0c8c7d44271870a1cd439180150f5209c40db801f008e107c00f872b0e6a1c8c398841d081223fc38089271b1509c600f8047008a0864110841f083a07ec00f872b0e6a1c8c398841d08121c0447f8927152e09c2115cc9703ae322a113c409003d06fe081810518964e2c62d4165883a007a03cc01f07d6002a01ec6692569007e0b2801f00f200f415f8c0d037e30dc14d93ff24ce002c2468c3b164a30ba0dfc22704320e1c48093c3182a30ec146926682cb007c04c8079007a0afc113838304320e1ca038c19037e30dc480836d26a64f0c60a81f50d8a30ec1468165185d06fe03c801f007a0afc3908d0107b6002c3db81090e06202461782891875007e03c81bf003e30220ddc4a90995046e2ff936a8147156c95c4079857e00d46088385279e01e469c88df037e007c6338c6f18960f8c174884b26c6548a03cd3cf18220afc01e838500f2028c06f800d26c2046a051c2bf279e00f403c936b182200d42ff85b880f301e406f80a280f301e4051d36b09fa17fc6d5874b18c901e6608872304320e1c91592a107b60f7c6748d5d08960c9a01ec34f0b7a4df413a8c1100a20afc01a93cf072a1cd4115837904f61a1417d8d2b19d201e4505861504f21ebc3db82a308ee1dec25080df007a554c051823102a606ea17dc34f0b7a09ec3428275057e30441f182a58af60144460427b869e09d46088051057e34e446f81bf003e319c6378c4b07c6238430a93f084eb0d3c9be8c330b7a0afc608838306f20e140208c1d182a0a2ca2087af0f6a436c3f786d3003e501c6048c1900f20b8418a8275159a09ec152861505f6169456f836716d11b4e60e834f26fa30549e781bf181a4a4c27e468581322f9208dc051006a156c2bd83e302350d3e1a7868501320a6c5f24685837e007c626829918d50d3e608834f0af60afc1ca86851a72237c0df80412882007c3d787b318de31346258c6b10e61b4c30e8ca9103a4f8a342c2bf0d0a34bc53987208d0b0afc1a7868517de0f8c61b4befaa4e0afa342c34f057e0e0c1c386850b36167c141872107c63052342c2bf00760d3c5f7868510ed2fbe15f834f0ab60e0c2e786c505210d3e15f8d2b1b561d2c2b080410532095c3d9887322ae36bc695838311be5034685801705c20d3a46fc8df003e06fa5f2c297147634ba138c38304e209846924be18c5a4da25eac4a927b101d69dd80a700ea0a9a5e8c29905163bda161c2c32a8d2f3e0e38e4c90530e6441445b987c616e25e2cf392059123e987848f090642325c8d04f17de123484d4005872e0012161c29905852dee1858fa5155516ae2a986a90b561c1a5bac5192a112dc63ea90f705b5) (ReplayFast.packedGroup 6 0x1d3c15c884f0bea25040f643f189da0264185830f0d361a4c3a7913b004e195c09293c1115e4d444b481d9008607941f887d5022215d42c080bb1afa295c862921f1e7a495c07444ed861e1a4c3a780270caa195c28d867b0e0e08048598587115e0fc415884ed018a2d0a4acc1850ca125562b68d6492a71bc437281c292a32dd499c912c929b085437e8c7888fb09142e6847c92831b8c0e1459580a215ec2ca49278d6e521a33cc4531cfd0a8e00682b70cf20a8c8d1447383e211ca48bc2b90892089a488d04f1722046c79f451f8c2a1d4c15b82050caa195c2f6869b0d26164c87286e50d6a0c3c28f8043115e4d449e0901108a211241e985868a3f0adc32b82050caa17b43a986930a3e35942c986e50d36244225dc4bb07a5244630a830b2312407c6be8f1a912706140c58892920338a4722848d1bbd23fe16291048fb7077c3ed45d7881e175a47cc05f003a010c0ec81e50dcd23862b586ed0baa156c2a944ed87ca39fa1d3c3a70e62468c25584ed0385237e01d8561075523063529512917711a432c48a59f2e52ec5ac488f861e196a43ec00307a521e6034823910aa215c3c98783030221b6107823090d710841f644f9a4222cb2237c02b08de13e242fd043037916361598ab510be48542c6485f8b1a0d4c58f461b8b8647e22c6c2b3165910d611e81590cce1d0ca14810124b621544288053112a208c0ac8667047a04042bb8743262e10bc472925b0c3616340188435233516ae19085e88b0f4a742c385aa909f081415c85f50941212e0298ee0906b0a6c35848339e860a6c731482985ce063240ecde5179e373a3f7cb5113522dbc504895f16751fa68ae806d12aa3782241c9a5051a0a6c2414235926208d4119899a891f123c987806d09023cda241cef71f92120c7df47e786be04b403b400b80162dea2d5c00b0b55106600584188baf002c2eb44b7801612da3efc00b18bd05ce0058172830f002c0c347db8016223a2e6c00b0b991f4e00589528f9b002c3f345438016150a3dac00b11f11ba600586e88ddf002c377454f8016153a2f4c00b0bd10d76005835c8f4b002c4e94791801644fa3c6c00b13f518c600586308f17002c97f40cd801603323c4c00b1d15072600581c88f0b002c8fb4671801619c226dc00b09b51d9600589168eaf002c984474b8016411a1c9c00b07251ae600586b88e6b002c937425f8016097a398c00b211d1cbe0058bec8e57002c68c41e9801607a2277c00b09dd1ca600592368e47002c90641e18016078233cc00b0cf11b9e005911a8da7002c8fd468580164702335c00b19491966005918e8c9f002c630464d801644922dac00b0b6918fe0058a9e8c7b002c74846338016444a307c00b159117960058c588b8f002c67a45bf80162b6a258c00b096116e60058c008b4b002c64845a380162ab22d0c00b17d5164e0058b808b1f002c555458b801625622c0c00b128115d6005878a81db002c07640038016000a2adc00b0fd11526005860e89fb002c3d244e580161e121dec00b0779138600586e6893f002c3b2448b80161cba23bc00b0e51106e005866a87fb002c32c43c18016168a1d3c00b0b1d0e6e005858a8713002c2ba40d1801603421c3c00b10650e1600584e48707002c24f421b8016086a0e1c00b038506f600581bc86f3066c2a4434f938e2bdc0508a90862b485c5ca8341175d0bee061870485cb40c470e90131bfe0322171c05306a10afe63689451176275a08dc48d02350a8e00594b30b1d0a4e4d68abd158e2afc43e8ac2835b0084957865d035a101a13dc00b2072008491442798ac60a4a09cc863027109c657b8af917e22bea129c421145908c611c9262845746248de422780164f0406e8c5e84470b8c172806c84430ab46c7421984625052108cd471c9106fe50695c11405034e005828705063434009802101a60e9a0cbd5310b2218ca0bbc55d251505960058245129904f62c88788826f2b0428685011262330c56241278dfa0dda072c18f26c901de0728f0d00ee3c5c2108409083a397478781d71e2503960938dd680b7160402d80410ac20e544448d910146549c42488010b820a3c3ac87d710be213c1e0930b01ca4a34160815f0fbe328a093cf1507c6212403b8f17024e3b7436688030eba20041f18561072a36442bd83fd1afe170431f4127a39a3c5208dc48b00d901de20f8f151e1a3b746eb86cd10161ee4675924f10061d743ba8801101a1f5c1f1855b0b7a31fc02885b91a264c746bf922b0ca61d0c33481570542030403b91430236397420d92fb1e1e4eac778411b851a1f3203bc2390e8620043ac937522fe4b2c9928077110503fe22981468047002c01140e3949a2af45a6835914c5031622592a680f301e414b829b208101e676c82991d4901d60058afe80d71844ab5401f85b644bc00e8b7122f5002e035800b281a007c03c8e7f0ade0ed441a8c3327b6303460c80131812157417382590f6e1dec03a8c09003e01e473f8c0d07060e1c1408165018a305203ac01307060e1c13c828100e901ae00f800b0ade01e41c18387076a20d4009806b04f20a0403a8c6b188e4f0c1458a3a80eb0a345f293c319d901ae03c801f001615bc41a940d1cfe0e0c10c822102ca07ec0358931187e325c0e5836d190101ae00f856f00f220d40358ceb0f6e)))) (q (q (ReplayFast.packedGroup 6 0x1b14138870f1e863bcc73194ff2b6909c607c823e849b03e491c423f81a2195c37886e5029e148c04086fb035a126491c81ad0df6126406886570de21b940a785230102044c11f40818c5e0c840408021049908fe362830d0e1e05247a18ef329fe09e20a7c0d10cae044c37e86e50df606b431791ad0de21f046ca935705b644bc4f985c90642005400e835d076a053c11f8499247209c211fc23f04e324c43878f2904e108fe2c09238829f034432b86fd0dca1bec31782db002a0ed44f9800d09320084202859281a306b437e86f10df618bc12780d105b627cc010865d082a15bc188800d093210c48f788b5047e1f4a068c0d10606254a068c6fb01a209ec24c82f5074606b431791ad0dfa11e40a7829305ba0084202c8b508610a4e190861105720c242fd86ff029248e4149870f1e5216ca068c6f105660adc31791ad0c620c0407d80d0874706b437e86f10df61b94317824f0cfe43dc6538953024244b42ad841508f6488422183a3056e0acc2fe43a38cfe254c0d68ca721ee44b437e862f024211ec91084430dca1bc42d086fb12a24434025824f082a23ac24c806b06120a8491c870f1cc63bcc1d18ee4835b06b4202843d01f603cc3c89472835b1bec202862f235a1bc40d6801528e612b42f64679a38e03122f6c6fb035a0bd40a4849904f60122256c757091618449a4446f8b021262202c62f05b6101421ec0fb01e6193a202c62f05b6005437d81ac87e712bc34241ad84f6126431791ad0dfa1b9421883bb0a7e06b416d89f3004222d4203843d0b4506b61dd865704f6126437e84310c5e46b40d68ccf088e10e4a84892c835b09ec24c86fd08621bc40d687570dfa126413d8431077606b416883210cae18bc8d686e5049e0fcc22883e929ca0c5c2f6814f080a2c4c23784ad079117b61848cc6835b1bf4378862f05ba2d2c0d643f38c22115a13dc6f10c5e0fcc16c86e50ade09ec291865c84f717b431783f305b215bc37882f5049e17d42f9827b0cba0c3412545ed8c5e0fcc16e80150cf10fce2f6801507e619e62b7845107690fce190856f0dca093c1f98953040610242dd43f38c5e15bc12783f28bdb15bc317824f0bda0fcc31782db064215bc1278953081233922f6c62f05b615bc37e86f10dca093c2f68523082a31da24cc4990ba618bc17a90c105b61bc43ab85e986124d2412587908ba7174c30889528ba70bd4860862f06060b6a2b6c1352305126631782f521820b720d6c021080e43bc29f81ac85eb0bd41b5862f0dfa2d2c16e8021093222d437886e50bd1126617a862f06d60b7416c8169003a008437e86f10dca0c0c2f486e9093218cc308884f0ade10c224cc2af2692112406e43f185560a0217ac2f528ea19e437181ed0e3615b4393849907e215bc089862f05b20c0c16e8169225a14fc29e88630ba603bc22890f71afa471478d8e330b6519e61f882f528ea14fc28d867b1f6e08040f685d390c6128224cc62f05ea0b740d19475048a146c0fe42f587e214fc59081a70ba60bd408983f106220b442b7853f0c5e18ec8ca9211093117de35b851b1f6d126626783110602295c35b8b2125da1e9424c890303ca07842fb8db5143e2d4c5d88131230517de2369183176d12665758db515e10bd6089831106060b4435b862f0c7617dc23d8b7512a244c47db87390cf20bd4908873908b2295c5788ae915de27c429681970262215441c9527093119e691883ef14ae48442968b5710a2208c4d3920911462d3a17ac67905421adc089831105a218bc23d923112a20c0c89882f5024a431c04c943d0e72122438280c30d2204c44518ba48d23228c50d42f58e72127452b82f50fb214b217ac2bb0c760bd414b82990d2213545ea83db0e6625a453294531d711cce6148eea8d23103c48146798d6e2dd47db82b88bef044c1888303060203bc87b45ef8c22070a2e9c24523b223d473e456d8ada51d41004549aaba360416183e31bf640f47a582ed15b911ae5c18b0117390fc608992f284431be437686e10df615ac09b81c30a92109c10082210c5e51d431e918b0571088611081130dc21bb409b82b303861524225863084431b8409b854905721b84376813703861bec2b5854904421be421390b3216a0fc4089927d06210fc637086ed026e070c2a482d50bf6107c006814726590b5600682b8826f18a42b5865d0227195c09b86e10df6009c08985d30ee21522089c74f026e1b8408986fb004e0a8e46581c2822704dc37d80270dc21be432a86570e9e18f436f82b90e5a18f4013874b001a091c05a8583267e42d40898575278206a42298047054638cc3e18fa8826f195432b83f106d61bf434d87d5119e13b431e830f026e0cc415c82d501be091c23585750bee1a4463a88a9254620549b2849d08a638cc01688371f510cc615b82050bd904de1f8836b119e13b437286550cae04dc2f78d14826f0fc43ea86fd0862195c32a88cf0c7a0fc415c824724620c3c185836b09da1f5434d833d2472431499180f30cf21ccc4a685c9026e2b5419848cf87e21b942c94137957604dc8e147d587e21b9432a86570faa18f42c947d587e21b942c986550cae03e410285ed057118f615088cf0be915d60098c3889db0ab4a6143f18e9e0fc428d856c87e313b41f885750c7a218a2bac51f01f21a4c01386550cae) (ReplayFast.packedGroup 6 0x1de419e8185031e0b541b786170c2248843d48543075216643c4c65b24723cb4478883c8ef3185416a434596ae0d145a34713a902142c6ab87130d550d5e1ab92148ee310e42184651801a08140b186508ed7247480a474d812a3aea368c149127a01dc368874b13320d644c8474b86aa0d4c49846d1934e266c1af89928cd7040c87943c9853254da1a4c66b255d06661a4819882df05bc1e445418a9615022fbc0130da10fc61b585f6811b02341f8474784420bd213dc04104f51a3e2b7868e8ce3084c4f64393843e1d1a0e4c21f0391093e1278392872f0e5c40745518e5a19c22a0c5410aa103360c580cc8e8f084c3c441c98426072239cc7391e8e3c8c23f8f3a8e73565c2468ce283a7231c970820d03a6214a143c2ad050e1acc0e1436586ca08dc28785c30c361c54494473386b2485238dc4ff15a51be651a8cbe8dc3022ca6f43a387460a6c14b8e228da3008404588e2877715bc1dd46bb876e2d64519428d9da20a347e446b1830a062c0de42a38e9e0a8a348c94b206d19be089814c8cd70524089807c8c5b18b463e465995a60dda327c65b0ae119161f180350ac2358a312cdad1a2504f639f86310c4a487c11e942910a2208c09e88ed2b8222cc498873f0d8a191457685031e3a518c1858ace8c8b06a428b88a9267e04941b7933724464884107925915cd04f639f8645027a18c4312c62515de0adc4cd4625a8f61892318c879255118964d082b7161512ae38784aa8c1702dc02445fda42a2b3a2fac7470e862bba0ccc19925a917c652a90ce8bdb55e414582971d0d17a601391a5011607640f28947005602e4155821a8bcb457c2e8c29922e9172603b82991e9516ee317801f0cbd16be02088968b532f9c44e45538bb2175410286e10dda1bec2138447081a107c38585a90be6154c58d85e5088a34b42d782d509a638cc7418ad08b53109c37d82210df21954314862d0b52554416a81490d75169e0c789328b3306140c58074880b1014514455f83b6079c0de455b88120fb22a4c23d0e8a14b442a883f28621e4c333923307c24922095c9370401026e41a86b1051a3bda01bc0370256026a25dc441097514ee34e87548a470b5c60f82da88c7476423187de8a3f102481244f185da0bbc03644ef8c7e1bb41cd88e089db156c1f644e5a182174447144ad8abe14ea16ec779282505a619088630116346c2a583f105ba46b432c801502d2160446444ab829201b224cd2c30589105634989530caa195c2fa4405880a10544f1447ba37e1f6a237c74d2089110e0fb81f5180504de94e8137120d10de0ac823900d210da21ec241032d105e3f78b5c882b04bc09a8a048827377c8ce8e3e880b04bc0988a62879f254c1948592863f214442b87e50f064d0418f414596be37d40cd8a6281ef534c30540f1828a03dc078821a876b2af45b285c316c10c96312852a845b211c316944c81fb35f47d4405d81fa147c228805d08421a6c71995950c22164c2128683056e429c88282e50826221c1b78325257a2404064918c81fb017421084250892103c22886110c2a15c415a8753056e0814696850706160c3c07e869f2bbe38cc337959501162dac3918ccd214d03f630a85710ea60adc102869518ba0dbc27e829112c244143da82c5016e02c40f2822680bb0c3c21084250892114407e801d12d20ed434d8421084a112422880fd00ba017c00e8405079e12a4185822d0c663e8a116c4250842114430a87530c221ea4384822d11fd10161da845109990ed620b84210892114428f86930ea60ed4212840f01fa017c00e801b056e1854102807d19ee197c1e89497244251cc6a8843d082a1f6c47c8287080910f6228851f19ee3e8a202cd7d203e204a07ec753080a0f5407e869f0a3e33da07ec75318920f542a285a107a612a4263869b0c2a1d4c15b82b5061621a421e87090886206407e9595214d03f640c8709045a1ea407e90c1036e15249088ae8888703d44b488af03ca037410d422d90322c8c116443d867a221c7d28819214e2c8c972441788a2112469e4415848a491c058819319ee23e436d44058e4a19cc1ae43b5873618b42f892b68747373c14c8dbe8673158c20b86d117b50a4e17793a884f700cca9f427989de19ac1de890d095613c2138c915261a0a42126c79909c908fe27683fd00420fc432741ad8f4a39f2040c0f9010106ae58b8ae8829f36746b84081829e18bc2d3800d029e0acc040831106024abc07d8074810300340a782b306220c041818081003e32140d5853d0a7e007c75e800d035a51d42c189310e1e291c3b58076835b003435b930d06724bb40a48213035e01240778453018a3a8c95583d083574bcc0a7c01f0c5e1a4c3a7830b029d020600f862f03561d3c3498081029f0b6c8c480210e69034648181c481030c2c0d5401f8df618bc8d681ad0102053c00f805901a208fc17a830306da254c30885e8847f0fb407d80f3089a000c2cc81bc81a3093c37e86f10df6007c20a814f010206b431791ad1b2a11bc31782db004227cc1f691ef0861007e31786f1035a02040a780d10dca1bec32b935706420b6c00e912f1b2a172412783ed0ab6154c00f90b90b75034632b80d0829f020437d845304f50346317830b0cb9020637286fb0de206b40688657029e148c040823f049a044c006814901be)) (q (ReplayFast.packedGroup 6 0xf142e3400f86220cec3c687a509a6003c80f898e81b30124187830901b22444100845d131e071206cc48b049e0e4c68682c511f644144d680d9167a181c1b34081804e08141d487cc804f008c09f87cd010218fc37d833504420d3420f80270d061a6c1724027827e1f34040863f0df60cd41108453001a0d3401385d50dda15ac20f94f30b7a0c441598c770bba55ac4b081be84430884225958f00460acc2b5863f0b0a176c239c59328310886110802288c715ec05144458b2a2242214c48b271903fe20f80fe882f0e6ca1b43e594f629dc0cb8a7c84370d3435b8914842f0814044830f01ba002c08982b90d2a085c10d858f09c21adc22b84270e824e0a12dd3a9052e4d9a10dc42304b5085e30785fb08ad06fe4088bcc8017044c0058473011e037428d845704924e0c0f3857512e1002e10280890a360374089874f235e210c00589552706115a005c1130e9e249c8d780dd0e12210c15c95b90d6614840fd821709420a1c010830f0616002c35a83bd037e44043f48416837f044cadc86b510861d3c49391af01ba1c2415c86b30a4207ec10b84a1050e00841de830f00160cf413a81bf220a23541f290a6837f0374187821b085201a40df4429a422269a10dc1130e12210c8d780dd061e09d4adc86b50e9e249c15c86b30a4207ec10b84a1050e00841de800b11aa0f9418780dd043628dcae08a1c87cb0a6c4d2421b861e0c2c06e8069242226bc4e0848911710376089874f0c22017430a851b223e1c2435a90c3067a0ad4005830f19560f9408986150a360c3c38482b50852447c861874f03b622bc9e080dd0ae24c0c22494670435037610289350a0e0f1406e84b088531854089851b0e12079c122911f21860cf435a805d0c221d3c15a800b19560f961f288d104ea44021f2c05d220a3c6c51692e50e5e120a1efc08f18e50ea62a9843f09dd0e461c88e071c1d0e461ef83e31fe1074e28781d2868b178c3a492d886771354488433795764c044d642bf811e57aa146c05116320992127c5b70e19093614d839083ff158caaf41e5801a0adc5118a8b025a2d5a0eec3d107a6151caec414d822a4c0c047814c83b3023c12281fc8113044c3a7851b0d3e232c8d74045808a1b84044833a830b022c3744161801a062c0c28b1c82b708141264137811e417a072c9ad2a2e26b45cb8bca817354341a2400181ca03e4213800103e2076404c8137056a185c308814b1afa022c61580b90a8a14fc08a8a35049d052e90f88ed270e030449f413781ca03e400081f103b207940478043057204dc8e380d528fe1f7c18888612269039607c800103e207cc0ec81e50d06017418582b901ca04dc554829108420b9209bc043081e022c2f482ab2352000c22280d481cb04dc08987ec81ab21ac22b400f9a76003a000c08f01ca000402e84ce8003039404784cf01f2039406a808f19c202c4213869b08e6010c0f881f303ca152c8cc84cd0b6a0fa41ed87df0d361a0c96483eb088e2cdc11382a10d7e0aac00040d5884207c401380e503e6010c20780d51e56052c1f4869b084e2cdc1ed84730d064b240f282b908c60a84275800185221a44000932311de3fea000c14f058615ec00080a28297023c26680e581ca023c0b5896881cb010c072808f008607941e081f1004e052c35692c91df1052e02181d90b024b240f881e5000617a404783c11df2130c48b91c71609051e2428e288287405c7b482a51c290506234876481fb1d1c32d40d59e564a0a066c28d051e0a6c742408f8282050c0068175061e063c1848185011e033427f937b03d20c5c06a852301fa4de42148bdf191e051c0a585ed04160ae446b85ff2321051e69d93a081fb023c0a080d5001a050c0c280cd03d20c5c0ee937b031e091415c80fd190a11440a340d58282050c0c280cd03d20c5c12285cd0e6e03520a3cfa90c22185c719872b000612ea07ec41d019b03f416a80cd01fa06140c78141028609140068205062e256432886b1112611a400d81a9028e05b4845815b109d051e122814102860c5c234800d028e0ac48e38c750a2610c20a3c141028611f48c284310a7e27fa066c0fd011e06140c781410286003416a80cd062e05b42ea82211da611f425040fd811e06140c7830f0282091422884490c2a051c3848fb707e204dc97482b500b239fc3e48d6d097a0f4471980fc828f1124228808f031e0c3c0a08143048a003432d81470d6207fc18b938f0842000c719959517b240d20a3c615034e0a4418481a725a206a40ec808f031e0c3c12282b50dde1e2206ac08f030a0c240c781410286091423e84770a96069c0b08336819b023c0c2830f0282050c384867b05aa4abc23e88e2811f0334006820503b6091415f80030db6023c0a18141030a03540f881f507520f940a384308753081437384570a7a185449c42bf801a08140a08143019a035418b818f061e0ea415f865b0ef2156c20484570ae2185c308836f012a486439286f8857f003410280cd0752023c36d804b0282050c18b81f1067a063c16a8317012a1b140ba86150ab6102415f955d1e12253c1a882cc8753003410281410286033406a831703b607c40fa81850612063c18783a906d60b5404692d108a21d4419e932d0c22150c3e992391e5a265c78443a983ea05040a180cd062e0c3c0ed81f10612) (q (ReplayFast.packedGroup 6 0x24e18582f7056e45a411e80df15e2065c572844d056608f4573914f10a2208c8a388550f26065c4828aaf24ca47cc3e787f506fe10d2041c2b706fa020c06784ff01f6024c0958a8b151e170c1a0412b856e0c7448a800d0256288c4598bc8825753e413a40fb819e13fc2298083122a0df40068fcb238604f457940cf88a6020c48a837701f20df4004802d001a10c404980cf12623f2c579850f0279033e07c80090566025464240938106245490a4083873e03ec07c837d005a0034229844b0106024c09588a91e1223c4a9090c50d8608a409881e300ed024e04180f301f200240168125012610c40e281e88127102c041844b08a60e7c0168207267e024c0d481a5019e22d4a77838112c1081e092808301e623cc0e2c1510c09020e07c81c5025604940168009086203ec079800d0106081c28583ad143a0adc18e8009266e05444798469230a32121d6d43d06f9081e07c81c502560494016800908620fbc1be943d056e0c74225800d1792289c5d7912914ba2144107886681070e7c8e182b7063a03e40e2812b024a00b40048431089603ec079837d001a03348c2846902a2020c1d641c5873e03ec079837d001a0adc27f8517075e23cc23481e900ee0c748e181c5040e14a4429888b076623045c485650b8605121d9c0ad02622ee21d7c4ff073e0df40a881c4845304c4324806d19ee03b45f441c58896003415b831d2386020c0568bb902620eb2041c00d056e07145118a1b0b86020a0e2c2b7047a08a40a285c303890eb699b80ac873f03ec07980f906fa003415b833d0522476c234812502a218141a98361144e29745e4437d81f2114c15b837d076a3c6c004802d075a0ebc6a6833d073d0ebe07d80f30896114c01684b1053625ca1d6c2b706fa3c6c1c9839f9c8e170c9088b5a872724540d382908703003415b853b0aa2070a1bec44b001a0df415b921111d22d5a09ec13d2a790d9e13e86e886cb00d41d640c5856603121a0c00d29e6112c1a0836706ca366c5d743679b362b9a1a0cd9b1505071615b81451a4216320b9c341228102b690a8a26814b05cc374402d805a114c00680ad004500b62298f0b014a10742108409083e112c1cf8011002600b40238023038a256c06886990d26037c1b386c50dca10544a985a129ae48e42b1839321d621d443b877b0f7250146e48ceb1d910716011839f008e0ecc0168453014a107421084090896037c1d781c5067a0d9c2dd86e51e121bc46a8862d0712313c45e900f07020e4a1d7c023073e0ecc210841f08960adc159830b0cb61e2c3788902875343dc6a8817110bd0e7e229927300450e4e83d9069275a38e21c0c59d092a50120d6d07f2136075c76640a5883a108420f8453001a008c73f80ad1d96426405281c71e8502960068453015a107c84e84211d96037ca968fc5081241f403d8e7f215602943bd87b701e603ec89581ad22a10d9e0958376869f0c5c3cc81bc81ff01a407f4081810251fa19dc11528fa0c840f3808d0f4a0b5a19ac0470c4d0c1e240892485cb0c5c3c842dfa412209c8f642db91da065c7d442a387ce009a149c6170ea9097e156825e84eb289c4f8836513c1096e45786e8844335f44348902841735f4662890283c30a6471741dd97a201da0dfcdd905ce38120d8c63303c21c220b6c0690c2505169088bb4827f023c56b40ff848244a44b58bba8013185400440f586220dbc3ab8d5081b31d5c58740d380a205da040c08f21a5012e40a808f1355002607f8008804f12a40ee400f8002058407a4009804e003c845958f08ae0204219840d083e109c21182b927060a842fd870b103605b406c804b093a12bc09f853b0386136c1948c8f0012412478d80d3028a082c0df413f89ea06c45c740d39c4e38547188e2b0daa096a004cbdf191e034c713813f27520ebc0048e112be2369440084671c35034e0a28221220a227c9d4404b804e108c007958f2116115c9c1840d05721c2c40d816d01b217ec06d82a1083e109c647808108664ab43ff80d30096006c00e84f505b604fc0a281bf0416297c110c2c5031e09d414b869123ba0f5a105d04914bd06fe6d28f1b052e1daa0a2c1451b523ab423288dd1d9d05160a28eb31d2e41247548481114105160df847f028a3a649d441bf9d363b0c1f19594828b10ac23f818d05263a3209fcc8f027e371c6e28dcb1b8210ac6de413f9c4e04fc70f8297073d04fe09f8e43031a38f42158e30827f2f7c0a2813f104220343dc880104b233ec82441458f7e1f5c40487af19f60e0470a413f827e38ec86f8dee827f01ec1fd83f90a6613641348df081b3103425487ff0036007448540d386522c1c2d140c5a4222ca2007c02708ae1034007870b0189003e01384572706009c22b8441087e0204206841f084e108c593800f01a60364184808f0d62063c1c98b07027e038c0df90b1028906fe0718c3d069d04fe41594ef12e60bbc14b833681b3009c22b843f001e034c102831101b2334c30740d9801e41e4007802708ae02042118907087e034c1888427083e052485a8307022a17642a08b150796134c25a80d9027e20ac10582ef1e3504fe8828fa906a62e6a06cd4ef214d034e2ea8205042e0a8c35b80d2801f009c22b808105721034220843f0baa176420f8427084608142de82df04020364125800f0b16) (ReplayFast.packedGroup 6 0xadc02e84d508920ad41058087002a0074860816b02b5082e30a82b7049607ac1f8820a810f017426a8449056a0adc1028273043e537404385d684e713541d4831084d30adc18580dd0c2a1d4413a82b509a609a41f88273089209aa139c0dd0c2a48e41548d6d0502006c1ae426986160adc06e827508920a520f2c67f0ea20c2c3088d5103861ad413440f5856e0c2c06e827514ae484407a81e5138615244de82bb056a09ca15dc0f506160adc90880dd14ae09d40f289c3134e27141b08d37268909ce90882b713460c2c4e1914f10a21f944d382bb13260d7c139934485771d4433f82b7134e18541f88611136235440e1826f068e0aec350831a83cb484430a80690c6208a4388846f135a0ad459890bf01821dfc5b1914703ca2a3207ad211056e0c2c4bf8a250a56214442b91470f06112415b897f0616037413a8615143649ac05089e101ea0ad41f889fd2a66285213aca5704e90a5606e830b056e134c14a84210567279c1e98e32852b0a5406e40f581ba0c2c07a84d304d60a5614a82a98c2a1b0468e42958c2a0f4c1e8801b0a8a0ad44ab426b81ba1854210826b1afa0ad430b8697071238ca135c1eb03be21f471940f59aa2091c33f830b0c2a184413580210c2e070c07a83fd065e3212135c30b048e19fc13580dd056e295c30a82b50c2e070c07a8737190a09d6476921f218a0c8c114426b86160adc30a875105ea230c134c4d52bd1091e228826921ee3544437863918d2103c123426986161352123cd51265643da114cafd229d037690880dd04522e8c5d082b7136e56540598b9a84532b9415a8b29056e26dc06080dd174218541208449173214ac4288857228e1e0ca9980e917060fc44bc40838292020a06ed21101ba2e8c45f82b7136e09042248b99174649ec114885110464a441f79147251a030439f8f21048e2a045729595052a352c8dd8b9d0d4251da123c2b7136e2e8c0e98ae481bb0adc06e824704d62e6c5ce95831502066c11482b7136e030406e8a8115ca09a441d426b856e0374123826b15222a4c2808269238509ae15b80dd048e09a4a7591c284d30adc06e80e2848f185415a875311861ad428a86571f6e16ec063836c845317fc15a82b7165208a459a80dd14b6091c13442298bfe0ad45948ab106b608a48e1426984360ad44428ab08453086c15a82b704522cd406e8a5b048f143427c422984360ad428584f8843748445cf400b80161352106d2f506d61d1c384408585320a5c758403f9c4200fc04c8009207a0f240429037048e405c9f387b90816037c8114085841a01dc01f809901090836004903d007e091c80b848d04d502160048226807f3a842078229001a00fc0e28077041a002481e803f043610943069036807f109401f800f00ed00fe81b8fa7001240f48118d29007e123444b8801100a203443993ab272a137c26e8dfb21b602142b0859d28b232a4363885b0bc61b3c06590d521c6220c43d87f1228e1f9492682a92666188400240df8ac2202c410887711be0f6c06f4247848e107c81e42478842107481b8ea10812075c811410580f604143af93f88453108480b42279d42049481e85e5044e102480b826b0e422584a77840b206e34245f0896e844f34043d988730f6e1dec3d7880d0ac600e481181d700f61674a0293931a8a44442e789f70466066c2f181d10f3a435210dc3c9001e0f2403b8c9305e6072481f862f043636842c0421b9ee20bcc81f8421202e16f42129037091a16bc40087d7105a086c150840f20463884028826904ca14d417b8537225e40aa10dd1ab01161a5c14282b90b263edca0c420d8842405c2129037091a4ffa103ce93053640220ffce6705363d2a0f2c2a707e209bc5c641cfa84e1d1416786892b36039a0e2c001234905f6322931c829b011c0a6413d935a065c723412b801a26da07dc8af044d03e60478a9a81e7159c0ff40f1884a488206fc00d1a8a115488840cf978a01da066c5b90c9a1472062cc511c5102d678186aa8107101403b402d96aa276c5a0402386e2098403b400da422020c016800d056e008c4f88a0314461d24229844b1432286c2f180c5143a02d4a7989e117ee0d7c28680cf05f102d60068a1d0896002401688a90a3602d451084310a022fcc06640c5801a008c0788453143227c40418009005a052428d918b086246145354023801a0adc11e802316ae2aec3a480c514c22d440a48bf72252214c3cd850d056e2d5c3a4802d08a6112c5a68b4f0bc6366c0e780cf97d20834a4840c581e6091c15b802316ae1d2411e8b51225221543c980cf0a022d540d488a9037a049406240cf8046020c07c8abb001200b428d918b0862461406640c582a205f2049c707043601da011c0230616008c04182b7018a2f1c8a78855107e024c5e080cf26ee2a2c1398144819f0adc1238cc3035203cc22c81bd265205c45de4093856e03145e3914f10a2451c0498083056e2f1c3a280cf08960adc5d5918b171654cc1598b2e819f0adc9bb8a8b03ca15f2062c0c5019e08f43a4800d032e11b46af40c58126114c2258b99018a08f46cd942910a2451c147928c819f112c11e942910a2208c0cb8bad0bc654ec1f0924d05662cc2011c00d0622024c0418009001a008c34d811302922fdc07c883281270adc8b4874901262b3c0ab8f1d266d))))) (q (q (q (ReplayFast.packedGroup 6 0xa042658087011e42ac3a88449048a07ec0d18c7901f20c3c19e85ff001206dca7d8919086218441de8261095e254c0ec88d511a21f14609855705ba0032130c4c108364a7c8d741d980120cdc24192e482b70024106814182820cf41c981d882830504004808f048a0dbc0d381fb061217fc10d8ab90c660f040db817508921084aae86170c220ad427084f50f522fa40ad82e70cd505060478201007e157468181ed0002023c03b85ff048a06dc0ba821b06120f8c0a084211f3219ac7e9422ba2d608aa017cd59005d08b6755822d20ae292c7bc422d9d023aaa10ed215056506d6143828081270a441b78076804718ac87f401b8ce6452c1f384c3043a56e427d822c80070c3c12583e90012008c3a7800321ca439c1a685130125000e3a783e9088e114425a84ed0ffe006c00e8003036a1454a2184030031008e13080230a2748545fb43a7803a1ffa13cc1230055045e08b83a704f1133633d84cc8a1f2fdc9788076810729dc041450785c23bf21a7c2f71965052e4f289e126960932006c00d02950116006804480170034005420d801a08320e2c00d038903ee00680fa81fb003407e4187830e0d3a27ac00d1e8913be0069344842f003410b40d5801a0352275c00d0da102260c3808880c3061c03044e5801a1b82270c00d28cd137e006935489bb00342724415830e105213cc18704f11366006874689a700343f74235801a08d2266c1870b0d12ee0c38506896f00347ec4165830e059200cc187003110660c38418896b003428944b1801a2ada250c00d0c050c8e0068322892b00343b64489801a1222242c00d0b6511f600684a088ef00349c14471801a295a236c00d2739119e006933c812f061c04b4465801a4d2222bc1870d71115600690c088a700344bc444d801a487a225c1870da510fe00689e6886b061c63b442b830e4042213c00d17fd108e0c3892e881b003449e43fd801a29a21fcc1870f310f9e0c3878687af061c36f43d3801a54521e4c1870be50f1600693468407061c10143b5830e1aa21d9c1870c110ae600682b8875f003422b424b801a092a1d6c00d13050ea60068988873f00344d44391801a269a015c18700550e1e00689a0870300344bb437f801a266a1bec00d13610dc600689b286b700344be4341801a268a197c00d13710c6e006898c85f300344c042f5801a2672167c00d13910aee0068994856f00344e842b3801a26ea154c00d13810a5600689ca851300344c24275801a25ea139c00d131509ae00689ae84ab00344c9424d801a25d2123c00d13b108be006897e841700344de4209801a270a102c00d138907c60068986839f00344df41cd97d20b9c0ad4187801a0812090d36f04b1010e2f38bb7161a2214550400180863854000841f1c4500060218e15081238640008dbf0242075c70f41218086107470a410b87b64e444b040438002010c00483a280870e940008dbf007e07c43db87b91012549c9ff896129de010c70f84230816388c06f8e18808700046df828904121234712812100ed0006007800d021643042108e15007e15740208001075620043eb81cd023a01dc17982e71c4a380c06e8042821700040e6811d084e388c006800f00ee0bcc1738e251c061d1c7848b9301c3170c10d40018842385402084271c46103c70c859d084a387c0e6811d000200fc00694ef039e042c7128187001e01dc0f68d0305ce12340708e03281e20043178747117636043eb9419048a04e465984d3048e0b440214187884e388c2078e190b3a108470a8041084a387c0e7810b1c4a53bc10581cd007e00340c390c100ee2f5417380e11c36380c40084d929ea1f5c4068ded13ee0bdc0038470839f1084a778e15084a387c0e6803f001a17fc0e78187218201dc17982e701c2389470188010fae010a0e7c03f0b22108470a84251c3e07342138e2300020034007807705e60b9c2468e251c064ffc3a385c324222f2a0e6c001007e10840e68e15197a21220e6c4271c46109420784211c3e386470a860d0b3a010442493a900ee042c10594ef08fe3894090cbe11c35047622883db007e157404c800d084a103c2108e1f1c323854444880110061f5c416875d1092003c03b82f305ce38947018043024204748608e1b09ee07e43a38537045e14d430f81cf0b2d010e01f800d29ea37b417b857b039a099a000c009001a093403b8001008607146c08e1d0d3610840c7879529fa385471393fe849b38742108e150d36389417984908437037410d420b9c2e10845bc41f18aba33ac5058dbe82d709344664087884a114402e84490c2a0ad421080871f6e1a5c06e80990c2a0adc007814b0586360466583e3007e172424682ed2751052e90f938711da267c49f40878c2a10843a882b7040a052c2b88507010e18543a882b502960adc2248ad3016207ac0ef8f45070e21f20a5c6150c22108406e875108920ad436282b70ba61b940a583f1016207c40f581df0502059c1c48f45096d059e30a85ff13ae056c5f4922705ce09520a5c6e5056e1d4415a89e7271e16840a5415b87223fa47f183e11c09052e02e80dd0c2a0ad436285ff1c66275c26a84cb030e09ec0b381910b7e489c4178944810f114406e805d0892026415b84d5010e052c210826b0565052e15a814a810f017415a8099010e052e15b814a810f) (ReplayFast.packedGroup 6 0x226c3cb87fd296a0dfc0bf89f082bf191c1848263036e08d4567850d115a46cc01e40ff87b6085c187814901fe00240af80030e9e230c0ca80030e9e1fb43e88d6b235e1c8c27f802908c2287207fc3db02be03fc46d801a832b10741ed8217001205ee001874f15a5057e00483db042e0f4c001874f10f21c6c293411396c6030c0608449165503fe07f830f143903fe07f821716ce020c004801b067a000c3a7850d026a149c42988570f361e0c364910b11862bb207fc21712621d3c00480030106085c56984ff16ce006c19e91a115020954293885510ae1e4c41f878311862a1454480ff0a262784034886d02f503fe263830d150e2364538408380360cf4041821701fe044c90a8a6082271d3c0048003042e2b4c27f8b6700360cf4293888510ae0e443c180a1227a5552085c3af08121c2a07fc01b067a3cb2068ceb52415020e26484c300360cf4041830b01a2144c87684710a4e485442a885316a6298459c883f0f3619b40af84a311b2074422c8b55032a201a068c00900360cf4001874f09fe1c0435a92151d69020e26180258036000c3a781d900120cf418580250e021ad497292150929009627f85190f1d006e00d80030345006e001800912da006c1f3830b004a1fb438484ff0d6e153c3a7884d09321e3a00dc003001200943f6896d0d6e0c2c2a782170036021c15a8d6d093207dc78d401b8006002401287ed042e0c2c2a7849900060024384841d00060024384830f12da1adc10b8083004a1fb418584d309fe4b0c00d8a7b0e9211b423086311405006e08580ce8007000c06884150571000e00d80d1075e002410a81990caa195c089874f0e0e1adc1f38b3f0006133200dc69b07ae164c068874f0e4a1adc00d80ff036a11da07fc013088e49ca00dc30f0cae0ed435b86e507ae08540cc801b02261d3c18584fd0796083459f87392306104c5208c411ff21034202806901fe31ea10ac113061e0522068c1990c2a1d3c10a87070d6e112434d80870036044c0688b43002600841a6866f148103460cc8615042a195c228869b010e578406842158d36195432b833121ce164a106c6e50012066400d83db07ce2cfc5208c312306310414c8f070ec245da0ccc6550cae1b8c0cc83310b25066632a8657033218f415c41998dc6164a07fc12f042a2fe200dc1990b2600240cc874f041a13fc38388db0caa195c19881450e92083427f83c90012044c1598eb5174a14e49048b5907de0edc3b784a500362fdc50e80ff1735083632a86570c7a0cc40a284f90792177408986830d8a08341248b67238612c429c87f917c647e49058ba524122d642ab859d19e221c42e74249841a044c15d8cef15090836106811304921d2c5424249841a0d541af8ae8841b08345a8419983322d440898a670d6e2d141a186b516da0e7c2828cee83331adc089819904c24bc20ccc11303321fac3cf86b5049e0acc5d98a850f4e2ba20ccc6b70dca044c0cc82490292143a124c1130d6e098490a41998d6a1adc350811304924bc45c38199061a2df2130c33f06aa29e20ccc19925ae2a72127c6b70493044c1a69214842b27748e98a00841b044c533921506b22b0202dc3dd00b507f63a5937681b3036439441fb803e273a0d8c009036107de0048c8483db002483641e38012454a0b0c08f02c1076600489268347002412441418012083209ec61507e1039634983ce81730fcc0e14061861e018407280b881ef119c0cb40e587b6003419e80f6817302e400b8245011e45b421281fc81730f6c00b8061001a023c8b68aa3067a0c3c07b4061861e005c1ed800d011e0ae415f83091572085409b91630dee220466f85fb075d005e1ed800d0012091404780b90d8a085c03080e5075e146c2c18477116e07ec8c28d1f039210c42cd854b253e235409c806d002e515209cc2f31051039605c83db042e00340c48009048a023c1d7851b084222dc16a867901b604e495781b080c30f6c05c8217001a06240048245011e26b407b8745067a03941e08421075e146c0fc82490c1607b40d183090c760fe403083cd076e2cf495a889910b2210495484a081cb0f6c10b80f7067a023c2c140b9848a023c05c80e50842531207bc9ad1c8e04f43a287f30716119a072c30907b600341878755011e182c00682b903120ebc33c80db0bf6122c3b481650a42093c8f283cd0a961a1205cc18907b600341d780b90c9a036c16a40b9884a02e41878009011e2a8c20e83930be2354c14d895c81730c3c1ed800d0612039421280b881cb13fc19e831d2386149442a8853112a222c0728bc7179645cc351851717850396345803d16fd02e6187865b001a091404780b9083a0dd205cc31d067a476c100890901ca13fc98081410a4a02e442a8591032e03dc44a84670e2e45920a0cbc9087a0812006c449001a023c06e841d02820afcaf68c8d1c650506047800d09fe0c3c28d85170282185c308841d01ba196c0fb81e30012122c18482b509c20ef43d48b23066e43b45358e37088612dc14d89b482830c3c006808f0a3605042128aa3072610744b080dc82830c2400684250a36196c27f8245011e2a8c98a91db042a0e4c16b82bf099612a420e82c5019e43b2006c00d011e0804043814082b7185c2f7400d811e09140a0808703f606940d1815b061e417c18482b505ae)) (q (ReplayFast.packedGroup 6 0xe8422880f70bca0ad430b8611018e16ac10380751cfe012c76b8ec305d20c1a03ac5ff0c2a3b542ce803708a23b3c733833900ea3b5a01bc41d004f009c212807d0c2a428c2ff84510436009c02e84490c2a01f401b808713ae427407c93a9001e308c17682f3007e42a41bb8d8508f501f60458037004e021c007952727fe0f6c212807d184d022e0138299051e00fc00780a71dea0ad404540a7804e0a6401f828f006e185404382b50116497c169860d05e63f0ca198fce8117009c18c808b001e00dc043886929ae0a04190847318264ea492f8c26806f009c043861520c600dc14c828f007e3ec415a91ab038a0c646628e2d10d23c8c18983211fd2040c0bf847320c900de01386152aba00dc43b87b924f2003c79140378c2a418caae85ff282644447d8921b2095009e30a85ff004e00dc8318eaf123e412a01bc615004e00dc0538193056a18449ff811328761ee484e80df20f5044e22885ff043601d4089818f115e1cdc1c241139e36044c71b8b2306460c248974193806e029c2ff861508a2086c22482b50c2e184406381c324ba0e242579166814f17fc30a802708a2086c224843103260ad430b85e512e631b41938191084d00de07b81930076185401380f70bfe50ecaae87b703321dec33a80a7250a1854a1d87af27fe0e542ff84510436065484e832300ca00dc0c78c2283331ecc43987b92826037c7dc41958c2a17fc72891f11bf9009e2248451056a025407b8193032a1854aae85ff043618549ff802713ae427407c840b2145009ea1d87b310e64ffc887840b1f8e25140138fc2832b18542ff906323e23ec2013c47f004e3ef20c9c2b502cd05fe27982e90591059e30a85ff1daa37341d0859f0b3a1d34743413f8036245209dc29b1b99044e7168e531bc611d424840f988fe009c84940f78c2a12e2063c5e5195612e205cd4d90561022632d8078805b002400d90e72b7100960448b5107220094530850d005a107421083eb02263b1a016c0c7072204fc5ab802514c22d4428682df01ee167405c8b5b07de178c11980c30e9232840048923005a026405084310fc614542bc855716aa4454353845f027500b60638391027e2d5c0128a61005a2d4207bc02514c20e4409f8b572212031a05cc391004a059a044c02514c22d440448b5b0a2204fc5ab873d169a0e4411980c70bc6030c6508d5b07c21f8a044cb4d16a2009453080c7027e2d5c1c880ff135a16443d1402d81861d242868f20804b2d441c880f9140608e409f8b57018e178c1a283ef01ee03e450180b9169a031c1c8813f16ae00945a982390bc62d54280802d098602240c9402d96aa1404063813f01f2280c1c88b570472178c016851b032500b64d68b550a02031c1c8813f16ae03e45018749225221444118b59076e211442a8895004a2d4c0bf863b0cb6050401e802d28f22ce20bfc0c7027e2d5407c8a0316ae1d241c8912910ae1e0c42887e5047205fc5ad81a302822aec19e8b411b3646e4935417f96aa1404063813f01f2280c1c88b570472178c0bf40b98172031a012c02516aa03e45018391047204fc5ab80c70bc60d141f780f7a4622d6c285817e804b03e4501849d072208e409f8b57018e178c07b89ad0a0200940c9cb5b02ff186c55d40f788b603e42bb8a02818f2d3c07b8447027e2d5c1c88b4d01fe05fc07c80c682ff0e445a68a0301fe2d6c1c88b4d027e2d5c39e863081ef2d3c22380f682bf2c44a1487170d1903de4d68b4d027e03dc5ab413f88922d3c0af813f140602e61c88069017104fe09f8b5b072203e40b3ca6103a62aea09fc0f914c204fc0afc451169904fe1c880ff135a14ac42b878308922d3c935811381422aea07cc0f9022604de04782451572064a089c0f908ce04fc09b84ff0a362d6c39f927b10a6222c0af811316a1057e27f833d0dba1a8c28b8b54822704dc28d8b5b061e520207cc061169a119c1c884c9098a26b45a98b510e8a199c296885510a2215c44a88450f060624a53931716b618ec0af80f9022614045aa415f8132229c0d84113811e091407c94f706d6476a07cc51901f103b63338101041e00ba063ca6107222d6c67c8aba817302e438c839081730e443a2873f135a03fc5ad409780061d3c920407580fa000c03a800d02260c4203ac0751262000c2ff821b066e23b406381ab264501d600192af012e01d415a80870c2a32148ec8c2b050606bc24584d4812f0ad400192af0c2a088403ac003067a1d4402c92af010e17fc10d86150c220e6c3de807512e6025c14d8e492396459a03ac00300b24abc3a8839b0f7a1b9400f82b50d8a17fc10d870309a206240c8830900ea02e40b34097926217fc10d83372646031c476407d8c2e18441cd82b50bfe086c30a865b00fa33dca19865f00ba0c3c18585930f7a15546478e3312e6057c04b94ef052e24541c98257036e1edc3bd80ed00e61cda076c3330c6a148c5b883a6812f196c349943319ee0e6c03e87bd02be44c4719859306ee03941958a6b02fe47a40f7840b009203b42d28097088219320bfc8f1064639120afc29106de53ba089c1e504d1031e0af8195018e098c1bf40c78d0606dc32384ab0cb60ad411a8149026a044ca10874b033a1fdc03b87930dfa0db400f817f018e27e2089c11313e1065609a815f0c8e45a42fa868b1132) (q (ReplayFast.packedGroup 6 0x19fc0b88cd121ee0edc26a8b590786286a06fc0c10446284a01dc68303fa133c323865b00da05241108471115a215441c849708b21d1424d83a5199a07d481a8009214207cc766829d03de0e9400490a10a9a00ec205907f01be1df49c94223a1ee19fc0b88cd109aa0f0c35d422183fa142c18d80c1042b246c51341fd83de07f42808201049a03d4106c91b13c10806908822f01b22884295923124c221441f78967143507f632387450a4a215441c849708b2225401e931708c2283c3418a1f03ef43dc3fd8cd083df0ffc42b878310a61e6c286813527ae27c4885822e804b484401241ed803248c20f2c7b92b0106a628b81a9040213dc025843083bb16ec83041d38f8235ac58741d1a63a014452841b383ba0b0c2468cca834b0d447cc40eb8e5a0ab41bd40c781d62f2c10480c7151a074c57840c781d62f2c1048103176e142c8f6885710fe06942f180c6834b082408180eb17962edc28591ed10a6222c28b8bad24462e342278af081d7082408180eb151a49849188bad07de0d12075c20902060694081820903662bc457080eb241506961c68ccf07de2eb416f80eb8a1a2eda063cb7715e1024606380a101d501762848f228033103c0e58019043e06940d488b5033100660c6800900ba1cb438f8727081610ec2d885f90e02006426c809103a222bc203886103d9074663c91168123023c5fe405d80ba023c1228c1a80bb07440e58b21001207949e088af23d206348e382b1044a1024006831100ba0fa477c84cf293a223202ec3ed00ba024496e864a801b0034001874f07d2078c25d41e5831a072c158840b0e3907460e5800903a2146c0c690b305610746205867a8397146c0a0918481d34f1cab7823927e645fc9ba93df0186199c868959b01d107061d98632837306bc2d540e1826e51f2038c31b0b86059a037c0e103850136448880b0eea04b40e081b900e20134037410f85fe19b4963857b0822041c08784a6838f0a840c641c3a4222e8a085c0c102620512002c005021505160028144836b00141f240d5800a03520d8c00522d106be002853a8357001426f419d800a0b520ccc00508f906560028464832700140fe418d800a0ae20bfc005075d059e00283a882b7001450b413f800a2eaa09ec0051485044e00282a8820b00145454103800a2f1a07fc005171503e60028a3c81ef001450840f5800a27a2078c005178103ae002824681bb001451f40d9800a288a065c0051779031e0028aa68183001452240a7800a2f2204ac88f0291022e1028af301422a3a043c3e3007d01f619e813e80f70c0c26d407589ca35f202ec81721ed00b6323822303190016002802d057a2172016c3f500090036001802c800b0ad430b80050c2a114406e807d00ba0d040068471045e03d4135815700f6453c178852700ea082410284ff00062b4a03dc85510a21e4c4118feb263101d68a782f10412085c102400d88a201d40068b6680eb185403a845101ba01f415a805d0682029c42880cb0892025403d826d001a0954970808b010e081204ac3b70772082c29684a50e8a0822045d2e1040a29ac91c8a2d0a4e107420482a30a0a510c0e7405d80fa030c03a845101ba0ad400286150482022c060809505e214ac95480c708de289c02e843700d22efc4a783a30ce632ac0ad40c78186185404380ff144a01a4118894f15b21dfa060c9fd15661d1439f8b3101fe2cca045c07d018601d422880dd056a022c0068a5903a60284599893f01fe2cc2045c24100fa030c03a845101ba001430a808b012a14ac00680a70efe03a40508a8f01fe2a32053d14710464a34926826d076e094c913409590a2215c4118783249a0f84524408b80fa17ac12080c300ea114406e800503a61cfc0458ca107c21c62045c50b001a2a1203ec44900fa2ebc045850b174901f6224807508a2037415a8b2b065e030403e8a83078a003407f8a1b175a01a4114408b80ea112415a8b2b08a2037419780c100fa2a0c04a8b8504de0f145d7831524f61a9418f8069011502561e2832f027a2ebc93d88570f0608c4045c00d143501f619781d301422ebc49f80ff175901ee2f5924d2b120a9a03ac5ff00ea114410d4075a422112415a800515ce2abc1bf824100f603ac3c1885700e901ee1bf824107c24934411885100eb0bc4579852b01fe2bc2039c069144d019620780f0807339bc1738e56806f374414d8e54804f0ddc48a8000800b009c2108037004e18542ff807500e61124228891f2146019407b85e5056a185c3088f911ca2031c33881c300a216ac10380050b365214214909c800b01ec1cc803900fa03cc85493a70c3a1ebc3dc87ad000a29bc2b99077212612cc1e8407d873239fc0728f4b0d1e04148494065806e18542ff807500e6247c851845100f600e401380650a6203cc73f8f4b038e4e4c495877705ce0bb44069009007e4fe400f82cb2125019601b86150bfe01d4039891f2146114410d807b0072009c49083bf0396071c01f8f4b1cfe012c8548e512126019424085ad2012185c30880d880e701d403e8039006e009c30a85ff011642048418451223a340463290850f6e166c2cf8e7f0ef63ee415a8f33050a071c039408b8812009a03ec61501ee0a6c90d908280eb01d475d82b502ce025407b40759b9a00cc01b8ecf0c2a3b5401385ff0b3a) (ReplayFast.packedGroup 6 0x92c58486230ce6127a015c33b001e063415680e505560094004837706de0ca41c1855f04fa163c4cb916700be0f8c015804729e101e60028027031a0ab40728025010a281c1948078810b0014013818d055a039401280090e9e085c56986eb28fa01e62c7888080e7485412a40698ee205fa021c0090109009e0138043031a1084002807100121a6c34e8695061600f412f8025001e0b12021c005003601c400483a300860c3c012835306c201cc1024043800a009c0048c85031a0c2c34d869d0d2a009403c825f05d242c414d8fde804f00244818027008601c4004800f004a0a641768c22804f10840134043801203bca778070804f00244814005831a01c401380d9055a01a401280f500c20c2403a836d064203e41558b090d6222044a9812704fe1adc0bf8ccf000a38cc16380430e72104c085c3e323190016378839b000a1a14378856f089503e60c682ab1612122a044c6f124e615bc347841911a6004420b95510bf60f5203ac0250012000401f83e301f201d403b810b05e60b9c04b807907763f7c14d8e8c804f03d40348071001201841848025004e0ddc01f83e301f201dc179808902170bcc210845506ea53d47cc4075801253bc03a890281f30024007818f120503d6034807100c203d205ac353004901a60388069016a135407bc00929de03be2108902816b01c407780690012135405a8d7d120607142108425236a0a648e540f580fa0092034c0ef067a01c407a80692422289207ac20922420082077c4d500120844210800f09aa1094480935a81bb002409d8e50819f03640c640b5947201a415b409780123a5c14d901880fb1d2c1af8a8c80e301c403e8217031a0a84aca809706de0094037800904a2033c05a800f01ba18ec17480ef129e281c4e640ef8012037c503820701823d9206ec18d0012037406f82ad01ca42a40608f9281bf002425c80c1095903760048e55129e1a643498366819f01c4012825100fa085c0c682a12b2a025c185806f00120b9c17980cf01ba030472a869b1c9103760048f930d363e32067c36f031a002480490a9140e3e94a7a84b90b2607ac15793dc816b00246f28f4b01823baa03ec0b500e20c3c185818d004a01f4150809706ee1bf4067814901ba304a067c07100fa0634150809706ee1bf42ae80cf0292101406f80c10536109472b40df804a063488080dda8fa03668e3817e819f00241bb86fd0aba1d3c01280cf0182273472a947d05e6253c0078de4819f00940048f9305e60ba47758f652586074a060c18d054215ec45540b580e200240c6807d0542025c0bd8376812f002400d803f000201bc7b98d7f0f764c72016c02d244101c65e9809700e211845d04097852a09044b1821b00de070c2858cdd0c3602d42f085df0ab2190495f40718a0214345eb8a950d6a228c0bf403d9b020b0c1f18dfb007e0a2c7e6403ba3924162016c40102fd00a627880ce802b00a400a80c103621b2c06c4029802a03042858144802b05140d8801509fe143407a814102b623dc06c4015828a005400d833d2386036200ac13d002a0092010c381075a059c010824d0e9200a40f88bfb10a61e6c282819b046e3c64012402980520c6c35a80250012008412683ad03de025c139402980520e02010c02d004207b41c0831b005300941b08029045d008601d81670e9200940f880210636000c00d874f03b20cf41ad822f061644dc5658274804300f43628020807b07c4012803d0c920eb201ec5030d46059c3a48fe10db100ee0128273002a0eb2016c025045e11c40168357063500b617c8167042e065c1394029a3c60eb2010c07107010056323801500421164014802d01f2246c50f402d8c8e008422c825c80530974144402181be1d140108029048203dcadd85291986140406e4029802a191c1448865045d008600a864710aa225401480210d0e0a22014c0150c8e1a1c07c402181be1a0c00a84cf0076049448d8a1f0cce008432d8029083a123a00ac1ef0c8e1a0c0858015049a03d4add885510a22254411803d13be19fc0b88cd121ee0edc26a8b590786279200ac10b0d06046c00a8d51005a48440108669141d00863a28647256a226442c82010a02149200ac1f705b20b5c33b801500420464077842a823700b428d8140821700b406f810b02822dd497a410b805a037c22c8647225a046c0d0810b09ae08020d0c683123656ec42a8895007a4ad4507866302e2445a08dc0d908c21404100410b8e8a0d6c0f881a10a021abc27388451189037e01d81ef049a03d448d8bf6805b07bc32381f301ee214c42b888b10fe00b44f580f51b2e24c2016c6830c8e00ec32d81fd03e603dc42a8895007a037c110802d2a1220e422c811b0926142c10a810a8237049400483a50236145c5a4856104460fa484d422382360f6c83a82e31c9d00b60f980f710ba1ff412086830cb600ec0928745005a02cc1c78a26844305c433f812509aa12fc0bf84390882088432685172a120baa110c125265622020f9c31b044221743fe81f284430c6c2858e8883fb1a0c3a2864703ee037c01e889910b203dc18d850b0a4903de12095bb289e030206fc27501ee284c2858ce713dd00ee32381fd044211c4456885510a2217441c889510461ff424b803d08b200ec06f831b03e71e8411740df8d06037c3d08a0f01b2)))) (q (q (ReplayFast.packedGroup 6 0x1fe25c894f03a212b203ec099084a07741598a7f028901ce0d381f880c700940ba804f809e0d7c01b404f804a1324027943d299a2a32027c025098a1324031804e80cf131426481750c763bfc0068067067a00dc027d21516ce013c54640678992016495780251dfe1adc00684c5061206440c7863b02ea063415083db25da39f464980850842111c0ba818d05420f6c64980850012557421f83d900c6000403b8d690349018e5b3807d06a60d7c027cdb5150d00be0398020802f2594064400d801a005c10b819d09a900360f6801900fe00240c680ad07d60fa428d834b0282026405b800d005a013c0178a1b09c60052017c04f031a0f7c0c4816302ca02ec017814501e2040c07f88b10195013e0e7820906fa008415988b107be082a016c0730122246c016809d00e6063401380630142013a031c02d013a01cc048818d004e111c3a48705041e2a0c5278ba4805b027403980910e9205d4238818d004e0a84004809f003207b40568ba9175a250c0af82290b12019c031851b07d202d404c8705041e02f499b802d093a2e940948501072e041c7c2409f813a01cc04895bb10ae21fc42a8895031a009c2238bad175e2ddc38b8447174a529c5d7409d80e602443a4817508e20bec14d8d9a81234844081874500e605d4238818d004e00240a28447027e0bec95480990142214c42b810511161e0c04880a7013700641a540918166355c28586431af21cea039c0732422044a039c07300ff50f4012407380e6082c3a4817509122392039c18d004e0acc261820900e609543a4817508e200942448647296209ac6a8807f040a170c389407f831a009c261801924624cea039c74902ea00240db8733056604bc28691b110aa1e4c039821904d635440a484eb28fa2f4493b407382ea11c48bc820a806f2d9c0158073031a009c0a2807f088e00da03fc18d004e0a8426484c5061213bcadd9215005e21545db894917622df4192842f041e02fc05e80c3107e1f74019810e80e72d9c015850d004a04d48a281d4806f1d24010921505f6286a015c0370142087401580370142008404c8009031e009409a809b01f201da01bc07316ce00ac0c6802707b6027404f807f242a04144f088e72b761d2426484c510aa0244543883f0cce057401b8719009f111c54140378eb6013c0298100805700dc01580a100ff485454240378056028404f809d07a602640c68027001200dc0459211020a2a0cadd87490bc61c646cd92d910aa2144a9d85570b820fbc41f882316b201fc05ac3eb086101fe2bc83db09fe1454544807f093a130c1cb8a8d02a604a43e3407f91ce05d42678a870d06056403f92be811706342238026806f00ac90880a1020a038c045402b831a009c1f58175031a009c1f4803700e600ac096802480570024aae80990292063401383db054200ac297884b1e6100de0c680270132323c004955d07b60a8400080dd01a20eac40087d700e603945928109006e15fc14d80b481cb052404c800905362072068c009053638ba063d21513c102460489215151a082406380d0815f002405740e3a42a4b3467c8a84815b17ec06d8d26807b11c400a8021015a20c42e18d4b145d00b6031817900622eb45d3815f005e15dc076917f017a29b2013c027002e00b401e80050012459c2c89239067a0394a3e806101c50396004916704220f8c038841d001208448b380e507c601c4204805f004a002407a8e7f05ce20ca07ac1ad2141039602f82e90049038600f8a06807b108400b802d001231c4147803d13e903662c88144807b00b400b8027084200f4007833d000a00940b492bd0b22038a01ec425001e05d40708025257a042c6ef8901195e382a013c0170012240c00b802d01ee005c016800905321084638401781b200f40168027002e03e2071c745002a18c490a8112816b00247c48de481130224a19406f801244e201ec02d01ca01bc004803c80df03940048421190900b607180b501c6043403780f52b2600240bf802d0a3649845ce8b9b0a024262016c17f08660904002821b0e861a0c2298e0d036a2a040168b9d03362fec282885119ba3bec40f8f21108a1c542ef80bd09d2079474f402d8a2a00b2071c10d242a038c0bf91c704da046c08c8a80823705fc28d92610282046a071d215021a086c0e192cd173501be10d806f02fe471c13680e30a3649840a0812702560b3c1b8824302e654a2093c06f02820a6408dc241043648445c18b9d24761fac42c942881c7038c9088a8081c7043407181198436482c28690a6821b484409540f582fe471c002868301ca4844095852b021a214403787e501ea03e426a410d82fe471c072833d04da086c0028683242a04ac12095bb1022215442888530e2e22543f287cb21a20a7c2298c9501eb09b41b581cb246211ac01240e5804e05d415582a1000a122c18481890322063c0e480251926039403080750b22064a072c085084209ec072800100ee0744077c2e71eb90396706834706a611a45c1408580120e8c85581d114c901e60048a64804f4e6c002c027061e0012038c00923ae416202fc00920020a6c747402b8012397c14d8f24804f009c0c6807901b1009e0158027000a00240868211129e1a7434a825a80570634013800500e2002406c830b05560ab4072807900561d3c10b8ad30b72) (q (ReplayFast.packedGroup 6 0x8cc0a2802b236e0de45ee4015807a0284004804b002a00941af803f0aba05d40db83db023a06740b082a100ee04cc0e88cad029e13947b48425009a3dba00ac04b002a003c3f38024802b0054025803d088e000c00680a1046603541db91b7146200940f78a2a8097002401e800d120500a61c38ae9114a2c0a00cc025058a44bc014401781e6095a002c18f00320014004800f0292026ca198016803305240078009000a00340d88125067a47a40c681e703b602d48628019035e0dbc361873d266e05440ab81bd0bfa06541558c830eae32fa00bc1490012001400683db004a068c0d783eb07d215c400b95272091005e0a488af022a28d4029830b099e331c8ff91a908ad002e22690c51f5205b43614005800a063406d817e800b00240a4800b278222bc26a804b03c61a5434e800f0e061a0c012830b031a00142af80532092013c02c87270bf646a46248271044e005c0004059822e10b439840538e6a294a002c683000a06c40928151218a1b0c39e9336809f07a40348fb2809713543418005004a011c21092731a46053402581492606002c088804f070607a46d288f1081206a2027d5e10a7a14fc8ec818d032a19e405c8fb2808300f401bc1b108e20b6a01ac407086100ce01a83db006600f401b84f1004900f6013818c806f00cc2048061006a00942b7841d0d1e016432e84230c5e324c01b8931026a0d5475a82e11e0900de06c935a806b107c2108033007e01dc000841d081201841848075004a33ac17382f30f5e20b401a903b0d7a1bcc0eb9024806b1a3c2b7865d25e618647ea8fdb0a6e3f5a019c3db011e2d9c0c6802700630b6c0d8402f801201a2016c2e71c1500ae0a282b3236e2e92006c033001a00ac004802d0e9e000c2128ad2805b00cc006802b013200c40178035005a005410683590e920bec0458a1a806b00340168037018d00ae00483eb2aba00d40168033001a013c0158031002a00dc223814a806b00cc006804f005600c412583db0d06130c3a780830036000c18586950292029406f931a80670fac01a80330012018c018818d05420f6c01e80530082418c033884880a706341508063006600d401e800907b638bc4a794331caa15fc6f2833b139a0092020c041001212b40298eeb004a281c8aa4053831a002425682ad004a0cec1948f650b1e0ba432d8f9280830024aae818d054203048ee8683059a0ab4029403d807e02bc00040358066018c0c682a100120f6c210955d007a00fc0009019006a3dca01ec3db0012063401984210062003c0208f7d1dd621242bf82e71f260ddc1b78f65007a32ca020c421001e09ec1ed8009031a0a84019955d006201048318e511e9601442bf839d21520d3c1324041831a0a84004857b008238bc1d580a310021a0c6ba83108083003c0c682a100124c7406087bf0fae1a0c40487af11220964629837706de0c4401ec2d103d602dc1724035873a4c72019c035053600f401983eb1ce500ce0c680350536158c01e8041055a00cc018800907b60fac6e0915b01821a0c029c29306de0c44194827f0c9e10d2020c00907d60b3201ec28f0ac600cc01a818d05420f6c210800f04f6010401e8fb11bee03040e88683005901060078421031a00241fb82ad063206e47af8024806700d4031829b006639c42108f688067018c000803500660a6c004803f0aba00c40c682a107b64c7406087d70d061ebc12c831100a6108402082c280a70fac74b4041831a0ab421081c5260e01dc14994191f3201ec9608862807b063403e8376806b00f42b48063031a0a8414d828f0082014c037817d1cda0ab401a8329140e163c73782e90cb639ea01ac18d054205f414d803504b235541f48e7480df0094033c18d001212e41568329140e163c10382e90cb601ba029c03f02fa01e2020c03d00c6063415083db008200fc0be8d9d038a01dc2bf94331ee90106147803d006a15a40c682a107b6224440083770fae01f4020930b0b2a0fa47da404187b615a401e889110021d64147829b1eae0fa47aa805300ce45fa01ec56907b60a6c020828f00e60eac40087d7007901f605b80b103be46ac18c82ab0382168a01ec06300020dbc1bb8063000200c40c682a1088e0194238802f007a039c3c08793030205440ab81550c6609941558de880e70a6c6e68db907d2016c6e1406387d2002402784212aba0cf40c682a100c636040f081c500820a646f28e351be60bb49c24063809e108414b83db0532018a033c579006a0f6c79880a30e8a0bea031c0092aba0cf40c682a100c6418c7c8907700820a2c9858fcd0fae07143d785c905da0962031c0092aba0cf40318f7d029e3e1c02081c51dd60bb42bf82590f5e1edc3d887590ee61d7407440638012063415080c1263a1f5c3d787bf0ee6477c3a1803304b2194c6c982ef05da08e40078f2f2792514a027c297067a0634150800907b60e8c49d8a650ba2030498e91df0e861efc3eb88090f5e0fac1f48c8f008607446c9864506ca08e475c8121293e514a018c4c902ea0634150800907b6019c027829300c6023c1228eff004a0dbc1488093007e0b1437980010062074411f8d9c809f05d4006804f0049019e262818f03120644031800d031a11a415580db00e6035c0d3806702ea0a8400483db07d615c413d860b030e047c091921100fa) (ReplayFast.packedGroup 6 0x2c2d384f100ee1af437982f3083a40ec0eb851e80230024005818d0022011c08a8335000a0cec18b88e30e3e35ac421865906de023c0f38791062100460c682a1001203cc012801500220bdc00c847500360bcc84f401b9cce3ba40ff828d141500660c682a1002a00441808009003600640b5947d28920aac32680f4803342ac00480170f5e1f5c00c401b831a0a8400a8009004a0bcc41982f32156002400b87af0fae004e6ef931d1dc900468558009004a004c91c80170f5e436c008909f05e6399c7a58cb91de9004685580092472005c3d787d7002200667c7931d1c9500463d787d721b6002401282f300223bcc65c93592635005600583eb0056002c1f580cf00270c8437a401185e63d0a005c18d0542004400480130016009c1ed800d002a18bc3e094f51b2a006418886990d26097c6be401982ea0afc22a80850bc9005601280091206003c22e400b802644bc01280092aba0634008800b002a1f049ab8a7504f6095c3db880900320c3c32d84d903f61adc49882ab055a04d42d18077082600c43a583db15e23dac36680288033004c008818d225e002c00a94f5003a1f04317802500125574188801b19661a643498cf7154a097c33c83d91f5a0fb4aca8034802b00940048019000a003c90281472a86153417788250075002e00980250022002c18780150f82007c01883db0ece050c1768028806318bc6ca82bf004308d4018401f8026005453a935700160634008848b055608aca1940158016004c01280092aba0634008801f000a003c9688661011e323c189854b0c6e095c97686b1065a0ac401080a90ece0052005c013004a0044188801b006e00143e0800b07b61d9c0a182ef20b500de008818d00260c4400d912f004a0024aae82a104f6007c12b862f19661a6434987af1b2a12f412f87d7006e0f6c3b38042806f009402086ff1f59005648a8142802700240c6801105ee0c2c1848013002a009c006803f0cb613641258149006e321421281b2806f0aac3d2401586120c2c004818d05420054002800f006e0f6caae8c8f04ae1ebc3eb804a802b0c2418580092aba0634150827b04ae1ebc3eb8015006e0f6c025d52700850056185830909aa0f6c00a943309b21c3ca938028802b0c24185801109aa0f6c01295270ec5004e008800905ee063418583090096004c04c8027001a00fc1f683b708e210940a2865b09b219ec2758015236e111c54c4013802617941d185a914c900fe0128009007e003c481403f89e21d8c0008077007e18941798f7480970094004955d031a0a84008803707b61d9c0a182ed005200140078c8f04ae1ebc3eb80439ef208ec82b40418ece56540a1401f803e1d9c3b1403b8e42416a01ac077026a04c48098487204d00a676f8f23054a376200fc4f1260e021c00040138086025a008c01f022a28d4007800900521f0433092d1225e151c2a58321031a471c0408011002600ec0fa90fd006900ee002802506ee05243f6917107b20fb4719803d090900a600f8005001255740078c8f06120c2c01583db07da0edc01d82a10676471c0a491e901fa15c491c825703621ebc01490db199a44b423c831302820f1c2f8859b04ee3f3c7ad82a51c0100ee00f800500560fb41848301010205241fe855e80570c2c184804080431ebc86d803a803f008400f802b0cb500ee63889731a8227d2015c02101c200ac317833d0d060c2c34c94f51f4a2a9400e859322f600f41ae8e332a4e00ec04c867900dd00ee719822c8057008400f94328043012c004805101320cf40b486790076014ca93806f07da1094488802b004204dc91a837710860662010c145143a28ac9a58020805705a433c8099076e009411e943d0055014e1ed803d084a24449ff403b804a002402c806700c6017401d82a480a3012c04c833d02d219e4028806f00a60192037c21b007a0bd457a934b15c9014602581690cf20f6c0bf404b80de0f6c028800900e6012c91c818d140e51f4190808d0dea4614156923106060c04066843080e701bc1ed805300a1012e025876680df01bc01e952700a101be01e8051004a01bc415926700e60f8c7a04073818a4ffa037c90f00de0f8c9ff92e71c6d01be9ff92e72ab5019e02c882505e63c7a028c05100ca0f6c012805900ba018c03882a480cb0f6c0128059001a018c152805c80a300f402840639efe0bcc76f4051804a017413d805900c60bcc0288f7e80c7009402e80591dbe09ec028c051038e05da02ccdd905e638c2029c00d2a4d013e34780030595012e1b187210dad01260778076808b01141768f98808b141c03b4015802a00f400681b7031a011426e83b1014208cc1f68425088e0edc4889211005501162fb95f4802b000c01e800d07b600240db80150de2007c3728045031a0a841b6804b02ea0c2402783ed09da323c03f8b0906ce09f4155862920e20b1c34086b102de012413c404f803e1bc42b7804d2b8e0d9c13f8202809b084c10f878522d9012e1b6818d0dca007c3788003001a092c18888610cfa03ac4a9839b060a012c94f83ec8097063461681ab161206f2022c0150dca007c3788003007a00340db804b087e0634188886106da19f4022917c809706dc00a86e5003e1bf43788003007a0034012816106120db48b680452b8e0fb40c2844700ca0edc163856d0142))) (q (ReplayFast.packedGroup 5 0x343eb800b259e004a00cc02500060004007818d054200140058f5f054a00f4006918c800b09ec00583db07c600f40698f5e8003000c012800b00420064000801705c200147054019804a002c00c800511fa006400280250062008e00594ef07c60b847f24019804a002c0228c930036008c1f18019054900860018011004200b4019802f00120014108402f8012008401780052a4e38a2019c0090022000c010802d005e0014004955d0066459ca9390568067323c004803300e21b3440585950f723e346808e768067549c1528f78805f00141ed80691c6500b60fa86fd012900860048025001600840158027005e1c84016402f804a00bc00e4027801606fa010c027004a002c95e810b0041009e012800b164a00bc013800d00660a94a938f5e8067002ca939196804f1a6c64780092aba002c01e82570f6e1dcc2688c8f004a05d49e3865300d2009a017cb25004a00541ed802e802b002c0e64003884200940058003002a2fd40088003002a008c73f83db00630024012800b120600c415288fc8063002c7b682e11ec5008e012800b203d006e005801b05da067a00dc00b00910056008856f0016005473f80470046006c9818149069204440f38383040600c42c991168063111c15780fa8037006c00ac003004a005400e402d9b6e0b9c6de402b80164a02014c00b1bd6374a00ac01500060082013c00b1dc20b9c7b0402180120094005802110660b9c02f4021804a002c95e82a525a500560018011004a0f6c73f80150039007e0058182803b002c0168dde802b0f6c01e832307b600f418780610041000e00880250016001434d8ef90006324c01980150033003401e4015804a001400b855d0d36002c77c8175215651043db877b054a171401c8007083a005405582ed16e5005e005800105da0b846ea40038022013c001854b0c5250cc4a983eb0d36022403595508023004400b800f001203cc012800b027209ec8808c1300da308459182e9088a3b6a00bc0250012004400c8005031a0a8400b800b217a01c48b3805f23ba414a00bc0250012004400c8005191e005c3db8809001203cc012800b217a53c444883e3122620aa00cc00b027223540368c2116460ba43908e5a80231084012800b002200640028d3a8033004400d801123d200140048025081203d417480188037063400280470016062c047837706da0dcc02695c68033002c7fa9097107a075c8004011804a002c09c800911aa01b41748e5b0812107478081d71e09002e008842100150046008862f0006002a00ac0771cae172c773400386d2000c94f40118022002c00a814d08ba009200ac009004a) (q (ReplayFast.packedGroup 3 0x1c0078016800f00940058007001e324a003c025000e003c012800b00360a9401e800d203d001e00583db07c6008c3818044800b000400480032aba0044012800b001e09ec0c682a1000a007c014802b004e15ec02d8395081e004ca93888908c6364440088090b8218043eb880d0f56437c13382c10cca001c02b80551c120bf41fd92ef0fc1004e01283db007a00740d8869b0b2223b2002c001001e000c0088025001600148cb80132a4e0094005800f007a003495e4013804a002c8cb83db002a00f495e93ff0d362c940dd8738800b00040c682a10006003c13d80092aba009400280192a4e1b3401e88010b2a) (ReplayFast.packedGroup 0 0x2200940018001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36221 : (runProg 6 (evenMask 217) (s36221,get4 s36221 0) p36221).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1_H3_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4267 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4523 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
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
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6249 := (m.poolC false [18, 29] [30] 0 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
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
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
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
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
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
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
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
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h44 h48 h84 h86 h88 h90 h92 h96 h102 h104 h106 h112
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u82 := (R u18 Z864 18)
  have u20 := (R u84 Z970 84)
  have u83 := (R u92 (R u88 (R u84 Z1001 84) 88) 92)
  have u68 := (R u92 (R u88 (R u84 Z1013 84) 88) 92)
  have u116 := (R u92 (R u88 (R u84 Z1014 84) 88) 92)
  have u24 := (R u88 Z1182 88)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36221 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z7625 u44 44),(R u1 Z3 1)⟩,⟨Z722,(R Z4967 u90 90),Z722,Z722⟩,⟨(R u102 Z1899 102),Z5930,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2860,(R Z6792 u68 68),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z211 1),Z3830,(R Z7812 u116 116),(R u1 Z211 1)⟩,⟨(R Z1070 u86 86),(R Z5138 u96 96),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2142,Z6126,Z2142,Z2142⟩,⟨Z3068,Z6937,Z3068,Z3068⟩⟩,⟨⟨(R u1 Z411 1),(R Z4267 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u92 Z1370 92),(R Z5381 u86 86),(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u48 Z2349 48),Z6428,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3224,Z7099,Z3224,Z3224⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),Z4741,(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5633 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2610 49),(R Z6656 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3394,(R Z7364 u83 83),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3670,Z7704,(R u65 Z28 65)⟩,⟨(R u79 Z749 79),(R Z5007 u96 96),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z5990 u68 68),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u49 Z2927 49),(R (R Z6836 u68 68) u116 116),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z261,Z3873,(R Z7848 u44 44),Z261⟩,⟨Z1129,(R Z5176 u106 106),Z1129,Z1129⟩,⟨(R (R Z2210 u44 44) u47 47),Z6164,(R (R Z2210 u44 44) u47 47),(R (R Z2210 u44 44) u47 47)⟩,⟨Z3124,(R Z6989 u116 116),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4378 u90 90) u96 96),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1478,(R Z5429 u90 90),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6514 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3251 127),Z7133,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4792 u86 86) u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5715 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2712 49),(R Z6692 u116 116),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3458,Z7438,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3722,Z7732,(R u18 (R u1 Z45 1) 18)⟩,⟨(R u48 (R u15 Z767 15) 48),Z5050,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u104 Z2010 104),Z6032,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z2971,(R Z6870 u68 68),Z2971,Z2971⟩⟩,⟨⟨(R u15 Z308 15),Z4002,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1239,(R (R (R Z5333 u86 86) u90 90) u106 106),Z1239,Z1239⟩,⟨Z2241,(R (R Z6274 u44 44) u83 83),Z2241,Z2241⟩,⟨(R u127 Z3166 127),Z7023,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z486,(R Z4522 u96 96),Z486,Z486⟩,⟨Z1502,(R (R Z5521 u90 90) u96 96),Z1502,Z1502⟩,⟨(R u113 Z2527 113),(R Z6550 u44 44),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),(R (R Z7164 u44 44) u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z684,(R Z4856 u96 96),Z684,Z684⟩,⟨Z1789,(R Z5744 u96 96),Z1789,Z1789⟩,⟨Z2757,(R Z6721 u68 68),Z2757,Z2757⟩,⟨Z3506,(R Z7479 u44 44),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u83 83),Z3767,Z7765,(R (R Z139 u68 68) u83 83)⟩,⟨Z936,(R (R Z5104 u90 90) u96 96),Z936,Z936⟩,⟨Z2090,(R Z6084 u44 44),Z2090,Z2090⟩,⟨(R (R Z3017 u90 90) u106 106),Z6895,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨Z354,(R Z4134 u90 90),Z354,Z354⟩,⟨(R u18 Z1293 18),(R Z5361 u86 86),(R u18 Z1293 18),(R u18 Z1293 18)⟩,⟨Z2312,Z6328,Z2312,Z2312⟩,⟨Z3208,(R Z7059 u83 83),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z539 79),Z4558,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1518,(R Z5548 u90 90),Z1518,Z1518⟩,⟨(R u49 Z2547 49),Z6594,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3323,(R Z7323 u83 83),Z3323,Z3323⟩⟩,⟨⟨Z706,(R Z4910 u96 96),Z706,Z706⟩,⟨Z1828,(R Z5838 u106 106),Z1828,Z1828⟩,⟨(R u63 Z2811 63),(R Z6744 u68 68),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3578,Z7587,Z3578,Z3578⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z7630 u116 116),(R u1 Z9 1)⟩,⟨(R u15 Z728 15),(R (R Z4972 u90 90) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z5954 u68 68),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6810 u68 68),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z225 65),Z3843,(R (R Z7834 u44 44) u116 116),(R u65 Z225 65)⟩,⟨Z1075,(R Z5143 u96 96),Z1075,Z1075⟩,⟨Z2146,Z6136,Z2146,Z2146⟩,⟨(R (R Z3094 u28 28) u44 44),Z6944,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z421 1),(R Z4282 u86 86),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u92 (R u84 Z1428 84) 92),(R (R Z5398 u86 86) u106 106),(R u92 (R u84 Z1428 84) 92),(R u92 (R u84 Z1428 84) 92)⟩,⟨Z2358,Z6436,Z2358,Z2358⟩,⟨Z3228,Z7105,Z3228,Z3228⟩⟩,⟨⟨(R u92 Z601 92),Z4748,(R u92 Z601 92),(R u92 Z601 92)⟩,⟨(R (R Z1627 u24 24) u28 28),(R Z5658 u96 96),(R (R Z1627 u24 24) u28 28),(R (R Z1627 u24 24) u28 28)⟩,⟨Z2652,Z6666,Z2652,Z2652⟩,⟨Z3412,(R Z7387 u83 83),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3686,Z7719,(R u65 Z32 65)⟩,⟨(R u79 Z753 79),(R Z5014 u106 106),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 Z1967 102),(R Z6008 u68 68),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u113 Z2940 113),(R (R Z6843 u44 44) u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z271 u38 38),Z3879,(R Z7852 u116 116),(R Z271 u38 38)⟩,⟨(R Z1154 u24 24),(R (R Z5313 u86 86) u90 90),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2217,(R Z6242 u83 83),Z2217,Z2217⟩,⟨(R u63 Z3137 63),Z6995,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z463,(R Z4419 u90 90),Z463,Z463⟩,⟨Z1482,(R Z5454 u96 96),Z1482,Z1482⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),(R Z6521 u116 116),(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨(R u127 Z3255 127),(R Z7140 u44 44),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4819 u90 90) u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1734 u38 38),(R Z5727 u96 96),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u113 Z2727 113),Z6700,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3464,Z7442,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u82 82),Z3737,(R Z7743 u44 44),(R (R Z87 u68 68) u82 82)⟩,⟨(R u79 Z789 79),(R Z5076 u86 86),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6044,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨Z2984,(R (R Z6876 u44 44) u68 68),Z2984,Z2984⟩⟩,⟨⟨(R u15 Z318 15),Z4018,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1248,(R (R Z5338 u86 86) u90 90),Z1248,Z1248⟩,⟨Z2288,(R (R Z6282 u83 83) u116 116),Z2288,Z2288⟩,⟨Z3183,(R (R Z7028 u44 44) u116 116),Z3183,Z3183⟩⟩,⟨⟨(R (R Z508 u90 90) u106 106),(R (R Z4527 u96 96) u106 106),(R (R Z508 u90 90) u106 106),(R (R Z508 u90 90) u106 106)⟩,⟨Z1506,(R Z5530 u90 90),Z1506,Z1506⟩,⟨(R u113 Z2533 113),(R Z6558 u116 116),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7169,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨Z690,Z4863,Z690,Z690⟩,⟨Z1800,(R Z5751 u96 96),Z1800,Z1800⟩,⟨Z2775,(R (R Z6726 u44 44) u68 68),Z2775,Z2775⟩,⟨Z3524,Z7484,Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z159,Z3794,(R Z7771 u44 44),Z159⟩,⟨(R (R Z940 u17 17) u20 20),(R Z5110 u90 90),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2104,(R Z6092 u116 116),Z2104,Z2104⟩,⟨(R u63 Z3025 63),Z6899,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4148 u96 96),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u18 Z1297 18),(R (R (R Z5366 u86 86) u96 96) u106 106),(R u18 Z1297 18),(R u18 Z1297 18)⟩,⟨(R Z2319 u47 47),(R Z6338 u116 116),(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3212,(R (R Z7065 u83 83) u116 116),Z3212,Z3212⟩⟩,⟨⟨(R u79 Z550 79),(R Z4652 u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1525,(R Z5564 u90 90),Z1525,Z1525⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6608,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3327,(R Z7343 u83 83),Z3327,Z3327⟩⟩,⟨⟨Z710,Z4918,Z710,Z710⟩,⟨(R u104 Z1849 104),(R Z5845 u106 106),(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨(R u63 Z2821 63),(R (R Z6764 u68 68) u83 83),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3594,(R Z7594 u116 116),Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3645,Z7691,(R u65 Z19 65)⟩,⟨(R (R u15 Z741 15) u47 47),Z4988,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u102 Z1955 102),(R (R Z5966 u68 68) u83 83),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z6816 u68 68),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z237 65),Z3854,Z7839,(R u65 Z237 65)⟩,⟨Z1084,(R Z5150 u106 106),Z1084,Z1084⟩,⟨Z2156,Z6148,Z2156,Z2156⟩,⟨Z3100,Z6967,Z3100,Z3100⟩⟩,⟨⟨(R u65 Z434 65),(R Z4302 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u92 (R Z1443 u90 90) 92) u96 96),(R Z5405 u86 86),(R (R u92 (R Z1443 u90 90) 92) u96 96),(R (R u92 (R Z1443 u90 90) 92) u96 96)⟩,⟨Z2367,Z6444,Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R Z7123 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u92 Z610 92),(R Z4754 u90 90),(R u92 Z610 92),(R u92 Z610 92)⟩,⟨(R (R Z1631 u24 24) u28 28),Z5671,(R (R Z1631 u24 24) u28 28),(R (R Z1631 u24 24) u28 28)⟩,⟨Z2664,(R Z6674 u44 44),Z2664,Z2664⟩,⟨Z3432,(R (R Z7395 u83 83) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,(R (R Z7724 u44 44) u116 116),(R u1 Z37 1)⟩,⟨(R u15 Z759 15),Z5034,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u102 Z1975 102),(R Z6016 u68 68),(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u113 Z2952 113),(R Z6847 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u102 Z282 102),Z3884,(R u102 Z282 102),(R u102 Z282 102)⟩,⟨(R Z1181 u83 83),(R Z5317 u86 86),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨Z2224,(R Z6252 u83 83),Z2224,Z2224⟩,⟨(R u127 Z3151 127),Z6999,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z475,(R Z4470 u96 96),Z475,Z475⟩,⟨Z1493,(R Z5462 u96 96),Z1493,Z1493⟩,⟨(R u49 Z2510 49),Z6528,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3259 127),Z7144,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4838 u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u102 Z1751 102),(R (R Z5732 u96 96) u106 106),(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2738 113),(R Z6708 u116 116),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3489,(R Z7450 u116 116),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R Z7756 u116 116),(R u1 Z91 1)⟩,⟨(R u18 Z882 18),(R Z5083 u86 86),(R u18 Z882 18),(R u18 Z882 18)⟩,⟨(R u104 (R u102 Z2068 102) 104),Z6062,(R u104 (R u102 Z2068 102) 104),(R u104 (R u102 Z2068 102) 104)⟩,⟨Z2990,(R (R Z6881 u68 68) u116 116),Z2990,Z2990⟩⟩,⟨⟨(R u79 Z335 79),Z4046,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,(R Z5342 u86 86),Z1273,Z1273⟩,⟨(R Z2292 u106 106),(R Z6290 u83 83),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3194,Z7032,Z3194,Z3194⟩⟩,⟨⟨Z512,(R Z4534 u96 96),Z512,Z512⟩,⟨Z1510,(R (R (R Z5535 u90 90) u96 96) u106 106),Z1510,Z1510⟩,⟨(R u113 Z2538 113),Z6566,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3292 127),(R Z7296 u83 83),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z694,(R Z4887 u106 106),Z694,Z694⟩,⟨Z1812,(R Z5771 u106 106),Z1812,Z1812⟩,⟨(R Z2779 u38 38),(R Z6730 u68 68),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3540,Z7488,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),Z3811,(R Z7789 u44 44),(R Z167 u20 20)⟩,⟨Z1037,(R Z5116 u96 96),Z1037,Z1037⟩,⟨Z2125,Z6100,Z2125,Z2125⟩,⟨(R u127 Z3049 127),(R Z6921 u83 83),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4178,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1307,(R (R Z5371 u86 86) u96 96),Z1307,Z1307⟩,⟨Z2340,Z6346,Z2340,Z2340⟩,⟨Z3216,Z7071,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z557 79),Z4726,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5571 u90 90) u106 106),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R (R Z2593 u82 82) u116 116),Z6616,(R (R Z2593 u82 82) u116 116),(R (R Z2593 u82 82) u116 116)⟩,⟨Z3353,(R (R Z7350 u83 83) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z714,(R (R Z4941 u86 86) u96 96),Z714,Z714⟩,⟨Z1885,Z5854,Z1885,Z1885⟩,⟨(R u127 Z2840 127),(R (R Z6773 u68 68) u83 83),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3613,(R Z7602 u116 116),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3661,Z7695,(R u65 Z23 65)⟩,⟨(R u79 Z745 79),(R Z5002 u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u102 Z1959 102),(R Z5978 u68 68),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨Z2912,(R Z6831 u68 68),Z2912,Z2912⟩⟩,⟨⟨Z247,Z3863,(R Z7844 u44 44),Z247⟩,⟨(R u18 Z1094 18),(R Z5165 u106 106),(R u18 Z1094 18),(R u18 Z1094 18)⟩,⟨(R Z2160 u44 44),Z6156,(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u92 Z3110 92),Z6984,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4315 u90 90),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1465,(R Z5419 u90 90),Z1465,Z1465⟩,⟨Z2384,Z6496,Z2384,Z2384⟩,⟨(R u63 (R Z3247 u47 47) 63),Z7127,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4785 u86 86) u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5709 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2673 u20 20),(R Z6684 u44 44),(R Z2673 u20 20),(R Z2673 u20 20)⟩,⟨Z3439,Z7422,Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3710,Z7728,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z763 15),(R Z5040 u106 106),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2004 104),(R Z6024 u68 68),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u113 Z2958 113),(R (R Z6858 u44 44) u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z294 u86 86),(R Z3911 u86 86),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z5328 u86 86) u90 90),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2236,(R Z6260 u83 83),Z2236,Z2236⟩,⟨(R u127 Z3162 127),Z7007,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z481,Z4502,Z481,Z481⟩,⟨Z1497,(R (R Z5510 u90 90) u96 96),Z1497,Z1497⟩,⟨(R u49 Z2518 49),Z6538,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,Z7159,Z3264,Z3264⟩⟩,⟨⟨Z678,(R Z4851 u96 96),Z678,Z678⟩,⟨Z1770,(R (R Z5737 u96 96) u106 106),Z1770,Z1770⟩,⟨(R u113 Z2745 113),(R (R Z6715 u68 68) u83 83),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3496,(R Z7465 u116 116),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3762,(R Z7761 u44 44),(R u1 Z103 1)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u20 20),(R Z5091 u96 96),(R (R u18 (R Z888 u17 17) 18) u20 20),(R (R u18 (R Z888 u17 17) 18) u20 20)⟩,⟨Z2083,Z6072,Z2083,Z2083⟩,⟨(R Z3013 u90 90),Z6886,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4080 u96 96),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1283 u90 90),(R Z5353 u86 86),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2300,Z6310,Z2300,Z2300⟩,⟨Z3198,Z7036,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z519 15),(R Z4546 u96 96),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1514,(R (R Z5540 u90 90) u96 96),Z1514,Z1514⟩,⟨(R u49 Z2543 49),(R Z6584 u44 44),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3318,(R Z7305 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z702,Z4901,Z702,Z702⟩,⟨Z1817,Z5788,Z1817,Z1817⟩,⟨(R u102 Z2796 102),(R Z6738 u68 68),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3570,(R Z7583 u44 44),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3823,(R Z7795 u116 116),(R u1 Z200 1)⟩,⟨(R Z1046 u17 17),(R Z5131 u106 106),(R Z1046 u17 17),(R Z1046 u17 17)⟩,⟨(R Z2133 u106 106),Z6112,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3057 127),(R Z6930 u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),(R (R Z4259 u86 86) u90 90),(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨Z1355,(R Z5376 u86 86),Z1355,Z1355⟩,⟨Z2344,Z6412,Z2344,Z2344⟩,⟨Z3220,Z7081,Z3220,Z3220⟩⟩,⟨⟨Z576,(R Z4737 u90 90),Z576,Z576⟩,⟨Z1553,(R Z5591 u106 106),Z1553,Z1553⟩,⟨(R u49 Z2597 49),Z6624,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3375,(R (R Z7357 u44 44) u83 83),Z3375,Z3375⟩⟩,⟨⟨Z718,(R Z4947 u86 86),Z718,Z718⟩,⟨(R Z1893 u38 38),(R Z5890 u83 83),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6784 u68 68),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3617,(R Z7618 u44 44),Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z7626 u44 44),(R u1 Z4 1)⟩,⟨Z723,(R (R Z4968 u90 90) u96 96),Z723,Z723⟩,⟨(R u102 Z1905 102),(R Z5934 u44 44),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2870,(R Z6807 u68 68),Z2870,Z2870⟩⟩,⟨⟨(R u1 Z212 1),Z3831,(R Z7815 u116 116),(R u1 Z212 1)⟩,⟨(R Z1071 u86 86),(R Z5140 u96 96),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2143,Z6128,Z2143,Z2143⟩,⟨Z3071,(R Z6941 u44 44),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4270 u86 86) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1371 92),(R (R Z5390 u86 86) u106 106),(R u92 Z1371 92),(R u92 Z1371 92)⟩,⟨(R u48 Z2351 48),(R Z6430 u44 44),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3225,(R Z7102 u44 44),Z3225,Z3225⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z4744 u106 106),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5653 u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),Z6658,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3395,(R (R Z7365 u44 44) u83 83),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3680,(R Z7709 u116 116),(R u65 Z29 65)⟩,⟨(R u79 Z750 79),(R Z5009 u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),(R Z5992 u68 68),(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u49 Z2929 49),(R Z6837 u68 68),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z268,Z3874,(R Z7849 u116 116),Z268⟩,⟨Z1141,(R Z5177 u106 106),Z1141,Z1141⟩,⟨(R (R Z2212 u44 44) u47 47),Z6166,(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u63 Z3127 63),Z6990,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z455,(R (R Z4379 u90 90) u96 96),Z455,Z455⟩,⟨Z1479,(R Z5430 u90 90),Z1479,Z1479⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6516 u44 44),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3252 127),(R Z7134 u116 116),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4802 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5716 u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2717 49),Z6694,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3460,(R Z7439 u44 44),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3724,(R Z7736 u44 44),(R u65 Z66 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z5054,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z2015,(R Z6038 u83 83),Z2015,Z2015⟩,⟨Z2977,(R Z6873 u68 68),Z2977,Z2977⟩⟩,⟨⟨(R u15 Z309 15),(R Z4006 u96 96),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1241,(R (R Z5334 u86 86) u90 90),Z1241,Z1241⟩,⟨Z2276,(R (R Z6276 u44 44) u83 83),Z2276,Z2276⟩,⟨Z3175,(R Z7024 u116 116),Z3175,Z3175⟩⟩,⟨⟨Z496,(R Z4523 u96 96),Z496,Z496⟩,⟨Z1503,(R Z5522 u90 90),Z1503,Z1503⟩,⟨(R u113 Z2529 113),(R Z6552 u44 44),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3269 63),(R Z7165 u44 44),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z686,(R Z4857 u96 96),Z686,Z686⟩,⟨Z1796,(R Z5745 u96 96),Z1796,Z1796⟩,⟨Z2768,(R Z6722 u68 68),Z2768,Z2768⟩,⟨Z3517,(R (R Z7480 u44 44) u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z146,Z3773,(R Z7766 u116 116),Z146⟩,⟨Z937,(R Z5105 u90 90),Z937,Z937⟩,⟨Z2095,Z6086,Z2095,Z2095⟩,⟨Z3018,(R Z6896 u44 44),Z3018,Z3018⟩⟩,⟨⟨Z364,Z4142,Z364,Z364⟩,⟨Z1294,(R Z5362 u86 86),Z1294,Z1294⟩,⟨Z2313,(R Z6330 u44 44),Z2313,Z2313⟩,⟨Z3209,(R Z7062 u83 83),Z3209,Z3209⟩⟩,⟨⟨(R u79 Z543 79),Z4583,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1519,(R Z5549 u90 90),Z1519,Z1519⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6596,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3324,(R (R Z7327 u44 44) u83 83),Z3324,Z3324⟩⟩,⟨⟨Z707,Z4911,Z707,Z707⟩,⟨Z1834,(R Z5840 u106 106),Z1834,Z1834⟩,⟨(R u63 Z2814 63),(R (R Z6745 u68 68) u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3579,Z7588,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R Z7631 u116 116),(R u1 Z11 1)⟩,⟨(R u15 Z731 15),(R Z4974 u90 90),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z5956 u68 68),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6813 u44 44) u68 68),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R Z7835 u44 44),(R u65 Z226 65)⟩,⟨(R u18 Z1081 18),(R Z5145 u96 96),(R u18 Z1081 18),(R u18 Z1081 18)⟩,⟨Z2153,Z6138,Z2153,Z2153⟩,⟨(R (R Z3095 u28 28) u44 44),Z6945,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4286 u86 86) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u92 (R u84 Z1429 84) 92),(R (R Z5400 u86 86) u106 106),(R u92 (R u84 Z1429 84) 92),(R u92 (R u84 Z1429 84) 92)⟩,⟨(R u48 Z2360 48),(R Z6438 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3229,Z7106,Z3229,Z3229⟩⟩,⟨⟨(R u92 Z603 92),Z4749,(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R (R Z1628 u24 24) u28 28),(R Z5660 u96 96),(R (R Z1628 u24 24) u28 28),(R (R Z1628 u24 24) u28 28)⟩,⟨Z2655,Z6668,Z2655,Z2655⟩,⟨Z3417,(R (R (R Z7389 u44 44) u83 83) u116 116),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3688,(R Z7720 u116 116),(R u65 Z34 65)⟩,⟨(R u79 Z754 79),(R Z5029 u106 106),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 Z1968 102),(R (R Z6010 u44 44) u68 68),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u113 Z2943 113),(R Z6844 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z272 u38 38),Z3880,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R u88 Z1158 88),(R Z5314 u86 86),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2218,(R Z6244 u83 83),Z2218,Z2218⟩,⟨(R u63 Z3138 63),(R Z6996 u44 44),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z466,(R Z4426 u96 96),Z466,Z466⟩,⟨Z1483,(R Z5456 u96 96),Z1483,Z1483⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),(R Z6522 u116 116),(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨(R u127 Z3256 127),Z7141,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),(R Z4820 u90 90),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1735 u38 38),(R Z5729 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6702 u116 116),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3465,Z7443,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z88,Z3741,(R Z7745 u116 116),Z88⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5077 u86 86) u96 96),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6050,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨Z2986,(R (R Z6877 u44 44) u68 68),Z2986,Z2986⟩⟩,⟨⟨(R u15 Z320 15),(R Z4022 u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R Z1257 u17 17),(R (R Z5339 u86 86) u90 90),(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨(R (R Z2289 u106 106) u112 112),(R (R Z6284 u83 83) u116 116),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3188,(R Z7029 u44 44),Z3188,Z3188⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),(R (R Z4528 u96 96) u106 106),(R (R Z509 u90 90) u106 106),(R (R Z509 u90 90) u106 106)⟩,⟨Z1507,(R Z5531 u90 90),Z1507,Z1507⟩,⟨(R u113 Z2534 113),(R Z6560 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3273 63),(R Z7170 u116 116),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z691,Z4866,Z691,Z691⟩,⟨Z1808,(R Z5752 u96 96),Z1808,Z1808⟩,⟨(R Z2776 u38 38),(R Z6727 u68 68),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3528,Z7485,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3799,(R Z7782 u44 44),(R Z162 u20 20)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z5112 u90 90),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2107,Z6094,Z2107,Z2107⟩,⟨(R u63 Z3030 63),Z6900,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z4158,(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1298,(R (R Z5367 u86 86) u96 96),Z1298,Z1298⟩,⟨Z2326,(R Z6340 u116 116),Z2326,Z2326⟩,⟨Z3213,(R Z7066 u83 83),Z3213,Z3213⟩⟩,⟨⟨(R u79 Z551 79),(R Z4654 u106 106),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1536,(R (R Z5566 u90 90) u106 106),Z1536,Z1536⟩,⟨(R u113 Z2572 113),(R Z6610 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3328,(R Z7344 u83 83),Z3328,Z3328⟩⟩,⟨⟨Z711,Z4920,Z711,Z711⟩,⟨(R u104 Z1855 104),(R Z5846 u106 106),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u63 Z2826 63),(R (R Z6766 u68 68) u83 83),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3595,Z7595,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3647,(R Z7692 u44 44),(R u65 Z20 65)⟩,⟨(R u79 Z742 79),Z4990,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u102 Z1956 102),(R (R Z5968 u68 68) u83 83),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u88 Z2900 88),(R Z6817 u68 68),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z238 65),Z3858,(R Z7840 u116 116),(R u65 Z238 65)⟩,⟨Z1085,Z5152,Z1085,Z1085⟩,⟨(R Z2157 u44 44),(R Z6150 u44 44),(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u92 Z3101 92),(R Z6968 u116 116),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4306 u86 86),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1447,(R Z5410 u86 86),Z1447,Z1447⟩,⟨(R Z2373 u38 38),Z6446,(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u63 Z3237 63),Z7124,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z613 u68 68),(R Z4757 u96 96),(R Z613 u68 68),(R Z613 u68 68)⟩,⟨Z1659,(R Z5680 u106 106),Z1659,Z1659⟩,⟨(R Z2669 u20 20),(R Z6676 u44 44),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3434,(R Z7397 u83 83),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3703,(R Z7725 u44 44),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z760 15),Z5035,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,(R (R Z6018 u68 68) u116 116),Z1977,Z1977⟩,⟨(R u113 Z2953 113),(R (R Z6851 u44 44) u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z284,Z3885,Z284,Z284⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5319 u86 86),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2229,(R Z6254 u83 83),Z2229,Z2229⟩,⟨(R u127 Z3152 127),Z7000,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z476,(R Z4472 u96 96),Z476,Z476⟩,⟨Z1494,(R Z5463 u96 96),Z1494,Z1494⟩,⟨(R u49 Z2514 49),Z6530,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R Z7149 u116 116),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4839,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u102 Z1757 102),(R (R Z5733 u96 96) u106 106),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2739 113),Z6710,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3491,Z7451,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,Z7758,(R u1 Z92 1)⟩,⟨(R (R u18 (R Z885 u17 17) 18) u20 20),(R Z5085 u86 86),(R (R u18 (R Z885 u17 17) 18) u20 20),(R (R u18 (R Z885 u17 17) 18) u20 20)⟩,⟨(R u104 (R u102 Z2069 102) 104),Z6064,(R u104 (R u102 Z2069 102) 104),(R u104 (R u102 Z2069 102) 104)⟩,⟨Z2991,(R (R Z6882 u68 68) u116 116),Z2991,Z2991⟩⟩,⟨⟨(R u79 Z340 79),(R Z4058 u86 86),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1274,(R (R Z5345 u86 86) u106 106),Z1274,Z1274⟩,⟨(R Z2293 u112 112),(R Z6292 u83 83),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3195,Z7033,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z513 15),(R Z4536 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1511,(R (R Z5536 u90 90) u96 96),Z1511,Z1511⟩,⟨(R u113 Z2540 113),Z6568,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3295 127),(R Z7297 u83 83),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z695,(R Z4888 u106 106),Z695,Z695⟩,⟨Z1813,(R Z5772 u106 106),Z1813,Z1813⟩,⟨Z2781,(R (R Z6732 u68 68) u83 83),Z2781,Z2781⟩,⟨Z3542,Z7578,Z3542,Z3542⟩⟩⟩,⟨⟨⟨Z194,Z3813,(R Z7790 u44 44),Z194⟩,⟨Z1038,(R Z5120 u106 106),Z1038,Z1038⟩,⟨Z2128,(R Z6106 u83 83),Z2128,Z2128⟩,⟨(R u127 Z3050 127),(R Z6922 u83 83),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4186,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R u18 Z1308 18),(R (R Z5372 u86 86) u96 96),(R u18 Z1308 18),(R u18 Z1308 18)⟩,⟨Z2341,Z6406,Z2341,Z2341⟩,⟨Z3217,(R Z7077 u44 44),Z3217,Z3217⟩⟩,⟨⟨Z562,Z4730,Z562,Z562⟩,⟨(R (R Z1550 u86 86) u96 96),(R Z5580 u90 90),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨Z2594,(R Z6618 u116 116),Z2594,Z2594⟩,⟨Z3357,(R Z7351 u83 83),Z3357,Z3357⟩⟩,⟨⟨Z715,(R Z4942 u86 86),Z715,Z715⟩,⟨Z1886,Z5856,Z1886,Z1886⟩,⟨(R u127 Z2846 127),(R (R Z6777 u68 68) u83 83),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3614,Z7604,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,Z7696,(R u65 Z24 65)⟩,⟨(R u79 Z746 79),(R Z5004 u96 96),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u102 Z1960 102),(R Z5980 u68 68),(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u49 Z2920 49),(R Z6833 u68 68),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z249,Z3864,(R Z7845 u44 44),Z249⟩,⟨(R u18 Z1095 18),Z5166,(R u18 Z1095 18),(R u18 Z1095 18)⟩,⟨(R Z2162 u44 44),(R Z6158 u116 116),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u92 Z3113 92),Z6986,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4326 u96 96),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1469,(R (R Z5420 u90 90) u96 96),Z1469,Z1469⟩,⟨(R u102 Z2394 102),Z6504,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u127 Z3248 127),Z7128,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4788 u86 86) u96 96),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5710 u96 96) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2700,(R Z6686 u44 44),Z2700,Z2700⟩,⟨Z3452,Z7434,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3716,Z7729,(R u1 Z42 1)⟩,⟨(R u15 Z764 15),(R Z5041 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u104 Z2006 104),(R Z6026 u68 68),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2965,(R (R Z6860 u68 68) u116 116),Z2965,Z2965⟩⟩,⟨⟨Z300,Z3978,Z300,Z300⟩,⟨Z1235,(R (R (R Z5329 u86 86) u90 90) u96 96),Z1235,Z1235⟩,⟨Z2237,(R Z6264 u83 83),Z2237,Z2237⟩,⟨(R u127 Z3163 127),(R Z7013 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z483,Z4510,Z483,Z483⟩,⟨Z1499,(R (R Z5514 u90 90) u106 106),Z1499,Z1499⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6540,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3265 63),(R Z7160 u116 116),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z679,(R (R Z4852 u96 96) u106 106),Z679,Z679⟩,⟨Z1782,(R Z5738 u96 96),Z1782,Z1782⟩,⟨Z2750,(R Z6716 u68 68),Z2750,Z2750⟩,⟨Z3498,Z7466,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3763,(R Z7762 u44 44),(R u1 Z104 1)⟩,⟨(R u18 (R Z889 u17 17) 18),Z5092,(R u18 (R Z889 u17 17) 18),(R u18 (R Z889 u17 17) 18)⟩,⟨Z2084,Z6078,Z2084,Z2084⟩,⟨(R (R Z3014 u90 90) u106 106),Z6888,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z346 79),Z4118,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1285 u90 90),(R (R Z5356 u86 86) u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2302,Z6312,Z2302,Z2302⟩,⟨Z3199,(R Z7055 u83 83),Z3199,Z3199⟩⟩,⟨⟨(R u15 Z524 15),(R Z4548 u96 96),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1515,(R (R Z5541 u90 90) u96 96),Z1515,Z1515⟩,⟨(R u49 Z2544 49),Z6588,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3319,(R Z7306 u83 83),Z3319,Z3319⟩⟩,⟨⟨Z703,(R Z4905 u86 86),Z703,Z703⟩,⟨Z1818,(R Z5817 u106 106),Z1818,Z1818⟩,⟨(R Z2801 u86 86),(R Z6739 u68 68),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3572,Z7584,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3826,(R (R Z7809 u44 44) u116 116),(R u1 Z201 1)⟩,⟨(R Z1048 u17 17),Z5135,(R Z1048 u17 17),(R Z1048 u17 17)⟩,⟨(R Z2134 u106 106),Z6118,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3061 127),(R Z6931 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),(R Z4262 u86 86),(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨Z1356,(R Z5377 u86 86),Z1356,Z1356⟩,⟨Z2345,Z6416,Z2345,Z2345⟩,⟨Z3221,Z7096,Z3221,Z3221⟩⟩,⟨⟨(R Z587 u44 44),Z4738,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5598 u96 96),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),Z6626,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3378,(R Z7358 u83 83),Z3378,Z3378⟩⟩,⟨⟨Z719,(R Z4949 u86 86),Z719,Z719⟩,⟨(R Z1894 u38 38),Z5902,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2852 127),(R (R Z6788 u44 44) u68 68),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3618,Z7622,Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,(R Z7627 u116 116),(R u1 Z5 1)⟩,⟨(R u15 Z726 15),(R Z4969 u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u102 Z1906 102),Z5938,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2880 u40 40),(R Z6808 u68 68),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u1 Z213 1),Z3832,(R Z7816 u116 116),(R u1 Z213 1)⟩,⟨(R Z1072 u86 86),(R (R Z5141 u96 96) u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2144,Z6130,Z2144,Z2144⟩,⟨Z3073,Z6942,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4271 u86 86) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 Z1377 92),(R Z5391 u86 86),(R u92 Z1377 92),(R u92 Z1377 92)⟩,⟨(R u48 Z2352 48),(R Z6432 u44 44),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3226,Z7103,Z3226,Z3226⟩⟩,⟨⟨(R u92 Z594 92),Z4745,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5655 u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2634 113),Z6660,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3397,(R Z7366 u83 83),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,Z7711,(R u65 Z30 65)⟩,⟨(R u79 Z751 79),(R Z5010 u96 96),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),(R Z5998 u68 68),(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u49 Z2930 49),(R Z6838 u68 68),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R Z269 u38 38),Z3875,(R Z7850 u116 116),(R Z269 u38 38)⟩,⟨Z1142,Z5186,Z1142,Z1142⟩,⟨(R (R Z2214 u44 44) u47 47),Z6168,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨(R u63 Z3128 63),Z6991,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z459,(R (R Z4380 u90 90) u96 96),Z459,Z459⟩,⟨Z1480,(R Z5436 u106 106),Z1480,Z1480⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),Z6518,(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3253 127),Z7135,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4813 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1712,(R (R Z5725 u96 96) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2718 49),Z6696,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3462,Z7440,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,Z7739,(R u65 Z68 65)⟩,⟨(R u79 Z785 79),Z5055,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2029,(R Z6040 u83 83),Z2029,Z2029⟩,⟨Z2978,(R (R Z6874 u44 44) u68 68),Z2978,Z2978⟩⟩,⟨⟨(R u15 Z314 15),(R Z4008 u96 96),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1242,(R (R Z5335 u86 86) u90 90),Z1242,Z1242⟩,⟨Z2277,(R Z6278 u83 83),Z2277,Z2277⟩,⟨Z3177,Z7026,Z3177,Z3177⟩⟩,⟨⟨(R Z506 u90 90),(R Z4524 u96 96),(R Z506 u90 90),(R Z506 u90 90)⟩,⟨Z1504,(R (R Z5525 u90 90) u106 106),Z1504,Z1504⟩,⟨(R u113 Z2530 113),Z6554,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R Z7166 u44 44),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨Z688,(R Z4858 u96 96),Z688,Z688⟩,⟨Z1797,(R Z5746 u96 96),Z1797,Z1797⟩,⟨Z2771,(R Z6723 u68 68),Z2771,Z2771⟩,⟨Z3519,(R Z7481 u44 44),Z3519,Z3519⟩⟩⟩,⟨⟨⟨Z148,Z3774,(R Z7767 u116 116),Z148⟩,⟨(R (R Z938 u17 17) u20 20),(R Z5107 u90 90),(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z2096,Z6088,Z2096,Z2096⟩,⟨(R u63 Z3019 63),Z6897,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4146 u96 96),(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1295,(R (R Z5363 u86 86) u96 96),Z1295,Z1295⟩,⟨Z2314,Z6334,Z2314,Z2314⟩,⟨Z3210,(R (R Z7063 u44 44) u83 83),Z3210,Z3210⟩⟩,⟨⟨(R u79 Z544 79),Z4638,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1520,(R Z5550 u90 90),Z1520,Z1520⟩,⟨(R u49 Z2549 49),Z6600,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R Z7330 u83 83),Z3325,Z3325⟩⟩,⟨⟨Z708,Z4913,Z708,Z708⟩,⟨(R u104 Z1845 104),(R Z5842 u106 106),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u63 Z2815 63),(R Z6746 u68 68),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3589,(R Z7592 u44 44),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7632,(R u1 Z12 1)⟩,⟨(R u15 Z732 15),(R Z4976 u90 90),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z5958 u68 68),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6814 u68 68),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z232 65),Z3848,(R Z7836 u44 44),(R u65 Z232 65)⟩,⟨(R u18 Z1082 18),(R Z5146 u96 96),(R u18 Z1082 18),(R u18 Z1082 18)⟩,⟨Z2154,Z6140,Z2154,Z2154⟩,⟨(R (R Z3096 u28 28) u44 44),Z6960,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4290 u86 86),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u92 Z1430 92),(R (R Z5401 u86 86) u106 106),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R u48 Z2361 48),(R Z6440 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u63 Z3232 63),Z7118,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z604,Z4750,Z604,Z604⟩,⟨(R Z1629 u28 28),(R Z5661 u96 96),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨Z2658,Z6670,Z2658,Z2658⟩,⟨Z3418,(R (R Z7390 u44 44) u83 83),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z35,Z3697,Z7722,Z35⟩,⟨(R u79 Z757 79),Z5030,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u102 Z1969 102),(R (R Z6012 u44 44) u68 68),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u113 Z2946 113),(R (R Z6845 u68 68) u116 116),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z273 u38 38),Z3881,(R Z273 u38 38),(R Z273 u38 38)⟩,⟨(R u88 Z1159 88),(R Z5315 u86 86),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2219,(R Z6249 u83 83),Z2219,Z2219⟩,⟨(R u63 Z3139 63),Z6997,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z471,(R Z4428 u96 96),Z471,Z471⟩,⟨Z1490,(R (R Z5457 u96 96) u106 106),Z1490,Z1490⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R Z6524 u116 116),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3257 127),(R Z7142 u116 116),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4824 u90 90),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1736,(R Z5730 u96 96),Z1736,Z1736⟩,⟨(R u113 Z2732 113),(R Z6704 u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3467,Z7444,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3746,(R Z7754 u44 44),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5078 u86 86),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z2063 104),Z6058,(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨Z2987,(R Z6879 u68 68),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z328 79),Z4030,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R Z1259 u17 17),(R Z5340 u86 86),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6286 u83 83),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨Z3189,(R Z7030 u44 44),Z3189,Z3189⟩⟩,⟨⟨(R (R Z510 u90 90) u106 106),(R Z4530 u96 96),(R (R Z510 u90 90) u106 106),(R (R Z510 u90 90) u106 106)⟩,⟨Z1508,(R (R Z5532 u90 90) u96 96),Z1508,Z1508⟩,⟨(R u113 Z2535 113),Z6562,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z7171 u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨Z692,(R Z4884 u106 106),Z692,Z692⟩,⟨Z1809,Z5763,Z1809,Z1809⟩,⟨(R Z2777 u38 38),(R (R Z6728 u68 68) u116 116),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3536,(R Z7486 u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3800,(R Z7787 u44 44),(R Z164 u20 20)⟩,⟨Z1023,(R Z5113 u90 90),Z1023,Z1023⟩,⟨Z2108,Z6096,Z2108,Z2108⟩,⟨(R u63 Z3037 63),(R Z6917 u83 83),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4162 u106 106),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u18 Z1305 18),(R (R Z5368 u86 86) u96 96),(R u18 Z1305 18),(R u18 Z1305 18)⟩,⟨Z2327,Z6342,Z2327,Z2327⟩,⟨Z3214,(R Z7067 u83 83),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z555 79),Z4698,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R Z5567 u90 90) u106 106),(R (R (R Z1547 u86 86) u90 90) u96 96),(R (R (R Z1547 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2573 113),(R Z6612 u44 44),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3351,(R (R Z7348 u44 44) u83 83),Z3351,Z3351⟩⟩,⟨⟨Z712,(R (R Z4938 u86 86) u90 90),Z712,Z712⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5851 u106 106),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u127 Z2834 127),(R (R Z6768 u68 68) u83 83),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3596,Z7596,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3649,Z7693,(R u65 Z21 65)⟩,⟨(R u79 Z743 79),(R Z4991 u96 96),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u102 Z1957 102),(R Z5970 u68 68),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6829 u68 68),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R Z7841 u116 116),(R u65 Z239 65)⟩,⟨Z1086,Z5155,Z1086,Z1086⟩,⟨(R Z2158 u44 44),(R Z6152 u44 44),(R Z2158 u44 44),(R Z2158 u44 44)⟩,⟨(R u92 Z3107 92),Z6970,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4310 u86 86),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1452,(R Z5411 u86 86),Z1452,Z1452⟩,⟨(R u102 Z2382 102),Z6448,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3238 63),(R Z7125 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z618,(R Z4761 u106 106),Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5686,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2670 u20 20),(R (R Z6680 u44 44) u116 116),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3436,Z7412,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,(R Z7726 u44 44),(R u1 Z39 1)⟩,⟨(R u15 Z761 15),(R Z5037 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z6020 u68 68) u116 116),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u113 Z2955 113),(R Z6854 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3886,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5320 u86 86) u106 106),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2230,(R Z6256 u83 83),Z2230,Z2230⟩,⟨(R u127 Z3153 127),(R Z7004 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z478,Z4482,Z478,Z478⟩,⟨Z1495,Z5472,Z1495,Z1495⟩,⟨(R u49 Z2515 49),Z6532,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),Z7151,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z669,(R Z4842 u106 106),Z669,Z669⟩,⟨(R Z1762 u106 106),(R (R Z5735 u96 96) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2743 113),Z6712,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3493,(R Z7458 u116 116),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3760,(R Z7759 u44 44),(R u1 Z100 1)⟩,⟨(R (R u18 (R Z886 u17 17) 18) u20 20),(R Z5086 u86 86),(R (R u18 (R Z886 u17 17) 18) u20 20),(R (R u18 (R Z886 u17 17) 18) u20 20)⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6066,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨Z2992,(R Z6883 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u79 Z341 79),(R Z4060 u86 86),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1280,(R Z5346 u86 86),Z1280,Z1280⟩,⟨(R (R Z2294 u106 106) u112 112),Z6298,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨Z3196,(R Z7034 u116 116),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z517 15),(R Z4542 u96 96),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1512,(R (R Z5537 u90 90) u96 96),Z1512,Z1512⟩,⟨Z2541,Z6572,Z2541,Z2541⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z7298 u83 83),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨Z696,Z4889,Z696,Z696⟩,⟨Z1814,(R Z5773 u106 106),Z1814,Z1814⟩,⟨(R u102 Z2787 102),(R Z6735 u68 68),(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3553,Z7580,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3816,Z7793,(R u1 Z195 1)⟩,⟨(R Z1044 u17 17),(R Z5127 u96 96),(R Z1044 u17 17),(R Z1044 u17 17)⟩,⟨(R Z2130 u106 106),(R Z6108 u83 83),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6923 u83 83),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4254 u86 86),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨(R Z1311 u28 28),(R Z5374 u86 86),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨Z2342,Z6408,Z2342,Z2342⟩,⟨Z3218,(R Z7079 u116 116),Z3218,Z3218⟩⟩,⟨⟨Z565,Z4733,Z565,Z565⟩,⟨(R (R Z1551 u86 86) u90 90),(R Z5584 u90 90),(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2595 49),(R Z6620 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3359,(R Z7352 u83 83),Z3359,Z3359⟩⟩,⟨⟨Z716,(R (R Z4945 u86 86) u106 106),Z716,Z716⟩,⟨Z1887,(R Z5874 u68 68),Z1887,Z1887⟩,⟨(R u127 Z2847 127),(R Z6782 u68 68),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3615,(R Z7607 u44 44),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,Z7701,(R u65 Z25 65)⟩,⟨(R u79 Z747 79),(R (R Z5005 u96 96) u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z5986 u68 68),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R u49 Z2921 49),(R (R Z6834 u44 44) u68 68),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z250,Z3866,(R (R Z7846 u44 44) u116 116),Z250⟩,⟨Z1096,(R Z5173 u106 106),Z1096,Z1096⟩,⟨Z2189,(R Z6160 u116 116),Z2189,Z2189⟩,⟨(R u92 Z3116 92),(R Z6987 u44 44),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4328 u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1470,(R Z5421 u90 90),Z1470,Z1470⟩,⟨(R (R Z2397 u106 106) u112 112),Z6510,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u127 Z3249 127),Z7131,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4789 u86 86),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5712 u96 96),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2706 49),(R Z6688 u44 44),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3455,Z7435,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3718,(R Z7730 u116 116),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u48 (R u15 Z765 15) 48),Z5044,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u104 Z2007 104),(R Z6028 u68 68),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨Z2968,(R Z6862 u68 68),Z2968,Z2968⟩⟩,⟨⟨(R u15 Z302 15),(R Z3986 u86 86),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1236,(R (R Z5330 u86 86) u90 90),Z1236,Z1236⟩,⟨Z2238,(R Z6270 u83 83),Z2238,Z2238⟩,⟨(R u127 Z3164 127),Z7015,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z484,(R Z4514 u96 96),Z484,Z484⟩,⟨Z1500,(R Z5515 u90 90),Z1500,Z1500⟩,⟨(R u113 Z2525 113),Z6546,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3266 63),Z7162,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z680,(R Z4853 u96 96),Z680,Z680⟩,⟨Z1783,(R Z5740 u96 96),Z1783,Z1783⟩,⟨Z2753,(R Z6718 u68 68),Z2753,Z2753⟩,⟨Z3500,(R Z7476 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3764,(R Z7763 u116 116),(R u65 Z127 65)⟩,⟨Z934,(R Z5102 u90 90),Z934,Z934⟩,⟨Z2087,Z6080,Z2087,Z2087⟩,⟨(R (R Z3015 u90 90) u106 106),Z6890,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨Z349,(R Z4126 u86 86),Z349,Z349⟩,⟨(R Z1286 u90 90),(R Z5358 u86 86),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2303,Z6318,Z2303,Z2303⟩,⟨Z3200,(R Z7057 u83 83),Z3200,Z3200⟩⟩,⟨⟨(R u15 Z525 15),(R Z4550 u96 96),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1516,(R (R Z5544 u90 90) u106 106),Z1516,Z1516⟩,⟨(R u49 (R u18 Z2545 18) 49),(R Z6590 u116 116),(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨Z3320,(R Z7321 u83 83),Z3320,Z3320⟩⟩,⟨⟨Z704,(R Z4907 u90 90),Z704,Z704⟩,⟨Z1821,(R Z5818 u106 106),Z1821,Z1821⟩,⟨Z2806,(R Z6742 u68 68),Z2806,Z2806⟩,⟨Z3575,(R Z7585 u116 116),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3828,(R Z7810 u44 44),(R u1 Z206 1)⟩,⟨Z1063,Z5136,Z1063,Z1063⟩,⟨Z2135,Z6120,Z2135,Z2135⟩,⟨(R u127 Z3062 127),Z6935,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z406,(R Z4263 u86 86),Z406,Z406⟩,⟨(R Z1364 u28 28),(R Z5379 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2347,Z6418,Z2347,Z2347⟩,⟨Z3222,Z7097,Z3222,Z3222⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),Z4739,(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5601 u96 96) u106 106),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2607 49),Z6628,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3380,(R Z7360 u83 83),Z3380,Z3380⟩⟩,⟨⟨Z720,(R Z4955 u96 96),Z720,Z720⟩,⟨(R Z1896 u38 38),Z5914,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2855,(R (R Z6790 u68 68) u116 116),Z2855,Z2855⟩,⟨Z3619,(R Z7623 u44 44),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,Z7629,(R u1 Z8 1)⟩,⟨(R u15 Z727 15),(R Z4971 u90 90),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1923,(R Z5942 u116 116),Z1923,Z1923⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6809 u68 68),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨(R u65 Z221 65),Z3842,(R Z7833 u44 44),(R u65 Z221 65)⟩,⟨(R Z1074 u86 86),(R Z5142 u96 96),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2145,Z6132,Z2145,Z2145⟩,⟨Z3082,(R Z6943 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4272 u86 86) u96 96),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1393 u83 83),(R (R Z5397 u86 86) u106 106),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨Z2355,Z6434,Z2355,Z2355⟩,⟨Z3227,(R Z7104 u116 116),Z3227,Z3227⟩⟩,⟨⟨Z595,Z4746,Z595,Z595⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5656 u96 96) u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2645 u83 83) u116 116),(R Z6664 u116 116),(R (R Z2645 u83 83) u116 116),(R (R Z2645 u83 83) u116 116)⟩,⟨Z3399,(R Z7368 u83 83),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R Z7718 u44 44),(R u65 Z31 65)⟩,⟨(R u79 Z752 79),(R Z5011 u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R Z6000 u68 68),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u49 Z2932 49),(R Z6842 u68 68),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z270 u38 38),Z3878,Z7851,(R Z270 u38 38)⟩,⟨(R Z1153 u24 24),Z5190,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2215 u47 47),(R Z6236 u83 83),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u63 Z3136 63),Z6992,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z462,(R Z4418 u90 90),Z462,Z462⟩,⟨Z1481,(R Z5443 u96 96),Z1481,Z1481⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z6520,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨(R u127 Z3254 127),Z7136,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4815 u90 90) u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1733 u38 38),(R Z5726 u96 96),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u49 Z2719 49),Z6698,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3463,(R Z7441 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,Z7740,(R u65 Z70 65)⟩,⟨(R u79 Z786 79),(R (R Z5074 u86 86) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u104 (R u102 Z2057 102) 104),Z6042,(R u104 (R u102 Z2057 102) 104),(R u104 (R u102 Z2057 102) 104)⟩,⟨Z2981,(R (R (R Z6875 u44 44) u68 68) u116 116),Z2981,Z2981⟩⟩,⟨⟨(R u15 Z315 15),Z4010,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1247,(R (R Z5337 u86 86) u90 90),Z1247,Z1247⟩,⟨Z2278,(R Z6280 u83 83),Z2278,Z2278⟩,⟨Z3182,(R Z7027 u44 44),Z3182,Z3182⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z4526 u96 96) u106 106),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1505,(R Z5529 u90 90),Z1505,Z1505⟩,⟨(R u113 Z2531 113),Z6556,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3271 63),(R Z7167 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z689,(R Z4861 u106 106),Z689,Z689⟩,⟨Z1799,(R Z5750 u96 96),Z1799,Z1799⟩,⟨(R Z2774 u38 38),(R Z6725 u68 68),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3521,(R Z7483 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z152,Z3793,Z7768,Z152⟩,⟨(R (R Z939 u17 17) u20 20),(R (R Z5108 u90 90) u106 106),(R (R Z939 u17 17) u20 20),(R (R Z939 u17 17) u20 20)⟩,⟨Z2102,(R Z6090 u116 116),Z2102,Z2102⟩,⟨(R u63 Z3024 63),(R Z6898 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4147 u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u18 Z1296 18),(R (R Z5365 u86 86) u96 96),(R u18 Z1296 18),(R u18 Z1296 18)⟩,⟨(R Z2318 u47 47),Z6336,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3211,(R Z7064 u83 83),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z545 79),(R Z4650 u106 106),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1522,(R (R Z5559 u90 90) u106 106),Z1522,Z1522⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6606,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3326,(R Z7331 u83 83),Z3326,Z3326⟩⟩,⟨⟨Z709,(R Z4914 u106 106),Z709,Z709⟩,⟨Z1846,(R Z5844 u106 106),Z1846,Z1846⟩,⟨(R u63 Z2820 63),(R Z6747 u68 68),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3591,Z7593,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3644,Z7688,(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z735 15),(R Z4980 u96 96),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z5960 u68 68),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨(R u88 Z2889 88),(R (R Z6815 u68 68) u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z233 65),Z3849,(R Z7837 u116 116),(R u65 Z233 65)⟩,⟨(R u18 Z1083 18),(R Z5147 u96 96),(R u18 Z1083 18),(R u18 Z1083 18)⟩,⟨Z2155,Z6146,Z2155,Z2155⟩,⟨(R (R Z3097 u28 28) u44 44),(R Z6966 u44 44),(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4294 u86 86),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u92 (R u84 Z1440 84) 92),(R (R Z5402 u86 86) u106 106),(R u92 (R u84 Z1440 84) 92),(R u92 (R u84 Z1440 84) 92)⟩,⟨(R u48 Z2364 48),Z6442,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u63 Z3233 63),Z7120,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u92 Z607 92),(R Z4752 u86 86),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R Z1630 u24 24),(R Z5662 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2661,Z6672,Z2661,Z2661⟩,⟨Z3420,(R (R Z7391 u44 44) u83 83),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3699,(R Z7723 u44 44),(R u1 Z36 1)⟩,⟨Z758,Z5031,Z758,Z758⟩,⟨(R u102 Z1970 102),(R Z6014 u68 68),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u113 Z2947 113),(R Z6846 u68 68),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z275,Z3883,Z275,Z275⟩,⟨(R u88 Z1165 88),(R (R Z5316 u86 86) u96 96),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2223,(R Z6250 u83 83),Z2223,Z2223⟩,⟨(R u63 Z3140 63),(R Z6998 u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z472,Z4466,Z472,Z472⟩,⟨Z1491,(R Z5461 u96 96),Z1491,Z1491⟩,⟨(R u49 Z2509 49),Z6526,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3258 127),Z7143,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4827 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1737 u38 38),(R Z5731 u96 96),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2733 113),(R Z6706 u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3488,(R Z7448 u44 44),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,Z7755,(R u1 Z90 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z5081 u86 86) u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2066 104),Z6060,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z2989,(R Z6880 u68 68),Z2989,Z2989⟩⟩,⟨⟨(R u79 Z331 79),Z4038,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1260 u17 17),(R (R Z5341 u86 86) u96 96),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨(R (R Z2291 u106 106) u112 112),(R Z6288 u83 83),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨Z3191,(R Z7031 u116 116),Z3191,Z3191⟩⟩,⟨⟨(R (R Z511 u90 90) u106 106),(R Z4532 u96 96),(R (R Z511 u90 90) u106 106),(R (R Z511 u90 90) u106 106)⟩,⟨Z1509,(R (R Z5534 u90 90) u96 96),Z1509,Z1509⟩,⟨(R u113 Z2536 113),Z6564,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3291 127),Z7172,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z693,(R Z4886 u106 106),Z693,Z693⟩,⟨Z1811,(R Z5769 u106 106),Z1811,Z1811⟩,⟨(R Z2778 u38 38),(R Z6729 u68 68),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3538,(R Z7487 u116 116),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3810,(R (R Z7788 u44 44) u116 116),(R Z165 u20 20)⟩,⟨Z1025,(R Z5114 u90 90),Z1025,Z1025⟩,⟨Z2122,Z6098,Z2122,Z2122⟩,⟨(R u127 Z3045 127),(R Z6919 u83 83),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u88 Z382 88),Z4170,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R u18 Z1306 18),(R (R Z5370 u86 86) u96 96),(R u18 Z1306 18),(R u18 Z1306 18)⟩,⟨Z2338,Z6344,Z2338,Z2338⟩,⟨Z3215,Z7069,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z556 79),Z4706,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R Z5569 u90 90) u106 106),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2575 113),Z6614,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3352,(R Z7349 u83 83),Z3352,Z3352⟩⟩,⟨⟨Z713,(R Z4939 u86 86),Z713,Z713⟩,⟨Z1871,(R Z5852 u106 106),Z1871,Z1871⟩,⟨(R u127 Z2837 127),(R (R Z6771 u68 68) u83 83),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3602,(R Z7600 u44 44),Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3651,(R Z7694 u116 116),(R u65 Z22 65)⟩,⟨(R u79 Z744 79),Z4999,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u102 Z1958 102),(R Z5972 u68 68),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z6830 u68 68),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z244,Z3861,(R (R Z7843 u44 44) u116 116),Z244⟩,⟨(R u18 Z1093 18),Z5156,(R u18 Z1093 18),(R u18 Z1093 18)⟩,⟨(R Z2159 u44 44),Z6154,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z3109,Z6982,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z441 65),(R Z4314 u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1464,(R Z5417 u86 86),Z1464,Z1464⟩,⟨(R u102 Z2383 102),Z6494,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3241 63),Z7126,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4766,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5707,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2671 u20 20),(R Z6682 u44 44),(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3437,Z7419,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3708,(R Z7727 u116 116),(R u1 Z40 1)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z5039 u106 106),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R Z2002 u40 40) u47 47),(R Z6022 u68 68),(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R u113 Z2956 113),(R Z6855 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3903,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5327 u86 86) u90 90),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2235,(R Z6258 u83 83),Z2235,Z2235⟩,⟨(R u127 Z3154 127),(R Z7006 u116 116),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z480,(R Z4486 u106 106),Z480,Z480⟩,⟨Z1496,(R Z5509 u90 90),Z1496,Z1496⟩,⟨(R u49 Z2516 49),Z6536,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3263 127),(R Z7158 u44 44),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z671,(R Z4849 u96 96),Z671,Z671⟩,⟨Z1765,(R (R Z5736 u96 96) u106 106),Z1765,Z1765⟩,⟨(R u113 Z2744 113),(R Z6713 u68 68),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3495,Z7459,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3761,(R (R Z7760 u44 44) u116 116),(R u1 Z102 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u20 20),(R Z5087 u86 86),(R (R u18 (R Z887 u17 17) 18) u20 20),(R (R u18 (R Z887 u17 17) 18) u20 20)⟩,⟨(R (R u104 Z2081 104) u112 112),Z6070,(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨Z3002,(R Z6885 u83 83),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z343 79),(R Z4078 u96 96),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1282 u90 90),(R (R Z5352 u86 86) u96 96),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2295,Z6306,Z2295,Z2295⟩,⟨Z3197,(R Z7035 u116 116),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z518 15),(R Z4544 u96 96),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1513,(R (R Z5539 u90 90) u96 96),Z1513,Z1513⟩,⟨(R u49 Z2542 49),Z6580,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3317,(R (R Z7304 u83 83) u116 116),Z3317,Z3317⟩⟩,⟨⟨Z697,Z4897,Z697,Z697⟩,⟨Z1815,Z5781,Z1815,Z1815⟩,⟨(R u102 Z2793 102),(R Z6737 u68 68),(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3557,Z7582,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3817,(R Z7794 u116 116),(R u1 Z199 1)⟩,⟨(R Z1045 u17 17),Z5128,(R Z1045 u17 17),(R Z1045 u17 17)⟩,⟨(R Z2131 u106 106),Z6110,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3056 127),(R (R Z6927 u44 44) u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z4258 u86 86) u90 90),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1341,(R (R Z5375 u86 86) u106 106),Z1341,Z1341⟩,⟨Z2343,Z6410,Z2343,Z2343⟩,⟨Z3219,Z7080,Z3219,Z3219⟩⟩,⟨⟨Z567,(R Z4735 u86 86),Z567,Z567⟩,⟨(R (R (R Z1552 u86 86) u90 90) u96 96),(R Z5586 u90 90),(R (R (R Z1552 u86 86) u90 90) u96 96),(R (R (R Z1552 u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2596 49),Z6622,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3372,(R Z7356 u83 83),Z3372,Z3372⟩⟩,⟨⟨Z717,(R Z4946 u86 86),Z717,Z717⟩,⟨Z1891,Z5882,Z1891,Z1891⟩,⟨(R u127 Z2849 127),(R Z6783 u68 68),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3616,Z7611,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3668,(R Z7702 u116 116),(R u65 Z26 65)⟩,⟨(R u79 Z748 79),(R Z5006 u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z5988 u68 68),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R u49 Z2926 49),(R Z6835 u68 68),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z259,Z3868,(R (R Z7847 u44 44) u116 116),Z259⟩,⟨(R Z1100 u24 24),(R Z5175 u106 106),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2203,Z6162,Z2203,Z2203⟩,⟨(R Z3118 u116 116),Z6988,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4374 u90 90),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1471,(R (R Z5424 u90 90) u106 106),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6512,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7132 u44 44),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z632 15),(R Z4791 u86 86),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5714 u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2707 49),(R Z6690 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3456,Z7436,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3719,(R Z7731 u116 116),(R u1 Z44 1)⟩,⟨(R u15 Z766 15),Z5048,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u104 Z2009 104),Z6030,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2969,(R (R Z6869 u44 44) u68 68),Z2969,Z2969⟩⟩,⟨⟨(R u15 Z305 15),(R Z3987 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1238,(R (R Z5332 u86 86) u90 90),Z1238,Z1238⟩,⟨Z2240,(R Z6272 u83 83),Z2240,Z2240⟩,⟨(R u127 Z3165 127),(R Z7022 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z485,(R Z4516 u96 96),Z485,Z485⟩,⟨Z1501,(R Z5520 u90 90),Z1501,Z1501⟩,⟨(R u113 Z2526 113),Z6548,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),(R Z7163 u44 44),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨Z683,(R Z4854 u96 96),Z683,Z683⟩,⟨Z1788,(R Z5742 u96 96),Z1788,Z1788⟩,⟨Z2755,(R Z6720 u68 68),Z2755,Z2755⟩,⟨Z3505,Z7477,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3765,Z7764,(R u65 Z129 65)⟩,⟨Z935,(R Z5103 u90 90),Z935,Z935⟩,⟨Z2089,(R Z6082 u44 44),Z2089,Z2089⟩,⟨(R (R Z3016 u90 90) u106 106),Z6891,(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨Z353,(R Z4127 u86 86),Z353,Z353⟩,⟨Z1287,(R Z5360 u86 86),Z1287,Z1287⟩,⟨Z2304,Z6326,Z2304,Z2304⟩,⟨Z3201,(R Z7058 u83 83),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z531 15),(R Z4552 u96 96),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1517,(R Z5546 u90 90),Z1517,Z1517⟩,⟨(R u49 Z2546 49),(R Z6592 u116 116),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3321,(R Z7322 u83 83),Z3321,Z3321⟩⟩,⟨⟨Z705,Z4908,Z705,Z705⟩,⟨Z1822,(R Z5822 u106 106),Z1822,Z1822⟩,⟨(R u63 Z2808 63),(R (R Z6743 u44 44) u68 68),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3577,Z7586,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3829,(R Z7811 u44 44),(R u1 Z207 1)⟩,⟨Z1064,Z5137,Z1064,Z1064⟩,⟨Z2141,Z6125,Z2141,Z2141⟩,⟨(R u127 Z3063 127),Z6936,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4266 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R Z1366 u28 28),(R Z5380 u86 86),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2348,Z6420,Z2348,Z2348⟩,⟨Z3223,Z7098,Z3223,Z3223⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4740 u96 96),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5605 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2609 49),(R Z6654 u44 44),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3392,(R Z7361 u83 83),Z3392,Z3392⟩⟩,⟨⟨Z721,Z4960,Z721,Z721⟩,⟨Z1897,Z5922,Z1897,Z1897⟩,⟨Z2859,(R Z6791 u68 68),Z2859,Z2859⟩,⟨Z3620,(R (R Z7624 u44 44) u116 116),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36221 ok36221)
