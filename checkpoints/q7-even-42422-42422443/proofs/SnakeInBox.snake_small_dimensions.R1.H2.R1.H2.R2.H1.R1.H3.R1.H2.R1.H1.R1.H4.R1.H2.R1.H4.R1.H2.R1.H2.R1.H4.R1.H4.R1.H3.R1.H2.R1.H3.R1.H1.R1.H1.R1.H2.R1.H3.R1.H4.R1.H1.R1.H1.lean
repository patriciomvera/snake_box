import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1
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
private def s38850 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3244301) (lf 909804095509397516) (lf 57349)) (node (lf 1564823) (lf 107214061289518) (lf 990910672257384536) (lf 1564823)) (node (lf 14497161414) (lf 1117004865827602456) (lf 14497161414) (lf 14497161414)) (node (lf 7449927719) (lf 1135026961187029070) (lf 7449927719) (lf 7449927719))) (node (node (lf 79791760533807327459983364) (lf 3473729) (lf 8117513229723985657876) (lf 79791760533807327459983364)) (node (lf 32438747504683) (lf 1116999922857476160) (lf 32438747504683) (lf 32438747504683)) (node (lf 925773) (lf 1135006070465789996) (lf 925773) (lf 925773)) (node (lf 7584210991) (lf 12819136548) (lf 7584210991) (lf 7584210991))) (node (node (lf 783705509597364358) (lf 3482023) (lf 97867675353126) (lf 783705509597364358)) (node (lf 8929043885775664726162) (lf 900799095143333904) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1777753) (lf 864790089736650804) (lf 1777753) (lf 1777753)) (node (lf 8121147507) (lf 122610042732612) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330573015638421454868) (lf 112161125400600) (lf 129755660517446) (lf 10330573015638421454868)) (node (lf 1135012671697354908) (lf 7896125277042280857616) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 8389369885) (lf 8855355995265201438784) (lf 8389369885) (lf 8389369885)) (node (lf 139105067180253) (lf 108860778528776) (lf 139105067180253) (lf 139105067180253)))) (node (node (node (lf 1597575) (lf 3473693) (lf 9002920912068589207564) (lf 1597575)) (node (lf 12953329821) (lf 918841538447507508) (lf 12953329821) (lf 12953329821)) (node (lf 981896882577490058) (lf 918820090991181852) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 108807751488355205487820872) (lf 122609640030271) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 9597722763) (lf 3244363) (lf 93469494558756) (lf 9597722763)) (node (lf 8633913991695749628042) (lf 981896882039767116) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020455122562727954) (lf 1080969471201902636) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 17248952557) (lf 1004413778718703654) (lf 17248952557) (lf 17248952557))) (node (node (lf 3422740499) (lf 3416479) (lf 8707755006783841157158) (lf 3422740499)) (node (lf 134702322573461) (lf 810727101253910544) (lf 134702322573461) (lf 134702322573461)) (node (lf 8120901705) (lf 981883680853704756) (lf 8120901705) (lf 8120901705)) (node (lf 66528440393833) (lf 1098989367538040895) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 12550627467) (lf 878297595318222876) (lf 14764802140) (lf 12550627467)) (node (lf 1581217) (lf 85764859985944) (lf 1581217) (lf 1581217)) (node (lf 1827035) (lf 918844280381472840) (lf 1827035) (lf 1827035)) (node (lf 974959) (lf 8707754990291166740488) (lf 974959) (lf 974959)))) (node (node (node (lf 4630683653) (lf 3457321) (lf 91269397528596) (lf 4630683653)) (node (lf 3557072901) (lf 100066497560630) (lf 3557072901) (lf 3557072901)) (node (lf 7315497029) (lf 9298023790048298139676) (lf 7315497029) (lf 7315497029)) (node (lf 16846250155) (lf 891817738707189768) (lf 16846250155) (lf 16846250155))) (node (node (lf 42334217707533) (lf 3359067) (lf 115459727441956) (lf 42334217707533)) (node (lf 16040452263) (lf 119859854393422) (lf 16040452263) (lf 16040452263)) (node (lf 64327135158341) (lf 1135019264605519916) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846315731) (lf 12819251250) (lf 16846315731) (lf 16846315731))) (node (node (lf 46731190542357) (lf 878300893047848976) (lf 972870983906525226) (lf 46731190542357)) (node (lf 1107989974220161190) (lf 7527082309176361648144) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12765696388745191309338) (lf 9298023804341949300790) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 136905708437720) (lf 630578719186059272) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10537361557) (lf 1080971123422527516) (lf 1098989367538040900) (lf 10537361557)) (node (lf 97926681115943859833552900) (lf 136347495268376) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876163) (lf 1135017065582329928) (lf 1876163) (lf 1876163)) (node (lf 9445859000902036996286) (lf 7748371178268217606156) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 9597689991) (lf 3424565) (lf 9932963860) (lf 9597689991)) (node (lf 88859811120685952352403462) (lf 963877535123947578) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1062970472097464460) (lf 981870486714220572) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824881924623227781164) (lf 1004392886789505044) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 702640716170477700) (lf 3228003) (lf 8707755005684329529380) (lf 702640716170477700)) (node (lf 63225878454323) (lf 138551552344148) (lf 63225878454323) (lf 63225878454323)) (node (lf 12618104419557713788950) (lf 1135026961187029036) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 112434676543674628493180980) (lf 14966997074) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3691192343) (lf 1080971122617221136) (lf 11946229810) (lf 3691192343)) (node (lf 138001260109995) (lf 7379562399781945344016) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810525) (lf 8855337977568157040698) (lf 1810525) (lf 1810525)) (node (lf 16846250203) (lf 8707601867903835865096) (lf 16846250203) (lf 16846250203))) (node (node (lf 270359) (lf 10939433004) (lf 972886378143219782) (lf 270359)) (node (lf 40136939708425) (lf 105558753935384) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047258149) (lf 1080976068271833164) (lf 7047258149) (lf 7047258149)) (node (lf 17249018049) (lf 7305676342096147333132) (lf 17249018049) (lf 17249018049))))) (node (node (node (node (lf 155655) (lf 3490065) (lf 76972793823244) (lf 155655)) (node (lf 8191210140627507527822) (lf 963877534318641198) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118760746303624) (lf 117653516222488) (lf 118760746303624) (lf 118760746303624)) (node (lf 16577781959) (lf 1117010363385823316) (lf 16577781959) (lf 16577781959))) (node (node (lf 900799099506311300) (lf 3178821) (lf 972858890352525332) (lf 900799099506311300)) (node (lf 58827831894059) (lf 109962102210632) (lf 58827831894059) (lf 58827831894059)) (node (lf 925713) (lf 100061195714604) (lf 925713) (lf 925713)) (node (lf 16175194343) (lf 1004411579561197604) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035172900632860393480) (lf 3309941) (lf 115459861659686) (lf 10035172900632860393480)) (node (lf 29140480991253) (lf 1080943082922508304) (lf 29140480991253) (lf 29140480991253)) (node (lf 5973401673) (lf 900818886755680308) (lf 5973401673) (lf 5973401673)) (node (lf 7986667575) (lf 134155384815684) (lf 7986667575) (lf 7986667575))) (node (node (lf 1269787) (lf 13086916632) (lf 13556842570) (lf 1269787)) (node (lf 532543) (lf 79170474983440) (lf 532543) (lf 532543)) (node (lf 68725718491165) (lf 1080969471202017344) (lf 68725718491165) (lf 68725718491165)) (node (lf 17249050869) (lf 120955406614536) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1335443) (lf 3408159) (lf 8707836057283482812428) (lf 1335443)) (node (lf 303139) (lf 981891933230809140) (lf 303139) (lf 303139)) (node (lf 1679437) (lf 1080949679992438812) (lf 1679437) (lf 1679437)) (node (lf 7315742795) (lf 1004384089891045384) (lf 7315742795) (lf 7315742795))) (node (node (lf 11476787339) (lf 3244369) (lf 7748398213060121411620) (lf 11476787339)) (node (lf 59926403915789) (lf 1080976073842098252) (lf 59926403915789) (lf 59926403915789)) (node (lf 1089990970954113218) (lf 109956397858860) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 7852679219) (lf 11409023018) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 3359103) (lf 9003001991155533185062) (lf 10403094675)) (node (lf 134702322458773) (lf 918813493921415184) (lf 134702322458773) (lf 134702322458773)) (node (lf 103972048106303450790821912) (lf 981883680853753908) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 66528306077785) (lf 1099000918718709842) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286173) (lf 878307490923020316) (lf 16375513192) (lf 1286173)) (node (lf 581699) (lf 85767544340504) (lf 581699) (lf 581699)) (node (lf 1585337443753328672) (lf 9150503904843137646664) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 2105583) (lf 1062924286098735112) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11074084997) (lf 3391789) (lf 9002758786880050085908) (lf 11074084997)) (node (lf 98967120789636) (lf 1080971125167358006) (lf 98967120789636) (lf 98967120789636)) (node (lf 59929625468997) (lf 8043681221830785957916) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930667) (lf 105012488110088) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 81000833945388945089052676) (lf 3539291) (lf 129753378816036) (lf 81000833945388945089052676)) (node (lf 12953444497) (lf 136352529055822) (lf 12953444497) (lf 12953444497)) (node (lf 64327672078421) (lf 136347495546924) (lf 64327672078421) (lf 64327672078421)) (node (lf 2007157) (lf 1004418177570586674) (lf 2007157) (lf 2007157))) (node (node (lf 83418980840614172431630340) (lf 878307490117713936) (lf 891806191687614506) (lf 83418980840614172431630340)) (node (lf 1531963) (lf 8043591143241168617488) (lf 1531963) (lf 1531963)) (node (lf 138003542139083) (lf 8855337975369133785142) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615731) (lf 6567707497755597504520) (lf 8389615731) (lf 8389615731))) (node (node (lf 14832345243) (lf 98966985670700) (lf 1098993765584617540) (lf 14832345243)) (node (lf 98531217785703672605851654) (lf 918833285130780696) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1892547) (lf 8855419050058031251528) (lf 1892547) (lf 1892547)) (node (lf 1056893) (lf 8707601870102859120652) (lf 1056893) (lf 1056893)))) (node (node (node (lf 11208351879) (lf 3506487) (lf 945837291111743508) (lf 11208351879)) (node (lf 819750800901554310) (lf 900825489529700416) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 5302214671) (lf 8855419025868775440412) (lf 5302214671) (lf 5302214671)) (node (lf 139104396091621) (lf 14966489108) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 918820095555379332) (lf 3178857) (lf 945846088681275428) (lf 918820095555379332)) (node (lf 92487031301390908245950482) (lf 1135024766928781398) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 119311441748119) (lf 9150395804158429397038) (lf 119311441748119) (lf 119311441748119)) (node (lf 139104664576181) (lf 14765514844) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159251) (lf 1135014318145765392) (lf 9003001997752602951730) (lf 12282159251)) (node (lf 12953542837) (lf 8855301925681393827856) (lf 12953542837) (lf 12953542837)) (node (lf 6241869853) (lf 9150566947541339553850) (lf 6241869853) (lf 6241869853)) (node (lf 2072701) (lf 7305658325498614562824) (lf 2072701) (lf 2072701))) (node (node (lf 516111) (lf 131952334995500) (lf 7969939306820854759498) (lf 516111)) (node (lf 57730333745223) (lf 109956397858840) (lf 57730333745223) (lf 57730333745223)) (node (lf 7852564549) (lf 9150548943038434689100) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 97865930522636) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1106053) (lf 3326229) (lf 891789699013197836) (lf 1106053)) (node (lf 270365) (lf 1080971124630487086) (lf 270365) (lf 270365)) (node (lf 58829979639883) (lf 138546787287064) (lf 58829979639883) (lf 58829979639883)) (node (lf 66528037642343) (lf 1117024657037197396) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 109960827576452) (lf 3293509) (lf 9003001981259928535060) (lf 109960827576452)) (node (lf 90068884532267569981440010) (lf 1080973874818842696) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 63227757764691) (lf 102260219002924) (lf 63227757764691) (lf 63227757764691)) (node (lf 1080995317913796782) (lf 1004423674189283364) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 88520417976457) (lf 3424633) (lf 129753513033766) (lf 88520417976457)) (node (lf 1387137825643986964) (lf 7379400270195359711248) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 48934106505241) (lf 9150485879449511854132) (lf 48934106505241) (lf 48934106505241)) (node (lf 16712130743) (lf 1004423676470984774) (lf 16712130743) (lf 16712130743))) (node (node (lf 3959644179) (lf 131952334995480) (lf 120960372670546) (lf 3959644179)) (node (lf 1581247) (lf 1134986279256702992) (lf 1581247) (lf 1581247)) (node (lf 139103053766813) (lf 981890277923520576) (lf 139103053766813) (lf 139103053766813)) (node (lf 139104664527069) (lf 891787497708224520) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 872488965) (lf 3178789) (lf 1098955282677825548) (lf 872488965)) (node (lf 1351843) (lf 1135014320561684532) (lf 1351843) (lf 1351843)) (node (lf 5167996941) (lf 810733700471226396) (lf 5167996941) (lf 5167996941)) (node (lf 7181262891) (lf 1004396184519131144) (lf 7181262891) (lf 7181262891))) (node (node (lf 13624500363) (lf 3293523) (lf 8707628904894762926116) (lf 13624500363)) (node (lf 61026049777679) (lf 1135019267223158860) (lf 61026049777679) (lf 61026049777679)) (node (lf 8929206034056095482002) (lf 1117002666804314156) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8255332403) (lf 891817740988891178) (lf 8255332403) (lf 8255332403))) (node (node (lf 14161207443) (lf 3539327) (lf 108863060230186) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 1116971880478507024) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16644776150) (lf 8855401024664405458996) (lf 16644776150) (lf 16644776150)) (node (lf 13872496543863466164312) (lf 1099000919389798492) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 51129237020685) (lf 89620667285532) (lf 990900775847247940) (lf 51129237020685)) (node (lf 1663171) (lf 105557411594264) (lf 1663171) (lf 1663171)) (node (lf 942183) (lf 981894675969982536) (lf 942183) (lf 942183)) (node (lf 2056431) (lf 666609715228344332) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1105927) (lf 3440943) (lf 97866467393556) (lf 1105927)) (node (lf 1026919682161262724) (lf 864793393975787578) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 130306960629963) (lf 918820091528314908) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727060930637) (lf 1004384090159480844) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 81000834017453136398098436) (lf 3408225) (lf 972867685371641892) (lf 81000834017453136398098436)) (node (lf 12886327440) (lf 117660831105108) (lf 12886327440) (lf 12886327440)) (node (lf 64327403610133) (lf 131948912214060) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727597867093) (lf 1099000916571226162) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 810733704834072708) (lf 89619861979152) (lf 9003001993354556440618) (lf 810733704834072708)) (node (lf 11585104751532957843482) (lf 7084369458605781860368) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 120410684874907) (lf 8855355989767643299894) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255266875) (lf 8117233999950018412552) (lf 8255266875) (lf 8255266875))) (node (node (lf 10805813389) (lf 107215269134380) (lf 1098999263142838340) (lf 10805813389)) (node (lf 1035945575462789314) (lf 1116991671687872536) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1925283) (lf 112155823816780) (lf 1925283) (lf 1925283)) (node (lf 8658034753) (lf 747674508521160716) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13356032135) (lf 3440955) (lf 1098959680724041748) (lf 13356032135)) (node (lf 8486322024707295297670) (lf 105564055650368) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 647245) (lf 900815587817930796) (lf 647245) (lf 647245)) (node (lf 9298240007368016167116) (lf 1004418175557320724) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3154239495) (lf 3195245) (lf 990882084955062308) (lf 3154239495)) (node (lf 100617462112403) (lf 1135026965952036954) (lf 100617462112403) (lf 100617462112403)) (node (lf 135804116164807) (lf 900815588220796974) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104664461493) (lf 1826920) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14429905047) (lf 95668450738200) (lf 14496235588) (lf 14429905047)) (node (lf 16980074677) (lf 900799095546380304) (lf 16980074677) (lf 16980074677)) (node (lf 68725718605901) (lf 900825484228100160) (lf 68725718605901) (lf 68725718605901)) (node (lf 114852675792889672658419804) (lf 8707610875103090622472) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1319055) (lf 819750800632234030) (lf 9002983996548232970314) (lf 1319055)) (node (lf 4899512329) (lf 1080973869248479256) (lf 4899512329) (lf 4899512329)) (node (lf 15906676901) (lf 9298239989218691383372) (lf 15906676901) (lf 15906676901)) (node (lf 3285391) (lf 111060070252556) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 7969903243938975268876) (lf 1597573)) (node (lf 4362346513) (lf 819754099167117364) (lf 4362346513) (lf 4362346513)) (node (lf 129207314784459) (lf 1135039055815114776) (lf 129207314784459) (lf 129207314784459)) (node (lf 7584161893) (lf 9298276037806919712880) (lf 7584161893) (lf 7584161893))) (node (node (lf 2885787659) (lf 3227975) (lf 7305658340891777351716) (lf 2885787659)) (node (lf 837765199679471754) (lf 112163272900684) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 63227757748243) (lf 105558351282220) (lf 63227757748243) (lf 63227757748243)) (node (lf 7584194665) (lf 11140587558) (lf 7584194665) (lf 7584194665))) (node (node (lf 720655664502898824) (lf 3187075) (lf 972868784883269670) (lf 720655664502898824)) (node (lf 12148170901) (lf 8043483056850111528976) (lf 12148170901) (lf 12148170901)) (node (lf 5973385241) (lf 8855355988668131672116) (lf 5973385241) (lf 5973385241)) (node (lf 16577781943) (lf 1004418179181199434) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550643867) (lf 138551552344088) (lf 120960775323736) (lf 12550643867)) (node (lf 1581121) (lf 1134986279256752144) (lf 1581121) (lf 1581121)) (node (lf 138553297944732) (lf 9298122889031309770816) (lf 138553297944732) (lf 138553297944732)) (node (lf 9445872513900345131228) (lf 1062924286098440200) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 1409392645) (lf 3326245) (lf 7748371182666264117268) (lf 1409392645)) (node (lf 1351717) (lf 878307492667850806) (lf 1351717) (lf 1351717)) (node (lf 59929625469003) (lf 7527136358968959959068) (lf 59929625469003) (lf 59929625469003)) (node (lf 15906726059) (lf 12818907144) (lf 15906726059) (lf 15906726059))) (node (node (lf 24740957888523) (lf 3408215) (lf 801730900605157412) (lf 24740957888523)) (node (lf 11745452199) (lf 13086916686) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369429) (lf 963882476215304236) (lf 48933972369429) (lf 48933972369429)) (node (lf 16443662547) (lf 1004423674591936554) (lf 16443662547) (lf 16443662547))) (node (node (lf 7748434236364146507923) (lf 878287698908119056) (lf 120957688315946) (lf 7748434236364146507923)) (node (lf 135801968418983) (lf 783705505637187600) (lf 135801968418983) (lf 135801968418983)) (node (lf 1794139) (lf 9298276004821570879540) (lf 1794139) (lf 1794139)) (node (lf 141303956283609) (lf 6051162634893771505672) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 10478164982626875817996) (lf 963877533110681628) (lf 945866977925742660) (lf 10478164982626875817996)) (node (lf 97926681115943860034904130) (lf 5637505048) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 106994141370981130044981282) (lf 963880277192114248) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023647) (lf 6272631652368769122316) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617368583) (lf 3277107) (lf 111060607123476) (lf 2617368583)) (node (lf 6912598055) (lf 918841538850160698) (lf 6912598055) (lf 6912598055)) (node (lf 129757137707210) (lf 9298077833243826683932) (lf 129757137707210) (lf 129757137707210)) (node (lf 110016824881924623630630988) (lf 122604942295052) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 86321394720901) (lf 3514795) (lf 1098968476817063972) (lf 86321394720901)) (node (lf 16107700368) (lf 131952334995540) (lf 16107700368) (lf 16107700368)) (node (lf 64327135043605) (lf 1080981565829988396) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 14966898758) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 810733704834072708) (lf 963877532305375248) (lf 111062620389426) (lf 810733704834072708)) (node (lf 12550758555) (lf 837748700763078672) (lf 12550758555) (lf 12550758555)) (node (lf 8191345281055680184474) (lf 8855301948771138011194) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599003) (lf 90169080578056) (lf 16980599003) (lf 16980599003))) (node (node (lf 14832345237) (lf 112161125400620) (lf 7748542346939895201862) (lf 14832345237)) (node (lf 1035945575395639430) (lf 900822184887795736) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1876069) (lf 1117004865827618892) (lf 1876069) (lf 1876069)) (node (lf 17249050873) (lf 8707610877302113878028) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1677795333) (lf 3350935) (lf 7748542319452104507412) (lf 1677795333)) (node (lf 7046733833) (lf 963877535526600768) (lf 7046733833) (lf 7046733833)) (node (lf 925775) (lf 98961684070444) (lf 925775) (lf 925775)) (node (lf 1135037413930598604) (lf 1099000914557960212) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 9731956871) (lf 3342701) (lf 9003074047650059616292) (lf 9731956871)) (node (lf 133603213631667) (lf 702640708586242064) (lf 133603213631667) (lf 133603213631667)) (node (lf 8191327264458147414166) (lf 95663149400110) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1117027414004498612) (lf 16376389748) (lf 1117027414004498612) (lf 1117027414004498612))) (node (node (lf 18143619751945) (lf 107214597963800) (lf 16375513156) (lf 18143619751945)) (node (lf 16980123805) (lf 9150485859658302554128) (lf 16980123805) (lf 16980123805)) (node (lf 8389369941) (lf 9298059838636526469184) (lf 8389369941) (lf 8389369941)) (node (lf 14020088513050675347548) (lf 97865662087176) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1269903) (lf 878307492130979886) (lf 8117540285406610391122) (lf 1269903)) (node (lf 7047159881) (lf 112155823800344) (lf 7047159881) (lf 7047159881)) (node (lf 7449944167) (lf 131948912214094) (lf 7449944167) (lf 7449944167)) (node (lf 3211529) (lf 9396092940) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 90117) (lf 3293453) (lf 945832893065232396) (lf 90117)) (node (lf 1826967) (lf 95668451049518) (lf 9003002018643323879512) (lf 1826967)) (node (lf 118760746303624) (lf 1135019264605519896) (lf 118760746303624) (lf 118760746303624)) (node (lf 6912794663) (lf 1117024657037197390) (lf 6912794663) (lf 6912794663))) (node (node (lf 110510650499207) (lf 3506497) (lf 945837292588253204) (lf 110510650499207)) (node (lf 58827026571307) (lf 1135014321366990912) (lf 58827026571307) (lf 58827026571307)) (node (lf 630801) (lf 864791188308672556) (lf 630801) (lf 630801)) (node (lf 7449731119) (lf 14966620196) (lf 7449731119) (lf 7449731119))) (node (node (lf 1187857) (lf 3539313) (lf 11140628518) (lf 1187857)) (node (lf 8929061900174174208146) (lf 918813493921251344) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5973401685) (lf 864790090139303988) (lf 5973401685) (lf 5973401685)) (node (lf 8121147495) (lf 122610311200836) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330573011789929414664) (lf 112163272884248) (lf 134153707094086) (lf 10330573011789929414664)) (node (lf 138551351525532) (lf 8855355968876922372112) (lf 138551351525532) (lf 138551351525532)) (node (lf 68725718556749) (lf 9150503900445091135552) (lf 68725718556749) (lf 68725718556749)) (node (lf 16980599021) (lf 111059801817096) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1204363) (lf 3490077) (lf 9002956940865608237068) (lf 1204363)) (node (lf 12953329809) (lf 98966985883700) (lf 12953329809) (lf 12953329809)) (node (lf 1053954476615417994) (lf 85767141818396) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 1925227) (lf 134155384815679) (lf 1925227) (lf 1925227))) (node (node (lf 10403029131) (lf 3293515) (lf 765702101170208804) (lf 10403029131)) (node (lf 24741897609229) (lf 1080976068271767587) (lf 24741897609229) (lf 24741897609229)) (node (lf 133605361377491) (lf 1116998268757737516) (lf 133605361377491) (lf 133605361377491)) (node (lf 140753663541484) (lf 1004423674323501094) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 3422773267) (lf 3441021) (lf 909818391173873702) (lf 3422773267)) (node (lf 12148056213) (lf 819734300642869264) (lf 12148056213) (lf 12148056213)) (node (lf 5973286937) (lf 1080962874132250676) (lf 5973286937) (lf 5973286937)) (node (lf 66528440295513) (lf 1099000918181838922) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 14698111115) (lf 878300893853155356) (lf 129757136912476) (lf 14698111115)) (node (lf 2105537) (lf 864776894657298456) (lf 2105537) (lf 2105537)) (node (lf 1827031) (lf 918844280784126024) (lf 1827031) (lf 1827031)) (node (lf 14093889000144529899582) (lf 8707773004689676255240) (lf 14093889000144529899582) (lf 14093889000144529899582)))) (node (node (node (lf 4630814725) (lf 3162411) (lf 747678906567671828) (lf 4630814725)) (node (lf 6778429477) (lf 107214598209590) (lf 6778429477) (lf 6778429477)) (node (lf 5167947789) (lf 7527172387765978988572) (lf 5167947789) (lf 5167947789)) (node (lf 15772246187) (lf 1004411577682149384) (lf 15772246187) (lf 15772246187))) (node (node (lf 24740957888517) (lf 3391835) (lf 118758262374436) (lf 24740957888517)) (node (lf 96218744414351) (lf 131952334995534) (lf 96218744414351) (lf 96218744414351)) (node (lf 46734814781461) (lf 5637783596) (lf 46734814781461) (lf 46734814781461)) (node (lf 16846315699) (lf 14966734898) (lf 16846315699) (lf 16846315699))) (node (node (lf 46732801155093) (lf 878301992559493136) (lf 93465468239914) (lf 46732801155093)) (node (lf 1107989974220161174) (lf 810727102998806544) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 121510733439179) (lf 7527172402059630149686) (lf 121510733439179) (lf 121510733439179)) (node (lf 140754200477912) (lf 7305541231908302716936) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 121506572230805) (lf 1116999920441557020) (lf 972892974139195460) (lf 121506572230805)) (node (lf 1630279) (lf 138546786959384) (lf 1630279) (lf 1630279)) (node (lf 1876131) (lf 8043744296414825070664) (lf 1876131) (lf 1876131)) (node (lf 2105473) (lf 7969732107153134878732) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134560903) (lf 3359031) (lf 129752305074196) (lf 10134560903)) (node (lf 100617059360903) (lf 981891933633462330) (lf 100617059360903) (lf 100617059360903)) (node (lf 129757137707148) (lf 1080949679992766492) (lf 129757137707148) (lf 129757137707148)) (node (lf 139104396091627) (lf 1004393986301149204) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 918813498284261508) (lf 3260771) (lf 909817291662245924) (lf 918813498284261508)) (node (lf 63225878470707) (lf 981902379597906006) (lf 63225878470707) (lf 63225878470707)) (node (lf 12618104419557713690646) (lf 1117024657037197356) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 112434676557187076642734132) (lf 14496235583) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 5838675991) (lf 1116982327450206224) (lf 129754318340146) (lf 5838675991)) (node (lf 138001260109979) (lf 7527136352371890192400) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241869909) (lf 918836584202731578) (lf 6241869909) (lf 6241869909)) (node (lf 16846250171) (lf 9002749773083725561864) (lf 16846250171) (lf 16846250171))) (node (node (lf 221207) (lf 13086916652) (lf 8707854103567829532742) (lf 221207)) (node (lf 5973286983) (lf 1080969471201902616) (lf 5973286983) (lf 5973286983)) (node (lf 7852630117) (lf 1117004865827668044) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 7969759128750899150860) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 155659) (lf 3178773) (lf 1062926485121695756) (lf 155659)) (node (lf 2214830105) (lf 981880387217866798) (lf 2214830105) (lf 2214830105)) (node (lf 14497161352) (lf 119852807913496) (lf 14497161352) (lf 14497161352)) (node (lf 16577781927) (lf 1080983764853276756) (lf 16577781927) (lf 16577781927))) (node (node (lf 900799099506311300) (lf 3195205) (lf 9002983966861419020308) (lf 900799099506311300)) (node (lf 90067113590792198824411146) (lf 109964249694280) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12396716463577138528272) (lf 963870381587218476) (lf 12396716463577138528272) (lf 12396716463577138528272)) (node (lf 16175194287) (lf 1004413778584485924) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724190736521) (lf 3342709) (lf 118758396592166) (lf 79724190736521)) (node (lf 64324987412517) (lf 1134986279256260624) (lf 64324987412517) (lf 64324987412517)) (node (lf 8120901719) (lf 900818887158333492) (lf 8120901719) (lf 8120901719)) (node (lf 16712130803) (lf 1004413780866187334) (lf 16712130803) (lf 16712130803))) (node (node (lf 1946378259) (lf 117658683621400) (lf 129755928952906) (lf 1946378259)) (node (lf 516155) (lf 981863889644404752) (lf 516155) (lf 516155)) (node (lf 105181121517887267174711324) (lf 1116998268757852224) (lf 105181121517887267174711324) (lf 105181121517887267174711324)) (node (lf 141304224653533) (lf 9127657480) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597587) (lf 3440927) (lf 9002983962463372509196) (lf 1597587)) (node (lf 319523) (lf 1080962877555081268) (lf 319523) (lf 319523)) (node (lf 5167996997) (lf 1134992876326191132) (lf 5167996997) (lf 5167996997)) (node (lf 7315742763) (lf 1004392885984198664) (lf 7315742763) (lf 7315742763))) (node (node (lf 13624270987) (lf 3342673) (lf 7969759141945038684196) (lf 13624270987)) (node (lf 1351104630041640972) (lf 1117004868713644108) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 981902380672499858) (lf 109956800512044) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986896979) (lf 12819185706) (lf 7986896979) (lf 7986896979))) (node (node (lf 12013707411) (lf 3383707) (lf 1062940778773151782) (lf 12013707411)) (node (lf 1098977826827436180) (lf 79170072051728) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 136903762043081) (lf 1080962874132299828) (lf 136903762043081) (lf 136903762043081)) (node (lf 70926621024345) (lf 1004423677678944344) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 15944730714125) (lf 900809546141335580) (lf 134156257230956) (lf 15944730714125)) (node (lf 614467) (lf 1080949679992307736) (lf 614467) (lf 614467)) (node (lf 843877) (lf 9298077857433082495048) (lf 843877) (lf 843877)) (node (lf 2105567) (lf 1098953083654569992) (lf 2105567) (lf 2105567)))) (node (node (node (lf 10000375941) (lf 3506477) (lf 6567806583544469602324) (lf 10000375941)) (node (lf 125356406513826) (lf 1116992774085738550) (lf 125356406513826) (lf 125356406513826)) (node (lf 51132458639373) (lf 8855337961075482624028) (lf 51132458639373) (lf 51132458639373)) (node (lf 62129722712109) (lf 1062954524547579912) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 81000834017446539126980612) (lf 3277149) (lf 134151425392676) (lf 81000834017446539126980612)) (node (lf 16174817455) (lf 138549404860494) (lf 16174817455) (lf 16174817455)) (node (lf 51133264076821) (lf 138546787237932) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867123) (lf 1004421476105519154) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 83418980840616371454885892) (lf 900827137522073616) (lf 8707755008982864412714) (lf 83418980840616371454885892)) (node (lf 32439015923739) (lf 8855247882485865283600) (lf 32439015923739) (lf 32439015923739)) (node (lf 121510733373595) (lf 9298059833138968330294) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615707) (lf 81372987424776) (lf 8389615707) (lf 8389615707))) (node (node (lf 88521223348365) (lf 100066497314860) (lf 990910671452045380) (lf 88521223348365)) (node (lf 98531217821732469624815622) (lf 98961684070424) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892515) (lf 9150666034429723279432) (lf 1892515) (lf 1892515)) (node (lf 8658067521) (lf 9002749775282748817420) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355835527) (lf 3522871) (lf 972858889278619668) (lf 13355835527)) (node (lf 1035927981531652258) (lf 900827140743299136) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 7449731143) (lf 9298140883638609985564) (lf 7449731143) (lf 7449731143)) (node (lf 132507057823949) (lf 122605479165972) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 3154255887) (lf 3211625) (lf 9002956954059747770404) (lf 3154255887)) (node (lf 92487031319405306755432466) (lf 1080983768276009050) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 135804250415303) (lf 864786791604420654) (lf 135804250415303) (lf 135804250415303)) (node (lf 139104933028069) (lf 14967079004) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 14429642899) (lf 107212852920344) (lf 13288128580) (lf 14429642899)) (node (lf 12953542813) (lf 9150449830861283524624) (lf 12953542813) (lf 12953542813)) (node (lf 51133398294605) (lf 9298239979323086733370) (lf 51133398294605) (lf 51133398294605)) (node (lf 68727732084845) (lf 7969741112153366380552) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 10551816850932691550222) (lf 136350381572140) (lf 8117513259410799607882) (lf 10551816850932691550222)) (node (lf 57729259986953) (lf 109956800512024) (lf 57729259986953) (lf 57729259986953)) (node (lf 7852564517) (lf 8855419052257054507084) (lf 7852564517) (lf 7852564517)) (node (lf 3219847) (lf 801717704049704972) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 8707754992490189996044) (lf 1138821)) (node (lf 2214797329) (lf 1116988376039227438) (lf 2214797329) (lf 2214797329)) (node (lf 99739700883462732043010058) (lf 1080981565829988376) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7584161895) (lf 1135039055815114836) (lf 7584161895) (lf 7584161895))) (node (node (lf 1138699) (lf 3342661) (lf 1098959680724336660) (lf 1138699)) (node (lf 102816082649227) (lf 1117002669690388552) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026200147) (lf 1080966172666970156) (lf 63228026200147) (lf 63228026200147)) (node (lf 1974385) (lf 105014367158308) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 3449251) (lf 134151559610406) (lf 9731940489)) (node (lf 1387172460461703204) (lf 7526974222785304559632) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 66526426882073) (lf 918833285265195060) (lf 66526426882073) (lf 66526426882073)) (node (lf 16577880279) (lf 108864469794886) (lf 16577880279) (lf 16577880279))) (node (node (lf 6107389979) (lf 131954482479128) (lf 14093713490) (lf 6107389979)) (node (lf 1564859) (lf 981863889644453904) (lf 1564859) (lf 1564859)) (node (lf 139103053652125) (lf 1080969471202066496) (lf 139103053652125) (lf 139103053652125)) (node (lf 16980549869) (lf 945830694041976840) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 1409359877) (lf 3195173) (lf 6272631656766815633428) (lf 1409359877)) (node (lf 1368227) (lf 837769597188259894) (lf 1368227) (lf 1368227)) (node (lf 51132458688581) (lf 8855247889082935050268) (lf 51132458688581) (lf 51132458688581)) (node (lf 16040960235) (lf 860285394489851912) (lf 16040960235) (lf 16040960235))) (node (node (lf 7453250302387237781643) (lf 3342675) (lf 9002776810074652622884) (lf 7453250302387237781643)) (node (lf 11142112669538808283150) (lf 1135019269370642508) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 51133264076883) (lf 1135017065582231596) (lf 51133264076883) (lf 51133264076883)) (node (lf 7718199347) (lf 1004413778987139114) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013756563) (lf 10939293740) (lf 111062083518506) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 1134986279256424464) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 136354006221000) (lf 8855419039062914973748) (lf 136354006221000) (lf 136354006221000)) (node (lf 13872528070710259417176) (lf 129755190755432) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 10477894764999764770828) (lf 107212853329948) (lf 108858631045188) (lf 10477894764999764770828)) (node (lf 1728707) (lf 109955994976280) (lf 1728707) (lf 1728707)) (node (lf 942187) (lf 1080973869248528456) (lf 942187) (lf 942187)) (node (lf 2056415) (lf 7748299120674179547148) (lf 2056415) (lf 2056415)))) (node (node (node (lf 1006706695) (lf 3457327) (lf 801722102096216084) (lf 1006706695)) (node (lf 1368103) (lf 878307492936286266) (lf 1368103) (lf 1368103)) (node (lf 121509793849485) (lf 8043699236229295472668) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727060930605) (lf 1004392886252634124) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 86321394720907) (lf 3440993) (lf 990882084149559332) (lf 86321394720907)) (node (lf 16107700398) (lf 119857706909780) (lf 16107700398) (lf 16107700398)) (node (lf 64327672045637) (lf 136347495596076) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867061) (lf 557119) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 85771907383428) (lf 107212048023568) (lf 1062942977796407338) (lf 85771907383428)) (node (lf 12550824107) (lf 7379517363785671557136) (lf 12550824107) (lf 12550824107)) (node (lf 138003407855771) (lf 1080963973643878454) (lf 138003407855771) (lf 138003407855771)) (node (lf 8255135803) (lf 9002677715489687502856) (lf 8255135803) (lf 8255135803))) (node (node (lf 14832378013) (lf 109962102112300) (lf 129749620686916) (lf 14832378013)) (node (lf 963880284776317062) (lf 1135006070465789976) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 1990851) (lf 963882476215320652) (lf 1990851) (lf 1990851)) (node (lf 1056881) (lf 7305658327697637818380) (lf 1056881) (lf 1056881)))) (node (node (node (lf 7305658333200028598407) (lf 3473723) (lf 7748524305053594992660) (lf 7305658333200028598407)) (node (lf 2617548809) (lf 107215269249088) (lf 2617548809) (lf 2617548809)) (node (lf 5302231057) (lf 918829986595848236) (lf 5302231057) (lf 5302231057)) (node (lf 1135039063399416036) (lf 1004421474092253204) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301723143) (lf 3244397) (lf 8707854084876131860516) (lf 5301723143)) (node (lf 133602945179827) (lf 1117024662070427760) (lf 133602945179827) (lf 133602945179827)) (node (lf 118211661586583) (lf 8855337970971087274030) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863588) (lf 15838576703) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 963870385950048390) (lf 107214061027352) (lf 14764703812) (lf 963870385950048390)) (node (lf 16980074653) (lf 900799095949033488) (lf 16980074653) (lf 16980074653)) (node (lf 51133398229021) (lf 7896107289032050409536) (lf 51133398229021) (lf 51133398229021)) (node (lf 14020102025499227619436) (lf 93467615510536) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1564833) (lf 878301994572759086) (lf 9003002010946742485066) (lf 1564833)) (node (lf 57730333745221) (lf 1117002666804314136) (lf 57730333745221) (lf 57730333745221)) (node (lf 16443547813) (lf 9298276018015710412876) (lf 16443547813) (lf 16443547813)) (node (lf 3293443) (lf 115458116829196) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 8117477196528920117260) (lf 1138823)) (node (lf 270353) (lf 878301994975412276) (lf 270353) (lf 270353)) (node (lf 120410282221707) (lf 810733698323677212) (lf 120410282221707) (lf 120410282221707)) (node (lf 8121098345) (lf 122606552866852) (lf 8121098345) (lf 8121098345))) (node (node (lf 5033271307) (lf 3293511) (lf 7453232293481722200100) (lf 5033271307)) (node (lf 1053944579064422562) (lf 112155823800355) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438020456222141603906) (lf 105558753935404) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 8657969257) (lf 12819152934) (lf 8657969257) (lf 8657969257))) (node (node (lf 1204243) (lf 3219847) (lf 91266444984358) (lf 1204243)) (node (lf 16443154611) (lf 8855139796094808195088) (lf 16443154611) (lf 16443154611)) (node (lf 66526426865737) (lf 9150503893848021368884) (lf 66526426865737) (lf 66526426865737)) (node (lf 16577650871) (lf 1004423676739420234) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698127515) (lf 89620667007004) (lf 14496366680) (lf 14698127515)) (node (lf 175926223028256) (lf 9298140877041540218896) (lf 175926223028256) (lf 175926223028256)) (node (lf 1135028616763637916) (lf 9298140903429819285568) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056891) (lf 1098953083654275080) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483134469) (lf 3162407) (lf 8117306064141126238228) (lf 2483134469)) (node (lf 3557138469) (lf 900827140072210486) (lf 3557138469) (lf 3557138469)) (node (lf 51132458688525) (lf 864776895999770652) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943819) (lf 14966390792) (lf 16040943819) (lf 16040943819))) (node (node (lf 24740152582149) (lf 3424599) (lf 11006410788) (lf 24740152582149)) (node (lf 11745452175) (lf 117658683621454) (lf 11745452175) (lf 11745452175)) (node (lf 51132995625029) (lf 981896874993221676) (lf 51132995625029) (lf 51132995625029)) (node (lf 16443662515) (lf 105014769811498) (lf 16443662515) (lf 16443662515))) (node (node (lf 1220629) (lf 89619861700624) (lf 11409358890) (lf 1220629)) (node (lf 135801968418967) (lf 6862999522521609830416) (lf 135801968418967) (lf 135801968418967)) (node (lf 51133398278219) (lf 864791189248278582) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284696) (lf 6124949611188743929864) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 10478164980977407000588) (lf 981874339434151964) (lf 972888576092618820) (lf 10478164980977407000588)) (node (lf 97926090784102505085681668) (lf 117653515894808) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1892581) (lf 981894675970031688) (lf 1892581) (lf 1892581)) (node (lf 2023615) (lf 90169349013516) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764852231) (lf 3309875) (lf 115458653700116) (lf 4764852231)) (node (lf 3691307015) (lf 102265520767034) (lf 3691307015) (lf 3691307015)) (node (lf 120960038027404) (lf 85767544750108) (lf 120960038027404) (lf 120960038027404)) (node (lf 110016382146554406048989228) (lf 1004413776973873164) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 112709673787525) (lf 3539297) (lf 7453376408669798318116) (lf 112709673787525)) (node (lf 1466419) (lf 131954482479188) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 1117010363385823276) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676557187077582389332) (lf 13557555274) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 98966516703364) (lf 981874338628845584) (lf 115460666966066) (lf 98966516703364)) (node (lf 16845856939) (lf 837748701165731856) (lf 16845856939) (lf 16845856939)) (node (lf 9224371956933029675162) (lf 7527172404258653405242) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980598971) (lf 7305649318299359805448) (lf 16980598971) (lf 16980598971))) (node (node (lf 14832345229) (lf 112155286855724) (lf 8707773038774536716358) (lf 14832345229)) (node (lf 1646665) (lf 900825483422728216) (lf 1646665) (lf 1646665)) (node (lf 7315726437) (lf 1135019264605536332) (lf 7315726437) (lf 7315726437)) (node (lf 17249050865) (lf 9002758782482003574796) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1677860873) (lf 3375425) (lf 8117477200926966628372) (lf 1677860873)) (node (lf 162730271342600) (lf 981891934036115520) (lf 162730271342600) (lf 162730271342600)) (node (lf 647185) (lf 981883680853491756) (lf 647185) (lf 647185)) (node (lf 1135039063399366860) (lf 1004396186398179364) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 11745239183) (lf 3211631) (lf 93469628776486) (lf 11745239183)) (node (lf 133602945163411) (lf 79167790186512) (lf 133602945163411) (lf 133602945163411)) (node (lf 9076798002144061571222) (lf 1080959575597416494) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1135041812513980596) (lf 122608834625604) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 48929945329673) (lf 107214866432024) (lf 111063962566726) (lf 48929945329673)) (node (lf 16980025501) (lf 9298059812248247402512) (lf 16980025501) (lf 16980025501)) (node (lf 6241820701) (lf 918839882334961728) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025498824900700) (lf 7748434226463977652232) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 1564827) (lf 900827139535339566) (lf 9002984000946279481426) (lf 1564827)) (node (lf 7047028745) (lf 963882476215304216) (lf 7047028745) (lf 7047028745)) (node (lf 7986815079) (lf 136347495596110) (lf 7986815079) (lf 7986815079)) (node (lf 3326217) (lf 129751768203276) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 548869) (lf 3326221) (lf 972854491232108556) (lf 548869)) (node (lf 1564815) (lf 107214061338670) (lf 9003074078436385194076) (lf 1564815)) (node (lf 13490503816) (lf 5637783576) (lf 13490503816) (lf 13490503816)) (node (lf 16040911047) (lf 1135039055815114830) (lf 16040911047) (lf 16040911047))) (node (node (lf 110510650499205) (lf 3522881) (lf 9002956945263654748180) (lf 110510650499205)) (node (lf 32438613270539) (lf 109962102161480) (lf 32438613270539) (lf 32438613270539)) (node (lf 925769) (lf 900819985864507436) (lf 925769) (lf 925769)) (node (lf 110620845065368920025317422) (lf 105014366863396) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1140957193) (lf 3178869) (lf 108862791794726) (lf 1140957193)) (node (lf 8929061901273685835922) (lf 79170071887888) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 66526426882133) (lf 9150449850652492824628) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 12818645060) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330573015638421454856) (lf 10939383832) (lf 118760812511306) (lf 10330573015638421454856)) (node (lf 138550948823196) (lf 9150503874056812068880) (lf 138550948823196) (lf 138550948823196)) (node (lf 51132995575837) (lf 9298077853035035983936) (lf 51132995575837) (lf 51132995575837)) (node (lf 16980599005) (lf 115457848393736) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1335435) (lf 3522845) (lf 8117540246923703418892) (lf 1335435)) (node (lf 105563922071696) (lf 107214463942708) (lf 105563922071696) (lf 105563922071696)) (node (lf 8634058123378647646346) (lf 85767544471580) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449976939) (lf 860264503768612872) (lf 7449976939) (lf 7449976939))) (node (node (lf 11476770955) (lf 3490127) (lf 7305676355290286866468) (lf 11476770955)) (node (lf 59926403964965) (lf 1080976071694614604) (lf 59926403964965) (lf 59926403964965)) (node (lf 120410953375891) (lf 1135012667535654956) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 1062972118746890278) (lf 1990771) (lf 1990771))) (node (node (lf 5570453523) (lf 3506557) (lf 9002956955159259398182) (lf 5570453523)) (node (lf 16443154597) (lf 864770297587662864) (lf 16443154597) (lf 16443154597)) (node (lf 8120901657) (lf 1116991671688085556) (lf 8120901657) (lf 8120901657)) (node (lf 70926621122665) (lf 1004423677276291154) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698373275) (lf 878301993364799516) (lf 134155183489116) (lf 14698373275)) (node (lf 1597507) (lf 900805692213133336) (lf 1597507) (lf 1597507)) (node (lf 761945) (lf 7896125307828606435400) (lf 761945) (lf 761945)) (node (lf 2105595) (lf 9002956938666584981512) (lf 2105595) (lf 2105595)))) (node (node (node (lf 9463472261) (lf 3309867) (lf 7748380189865518874644) (lf 9463472261)) (node (lf 88255274414894044026257412) (lf 963877534855512118) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 6241755149) (lf 900805692616146972) (lf 6241755149) (lf 6241755149)) (node (lf 9224444023324234301610) (lf 909832137216704520) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 42334217805837) (lf 3440987) (lf 120957285662756) (lf 42334217805837)) (node (lf 131403384938639) (lf 131954482479182) (lf 131403384938639) (lf 131403384938639)) (node (lf 64327135158293) (lf 119852807864364) (lf 64327135158293) (lf 64327135158293)) (node (lf 16309182643) (lf 122607492431922) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801187861) (lf 837759150552727568) (lf 1062942977796112426) (lf 46732801187861)) (node (lf 1107989974220062870) (lf 810727103401459728) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 138003542139091) (lf 900819986267308086) (lf 138003542139091) (lf 138003542139091)) (node (lf 140754200461528) (lf 7453115184498247565320) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 10537361549) (lf 1135014318951071772) (lf 990907372917112900) (lf 10537361549)) (node (lf 47834057990151) (lf 864790088797028376) (lf 47834057990151) (lf 47834057990151)) (node (lf 1925351) (lf 8855401035659521736776) (lf 1925351) (lf 1925351)) (node (lf 8658067577) (lf 8117306059743079727116) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 134150351650836) (lf 11208302727)) (node (lf 127005875364007) (lf 1116999922454822970) (lf 127005875364007) (lf 127005875364007)) (node (lf 5302214727) (lf 1116978477548601372) (lf 5302214727) (lf 5302214727)) (node (lf 132507057873101) (lf 1004396185324437524) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 918820095555379338) (lf 3309923) (lf 8707773020082839044132) (lf 918820095555379338)) (node (lf 92484965266054652776169490) (lf 1080981571400237142) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 119311441748167) (lf 1135039055815114796) (lf 119311441748167) (lf 119311441748167)) (node (lf 139104933028083) (lf 14497079384) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5838659603) (lf 1116999919636250640) (lf 134152364916786) (lf 5838659603)) (node (lf 138001260044443) (lf 864770298527350800) (lf 138001260044443) (lf 138001260044443)) (node (lf 6241869901) (lf 102260219166778) (lf 6241869901) (lf 6241869901)) (node (lf 16846119099) (lf 91268592222216) (lf 16846119099) (lf 16846119099))) (node (node (lf 221199) (lf 117658683621420) (lf 9003002008747719229510) (lf 221199)) (node (lf 7047028807) (lf 1116998268757737496) (lf 7047028807) (lf 7047028807)) (node (lf 7315693637) (lf 1135019264605585484) (lf 7315693637) (lf 7315693637)) (node (lf 1157563659344281792) (lf 8117333081340843999244) (lf 1157563659344281792) (lf 1157563659344281792))))) (node (node (node (node (lf 548875) (lf 3227925) (lf 1098955282677530636) (lf 548875)) (node (lf 2214830097) (lf 981891932828155950) (lf 2214830097) (lf 2214830097)) (node (lf 1663051) (lf 131948912214040) (lf 1663051) (lf 1663051)) (node (lf 15503777959) (lf 1117012562409111636) (lf 15503777959) (lf 15503777959))) (node (node (lf 109960357789828) (lf 3227973) (lf 990873288862040084) (lf 109960357789828)) (node (lf 90068884478223274941366282) (lf 963880277192015907) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1080963973643681836) (lf 1728595) (lf 1728595)) (node (lf 16040943791) (lf 1004418176631062564) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956877) (lf 3252619) (lf 120957419880486) (lf 9731956877)) (node (lf 64324987412501) (lf 702640709660016656) (lf 64324987412501) (lf 64324987412501)) (node (lf 5973401625) (lf 7896107282434980642868) (lf 5973401625) (lf 5973401625)) (node (lf 16712130791) (lf 1004418178912763974) (lf 16712130791) (lf 16712130791))) (node (node (lf 3959660571) (lf 117660831105048) (lf 134153975529546) (lf 3959660571)) (node (lf 516151) (lf 1080943082922950672) (lf 516151) (lf 516151)) (node (lf 139103053766861) (lf 1135012667535769664) (lf 139103053766861) (lf 139103053766861)) (node (lf 17249050861) (lf 129751499767816) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 7158066364012550996100) (lf 3490079) (lf 8707854071681992327180) (lf 7158066364012550996100)) (node (lf 352291) (lf 1116991671687872547) (lf 352291) (lf 352291)) (node (lf 6241755211) (lf 7084360458003596869660) (lf 6241755211) (lf 6241755211)) (node (lf 7449960523) (lf 1004393985495842824) (lf 7449960523) (lf 7449960523))) (node (node (lf 11476885643) (lf 3162451) (lf 8117333094534983532580) (lf 11476885643)) (node (lf 1351139264859291684) (lf 1117004870861127756) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 1089988771729391762) (lf 981894675969933356) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7986896947) (lf 14966669354) (lf 7986896947) (lf 7986896947))) (node (node (lf 14161191059) (lf 3408255) (lf 97867943788586) (lf 14161191059)) (node (lf 1499191) (lf 79170474704912) (lf 1499191) (lf 1499191)) (node (lf 136354006221000) (lf 1116991671688134708) (lf 136354006221000) (lf 136354006221000)) (node (lf 13872528070710259515496) (lf 1099000919121363032) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 51129237069845) (lf 900827138327379996) (lf 945864778902454340) (lf 51129237069845)) (node (lf 680003) (lf 1134992876326060056) (lf 680003) (lf 680003)) (node (lf 876645) (lf 109956800561224) (lf 876645) (lf 876645)) (node (lf 2105535) (lf 6051198665889813790732) (lf 2105535) (lf 2105535)))) (node (node (node (lf 11074117765) (lf 3522861) (lf 93468420816916) (lf 11074117765)) (node (lf 125355399856260) (lf 1135007172595253302) (lf 125355399856260) (lf 125355399856260)) (node (lf 59928551661581) (lf 9298059818845317169180) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792478765) (lf 1062972116733624328) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 81000834017453136398098442) (lf 3318163) (lf 891802890871013412) (lf 81000834017453136398098442)) (node (lf 16174669969) (lf 138551552344142) (lf 16174669969) (lf 16174669969)) (node (lf 64327403610181) (lf 117653516222508) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727329415253) (lf 1004423675128807474) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 99516339626131) (lf 918823943845543952) (lf 8707836073776157229098) (lf 99516339626131)) (node (lf 11585104751532957909034) (lf 9150395787665754980368) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 138003542139035) (lf 918834384776822838) (lf 138003542139035) (lf 138003542139035)) (node (lf 8389615675) (lf 666607516205088776) (lf 8389615675) (lf 8389615675))) (node (node (lf 10805813397) (lf 102265520603180) (lf 118754235842628) (lf 10805813397)) (node (lf 127008023060679) (lf 963869282075574296) (lf 127008023060679) (lf 127008023060679)) (node (lf 1990891) (lf 9298239987019668127816) (lf 1990891) (lf 1990891)) (node (lf 8658034801) (lf 6272640659568023879692) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208417415) (lf 3359035) (lf 990873288056537108) (lf 11208417415)) (node (lf 1035923583015338118) (lf 918839888039215168) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 5302181903) (lf 9298239962830412316700) (lf 5302181903) (lf 5302181903)) (node (lf 139104396091597) (lf 1004411578487455764) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 5301739535) (lf 3309929) (lf 8117540260117842952228) (lf 5301739535)) (node (lf 92487031319406406267060242) (lf 1080983770423492698) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 119311441649815) (lf 9298023799943902789678) (lf 119311441649815) (lf 119311441649815)) (node (lf 139104933028021) (lf 852031) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 12282159239) (lf 10939105304) (lf 13556596804) (lf 12282159239)) (node (lf 16980123835) (lf 9298023783451228373008) (lf 16980123835) (lf 16980123835)) (node (lf 68725718605909) (lf 7527172407557188288576) (lf 68725718605909) (lf 68725718605909)) (node (lf 70926889558125) (lf 8117315064743311228936) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 1319067) (lf 138549404860460) (lf 9002956974950468698186) (lf 1319067)) (node (lf 5973286981) (lf 963880277192015896) (lf 5973286981) (lf 5973286981)) (node (lf 6778560549) (lf 9298140910026889052236) (lf 6778560549) (lf 6778560549)) (node (lf 3227907) (lf 9395798028) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 9002902897670079692812) (lf 1204357)) (node (lf 4362346521) (lf 1135002774548742190) (lf 4362346521) (lf 4362346521)) (node (lf 99740291179273090748661770) (lf 1117010363385823256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8121032807) (lf 1135043453861691476) (lf 8121032807) (lf 8121032807))) (node (node (lf 1006739467) (lf 3162439) (lf 6272640672762163413028) (lf 1006739467)) (node (lf 129205167055019) (lf 1117002671837872200) (lf 129205167055019) (lf 129205167055019)) (node (lf 63228026216531) (lf 900825483422728236) (lf 63228026216531) (lf 63228026216531)) (node (lf 62129856946281) (lf 1062972118612672548) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805715085) (lf 3506553) (lf 909818389160558630) (lf 10805715085)) (node (lf 1387172460461703188) (lf 702640711941718032) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 5973385289) (lf 918833285667848244) (lf 5973385289) (lf 5973385289)) (node (lf 16577880247) (lf 1062972120894373958) (lf 16577880247) (lf 16577880247))) (node (node (lf 10537361555) (lf 136350381572120) (lf 129756465823826) (lf 10537361555)) (node (lf 1564855) (lf 1080943082922999824) (lf 1564855) (lf 1564855)) (node (lf 138553297944780) (lf 1116998268757901376) (lf 138553297944780) (lf 138553297944780)) (node (lf 16980549853) (lf 972852292208853000) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2483101701) (lf 3227941) (lf 90169885884436) (lf 2483101701)) (node (lf 1400995) (lf 878304194132918326) (lf 1400995) (lf 1400995)) (node (lf 59928551710789) (lf 9150395794262824747036) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846266603) (lf 1004400582565707784) (lf 16846266603) (lf 16846266603))) (node (node (lf 1155085) (lf 3424597) (lf 97867541135396) (lf 1155085)) (node (lf 11142328850567594852366) (lf 10939433038) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972369477) (lf 112155421147180) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577896691) (lf 1004418177033715754) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161240211) (lf 10939383875) (lf 115460130095146) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 7527055287578597376016) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 136354006221000) (lf 9150566944242804670516) (lf 136354006221000) (lf 136354006221000)) (node (lf 13872528070710125199448) (lf 1099008066416705644) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 85837127537679366701088780) (lf 89620667334684) (lf 1062958370958917700) (lf 85837127537679366701088780)) (node (lf 55531042086981) (lf 112155286667288) (lf 55531042086981) (lf 55531042086981)) (node (lf 876579) (lf 1117002666804363336) (lf 876579) (lf 876579)) (node (lf 2056383) (lf 9002677717688710758412) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617319431) (lf 3506479) (lf 9932668948) (lf 2617319431)) (node (lf 3691372583) (lf 900827140340645946) (lf 3691372583) (lf 3691372583)) (node (lf 130305886871693) (lf 8855355975473992138780) (lf 130305886871693) (lf 130305886871693)) (node (lf 62129722466349) (lf 12818939916) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 112709673787531) (lf 3473761) (lf 90166933356580) (lf 112709673787531)) (node (lf 16107552912) (lf 119859854393428) (lf 16107552912) (lf 16107552912)) (node (lf 51132995510293) (lf 138546787287084) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306045013) (lf 1826884) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 98966516703378) (lf 89619862028304) (lf 11945934898) (lf 98966516703378)) (node (lf 12550824091) (lf 7527091316375616405520) (lf 12550824091) (lf 12550824091)) (node (lf 138003407790235) (lf 1080963973643927606) (lf 138003407790235) (lf 138003407790235)) (node (lf 16980599027) (lf 6272631650169745866760) (lf 16980599027) (lf 16980599027))) (node (node (lf 10537312397) (lf 109964249595948) (lf 134148204068932) (lf 10537312397)) (node (lf 1035937878814244998) (lf 864791188308672536) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1990819) (lf 981896874993238092) (lf 1990819) (lf 1990819)) (node (lf 8657969217) (lf 7453232280287582666764) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1122313) (lf 3506491) (lf 8117459186528457113620) (lf 1122313)) (node (lf 7046750245) (lf 105564055699520) (lf 7046750245) (lf 7046750245)) (node (lf 647241) (lf 864790088797028396) (lf 647241) (lf 647241)) (node (lf 1080994218402152652) (lf 1004423673115541524) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 5301985295) (lf 3260781) (lf 1062939679261524004) (lf 5301985295)) (node (lf 102816485367955) (lf 1135039058432458864) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804116066455) (lf 918829986730311726) (lf 135804116066455) (lf 135804116066455)) (node (lf 9298276040563618513076) (lf 15839518828) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 13745439023113) (lf 107214463729688) (lf 852036) (lf 13745439023113)) (node (lf 12953493661) (lf 8043681215233716191248) (lf 12953493661) (lf 12953493661)) (node (lf 68725718605853) (lf 8855337980866691924032) (lf 68725718605853) (lf 68725718605853)) (node (lf 14020102025499227619420) (lf 7305676339897124077576) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1826977) (lf 837765199141748782) (lf 1062960569982451786) (lf 1826977)) (node (lf 48933166948361) (lf 1135017065582231576) (lf 48933166948361) (lf 48933166948361)) (node (lf 134156258156708) (lf 117653516222542) (lf 134156258156708) (lf 134156258156708)) (node (lf 3318163) (lf 118756651761676) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 909804097522712588) (lf 1204359)) (node (lf 532513) (lf 878304193998700596) (lf 532513) (lf 532513)) (node (lf 129206375243915) (lf 864776894657429532) (lf 129206375243915) (lf 129206375243915)) (node (lf 7584161865) (lf 122607492390962) (lf 7584161865) (lf 7584161865))) (node (node (lf 2885804043) (lf 3162443) (lf 8117315080136474017828) (lf 2885804043)) (node (lf 1053937981793255562) (lf 112161125466188) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102157552558725185994768402) (lf 963875879145439276) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 13577380161132323242088) (lf 14966636582) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 3422724115) (lf 3375485) (lf 1098969576328691750) (lf 3422724115)) (node (lf 99517816152213) (lf 9150287701274697891856) (lf 99517816152213) (lf 99517816152213)) (node (lf 48933972287513) (lf 9298077846437966217268) (lf 48933972287513) (lf 48933972287513)) (node (lf 9150697582724241866934) (lf 111063493050442) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12550627475) (lf 107212853051420) (lf 129756868477016) (lf 12550627475)) (node (lf 1441222253865320480) (lf 9150666003643397701648) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1135028616763637916) (lf 9150666030031676768320) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056887) (lf 7969885227341442498568) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630618117) (lf 3211559) (lf 738671709728833556) (lf 4630618117)) (node (lf 3020201989) (lf 100066497511478) (lf 3020201989) (lf 3020201989)) (node (lf 59928551710733) (lf 8043645193033766928412) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 105012487815176) (lf 16040943787) (lf 16040943787))) (node (node (lf 24740957921293) (lf 3490135) (lf 108862657576996) (lf 24740957921293)) (node (lf 16040452267) (lf 117660831105102) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045651) (lf 1080976068271767596) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880275) (lf 1062972119015325738) (lf 16577880275) (lf 16577880275))) (node (node (lf 15944596496403) (lf 783715955024183312) (lf 129753781469226) (lf 15944596496403)) (node (lf 135801968320663) (lf 7084360451406527102992) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398212635) (lf 864791189650931766) (lf 51133398212635) (lf 51133398212635)) (node (lf 140754200477940) (lf 6272523563778688778248) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 10478164982626875768844) (lf 981891931620196380) (lf 990902974870536260) (lf 10478164982626875768844)) (node (lf 97926681079912863791333380) (lf 119852807585816) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925349) (lf 1080973869248577608) (lf 1925349) (lf 1925349)) (node (lf 1958111) (lf 738667309266403340) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4764917767) (lf 3326259) (lf 118757188632596) (lf 4764917767)) (node (lf 6912663591) (lf 107214866595898) (lf 6912663591) (lf 6912663591)) (node (lf 129756131049612) (lf 981870486714171420) (lf 129756131049612) (lf 129756131049612)) (node (lf 110016824881924623630434348) (lf 105012756545548) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 112710479126669) (lf 3162467) (lf 8117459195324550135844) (lf 112710479126669)) (node (lf 32439284441139) (lf 136350381572180) (lf 32439284441139) (lf 32439284441139)) (node (lf 1761367) (lf 1080983764853276716) (lf 1761367) (lf 1761367)) (node (lf 112434676557187077582389300) (lf 14966931530) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1237015) (lf 981891930814890000) (lf 118759201898546) (lf 1237015)) (node (lf 16845856923) (lf 8855274904083629555728) (lf 16845856923) (lf 16845856923)) (node (lf 9224371956933029609626) (lf 900822185290563642) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846315739) (lf 7453223270889304653832) (lf 16846315739) (lf 16846315739))) (node (node (lf 8117288054694580748428) (lf 112163272884268) (lf 9002920943954426413126) (lf 8117288054694580748428)) (node (lf 4899528773) (lf 918839882200645656) (lf 4899528773) (lf 4899528773)) (node (lf 7852597349) (lf 963882476215369804) (lf 7852597349) (lf 7852597349)) (node (lf 17249050817) (lf 93467883945996) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 4899086345) (lf 3408193) (lf 9002920916466635718676) (lf 4899086345)) (node (lf 162734700544036) (lf 1080969474624847936) (lf 162734700544036) (lf 162734700544036)) (node (lf 630857) (lf 1080962874132037676) (lf 630857) (lf 630857)) (node (lf 1957999) (lf 1004400584444756004) (lf 1957999) (lf 1957999))) (node (node (lf 11745222795) (lf 3285391) (lf 7305676356389798494246) (lf 11745222795)) (node (lf 6863008549520194945170) (lf 810727101253746704) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 9076798002144061472918) (lf 9150422829054728552500) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1135043461982748852) (lf 122609103093828) (lf 1135043461982748852) (lf 1135043461982748852))) (node (node (lf 10330320810210796666888) (lf 107215269134360) (lf 118760544075846) (lf 10330320810210796666888)) (node (lf 105565599989916) (lf 918813494055895056) (lf 105565599989916) (lf 105565599989916)) (node (lf 8389369933) (lf 918839882737614912) (lf 8389369933) (lf 8389369933)) (node (lf 139105067245805) (lf 9002812823478508863496) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1826971) (lf 918841538044854318) (lf 9003002015344788996178) (lf 1826971)) (node (lf 57730333745161) (lf 981896874993221656) (lf 57730333745161) (lf 57730333745161)) (node (lf 7047274567) (lf 138546787287118) (lf 7047274567) (lf 7047274567)) (node (lf 3178765) (lf 134149814779916) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 90119) (lf 3457297) (lf 990868890010025996) (lf 90119)) (node (lf 1826959) (lf 963865988708352046) (lf 1099008059235991656) (lf 1826959)) (node (lf 118760746303624) (lf 131948912164888) (lf 118760746303624) (lf 118760746303624)) (node (lf 16040911015) (lf 1080981565829988436) (lf 16040911015) (lf 16040911015))) (node (node (lf 79174032212100) (lf 3547567) (lf 8117540251321749930004) (lf 79174032212100)) (node (lf 58827831877675) (lf 109964249645128) (lf 58827831877675) (lf 58827831877675)) (node (lf 598033) (lf 918834384642424876) (lf 598033) (lf 598033)) (node (lf 16175194347) (lf 122606552907812) (lf 16175194347) (lf 16175194347))) (node (node (lf 2214731789) (lf 3277173) (lf 111061815083046) (lf 2214731789)) (node (lf 1482805) (lf 79170474541072) (lf 1482805) (lf 1482805)) (node (lf 48934106603545) (lf 7527172400960118521908) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147447) (lf 129757338239044) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330573015638421438472) (lf 13086867480) (lf 120959835799626) (lf 10330573015638421438472)) (node (lf 138551351476380) (lf 9298077826646756917264) (lf 138551351476380) (lf 138551351476380)) (node (lf 68725718556701) (lf 105558754050112) (lf 68725718556701) (lf 68725718556701)) (node (lf 141304224719085) (lf 118756383326216) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1597579) (lf 3359007) (lf 972854492306014220) (lf 1597579)) (node (lf 1335331) (lf 107214463991860) (lf 1335331) (lf 1335331)) (node (lf 1053962173196812426) (lf 981870486713892892) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8255283307) (lf 860268901815189512) (lf 8255283307) (lf 8255283307))) (node (node (lf 13624254603) (lf 3211601) (lf 7453250307880231714852) (lf 13624254603)) (node (lf 59926403964941) (lf 1080976068271767619) (lf 59926403964941) (lf 59926403964941)) (node (lf 133605092909203) (lf 918844280247222316) (lf 133605092909203) (lf 133605092909203)) (node (lf 7852679251) (lf 1099000915765919782) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 3539325) (lf 990883184466690086) (lf 10134659219)) (node (lf 16443154581) (lf 900799095143497744) (lf 16443154581) (lf 16443154581)) (node (lf 66526426767385) (lf 1135006070466002996) (lf 66526426767385) (lf 66526426767385)) (node (lf 70926621122649) (lf 1062972121699680338) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 8043618171440365453450) (lf 878304192388087836) (lf 15838576744) (lf 8043618171440365453450)) (node (lf 565315) (lf 918820090991050776) (lf 565315) (lf 565315)) (node (lf 761889) (lf 8855355999663247949896) (lf 761889) (lf 761889)) (node (lf 2105591) (lf 990866691792273416) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000343173) (lf 3375405) (lf 8117315071340380995604) (lf 10000343173)) (node (lf 125906229436549) (lf 981891933365026870) (lf 125906229436549) (lf 125906229436549)) (node (lf 7315496973) (lf 900805693018800156) (lf 7315496973) (lf 7315496973)) (node (lf 1941613) (lf 1004418174752014344) (lf 1941613) (lf 1941613))) (node (node (lf 80999653353768227677749252) (lf 3490139) (lf 11006705700) (lf 80999653353768227677749252)) (node (lf 8781505959233624260750) (lf 136350381572174) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 51133264076869) (lf 131948912164908) (lf 51133264076869) (lf 51133264076869)) (node (lf 9224480056519836713138) (lf 1004413779524010034) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 83418980732527781374738436) (lf 864780748316999696) (lf 1098971775351947306) (lf 83418980732527781374738436)) (node (lf 9076653868811560468630) (lf 7896017190651223769104) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 121510733439131) (lf 900819986669961270) (lf 121510733439131) (lf 121510733439131)) (node (lf 2056315) (lf 6051198663690790535176) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 95668450738220) (lf 115455700910148) (lf 121506572230797)) (node (lf 98531217821735768226848834) (lf 900818886352863256) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1990887) (lf 9150548940839411433544) (lf 1990887) (lf 1990887)) (node (lf 8658067569) (lf 738667311682322444) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355786375) (lf 3473719) (lf 891794094777991188) (lf 13355786375)) (node (lf 127005338427527) (lf 1135014320964337722) (lf 127005338427527) (lf 127005338427527)) (node (lf 7449731147) (lf 1134992876326518812) (lf 7449731147) (lf 7449731147)) (node (lf 139104127639757) (lf 1004400583371014164) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 918820095354028164) (lf 3342691) (lf 8117513238520078680100) (lf 918820095354028164)) (node (lf 92487031319406406334308386) (lf 1117010366271782998) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 135804250415315) (lf 1135043453861691436) (lf 135804250415315) (lf 135804250415315)) (node (lf 136905641320629) (lf 14967046232) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5838921751) (lf 1134996725959720976) (lf 1098976173398458418) (lf 5838921751)) (node (lf 9224227823600260169882) (lf 864770298930003984) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 8389369947) (lf 1080966172667183162) (lf 8389369947) (lf 8389369947)) (node (lf 9298289549712696230074) (lf 747672309497905160) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 188431) (lf 117660831105068) (lf 1062958370959196230) (lf 188431)) (node (lf 4899528713) (lf 918844280247222296) (lf 4899528713) (lf 4899528713)) (node (lf 7315693605) (lf 8855401037858544992332) (lf 7315693605) (lf 7315693605)) (node (lf 3162371) (lf 765688909446594572) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 7969885229540465754124) (lf 77978150488493595035746308)) (node (lf 4362346525) (lf 1080959579020197934) (lf 4362346525) (lf 4362346525)) (node (lf 50033081294923) (lf 136347495596056) (lf 50033081294923) (lf 50033081294923)) (node (lf 1108016365720617126) (lf 1135026961187029076) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 109960827576454) (lf 3260741) (lf 8707854076080038838292) (lf 109960827576454)) (node (lf 90068884532266470469812234) (lf 1080973872671359048) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 918836583665713196) (lf 50033618231379) (lf 50033618231379)) (node (lf 16040911023) (lf 1004421475165995044) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956873) (lf 3375481) (lf 11140923430) (lf 9731956873)) (node (lf 64324987297813) (lf 6641530507245635469328) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426882121) (lf 8855337974269622157364) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130775) (lf 1004421477447696454) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107144219) (lf 119859854393368) (lf 118761349382226) (lf 6107144219)) (node (lf 516143) (lf 1116971880478785552) (lf 516143) (lf 516143)) (node (lf 121510733389981) (lf 963875879145603136) (lf 121510733389981) (lf 121510733389981)) (node (lf 17249050845) (lf 134149546344456) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1089541) (lf 3522847) (lf 1062926485121990668) (lf 1089541)) (node (lf 417827) (lf 1116991671687995444) (lf 417827) (lf 417827)) (node (lf 7315497035) (lf 7379508363183486566428) (lf 7315497035) (lf 7315497035)) (node (lf 8255266891) (lf 860280996443275272) (lf 8255266891) (lf 8255266891))) (node (node (lf 13624369291) (lf 3277139) (lf 765702103586127908) (lf 13624369291)) (node (lf 1433647) (lf 1135019264605519907) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 1080973869248479276) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8255332435) (lf 122606955561002) (lf 8255332435) (lf 8255332435))) (node (node (lf 12013723795) (lf 3506559) (lf 11409063978) (lf 12013723795)) (node (lf 65424633258023) (lf 1080943082922672144) (lf 65424633258023) (lf 65424633258023)) (node (lf 14564376776) (lf 1135006070466052148) (lf 14564376776) (lf 14564376776)) (node (lf 13872528070710259515480) (lf 1062972122370768988) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 18143888187405) (lf 918841536836894748) (lf 972886377069330500) (lf 18143888187405)) (node (lf 1630403) (lf 98959536521240) (lf 1630403) (lf 1630403)) (node (lf 876647) (lf 963880277192065096) (lf 876647) (lf 876647)) (node (lf 2056439) (lf 81373255860236) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 9002776801278559600660) (lf 11074183301)) (node (lf 1026919682161262724) (lf 1135014320695902262) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 59929625468941) (lf 918820091125661724) (lf 59929625468941) (lf 59929625468941)) (node (lf 62129722662957) (lf 1099000913752653832) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 81000834017453136196747268) (lf 3375457) (lf 945846087204765732) (lf 81000834017453136196747268)) (node (lf 16174817425) (lf 117658683621460) (lf 16174817425) (lf 16174817425)) (node (lf 48933972254741) (lf 119852807913516) (lf 48933972254741) (lf 48933972254741)) (node (lf 68727597867109) (lf 1062972119552196658) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 99516339626117) (lf 918841536031588368) (lf 8707854088174666743850) (lf 99516339626117)) (node (lf 11585104751532957909018) (lf 9297969740255699828752) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 138003407855819) (lf 918834385179476022) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332443) (lf 7748299118475156291592) (lf 8255332443) (lf 8255332443))) (node (node (lf 121506840682645) (lf 105564055535660) (lf 1098997064119550020) (lf 121506840682645)) (node (lf 118210990497927) (lf 1080962874132037656) (lf 118210990497927) (lf 118210990497927)) (node (lf 1925315) (lf 9298276015816687157320) (lf 1925315) (lf 1925315)) (node (lf 1056889) (lf 91268860657676) (lf 1056889) (lf 1056889)))) (node (node (node (lf 13355901063) (lf 3391803) (lf 81370840334356) (lf 13355901063)) (node (lf 1035927981061849222) (lf 918841539252813888) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12322920480632667160590) (lf 9298275991627431346204) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 139104127590605) (lf 1004413777510744084) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 5301723147) (lf 3178861) (lf 8707836070477622345764) (lf 5301723147)) (node (lf 102816619602099) (lf 1117012567442522202) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804250415255) (lf 7527172397661583638574) (lf 135804250415255) (lf 135804250415255)) (node (lf 136905641205941) (lf 1564776) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 14429642887) (lf 13086588952) (lf 14093533252) (lf 14429642887)) (node (lf 12550840477) (lf 7527172381168909221904) (lf 12550840477) (lf 12550840477)) (node (lf 51133398294557) (lf 900825483825446976) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727329366109) (lf 747672311913824264) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1319063) (lf 810743601377476654) (lf 8117540281008563880010) (lf 1319063)) (node (lf 7047028805) (lf 981894675969933336) (lf 7047028805) (lf 7047028805)) (node (lf 16443613413) (lf 9150666036628746534988) (lf 16443613413) (lf 16443613413)) (node (lf 3252619) (lf 108861046964236) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 7748542315054057996300) (lf 1335429)) (node (lf 270361) (lf 1135014320159031342) (lf 270361) (lf 270361)) (node (lf 99740291233316286277107722) (lf 1117024657037197336) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7047274569) (lf 9298276025712291807322) (lf 7047274569) (lf 7047274569))) (node (node (lf 1812045835) (lf 3211591) (lf 91270471270436) (lf 1812045835)) (node (lf 129204361715851) (lf 112161125417036) (lf 129204361715851) (lf 129204361715851)) (node (lf 50033618214931) (lf 918839882200645676) (lf 50033618214931) (lf 50033618214931)) (node (lf 70926084186217) (lf 1099000915631702052) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 10805715081) (lf 3539321) (lf 945847186716393510) (lf 10805715081)) (node (lf 12148170917) (lf 702640712344371216) (lf 12148170917) (lf 12148170917)) (node (lf 8120901717) (lf 8043699249423435006004) (lf 8120901717) (lf 8120901717)) (node (lf 16577781975) (lf 1099000917913403462) (lf 16577781975) (lf 16577781975))) (node (node (lf 10537361547) (lf 136352529055768) (lf 134154512400466) (lf 10537361547)) (node (lf 1564847) (lf 1116971880478834704) (lf 1564847) (lf 1564847)) (node (lf 121510666272924) (lf 1135012667535818816) (lf 121510666272924) (lf 121510666272924)) (node (lf 16980484317) (lf 74773770567688) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 4630585349) (lf 3309861) (lf 738671707312914452) (lf 4630585349)) (node (lf 1466531) (lf 864791194952532022) (lf 1466531) (lf 1466531)) (node (lf 42336231399437) (lf 8855274910680699322396) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726091) (lf 9127321608) (lf 15906726091) (lf 15906726091))) (node (node (lf 24740152582155) (lf 3359063) (lf 801730898189238308) (lf 24740152582155)) (node (lf 11142328850567594819598) (lf 5637783619) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610195) (lf 112155823800364) (lf 64327403610195) (lf 64327403610195)) (node (lf 16846332147) (lf 1004421475568648234) (lf 16846332147) (lf 16846332147))) (node (node (lf 14161436819) (lf 107212047581200) (lf 118758665027626) (lf 14161436819)) (node (lf 100617327796375) (lf 783705505234534416) (lf 100617327796375) (lf 100617327796375)) (node (lf 16644776136) (lf 9150666023434607001652) (lf 16644776136) (lf 16644776136)) (node (lf 136905775554777) (lf 5460866824533992112136) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 10478164982626875818004) (lf 107212853379100) (lf 1098987168514752580) (lf 10478164982626875818004)) (node (lf 46734412128261) (lf 5234851864) (lf 46734412128261) (lf 46734412128261)) (node (lf 942147) (lf 1135017065582280776) (lf 942147) (lf 942147)) (node (lf 2023663) (lf 6125057699778824273932) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764803079) (lf 3162419) (lf 108861583835156) (lf 4764803079)) (node (lf 3154436103) (lf 918836589504331834) (lf 3154436103) (lf 3154436103)) (node (lf 130306960629901) (lf 9150503880653881835548) (lf 130306960629901) (lf 130306960629901)) (node (lf 68726792233005) (lf 14966423564) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112710479093899) (lf 3490145) (lf 1062939679261229092) (lf 112710479093899)) (node (lf 131954281660560) (lf 131948912214051) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327672045589) (lf 981902372551442476) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305913909) (lf 13289119814) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 98966046916740) (lf 107212048072720) (lf 108863597101106) (lf 98966046916740)) (node (lf 16845856947) (lf 7527109330774125920272) (lf 16845856947) (lf 16845856947)) (node (lf 9224371956933029675210) (lf 8855401025763917086774) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16980599019) (lf 6567779555349635563528) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572181645) (lf 112155286667299) (lf 1099008059235991620) (lf 121506572181645)) (node (lf 8486466154191170060422) (lf 900819985864507416) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 8929278100447367282850) (lf 1080976068271784012) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1056833) (lf 747674510937079820) (lf 1056833) (lf 1056833)))) (node (node (node (lf 1677795335) (lf 3522875) (lf 9002902902068126203924) (lf 1677795335)) (node (lf 7046750217) (lf 107215269298240) (lf 7046750217) (lf 7046750217)) (node (lf 5302198289) (lf 918833285130780716) (lf 5302198289) (lf 5302198289)) (node (lf 1135039063399416012) (lf 1062972117538930708) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 9731956875) (lf 3309933) (lf 1098968476817358884) (lf 9731956875)) (node (lf 102816619585683) (lf 1135043458626453624) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798002144061571270) (lf 8855355985369596788782) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 1135043461982863540) (lf 16376127604) (lf 1135043461982863540) (lf 1135043461982863540))) (node (node (lf 48929945346057) (lf 100066497314840) (lf 15838576708) (lf 48929945346057)) (node (lf 16980123829) (lf 8855337954478412857360) (lf 16980123829) (lf 16980123829)) (node (lf 6241820749) (lf 9150485886046581620800) (lf 6241820749) (lf 6241820749)) (node (lf 14020102025499227553884) (lf 8707628889501600137224) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 1269911) (lf 864786796906020910) (lf 9003074068540780544074) (lf 1269911)) (node (lf 57729259970569) (lf 112155421147160) (lf 57729259970569) (lf 57729259970569)) (node (lf 1892455) (lf 119852807913550) (lf 1892455) (lf 1892455)) (node (lf 3326211) (lf 120955675049996) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 8707773006888699510796) (lf 1335431)) (node (lf 10805813393) (lf 864790095440904244) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173263995074) (lf 900805692213264412) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 8121032777) (lf 1826879) (lf 8121032777) (lf 8121032777))) (node (node (lf 5033517067) (lf 3195211) (lf 8707610890496253411364) (lf 5033517067)) (node (lf 1053944578863022218) (lf 112163272949836) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438002440724053245970) (lf 981890277923356716) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194349) (lf 122606687125542) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570207763) (lf 3391869) (lf 891803992664358950) (lf 5570207763)) (node (lf 134702322573477) (lf 9297861653864642740240) (lf 134702322573477) (lf 134702322573477)) (node (lf 66526426865689) (lf 98961684283444) (lf 66526426865689) (lf 66526426865689)) (node (lf 2039929) (lf 1062972121162809418) (lf 2039929) (lf 2039929))) (node (node (lf 14698111123) (lf 783715955829489692) (lf 134154915053656) (lf 14698111123)) (node (lf 1441222253865320480) (lf 9298239956233342550032) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 138553297830044) (lf 9298276011418640646208) (lf 138553297830044) (lf 138553297830044)) (node (lf 1007735) (lf 891787499989942280) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483200005) (lf 3424553) (lf 9002749779680795328532) (lf 2483200005)) (node (lf 6778363941) (lf 107214598160438) (lf 6778363941) (lf 6778363941)) (node (lf 6241755205) (lf 8855301932278463594524) (lf 6241755205) (lf 6241755205)) (node (lf 16846250187) (lf 122604673859592) (lf 16846250187) (lf 16846250187))) (node (node (lf 42333143965709) (lf 3277145) (lf 111061680865316) (lf 42333143965709)) (node (lf 11745419407) (lf 119857706909774) (lf 11745419407) (lf 11745419407)) (node (lf 51132995624981) (lf 1117004865827602476) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577880243) (lf 1099000916034355242) (lf 16577880243) (lf 16577880243))) (node (node (lf 29139004497941) (lf 878297594512916496) (lf 134151828045866) (lf 29139004497941)) (node (lf 855784546461073558) (lf 7379508356586416799760) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765696388745191374874) (lf 8855301946572114755638) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 1153058410315284696) (lf 76974940848136) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 86322065875085) (lf 1080953531236483100) (lf 111057654333508) (lf 86322065875085)) (node (lf 97926681115941660810297348) (lf 131948911886360) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990885) (lf 1117002666804412488) (lf 1990885) (lf 1990885)) (node (lf 1958079) (lf 7305649320498383061004) (lf 1958079) (lf 1958079)))) (node (node (node (lf 4765048839) (lf 3375413) (lf 120956211920916) (lf 4765048839)) (node (lf 56628540137479) (lf 107214866645050) (lf 56628540137479) (lf 56628540137479)) (node (lf 1062970472097464460) (lf 1080949679992717340) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 110016824868412175078228012) (lf 1062972117002059788) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 112710479093893) (lf 3195235) (lf 891802893152731172) (lf 112710479093893)) (node (lf 32439150206995) (lf 136352529055828) (lf 32439150206995) (lf 32439150206995)) (node (lf 48934106587207) (lf 1117012562409111596) (lf 48934106587207) (lf 48934106587207)) (node (lf 112434528969722038816768052) (lf 14094426194) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 1677910023) (lf 1080953530431176720) (lf 120958225186866) (lf 1677910023)) (node (lf 102816351084699) (lf 9297996761853464100880) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956382669815962) (lf 8043681238323460374586) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846315707) (lf 8117306057544056471560) (lf 16846315707) (lf 16846315707))) (node (node (lf 270363) (lf 10939383852) (lf 9002956972751445442630) (lf 270363)) (node (lf 57729259987013) (lf 105558351282200) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047258181) (lf 981896874993287244) (lf 7047258181) (lf 7047258181)) (node (lf 17249018097) (lf 765688907030675468) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 4899151881) (lf 3440961) (lf 7969939277134040809492) (lf 4899151881)) (node (lf 1400875) (lf 1080971125838446656) (lf 1400875) (lf 1400875)) (node (lf 7583932489) (lf 1116991671687872556) (lf 7583932489) (lf 7583932489)) (node (lf 7584211023) (lf 11006369828) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745222791) (lf 3457393) (lf 765703203097755686) (lf 11745222791)) (node (lf 8929061901273753084066) (lf 864770297587499024) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 9076798001593970114710) (lf 7527136372163099492404) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2023543) (lf 122609640030276) (lf 2023543) (lf 2023543))) (node (node (lf 84628054144109948558278664) (lf 109964249595928) (lf 13288407110) (lf 84628054144109948558278664)) (node (lf 138551351525556) (lf 918813494458548240) (lf 138551351525556) (lf 138551351525556)) (node (lf 6241755165) (lf 8043699256020504772672) (lf 6241755165) (lf 6241755165)) (node (lf 16980599029) (lf 9127362568) (lf 16980599029) (lf 16980599029))) (node (node (lf 1237135) (lf 95668451000366) (lf 1098993765584797778) (lf 1237135)) (node (lf 119310502125705) (lf 1080976068271767576) (lf 119310502125705) (lf 119310502125705)) (node (lf 7047274535) (lf 1080981565829988430) (lf 7047274535) (lf 7047274535)) (node (lf 3195149) (lf 891789696731480076) (lf 3195149) (lf 3195149)))))))
set_option maxRecDepth 524288 in
private def p38850 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x17042df85bb113a22b420b853907b212bc26e9171074e170c2df8ee7231e497c260849f024a047c8ae924720b94aa6323923d047217d294cc5b924d323bc48c88dc915f0abc136410ba47a467c4579299218649a40859170a54f0eac31485b8a54b1a9c354918f026e4572951c76f09ae1b8294fc22900760aa412252698b861704187830b20ba4574023812b0059042e0858429247a467c2e085bd24d220c43f488ad253e01140238ff520ba10dc22584d9230a466492d8424a53f49a441b87f511224a648618043074e22bc91e919f0bb2170c2e0802d253e417426c83ef077d4a7e08d88370fea224441887e9115a0e9c91e919f0bb204ac096915d231e1aa4260849f077e137494f5269821610a494c90c3008608a445785d9048a49a489b82a31fea203e022811301c5042e94c90c300860e9c11488af247a467c0858045008e3fd482e926311221fd441b926105464a72085d2992186010c457923d233e17642e185c1005a4a9444788910fe21fd4407883702164a7693491368217010c94e811b1dca3b9c1518ff50216044c82e80e1061e13640d4814aa53b08a4122926106164174095915ca53322bc2e185c1009200b42f8919d22e248f48cf85d925323fd4226803d253a4a949518248a54b0e9c93183c120ba1304096918ea5470c1c8b885f1233a11342e185c1009200b408d919f0bb216f4444888d0fd21fbc42b88f3062e457411786a905d60d2414f9137254318ac153865aa53f17042dd83db07be0f5c8be529d8be24a6e34c919ca53322bc0898049010d4a2e1838248821704440ea812902160382457c5c3002222bc9459171008248ce919905ca51722bc861803b25163fd2946c5f12186010c8b8528981c206fc0e58208915f170c2de8ee51dce4a3489b88af1fea0a7c0318061002204441ac8208915f4a3489b8065221645c494490c300ce45f41ef85fd0752007400885d90be2467422683bd045648f48cf85c10b7a4a642d98629230a109c44787f10be246742ec85c304920c1c19188aea53317641de88890fd223742dc86a9252f49e48ae5295877a197c949c88d25232434479528d80ca442c8b89289218617c48ce862b00ce45f41ef822b07521764946928b1fea113404c83bd111222343f487ef10862004479828d0196196c1578103251f1a4c16a528b80c601840088ee51dce4a2a088c1d102220382946c06300c200447728ee7054e3fd4945c11301c207440e28208a51301949445283895a463a935c5c30b7a0a72457c8af20b948f62f7919d250649ac91e85f3218645c402182290bde46742ec85c30b8216ec7728ee725160914183827504f2442c7c3806524d209bc1369137057e4a3c82e830922ba0cdc948802d02664a3410452918c560e9c2ec85c30b7e005402283031fea0d242268099051e0ef4937d26f10854a3e2e185c1008e00b4094928d822e021a945d23d0be6430c2f7919d0b8616f41529137053a0ae4944c275221549ae1f79170a4d3170c2dd827524d548f62f990c322e2010c1d385ef233a1764943923d24e60ef291ec5f3218617bc8ce92690126006c11485c30b7622243f4884304ea442c13682b9055e48f489b5287886a1134942d185014e3fd2941c8370fea22442f990c322e2010c1d385d9250211041de5281a4e645c2457c8af09ae131493fd1990a86463a457c8af120e496c370876f233149f63f889070dc149ee38d8171068549e62e185bf062e0d4c1815277854e0a8c8ce85f1218549d68c78543095d49ce1f7919aa4e32274937c919111149b634c865aa4d7442c15c826ca4d30a941549137014a3fd2933c027003611941ea917ca4cb0e9c931905d0046004c1dc83bd09a600f48cc8ff503ae054a931c5e9008213641e052618bd60c3c122525f8e3605c427d525d842207ac2d488271256233a92dc5390a86463c1d686a7023e128292cc8fd101d495e44e89190ff949560b18705030a1ccc48ac81911b22452928c38d02c21c1c19a873310c624ac487415b8eb2156a0aac15b002a0552048c0a501c1023e0488011011d001621780048cc30ec4928465d8cc216b432e52538252054221cc6290872197a928c6430162108a927c32520c9493605282b9053904a609481270411492e42b8919120948c6037802c800b001400192309137233444d524985720b52923c31d060148be9178842a48b246444e48958fd22252921c919108549061838158a47f008c0ac4897912e227a91ec62b051948ee1189232a4731fc44575237800a0004475c5fd07911fae3f588eaa46b08c401792338646092242cc7f110b1225e3f58896a46318a420a522f923223ba41ec91b107948b6118824891471fd4451424d8462093241dc919107548ae1188250a4532354403c901100d489e10f80d903b919ee0b5816f005919de33d85bd0ced48960b681690059488e3ac819b0ab54886038826e83d307a40f2874d06a21ddc90fc86d125624721cfc389073d1bf605e81088def1bf42df86f6858708cc1618298a43b146428b85031829486e90d84b3098e45ba90dd1710976463a90cd21922e610dc8c352198876112c8b64de9980214346f45217832e066c2125215a42a462c226916ca42b10f421b9176a427134c25d9196a42312245b7520f89062dda906c06900da0822905c3a7099e0eea904c21d0739) (ReplayFast.packedGroup 6 0x932810c0470119405680a8465204146de8db846523814bae32180b1053d4ba63e286d30ee94b7696e828ea5cf08ac02a8260851708b404c828aa5cb1a3c34685d68a53137c29443bb874e0eea147c22d01320a3a8d7d2e5239a0fac8d752cd854e4b32972c3f707c24782971cff502f63eba970c3f70bbe0efa96fc62b045a02642db828f25bb490c3fe52db9ee641340bd9136a5b3013c0a852d78f5e1e943a152d587261adc35d8366a5a700f496752d1845a027c147425184620942967c5e507814b3622685e50c560e9c1168099007a0a3c93783c09123233444852cb8be61bd2124c04d049109460268250a59317bc3c986f4a58f1e5437b52c5874e112c0d8926310864b0e449881190f22042960c7b10f4a4afe2f886a2a57b17142e38766a57716f42df8766a443183491052b9828a06da95bc5170b514ad63e49208873b1f2c1ce424f84620ca412752b3874e11042f283bc8b6f02642db52b1a50a1f643e052af875e168c1ec52ad82f613440a452ab813e0a3242bc91910ad093e027824ea55304dc2584333871a0cca3f7c037077a02043f7888aa54f140c2868bf8a4130e2490452a5806e0ef294ec3af00d60f62136c23300e20b0413642fb805a489417d8342a52f029c210528b891211e45be484f90f60816495884e83e707cc1028118a50f234440ec921103949462929250a50b1d5c3aa85d681d318ec34840e581ca004c0745283846609b293cc0a7084548861199220a4ef029c21252759106235e46c88d6a4d301341265261871a482292dc04b025200b2923c75303260d3a920c3930ec648f634387c0a46716841c987650f8122be3628137060122762dc92690cbd210e18684d9023a052a3fcc60300be0f2a3f7c91b0ff1042e085919a8fd3044c043410b82163e1c44e810b1f0e48cc3f79185075648f42ec85f122e246741fb8435077a22243f488dd115e210c13b910b2482496c8be85fd248e4a9a92dc5c10b7601c420583d6a48f170c2de85bb045a08bc89b915d05720a6c177826aa483467c2e085bf0d4e4a94941484382163e1c8b883f724661fbc8c283ab0bb217c48ce8435077a22243f48843248209dc88552418b86092400885f1233a18a42e185bb049209b400a804d055e0ae49238ff5226e026c93b828c915f042c7c3917107ee48cc3f79185075617642f8919d086a0ef444487e9115a210c314923d233e170c2df85bb1dca3b9c26e924124b649841818301069205c438d84fd068a01c493c9137013e491c4578290a4c30c5c920525b82364a9409b918f0982127a920c10b1f0e45c41fb92330fde46141d585d90be2467421a83bd11121fa446e923d233e170c2dd8ee522ba49ec11786a9254e17f42ff917d2442442a3a2c75b0f811d063a287a70e8148ce01b91708fdf1fbc1d3917091e71f6c3cc47ef8fde45c23f8d29110691fbe919810b1f0e48f48cf85d90b8617042de83f72482223444787ef0fe223cc483926124b6466493a842508524a142f8919d08c61dbc34c804d0cb216cc94586e0a50b042c44e8f86a4eb496c91e919f24c2042c7c383f724ea46648cf919d0ede102c34c8dc11b7a1f6c3ac8798a4ff22dc4958812a4b748f48cf92612466042c7c383f7248222243f488ad24fe14e42a1925b231e417435384a1023604948ae92870816368c2209284a50f11442c785f5009e0c740ac527fa46649962e085bd084d498626c84d3098241748cc918f025a4982920c5d90b8216f41de83bf0852134c260927f084948ce0858f87247a467c2ec8023014e3fd40189171074e0fdc9199265077e49049309198a467042c7c39233250b467493ac5f1113948ce44687ef1002042c7c380a71fea02c489b9277012616da44ec27921851fd63b7844f0cbd16de0188447020a032a085d171247a467c91986a7231e16dc2d9810b0126008c2ec85c10b7e4a1c8cc84d3248249cc1dc88890fd222743fa8ff5014e4a148c247f5a50e466408592410fea49d2943d23d233e48cc2db85b30216008c2ec9287230a02c40539261226e3fd493b844307de1fd41dc919d111a1a643f788f30cb54a3644a8888a50f10ac085923d233e48cc353918f0b6e16cc04980230bb217042df927324ca22243f4889d250b105c29c84aea4eb48f48cf92330d52457408580130b8617d418b8248a483112c2199284a46748cc8b89241021549862e085bf098249d2920d24108863fd2920c4290026029c089918501d210cc0ed9198a46748cc8ce9171074e17c486182290216024c011801b247a467c2ec85c10b763b9c939926511121fa444e88dd0fea3fd405380a5230a44dc31885b9082e17fc29c910b0bfa45f41ec85c30b8216fc2dd826f095e497a3fac5d9247a467c085917124e6499444887f5106e22343f788010be2430c946801b2482461494e88890fd2210c2f890c30452024c00d85c30b760a8c3188275051a22bc88552418452024c0118013016244dc15180cf24c209140d4924120b948ce085923d233e17648b8928724e6499444687ef246623cc8c280b1014e44dc7fa92678c560a9c9365247845a08bc94b9136a46718a408592a9218645c494383a7012616ec91987e9113a491c20a840124cd48ce8b883a70216004c91e919f0b8622249319232a48f48f48cf862902164aa48619171250e0e9c04980230036)) (q (ReplayFast.packedGroup 6 0x2f437e81e503714c1602280e125fb006c04352e197a230d40aa8d2d028240d296fc5e9267d4b4e5178a2d05920b3c6748d3718fe1a0432982ad0ef61a7414185dd0dbe184c47d85b8a59f095484b52c5809248b295bc7c90b0216a2956c8d70b514aae43b88daa54b04dc3628302a547004400e8158a52b205c0c252898eea178c3bb526184664c12162c39705894956025928885f70e5417d524d874e4a5291ec7052639482e11992fc8fdf0e9c3f749318a264952497d06b261124b601992ac92571f3c95b49298bc64a8a3fac5e30fe91bf610686fc9243168498f491f854e4b7a48dc44d25a5246601b92e08eaf1d5c91e491384664c321cec389073924361d392ce920f0e9c952490180824b12475c631255516de15385b691b30ea447548cd8fae4982088c0450221210e0208842918f08d492642e5845e0b9215ac38f05690a461168290851b08b414643c787520f1a1e5c3a907950cd61c6833484c308ac13042b7871e0ada159c38f056510561d5841486630e34198434d87160d32122c22904890bb611782ec85d708bc17542e7845e0b9a1cdc38907350ef61d383bc910f010490543b9874e0ee21e0c3a70781127e1d6849e87930ea41e4449b875a126a24ec3ad093920ae443882a910b221c4424877910e21da435c88710d52136443884c83d723640f5482391b2208a452c8d9114921e646c88c690132364404481991b22062007c879001d20e643c8838900b21e440247fb90f21fea42ec87910b91fce46687f29007233440148b1919a22c247fc90111fd214e48088529083240442048b5922622d2430c91310c122ee48988ba91fb248448f48c39242230a437c92110dd2126490884891c724ac47147f792561fda460c92b118122de49588b690db24ac43648639256218a47dc8fd120d232e47e88ca917f23f445f48a9921a22a2450c90d1141200648688008d0b246c34248a79236229a46ec91911b91f9e48c87e6915b246445647a392621e8a473c92d0f45239649787a291c724a43d1468591f61a122dcc8e30b71238647085b891bf237c2dc48dd91ba16e2417c8e70b7120b647285b883d720b40f5482b905e07aa413c82b03d51fde41381ea801f1fdc00747f38fe6003a3f6c7ed001d1f9e3f3800e869f0e2c1a7435187160d42209c3ab0825105e1d5841689430eb42505337846a4cda0adc5a102b54cae10e932aa5eb08cc97a5303846a4c0a124c23104914d763eb9208a5a318c4968529787624a5a954c6c5255149de1d89276a4c70e9c931529f8bce4a7a923c38b248d49e61d892788ff30ea43fc52238b22488a163c397058d092e118824a853308d414c429d846a0a7214dc2350535155e2d08556884f0ec421344218762108220fc3b1083d0d061ca8340868b0e541a24347872a0d1a254c3b309510d9e1c9836684df08cc137426b846609aa138c23304e10a7e11a829e858702a416142fd846e0bf2180c237060112c61d984b089570ecc2554269846609a21ebc3af07ad13fe2d184fe89fb168c27e44fb8b4613ea19fc395067d0d0e1ca8342860b08dc18242ff846e0bfa181c23706050a8611a82a087b30ebc1ec43d5875e0f521e8c3af07a10f4e1d783d288470ec4211442587621092257c3b3095d13de2d184f689f3168c27c455f8b42157a2adc5a10ab515662d085588abb16842ae52178762485a998c3af26614d6e2f89268a5e70ecc97952eb846a4baa127c5f3049d497e2d1925e915f08dc457527b872a49ea9acc921123e1dd29abc1411a594d560ec8154a6a706049a8c8d3102f244c40b534f8af234b2136c60d04d94d367e79111054e43ea414c82903d54d2e2bc9274a69301041df534782964b0c1df483f922620fa45ec8d9117921964898864a68b01a41045343a4960ba29a0d33b0dbd4cfe36f933d877e4cee4488908a093047488e5045a08a412299ccd37059e2d3299bc2bb01520a7299ac60b0e794cce33186690bad056e0d1815a858b1f041628208a66301c430683d881ff03fc07e802c877f0e9c1df532f80321704126532d8b920084941532b8fae16a2945c4812515445e23c8cc8a0ff1f5c28c857b02824c4c9439324a0d741ac25b84d1099a41a2835d07f098a1304835507fa0fe13648e144ad876612b2822d32b208a136488b532b898a130482153298af649d2993c23100924bd42dd824ca64b083c991c18d036d4c8626291c4a38f136426291c6a63f068c07b8208a63b1f3c98c848f1182230c4958921119e22e495b81e109c14c6e3e785170af64c4c10888db036e20964438824a4eb087493a531983261d4c900c48f0a7d40ee81d90cf206e12fc8695089a39a422426a9200a62f1a2434385d6a62b234c488c91312214c4e108857b0b514c46032930f808e021a986c2b905354c2e42b8888a61341c48e784b92391449684891d1098647f288ec3a70082052496183be895b1b142565049a0924494261911ca60f39e479484c31e1112b609b84aca60b1f6c91e92f10bad49d63eb85a924ea0e7a981c3b10c86175a980c04900ca021a97fc0190042021a97ed2f125e94bee023815325f3007404352f78b4614c297ac06504dd4bce2d085a309514bc630586070f810ba611782e8a1cf0ecc09684aca077439c81c84bb2075439e26a84c321cd48f63ed923ca5df0ecc25652ed8be2) (q (ReplayFast.packedGroup 6 0x4fbc5ce847b1c054fbe2448479171d0ace14082b2a7db0c749b753eb839a04a29f2d3e5073d4fa610e93e785021d4c0c9839b06a24f96437887ca7c702949f0c63905390ad642782b4a7bf4f7c5c7847516f14f7e243847b1b694f76238848308fa2dc29edc18f0ade4ae29ecc04501c1209e413881702f94f5e2f786f4a7ab16fc12853d38c820a7a9e8c13f041606da9e7c74b0eed206640c886898af16042be8c56a79b05a419f53c98af2085c9e453cb82e213f29e4c519278f16a498f877483d30a040f453c587660ec42ac53c38836068c2ae53c18db2051484841b3902a06ca9dfc1670e124c326b4c74d0e9635a212bc257037120260c6874d101206e29dec2570ee94eee02580e0a773063c29f53b7807a0ef49dac0cb2767201444953b1a4720ef29d7c7eb11154eb628c932aa75704a40ab53a9808e02ec01653a78176021a9d2d31f0b514e8e40b887f073d4e26108851902824e2498953a18cda1a8a9cfc04702ad4e762de85cd0df14e6e2f9824a969b0a7414c864316994e66916824b002649aa9cbc14103694e5646188d0a7270e7c0dc93919046220a0cbcd05077d06560ca819700594e3e0b08184a71b1ae4873538b84120cdc1635389a6a2061a9c3c65f270b201447c53838e261f029c0c6bf0f814dfe34182b4a6df013c91548338fd620ca9b6c6a911b94d66451882ca69f1edc1635339831a1d341a84fe38c720a6a69cc7cb1a5b0e7c3bb8d2591fa21f268dc28106a134463f588f09a0b20e444945418ea6103c2a04cfd873e21340c24ce9a44a0d1263fc7650abd30d6384816709c5206e460881a969b06942ae4821903a20a2404c77704af209449340b79a4a095c9ac80b706f2164c33687db26da201e06e84628567064c3a9835083cb3f8c154914c816f30d468d8b4d2672084405b8d050736220c40488231a22079205bc2111a4a095c3ed80b706da0b2c63f8cfd19d202f40c680eb050206e440d8821040a201c15982730211346e61a93391a4a0b3c9b748d58326150212bc2571a724d3c9b742579a4a34e49bf8b4d0596095c1b5934f18fe33a467e82810906346c10d88d51a5a44e269ac065250534b614d829925d6199406b845e91ab1d343e4858f1a6a34b40c9835110ea21b446b8879123a16a429f84b70ee9095e6928c7f26fe2d3461a8d390b020b2c67480eb04361f2468886fd100e235412b85a8a6ff0b3c692537d82c606129bdc5f104954de630683d6a6ef07e408c5375831e15d49b9c74b0a814dc6058845aa6df341412b927483d31d343bb81e9123a081415a5369834a1d942ae4bd1828206da12bc25717a14d5e1078d378faa0e7a688c07b17a102de05b93571a364da43368d371a220de49b6c2d126d71a2c3515369816e34441bc82d91a6f02dc68893571a36164c06e8d250cda118a692cd3708f234929b3c80911054d5e05b8d1106f2341463f837319fa4d941408ce926ae120c5a65357859a4d5a9b2c21d0fae0e7c43e88490556111c1565357890234da984c04924554b4e94381b89a2330d499c8c3517a234445a6807b1a5a050428c932926123412688cbd1186a344499c8c3525a602da970c18d03714b4e291821125a616a499587d325c23412969c21111a2236c40e888526ba34141b68cfd031a4d5c0db4d11986a344496993398af634b2969d339016e4d649b28d0524ea431428092d2a6cb31fc1b682c919fa33a4140936508c6199c337829b049642b29b2c24901aa0a648565363814e039a99ccbd1186a02dc99c93599a3611c469253398ac208442c68d351a5a063c0a08519036e49d440e8d0511a216a43e992e1859e34da481c885120548e63f38888a40306dc40ac81d102902de69c934f016d43b609d81dc909b206444140b797a202dc69c87c9042e148c2d488db110a21349048d04945f063c3a59200909b02dc242848726711d2634182b68d9b48e444740b797a228bc3a4836b18fe33f405b824b245a092442640b78e9202dc69c8bd121da085c9a786cc8e9330d469c80b71a224b84108858125a61b363e487490a0216a469688d10d9a4d629b0c8fd11cd4d7e2d48777263f23f4468529582c64a5205bcbd1016e28be5178d04a63b03740ee4a2f9a724d3c3e58215073e220c46b8a2ea5a748b4024840a9e6f22444164a2fa656095e28c8d2c816f34e405b825706d631fc125922d049233f4426c5bd0be2004c027884c945b238c467484d844234e442685610ace07740cd8d34909b21345a684831a361806231845d0b1e109a12bcd11186a31fc125922d049217c4024804f0f921604108840b0a0216a446888d5109223f447f8bd10c022d349ab82568c030b3c9698d370282194c831425780f602f479b40b7a5c234e45e890ed269e02da05dc06100c6082205bc50106d633f43a68c7f145e28b44268b4d042601ec3e485a9119e234446a820510da23f440392890eee194c3268d37059633a40758281056a0acc08483510c02095c05b80bb03221fce3f9882c909b0b3c42687c71a6d43b65e88d39269e085c3e4836b19fa1d3463f884d169a34b428c90ed0b52076c46788d11f8621b447e80c10eee346c153858f06a2064c69a484d8e9a0b241678ce91a6e0a0432982ad0eee2134493530d83d62392984c21118fe02f40de8821100e1bf424480eb1a6e0b2c67441e598fe) (ReplayFast.packedGroup 6 0x18a434c9482a92f0d4c1815489813618a4a4444398bfa0fac21c548f8c560a9c147548d84f23eeaa45c2771f6d522621e8414a90b20440a454138e36504aa3ec3d107b2019c205547b80860912366c6cd078151e616b82751e09225e44b8e80a8c308ac12d825d0fe54f9e1079392a4ef049435984a0a46f51fc4724f338bde1bea78ec885122d23d647d88f49e270bac42e882e9def22141cf4ebb8fa20e7a74dc44912190166115809d00b2003a72ec12d02a5392e2de8e498b9a1bca722c3270ded39064848e399122498a44bc89728f138ce00a802301c538be315865a9c4f006c0714e2587824a4c32d4897912e397416b8273022639226aec5bf0b9a19e2678c4c10dbd225e13a82d68feb115493b47f18c561fd21c0c53b082d0b5e1c082d7290a3a6c13c9445292e38ca3dac7f10cb510e602b87b487c3033c2ba843887033a6c6ae83811c72225c74d947b290a0a8ca444381a90a0b5c13c8d5d19e2521416b85e107c210a474d947d07260e541cb8e25048a3904183826904d6511444b801b0b8a38f4a5482a1077a38bc449888d0c560264402929107013896678948505ae17841f084291d3651f441b88911c8a523c74d4d5d9d363574a4282d704f23894678948505ae178474d83930722392c122830706125114a308e269c97521416b85e107c210a474d947d106e2244722d48b07793906a4282d70bc208e474d82451dee5232712ce9b288a33c47128e9b28f6521416b85e107c210a4a3e94a9077a22249228e391c8238bc1528e4b08aa391404f863108ca105271cd48504f20b5a712ce9b1abb5214a4c82d699e3521474d8043006a523a44bd4451c491ed623283c885af3a6ca228e9b28fa3c4ca42823907c21ed41c981fb072e0e44724803505ae38e444b8f3308ae115477b8f050aba3c741f88405246e11946788db11ade3574449821d10724f9c1224897a90a3a6c44b82a51d75225e7248e391e0a48dc4469291112e0f8421483970722196c34982d285af38e472e82d7290a3a6c1518ebba8f63aea71cd485047238e216bc2d71e665214724803504723a6ca598ef7048952ce41b88911e0a48dea42803507c210a41f883bc85af191c16b48978c5618a475d94871e3900162328005112e48daa58c89708290b5e3df87ad072e0e440f986a305ad521674094851d3552be35c92eea95b047c0a443e19d3652141f0489b913620b2a42c395072e5212a54c3df07ee3902a42d485295152ae2e28678a9530e541cb8269294f0044126547b87260e541cb8e93853651ec14c4e399c7217842ef8e849c733c142f68e9287c33a6c71c944528fa3c4c7828e4907c20e541cb826904d6006c2e28423080a3c74232842b1b4152960ec83829c733a6c7408279288a38e2a51c5bb0b8a19d2a50c9150301527e2028532a93b18dc93c54958bde1e44379504989b24122a25c5cd0de93bde7408307292a512c77b549b802200740ab544b87260e44a255495860e52541858ec0a933511413c8e3ca92f0e4c1ca839704d2007418285c704d552561c98395072e0bfc17e85c7003a09c2a45c3df07ee522aa49c5c524f1524604c80caa91f511471e548da88a392aa45d4451c815226a228e2ea90f0e4c1cb864301620a82a42c5bb04d5520e217865aa81718ac46e4de99bd2502c5fd54818c6210526f4c4dd0a1637a2a39c5dd061a51caa3fc0f503d551ce3549472a8fb0e541cb860d00e209c2a3dc5c5003609c293bc63724ed51e61cb839105a151de033808ca8eb019c1eb54738e52134436f54718d460b4a60ec37b183951be35c86f2a8db04dc3628304a8d7516c06554698be60932a33c393072e515aa32c29b053216f4009824ca8c70e4c1cb8fe2a8c307541be545f8d760bfaa2ec099019d516e4008834a8b30e4c1c8837ea8af029414c545587d617f402b83caa8a7139487354518d66049424f544f825a055a1c0c3930722197c067876903520e02915c5bf002a48aaa26c6a90dbd512e3c9837ea8930124a23c5f3245551161ca83972887019413454278a26509aa20c38b0e9a238a5bbc86310f52dc65bb848908f22dc25bbcb7708f636caa1fc5c707aa50f625384fea7031b0c9c0543b8e9a1ddaa1cc0ab01421172918c209281248c2a1bc70502c6085c0c08813116e50d627183c3080950ce0d287650ab54f1e3e493c6a86303dc07c802ca85f06343a6834ea85b1c240b38334a8570a0499c54298b0206e2a13c1630e0a13825dbc479176d50962f683bea8475024016542190d6236a178d225005a0bc41a1525b814a08d492d53f1a7e2121423c8db4a83f121423a8c5ea83b11e4625541b8a021484292850b09ee2fb2a0cc211031e15a4969d2d30b5150060b087070669371e8d3872923552fcea008c0f0a2a2fca60acc151b8d505e6138ce10ad230aa613c5670b02309a6afc74d1abd30562918c14a82b194c3bd541382e213faa08c2170309371ea078dc70a4a2fb2a07c50b0a1a2fca60ac5210a123052a06c7050e5d322e0b081631915502e2928de8a81304d40988208a80f19543288ce6a80b15f42bf856518d5500e29185191b7d5006290851717d54ffe0238152a7fb15f42bf857718cd4fee30d9088971f120c2388b8ea7f30e4c0cc8208a7ef066c20c855ca7eb37ec23d8b96a7e715e428c9274a7e3372c23a8e02a7df)))) (q (q (ReplayFast.packedGroup 6 0x2ff2316c09b0a0202d42d08075008e3c6c390845b17fa060c2328813116e138a2c5c5b31bd63b2c76a84bb089600f477885df07822224456853b0942046c922809b0826554c44788cb11f6224c40280b50c5a011c2c58f1b8dbe0c1c0a88e2b835211ec064458b8b461c7c29a858b07fe1194744462d9bd63b5425d844b007a3bc42ef83c1111222b4aa9853b0c5216843168e2b07ee36ea715ce351c9a3a8c715462d9bd63b2c76a84bb089600f477885df07822224456853b248a026c209888b0fd6223c46585af07b618b477dc4790c4118b62808ef10e4a1c842d9853b0942046caa980b50b16386c316458b8b423bec96c81a90b1653c436984611a2d3bee18e8ec28c5f168c2ff85fd1d3e4cc477d462d8c5a18bc47288bd0a76126c250816528693b2e6f583e11de21eac3dc873b1d963bf47848f010e52132478d853b1e5f53f477f4f1b8b423832765c7b907c21eac39d8deb1de23be476587291dcd3b2e01e85df1e5e542c44587eb1e363b2a9b7c04700ca0232797c4d3098e3cb278dc03d0bbe16842d885ff0bfa3c44269950b1c1a223c2b395149e23168c75393311e2d3b2e7658f231e5a131ca7e85a11e5214ec7064ecb807a177c2d084d32a16223c47d8ecb1c1a159c2b486db0dc6385463286a50d521a9c18383731d9204ac1814ecb89a6177c2d185a107664aa409684b10d4a17342df86db0dbe1da43b7830726de3c6c1858ecf1e223b2a78dc5df1d2a3a3c788c3f32a0137ae1f08dea9d9b168c1ed85349bd737ac01e8f029bd73cc4a7e8f250d4e3bc42ee8f1b0136558c6f58ecd1e06130421b85a30b4237746ef8dd10782125c20894cf111137aea7e8f251de21ef43d585a30b423cbc21e86a30d3237ac6f3848f1bc13b36114822f1d223b34751c5f127d92a6e2d185ff0bfa3a8c9988f1087c302d477895592a920f84781845b1535533e92283ab2a9a105254dc437007a3bc42ef94ff1e4a026c1d585a30b42533c6ee8ddf1ba22a6c1e08495092e1044444954d8fce237402883c52a99533e21b94ff1e4a533c2d185a11976123c65c54cf849e3a4415482a31e5e3ae42f7955e87c3552404d94ff0f6610ecab195650bbe00f4a67954f07de0ef4449888d100a0f8479385ef0af6033c1278e8d05463ad4aafc7932995553e21d94ff2a9e557c79354cf8976533aab2c43b29fe1ecc2d08eff0a76533c2bc8ded0f263c1c65d824f05523a1aab1c0b508b5558631c8672aa9353fc05a8f191e363bf422584bb2a923c7c22d955f8b42377c2b387931bc95526a7f8f191e363bf425d844b016a191caa48461196d0f86450880107c1557640280c8aab737dc23d8b92aab353fc05a81f503fa168473a8e6f03ba39c429d955918c212ec73555599cde39d4a7f8e710a7602d43d985a10af6533c2c08e0f0f26117aaabc5e12aab00ec12255538a7649daaa8c7eb0c41553e227803d07822224449888d248a20141f0d29107c155362fb92af1e21552e35d812b06420c0aaa4c2a9049e3a2a1f0c09b0c520e0420b83e10552093c74643e181360f82a3dc5ed28f5551e22894eeaa8b11e46e2554388a64a5aaa0c05f0c060f22a9fc6b3093d54f66fe84791c254bde2d185a109564bcc00e85c7255d1fb63f688a1291123263d587b925ed2316153945c80b31aa440885e9074e0c34421811d0dc21b7c105818f0d620bac17485750a7e058446288c910ca21dc415940100b24ce2a9dc163042e14343e49539a6a616a2a9bc5bd053d54d603392aeaa6749f444754ab8b7652aaa98c4791c1554be2d0879108ae1652a96c437078154ae1e08d0528f51fc615387f0aa53168c2d08421083e008c2e684b0a90b521444955278b42319c2b48e0eaa4b1684a91c0b10c86109aa90c6bb0605547e3ca8598aa3b1da42cc551b80360382a7bc76929ed54663de87ab0d46545ea8b847108f22ffaa8bcbf70902301a079cc0508f23032077c0ef01e61f9aa8ac8fb0db509462f98250aa270d4c1bf4ba98b422ea2a88c5a30b4253eaa87c5a30b420f441e985c50036109aa86c35306f9542e22583c0aa1304ac0ab4ba9981615a45d44bbd977a159c5e155078d761beaa82c0f526fd540e1ff94e8856b03d434182b4a4131f5490455018c421a4c33954fd8b461684a7e52f78e7a4bdaa7fc6b925e553f609684aaa9f70ecc95454f98f2e53de0ec8598a9eb012497654f38e3e4bdaa78c5f106464dbaa77c5a129db18dc20f54eb8b421e5c2ca54e980ce0f4aa73c6770ce618dc22d477b8f921dea1f5c70502c61f441cf887f102e22ec488818509c60fac39954e598ce538e2b38c60a9c31f2c696c74b1a5938962f28e248d631ac43a682eaa6f301c49bc54df8af21b4449593150e5d5376a0f941da83a3112a6dc7df0e851d163ed8744a6ef50249774f5783da4dda7a4c349053d0e0604d843b07013d1e7a4830b061a3d1a7a4cf49061e3d5aa6cc3030b9a0a7aa6bd433084d22c6458885aa9ab1edc35154d3a53249b2a67c48d0ac2533aa68c7590aad533e2ab853b0876377aa66c53b1bbd532e31c8678a99318e433a54c785724f82a62c5c704dd530e31b8422a98314945fc54bf853a52f62e29282a4db111c93654bb84f246a2a5cc09b087a032aa5bc013053952d629b94990fbe1f02a59c279206952a60cd855ea93314dc387852ea907) (q (ReplayFast.packedGroup 6 0x3c3a6f5c62b0e3e176c92686110ed21a9496548359dd63bc4a92824f10691846315822d0bb60e9c1de8889111a237494886110cb520d622785db1e123afc01e83f3077a0a9c3158893249a2014a2e81a9184d1256027922c851f05947788e211d7a125473b8835051e53f479348358b4617fc2fe8e6e851f0a3c13c8e4c851f168411485e12a4a38c441a828f0c46107c2138023002610a401d82751d4a4c440818ea1292120d604c95251c6200ec2d087fd1062555c13c8275060e393475280472622040ca4880c7085206a491f8420851f0eb492188dd051e1acc35383491d9e552c79a44959d7a0594a928e211c623bc42f082290c5620d41f08deb1ce23bc43de87ab0d4612526f5c8351d7a059477883b10b46168495495291cce10a46f58e6a9c9f393c6144deb87c200ec2f083a71bd60ef424dc49b07be39b26f5c62b04522224449924311ba20e4a4782e1253d12561d685a30b421a64a698cd9092a337241acebd02ca38846f588349d47224c4029490906b16842108023002654947188ef1088e18ac2f092351d4620d291ac62b0076178494f830724da23dc401945d035205426f5cebd0c560594a928e211c6200ec77885e1085237ac0d4945d100a23e49364deb82ca38846f58ebc9d474a449364deb885218ac04c95251c6200ec77885e11bd63a8c91a4deb8c56549471885e124da18ac04c87b304061eac3dc88ef11f2490c41c948f051a4a7c13c8349055e09d418383850f323a7471d954b00ca37aa613c5a1184d3af675e8164a46b4a7c765c30702a93af6a928eac9c630aa41518ebc9c4300ec77885e102ca54942d094ef0c6e10a421380130126006c76582a31cca3abc4658893100a38840d480c9020604140438e309e1717bc3c995069c433bc42d08637084e008c0098e2102b13b2e0b294ef085200ec77885e11d96224c4658ed49d9716840b28637084e008c049801329de10a401d8ef1100a20e4067955703520c1c0ac8e689d43200c41b9557060e055a727c5a10ad23372723c12505d5390e23295409c5b0f04715d3b3019d10462d08eca82ff55444454165a46a05942088e2b02fe3bd476e843d0c52026c1d58ea11de2176ca7e8ea31e164a7c13a83071c5a391c7278e431dc1393e2ed8f112906119447792452911390e11486a71c85391e21e86290bb6184c32d88f7100652e40818f1a9c87176c2d094f7113938b613c82290bb653f42d185a11c8e393c71686a72662390c0ec85fd0b321da444e4f0b882238ac0bf8f0b1dba3a8477a843d1de2176ca4188f71122232c743523582ca38d42084ea38b4220dc41a88031d453c6e02392f902ad3c361fb89069e1711a42084ecb912622344028ea3a522033c32f81a92a393a8601d803d246a3a1a739c5df119539be78a93311d4905fe715817f1de938d60ec85a12a3d05fe20882a902fe11a4745417f854e05fa67bc307245911a6027923a82ff10f471581650ac202d477887bd040e1eac2d181f50d321a8c22e8de71bae11a423d8b83023201d4a8c8163042e14340bf92751026360410282c926fe33da002c3e5000938ae20881650b4253e2710c2030f7209d413c8ead1d3a38ec18c8065057237ae1a182689bab093c7844aaf8c720a7a465c3ef077918b61ed852e8b6b10dc1f983bc8b4f4ecc1de44119de239bc1f0809b082239ac2ef803d086e0f7c1de8889112a215c92284650792550420a800900a2398c2d986230c62399415c891304d20d2419682ed06a6399a29ec317064a399c73c822f26d9124e02482d906ea48b2208ce6b02ca39bc20885a31cda4cc4731822b07563bc41f085df007a10dc24d83bd1122169c73b86290b6a20b43b486a525e639c4249853c8b4f168c99885a71cc516d64469291086e177c31486990cb1169e13a82771cc253d4714453d82ca39bc7788437007a177c1e08889248a026c20a8893100a02d42d0864708ba38ac2cd449b8b460f6c1fb83d300ce38a2208ce6d1cd63bc43d587b9093638a42c5806708224abc73c85bb0b8e1e543a186f28937168c736933104ee398a208c09b086e00f477885df1ce60fcc1de8889248a104c44587eb07c21ca477d416582ca39a21f0c5a30bfe17f473193311cd90e062d1852e82cb37ac1f080b51de21ecc3d594fd1daa0e9c2ef803d089605941c08f191e4612ec35383c11112104446e8229045e3a2c7638ea30f32118478f876f155d10462d185ff0bfa3a849988f0a87033bc42ef94fd1dc2112c01e84bb070249c41e041659bd60f847658ed5089600f477885df074e53f428080b50b42126c7108f191e5218a42698f2707822224449888f100a23ec4658e470b163c341ef816500b6017422d84651baa2fdc29e85a70fee204c0c24165a9fa162c78688951e32026c79485b50b6616bc3f383cb11b2046c0b284110c59232ea7e94f104f23a3224dc49b1db9125e24b83c50fcd162e2d19502893737ac1f08ecb1daa112c01e8ef10bbe12ec1e08889115a491404d86290a76554c209849b1e6a3b447518e9704f2393c2c5936f04ea3a9a2c5c3ff08ca3c5a24dc5b31bd63b2c76a84bb089600f477885df07822224456853b0942126c0b2811b248a026c20995530c62223c47d8893100a188c05a858b0c5a232c13c8e351c623c6c1a98013053d232e38f85010b4614d422d85a1286e) (ReplayFast.packedGroup 6 0x20d45f546ab8d561abea7f8efe8d571aac3fa80cf1e02137c2dc88350b4636e43fa83c308011aae0b2862f1cb23a1c3558e9c819f033c76a46ab84f235a471f4697a586052a067c0cf1d060e062f983250495033e1c08e5702ca00e43fa83df0bbe16e41df888d2522222c3f588931072201444492431cee047c70f8e9d0752393411482791c7601940678ef5253e113415483091d8639e4756865f0c560264966949128ba1aac357865b051a1f9c0c681af0d2e1a54075805d261939e615c83531a6a171414d40cf82ca00e472682030f7217bc3c98e790ce619e434986210e3e033c75682b9122609a41a98342819f10a41518099292209140678307258e3baa73cc2290b8a18dc31c92831dba3ab415782a311d539d62f786391cd922de45b890e87031fd474e83c3070235a42024b958f9e5062395cdf908f62e521f4c3e9028e14a4395818f042207ac23588e491930474354934328e5216638f92c68b7316e4a7f8ed509863b822dcc8c90bc208a43fa83a91c9a168c2d08e751d3e3c2418784c51dfe0ecc95484ab25e63b1408d8023003a171c35285cd084e3bf413c8e3f25ea0cb494182e910b216e415c86311d5d39d6464803f0bc208a409d87f5075239342d185a109b213541ef93071e623a9c1d992a909564bcc768811b004600742e386a50b9a0c242138f231cea0ba4196826e9ceb216c42c88910b720ef4314842929d63cd2464ce751cf2080c2d187b90b42232474f8eff07664aa425592f306860074a6248c989b2133c4648f2c9cf339d473bd4ff1dc139d63fa84c3098a12e47438f091e0239bc1e185a3080a14ba737c325289139b63c986729cd70aa4a414e6983aa4eea733c0490499399635385df0082130c99f83db0119398e26286de9ca3215c11788dd05d6188c7a44617808a044c04545b180820efc4448857023a0ba4a00911c8b5716ac2d886170c2a4cfa727c88d25221962726c5ff0bfa1fd271ac5f3063e4c226f5c73d0a611fd62d18ed926623a72190cdd50c5e059477885a129fa37ac7468e530fea54bc7458e871d22177c21984bb077222244569553064239f2718c0a505390c866ea83211e1538a631c88c69c4307540aa4e019bee15e47004e17897610cca664bcd8a1614945e64deb9baa0594778827504f2395c74e8e3b02264c426eac62f02ca3bc47288e6104ea09e47318e291ad3019467bc0450fd1309e2d080a7084d238632384589197238441692911122196436883b8906b0fa41ef8f00904b059472b47f1912a1fe232fc22d0bb6502a317c4691cd1184619182488a7b0c041b3449ba7460602194cf1f0a763c9a18ec04d28d10a3e2b28e16849f04943598f1282cb16840b2828f049e18dc213801306520c72208c0230026054a067c429019e12240d48e4f184e19b41f0c47b19950ca6a788e82863b4bb4730424f82ca3bc477a824f063a549473285db1cd600f4226849b08220ef218ec24f02ca54947328ef51cea0c7473c87f11cd50c767788ef5049e0594a928e65051e398473a8e6b29fe39c41d685f3089e18ac15383e10bb600f424d8deb0976246c92686a511121da429e86fa849f3bd41478165049e3bc4a928e7b063a3a44743844f0c560a9c04c85db074e00f43f88e9729fa3a3425d891b259a2224449888d069222b440292912a96033c32f8e7d0aea49da18ed5251cf6232c743424f9de23bd42ed81652a4a0ca4a7e831d0c5e3bc40b28ef506520c7441a94fd2a4a184412784b51d69093ea92824f104a3afa324c6490c4120962ed803d07e6013c3948cf7267d18467788ef50bb600f42268165065220d41f983bd111a4a4444988051112490c1d3831d0a0215843d587b90b4208b404c82a70c56093c308948f01964934a2e865b11ba1cec1c583491ad2063410686950d2e17ec0db88250f450c7641a94fd0bb654942d986a51baa00f422683f3077a22249218e210d4e1acc1278ed11d7e04ac18e948f06920c0a710c5db007a11341de888d2522549475a82a724d920d6a7e9525106a375471088cb1d693886a9286a7049e232c75f4dd5a9fa3bfc3538e351e1120d6a7e85db2a4a20d4317ceaf0c5e3bfc11682a70c560eb4a694835aa4a232c75b94f31069232e226803d0bb6232c208c62b054e0264226803d082120d62ed8e2129fa3ad41d385a10982246c44788fb29ee1b6a194cef10bb6549419488351d723abc1d394fd1d6a12ec48d888f11f638c43538dd49c635494710c24f1d7d37563b786da95374ebc1de48359de253f441a8dd51de253f441a8e210bb62a6c6f586a5049e3ca425d86b3259a3b441a4812b063a0c0a710cef10bfe17f41278f109bd7113401e83a70c560a9c11688e111ba2274400888928ba161c48d4a9b849e3cc241ac62b045a176c41a83a70fe22a6c79284c10d4e3cdc48d48358c560a9c11685db1dfe18bc6f58f0286533bc42ed9525106a53f412783291d5e3bfc3178f031e1208b4153862b1bd70eb4227876f0d4e2272194c71f2a4a3b34756844d007a0a9c71083290c560a9c226803d0bb649341de8893100a1604a2e43298e3e3cc476683291bd53886153844d007a53f438f87f11e4a3b343538610906b549477888350e523adc7808f2b0fe30e9c26987f12526246a41ad5251de220d475b8f011e5a0a9c01e844d065237ac1ed83df2a1e))) (q (ReplayFast.packedGroup 6 0x1604292877ba74a1deaac8d5932b2230caac9c13f028234aaac8c14318c54fb6ac893ed1835564609f814118f1563e3d487b70e795636244847916553d8e94385a89e8f3d1c7b1558b86d20c14195558987ba4352ac3c36d06ee0c0aac2c7c90af216a2ac1d27f030956060b584aeaaff05846d8557d84224b82abdc55d0aae067c9774e039c0611c46f741b3827e06caabcc84d1b8955de38284e28367082c0d98180aaeb219419a55738a1a381aab8c043078155be094817286bf0d7c104556d8a321494669556b842a04fc9d18182aad304cc104556787ba474a90ad2151ff655967f684351fe1558e0d2819d095d24560c289150e5d557e021803b201555660b88344aa9f149466d54cf8266533aaa6c8c310f9552ea0484ae9e8f08e47a38f5306123df20ddc3530655061e0dd81df0379060e0c381e1030555260c6931aaa83078c0db553f861e1364546552f80e23adaa96c55f0b312d2e691847b169554ae1a98382aa531f4467e50e588564392a8fc06d04dd525e18d9496aa3b13740b94cfd842a33f2a1ec0a32879546e0ed8458aa3322fc1b58090aa2b018c27f550f9bc2194c6f2550b8ca619546d555038b1a1e62a75c58124e9305ea758c170a3238426c4cd8108e236225f2cbe50a323652a80c1a506cd53e60389282a9ef11d46c44f639e8e3d8a5bbc7d1042a2dda5c6cb8d08e22e0aa79c39f1e3a1ccaa75c5250a2e3032a6fc1a503360e12a69c06f09da0f5aa67c355060546be29185251b952fce8d78bf2a99b14945ca4e91a0de3a4484954c58f8a1b4c39754b9853a523e009801b0119520e3838161261951fe008951aa87f142c5dd4cdb9782143466d543d838a0382a05c04b281550de05181c501cd50d6432942ca1cb49e48724b77a8022ddc1cf542989d20822a0dc359053d50560a18180a81f076c0724a2d8ea628b2a05c1d502a2500e01180e0a7ef502425853ed82863092068c7070e650336068800301994f2e79b9262a79311ec66353c18126032a9d7c45324f14eb623c8c98a72711042238fbca6ff02940715377808a038a9b6c06707a94d0e975845ca67f1aa408e82eaa6230474294530780360a72127c3ad049d4936a7f937685f7174c17d4f0f8bca4932735c7131e1d16d62f38e6a8b57010c2d5450f807a16d21f5c50f07d53af63e28ebca4db176c93652f38f8e505296cc21128514abe3e493c8a553161c9e0523d8a1648f2905d44524152e2e2f28b8a931b08444c64a8d8bda2a32355c5690d55494608993d89cdb17bc736523f807a54b21f4c5df07d1232618688c88e8b0e4c3a2523b807a542a91ac5db290530761bb8c1ca4470e3ca3f51af8a4a500a284c509281d15060c98540945f15bc517508d84260e6a7cfc7cf24a13d262f68f489e4b0a9c7924f9d8e2650f27cbc58f27ed3e56107839c92370e9c48d4919874e2462475c22d11d518be09d862e9f2316849114f4980860ef2798c3e507de4332796c37f1e570e1c793c19906cd3c362ef8f0c9e4b0264315828c9e23150c2124f0f8baa174c33d802d079e13f2785c56327593c0e03383ff20413c0638d93ca9d7b145ca6f4db18e0e0cca5c5c43507712dd65c58b7508f636c25b8cebd16e13b860cd855a9717121c23a8b8a9db31edc3d886c7262d3b263ae8ec89da301bc1e94ecfa35e3e741ee8f949d9b07dc0f781dc9d93066c251858f0ab53b1600e816b287d3afe31d84269d7b121c242847517193ae62c784ae9d6f18141ea4eb58f7e1edc2d1816f09fa3abe03582089d4f11f4243847516f93a96243848508fa2e0a237c0f50d0611ba750c15703b93a7e10f80f904113a4626984d9211939f671f8e1f9cfa387c1f28f969cfb39f471fc3f11c7d39f670f8f909c7f0fec1f391b29c3f0fbc1ee8f9e9c3b0b5c13a8eee9c374e041814dc5842a0602616c233075e1834942498d8ad216a24c5c98b131a175a573c50d15cd2f166168bc51a0604fc5f04bc5828a05045e24c2d974630b40a18c3a862b0b7418a4dc384221f5c9c94c03815e152c2124a8d808654aa45fc0a5053d20d63d487b10f311abe3ec873a89a312e426884cf0d5e3c22355c18f0d551c8e10881b68d5708440dc45298d520ba2203c30f061a39f21f4c3df26910c862b38c02819f1fd41e180cf106a0fa41908dd529fa100441a8ee70f7a1eac35185a31dc23bd426f86991b890fa635580cf0fea20d41e184071c3e38fc20087232a2238d41f4811f1dc10fa6a8885b90bbe01041df888b0fd6223c45f8893102222243fa83c31c9a44741f485290c4208ec3a7c479195114a6a8887b928350fa64568895075239342d185a11c363a3426f8529078e0f2c6e18a8d07d11c8e3fa83c3019e38fc2008e1f080e1aac2dc88350bbe01041df888f117e224c40888890e9e4474183872328923a82391c74f0b721fd411483090e451d3e08d8e911d3d1c8e70e88ad112a0ea472685a30b4253fc76484df0a520f1c1e58dc307d3127c39180ef00ba1d3c1f44ea18fea033c71f86ab0b7220d42ef8041077e22244568e7d023a53fc1848e8d09be54fa74fc11f023a3b22748c5a30b421ae42584e1f819e387c7734e7788f236b270fc5b9019e1fd441a83c30802168c73b44078b72033c3fa88350786168c2038e1f1c7e39de2868db89c7f033c7734e1f819e1fd41e184070b72) (q (ReplayFast.packedGroup 6 0x14da621d67f1ada368c9948c42acff1204b3f9680ab931efc3de94d31d6e572410450ff8c3e18746f74f3d9e7a09dc13c90949e7b42bc13990fe959f48745674f399e7a0a9479c56758d323f1a7e6c2a51f99578e15191528c7b18f4af141e5854a079256ec7a90f6e59d2567cadd0a162b3ab4dc03d270d5a6602084d925bd59563629654ad2f1e54195569580724e1e31582a701324e1c065512388ca448ab49cf73054a3d62b48d12f054a42eab45c6f10be956d6b22832aa8531efc3de87b70a5e165cb4594292b6958963d887a92c495a06b408481090a35b2b47c2052a095a362b48ddead1707dc29785970a8e13fa6accd9d187e3562b44d1a72d0f0aa48634d519aa22ffaa10c3ef07ca45aa439c18d2c010ace159828110a721cc429950497cb2f9429294208e631f44398839ead0b005c01280e6ac6f0a04a8255f7828257daae8c7b70c0a5744b1c554b8f7e1ef4aa5557fa10213048364c3f97c658dc61f4723831e15a439154f7a9ee55fc6ba54f7890a53dab01c7b10f6e580ab41c4791b4158ee6a484791a89552631987bf0f621ef4a1881190412115422b80d5034e155c27284a32846181c2eb4d59987e3564aa48d92aaff11e46b754218a2e2f8269fc7cf1a7e58ecabf94210b515a066c0847d1ae959fe62593291b7959f622b8118acf71f5434e56798f521edcb3bc6ed0e793826704850d181d59d6376873eace71f5434e89031a6d59c62928517181159be06a80db244959b60f781ff0231100e1d78402acd71ec40ce964d06cd5916b2683049c07591470156578a02595ab34c6050d21599e82e90c306124572b32c209003a069a43bc38b0e0e0b743d1886b10ee598e6d8966183c60d3ab2fc6d10a2e15e49e3565d968611d459f4f1d88f635ba398cf1d0e61596e952941297a3161c5e856598a4a55b2b0ad6152671595e39a8c14837b04fc0de562791fa1dc29a2c7bf0f7a589c9a28270acab04dc2574b6fa7ba3a9c5b754f38e0e53cab29c47517213c3e01e862b1e1d59462ab81a69c8f1aa472355b58f621edcada564fa2fa466c1ef9170ac171214b054d519b02593c6a853a58b024e92b27c1612a5159363df87bd025e55a262bd1a71ff211348ba428f98ae37cc62b828eac97139420256498c0a0f62b23c6bb0601591624084791bb153ce3e894f2ac8703e4039562780da589a6abc7050e0e355a5d1c21d0422085c5d156418ad215ec6dd563f9e023052b1ec023060558ee10b8be2ac7318141e856378282364a39ad5cf0e6906f6afd9391037936266c48479090235eaa11c7bf0f7a1edc03984ff0766508ab13c7bf0f621ef43d49626ac6b18ec21156338d764b2ab18c7bf0f7a58be05180a1041158b6099835505f958ae31e829cac5302b41045627a5e209c2b12c3250f31588e18b8366ac43142c0b396109813142c604561f8022006c07355a5ab4a35ec23a8d6cac3b29bcb0dc47114e5586634395e386e20a6a762c7bf0f7a1edc98b867b1d8a578ab0bc1410b0e1f2428c95eaa55f1d349575615a43e50eab09c01b07a928b6516898ca5d31b4c3e792e8ac2315a40c7925ca5b30ecca198af09ec716047b192d8ac1f18f414d55d782c61c1428f95d6ac1b1f14105851f02821b44a5053618e964d82b05c47917d158260268090ac0f128c2c6855aac0b57140f19600ac071ba4363560182824c6aa3ecf1d26b950b6a3e84008a2b146428a8bb290332064a1655ff84aa50b240cc819282157ce3e495f2abfb121cadd55fb841e0e7aaf3c7c50da2579aafcc5c70b9a1a42afbc2150fa2058424d5541828208542c3839d10fe220c40b88232a8152860b08707294157d60c69222906b164c3368834ab970d0c1a0816d25053096a758c24aadb1f2409f85812bd52f06ae5956d178157a63e282112bd1093e117824ea573063495c55f3842e14640a185792a713af610b8ebcabe318cc33955ef846608dc1a055ed8c7a38c298ad3150e6157ae10585a911a6234440b881d2a8355040c055e98b021b4c974d2e90b51579ea2095e58e9a24743ba55e3a8620822af0c6330ce9577e3e286d10e5d577600c802701cd576e3df87bd19a704a40a9451d834a0e0a28dc51b19622f0428e8cd28a37146c293851f1955146e5d9851b177157668ce9171089a3fd2aeac2152ba9575e0a186d72941575609f849aaba7012c0a955d189f613dc0b783d4ab9f0ecc1d784f6ab9b08dc1d986c50bad572e28b956d177125be4b6896f0bad5726008801b038e039aae3c2f30685571628c821702824d4c98955c3a7da2ebc5d0cbb9028a2e8239ac67b09f91cc639a879d0e6157063a695bf8da21dd2adec1010411136e36c814509b556ee5958475164d4ba646988d1122223f4397879f25d1560627e958109ed56e6054829cab6f4bbc2af4d1d9be61b5c68e55b58abe07dc27f527fa4fe5042ad9c6d10da62f2aad8c16319f956be36c80b6ab5b4d849e755ab90de20a2ad4cbdf08e22f72ad3d5a708e211f45f455a797ce11d45fb55a588e211f46b753a5a74a50eaad1d5a308fa11d465a55a3995211c465355a1842e3af4368879f255d061e0a08186ab3f233c436942a966f11c459b4815902a05f2a50d4a10e5d56761a9829a99eb11ec2418cf4ab37008c00e8100ab330bbc93d559782e20d1aacacd3529f21012ac9c20b0f8a) (ReplayFast.packedGroup 6 0x3cf679e8fcc9f873c3cb014c39a4ea30e2787c031135659b434f8fc30d16181c1ed86930ed20dc4b07909d0f2a41fc191831721563c3c9d89681088e16dc153880511f2197284ed62520fd3f0e3db868b0d1256541a24f399e7235ba7d3cfa71b0e11c46be4fa78f9e5814ad44f5fa13a3d7a303c60704d5304e7d38c0d0a06304a7d3c5192ae500c67d3837713561da4b4e82d3213e0abc081914d00623e2c7bf83ef1e1d3d56314862b22653cf685082a71f751d3e3a78cae9e733ce47e18f551e7900c69d880312d023c941538845100652442268c5704ee440ab40d0fb04ee44ea9d8cfcf04ee3fe2787cf3f1ee63dfc22382a71e1d45367c6912ba22209dc8d350ab9ff63e3489e911122ee418c8b191ab006208b404c8055074e110c08e85e92761427e15e82d29f9b43247fd82a322793f0e1548fc29eab0a9c84f4f399eaa3ce27e1c2731f9907960f290ab054e3f0a7aac2a705523d525c5c2a705522e2c8515029a29a40a415190ee9adf35bc89590f504e63ea26b7cd6f1ec209d47b84d6f84f235bab3fc4e5027159967c383fb233558c60a9832a9f4f58c43db8fa715125a74b22565184ee466ab22cbf3151558c67d39603acf214daae8c4d307815336b058bf087d708541f5548bad06369aa40c09f290143de53e847914e13e9e87b840a9edb056ca614f5f9eda3d7c13a8fa6a24f05c4298509da13a09cc13c9126a84711e461150f78c660ddc16990f70d1e08c4976932f0be200442eb84052c92139418b9602a1ef5a7483f50b380be1fca84fd48b1f8d4276878827721392ad656c84791569426e668847919853dae6f084791ba13b161d78404832f51ec2f68043032d39062f490f6971742cc26c9032935726ac5c59423021a04541678e409cef438c13b909a9adf35bc84f4e418d161a24aca8e410de249a483f4e418f621efc3de8405075e102c28086890d1656541ed80b50ed20c1c3d4837b0f320dc42b08ec52c921394276852b041258c483f823124d2013419183170bb250dc01684290b1a046cae48f6b1f1e3d2c6da8e411ced3dae48380371126204493a8f6b1e9e05240a58d95299a3642ae4d1752a93440c13b8f7ea853415483284c120b5508e34f8b8aa23b047c261911c9a0b51ec6828f48971726ac5c59269080a09b483fd07f27f74fec84b8277218d4fee13c8273221d4ebe21584411f454d162f285df21e949862f085e70bda474a844c607250541fe7c58f651f2709d47ac4f7b8c0e0b049414f5389b21b827a6c03725bd35be13b90f4971716f43d487b10de235bc3cc8377275e0454b4e810d06e222fc2b0837b0bb226ac1ed8f4d0646102c20285011d8a59242728f531f1636d47c18f731f1e3e347b28f851efe17fc1d58629171608b43538f369ea73d4c7b5d06104ee41027a9cf4f24ea30fa7a7cf4f09b2130c8cb4f4fa2f213148b74f4d9ade5a2a762c7bf0f7a006c00e806f2c3e08242c681a69d6b017c115809f0fe539de3708dbb8d4e1aa47bd4db59b6a3d347a784c11ea536d66da84d909863e926dacf9b098a3e4a6d9c7b706565564b224dad89fe14c261fcc3f08f2361a6b7c115021a26ac1bd866f081610142de92790f7e1ec43de961f2c9213b427282092c62039c00a83710f2e5942621c6a70dc12fa693884149527047c91c4a55a19e40dc26290d8935b39dc6de47318c361cc24d5c7a90f6e26ac1928a9324d126aeb3c8a5513561ec416687a9135a1e6437886e91ade14dc5f98dac935b043408a8a55188603744d582cf059a0dc406d80d50b1a1e542fa8be91cfa0dc429b86890d0e576c5f989ad2d2e08dcb2685d7034e0bcc9a28dad9f0e430c139910a97d30ebcb1c8eb7003e00740d38ec493571ea43db89ab24d217cc549c73d151f14dc6d949ab951e045462180db01ba2954086837705a659e41bb8a930de21ba43ca845907622fcc4d54a9386ee0dc42fa95db135a2fcc19589ab05e62a4c23c8be8951f0ddc16983711886035406e8a55022a04346d686f11cfa2a3c37685369b5b1a3c3df87b10f7a1ea43cc858d0bea39f45478eb729a65992621cc4306f65a14aee8d451b5936ce5f9810a9a8b1bc46a24dadacf21ec452a87a90f32158462182cf2b4a2fcc93a4d6f8f7e1ec43de87b7265a49826a2c6e9262d310e3db8d4515125a041648d4506f62fccb0f8eb71d9e310a6a2c37705a61a34347927914aa045408687b10f5214dc376837b0f325724a144be99ade31146d68d451b6a57dc5f44a939aea312c6de8bf11b9657dc6a44a8ba216466c13b8f8694d311c46d94a558f6e29545348a898dda1aba534c69f2cfe19bc545811501ba035452a8a8f1cfa0b0422b845501b618cc9ad810d016a1ec43db95db17e629a439a8e6d1526155c5448dbb1b7e2e546234a93895a0caa547c68f075e0f4475b95d1003e007475a92e509460dc40d34a8b8d3e5a02544d089207609e413a8f6a94d32a4c54793fb1511295634f81152cfe0ddc16982c10a02036c06a80dd0cde04341b8852f2a9239f44d689ab0baa19eca1149ab93564b924d6ca5512fe2a2c535907f135926ae5448a69265226aaaa4c68f29a6036c06e866f022a0ebc75b801f003a0dc4aa4567f8d3e18cc3db86750de259fc357837b06ee587c75b8e7d17e6310ab4ec2c12d030ddc169567f8d3e18cc33a86f12b1e))))) (q (q (q (ReplayFast.packedGroup 6 0x65a6d8d42122ea0f748bf450f8bbe143a6acc563247935162f693449a7f0c7cb194cdb8e2a571a645c71b2ab130fe30694f8987305ac7ce4add8ec23e5a544c3af2461125e1d48496935708bc78947f1872e4e2a31ec0672a2900c6018863d13562a243f8948f08c611742c68ebe8fe318f44d587f115ba2a240818bf30ed2466c7fa95d922e246742ed8699007a4e1c1f791371b4e0af4b0c4c2182e214ba544c7f10c7a00c434f969d1511303ea1083ed22e92a26a7a967917e64112443c79306551fc631e96028de3111cab246e999b6553ca1f463d8dd2303c018808507b6040c4d5863d14aa1da41838323049a17642de86f102160dc454487f1057a0a6a3f8c7f118421a64443888b111a1fac94886590b5e18ac3108729227d221e9598887007a3eba5eace911bdd2a268bb90631b8e1b8c8d5463d981e26ac52a803101060f6c3b4830702063dec4658a89057a18f2544c7f10bb61a6454486590c564284549c27521f52a2647b88f9112220e45ea96911fda555485d48cba192444413a91a68fe345d42f28c3e8dd3303c018811314aa020c08b8f7b021e0ffc2809679010a0f6c1bb8769060e040c3db86e904625894191824d265e15842ec85bf0de20dec1b88a8908ba163429892eb2a96137427f867b012630e43498a93187e30843f883a71fba3ff47f78ff31f5e08b431585fd0d4e232c73247f1807a4acc9c3888922621fc487d4a93a27a460483191ab232a469c8bb9111045a0ea402f804109b22a4c1f44c39987249d46ac4c3994aa1da493a8c390d3230fe7fc913b2d3645d261cd063235645dc26c8c3e9513303c01886e906f6044cb128a552cf20ddc5444c219fda44bcb4a905494ab29545c5c441088e3fb2544c5610a0230e493a8fa71b0529568bb84431ff51ba60188113181e2954374879508c51ba652a86e9181e00c4b45808302263dec280967907b60ddc03a8a8906f6322c90a868b2c321a4c5c58c2099170ec4b1a80251a8930863b48c211f9a5a442f28bd5111a4a4432c862b1fba307615490a097ab0ef47a4803d1f752e2e3db8d3f06812a26169909f15124854ab9902513ba27649724a8987624ec4b1a4a55981e00c4b4580830226045c7bd810f07fe1404b3c808507b60ddc03a87b10f521edc1bd87990ac2576cb4b82db19161a4c34386890d165864ae68a8908522e8c298955909fe057493a8b8b1b2a29547e54b8b9716234c3e785a89717205c43281851b622f52544cc8b0d0e1ea43d88c0f0f3200c4042810f022e0decaed96972d161a24ae6868b2c321a4c2b0808302263dec280967907b60ddc5c58a891f9649d47d38c1c95132a247e64b8b9f8630e45c592751f4d354632c9293077134fe3448687046e1edc75182f3242a0ec498b4c8b8f521ec4607879900620214087811706f6576cb4b82db0ac20dc4b45808302263dec1ff85012cf20ddc03a82d3213e322ca9782f31a7e409499e4c8b8d1a1a3cb4587a90f621e64b4b95cd2c9a0b6c11b856106e2322c1d892e505e6354462b90311a7f49d469f5031a04a186c7e54d519f8640946a84c8b8f6e48547518d512b6a174c01680b303ee13fc8128cbf176a325c6459528984332fc6108bb5192e321cafb8cb6a04b3f3434c95949d4757bc1a0834505e605742eb8983155a54a45374d519aa237ba217c42f22d936768e59025086e47ba69fcd9d1a7e2f8a669cea30779303e34f96790f26303c4d5803129ea020c1bb83710f2e0dec669969d021e045c1699031208a1004b2484f32106305c84e90aaa06300c404187b708b6100481884fb2c914116861910b04ea466a669c03106f60dc460794f5010a020c3df87bd0f6e57842df969d021e045c20096492ab2334cada4e918a4a2ffa607c3772d3a00c408b810f29ea191c04280830f2e303a6d9d11304ea432a607c37b17460dc41ff850100ea19f43db853121060cac6d982372c9a174c362802d02b613fc0ae8e091d22424c9ae887f102e061460691c7181d382688691a104ea4312604c015003a0232573d21d181238224cad04515ce2652822c5250a16262a604c52518113f2e93a8ca29f8749d464b4f0fa6a250425c5ca5524ea35f252ad04514aa2e2c7e1888b1f961fac2ff85df0c412e2e8228a551f863c3c7a48b8b21f159165dc85231955578e5dc850d19992eee281851917754d8e2eb896f0a1a2792851c45326c53f7e7ef82a9054e428a7efcfdf054a3ef2ad4ccb508f232f2acad595054e0aa48575595acea0a947f3557395522a9497250f5a1ea578c817552f8b1a11741d88ebf276300949724a89888e1104544533da4ea4eb46ac447d890a11f423a8dd6a3ff005c00f808ca38f186cb3950ab88f237ec2928c04a13b24bc83584cf096a4212849cc3b0ad23642841c0472bb541be0c2884d0735410e302936ca0730194844503181f61efc3de811728120824814c0af0aa2069a7edc4c520053f2e8ff84c321253f0e26084d91f9609d48414a55a08a29547e18275238e47527e5c4c109b240e2748d045207609d474891c709aa47527e1d037208609d48374f0f9fb63f2c13a903095133f447de827520111b8e2f4804109b24cf437149ab822600c67e189ab006259b434586890d0e3c3c81487b715125912814c7b7151208cca978607265a3c04ae38c150216175a0f2c1e52051) (q (ReplayFast.packedGroup 6 0x1f02b76c52502c25042aded62f2b795bae36c85192dd52c662448b18add715e418a435f866e0d7ab74d591175605145e756e798c6364ca758e128d8f1e9436356e58fb21d0ab71c5430b315b8637785f4a7934f24597544b8b7a512ab6fc88d25221972b6ec6b9095d5b6e3db87a90e8535169308d4521ae176c86a56d98dca1bac2eb54718fc251c2b6bc525177d5b562929274ada745bc25b9178a7170c943ca938aada302c422e56cf8c121c3c1ec56cd888600f41de56cb8e1e13eaa4ec455293922c645882eaad9301041de56c781ee108a253c3af079a05ac2534b3799ea2cdab62d19b099a46a2b61c5e90bbe46a2b60c6a905d5129e27d84a70bad5afe2218ff8ad7b110c7dd56bba18e1ca486556b788565adab5cc2af187d5ade221901897c355bc5f056b59f8e06c481e45ad88860a3601e809901961ff4402924311260a342d683bcad6749ec99846978082112c26a86970779560e23d8c06a4ff144c0b1958323dd142e285816324fe47bab58c70f0e852beeb58807d00fe2beab58cb2700f62ecaacbc71b2b2d5abe2a19654a98b46aca628ffca28b451499856ad8162190c14e56aba87e12bab54c6b92d4f150c257565bacb649eab52c5bd0b9a1bea91dc4d32475097e42b822b0d52047446e87e704be14a2b51c5cd095d5a86748938ca707168c9c1569fa7020c12b4ec58525715a6e06293e6ad2f0afc94144f589ea0f62b31c355060904b6023812ca97b0ae4a5e88c690570e340b0882aac531f2c0c7857527cd58863e79620ab6b09dc399556faade2c1c23d8c04880f39842038e96aadf0b3c07955698702535439e54f98b76171c37d530784d609a42e29306a98b0a9c89f5479853202a4b1448679082219aa38c7110e85516e83184c322ed50a67d784c31fd950867a794289a3b5084a7c8d1ca80f5954a094a6d94de29b4016498393062604016418383064e8e10a93a2a7bb1c4438d85328ce310a43389214a78f04949ee53c18f6e40e41a253b9aade08229dac5d10b8619e29d9d3b31fda10ac7f853b3888610c48b65385888600f41de9319a76603228b3c45b21f2118a813c239204e459c18490708b4f0fbc22185a6a47f17b42f09174a40f17942ef85e9240d39062ef8e40818f00ec122945b018d169e2d380cca31f45c48c784c320b9195632a86571c253866a038ce30cae3862338c5cf0b8219c2841c2352105451692f922087d7378c6be83eb17f142ce7808c3f19153c161ca81692ad23a1638883429c7b3f7c8a290d70546402a5f4cbe928f23a125f4c7bf0f5a0e5c1c88be91c7a53d4a384be985ae09dc78248c38a4a058c91848b998a216046f24877a70a517242fc22d01321f9a406c22b21651dee00d95b48e5b20149e044cba76a241a1a7c3ef1de10d362158be91e910cc6260923f2676310a18ac7c90ef50c4e35384a083230b74383874d0f8a1b4c45c885f121e247418a8313298a1cb43ba8773007e132c2ed833110e250bc1a7834d032218ac15288770d2a14940a3880d252215f432d43318da61d343e282dd11721c1c487872d10be0c4c4328275066122e6431886d2cc51e762c08211278d1e6e2b693188a7f15bc9dc44e18f3a1e6c24784e10a7e230c45c5695872e1a3c3e052d384224b4ab45c32702a9067e0d1819eaab30114aac56858f2619e2493c9270ee5095e12b8774ad0749ecb2a925e9def1dd46928eba924f3bdc4935681880a14dab3cc31b24f54ef62c393bd17a158661d885ef2c3159d69c686b90d6a080427d419f833e00b220cc4190b1a199c22c5391a7220e7ab30c7590abd31fe0d28c7e8ec31d743b085d6ac9b005c01481529e2313942a18f110b9a12a2b19c2b9187d589602680e0ac3318dc2eb48a991522262b01c69f0f8157de0249476913f229c44f55e18fbe1a8aaedc7df0e1e1ceaaecc0a7101d571e00e8152ab6b004c04355af88aa565605380e2ab0313942545577808e3972ab9c7970ced4eee0eb93baaacb30240a95559814e00b2aaac049011904b6096802ca7bb1acc17444178c52105a5b7cb6f27ba11ec6d0554f872a1c443e0552f80e2553a906c70f0e79414e9068270a04f54bc187830b20a5403e802900f07be409a60dc0bf0182306aaa7c60d07a9552e38b84fca7a70d6c9e9552fa06e0c3485b5529a7020bfaa8ad51515c22bdc36b8a30aa2b53e456f86d3144d53e636895aea87f1b0435e87c0a84f1c4c3e086c109fd50866f28d150da6378a90fd21f06a14ec6454888ca71b1adc35a87c08373083405e81b8a71717cc37d53878eb60d9a9a8c74b0ada1dc2773c14d029e03fa3a4c0f50e913b967738ee504114d3e386870b0bad4d163ef93330e161b9439e533da31e467c2609170a47b1c142898732a46301ec426d411109a4d7290ec1630e0a1f441cf887f102e22ec4888dc5284e131439751ef82c6144cabb46af8eb21d543d7852b0d5e1bacac083cd2509387670e8e80a38f1f6c351510d8e1e13f287cc637084d427e30487c0a1273e443ac938d0f31420e11982c6a0634d3c1a34fcb80d60f4a7e1c8911e9139262f78e490ce5275635c84a893a7274c4ea802c9f4f16ec2e286729f3b019c0454f978c6a19ca199c87f10f62194436966106653c4e3d887a50d453a8e15a935c9d23033c7784c3d8af6158c61e4c698af6158c6344e6589b2) (ReplayFast.packedGroup 6 0xe2c2908a2d11c62704467892b043641b44b04aa991c22aa423c8ac095531484554867f0d022ae45008563155b49d45144aa998361224554847915592b2638287072dfd2ab61c581b50a422ae46ac8a3f0e0e28b483689b2955311e44a94a6ba6522082470c8e108e22592532c67f0d0628424e1c3af07661c1438391ba92cb11e455448e1958a120454c41b5836a2ab42388ac8836b06d45798479159106d629083b1076606d463f8a8114ca2bdc3e488e10b1e270c108818d274a3d8c323961a91c306d45408af70f920ecc1d88c7f14ca1484b8789c3042223849d241b595922b7c290802707622bbc2b181b514d62bdc3e4874b22ce11643239067124a235c989847b138603744b250678f921dda535ca6b036b2bbcae78593036a270a4cbc46520cd06d656f8563159214840da932b104211ec1678964836b063c1088adf0ac6234440e89970cda0ec40da961b816a1172ae7caef15921664ae78af715be158c29083b12407037422e864724064f3e3e4932b263e4f3aae7c47b12c9419e1d790770982419a4cbc141132d41ce1d783b1076641e42329072a02f136480b81d720f153463238d38a8fb04fc39143e98bbe0fa42fe8f36a81b11ec54353e788ea1214562504f8f9e2632044c089080528261d783b30e0a2822825d03320960c2c82753bd85463fd29cbc08d1cf94e56a3e940ca4e3058c6e252378ba617042e785c9075e0ecc38287071316504c4bc5203859e20828fcc3751041263e1d883b3131d47a621485c10b9e0ec433c9396801f026c0074a3f875e0ecc51f9413157947861d783b32e3925261d783b302c605844a44a098e0e25224f9c3af076627cca098a0893730ebc1d987050e0e26e2678c683246d274e29089d3265e100c0138cf0a3772b8ca098a46a13b589c468508bab0e0cfa815c479150d40661d781131cf92a56b6984cd096a465a537c5390b35148681590190a025c4c290908b14de149454a508b875e10044bf45218a461404b898521132d406656885d30b82173c2e49018a057140cb828988a03314644c550058d022b12767d0cb227e0a8c7fe4d9d817a4f9a678d25103c92ba60fe87c08867010c2f684328d9b0aa47fa443388661b34aa94a83864e0e1a485c5e90d524f1c42e890b19e129fe388834094f728a45024a7987ba1194b669271291129dea9983b894e70f741f791e093a7274c1ed8403004200640464437876210dc8e74a6d9b3a29b48dd843b200910568ae830b233d0f1609283bb1112491445687e7082a0f14a2849d3804e00ac010801913a629be1d7840094db10cc225901894a71f247b14403875e3b3c20183af076246148be8a3988ca2a1a21bd02b086e47c24fcc3b1076646ec26091e893530ecc83591cf12fb422c26191fa9293293ca098ae89043480c4a48a83145227e41c7802b0042009c00c83b114e6586c07a8a6d14a629ec83689a9042229fc537845d14f202d451c8a77104225f2836ca81004e164c06e916694df29ec53788cf20d929ee4a48a830042006401580272406586c5368a8114f615842b4916701ba26a2836c97d0a1a058c01080190056009cb0d8a6d14a625245418a8114f616a42708a7694df008400c802b004e586c5368a53145227e453980f5071e29bc3fb4a5392922a0c5408a7b031e064c4d4837314a52a062c68a2094df058c4be4a6b8cda41b2517c3b1076659824e8c501213925265358647076228bc4a489d108ba5872517c47b14e527465358a2f135203744e88a6e94d758743e48a2f13522a041d783b114e611d423d8a6b1292037422d856114ee1ddc49288d7080225f428082172b0941d633c9214a0db0ec422c4a39875e0ecca098a3902c225f2540c3b107661d348fc4a2fa0ea28bc54087c52e2228a44fc838f07620ecc108858120da16a446788d711ca51048fc5075945227e43418a72a0db14944be4a2f8b0208443e483b1076629dc5178c7f14a606348368a790a0616a4468881d2e2d41b638795cf0a5629ac23a8a72945f29dc2c081a90ed200ac00c83af14f616645178a790e1e573c4be81530a56050483a906d07ba29aa517c58104221f242818a2f272a16a29cbd5dd242928c61058a312a2a4ef45134a2994520b249cb4a7f8cda29fa9cbca7314520b3453fc47914fd11861d880dd0b2611824c7c98f18fe25ea514d203059628a4a68482190424e5a338c3b10ce15c7e329943aae3b250ca098958a9a30b2ca68571b90ca5002a68c95308f2258260dc7cf0fa62bca5cacacd08e22aca50dca1b144a25d4076882a945311ec2448ac493732694a0989b894430ec41d994d0934728844d18a29016e306c5ca57198b0215e44db571797a225f2b8ac52b2e271c3cae749d18cae2742b88c3af07661c1c3828a39282629e2901ca7308f625228fcca530e9631fc53d51cba3f2472c2609202ae1f066c9e2570d8b0615ac578570b8cfe2ae2b84c0ed15715c16292850d2e0a2b7c3878ad0ae0f0ebc1d9816102c65bfab82c5010a1a573c568570385de3a12b80c50124e90cc62f48330adff290ca098ad0abb714acaed4eb99d720772b7ec5ef0ce95bee00a80130392069ab7cc7c10a9e5aaa3c5c78b0f021f029d8d3b109155bde83091750986464ab7ad4df06ba4af2b79c7831f4d31862b2857f0aee3182b78c6090e1e51d2b77c6330c6a))) (q (ReplayFast.packedGroup 6 0xec40768a5f18fe2b541da8373136d0ed60c785732d350e96516882083c30ec4214802700321da41d281e1076a103c41082cf076e038c90a440f81da297c23081b50f8a103c1d281e1076a2ae421a847312ad10d61c48ab907660ec463f8ad50ae21d2c1668a050d0656b21dac9b70ed2119a1d2c769128107862e985c10ed21bcc1d983b101da297c63f8ad50ae226dc1d2819186de5452076c0ed0ba617043798923110a06d43e2819103c20ed4a8a857d081e26dc29091f928764c7c99543b588520ed420783b723ad0ed6214842b076a103e32b89e2876b0ec41db91f6874b10a42e085cf076210d20f0c191110a174c2e080ed0de60d240da802b0042009c2e783a50b920ebc1d883b30da2160c0f08305117a28a41508271076a064421480ed081e167a1dbc5c10b9e19e21dad1f323fa47448f2916922a244a43598125076a0edc30186311d69103e21485c10b9e0ec40ed907483c306444428583036a1b442e985c101da1bcc015801907660784207970f086f054c892440f875e0ecca098191110a06d436884290ba6170407686f30b3e14c4290843703ae26a20f0c32d032222142c181b50da21f143a685d30b8203b437983b103c21c144e1819309c647042078a3e89c710ac9b988c1123a11043b841e1832222142c181b50da210a42e985c101da1bcc2e783b103c210d68f991d1086a19e490241e1875e0ecca098885036a064421485d30b8203b4379859d03c2119e0ed867083c3160c3e2874d0716119c56084e311c61a0c5068a29059a257410c81e089c71b443e295e488cf160c36887c508ce2af42a088c109c5119e2c1874d07620ecc247879b239247b44608435123a1dc20f0c6d10f8a14841cf8ef710fe15b448889c32bbd077e1a483828323064449181b5110a26dc36897190f8a1d340f0965f0eea077c90f41e1924606d444289b7117a28a44d0828113390646233970f110a06d429088e5129e2b542b381e11486064493a91f9144d253e0da88850ba6170407686f307620ecc3688579224a075422d48e5ae1e22142e985c101da1bcc1a481b5004e173c54f8aa10aca1b4445e8a29054227f48a8828113b9119e2338885036a2a7c368802b0042009c00c92af1305119e2b081b5110a1f143a6838b0a42119c23092751452208455c8a050d06239446b85a9042e55ba233c1b5110a1b4423392af246d119e45e8a290b1e1584af3894f117a28a42338a65200a2802233c193117a20842b0874d0da21f14b2f87750436249443c937308ce0b3c4a948bd8e9a0874b2f44e3923a57020f0c1b5110a1f143a6838b0a420ebc1d9941312c2118456a8ad103262ae40f088e50d062ab450241e191ae22f443c85a926e6078423284e292c322140da86d1075e0ecca09832d0f8a1d344b08ae30326279cb2f8775043a2474514886d1a3627ca4b0c885036a356438286d10f8a1d34b2f8775043a24745149441129f28343418ac091b71584b87970c910b03b449189c5110a5c3c2c78b94910b03b45788923138a25840da8a0915c20e2c3e7856312ca233c46d88e3129e22149ae8a28929f253c50b49659256085c4cc496187620ecc3a3875329522bc2491c92301da06d4570818d2c0226624a7c6831599248e0d49719124626244918461036a1f143a6818d0716278c4a78a0514523e546ce887b12ae238cb8582cd15b5253eb83820b031a50ac43a92231571248e0da87c50e9a06a42e985c101da1bcc01580190da21dd448e886d285e0b6c0a9894f036a1b4407687c50e9a1dd44928823124624440c6852112c24f4491b872e92c328c44ba494fa65e0caa4a0c1a923d116264a085890b0a2b824a0cab30b0e2a7a076c0ed150228842b08941129e0ecc7c895dd0b82173c1d88675242a259454c494f8a420b3c93a8820928303b41d98f91150225044d78483127125060768a811282253c23d8a98928325044d183771041250601583b301da3e4400c815312c228bc0c481b50a42174c2e083af0df226a429894130f9e084498988d111b62074b4e8a1b1281268e0768a210ac22b7a4b0c0ed144215845178189071606d429089572e121f3c92e9707131123861d883b3237a47ac261907a88c306d41d783b3159103b60da88e101da1f3c29083b112c22a843368ac108f6257422e846108b202d44de8561031a4b4a4b0c471158103b647080ed12c2208416788e101da15944b0882114d606d429085d30056170400c83b306f20ddc2cb86f902b2449436b89a3128129ae54f8a2d859e120c4ab496195be15962b18565153d03b6470866d036a14841d880ed12c226dc827856911a2207422e80b52af9258633683b112c103b633683b101da25862c9845881db158c0da87cf0ea60e2c29080ed137226cc93a8a2913421a0c47188cf1256085c4b540ed8a4203b49948a2881db14840da8d590cda0d2401385cf0542274c5358211036a1f3c0c98753071603b4167896081db14840da904f11b608440c98a2d140227cc076882b12e528b60da87cf071614841d783b301d658440ae8aa9147e1a0c51686ff1b592aa6290904f11b608443e7819307161c1c4158a2d0d06261a4b0c953127e478407a8683290624da470c1b5183623845548adb15da158c4b08adf145228443418ac495bf148493a4961875e0ecc6ac8ae52826292438387530ac6) (q (ReplayFast.packedGroup 6 0x2144a1a83ca8ae301d41db407d8b0601f44bf456582c641ba1d9c3af0766504c29085710aca264c572816315b61f5c93a95c50ac2158c4e0970f15d915962b292ff086e15cc2c4807f00fb01f449b4589875e387a2b9c97f0ae6160e03f807b129515ce1d783b11efe3e047c183dd147115962b88027076215cc1668ec5265a03b40fb8113276614841d892750ac24f1422d8565154115ce00c8021011a4cbc166932d20fd15c601388210fc228a438885d3005617042e495cb2b0e1cf42b6c31b0df515aeb498f8c8a830f6c271c02100320ebc9cb44618af64ae221bc3af25fe1012201c7910cf10ede1d78e7c874b5c5401341e18fb259da0dad3e5248d06462b3927481db1c441a240898f9216a2013c3b3076203b463f8089004e085c0da87cf0a4200ac00c83af0322054c4db89b908c224ac469881710ca2444399872f20d614c4a0989a5280209dcb76419181da0dcc0c840ed8112009c10b81b503220784076852114be29644d383a51502298c2b1892b11a6205c0c0814306f62872044c1b50f9e009c076808914be57141d2c02701da05840b183a481130ecc1d88c7f076e02242908ad50ad249d21dbc3b3076231fc0da87cf004e14845148089076e2b54b838a052c2203d455c4089836a1f3c0138521075e4e2403a96810805009e0138437011206440da83af0762138c202861b132619b4089845c89c726240da87cf0a42022421b819120da25ac98988d3122248dc399408981da25ec0c88373032210dc540808908c22b542b489b688c3158c2bd89bc8113064421b8a81036a022423085210f9e24ac989821b127111860da852115aa413c4db408981da25ec4698911036a14843e792370e5e26240da86d712ea0dc40c8402783c200ac01080270032260c2308191011240ac548866d09c502260448541032219b49f345418762406422e44e3804e173c271868b0a6e0a744e944e3a38e0642230c089032241b421bc1e1005600840138019130502262908021003214dc04444358d9e1b2c9e543b787120e3c53d419183c203b40da852107620ecc0c88a9f14be2b8463f87c515aa2ae41db89b70b32116c05a9418876f0ecc1d88c7f15aa159c290847b08f2255c9018ada876b0e3c6784191886a11842618437076e06441da85d30b821bcc076802b00320ebc1d883b30b3231fc52e846502a641da230c437076e06441da85d30b821bcc07683af07620ecc8ef846509c510de0c881b50da210d426c84c100560064566815320e50ede0c884350ba61704379802b00320ecc1db8461097610da230c02b00320ecc8fe84d502a642121dbc02b00320ecc26984c109b2054c840419183c20edc23081912e1e0ed42e985c10de606d41d783b30af247948fe84650ad6123c560446187622acc22d80dd12d211ec566419181da06d4368819114cd0ede21a81b50ac2118436884d9076d11ce40b818088c30ed42e985c10de606d429083af076611848fd91df08ca14c426e856a88c3118421a83b50ba6170437984c30ada0ebc23281d920ed11860f080ed07620ecc239443583c203b41d883b308c215042398541076a06d41d783b30ae61b4421a8571235910d63688561086915ce2e985c10de60ecc8e483b1075e46dc2b6cac1091e06d42b5cacd147e119c4c3454188c20ed42e985c10de60ebc1d883b32e1e15ac0c891d1236e472429d8ac088c30ed42e985c10de606d41d784610a8215ac2b686d1138a4b642b791b10ae31194566456d876647448e4853b137a161c96c456b8ba6170437980ed036a299c53186d10ada47422a0c5d30b821bcc07681b5075e0ec41d98c7f14ce297436891b688c3174c2e086f3036a00ac00c83b308c2472436889c502a626640a0906888c3174c2e086f301da0ebc1d883b308c246dc271c59918fe2972230c3b50ba6170437981b50056006436884c5159a054c4cb43b58ba6170437981b507620ecc1da91b923821b4425e8435898a0ede290899912ca085c4a49352876b174c2e086f303c203b41d883b3076e0ed48f684bb08c210d4239c58f18fe296221ac5d30b821bcc1d883b5076e0ecc8f684bb08c2130c83e81d7075e4774790852123e2165422e8647036a0ebc1d98531282610d40da87c508e625e4523821726a24c7c4954473836a1f14076870708ce261c4c7846b26c24d42233c7071d7910d62908999149e1f3c10b94a0876b0edc2e985c10de606d429083af07620ecc36886d509a627e4260846123b20ed41ee96cd133214c444484dd2826259444a8a4f11a61fe4b8d43b7805600641d883b3076e130426c815320f10ede2e985c10de600ac00c83b1076647b4261815320f90ed61d883b30982405a0f0c1e1076a0edc2e985c10de610a407681b507620ecc21a8c7f0b2a2e5423086d1085647421dac42901da0ec41d983b5086a31fc1b98596886b11c452e43b58762486421a842901da11c452e846708560ed4803446788e203b452e843503c200ac00c88e106e6054a230c3b1076646f48f584c123e510d60f080ed0ac215ac2c283b71442298c1b989bc881f1c1c39743b7885216242c188db13890ed61b995dc874b0ebc1d98a61282628d20f0c1e115c203b452f8373036a0e9456d87cd03c22b840768a5f136e0ecc1d88c7f15aa0db441083b513c50e964f181b5074a1f440f08ae10766) (ReplayFast.packedGroup 6 0x17442e58a7f132900ae0d9802b0d160b2c166834712a2251c238821d0fae253435587df0d46173c3238967256a21f447e82130af22552355c2cd0d161aac3658966842750eca7082128d970b341658947043a258c9ae888311ae2554356c5172b091aae4a884710b9e25321a3c233046a06cc015868b058e07fc16582cd068d19fe9c3837c82134d9c0844347803e005c243847b150a021c1a345cf8fb64e821a3ca71046e08cc2e79597068e2aec3888ac7118626122e7ca71147a26140b0923107bf1404205402b80560f7c54b847915490f7e2408471158500ae01585cf09120f7a2e7c02b12be11ec56143df88f22542015c1b30b86174416483df0b9e19cc0158a7d15ea26449f98ad8805706cc164802b070608c411a80dd204a19c623c89de8c9309d48644619acf6240c90445cf87be16340d980fb210600c401582c906fa037410f819b0ce10f7e0d982c921ee06cc07d90830f620b242e783df0c92037401286190ac2459a338c029002e3a82324c237046a3c9a30cc1b301f6420c33e85cf0c921f541c48429044e087423c935d2ce624d455f8a5b110621ec309861903261d4c43c886d11c6235492383510d5a520431893588c932bac9ae888311ae26447858ab487bf06cc07d908321ee19c4324820f07be2bac9ae94e111062bd4411803114564f6c56c43df841e06cc07d90830cfa59cc30d93571106208c107927508f2140455f8ac729c20f7c56586ed156a4f6c5114649936211e44df45cf83660b2411882330b9e02d408980dd0c923d7c338c6711376158c4da46718ad215ec56946498ac243dc32489bf15d6063c6e14649a6ba220c23c882313621aac55f45cf8c8e00942e8842708b91726018837c8b8308c424dc23320fd084e4ad802b128906ce109899f036627dc24d93291405126e2e08970842725c42e4837b13de06cc4fb85cf073621fc40b823704661f5c50185190286150424d8a0702c2084a2e4ca15036617244fb45cf836627dc10a89708b9325c49f98a028b8314645014213ab2e27c20d9c9c712e206cc4f886490b8227d40148231046a084c36789ef06ea267c2e486712ba63b3a2e4c1b313e225c42e48375133e0ddc50a81610b8227d41198327140605042c3904104e6173a2e4c375133e25c4324823121960c9c36590348427084c0d989f10b8227d436789ee8427284c0d989f112e20ddc1ba8a150b92267a0d9c971046e08ccacb8a0702c617044fa8029046208d400b8a7f0682284c37f8513042628541bc8377133e05444f789c7031a04fc81a81b305464132109c9711426144c0b186490b8227d43a687c50426283c33f86d5138d19fe2e089f507162474471867f13fd084e4b88649059e24f4109807b12291b563e386530ee51b3e16e86ce8d97050450146498d9627bc3248a150da6284c2e089f5046e08cc53f89f105ba271c367c237046208ec85a46498c920de44cf46cb8c920dd44cf46498c922854365837713dd1b2e4b881a90052005c183813f02a208dc1189051061640d2324c1a90c92280a338c237046208cc53f832b13e227bc16e813f20a11926364823704621b64b26832b13dd174e3e3971e8b9f082c40a93228b830da42e045c9ac1a280a2e0c9ef06d6267c0158a0b031e00a400b836d142a271c2ba874b12e205449e8813f1046249450a89ef0baa08dc11885c3046a280c37d86d9209640fc15287788057069401545898d1a0b1a2c1c52525d10bde17b83668ae719047184571a47a22dc8f745418a1a49c2290c2b905a5138e39b87390f8112de94683bc896713542619190886f08ac2ff864911b90f7e3db87a90e750f2e244848116510ede386860e876741ac49789d112f90ebe6dd8f7d0d663e921d2c4cd096e47120acc4c9098e12cc8e4407d9bca53ac6be402b846e08d43b28366804f157c2ac87590b3d008629b8f008033056403e932f004200641d98a29265a009c046907e804f0ecc41083af042e009c3e98521074a11e455e81632822205c46985a900560dd4b8c8377159900ae0158a2487670ebc10b80270a424d740ac847910fe0e9494a8abc876342f423290be875f009c23c898682b3009c242902a811717a41df402b804e11e42a08a87074a022c55c85610ac600ac560408b804e11e44c38abd1572009c3e98521042e058c0a1953880572884b878307004e174c01585c10032056437d8479157226cc9548acc804f0ec401383b30a420edc04583a5075e28a441082cf1286256449f893702ce095440c43af874a10dc1668521043a4d7443f881710ca0ebc522937d12f10ebe2e985c10b9e17241d7898b2bfe25ca1d7c521271d022e1db83b1004e0ecc04584e31476252c1668a8713f603d43418255056e081443d88cc8117208404582cf1295022e4108a29004217241378019075e0b3c4a1808b127e09547b48f6f07be3d9a1dbc3b727ce2a421dbc3b31492009c29083a515ca264c38481672822204c40b886310fe0edc19a43b182064bfc1d843b784aa28444668a2887633b14a0680190042040c04583b6804f01d4762802680fb01d4762402780fa00841d985c904de0ebc2b88a9112fe28ec166807713f60954013911f04f24cbc84c4027876628ec54882cd13f6095454383b10796448c2ef802687970ec42329114804f0954013871f0bfa18844748749112a)))) (q (q (ReplayFast.packedGroup 6 0x9065e680b683671144a7640c7807a0efc225931880530a8c06340178052005c0ab41679a22188200fc1b3044e007c119801702ce24ec120896c82cf059c16782270ce227a20b3c227036600ac15782d3139e059c4cd820f05560e6a120c08700f63d920d9c227005609540d985cb139506ce497824300560954113823704661aac12082cf1396273c0d9833f02ba59b403a884c8483089c01582410d960abc168837713d91b2e49787691262007c00b86ca92675b6caf0493182ce0b3c1c1492f848200ac12a8227055e08dc1188233139627a4169959712060dd44f2896d13d6266c10587cd0c364fec4984903846e08cc53f46f587de5b322eac3a72d9a00f491c434ba0c209d481a4289869607aa120c243005609541138237003e08c411980171396272453f85cb04820a24043907e8513059c2ea4241805609544e585cb139a08cc11b8a7f13d625b4acb89e512660964118823513d2186c3e6913b22c23fe486385710512026412045d5844e25b44f589c90052005c0a8837d13360b3c09f89e90c364182121c02b04aa089c4e5892f044e2724119823700560abc2ea801f0462170c012801714fe25b4481808712760b54070940b00f6090c37a8f46925f00ac1578025002e240c168837501c1240e1188233022641fa471c5e50fdd232608e86a91355172e01582af046e08cc2e58235125d1dd601885ce8ee3058c42642278ee200ac11b801f0462089c1198235002e41fc0438113021e023408b88e307b63a044648307216a428484b8fbb218e42ec141828104b20e9c2ef96cd049e222486088dd0eea1aa476748c9846608c483f8017003e021c04683db022608dc4648a7f11c600ac2ea82370462089c1198235216a428484b8fbb218e24d485d828304b24b241d385df1d9e5b343548f36919308cc118907f002e007c043811311c600a49cf88c912ee2864520814320692326015823104664b3a3b8c02b0baa08dc00f82310b8608cc11a80172b2e240c83f8771010e044c04688e30a561be446482551432292c52086d71d9d23261188233212d1dc611982372b2e007c118801720fe021c08988e311920e8cb58802b046208cc3b848c9802e007c119823120fe021c08988e3011a240c11b802b055e1754014823505a6059c4728151206a430c85a9097218e24d412a92c911923b3a481c233046e565c01582af003e08c400b890320fe021c089808d11c624dc16988e50ee3430c84b82550ee124de48183a32d620dd41bb85d5046e00a411885c3002e24da481c233046e565c2ea8029003e08c42e1801720fe021c089808d11c614ac481837706ea24de3799630920700ac1578237005208c4119801705a6059c84b893502a609544438902926b08c411a8f3c925f0cfcae581f70f5e0d9a16fc8a70915059e16f8237046624d4acb8531046608dc49a959705be24bc56780dd02ce08c447190c2926b24bc06e8167048600ac1188233059e240c47192ce925f059c16f85c10226090c9da8231046a38f44978231046611042218c571f9209d47ec492f93022aac55895a1153924ae2ad9166924700f41dd49039206290248ec2d71d3a0822481ca4d146e4fcc4bb42df82ce170400b801f011a087c01585d5046e00a41188233059e29fc089810f11c623940b989031d0208240e4819b27f2070425882df259e28ca16fc02b046208d414082df215240cc25f90ac920708c474148e58e1e14aca6d48e3846608d4470c8c311b70a8c46ad0fb119b09d489d48c39f9e09d47fc48c183f62ba245ec5310811204e1088812899308445294461842211821d2c4c9074910ce25d8432916f179453c48a185ae5a82442c5a32ce921e67538b6e85f7175417d42f7833a0bda431c32726a913d630484f4909304ccb3148218bd248ea40cc5ed1c8103fe00c82af005603fa40ac38d2905204e3e493a4901b082c5e841bd842a06f23cdc3db2bf91de63e796048eeb1ae492642fb8e2a0bea397c75d2c0d059e0b3877526ba1cba3bac02b046e08ccacb89cb04aa0aae43d82050e92277a0b3c2ab005627944e5825502ce1c24397935d2aea21fa155c2ab0e5f0b3c4e742ab84864d7444188d70ef208744f6958513c1090e01585d5046e00a401285d104660de4155872f0eea0a044e789df0d0603d415b82551396565c3bc92750ac211c412189d88ef3006411b82332b2e17542e185d10b964d8a3bac72f046e0dcc1bc802b0466294452d868301ea0adc12a8a332b2e0dcc2ea8029004a17443ba8593048719b406e824308bd1cbe1bc872e85c3179432c42ab86f200ac15782d106f200ac15589cf1d46277a155c37906f60b840158231046608d411d909504aa087c3ed83790baa08dc014801f046200942e882330b9608d41558a3714e2565c1ec90a508ca429c121c243084d0aae11b837300561754014823326ba4d9443d887d040a2124a8282ad0556296c54b8a3d0c8e02d49f485932b2e2afc7c8819b21263ae2170c02b143e3a8c51142df80562b4c53a93e913c1090e9778f908483090c12082e105be20323baca5b08e2295a3b8ca4b0a4a25da15bd35d109e0ada176c34b02460bb239dc8a129011cbe01582af05a11b5601e945c8d9f095430d8f9e8d97021c2e046ab8baa170c2e885cb12dd0d1e157928e8427565c29841b3846e08ccacb85d50b86) (q (ReplayFast.packedGroup 6 0x1eac2d187b91bd6262c10382030f56168c0fa81fd0f721cfc3d9499f8d4e197a4c3c11d080d1be62e386f8819f033c3dc87ab0e7a168c103820303ea07f457385311dc9033e7788e91019e09d474140cf819e3b0c35d83070f72080c7488253068a0c0400a9446819f267c778830d1df20c2474180cf0be60c1c9848986933f375406f8eeb03b23b2a4cec0112505266e1869048932f3a34a568e60932b0044137498586f20b624bec11d0d2f06c434b44cb812600b2227c11f080f01040a592c307750cce08284ca865318a43158e8b2a4a39ea0b2d2630082521206fc32912fa3bc47268333080e037c22784290b463b542ef8531130a14bc38f86ed07b605940aa83b91baa222c09f87eb1df6316a4c5cef11d22261e13b8e3a930b0ccc06f8ba892fb081c10187ab0b4607d40fe87b90e861ece5738ee486670ca419984bf01be5a2c6ea4333865253fc06f8eff09aa5a2c7384329880e15843d987ab0b4616843cc832921f2008c255897d066626547944333897a0cca4bec7ab0f6615842038799089e19b44c280df0f561ecc2b084070f32113c33685690369101e06f897d080e549a4bec5630b4215be2bd857918d50ca606f832912fa15bc232898a8adf261c2b7899692fb3c8c25e897c932f16842bd8c5c9317262c25e899589763c224becf1929fa25f24c5c98b09a63cbc4be498b9e524bdc78b49878b42158c62e497d89ae3752194c0df080e0ca4a93440781be16842c094e28653113c33683290ad22612194c44f0cda037c0dacc6308f2316a0b2c0df0b4234a42b48c3081bf101c76e844f0ac207f40fa816503ba037c3d587b3293a1e644ca40df933653fc06f84bf09aa3bfa06fc56103fa07d40b281dd089e037406f8793130d037e2b081fd03ea05940ee94ff080e266c4cb844f01ba037c0da897d133a262c4d089a50652309c4cf96a4934b0a944cf96a51b2e309ca8c8eb2933f0de44c9cb6708f6361a4c5c56103fa07d40b281dd063a3a0a4bec56103fa07d40b281dd063a101c4cb87692d4a309c4cf8e8a880f262c4c98997089e15840fe81f502ca077406e897d080e268a4bec98b13261034227856103fa07d40b281dd01ba16844d2897d2ab526964cb856103fa07d40b2824903b9101e2d185a109524f542034993933615840fe81f502ca077425f899329fe0c74746498b9316265c227856103fa07d40b281dd01ba06d42d08563134a08ec5a449a58ac6265c0da85a108f608ec690498b889e15840fe81f502ca077406e899d133e266c4cb844f0ac207f40fa816503ba03740da89a1134a0de44c549a58476340a4d0c9a11347347c23d8b4493430c249ae887b10da491c4d0847b17320dcc5ad49a19bfa0dcc6b2499f932e06d42d08567047634a24cec5a12ab5266e0b28dd4933317a49a09570932f0dec227856103fa07d40b281dd132b03744c3499382ca375426b84d51e1105960ea81649323004c011815682cb15840b2433389a63bfa0dac1b50b4215e42b1899118f6264c1998ce106f2327a4c9c5a30b42335a4c8c37b131d0cce0da85030fae158c22785a10666264466f86d7272926462d08cc50f7a11e466e866d2bc10cce0da85630af2168467041b58b42333c2b38cd506f2326c2d18ccd06f631e43eb837319221d4c10e83331912080c3dc834305b606d24c7c5790ac633824c3c9870ac6159c4c5cdfd08f62e624c3c5a1130e11ec7004987972615e45cd49858b4254c46fb498188f62e1a199c70905ba0ccc1cf497d9d1614ec746444f889e25f2317c38b01ea56ac68d444f889e0dec4c0444f8b42113c4c3897d0ac2262c3178e87080e261474694ef2a4a4a5c25d8e951cf6394c1538cb6880f168c2d094fd2a222754203462f83ea07f4124862f03b9262e4c58563047632ea4c5c23b196d05960fa81fd03ba395c09d8164931335fc2b38d84930f345c2b18d149303113c2d08980930b16847468e871c2e3a2a4c1d2a717f614646ee4981930215e42b18dec86430c845fe497f92fe31642b38c52930337942b38dde92ff15a42c08dec92fb113c2d0897b92f615ecb46497b98a6158c62849798b9a16fc33a49778f2619da227c44f085a25da227d4ef089d25de21f8efc92eb0044713444f8b424a5c4ba8f07089e39624bac4490896397a4b9c517262525c6a6886a28c33186c30c496f8d42580a4b6c6650cd60aaa4b5c5a100621bb43ec87590f321f044b4c6670cde250a4b3c045274d259637786e70555258e08f84c3093d24362f484d308921dbca99890c92c3114ca07495f861e41424aec7592a05256e28995b090a70a04429942a856b0a0415a494f8b1e066c4a749599a1a140c68549579776578a4aac06f1d5d254e49881dc92a306540ee494f843e4c724a6c7cb0cae34b2484c0010012052244dc89b079111fe2f486df2d32242423f8e389297050c28381632af20e6a4a4c0d502311816302909e80330064b6c412d803204b24a3c0192ab11d8600c8760833f00640cf419580320652357c0190d5d251600c9344928700649a7494180323b9a49fc01919d124f600c966e9277006476c4939803250c2178c01905e124de00c925a926b0064972493180324ea2497c01926651b2e00c93168d570064958467b80324a12338c0192449175e00c867a805b006401642ab8032175a121c5192829) (ReplayFast.packedGroup 6 0x3ebc7f48fed1fe60474a148406889f3ebc7f68ff32842113a52cc01b2c55295e2f8956094a716ec1374a51948619ca2cbc25305ae242419c89c70555009e27280270b2d25fe12982d7041219c44bf4a4f84de06543388208837b1f5c0de4a4d8bca11049d88906949711d45b24a498f5e1e9439e4a47a1ce3f02454c8a9091529160b98208880717bc20142df9116119416f4a439286168a520d2830c161d14a5544b7896e390a51fc9b101c528f6a6d87410bde250a51dc115021a082212bc18f0e96095a51cca3914762bf40a28af8947705040a18b0e94732c1c5a2813f162d28de96e9490946b087c0cc81dc8f371e6cadd4a33870e54ac1954a31833e156a517c01d0961289e2428a26945b1d842ab4a2b825e05ca514d46d0655289e23a8d528f371e6c23d8ca8894316cc31184a10a72109a24ed245115a105c005849c944b18e4ace498b8552262a511c909060128165028475140a12146914a218aaa287a504ca091442404c151914a94430a941548fe0876b1f241da4a1f8c7e109a2a9c553118128762aa842694373c745b04a199432121cb294a1996f611ec6db4a178ec2157250ac759034d284e04d898a927324e401684b101aa28460cf841b0165283e0d0802c941b3eec86281b12069282e20d855894133efc87082a72149281e8568fc5054e43ca502cd0f08f23422501c5810ace3122500c1a1033a00b24ffc32b06ae0c124fec0af084927ee49c811893f3087c3f849f7a60618e422e44d18b0e13424fac5ed2ae127ce07f82c693e30ae4b5649ef80da01a4104482987ba110c3bbc5e9007a1aa41d4811d09b2498c0fe830d10862224447820b25be06ac42b88fb26220bac37081610e9a1f143bb961511fa217c02d882893db1a9c4b14333806e110c19947ab80c6020c03087aa93d7045c10449e98bd24d224f3c30d2621210e26c88432586022a4f2c0470b15278e4f189e5210a134c83449e5897612f483849e3aafe42424f0c0ad0411277e388873c8f3b1d343ce46578cae32bc6538651196527761878e648caf542c6d386571b99276621184210c7e156a4eac5ef1e665a9435a86b712de19ca4e9c70f0a561d0a4e8c60907a9273e86189559eb205ec81a40cf819e25524e6c0cf274d259e06789668c0b033c3024953819e254a4b7c0cf12dd138e06784e29397033ca9449c9819e56f24e3c0cf2ddd271606796f89387033cb55478b819e1e2a1afc0cf06bd270606793b8937f033c9d549bd819e51e24ddc0cf2d3d26e60679694936f033c78249b5819e509a4d9c0cf1c3526c6067962e9343033ca1f4997819e4e324bfc0cf20a524de067954e9263033c74f4745819e1d12489c0cf296924260679380904b033c54447f5819e4faa3f8c0cf27f11fa606789368f83033ca0447bd819e24c23d9c0cf0fe102ee06780ba858b033c16247ab819e49523abc0cf0ead1aae06792f08b73033c90545a3819e1aaa2d0c0cf2481162e06792528253033c094450b819e1f02104c0cf041113463e295be88ff083c9c893248793033ca1f93f6878f1e4c541434f819e25541ea4329819e08cc3be87870cce4bc41554203a80a25fa0fac03b007240d206fd6ad26d1033e19480cf03ea011406f8eeb0226080c3f440cf819e3752194c0cf104906ce2d986e0819f3b5402080df1dd63bc42d08e73111a4a4406795252a8e1ecc76a85df1d5a395c9338ef4819f3b740d98ed500823bc42d08e73111a4a4444587eb112620442ef8e4d069e04ec1d381f5019e142c1e48621078e1fd411582751d2a3a2419486590b1610d47478e9709a21494a7f8996878f06cc28583c90f7a1eac1e343c99daa010477885a11ce6222444a8e4d069e033c34c861b1d2a09d43fa8e910b72119479a83c908fe001c2d9834c8a1706cc778850b0d323bd2285c1b30f7a1eac3518ed500823bc42d08e7311161fac2ef8e4d069e07d403a85a30c42242448989a1136249a422e850b1bcd26c677887f504560d3c76a85df1c9a01042d08e7311161fac310888d25220e9c0fa85bb0be654d478a8f170c5210d432c49a183ea2ffc22e847b02262c22489cef1069e3b542ef8e4d00821684739888b0fd618840fa87bd0f5606cc35180750b4637fc2858c0692131ef43d581b3078f1a8c76a80411de216847398889112a0d3c0fa8e4308ca3a746eb8d6908b906ce0fa81b329ea3a0c76a80411de21684739888b114e224c41c88111112491444a8e4d069e07d406780df04ea51ec3fa8e9d1d2216e423283c70792001c004805d00b624241a68413080e16cc0c78d691cae02f4245869b0c3611fc2868e2324b906ce77889a11d1609d43238e9103663bc42dc8e9d1daa01042d08e731112215c0fa80cf151a26c472b82a31d6618e473c89131d8e0d2499f49b19d3a35a40fa45a19daa3bc40fa84430856168472d89b11ad23a724d8ced5085611042d08f1f03ea09d4a7a89b08b433b54221844101be3bacaa387b31cbd06ce06f8eeb0b423cd40d98f2293633b54215844101be3bac2d08e9503663a2a1a7c34f1da926be35d949693532e3c4d3cdd908f62e124d2d46b2aad2686a7a81f49337011408992fd01c5262e94f803b28d51ee693a8c748f67037c77585a12a85140e281851917d91cfe6b9850d17b5081e6dc850d17d5080e00d93ba83fb17a44cd41f59316))) (q (ReplayFast.packedGroup 6 0x213c95a42df85be399c2dd8d3511563f5c454901c915734d48c488b71152446a16fcfc721c622dc86a4203847a557c930823902060b7c5049013236a5ab4b66844308ba476c449809b100a03240d483831aa6478c9b4820285bf0b7c11c8e9085bf040c11c926105be557c22e92151156402c732901e9157040c74684010a02462c04d84650916376c6bd88ab29d6557216fd0f5205e474c62b96ad2d9a0b7c8fa423d847208f4748d6ad18393a2e213854b08c508f611e82a91fdd08f61548103047a3fb47458ff09d1f3f447458fd49d1b36846778d6d08da11ac13a82b69d17119473d4e89815e067c2134e87a0220a9c8a44e839d06479c1fd8fa09d070f941f38fa89cf328241f28fe69ce739e47394e7b88824ec49594e79a75e3e6244fc4650916227ca404e739f423e647328fa285eb590c17a4e71814e114c2a584209153390c23288a89cd710a48724e698856027e318809e9aa31794269876f1aa1027e04f84652962390a732c46527623d22730c1131eed397e7ad82a51ee9396e12a8d4287c7403c1f183ed1ffd2b4e8bb8fed054e44ba02ad2b311261fec72d82a71f9e2b4c02a4e5ba1f64b6c02ac055010139667b98f8d054e3cfa72bc39505561c5448495ca9ca71c6c298427384be222211fc23d047e0aa472b82731fa63f447298fd49caf3d047a28f3b096e3d0a1a6c46501360d32729c465149939362329489113e122a720cff70552431271dcf3f1eb20aa47c64e399f7642f485f90bb116e4322713c2a922ed388e7e382a7215d0f4e1e883d31c3f16eca534e1b849648b42de80130845385e18b8d0c9c2b44dc8ce82a71fe90d961ca81710e3608241b2850a9c1b30545dd952f2b2d30767e68e0d054e3072706cfbb054a3f72366d19d0d9a430a700d07f1c3a38026efcddf06b20d3a700c6ab04d537b618b95ca9bd70c5c1a14de784c600b26efc29b05321714b094dd98cc619a433d8c5c9bab1e0c31a86789b871c3c0b94dbb9a862f9c6d48d6d02c214944264bef97ea2f6c5d2962917dd36b62088e689b3b1c541a14d958706588c1c34d838c6a1d9a688c0ad28352e3610a94f282cb13640b24aeb815a0a7a494ce6b094e30e2459c21f038a03644988a4e8e8b0e4c1b887448e671f34399475f86ce1d7c57548b18726142c2d0c5a1171914ee3d78d10893b12748b2918d234a465c08e95530d6622c224ec49d023e1a9c24f88b3115a217448296c122c624a48af449da32a456c8c8811d0d5224a492596c0875f3e347a58f89075e3e147c18f8f125214ec24e890495232a444de4d7fa7c22a5ca3180f7041135de0338ccd8fb633342854d7386ba1534b7d4d658c6e02ca6acc42b2035354e22e859e9a5b1e343c982709a431e4c2f78d17938e19ca138d3350e7a1c44138435b8c820d6a688c6450e2934363b2950099ff3cc4ac490de99e336c45608eef07de2fa2674c045287a259a670c4f509de100266fc9b101cd337633786670e290bd606a80dd005a0e0c0ce82f499af265c9eb45c38ba2170c3394aa980362aa2667c0cf07b1333630283d70e2624ba1adc35b053533164d092ee97bb0d9c1c14abf99fe2f746c18583842e160a3a2c38706fa2afc33187150e8932eeac896e91819327e4a7876693bf1f844ef4c91a4d231ee2dd95ca98df27bc134478f843e07723c2c7850f1d3196334878318bb1c542854c538f5e0d5c1a14c4986fe0be47954c3192ca1cf22e4c5c90705309e86590b5061a40d260dc37706da2ff6916824b002654da5fdc2492c1249a4558c36f15612ace8648ab320c52f4638881e0979b1f6449b4a53a45a092c0088a5297771404b1f4ba98d5609ba5cdc50b0d561c541374b9597b635dc6bc95a11ae12e4e26a89e2971f278c26c912485eb0bd41b34b8d8ebe0aaa5b7d3830e2e0aaa5b3c567279d2d1629b920d0a5d2bf61e6860e95ef120c57ac47b1af52bce10b96ea95e352644e183b28eef467c8ae917d20ba3b8c3bb917095df2e145818b6316ee2d524a6c21715fd0a3e7068d951bc60a3c4a68e1495db0064ac74aeb8ec60aaa574c3970c0a4a72572c47917112b8e2a1952295c314bc3ec920c95bf130c26c902295b7268456cc7c125dd2b567d88fb509823eca3c7c78f0a152b4e9718f3e95a33fd43948ff8959f074c1124acd8b3e5b8c22e4ac995922b2e56584d509ae45e2565d17309b24692564d24f20aa2b1e269905e958b38542c08c64958715e46374ac18c0a0f5255fc37d070e1e3451193868e2b1c6438a82aa957b07044e04abb833e157255cc4eb26612ad69458ab48c7f18fc2854ab589062e32559c30922c52ac62de88be955b08249c1817294eb29d47fc4aab8c720aaa554c02302e528a60968a28954b42ec86284d520692a862778534953f142c1b389090e392a76277850a95330abc0158397053e175c5484a9786b202b45574a9186b20822544c1f903fe03fcb3f929c950f0dc49754a85ab225ba4ab74a838f061e342854a819c6216f49344a7d9456082253dc4eb0e3929e601895f094eb0fbc7f64a71a25e0fbc89d47558cf21d541554a6b8fbe2594533c9430e7929964e3878b0cf1298e20284ed0815298658d8b5d10262e7a44dd13b226244d487d9133225a44bc2ff83a900be1194359822b0bbe226a52fc6612429038605180e094bb136435483e894b7) (q (ReplayFast.packedGroup 6 0x40c6b78607211205b4008801b13de22cca1b85c90852069444f8ebf23e90ade74181031f523d8473980a724f23afc06e80db04ea17247b881a512fd08f68588e6104f2454a11cc0050d460b3410181130d1208f412482391f020a3e3db83b084731a4c16682cf000a1a8c1018113047a49a42f9824900621efc3d887b72b1e08e211fc031014e49e475f80dd1af508f616682cf000a1a8c101811320fe1efc08a908913de006c303816d0466043434487b7116617241aa95ca8407001435186890d0e1edc16682032cda08f411f828f23ce3e8413b82f522410a3e74182310f6e45343418c310a1108fe1018e97047b080c00286a30d121a1c16782cd0d2639f4b3687b7080a08f411f828f1d0e0adc17ac99d0c0d0ade15b8fd304ee3d0a15bc2a71eea09dc87e428f9cfa101411e82270f621edc1478683186200c4471428f847e341c153913b1cb209ce13b90fa847f09fcb56939908ba485401888aa847b101473e823d141209fcb56845d242a35b46778ea31b4108f60818c1d080a39f4b56962b08ba485400d8da12112119411f8e768407080c16680050d4640e41678693047a479c890827521c209cc962423d84060b3400286a320721a1c349828f1cce176411e8d5307ca559a11ed0392d5a08f469f428f983a040c34982cd000a1a8c3438203047a5ab490a90390b3509ce01882b6847b0f6ca5c4203847a0b341018db104e508f6147871f059a001435190390d0e1a4c17a823d093a0ea46a28fdf08d611042fe862111d223b444a88912d9a3d2495983b91f6e3ee402087f90cbe3eb426e84910d4a291a11ec2cd000a1a8c343828f05ea08f481c810f022e1efc167827f2d5a58ac22e9215015a22ac10484010a562aa4ace8a7e85eb0bd424ece6f2b1d11ae71182a505523f9a147c2cd059e0014351823d0d121a4c1018e670bb236c481c810f022e040c14792c51cde2b4c23582a71d1911ae87d8fdd2276180cb66846b11161f3caa8428fa58a39bc3df87b10f6e09fcb56962b28ca117490a80ad041222ac200850106920c1c18b832306de572c2cf8ba31552157456484dd09d20a3c62888b917f212743e795ea915722ac6d042038d260b34167823d1b62080c1668a5c99230aa4461423d859a001435186870d2600c496282f5047a29767488e3885eb0f6c67f82a5055252e473c4005859a1e9c002811305ea3e341afc35f049249a42dd91a71bda09ac13b911086bf3a5486442f5800a044c3d687a7059a0bd41af8f8124d216ec12483b19bda09ac8bf827722090d7e1af8e5f217a0a9413c914885eb1a4c16682cf0f4e1e943d687db0fbe0014089823986be08e452e8405044e0ec46488a3b24d216ec02682491bda50dc13582f4992349a4026824903ee32440698bdd862e2f72648c5d72cae14d408543b19cfa10141138103022a08e46a28c9114765a448508441149a241c31581c5076222341c18e71252206948628a030cb1324608181f72d2229341d8907f00da31bc941893d292529767c583a91eb20924934831d062e0c8c2dd8c9104d63d947b98f7f1f1e3de47a5822b14b92a060e28355070508e6152823904f244ea11cc2390ad50d7e08a810d1c621714540945720fe09ac1af95ca9cef39dc7ae4e97a1923e3474ac279234d3a3e18c81569ccb52347fc4dab94020e0a002c2cd059e1f6c3ef8db10d26001415b91810a1310147c68ffb234e45dc2ef96cd11122254a2a84dd0a1214d48ce42b79b620adc73385bb0bb234d469f96ad2302354e6a992c4905324044144d5387523fec8bb9111227a00f4b66805f062e0c8c444885f22c604748314d3f820648548c0859ba31622a488842b784064322002c2cd059e1e943ed87df1b6200147ab82b72d5a166c6a988e39eae0adcb5688e31a0f0ea472c8ff91fba29547f685db0bfa09dc48383811f9e2224a6286830cbe0c5c3548fe891c75ab42028103054e3dcc89d8a5515a6015c2ed890711c609dc44490fb112a1a0ca2a832309ba14d496d499d86860c5c341c24b245a16ec4ce459b859a0b3c3d287db0fbe36c40028f571d220ade202845d242a36a46778d6d1b56368407a8683115609fc1538281056e356c129825506ce3ce46a182ef1a7e341c3699014800b1a4c16682cf0fb636c41018103000a166c139c2732d5a354e7f782a7226109ce7f78e670b7634d42ec92c51cde0c1c18b832322d6460c882917b22ae415c1d3803d2d9a18a404d82728b3735149c98a091f7e4334b56803d2d9a117486d888911262234314809b248a201494884170192196429c85670352166c86e40058d260b3416787db1b62080c00296ad1aa6399473792c51d1b3fe41d4831706463f747fe8fed1fd23ebc1168a5d8c562972732cfbb1aa70b34b5686930f86040c6a98e670b76176469a8ad308d74b1473782a7007a5b3473d8889111e11b4235889510ae23ec01e8307062e0c8c754913f21f644b482687f90d5207f408e931109b2210c0d586e1042e1ac49df4d7b862e34341c14d53859a0a9cb5690a085bf16ec2e386f2800b043c08b810308ba485416f85db1c72399c2dd85bd1a6a354c7f8800511523a3a6a9c1031aa639348b64d53854e34d49628103007a5b3445b8e7b11122254455808322661eb43d3829d004602b41049107062e1fe4ae5951c915733bc6b68dab2a0a) (ReplayFast.packedGroup 6 0xb34a318d7f27c2142c6708aa8827300048ff813905ea52ac1ca948f1812043c08981170d421a7c1678c8b28ea530c142817912de2a3c6ea4179872a242419d817904110a16000948f23fe04e417a94ab191651d4a6182cd27c2044c167807505090bd61ca86a10d3e198c63241398002523c17a83b1298604e21d8c00129564db21afc32b1a1a0dfa17ac2cf00020b34a4793e123fe044c34f80750f060bd46dd94c327650bd66d88a711aee39541518e80850b383429a819b050a5adc144d1cd223209d486842859b4a2f9c3b88d6c833733fc53983e3054645020bcc71b072a533c1aa831906360e0c0e4819b0a6e2bc45dd8a6d1bba0fac6d1413982260b3c16693b31b6202b66778d431b522f9c2358d6c80f31a2c81c40578b32459a028c3930411001e5019641189900163d687bf0d45000602883db00ae001c08982cd000a30fc3498103015a0924934804d28d217648a6800100f20c1c191831704e609dc1168e99220641048899101074e127401b8441120e04740fe84d902f205d435488891e9a16c442b80ef10d20a241754079860e44ec8879175235218ac1918317074e00dc220890720c24584444811d0d52097c42b828505d500061838f6505ea3dfc7c7800100124acc444831704b6215c2948f7880a3001c08982cd000a30fc8a682cd000a30fc056800724d2176409c8011022608f402b8051049251a417a831706460d7c1838115016a0b3c1d886a30f5a1f6c06781c500f20e0a1d8c2cd000a30fc056800724d2176409c8011022608f402b8051049251a417a831706460d7c1838115016a0b3c3df8031019e07142e480799af60d245f7827700f2440c889904122024acc08e930b2d810d7e8ba90612352458422081fd02f6498c354810b11120f4c27288ad09ba258c8c942f5860e3dcc7c58f651f1e3dfc116862b0bfe0e9c18b83231ef23d2c46486a90082047414287f2847b0d7c1fd83f122e904e60038005015a49a42dd83d4815b001c089823c80af001c08a810d059a0014a33805700de2a4202bc2cd000e519c08980571c621714086800507b2298c08a8a9080af001c1668e3128ce171408a8ddf0009001e0568057000e0b340028c3f0d2604e2147c317258904e68bb91111ff6469c1f785df0bfe5b341c08277111639643f580670c4255546e383ff233902b602b8007059a001461f80ad2299015e00390c9234e0b340028c3f04ea4442003c05500ae001c3ef86a30d0e1a2439e82310be6259412540558f4e5352003c05705ea001400383d30a62102a003c2f52cda0b340028c3f0922015420584eb068a001402b82f50922015420584e507b60ec47ab82cf02062b4c72c8b8b0bca00dc48383811112224c40281390d461e943ed8007049648b41bf85bf002a14f2003c3a7060e0c5c1918bdd051e50840d480070016296c42f8407209904e61d882f51cb2015c56985e51716241c4469291112620141c08f572cda0b3c34987b10d0e04e4125922d0b7e005418083670b920dfc10f88350ed20464b638f550cb104e63d8823102060c5c1918031127604e41478247099512761f88a4c89230ec417a8f5703e659b402b82cf002224c4126922d25822f743ed80310d4501561d882f503e6015c1668005187e040c1ea8eb70b761a8c12687a5005e013c5698e5907e2244c02a43b185ea015c00282cd0762102c24e850907b214ac24845098022006c935824c893b16ec2e294b70499124602b82cd2d5a4854167845d05ea0ec4205850128ca3d5c0f9800509d6139463f849d053a56e40098119049a51a410f92c1004e10444798490893b16f42e68757049a1bcc2ca804f0f1e1246a10807d80fa31421d8c057059a5ab490a845d05ea07cc0028c3f059e0f4c64583b10fbe3c4c3518a5915810ec6ad295a7076233bc6d48d4308d709545bb43b180fe0d7e7bf83ef1f150bd602b800500ce399c2dd83d900ae399c00280671cde08c4024947707fe0f6c05692c10bb24b140878117059e040ca628e1515a62e2c26683b9112620141af86a30f6e1efc01882f5041213ec0ca87c1141e17221afc2310f4e1eb43ed82f5041213ec0ca87c1141e0e0a17ac23103ee13cc2eb8093051f0c1c18b832317ba06a452d803d019102b673385bd0b7639bc0028067021e045c16696ad28ca0a7422e9215072602b49b683d904120ffcaed84f302162a5411fd4c11bc5015e11e8057059a001461f86930206410c1ed83ff183a3514b569215047e1b34648828f217e42ec7dd87690c52393c2874057859a001402b8238856f0e0c1c3820385de0d9a02bcc1d000a015c35187db059a30fc08196ad04060ffc147d21508ba35143668c911f7642fc85d803d2d9a1694444888d1002026c72092450192105c0d48a6e847f5a1c7fc405780ae08f61668005047330fc83f405787b6015c101c005059a4db42e294b880af11ac1f78e3c800b0b3400286a30d12080c089823900ae479c7d0827921c20a3c12440578406044c11c8e83000a1a8c16695ed0d0e0b3c3498057049208f411f87b706bd08fe0818f99047e4ebc44f8fa2847b57b489e40578406044c11c8e83000a1a8c1668115021a1a2434382cf0d26040c2028d45044e0adc02b823d04f217f486b8e6b1e1a1fbc444888b112a1faca2a862109ba143438f853521dd08f6af6823d0f7e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fbc39b8201276604ac5f385191b451fbe113800100421f7c166948f27c2357434f8937022e043c60487bb0e1e1efc4248f2d0656011c0e081528f7f02ec5224227800219a401086630f261f7c1138a668b972fa467f82a307ba3ac22e4cc6112f510ce008841b019d008601084330b9617223a2c5630ad2319a204c50108122eea32ccc9f0705172e000866b0cca19b41ca82cf0b961c5435a86591b3a25bc1ab92bd07060dfc38bc319129d172e11982370b960cfc1c180dd2cd9196615586b50cb2367235ac93d2cd9197e38d817124f657bc155865999b60be41bf4603a506004420d89ee8b930b3c219802100020b3411382f5040752ac1ca907f2506004400d806d08364f8449883870706314c10145ab932e1bca219c02108661014910907e8a1f298c2984433859e0084219823d00021a84166866d0d26040c1138e1d20fe380461f82690f5e0d6c008801b00da595c2d585c901ba143c51d45c980363d5c8b389310eca0e0a2d5c42908a214dc0954433800210cca5580210b370b34135907e8a1f0d741c1443380021e0c3ed8021059a380220dd4371ead0fae820836584ee3d2a100cc0f2c9d031e72d8cee8043043c08b80010d421a7c16782cd018e08cc0329445187e34d413485bb0b8a182c35582f51baa00840b6808508020d9405791270411066e89d8ff90546431a0bfc5df02fe0ee20b6d48f1812287c50e87bd129e48cc1c14021859a031c69a85bb0002511435086ab1baa08cc0328269187e043c08981170d3e0b3c0128365010a008429982cd059e031ca228117021e00043508d350d56019413482330d3e044c2dd8dd5004a0d9461f808508520d6c34981031776066c095d137230a227c8be40c7821e044c08b80010d421a7c16782cd025619b4332866b07d611440638395003e1c541a2896f02da395c100808506ca106c95e8357068108061a2816903ee0e54a478953070e0e0c1778340818f007c089800102560fac16782cd2d5a0f4c22886a10d3e040c1008433010a0ffc06384a795ce4112063c3db0cd6199433683cd12da1c4c4428929116220640498383035238744d080c688670fac16696ad022614dc2d54201825600041f58451059a5ab4089869f059e08040418085080210cc0168531187212444b64433800204ac1f582cf0226114416696ad0402100429883eb015e008c0498001059e044c0958451059a5ab46d883d30cda1a8434f81030922143c4b6838306fe1c4c0d4878f064e387440c89c5018f23847dd90c52426031a100c66d0d421a7ca479167040214d4248850f12da3b241c14201a91e080460a88e121850fae00f812b0226000416682cf0d3e1a8408b810f004a19b42148693020617241ed8083010a00b41f584a707fe10cc2eb8530894f0b3c2e48083010a0004095866d059a1a7c35081170226043c012802d07d64f8433586650802129c573859a894f05ac25387bb0411172629b8001059a0b3c34f86a1022e044c087812b004a4f842d5cbf30b3744dc9de90c28a7b0fb4939450f8cd61a8434f849112da1c4c45842018cd619b41008011092225b438988b109ee2214514837e89231c5c30742018bae1cd4aa5871312d90096000866b0cca19b4009801b004600940bc94631a220d6c6bf850b0e2a2ab4554871712d904e638b8afc825704e40428083021e045c00082cf02560e5400f82f506ca0804057820902e214c4248435f872a1524285833b06ce52941af4491800252ac04183d908010d961ca82f5005a19c41f58208840304ac09c80850106043c089811700021a8434f82cf059a01d4011802505ea52ac0bc86391a22532c1ad8d7f1fc60d942df815d07b21004adb93b304010c8688190bb04ea45d2100c501040238244c4884d0641080628085610b3a0dbc93a8abf1b0904ae00082012986044c08b81390106056c000812b040218dc33c85ef1d9e17641e983db0d2612441ff810b099a08fcb5f96bd0e52010ca12888b0fd6188411d85aa8923080408981170272020c0ad82cf000204ac31b86790bde17641e9810f0d421a7c200849129d9127621f84431fed1246057849d1552124224ec09307b6040c70e8921093a13a42a48765070606a47049213018e132e4618fba893b2a744904201822e04e4041815b000204aca5593b5059e021408781130d421a7c0818179005a0fac10083d902d6124670e820887d706540ce838284034ecca5593b507b61a4c21982010bae04bc09383eb1baa17bc767832b1a390fae54f850b06fe1c7435a832a82f302cc0ca81a10705056e166835b02f104ae1678139010a020c0878113022e0004081878302f20f4c3cb849107fe04aca6194ed015e008c012815b093a05cc1f58209087e3ba224ec3cd094624ba1f5c1731bd23b92095c3d30f061e5c3c993b3044e1274059802d025625441f5812f026e3b941d9823e893b1a8434f81fb11821814497871307b112461e9879707b61a8434f869307c6530c9d98227005a04ac4a883eb025e04cc219c209123a3b5c4548eda87d7221c1be819d270d04ae096812902563b7c7748e811db610cc76043e38f2e19a4011802507c653b4057815b07d625443a2837d28da221a1f5ce5d06f64e7a1f1c025004602cc0fd819503420df44dd8411110d0f4e8978fed054642ea142c81914ed05e600086a10d3e) (q (ReplayFast.packedGroup 6 0x1a1c34489652b1d10fe377843e92c72394a6d870d2859252ea1984ad1a1924f6129826b0d570b5c355489797d2110c44b493b80620bd43514929838a28ea48eccb3176632549f98caa922732cc64a8c1f2c5232b2476cbb51982325c9f98cb691931584461459ba4ea2ef44c7859b1911230e93a85328b2b15242ca489b8b96227a3bbc0010dd11c4e0ca878f0b97158493a453399462ec465295a119350fae10a894a87af49d464e8bb12a763292010cbb51972058c01040ad815e00b2010cbb5109a325a000c001015a19b433183eb00424d6ca7a81f30d4217c412592ed009e004c008869f04620e0444d87970f0625bc6668b6f0a6e39f45648c1529863fd490c8da2815b000401094f526b659b416685f104964bb400880ad250609a43058dea815b226c010800125da0044a7a935b2cda0fac0f986a10d3e02b41eb89b50a660004010935b29ea07cc056966d0d3e1a849768011009e0fac2f8824b11360b3c18b833f047a0f5c4da8381134250845ca8c150b96351c6df8beb2ca22dda1ebc9a10b8e0f5c389853709f502b6000802126b617c416682cf07d6092c97694f52cda004c44d8317067e08f4056842907023d5c9f08307009e005434f82310c8e25b4461860f09221ebc5ee81a9043e489c75c8a5b0a6a30542b0877691870084118800126b617c416682cf07d6092c97694f52cda004c44d8317067e08f4056896d0cca07cc350804f0d3e182430286592466459c3f98658815b19e431b93b30159226e010800125da0044a7a935b002617c4125831707020fac7ab82cd27c21a8400a8231241a299c39e8a4904e2188c2e686650c6e27441b395b71cfa12c49d9889b19de0a046ad4407a432401a1f5c021000253d4205935b03e61a842f8869f04620fac3318783110a230c4b743eb804200042f8824b29ea4d6cb3682cd080a30fc18b833f25da004c1c081f327c21a841678307009e00bc00a8647020623b4214866507d6171c2fb83cd0c0a19643a38765143e0d241b7916709621584a1088c9080a30fc205850107b61a4c5d19275080d23268ba913b235241848b09189074e5b0c31888c8880f55242ef83c102fe222c453848b1156366c6a08c4119da36641c680f52c410fae167802100024bb400894f526b659b400985f104960b342028c3f062e0cfc11886a1070223b4332842908160f6c0f993e1060e013c34f810305562684a1083d909d622c41c181a914b60fac8ba913b0132238a1f5d54911c60fac005840691db008400094f5080a102c9ad81f30d424bb400885f12956357433c89c72d9e29ea2b7c5630add23a60fb80b30ce1238e01e9319124503b6076853091c312b41d948c396de14c2442c6690cc61a844a18a670efa25ba41ac5ef0de51fd631c94b88ee717fc0bf45ab87fe0eda24dc5ef0b550ed601194c282571c444e38c3080430b3c01040258b02311a010c025093600843ef8001025619ac3328a67147a250c1da8885004a0b34336852f106a0e1c1c1831b2b320e4c686896f0b321c261ae870920fd0ed600f8001004204ac33686650fea009447288850fbe0b34335894314ce1b2441a838707060c6c1c98d0d12de1d1c47083b48e8b49d49ae8d250e890ed62cc8ba30a021dcc46183b491c31ad4b8148c3987a22ce7c491a104f243123b9c39b10fa23f493a87458c8e1f5c3b987451c1e15ec63548358fbe0004335866514ce250c33680dd03e61a7c4b78835132e0c9c1b7865891571f249af470984d231bc00d811521f2116a1dacba31a7a30ec6c78d8717c2365c6758d9102c21c240c783b4913f03740b6cf570f1d0096000812b0cd6199433680210fbe221401291ff14ce05b443448878bbe2a6c3104869870e0dfc0cc92d51e6505b601087df000204ac3358665004a47fc4a18a67147a19b453583270dce1a2408b81131c3a138c32c816d0fe6116a012c0210256000433586650cda1f7c43480210256221401280010cca0f6c3ef866b08521c7c3498113003e299c53583270bee066c1e985df0c4205fc4768fc31549221616680010cd6199411a946306b6250c4b7402580420004095866d0cca19ac3ef802510d30dfc1c98835803e20064ea8a66804b04ac010800108ae114433287f507fe021404187df059a19ac34f8117021e007c012894314d60bc413483b68feb007c51e47f386de48cc2cc47ef9816159c60845cb97d635c46a3859b82c22132095c001025600843ef82cd0b36172c3f7873d14921c4470047ef816a17bc39b8dd5112e25ba2e5c0210fbe0b342cd80010d3e4b5c49b8e008b37044c095422786023cb2095c0210b9607bc113821f070e0e0cb81812b000252ac2cd45cb8256000411394ab059a07cc301907e847308e4202443f9baa138a216cf5703e6333a0adc445085a10fc800412b82560214041810f022e000434f8227295600843ef88e50762056c2f78dd507b2100470e84e282b700844728001044e35743ef873d14921eec388815b078e0cac79643c7909229f21d8cd5d29564ed41d885ef2c320c9c1e38863299605e4a2c81c10fea254a1d8c73d0f761c4455e82018252054a095c00100421f7c09587af1baa17bc39e412b800200843ef948f0d3e24dc095896f00022fa416b82cd27c2089c44b83b10b96110c063412b80020084166948f27c25bc4a6186930206) (ReplayFast.packedGroup 6 0x37408c4021807a169a00cc31b18423a12000c01902560b3c1668021000207b4124922d04964e64341966d1eae00542df85f12582015423183450602089c1b3859306f907b61668e1d20fe30fc0f684092d021d120f6c2cf059a09a4303806d0b9e0e1c1bf8199126100060108001059e006409582cd03da092412586832cda17c402a8a55068a10fa0f6c02100020b3c095801f059a387483f8c3f03da080c3ed82f50d461a2430181150761080e16682cf025600840f6907f1c3a0e1c1bf8203043e066478986030b8a0f1c7188929066e0d9a1e3c21f00020b3c08c96c71d2e1bc447643b1880a0ec20f6d07f04d209ac20d801b003a17142e381ed043e0a74180835f8cfe0e1a010c01902560b3408992c500420f1c1eb85cf20720d7a1ebc10f0226045c0958001059e0e1c1bf87f102e205a43bb88c9273e28d21e3c02102564b140898019059a510c1e3835f8cda173c26584290002040c22e846306421e542c6803d06be3afc3968892878f04ac9628001059e006416694430226132c010842902060e1c0d480cd100a224c1e384cb1a8a118c19096cd07da23221e3c103000210a408992c5059e0b34a2184cb070e06a406688051126387434f86a119ae0c841afd6c32d9a0f6c29b853c804304ac962811300ea00041678019003e0b341af87db078e0bd435193c1207205c426587770042111c46543c7a88610fc2658447088a38243cb88ca86bf04ac9628e1d021e044c08b807500020b3c00c82cd070e0dfc0cc87f101760f1c0b887770042295434f8a4106bd0f1e9629443087e0d7e26584430641068e3249110803304ac0d182cf059a000400c835f20fe094c61f8e7d192a31c45d98ca9042a1d24427839a86bf006409581a31c3a1f7c1678113291e30241af87110e7a0f8c1e386a308ba0f5c23143e38fbe1c443a185010e7a000400f82cf059a0f8c35186892c6a10ca1f1c2f51aba271c2f794ab05550d7e0898117034638743ef82cf059a00041af83c700aa1a8c22e84630e7a0f5e34384270f2a163c1c343c78fbe007c16782cd0fea2214335866510d2299a1afc1a31c3a1f7c00f835f0d46410c1d8ca551b62329a1afc7f5110a35741c3837f044e06643b18a490806254a00cc12b03460b3400c823883471f7c1c0824b2b1e4afa00cc083034604ac9628e1d010a043c089811711ca1f7c000801f059e0b341d88711136e1cf49cf802d06be0f1c34386890d3e006423183870ac21c4c3dc83d71762050c64d435f80ea007c010835f14aa34d469694aa8763020c0d1812b258a3874042810f0226045c4728001003e0b3c166944309960ec41e386870d121a7cac7845d00325ab4248837f2cd61efa1e3c7df0d46173c332866b10010ec603a88e50fbe008452a93b3088611144428d5d29560ec4b0c90bb0f720f1c81341a391ca00044ab412b83460b3c00083e30b3604ac28d853722e214f448e459b803e1f6c49d41a383460f8c1668405187e41fc18b833f068259b49ad805488d700ec4d241a3859a0f8c0d194f51cce0c5c02a8c7a83470214041810f022e0f8c095801f08d60ffc0d1435f872a00842658a5527661114221869f0d420bd46ae96ad015e53b48b994ab2c320d7c10441a3872a14c493d871b02e2504c178820903465952235c2cd216610043bb8c3f20890f8e09583e30b360b3c1668001047a32546388cb1190a11ac5d9441ba0fe38741348c6f0022106a2cdc6590eea04ac16683e3080a30fc384850100020b3c83f83810646166c27285332842226c3f9cc2519a9196609582cd07c6101461f8709059e000483f8381064610fc2cd84e5284211c4661459b825614c438443e382561c2429b82cf0002007c1f187750e1204ac0878113022e14042cd94f51192118a2cdc083010a124403a85011c3a082429885d709d214cc93a859b0ac2282a248c1951b550f8e384812b059e0214041810f0226045c000801f059a196434f86a129ea0ffca2185010a6212443f98371125e3f8c61c83e300591fce476853324ea11142654745a186466c13c8f868e1304ac00082cf0e12102c28d823d1f0e466c64a8cb1190a2ecc13b8b768e130b34a2180011782042c73390448cb3295421fcc73192e32fc643846b176910ce03a81131a6a4854645802083e7011cab2412b8002007c3ef897b0d461d1432382cf03e60e5449b8711138e04ac52492d70d6e52ac36483270a0219641b792331746505c18a9275194907ce00f87df12f61a8c3a282cf059a10cc44b89450e1e48341c083270dce10fc332896303e60e0c1c987f324661c244b749638226523c4b183830fe648cc8b3496386de196470e850a928b007c3ef897b0d461d14219852f112d10fe70e843e912f1f7c000801f12f61a8c51e86652b451d164a2870d03c110ce4b1850111ca1f7c000801f12f61a8c32382cf059a10cc332866b1286299c53586c9064e1b9c4bf81f307062e8c1c9923312de1d1c3a28ca5193630f418a41f386de037432c81f30a1510ce00f88ed295609ac2198383072610fc39e889720fe4bb420280112d9d225e6ae81170226043c041808529ea0ec44c44433843e225c219899d870241fa219c73d080a1eec21996ce912f087c6ae8113021e020c04294f5076225444c486ef0e6e225c53249898e7a0cac3dd83c692ff510c1ff860e92f7))) (q (ReplayFast.packedGroup 6 0xdc0208f4a87fb0ff42058a7c84e744ec1398f7297b33fe479f82771f9d2f5e0ea89cf85a62cfa4aacbf10ca62fd21fec17707fa2b44192874085870e8c1d0835b1d26583c161850b067a2a421fec1770a46143428c83fd2156305a1fed07f139e25541fe8e97054a2f5c96d43fd8e821bb47d383fd081636e25ebc521181649225a9c12f06092cfe0258dad02a6043408a812895a3102c5f943fd8e8241fcb3c83fc939f0c9c3a0495988f63322433c2cb187d218e5688ffc82ef102c0bb473f814a1bfe15e962a89bf2ebc03d8b2089af1c3c4ab43fda442547c88643f590ce0cd20bbc3fd029e2fdc0bb83fc85bb000459f417787ea1d0426f8561273641fc43184d702ee1b244e782dd17e21f843ec8bdb17ea087469b8d2525e513de92f922109ee13e4305951e89bf301c9cd84df029e1d120bbd4db0e1e1bfc96b96db0fbe24dc000895920fe303c11d82530e7e3d6416e821d073601ec0bb887f2aea2d4a26fcc0727361d146088c1509af08ec5f742dd978e135c96b96db0e86265c49b8a670d561c3c5eb826b244200745f682b9217a591c26f90b521820b742588d0d17b13056603939b0b4a4312608c3f52cc90b4e1c882d2981f1f7c83f92d728e20b2c49e4c0ba0fe4b5c3f09471059224f2603c74117ef2fcc1fec10b04961d121facbf707fa0fd48ba4bf79f160fcc7bf4be38fc22f8a5f7cbc70a32342a5f3c0fb2b712f8e3ef82d897c304bc1814bdf8e5a02ea169c39705a30b4c16843b78e220eda5c8c1712826082425785518a8e154422d43b7926a0eda1fcc46308ba152450f43ed87f20fb480490d50552474a51aca351955282e2e68a0a945318045144b6f808a35a44f949819302376a5b2c48308e22d9259ac85713cd1dc644b8b3508f62fdc3b88dd2966b2c0c3b88b8095e333d459a48338c4220cc5b7436795e211e42448b9085ef011c0e781c3139902b61b382f701591abe38780310fb21abc2854bdd8a563c025decd89109a545a5ddc4711bf12e9e00f85d6972b14ac88641838fa2060a5c9c5c5171f4bd42c445a3800219da1dbc3b70b452e2e0a28143174d2dde168936b05b10b4e00082d290632c0c2868b80807f00fc5b78d05106220dc42b88030196400c9e38fea96df00fc1224b4b8f0e1df452d4b4388f6326257fcaff08f62f7a0e9c1d303920822594c475198d2c160cf855e94cb2994244958295fb07440e282088a771edc29d4af5860657e44d94af1973e11ec7024ae380824d1a55fc471198d278e097802c8b9f175c27d83ff09fd04be09785ce8fef13cc27484008f5b497c1ff94128cff11b43fb44d78f761eb43a1441b8836278c26b867e957b1e242dc4aad9962186c6574553a0c2431c18491608a2b17bc4e3877d0ce50ede13283b6883f18ec20f44098a2a504a17fc553081104ceb2386bb00a304cc097805105fd27e687f89f8953f1f6439e4a9d97d6342c09f8c468c7f2f7c23c8be28c7718ec31f4a9bad46109a53ed4cd2c1611d46034a7b8a8612aa51bc62b146d29e69458b8308f6375a53bc47d291529ce68984791a3129be5a5848908f22d0a3dcc7b9282529b62388d2294d7347c23c8d2a94cf24dc5d44a65961211e45824a5f872a1c444e3403f808600fa52ec7d914cd296e1ca8c5c94b30ec429842f18e220bc24fbc5c50b7a17344fb4a4d8a62291e93d96af282529062bd8579189900fe01d803f1f6128d62428cd087970f2c65e4a29959a118a50ed6ad08b9284e22e8ae308c512ee25d91fa941f07847d34a0b8b7e19ca504d61908b5280e62f847b163527e66d4861b1b4d153e2a7854508b5274662a8479189d270e62a8d8129d637c24dad2bd0d5526966f1861b1bc1256e6be8de317f237743e8895a93130994155497f802a4be24b9c031150525b6b6b8ce292c732f430d8cbe92a72cb423d8cc286670fc419947ab80361eaa194c66f0651161e2ed926689b7161c26d4243842e090a282c2150a091926324952e92930f7473442cf8f4e0b3a4a2c00114f1210e0208842881f1f44207493f81ee252249dc211256d24c63e78972925f010ca12491d803e25b227ac06f09e923b618b83530b7e16f4b1e829e8d57094c35548c98c16142a02cc85d00b110de2ed84369173000416845058a0a4872010c5df004116462c8909285e357bc178451d8a3a0ada45bd2751325226e23d8bf6912f2bd45b14869965211ec65a484fa2e210ac8c248018d96183a3fad6bf22e91ee693d82652b991ddea1c81008eeb10a452f4763888210ac8c547499ba211ec5bf43bb808252141dd44b98e92415425c916e8e9312d4267905a8e5b3a2c22e471390920caa384c18d27a11bc63e787c91b3d0f8e6ce8233067d056e0ad83e28cff12fc5c991c88cb3171400d92828c930ffc8a24603ad7a42ea28ac6c52ac64a9224ed5ef127d111624e8515088a3fb22e7c1330411169e8b8917d1fea467445b91848b371f7c39e451b9efe11347c64515893a45ca21fc5d709f510ce21e8a12883744945c7932113c5101e9fe840688131f044e14407917215e42bd8c5887c7101c90c8d5887af1c3cb7243c78cd21f6c497867b27050ec65b7850a85eb09ac70f8268859f08cc3d787150b710b364f79282844f034c06c802c84070e1c4fc837e829f1454b22414d829a053c01641ed8fa21f2c673412b843e) (q (ReplayFast.packedGroup 6 0x1a46348850a96ab3a949088da68c1f1ea43074b1588f22c521dacf6d29d9073e25492ef076a55ea0e1c1cf03860822348c6ab0d2126d605985d684db48841368a5a86c708241b18be08bd720642f585e123a90e964da928282b305641d244bb882210920acc1590976134c5aa44bb82b212ec8e74b6597d601ec5b943a5a3960e948e884b523f904d609a90288f771ebc3db87bb076127f631b89fc80a301441804b55897a470a58bd2210801196e0b8871b05fe504a148c2910cb5285613586ab0eb6094c16b826b04d231bc355801b003a2852586c015004654dc1264adf8ec2157a56acad515be3f6c8064aef88f63112574c66d16ed2b766a6847b16a92b2e56e8ec905552b1e1c183191a19278605489e090a30054a01418190a2215440b81eb030206248764ac189ce2712544d22f2541287650e8c1c80fb14bc56084fe800b01f483f937b000a41fc3ef956894b34bbca104a458efe138a442c2d31109267600f86870d122bb24bdc7df003e1b9437586cb0d4501f6169807c91d325ec351407d91d200143ef8001003e25ec4ce8a450e7a1c2c386891d0e822214168907f0be201f42028878948b0c9483f499d800a00043ef837506ee23a44ce873d0e161c3448e80e50002167c222907f17b211a45648b17196d249e3e5892693931f2484e808886c30d8460849a7961a11ec61148e9800a22de00f897b2bc11ed610d80888eef18ac3da47719596415456390648a37146c79f450f8a6e01da26bc62b1c490016002853709ad0a4694983bc84e70d0419f871503fe18dc474405783fe23a2002c771000a015c21493b3088a18dc3cb86790be241fa02bc00500ae4dec83f405785a6001420586a10d3e007c02b87830cc619a452c4057800a0b4c202840b0d421a7c83f85f10eee0b4402b807da99619e46ea82c7138e13ac5744057ab921dc41ed80050eee0b445ec907f07025b0cb668893100a222492192ed005e00540098011062e11a42f882d3080a102c34f8c010002199402b81a906de143c163827303f207c404c81dd019214c42b0810509ca36d445b40578cca0abc350869f0002007c112838300ae0d244d38d0d04e643e404c82910c6201f24d3ca97266e2d945224777800a41fc9768013002217c416983750ee20014202840b0d421ddca558679138e13ac1ec477788161a8434f853100af1994202801f079a0ec402b875d1239143e205933725d6116c28781d28ee30014207d35b20fd001600289c914a90ebe70b838680fb462488382771f0500164e483db000a01f41578bd9229a09ccae48f2517da49bcb66407d8eee0b42002c00113921ddc0028a890cc2101402a840b18022ddc16887c30fb60aec83f8bd9070211a428189a7043a0e6c43f891100fa0ebc1bf824b245a0d4c2dd801106820f642728d1d2842103c6a743afa0fe10142058307062e0d043b884dd14c613940e99421075e04145bf47718a0608741cd887f1222269c3b8810515de2e0438295b480fb11a42cf8387159201f2544c40b08c6117456796ad2a46152c15d8a888eef0e841d182cb139200043bb886917f6453413982a717b12fee607907e9163183c45847778d461a1c22e8777015e1cb23bbc405000a000462380cf14c61ddc1044a898a1e08224e4c00100ee27243d487e305a2101483f926904920c8c0268bfb062e16ec54482c6939301dc4e48530988f1a8c20280cf2c912d9614a8a5b0e2a0d841a049c980022ddc16982cb074200042028a63079e27240e28b6520fd2be610d821115f13106a2d9194987b5a448bb4c3ba17a428484b809f217d30962f28e4f25653006280807696cb26c4b12423f847e146428b8c00952b45d47bf82792175225e54a933c8f6b179c3da82448a072d9444b42078a06081a3b1c517016d10be3b1842f22ed3086910826502e20f625fbc01d17ed307e8c487292319187630e8ce2962f307c06280c1162d307e62880bd16fd3056a328369273130463208766981f0b2c607939898171aac1664bb7ad123fe21e8d52f07a12cd6169849a95f714542854ad184c60b42545c3a306b6142a3a2c3cf00e50a5e7328f3e82ef5b44016414f852e0b1a03bc07702ee1d040a783250e8901de0a784d700ee102c7c3919b22e20fdc556414f80ee102c0a74995a18e34148ba44d789ae000403b840b15f63e1a26bc07715a2135ca6d4959976e2efa377c95916610bfe17f820887fb4eb4650407787fa59940bb83fd0dde2a2c6088077181619640818ff522e244dc4ca809905461e4c3cb90c3233e4664191844b09a641740d888e2932b19dc2148f87233645c43a28f0d064a0c8c18b89951112467c82e915d065a2cd21e8cc8b07a23b44304834495170ff40bb8c0b15152c061a084f5067d2a2e54586591c291bbe000807787fa05dc3778c0b1822196470a92ed005e013cb32840b1f0e466c7fa917120ba44dc2ef84432d9208b404c810511262c044028077019204f42ea4c1187fa2a2a607c2cb06d25192605c6ef07fa042c93446ef87fa1d1232cc2b905a20da414d865905310ff656881770e820c941fe87df003e05dc3a086e70dde1b2ca6d871120fe488435194db0e1a1b9c000891d080221e2603c2b9260d2fde00d81a713dd26567d3899525d92fbe00895c681030b4416c80fb058d00de01b808097db177c2f291a697b7) (ReplayFast.packedGroup 6 0x43c00085c70b9a16fc69a826f14860b2415c89b705f612445058e670cbe05e43d98c1d0ebe0dfc37385870d8e29ec2318a228a2b43247dd90bd217e1a6472643eb9af60ae408b83071aee020c7bd9445021e02141f58a671afa1f642e38c4904dd0fae00080850106043c08b8113060e35dc6bd82b9258a511411987af0f4a292496b877f0a2a274c28089bf070e0dfc60e895106ae15845598553193a256484d869907d632826bec23314ce1f642488f2d0f6601426bdc30705a235de0418f7b288a094c16487e11a6a09c43d188a10b76291437d47d3948a53e20f4c7d303d1346e9558d1a9adf0dd44d341e98d02194c0f44c51841657d2179c2f312423142621c9212ca918fe000863e93d30c6ca9043b78e222a7cb7286e50dd60ffc1db48c7a9f25484ae545ab8f6216ac96b48ab95522782435c6a71cc51e8e96b96db14cd1d5622b84038f22100c6ae94ab0c661d44a4a45738572231c32c8c070ae657b4b528bcd27391d462f784e30c6a1d522b8c581115514ee02b853b06890e2e26c89e882931a9c08f925911f6310c0a486df0f8a15c2171c38b045e0b8ca00870711ba21ac3a887a29adb088c1684d5b80ca185a6acc711153d354e15782d08b47115c3cb85a293d7043c4f54d519fe20fbc34c96df2d99353e6458c3f2cb53536280968315cd351e81a90bb09864302612c4411849350e57385310215350645f8d1103b934fe27482089a7b29243cc4d2d87a2504a692c7df0e15348e1b481a69a3f0a8c89d4aeb83f20664575449b8f22126a4cfc69907de0a421d6c3ad133d13860b184e09a3b24dc6e14c298002023a121c16104851c2e39e86a30e161c3448e49a7a84630a400089a69a3349d46ba4b3f8c6e5bf20ebc1d7167d345e1fc80e908b9342e85d8d079c4e3fb267fc001144533d611f810a98cb4f4c6324cf1983a508484d4cef983a2f02615d1731a0a43122c4ce750b1239b21d4c22f075125b6000896d18562562146c19721420a347dd4ba1983a2e84a10904d20c63ebc9669054944f289cb1d44b5a43645cc8c884b5233133b6047807699d71b4498a958499cf0c3499f4ce1857219649cc4cdf89da05ca66dccaf09122c9a080c061020132069108c6f03ee44321b0c2bd06c130ae29291168d8f1e9c3634bafaa8a36ba14ec64105392e869f68ba0918731e463a8c8127e62eba3f9c8c30a6630ac3f943b18f1a1e0c33383b0999f11d46ff4c9da4ea32723cfc79f2bbd33366ba8c4b1b9258a46e64cc99c065b546c4417380de05ca32ac6552a1d037e06f8d0c998f38646f986531bdd28be298964b0a6d2566000895889d313a456c436192120d84285471d945e0f6235ec4f10c121af438e4cc386f20b42074c0e90a152386470832a99831664508859e897312e48c74aeb95d60b1a460c7412dca1bea212c0af084a230220bc09b082d32a6a03927a985715ec2bc8c2a994744e486282a52345327e6c384791b2532663c68c90992b45cc259905e9923094c16b89c70d2132262f88674884b155421246918f1a1e0c54182c10d2110ce8638ff9234e10cc8c44c8795b257e466246f98b761be2204c40924f514f63dd84fe851314f41444c7ba40e2ab655691d50bc6474a556c5db0bba475a30fc00108f91876556861f0c392cce9bc9639058d0d662f4953280e701cc24841a186fa0d640ce81a106aa379c8184a738f5e1e9428a4a6d94e612045364b0785a6337a55fc11901f60b42511d5a909022afa10dc21d0435276630483d882731a2409c43e187c22cca4a6c45b12f1086610a8219160d086e10d894c87270e4c511455993b2156263bc2d31a2d31ae16983b098cf0b4c4bf89ba8213086408444b18a9e12c238cc719137112fe25f916e989b0d9c368872a9863271c348457f8b0215fc5c348c98e223162307c7a70c1d181e1358607257a23225c4c3370411055e23884831711049e0ab944f024d166e4a1859a95575b342218c4c94d3101461f800492070e546334587920630c223ec47d14d1111e000867488670aa4219414f888e161a07ec0fd029d28860578a20878b08d455543a987520f120bcc01b02f101660208058850b1b241424c6987b633c2527c233149d097e186825e95332a6414e4435874e10d2633c7db1bb130c63888c3084af15d412b4597846e165a4b5c58d12d50fa61d483e8963311246a8456f8ade5392572d191230e46948b983311fed1cae395848915c92c56ac693c8936b07dc0ff89b49407280c2448b151405158e634857b0ac62c62632c6ff0a15049e09384fe98c3484c8bc4c5da4f614c262cc05706850f2e1e5848309022cba62ac01327c13146b2a84a9095e565c15f87c095f3085c57c4bcb817a31da587c0c1161d1d8e3b18b5596aa2f2a3ddc7a70f75313601e8e2a988f10042058067261d307e60f9184988b46948cc8729234130ce09782fc98474a7499882c68fe33a943f84819839a070405d45eb8bd6206486c85dd21a90bfe27484e705fd2456383816112290e4e1c982fc9823067c56f443f8822397421f43fb87f60fbc1f88faa80d701ac0804ac5961e12246194ac3958a15ec5614b558a4a02da3f8cb550902483a150c7f1054129de99884048387070c5f74a6994ee12045344ab589ca4cc253ccab514f102ae05594c287f73e6c1fd91d4981f37345fdc4791b6d)))) (q (q (ReplayFast.packedGroup 6 0x214000810307b653d4169812f005a024c05889e10802132c190803d032a48fc7a48179270a224c22d8e0903522014a6489790cee06c410080cb0bde13a43b4906520b2416c11d8330832b431c85e9097217e177c25b417989960c8431c8001020648fc9c281a9040256747368797059228ca0b4c2d10fca0d82093ce6d2225015e0148083010a0f6c02b812729ea0c84087811729ea044c0818e1d025e08dc01684cb012600041d3803d026630ec86390a1217a425c05785df045a17f402f96cd0baa22244498891112a20ec40287f9019613743df832d04c20abc14182d1105a1a9424c9587218224e433b4133807a3d24449880511b6032a093c1130052015ca7a84cb00ae00a4a7a81270886440c13a90ba824f044c3fa4057822629541478056815b1a640d14057810a020c0878117022600a40568307046e0004169812f005a05a402b8051026622bc3df86bf024e33c202bc117021e0b4c0428113005202b41838083046e04bc01681690412057460e80750002322c02b8bb5197a275c4ed8cb9032a14040bc884d1a8a54841818c8f192e1a9416489df18e632fc340861b0f9a48f4382913b221e469c48794410c56096444e4195800232f44ab929b2335015e0ca80ad0802021411b8083021e045c169812f005a044c014830702d208240ae8c1d00ea14040d082f900ae07b600082c907462bd20d0c3070226118c9aa8029191608dc08780850106045c169812f005a2844a7d8169016610745f082ab06920d5c307871905a2561c1b586fb1741065608b810f05a602140898029015a0c1c0418237025e00b40b4820902ba307403a85bf17c217d4200850102f2284423187950b320dac02b417986920b4c1838c1d02062ed4265884d192e0dac4d3858b027e07d48268a3720c505a611b962d015e533c2df853a815b040c0898029183a021411b8083021e045c70e812f005a024c0b48e8f015905a68d38ffb08d64322056c0ad1ff2262c86340ad899607d423580cb2142201447c814e80af00044ac884d07f900fe89c8c2b218a0a8c7fb4029815a044c04181171ef65114119810f010a000401492c5137e00fc0b4817905920e8c69a86ab0b8e182c37c82b706b62b640ca805706c631620cac35b183a1ba40ca89a703421e141c2942106922e8463c41a18a6246647fa81b120b90656119837906d625442a483a482f302140878117288a26fc08980831ef608cc00082d10a4209940bc81f7066e0cf41af89510f0a0dfc6a1875e82f308240ca81a082d300a4a228233022e043c041808504d20b240b48209032a28041be4169980e00a4962811300025114041826904de0adc60e8117021e171c01f8ad9015a1be41648085137e01d40ae86e902d100fe042810f022e511401489bf258a02b40898083000200fc93d8269180e09bc91082c90b8e182c37c82b7183a05e43e094450466045c0418085005a12bc3fb892082f301d427f84f702ba14040b4d42103d900fea228233022e043c0418085025e00b401f826f0b8e014201fc11702e2310c3d64029815a51141198117021e020c042817905a200a41b8837b040200fc0b4828d025e00b4178817105e61eb2178c26f0b8e2d4a146c32b24f61dfc55e4169862e49ec993403f810a020c056817905a20abc32c83db007e350c126403f822614c40818ae71fea430c89b9171054616b2014c085010602b40bc82d1055e19641838113022e5114119810f0002040c1ed8491041200a4737831b064e392416f826f065a19c40b88169012652bc60e8a551a8a00fc85d8d47051900a608b810f288a021404180ad02f208cc24882090cb2044c03a802929ea093418b8469264e29542dd85bf24f6015c0b48ad914b2256c2318649149a50b20f6cbb9109a326a014c117021e51140428083015a05e4119849104120b4432c830702263dec0f6826f0f6619c40b8832b012608040d4810315ce14c47fa919b218644dc2f0802883db045c0879445010a020c056817904661244104815d0cb2044c03a80011f4e30742998bc103da33f44ac4179a88a08cc08b810f05920e8c1bb836906ea510c69a83a5040216ec16f819f049a2e2419540ad8226020c08b8f7b288a08cc08780850002040c1ed83eb015a510c69a8c3f065a1c444db85bb17ba00b4049824d05a22a2c15b87e11aee277c60e8375190e0ddc18d8327134e330452a8d45007e2832056c2fb07d602140418113022e5114119810f0002040c1ed82c9057205e4a3494f5245a0c5c23493270e8229245e882f114aa49ec74288c9136e13a4056809314b20e0c0d4844f11c62b4c84d41798572045c08982c907d602140418f7b288a08cc087800102f2182c13282b7183a0edc24888c30412197c3a0852b138228ac195465f82f218342008117021e511408982c9010a020c1198f7b02f2182c1db849104120ae400082b7183a099429584e315520fe451143b783c25b943e98a9e856f182c2e286911f4d05e615c811702260b2417d83eb010a020c38f8f7b288a08cc087800102060f6c137832d136e0edc0168491012605e410487b302e22b6432f85d90b7a1b1c33b8e6d085228442288a49056e06a437383d31d9e4e147f4890b1fe51b9e0008c2b131e426a363cc1d2dc2230a32fc001055618dc20e8c1d14450bee04280830226045c7bd94450466) (q (ReplayFast.packedGroup 6 0x18042c68386801f000c1548001010a020c0878117022600a401f82d3001a0f6c5f68a55007a0ef444587eb11120e9c11a800f1cde431c85a90970bfe188438f8093016200b408d80568127431c0898a550002040c1ed845d0a2a2f541ff90c280af008c3e08e510d664302007c003055200040428083021e045c0898029007e0b4c00683db17da295401e83bd1112215c11a80750206003c22e80b125d600b41a4811b02521f04a10805705d65b04359919680af00f41de888f11f622244569165220241448ad8e7b04560eec57189ed062621ac10b80b9092e49fa007c3db007a0ef444587eb007e00a403a8103001e45948b091010bfe1884330872922b2457445483ff22ad003e0008aa317fe00f41de888b0fd6040c00791132352432c2ff84690c42419438f811d0d2e33241648c14801f00f41de888b0fd6224c402888910ae0e9c354890d01260bac17480570692443c975825b001e4622049c00b023a048409180c9041648040be40578d52215c174816100ae09742fd83f504f5015e42b86a905d60ba41d3862111ba3944392862501260b8c12d85d4801b29548bb915522ea440c68385db0bfe42ec9628e6f08d20c1c8bc90550072047402b845d22da026c0064057a0aa04748bc86a9046a02c4975802d06921f04b60916f2842215c127890500431934370400d860e2a9c00686290c9a45b45438df0801b1aa41179461105e217429440038226295401f8029022e043c041808502060f6c01080570006024c04d8097012a00345f683bd1126201406680af01962fb4014803f010a08d4041802d279a044c52a8117021e01d4056876902a24bac8c58d5123110546500837106da08240b3817702ba07ac441839b176231d409f8826815b0214041810f022e00fc11a802d00524f340a881a90052044c52a800107b602b41c382c92d5a117451140ad860e02b44ca415181961f040948235161a4b147378a0106e25084104836902ba059c0bb81510faa1f1c65241778416083c5d84167871a0e24641415183d6220c1cf8c9a815f045c0878113004208d402b8093005a026c06587c102522954081800317da0ef44498805019a4f3404a8097001600040578b0d177e4b146468371041605841c68ce503d60da44418f95194102be5f683bd111a4a4444488ad02a202bc86390c91a8e4304250926c815f040c5f683bd11262014066888d2522222c3f58d051196197414885af015d05468c4910704ea42fa065d4871db502be00085530c425b5caf4400d805200fc04283db0106043c08b8113004208d402b8093005a4f3404a8097001a002c8bb910303420c848aa8117021e2fa43e0916f0d6645d42ff85db1da600045868bbf258a39bc646834906e20dbc183917902c20cbc4d58ce5134e189c312876d04164c3202bca550002040c0bf917722ea440c0d085db0bfe015c06587ff100a1fac47c8621246a49b432e871f22da188c3b48cff12da02c4b56860105921fca02bcbe9046a295401c9055025205dc65e402194aa040c010817f22ee44bc8ba814f02a223dc40180cb007211a482a40218002040c00180930136025c04a80991d5644ec87d8ea9226644bc89e85df0bfe0ef40108699133e222c31186270c4a007c3f582111d1200b43108209279a1f3c0ae85d71aae4c3201fc0290226045c0878083010a040c1ed823700ae0ffc01f80af040202cc0b38093005a04bc72a80991d55059e52a8167034205fc7fc86991ff506868bb869922e9059e52a81511c6a05a40bf9177225e45d48819171155a45e40a785ff0e52059a0bfcbed276d05a67fc8fcf1fea3fb44318ffd0bfe13340bf415194aa351426580e9a76e0c82059c28f183902be02b803f07fe00a4041808501d208dc087811705a604bc016811308ba295403a8001015e0f640ae81f70b8a171c059835305362f84164831b0e8237a45de40e9810a08dc041810f022e0b4c02b803f0226117452a83ff0052322c05789b50fee0d4c1698113022e043c000810316a630cc2df86bb060e399c3a08897134a10ca057c237041228040578c8b13b20d12057cb5328da171c35f84fb07b100fe01f805707fe00a4041808505a608dc0878117025e00b40898001015e03a44f08e75144a1d0416482bd09ea2a0c33b837f02d21c5c1c140e9821e044c11b8117025e00b40578001016608b40748fa71416212464583d881d3561c3cb894c815f08dc5008353016500fe0bc94f500ae0ffc11b80290226045c0878083010a000408183db0c6e080470e812f005a024c05782090342284422884f51cda1d040f6835701d2020433e964919161fdc25a803f00620dcc0a8909b14d60f4c11d84cb141a238a01fc6470002282c339805102160c1c1b78be5182e00fc30c8ac281d30004164836d07463e9c07441ed800239b4097822d03da25cc18c8a0b0ce6562c6a6810a845b04bc00080812c92322c5a982fd0b7e25120d0c17900ae0ffc31b8001167e19d43a08cf482f3044c00084292ae6111202bc113022e043c041808500ae08049d980570052020c04283db02f2043c08b811302060a3c0d04201846e521c05889e2834308dc70e84cb025e00b404980b11196068428a90c6834300ec15480cb0ffa201444a88f90342443c8bf8e432311068613a85b5220d05e602b82370052044c08b810f0106) (ReplayFast.packedGroup 6 0xb4c0a881f702de05acaaa948f23fe1ef408783f9026e0b243f0847d143a31a43a74137800211f422e846302d605743878a7d29ee085409b87410e865aa43e184b9073e21fc40b89ad146a0fb40c2413782ba1404426410f832a0b4c0a8815d021e04dc02f870f0006000453e807502fa53dc16882150342140483741a1800647fc000874107ae17bc7d38a0b05560f145c7417d80021f84690873c82a3044c02f81950002000c23e89eb0e1e000c0008c09291e47fc0a884ff0c7a0f5475b85c50e5a3e9c3ec8afb153d05462a884af2dba2a6c2e385cd0b7e563c528845c826f065402f870f0002000c23e839502e20d0c64583d11a5a1b1409b80650c2e045c0878b9080bf0654001805f07a23c04001853680bf000c00093f1032a11f42148a7d020601d4089948f03da0b240d0944300be149c6d88a7502a2019c1ea808d0b8a011ca5c8a7100520a240be8321100a1394b7b889313e9017e23e874f099628749f0805f03f6186c6a4825519e507ee68f90c683db00049f88a7d29ee1f3c10a839f10fe205c513816117e606120d1c3751a4505fe0bf8c0e832b000c00081a329ee01d453e8215032a07b42b24195832a2eba0d1c1130002000c16494e908fa0684a4781ed0a5e068a0f6ca7d040e14440ca41a3a3363fd4861917d07ca1d3c36682a327c244da0d0c2230722000c73394f52aaa523c2de8bde832b1214667417f88ea1214702417d87de0c820bcc2a5227d05de02281132b5d05cea409257005105a6089808e82cf0114aca4151a1760fbc8634133ad6a43c2093c4872cb9049693d85971915048e35c84e882433f2c599411b8cd6200448e40e98f623b8475f40cd8fc60b2c1d240cba6620d02064ce67000902e62dd9282815f1f7c13840ad815a31848d240ad815a46442609172815b484c25e916e813f0b64168868b058d025e16982f6812700f471640858082052c96183c0810700044aa8bb280bb21a424184711655016ea8d845c807f07dc0fd8a90801f3e3c1858f78801b17a43704003801a000ca7a8647007e044c08b810f010a000408183db001e3bbc3fa8ff922c2431c8bf91751e9248fc1ff88891126466c42b8805005244ec73a8a9723525b1410486a90616266414287270ed219dc02d8c1f08b6026c2b093852c2a0bac1738e4702360cb48c984f302e5016e31c80b1153259c2014c03b05465242007c00329ea00a408984cb001e000ca7a811300b609d4301405b801e17fc006800329ea00fc08b810f0106021408183db00b63a0485e90b521760ffc1d3803d0bbe0ef48618889111e23ec02e90a101324e140d4809321965aec35484cd28e64b7c81a830713c9024e01f800329ea42d400690bd1d02003c11580290226043c0418085000217bc73685890c4617142e882d111ba09cc1d186b307b2348486089d30d790176a7a8113022e043c0008e75046a42ec2ef90b51d02000486596bb0d521334a3992df0db640d418387690252279433b802d03b24dc202dc275001f003400194f5007e00a4089800102060f6c7e7910f212e440488283ff2216440c02f84430c72049c354830b0e5213344cc400d8052000ca7a800d212e443c2f08e9902263f3c16b83c3022e043c041808502060f6c049800f220e10c404d84650802440c2808f49270a22244458895248a229c46c84130916016c02e869b2c21024e7e7810300bf425c87d82a30132443c2f080e90886440a006c00329ea00a408984cb000653d401f800d22c209d485a400d800653d40148113022e043c041808507b60034169800f07864ecc010805f1e920c8202fc889112a390c13a9188804342ec01e8194801f18e411a80b125d6198401684510f82535a006c05f0456000ca7a864700520214000810307b6003404c800f013e008413a8e7f217e18dc73690cb0bba0c849c285d5105206a409290351cba4302010c00329ea00a408183db218e04cc8ba400f82f2000a006c00329ea233485040038052044c0018ff91f9e09d47dd8e6f02060214041810f022e044c0148a55000600fc7f4800d1fda3fe41ed8ffb0d323f3c13a8fbb04620e9c2ff822f0bbe395400081691ffa0ffc3548fef11523fc40078fdd016219840168a1302522b5484d400f8c564a64717400d9fda3fe41ed8ffb0d323f3c13a8fbb045e4b14737830702d23ff41ff86a91fde00342348fae801b177cb6484d907d2223c326927c8007044c52a803f00520f6c001800d183a2b4c9628e6f08d20e9c5f6803d060e53141de8889111e215c47d800f227a458c88890630132339c143825e801f0e9c153913b21f644b4826822b0bfe1aa426c802111b90036001811314aa00fc01483db04fe00340d08bed007a0ef4444888f10ae23ec00782a90ca6015c9628e6f08d20c1c34c9161235241843548f5280af1a64863400f97da469c8b1911104ea432415692c51cde11a442383072356418c43686a919ce210c26c93390dc1003613f800305a6044c52a803f0052045c0878083010a00041ed800d17da00f41de888b0fd6003c8d391632222068c2ff82751cde11a431082ad2356418c3e78dc71096240442181af2559003e00080850106043c08b8113005200fc00182d3001a0f6c5f68a55007a0ef444587eb0552003c18392c5218e425c2ff86210e3e024c05886432d5a198421382c908c6))) (q (ReplayFast.packedGroup 6 0x120a302cc172dcd107e1c68759083d180e24a937b20c517ee2fd82c9000233ec2fec47919f117ee0008c9e8bf32d0c59245dd854623aa185cc2706164194184916486170c2c4af402180be023c1ed83ff004217744448895221e45fc72191890ef6530a2eed4f50042023c1ed899b099616d400f89232d9a3d242f584031c12135481e85d5808e4bec2d680868ba31e4c59a40218b6a023c1ed94f51336132c01e85df077a222492283ff0ef6530c0108275220a441c232948116fa32d487d80bd04762abc627836f1a2516d621485b529ea0c844cd8443099516d6214899b14a90b4e0fb843284bf0b4c12f412385a6048a2d8c2d3115516b616988188b430b4c3aa449b85a6126a201c2d30805162e1698d168b130b4c3a8456f85a61e8a161c2d3058515b61698c6487630b4c1d8454785a6320229dc2d3186114ce16986908a530b4c61942cd85a60b32293c2d30c0d0bfe16982fe83870b4c0e1452185a6196a12dc2d304b514561698a4480fb0b4c03e451185a628fa285c2d3181513de1698cc489eb0b4c5fb412f85a604ba0e9c2d303a513ce16986ae89d30b4c53944e385a62bf226ec2d30c75107e169841e89830b4c53343c785a60f1a25ec2d3150512e61698972896f0b4c49444a185a6335a24cc2d319d1125e1698ba889170b4c637448385a6290a238c2d313dd11ae1698a4e889f0b4c51d444585a627521e4c2d307910d3e169834e86530b4c194443f85a625aa067c2d3019d10ce16989cc883b0b4c4b3441385a618121fec2d312dd0fde16984e287eb0b4c4e543ed85a6271a1f5c2d313890fa616989c087cb0b4c4de43c585a626ea1e0c2d313650ede16989b087570b4c4d043a585a6265a1cdc2d312110e5e1698824872b0b4c3e040bb85a602ea1c8c2d30ead04a61698128871b0b4c285420985a608221b1c2c120710d861698ada8213023c12982d105720d8c1b08b7317d635c46558ced0a023dcc084827b108222048464109854604221b1cb652a5e38fa0f3c2d317350426426908d03ce042212ecc2d04b90d86047835faa5e39f21adc2d31a7d0d661ac8a4b14350d662438a1a86a3382c7098d932c52318a1a5c56f0ad215ec2c08e0e85ef135417b4343842a4e3a1a0c7af0b410cd623e800110f10cc60d4833117f22e2c5e44331827e050468a432f82c61f5c28695d4863311245464313972e122470842fb80ea01da17cc2a51c5d0bde269906485e7336c2428b2e82e711940b9403f85a60ae41ad82d107420e8c01f8c0a8097012c23141b5800206d2178c0032cd90b9eb5d90c285af06547b542b1a746371204dc3ab01361fb214ec5df0de9097e2f78a3d0d96138a0d5c34b20810596032936f00064c3a04ec7df26d502561fb80ee8117139404e40538bc61aa4019808b07165a643b6876b1112224c445881100a5021626c8041074e1aa408e844d053a246c0b280850eda1dac444888f041606ac42b88fb13ce339ca26816126721c1c438887510de21940f588e7066a0254312825e81df010426c808a813b29ec0118f1080a7210c0fe820b10ae339c0c689e70d52047411784d900820e9c49680ef06a218ac46e805305ae17e440a405380a602743f340ef8e0e0e340b0811d045e01041d3887110ea21bc432891103d6239c2d880d101de17e434a862505621a12171c18d28762024b0a892510be014c0f5413189ca49a416985bf09524bbc2c78547026228ec42841b38366309216ec039006601047a042d79056245c06842c788020ade02480672bee0ab6001808681170d6404542a1928a020214ec5e30dc24cec48d429b8dc24cec48c42918bc6134c3b786e0846f583c11b428f8d761e542b6405d9446000402e428d865a279a01fc1f9007d075e16981d685130b4c3d5428785a61fa2142c29d169907ce2bc81f2850701a4b4b4273800604aa138c003127d03f634680fc822f000408b407da93201f2136c76914c1016626c805884c3593421f425d846609b212dcac1198909665638386849f1794148423787222a2a11ac63f15fd08b63dc8c8a840f17bc5a542019a12281423d82dc83e7085c28c8088832b12045dd417d890211c462f411783e606540be95610f1a1e0c31c8d1100062f9ca318235291e302408b86ff0762296c3df417d82fa06540018e750e822a3a0f9c17d1cea06543a094c900062a3a0cac07702fb06540be8aaf00264bb410081f282fb06540be8201057241fc1b8937a840305f40ca82bd072e18e4001948f022e3024557875b0f1a344454189eb0176347455041f3857241fa0beca57032a0ae4164817d1cea41fc00181f3146507b6272871c832b07b433b96ad27c6116c0f68677040235b40ca42018c72000ca5c41ed9fc60db416841a18f76250c29a417d82fa06841b98fe2834305f4a3181a103da1e0415e878b179a394a0f6c17d043e18e41bd8373155e26446a041a182fa03eca31821f0c7234441b98209155e22ac27782bd150505f610f863902fa03ec33b8d110342017cb3e41a1843e03ec06e8119072e03743c7821f000602ec81041958c724cdcb3e417d82fa4f8c10f8639046a19dc9f094631fc656e4009801b06de59f44df895082fb000c62a86390a5e054410f801b01f205bc15041518006023209bc37726f5043e2428b2880bf065402f8001000611f403a8113022e) (q (ReplayFast.packedGroup 6 0x193e3368444840f019481c94432506081ca7c44779f5e0a8c02185ed20b2116c3c88029106e09141838444805317b44018891114600a4b668477290107d62a0904d03ea18ee6b48fae8a83045c3bd94c683eb53d40fa9065206a41842f0863b20be192c444854120a9192e82f94f5206a0194119924320aa0bdc33786670f1a1e0c0f382c108410bde151809905ee2a340498307061606a41c2838706920d5c1d1828b055e108231dd4f5206a0a8c04c85e108a2415482c829d07de34144448aab060e490c0d487970c764b420efd05529ea40d401f8797209a19dca5582a30daa34d40d482af0596077a324c429088610ac7d7816720b1077e7a4888924860a8c0ef828a82ef10ac221905902ee3eba322c353061518fe1c094b28ba31a7c35085d08c770d241c244398872119439d88988c731b6483245178a2e33aa313c26b09165bd449e41c38d520c34b4c406380c6070c5d2406d821e01b2312c38d0a924aea065d27b07b218240654619802e2b82307c01100362b4424e46058d161f6c8e38719120517ee2fd817c8bfb53d401045fb989e000423d8b128b5736cc8d445a5a20209d48b045a192fe023c29594ae8b3b19bc3338606838705040a28bc680c705040a18c2e80c3018403181c28b231cf4524871112790d0600f837f06823cb2100c4e51459049e09382008a8317a4ae844bb85e60f0401183e9025d05f60be89d0858b0ce416244a595de2c42210c6ab25050fa615d829884cf0ce4305826f003a0f1200bc7930dca1bac252801680d3007c36540178dda1dfc25d81cd0382526c3ec8267126e0dcc37580690e1e005c1f4894303fe191415d83e480d31e54034826709761f6438785910dda2644231842089771504376826700aa12ec1bc8a0500ee000c16c454180d212ec3ca877f0fb21bb41338055126e1c3c2a08c130b4a04222a0c79506e6517cb33944908c6102c0b687f080d312ec1bc806905b2044c03b44bb8efe1b9437583f7094b330c1f6c2af005624d2179c2bd2c1d099e3c4877f0719097e179848719b50966255922b09510866238826e8213468c34c91a0815714043a08bf28117022c31b80010ef6108a045c6370cf217c4084869f080a102c00280710d42219c0ab80ab0ac2022c12c83fd0e8e152495d83570b3a07641b78001061650846818d2f043225c212ccab90009055e52484c08157102c51780010c6e02ac084841b029b055c3a440ab880a00146ae88670816514c0a68259039a14c453180ab0411096631b8383286612ea0a6c637242e27f46888258821317bcb42406d8f3600043a74025948200946e0406992f6006600f84a500321b94331877d04bd006600f801929b628f4386870f0cca50b419a4019803e1f7c252873707da150412f85ef0cf200640228d69123a000400f811b0b563e7200cc0010a82042416584a50bde0014534801904d201a403684e328fd006600c86fa8213000400f87df094a1cdc1f6854104be17bc33c891d0212023c6b485aa821312943ef873707da17bc33c8541123a00143068405003e22e41338f330b4200149ad8001003e04240a688b3152a1354552857da0c209e47a54541894a1cdc35b83fc894b1f7c34f870b094905364e780d70299129600089750d3e1f7c52484c113360012223c6372b5e1154223448189d211b6af883f71c9111363c883f7106910663c8867687e70fcc2ef83be87bf260c472823e865f0abc13ec41b01a109ce3058a0e84af42ec22690c8841b3c4c479402180420c82066c471019906d61068256832b0abc06840f381a22ce423d8cf881a317ec0ca80f301a2482444188d70c32000c23c8dfd07be24ea079c619032a17f407d8001090211e47b5827318b5034613e80f301a217ec0158195043a000423c81b508320cba21fc5612e010cbe5358df518b60cbc60244198faa10fc69b888311ae37d462d8c051bee14344c6427d81a2186400182628453087c00180dd157d03ce10f85fb0c320654001839901e506d62408f6a81a317ec30c819500060e64068821f01e72afc06e848100023daa068c619000630042fd80010c1e06543b4821d26ba21fc488888111fe106430d883f0faa1cc439980d1036a1e8438087030d3a193c32580f3045211e455b42298452237c46e883d120a1b8411d956b25ce09f2114c229045609f220cc1ad03290e262988076835b11e46fd4195800233ec07d85fb0c32183c1cc802b035a384c0ca8c1324ea5b9c2be82731bc1065630785fb000200ac30c8cfb035a03ec0018399032a3784139860504c714ac03b41ad800203ec00182631aaa06b40ca8de104e630040008c0d02c24d7443f891110ca205c3eb8343056256442798e1128021c1cada41ad800230340b0935d10fe22ec44187d701f608541c48c131c0e49d41588c351bf206542368de103d609cc0d68c6284c7000c6008001181a4d7444188d710fe21843eb80fb24ea37e40ca8de104e6318c4c68e0b04c600c45359591065e08ec703831105820b6cacb42638ac21d649e1800101f609cc63180030d6a4d7443f88bb102e21ec6068399179a38442a08e0704c600b406d841908c63d5c08b866f0e5e2624040402d805a1294518426384c61d122a0c2150712058c2a091ef035a19fa30cc0010c3236f423a8df88c33000424289ac8c1f000484d460795da) (ReplayFast.packedGroup 6 0x15e02b90c887cb0a641f2801300360234b364447800233b221dc00111362c0a198c331001110e608584cf001110ce0248076886340b4151914e8857293422e441f88b611743cb8598883316ec2e3870d11810fbe00c853687ab1cdc39c8c76832b0654168438ba1121a8a0dac7c703690b8e1ea852b07b1097e388849c83fb1a2cacd4111803600440888113287a02ea0e1c2a3152506be85a897d2189014e186805282eb0a9c89685e9061a097a04ac6a9007a0e9c1868901023a02541c58843038607f444481af0f8a05d442b82e319cd097e1538ea9010a44b20b0c4190a4655b44d3816107de0c1c1ed8523021618b412f841d85960dac6a743ef87b600040364161883a00042438485191a0584af983ee883b121c59181612be62cb220cc4870a46121420c8ca100022c9220cd34b07df2cb40008cd086cb14dc08542ad94060504532406180c20236156808c82a30124980806502a10d1e02f837726f641fc12ec7dd04660974164822306f21e0c6488a150d5610842858cdd1a6a587c7ab425d84661f7416a82c104ba019453c86670cde079c1a3867a84bb0d1c12e866714f1097653c82d5058208cc3ee866f04ba120cb408076868f182c2e2853281831a8434f94c711620a7a05fc0bf0182269a194c4891b950bee00182fb2cd1018e0aa800900c62a7217dc2af01a228bca1042f78bf62c3c4d342ed82aa2f14004429dab86059e0aa8008824b039c5548b0682170bec7c3810b23360494885827505d904968cd8125233a1a648b881670bbe49cc17d8f870216019473390c31e92223494882f6824b0bec7c38329024a35a47fa412585f63e1ca7a90c3024a0a741948541226e0a8c58a432985f63e1ca7a9044824b0bec7c3810b05da042c17d8f8706523fd48cd827522160d1c200860d266201e458b86a102490d1e17d8d5b1f0d0ca614e82fb1f0e023c8b8816724e60bec7c3810b1cce430c8cd82752216150489b82a31a0a0c1c35080650ade1a7c00f8b17080218342cb89030942105217bc2f9226e58cc4f894bd0b4d0bb673390c282cf0a7417d8f870852213c22181671fe90a768cd82fb1f0e042c0818e670226430c7fa829d0bc2045c89b82a3013245c49398443276d0a7617d8f870216399c08980030002466c8ce86990d9a4a04657429b992a12cc25f400f801e3d62148d277218107360e081cd0411037e2c780de845f044c20e420796f62d84a758b1083eb2cdc57841e381a619c427141df871a0d5c1e041ab896e07442884177854a1dda028c33900a105ce428809113e5041622e92150bf500de43b8e2e80534a841a38f248013002482a400d886205ca004c0090d26041483180291e960fc483085df02ee00dc483888f11f618fc9bd831720ca4144354800d20b206ac8268a57022e306c16c400d860e17c431b86750ce611443b48ac9001906ae0049061020a418c0148f4b07e2177c0bb80370c7e41949bd831720a21aa4117890711120e9c318861311b900de0bb8443006e3eba0bbc10503be418a082c0090d324182004c0091f5e041482681ab02ee41820d5c02900123ebc082904d1c5241041b29060820b041481a81e3054a06ac83141e3820a40d402185ed03be418c220862b133e41820efd035035700a42be4105820a3d2c014906300123ebc8308113260206aa082c0091f5e00dc02683f120c209dc820831d26b6092483290630c562c6482f831703b6428c82c843920ae5acc9104037809a1104215906320b217c42234009a0c2002401481df20c5002614e888f11f6224c40287fb1112215c1f785df1e960d94082904104f240d4670904d00ee02642db8501270a180c1088307249e0c5c82886a903ea078c3e485712bd61ac4004803683c71aa42ef829b0dba24c498d872111a6078caba82ec83eb177c26985810535077e14e888d2522053c82681df1e960d9413c904119c240d20efc29d111a4a440a7904d007e06ae82a83ef0bbe410413a9035009206ac7d796cd111e223447d929100be053ca34824d245a413483285bd060e23b468890510d5210cc14883a1159e417a043c0490a12021a0d5d055208209d481a86990c8e0fbc0bb8e67209a17cc31590651632417c08981db260905de8318177014a33848208365022649a49ec8ab1258905de82a844107de1a642ed903504ea3d24820888d25220be401f904c805353d40d5802902ee10a40fa4177a0c205dc1f7905482ef53d481a8541209a35a47d782a303be329c0bb905483bf53d481a8541209a35a47d782a3005241842f0806500064154324829d1a0a2224449830b2486201419981df05ee417a014c36306521a842a0904d29ea40d46b48faf0546081c1ed8029085210643274207a9ea40d42a0904d1f5e0a8c1b183290002418482a83ef0c920a746538477112620e41034419860e341482a40298bde00a431b82cf083e19e2014d059086200a482a43298a82413403294f5206a177431d84e90bde418412982330546192c450849714b618dc82c832912c6106421d905e86530ca4724464b8f0e39222eec4e900ca130402f8be280530a8c0148cb5108a11942ee96b920ad0cce3c68783092e108419c82c10979081e15185ed01320ccc7a5801f0c6e010c122830708a2417c10390650c96222441042078bde0b3c10382c10c9e13a433987870719))))) (q (q (q (ReplayFast.packedGroup 6 0x7cc28c814111a6234440b88b5103a4c8c649836918fa59640b0824309b6338c6578c8d091a14ac92f42df934e0b4c63e82df19a2146499442df86ee3282169c30705390b3e1b68c92858749d46688519177d0a4617b8483093909ee13d8400851f2b9c298810a84f7003420240238046004c111800313f509be2f88c7684d31954134426d9c3211da134ccd10caa33543288cb684cf4b14341800484bb3e54aa6937484a7088c21640d7940e10c415282a91fc9028634589f28123000402680d701c602849bf897504920064048837524d2027c2dd826f0ef601dc12981710355094e53b85348033007c3ef801911d108b63eb86f081af092404881d1009a0004a1e80d706ea49a416885bb0172014400240b9857e11c42354091800251fc04882cb24d202e408980048123013400080e1012208b46ca87a526b62dda116c00101ca1f6c57441fd9b9e35e46a58b8d17e907ee3b3838c83cf00041a341dd8f4e099a0ddc1ef05a506be2f382f882df05bc3a2419b85720b0a0adc4dd0849044e0899304815302a41f44157800207f20a4c4c5029101be0378c208267177c4cf41238fb234f208dc66f0761041e1538a36818308442b8409985fe0d82028c113093100860ff8122801b056c0998099001a53d40ad86a10d3e000c00f85eb07fe0f6c3bd897f02ae16ac010800906421994335804109b20efc444885700a20a7c060834903761c546738393035d0146a7a815b001a01442d5832107b6026434f80210b6a000c4bf877b07fe0b44350801f16de027c26581f9020e30ec228825b21f224ac3ae811a820f0c3c08389dc82af056c001897f07fe0264028800d05a21a8434f806502ae066c298806504a6000c4bf801f29ea01d410d8953029a264c9fa8ebb0cca19ac43f822d03ce20fc97a827b0b8e08ec4ff89a2833750840cd8770835f169485a419b8d421a7c1d584af09a613da0adcc290133014402f82d880a30144047c05f011d014602880990746510c2dc92f505965bca04cc00d0132277c62e409980a20d8c03283a1000612641d1813312fe0ffca7a800d06660e6c080958b13be0cdc298836307420e8c001801f0a42026415f82d482030e4c19c81de80a304cc001897f001a1404028810103ba056c0d782fc82b7000c3bd8aaf12fe056c1d0849929ea191c1bb8a0b2b16277c0cd41dd80a20404001897f0746003434f83c5035f277c6458530820301441d08003074604cc4bf877b06d20d541ab81af05961a7c1fe83930676040410441af86d2056c0048a3909122a120cdc4cb14060d9c58a93ef017a09b430d81fa82b70e8c1bc837506d60f04181869f0b7e57c2028c13329ea01440ad819a834f563c692419b801a53d419580030616268a0adc00909b20c82083c1c3020d052e14890b48237156c2ac87af02350146028813380061752057c5ad17dd0146001897f0ef653d400685eb07fe0f6c2d580651ad20d8ca63808d015e0b5415f825d141619dc7d392f507460e84099852100a20cac1ba836906721ecc0d3838d1ae606ba028c14b22ca01440ef414b865a10a40179065023a066c104833d071a12c40a5815b10b64f1c17491c923be47b487590230b660d320cdc429005e537c87c916703365bea057d4f5001a16ac03280030ef60d8c1ff82cb015e09a408083a10fc6148429841af8aaa116a0cdc34905ca216c0adc89111460ef48e091b72902451a0a5d0f908a250cc0ee838482670e84183830b0736533c18081df0676082204cc2cb0746019421082691a6a219c31a8c530b7652ac95e854f0a7900362f7800d0f261202006c099001a17f204cc001003e00342f7866d0cca023c350869f07fe0e9408d891d12860b7a006c793001a35a41198099141619dc7d38a08813304cc0068065011a004ca63802f1ad20d8c0b2815104661a4c00086a1011e0f6c0ad8099097e022c2fb864f060e2cd438f83d3020f041c8ba4099801a35a41b18098826700346b48363013204cc0068065011a00bc00a8d6906c605940a885ef0c6e19e4167867307fa000435086b7011e193c18d830703363ef48699037216e06c408e81af0296202c42b88ad04b6433c359927705d614e41a48766835f0fac81d419b8bbe3eec1ed81af001104ce0068d6906c605940a885ef1f8e04cc87890d5207a112c26a80990c6e19e43398001011e0f6c327831b060e261c85c409988b61422006c065011a004ca63802f1ad20d8c0b28151046617bc28086470f22100c222842908a20c1c226869300021a84332808f03ce126c4b283db07fe1d1c38f85a10bee00340cd8fc721be42bc86a903d21c643a404c863109860a3c1d490b88337191c28085ef02a205946b48065011a00bc00994c70f2208cc201842908a211141838363089a1a4c000808f0d42126c33283db07fe079c3a3871f12ca17dc0068887217500361e985610d920034083c19b1a09003680491bf228646cc00682a3020d11363c88a0b09d21132083c465020e272466543d3910e17841e9883282b735a4001877b0852530c0ad4509803e17bca5586790b12392a269c54509ce0ff2267c01f07ee166a25fc3a52c3112de50a8626896702f45c18653170d12765e58b408907120c17b40bf817e2cc40628b1c890702fc0628b2088ef331c65f40bb8176023221dc43b2a2d0cc62fd81550661) (q (ReplayFast.packedGroup 6 0x6dca82813d0136057c07881ea8097382c0448d93181a012c6de81611ace0dcc7098523032105869f480d08097058410f8e0b01120344001802304e2012c6fc82b31acd05866c98c0d0ac249d429182291b79012e06e816d08be012c2138a1f0c860dbc1b98160830303441578181050a252a0c0cd930ac2304c93a40f582f63034609808901ea163c2c68c631c2637e4105956d1a5503d61118089181a085c0bd8c1304e2381c0b180d1055e0a144a58d671bf203441c78c0d01ea58dc42a8c5118c603740c0417b832a0b140448df902f6163c2c68c631c2606f4105c0d110a60da46b341bd9c26318c60680031a5659641318e1082f7008c00182df1bf20b946c981bd05be0b940bd8c6304165b9a0bdcc0d0046000c2808c170e1e05ec004804b04c105ee0bd8f88837b1f5c6318c0d01a234ac0aa8cbb037a3d4484795fb08fe21ec48f968e85cb0b7c6318df901a20abc11182e902aa32ec1728501182e42cc6aa854704aa411a174c0d106ee384c1b4808910a6359a172cc63181a34ac0aa8cbb210e14ac70887cf2cb20ba4709836d1acd0b1606882af0046000c2b082df18c60b142c082231c261f741b6895d06ee4e6c6a784b720fd0b7e0118806858b318c2c08e130416083e0aa8cbb0011082e10583711acd082e6c987d7041e0e7c43d82051bf21cac068963719a107a61628c8a81e7082c0a640eb81d60b4415780d1029903ae68a8377196e34540758de101e612245bf40f39bc237940688375080e07a41b48d6281d70b2c079800116fe03ac21d807b1bca34541ba85fb080e0f7c37e92290f690b5e37f86a2859f251c22c42c3875e0e0a158c32916f109be022825f822202320bcc1792355094e2f9831f2a0d080600b844482af055c1fa41f38db24aba0f6c71f06c9055e17e81570a51079e97d8076831b011c04685ad254505a63f0920c82370a7c4f9410f808e0234144816881b717c47cb8d948047046c00081f30006036c3d787a51f2e09bc011845108ae06342c78765021d063695d841f06d608a2011c0010236036c3d787a504de000c03b818d1c92170c0f98a2f0046000c0f980010236036c3d287af04de1d941008003021f07b41c140db800601dc0c680010236170c50581f3080a094c08781e708aa036cabd83cf1575079e0018f57145e156a087c253000607cc0f384050be201dc08d8001031a39242e18a0b2b02008e087845521f209c4011821f05a210441974253800607cc0f385f100ee046c0c6845108ae3d5c517855f0b32080611481ed859208e20f3c00300ee0634000811b0b86282c7d381f30ce618dc10081ed26b64dec22d81e70b310806001840504a60804abd425383e6000c22b8f57145e2b7a0f6c00303e61014000811b0ce618dc03b818d1c92282c7d381ed021e14c42cc84eb04520e8c63b410f8006116c06e810f01a20abc11c41e786ea08a20c6c11b0006000403b818d0bde0f520c6d58f000601dc295800102363e9c0f98405031a115c12981e6831b000c20280770a56000408d8fa7031a088c16487e1085a1644207418d800607cc202958f0236045c0008229070e0e0c12f82f12e06063212fc11b03e608a400180770a56045c1c1894b06964d6c45941e7822e0004998808082c30e1c7969509113d046e08d801f03ce1f640f986670cde00044b48a5d0c0e13a44dc82d08237046c0b081f28237000c03b853103e6000c12f85c10235097e3c981f30cce000c000803102aa0bec20241f383e600044bb424384be14c20f9c00303e601da105c00105ad07ce000867703e61f64906958f2946000c20281171846079c16841f3800219dc0f983070f2e14c43b4800306f61e0c25c84e7076a155c2e488b326b62b920f9c0010cee07cc06881e71aa507ce9bd80010cee1e5c298800320fe326427380ac831b4884040416186f208a2087c9cf083502260b081a9053a063465e816119a216140f98bbf0282043c66c850704160ddc1b48ce519260224943932282c3269c1588ca104862efc4d382b119420dd463e8cd102860584087953b19b10ac60c68cbd05be0b0a0c6cbbf021e336410b850d031a1f3c1588ce519a2141436895d7194231f41b48c930f3a35ba158ccd1031a1f3c5df8217021e336428295d705d632820c6c2b1031a3394167818d19ca0ac417282eb86ee31f2172c2e5134e043c66c8bbf0a1a085c0b1813f08e60b944d3881f08c23342174c2170b524a1c384418d85ca269c158810f19b22efc286821708521f2449d8581119e2344436881d11fa0ba40c687090e9a50bc3ce881325c24ce440692890d521b7c47a92a085d3324c174836918f90ba60878cd9177e1434ab642e585620dd463e82e905ca3392174c37905610b960878cd9177e058caf98cd0856332840878cd9177e143493a856105ca1f5c0b182b119fa2c5409d8075113d0b964d381f30af633420f9c2c31941043e0878bbe82c315e4668410f962a07cc671821702c2043c65082e506f2339430e851719a10b961728c8d021e32840f98ce302c23344233824285cb05840018171021e32841ba82c90e360d143418238821f05841cc82c3021e08a465e82df8aee33420f9c1f3021f043c657424386f233920f9ccd113a61f643f08ce527e632820b0c9a705be33940b08ca10b020b0a0b0ccd1134e0b7c67285810416) (ReplayFast.packedGroup 6 0x51bc379853d0c7a30e40ae82050ac20b3c7664205843608b493a85a91e1e08d2033c3750002007c04585f506f60cac1b7946d09fe50840ae80f31596264c42687ef24e900be000801f042a1404045877b005e011c033930e805f000400f8c29042a14043bd897f0416322c04583db005e0234033c5d700ce0812017c0090a020c1c0d4802f008a01246a28d0b176e307421c83f306de2b8c449829f023a20e42e6830522c63fa494f90b48453022c8bb8ad301225a42113cbed2d91085e045800101be4ddc52a4215851e084e04588b68417082c0a8800106ea35a4614877b05a20afc32c808b07fe22dc60e805d08c611743008a4d1725082e1058d6902a219640458cef0215082e03287df0add081602a84fc84032dac23d8d8a83d7022c02a41df86a612ea0e5d0430393022caf041a180fe03ca0cac7db029b00040458b76819f2a24792409d81160272030c04700c1033604586768183022c2f894e681170304045827a8183111c1f7808b1b620cd4332866d0cd61404000800d000a0334067845b032a129450c87e3003e1a7c165814d05961f8c51083a101810656336808b1b6200042528a1929d60d62067c0cd011636c419a86650cda19ac000801f0c8e1584067869f0d42129450c8359042234e43a38c6b099e14b2067c00101160cd40668db1094a19b450c87e3001a0014332866b0a02007c34f82cb07420304067814d94b624f2067c1f70a9a0d740a685268183191c2858747018103360068005066a19b428080cf0b1e0654110836b03920332067c335001a0014332866b003e116c0d083fd1442033c16583750442122c20e852e819f0cd4000866d1432007c332866b03420ff43a3864704360d6449386c9019d065633680010c8e163c5ba8a1916ce0d620a6ca5b07c61b0c6298d828117077c0ca81cb011600040f5814d0b3e0dd421f8502829b072c0ef81951aba022ca5583ff000a01c41718835156a0004056814c83bf54bc0ef800483d7022c0068005266213b40e592211572219c1fe8c5306fd077e006808a8397022c0e5800d0009072e0458669157230b41fe41bfa9ea01da045c1bf0002072c0458cec839700046768195039601dc00087410ef6042c40793b3047d022e0ca808a839701dc03385d12d9e536a0dfc07700ce1f6c3c18413003e1a7c1e383d8819f065400080cf19d90656350869f0cda19ac13d81bf032a58cc433860d2442165c1a04195837e1a8434f827b032a0e6c48e8609000a00044bf81de832b09ec00283ff0cca19ac000801f037e0654350869f0cda128412581cb079a31ac15586c1188e0c2c1d98b550215072e13d800507fe1994335801f037e0654350869f0cda128412581cb0616090482241cb800209ec00283ff188d06fe13d86a10d3e19ac00081bf000a0ffc73381cb07360e94623832a8397000433586650d3e1a840df8005003e09ec1ff8a3d0396399c336891d082620d4623832b06ae319a0e5c27b07fe399c64584a6837f09ec350869f0cd6183403892210b2e032a0dec72b27de147c53241b78f621ea43db907f058214ea0cac885088a166a0c9c9f70c01064653f8212831b00f466941818dae03ca094c5191a3104862d8856c813f0f440b88409041101ae0a080f280573c0c035821f013e0b4455f80fb0055027e03582c9187e0dd424a8f0320fd01ae0ea8f0300d60b64168809f039a0afc00240cf834e14da035c181019e0dd4165899100d5033e0c0801f1e060b5415f8941092a41fa04fcf032cda0b642769331000900ae157802b039606fc09480cf0412089c14384ed013e29dc090418183aa0884094818106ea11a4781811906d60de40ec81cd19be277c38896a5118e08044c8829f0596118c60e83ca83030734276853082f7179c122416d8fc60b5a0b1c06701190216186808482c31e7c268415f89d217bc23641438f26111209ec32b06d251b2096c1430c7103d60238bef011901ce0fb81f900e503c600d80130119037e21780a714a9030e193818c8137029cb12407f85360022025d42101e5000e39580f30096000c1bc8377041d000e70980890096034403f8d2b0006026c1ba8c6306d224ecacf8d668007384c02580f51c161d2c001807f1a560224068837500ee318c28083691276063c68d8d6680ff303410b804b060e01fc07a8e0b0e96159c2c18e11041e000c6fc804b01ea382c0448c0d01a201dc1b5852b1ace381c0c981630c5d01fe6de809b0186318c06e83070112012c11180d1055e30341b5807f0476359c1f2828121424b147b940c3aada303204dcc0d0a4636f2025cd9301a2022404d804b06e64d746b382b51bf1012e04d804b01a202246068d93042a384c1ce887b040a030c6b396371bf1030e43d82051106229443f886101ba163c4a7813b01a20abc00f876506de037ca199369278634aca4d82db1bf212b4096840d062254140bd846f054636f41f383dd1e81026e0258c0d1b26085463180c31c260e7444188d7013624ea061cd930112012c06887590b1a4f0c9ae887b040a37e4b1b84751ace36f40bd818081373034609852302f636f2025cd93181a007c705804b18c6026c2b4935d24ea220c6098c170a46208c6de947d09e634aa04dce0b18c6063c6c9808901a2303410a838f15ae384c1a8839d04ba15d4061888310f653844118205054e))) (q (ReplayFast.packedGroup 6 0xe0c1a4802719c236545248c5324425a02013c05f015611a400482dd0702295411e80010206030403580db01122f6403e8107004d01ae02f95c880a7440c13b9174800f49a42df8469021a013418e804b00be08c408a82d1055e001c035840500a6034c0ed81c5072e09f2029c05f05a20abc08a800900ee014c1c1805f05a20abc0ce849102de2964068406b8156012c02f8007229a49a42de85bb04920c5c03b8501063a02d411e80010462195c06e81ed070601aca69844f1a2206940408ccd1226563c34c865303f901ae02582d1055e017c003811524d216fc234800900ee0434026831d046201cc029c0d106b63d3a003c04b05a2045493485bb009a017c1188053080a001c06981c50171014e168807100de1244227400799c2012c161805f015602d411e8001199a001c2cc8108809702ac025831d021a0e8c3088249062e0dd41b4805f00ee0b2402989df24f614d420281ab1601014e02f8223047a49a42df85bd00ee0134164800104620bd403580d50182020c11e80091a86563c04c942100061a647c591612352014c8ba408380be01dc28080b5059200040b485d7089e0624041840502de59a4275819f03f5020e1648001012a020c0f18c7119621b3c64240c180be453204acc4b09923732035c23d160e039c09280df02d2298c063404b8156017c23483810592305403b83a300960c5c1ba806a80fb295463d8bd9047a57240c6913b0d3244f2035c05f0446046407b80f90592040c035842907f2108463d8bd9001208f4ae4807d134e25640c681411ee644f48968053227d01f6a628175234e3bcc7c6809522c501ae000817d0002545c03580088097017c111811901ee03e4b3682c90002092c2dd85bd00fa187c20283d909ca012a03ec58b07f228a4105840500f902ae9bd80ab022e4d6c0604117864a080400085f101563e5c08b802300be168c7ab8d9500be01dc1d18b44840300040558a0b1f4e19dc01194f10c8e017c44f894f040215849c5817f14fa36c44d6812d140a0dbc1ba94f7043a34e4a708d5e81571e343c9802301562d14085420b89d627620b1c31718b9036e02f8001157e11a41c0821f0012036c5ec820b229a0a9c0b180272a1a085434c8cba804f017c105914d07025b0c5ec96cd111a4a44221846900122f6c1838317042a1a64013824d0b7a085c3b48371184a4bac2d9862901de463210bc05f157e087c16880770a0200041c189c30526085a013c05f05a245345ec844300122afc10f80770a020004009802707060a544e18217945250840014215ad863bb48d4808522c1009e00980110886017c55f821f00ee3d5c3b4837125d60a7c22e81050c46171419a81b105c21014084802707b1082e00081170be20a849bd40db80be2afc10f80771eae0004670820b00464dec976801101b61e3425c878327ba125a105cce102c711a40048381298a0b441578162840b0ddc3ee8381245a09249bd824b002611744ae92648403017c10f80dd1eae0d3a0f6c05f0d6a0cfa0f1c65303da373a0d5c05f187e527a0c2cc410d325bda063c0c713f2443a0c1c59507ed058e26c80d082bb03640f141398d321dca088c04502c502ce3f1836b02ad00be18583f7289500b6614802d058e019c0458001021600bc165822106d61dec028829919dd00be000802d021600bc61482c700ce022c5e0876305a21a2c4bf8f1b0142471c37b95130615019e0458932805b022c02a802f258a019c01682cb04420dac0288237183900b601680b303ee07bc033802f258a022c000877b045e064c60e40b3805a0004033802f258a022c4bf877b029a0b443d480a103260aec27140a196de3072016c0010436019c050802d073a21fc40b802f258a022c02a850100ea025c21d8343030a05740598add068a0ae416840b3983a01140d5402d800200b404b8195130100b609d802f000200b4088813b005a019c01792c50116000437b813912fe0b4478d830b2a262dbc05941398f520532016c08b00aa3c4c01640a18276022c02a8f130002140c050802d0271028603a80010a0204ec10087cf046a140c10d802f0142081423d8d01030634ea102cb3d16a2060e369891482771f7c0a641399b1a11ec5b641119a4e11ec5a740678a02022c00080672bc2254c4ce83e10222086c2fc87cb073e220c46b95848223022c03395e10d0e017400082210ef6014430040678116000402e80670fc60884351877b00a21a1c300406780ba022c02a8f1300ce00b61c88593005a14c2033c0010436019a050cc29011601541ff860f011a01142158462805f0dec1ba8001043600bc10980678bf21bbc4a983e11d76220c46b86ac805f00bc105821518520dd4000801f01163c4c02a809700ce01240488e670b7a16fc168897f0ef61a2c05085cf15d6180433084af0a06172c2ae40978852085a033c02f04260dd4000807500ce04ec08880471852022c000808d012e0a2423141119352140c0c1843a80cf0dd40008c29042a00bc085821b0416022c02a83ff0272322c109807500ce1b2408889a90a0610ec3e8891515b9044603a8c29042a082c6458139005e042c1ff808b00aa019c10285bd01163c4c10a836f005a076c9a18c1c805b007c045845908c6029c0228111005a109a102cc29005e042c0458055042a0ffc10983750002007c03a837b1c96) (q (ReplayFast.packedGroup 6 0xa1e045897682bf022c0af41d3811605ba050c14d02dd0156015808b11ca0154202840102a20d8c28086a30fc607c41b187f305a20ae405040558056022c789805510ce488493d817103a613ecb2a96330a39074e910817124f6219c306808b1e262394280816303a61fccb198283183a082418b8c49299d074e43381630c1a0a0c54082088057022c0168005081610145318ab50c1a0a0c01584e303a6118c0d0428589c60812140c8d5214102e6323944906d60de407896a5017109f600b939c8003000456e427980021292139c0010ddd09c60008a1884d7000415641bd800206f2043c001010d099e00082b084c7000426f42618002158a04dc0010135007e00f82ce84bb00044c241e78002079a122c00127bd02fe00080be8487000425942078002081a120c0010bf108fe0008290805300040144173800205ca11cc0010afd049e0008126846f007c30241bb800206ea11ac00117c508ce0008312846300041ac422d800233b2112c0011899088e00089a2843f00044a9421d803e2c1210dc0011589085e00f8c10842b0004532420f80022142106c00115f107d600081f4841700044d44205800251fa101c00106cd08060008a7883fb007c2e741fb800229ba0fcc001106107ce0008a0283e300044bf41ed80021caa0f2c0010a05078e00f8c6a83c3007c50b41d7800258220e2c0010f35038600080e08357000451c41a5803e25920cfc00112c106760008b14831b007c3b04189800238ca0c2c01f0e6905fe000943c82fb0004a07417b8002124a0bcc00116e105d600093ee81c7000407140e5800203920b7c00105b105b600082d482c70004112415d80022c220abc001167504ce0008b4e825700045a3412980022c82092c00116b904660008b5e822f00045ac411580022c2a086c00116e504260008b60820f00045bd40fb80022c9a07cc001173103de0008b5a81db00045b440eb80022df206ec0011709036e0008b8081b300045a040d580022c6a069c001173903460008b9e80e300045c1406380022c7a02fc00116ad012e0008b62806b00045c3402780022d22011c1792195001e29780768003017c03b8007043e008c0008c8b004e046406c80d30485009e64581ff01d90006003821f00be000401381f901f603e407b8c3f059a52fc2e28035157e0de41ba8fa70d063074300805c806b037403840278466008c003821f00be057408c4023800e087c02f802301a2009c0958070804f07e407d848a8047017c910804a800f017c02580070046017c11e8063004e001c1198023000209cc06a80350b3a0cd206ac00104e60b241d1826b14be161a01ac00700be08f401180770a02000453e94dd02fe53dcaa089ac800f001c06d803501a2017c02b8279234e035411e8a9508820b4c68240d5806a015c01f80d481b7017c03b802701a2017c000823d00d614ac53b4027804e034602f804b800e41fa013c007004d00d602f804a804f017c00080eb004600fc06880890096008c000808900ae269c02f803504f244ec8d3829d060e05ec41b88030b6e0a5c4e7802681ab09e489d82a5234d034602f8107055e03ac011803f183a01dc29889cf01a2042491084e501aa59e406d410980be1012083c05f047203aa081d4bb2195009e013800881d7017c28740e78a0249d417640dfa1760c3c8bc40db8002061410740d5815a075ca1040c7858241fa05cc29f1839010e0218099888204ca04ac08b1e25020e0418381011601541bc82cb06da0ddc036808b0131020e1bb8083012a14c40458055153d0256165826706f20e84045836d00da1f6c0008d4f142a00143bd816d0129020e165808301160db403687db00020e841bc807704ce33b44bf877b0532031c18580b8818f0f040ab868906c60306645942c81731d043b1905d03ca570a055c08b0419026611b8095983a0a72041c3770596330c0aa406d80da1f6c045800128fe020c9b5861707160012041c06d01161f6c9b5811314d10206089807680db076c036407d8116471a036c7db01164dac04587db00023c4c66188f3063a51fc210811320fd01ae035800317e21464085949900fa01b4107808103c23732040cbf100fa01b46259617000501b6001837506f20dac687806d1b9901f60018bf10a32042c0358d7502524ca42bc8c4b0c323732036c1f31ac101ae5f891af06c9012e7c680318d323e2a013c00112b2050484d400780960c74013800700be0004124926900ee0ddc01883710b7a22fc0409221080a2b8429b404b804e001c055805f000201ac6708a5324420ddc202804b00d901ae03e8223043e020c1be805f1eae009c00380ab00024e6c125922d08d216fc00a8009047a4534180806b270e036c13f808917b21a6410a408380fa088c10f800701560004183832300620dc404092eb0eea11740828335087600240a080ea80fb017c08c80fb05a2017c08c800701560ddc1bc824b040a16f4b638073a42a0cc2013c00700be009c16483770492092c91686832cda16fc00a908a80e3017c2028334804f001c02f8027063a3564124816300ed009e02f802700be046410f966d000201c41be8073067e0d141a987b7010101ce0558ce100960a72038c05f2cda0c5c742927b0711012e02f823d01b62b4a013c1f1157d001e025805f000e59b47ab8abf00ee0e040f8821f0406) (ReplayFast.packedGroup 6 0xe621e8416806f06c401c88c4806300c40038f8c806300dc234803117ae00de021803707023e3a01bc04300123dfc71b803d1e7e00dc13f80851ef20c5c476824a807b3dfc01e8429089205f47c4403d807a010c02680091efe01a47c792631112215c0bf8091049a05bc12485bb07420c5c10c828d1ef101a618e80438c8e010c2b5803f0c8e010c01e8e3a8087010c018c03120fd010e7ac8f7f17b600242f2803d00863e2422484d51d360c64446830706124a447bc803f1ee638bc349816d02de0afc0c083a1025d010e7ac8f7f008601a47c74043807a3dfc0cf831d1f16191c7ac80430ae615aa021c5731eaa010a034c4412a7d00f67b28f7f1f1600f47c9861100120c7426c8f8e807b3d947c585ff000a08ac7bf85e5047a110434c827502720ee47ac888f0c22092447d800917b60c7404483071f1e03143268434806f3cfc7bf803d1ee60a9c31580991f1500c601886470a363cfc0348e3b1efe01a47ac8037007e3dca01bc03d0bca00dc26b817703520c1c0a2816680d33dfc01e85e519c23dcc153862b2542093c47792431e4a0abc61f8e7c80c714dc116404b95ee012a013c063004e049a031c06306ee0652013c02706ee0282013c52b0a02001c00b87d901420de4041836d03da29b410d895d01ba009c03480ec804f06ac0958157004e1c8c3a9848f103614fa076c21b017a12240768bcf1a62063c270941881bb049409440ab802e048a034c007002e1f642b0879901561d641304017802e01dc0818514803f118c21d401781ba145437680170f2a1bac372806901820804231820f040a007a06ec0dd0f2a0f5c3768419096a52bca168c0882071b9437583ed00d205b2076c027091234ca06ec0dd01431f6405040dd810607b2069c095046d034613e96a4819b1edc0ee40c781161a8a010c1ef004103162f481b2817f070caab403380660522042c5e3010901be0038acc806f0a9c01b401d80de30fa007c0c50485001e05f800f0232001c045852b003a191c0ba820303e608541129592817f003c0038103017e04640af83fb0a020074045941f090a121c00180d126521b44076816901a502fe00e808b283a0464045806b17f60074012800f02be140400386470912084493a8315021a0424368816904cd003e09b801d010204640458a0b000e003c0b8816b03fe030405f8ba7018e558433980dd00ed031e219808b0bde102c023958b02dd02fe08c8007001e007420880bf0bde1fdc0df40bf83fe07dc04595611aca19ca007c01d03ce001c08c808b14160074060800f24be5b2c27d8e490f5e01dca7a8713076602fc2ad8158801f01dc00380cd09e204640458a0b003a030400794f503a605b408981f1095e15442a780c7027a0cac1d183a103d1031e0458a0b0bde031c37940cd8232022c09b8007003a03045ca84f91e02392403b94f52aee033200ec08b01820dd40b7400781820074045811914ae17c4af88fa7000e308c0b6400784f60074a7a8006824b1224044401d8232022c50581d30232007404584a9024a0dd40f68599035a273c0a941ad82be106a0a9c119003a074c1ba8599001e10448b3412582a60074254812482b3000c3a0834b188a06b20a9c119003a074c2f786f306ea16641a5808b1f4e51c403b92f51c1104960e98119003a022c1ba81ed0b32056208cc0c10116018e1bb816e803b022c0b7801d06ee030200ec01d0232022c7d380630be20494a1640638116282c7cb80630ce50496006811904f64cc483f41198206001a07bc089186e02f409240638c6e55ea00ec063002a4bb407b800f0b1a022c5058063003a439c256811902be01da08cc32b018103de0f88063801e16340458fa700c603dca16810281ef01dc031c063001e16340458a0b25de057ca1081ec80c7003c2c6808b1f4e163c0a98bef008e018c29783d90809018e007858f03cd0076007845118fe16340458fa7002a007410b821d0bde17c452480f7001e1634060808b0a62018c470823281ef003c2c6808b1f4e114400e8015042e17bc10e8a490b1e14c40f34063801e163c2b0808b0c8e1f3cb38820d01ee0464031953c81f3122407c4063811606dc244806310e604520dbcc6d10e6306208cc08b1ad6122408c40f78b52234447e831528761b44001848901ed06061d181428183030404581810c8e06dc1018af3042906de04581ec8303022c0fd40c1a6f603040c0808b04f605e20c0c783011605e43c6800f0cce19bc1ff8413036e05b483f81e30572308a0a1c2c10201030603b81430e82030404594f502ea07ec17381bd08290306060818106020bf40458a0b06da05ba0dfc08b076607b20c0c1f100ed030609b81d30302322c06085c72859030603b81f106060db40458fa70182060603b81f106c60e8c080413780ee040e006822c81bb2e4c0b640cd827a05ba063c7e118ed02fe00784512a59003e06e800d019a1e4c06e81bf001e14ac06680c7097a1ebc045897902de09743cb81ed06ee05540e7841a801f0334045825d001e033409b81d2815b02b4079400f8116033406384bd02de0db41bb823b017e08fc83f81dd001e0604081423b84760a5a063c08b0c663224063816c84770a2406641bf811611f206ec0cd037e0a1c045816f0e82288c70182e704760ddc53640bf817e17ec65f80bd01b90a26072837903a5)))) (q (q (ReplayFast.packedGroup 6 0x2d40f88075001e002402085e5077e222c3f58889248a0e9c0d4813f141a00b40248061007e430485a8071212e1acc30d843680734a440a7403784ae02d40048041219217941df888d2522224c4028037214230749508489292100de18583070c8a536200fc00d000e010c03a800f04ae02d4022800900460f6c864810b006e432c01c90c50ede007c371403980ea003c0f8810b0012179402083bf111222b444788fb2196021486092451126011c02c96a7007212ba02cd0c1219639fc00486a50d8a128cb4c80ef065642d469480592b65011e02390c0810b4474435851313d900de0068007008601d4007825703e20114004804100460f6c86485e5077e2224456924510ae042c86380370092430488e8061216a51449e38513065a2c5c09c909680c30c6ca9089af06924b348504049ad5200e4b6e403784ae002402090c90bca0efc4498805218a00dc34b90a1023a26bc85a4047895629ec01cc539007242fa022c047015e0232011c075001e00340858023099a131c02280612349011603a800d0186008a021c00d000a0044024824d0b7a4b140a882b701e207c41b4829f13e6010c085400d801a018c04880451cde399c2df808508ba118c0f896a728420152042c0450092097a022c011010a01140dd81f119ee03fc1424085801a018c04880f10096015460e819301090246006810f00c2118a045c2052c9205ca016c02d017a2eb43298024805b0454329802c803f149400f40898112194c0354089820e1224035408781f2000a042c0850011000600080f680d700040354085800209aa001c0010005020e000825c80fb00041344079800209b2038c001011101be000865480db000410a40678002080a031c0010401017e00081fa80bb00040f94055800207b2025c001033900f60008178806b00040ba402d80020572015c00101a900960008baa8037000403840198002317a008c00102d900160b7800180021f6c041814c8003006c0078001002200143f180c7006201e434381eb004a0f6c2148019011603c40f88a2927fe00241138893107200ac7378049056e069c0fe8531080100ae00482cb0002022c00c845d2d5a009450e821f134e132cb7b8d47028a02fa00dc011000a0b2c03a8a68800b0094000808b00320044231806f08ba16642a585390ac20f6c214869300560a3c02a800500ea07c407a801b05a2003c0048049055e2fb4b6488cb0996222406788ad00fa0a041548a33135e351c0a5402b804a019c10980e6804b00440168005080a00ac998401180c604ec1658c290fbe004400283810b2100466148077004a04ec16587df0002004400c808b012a118c22e852f148e24f2012cc2920fd00460e5800510ce04ea000c0110032022c90a802505960cd4000821314d200b41984001804a0cd41658a690416022c00c8011005a041403a800f0002009419a82cb03ea020c3f180c70d1201e402e942d07fe00d47f8803d1f9e3fbc04389491fb900d628080bd01d600d442995e900be0da406c4001804a0cd416581f50fc600640458a69018e01e402e8c8b000209549a691111f9e021c1549096804b0cd4008801901160094025806d00ea00b4082808511ca082c3e8843b271203ca042c025087601b40168ba300ea012c04281f90aca036a042c025087601b40168ba300ea012c9ae847b10fe374c40b850d26f901b619a8005080a29a4058933101a60152012c0110032022c90a40118022017200dc163017500460128e1b0022006c078806d000900460128e1b084616f412680110192399c036c335080a0c5c02840258cc200640458c1c804710e40074019803200b4089401980ee008c3ef806d013a025406380190d121cfc0028a69187e0a0c49e852f1952027c1d081d10a39008e01182d1000a0afc0128085071205c4271408580ee031429b4023804a0244036808b05960dd41b5822103aa515c0188389083a02cc37b830b04c602dc04280230da2088a012c06d040a025c01280a1018b1014058d221000902861c183872b320bbc06588bc804b025c1688005057201dc4e7800900620394280809100da022c05084531166071461e83f10049028621484590462091413881c50ac24ad461e887f110621f41f883871222208c47e8279040e0c1c0dc816100f6062c1dd4097840a024404587e305960e2c83f408597a601ec099407d84822f0493a406982221002028c0cb244100ee03282b901e252fa007c031001e023c01d800706420194028805c8077001c2149177064235a47f6846308ba00ec4f8912e807742ec01d91750d320f6c91f81af02ee23bc478830724861fac79282af1a6a05942fb80090c42216406f40519a1652f461e400f806253d48bb800f225e0124126922d28d245d42ec91790d320144048802d012e084c1148fed1c5e09cc02e88ef0c2a118c22e9243075a3c948b782af05a2020cb714051a9ea45dc8ba8699001e02240b78ad307420142007c049011e02147f694f522ee021c73392c528d20af42de917522f21a6403e808902de01a4058837702f61174007810480fb29540f5802d03920b2c03e80a1041601740f285fb0e5202f411c92748143117450980b103fa350a042cce10122075c0249269010e1cfc0b785bd15d6088405d406995a60da414f40438f6e5b6c0c28ae6807b001c60e803f0995) (q (ReplayFast.packedGroup 5 0x277c00a810118b9006e00283750036001c23183a106d2008c238854b09e9008e010800506ee0c5c1ba804300ee006c003846300220b042cc854900a2125c2608a4c8043001c4f880450036114c0108009187a328c26a80548043001c00289f10052307200dc02100220b04002802d000e27c41c083a3074a011caec818901ca00a4012819f06ea020c4f4805f0046154c0188c3d194600dc224806d00f6006a023c02d0702011a010c235004201dc032856e8043013c0028235005a005c00882bf0582001c4f887370306056c1d082090042307400b800703120394014802513d20dd402f8ab300fe01ba027c381005b00b400882bf0582001402b804f245a09342dd85bd074211a41d1837706d201840d08c030412086419e862480c30e5409a83eb04120cf410c404f805a00141d180110582015c0218077009e005412d8e1b06ee167c0d04059814e01340714057805a00141ba8e1a805b001402380e506ea00b2024c0071839011e003804593e23072020c09b007700141ba82488073101401e40378c3601e2016c05f00520924185802503b64a9420d8054805338841ba89ce804b00941b589ce804b00941b48248804b0da41b6802d018200941b5800d00521b2402f820f016a41fc01f801103022acc686835f011232cc65680fb00d606d44d3402d804a0dac0068369040a083c83f801103020144202402986d60da402f8011041e0e8c185814320fd009601281990146494403b402580ee0204110822e8047017c9658e451565007e00b895c8017002c018400f811e002e005801f0086001c6b488ca8017007c1ed802300160114021800700ea003c497888924860024014830f004a46aa014c075001e065c60e803b119500961838ab3004a3fec002801107460e8415781df227a30741454025869207c4a90401f87b6001c021801f04de01d4007800b004624bc4498839008a22349488889248617b40028ff918ae4a7c01483a307420c1c2a981df2275007e01186990005002e0068043001601a47dd400b83e203c403a800f008a002401183db000e010c86480b5003e00dc0058025035204fc5068795005a2f0a012c04300ea003c01180450012003400390c900820f6c2f283bf111a224c08580f103e2007c01b90c70072428444587eb102200ec0309097216a17fc08e814700ae0122005c04300ea003c01180450012003400390c900820f6c2f283bf111a095c08580f103e2007c01b90c70072428418380b511161fac023800b0ca6001401d80b9212e00942ff8048801701041ed85e5077e222c3f588931022024c00581470d3202642d780498a4a1882023c769218e) (ReplayFast.packedGroup 4 0x2600580090069002e01e801d00420134295803b0045002601e801d000600840058063000e10bc308800907b600a41138bed00362224456888f07861844004804d245a0c7409883071e9e46a48c986a7023e00cc24f401b807a007400180210016018c003842f0c2200241ed8029044e2224026801504ee444430a8005245a0c74098801b222644241d690fa80530054029402180861012001c01d0086000c3db87a90d1e1a340108a2f000e184403f80f308b2029c074809a80431cf40d282508007013400a81730106184418e8771000600843298086804700540454021807a002c00380152255006e15e9269014a009458680150b7a091c08d401580360054003845d00c5007602180768037006c00e8bd7000a00940cd800700420624072817d13d20de41ba805f001230f46518ab309aa01f2010c01d000a001c0128021002a016c1078205001a27a40288038804335a403b401d80360014008803f0052009416082bf07460e8400e80cd071a04bc0a183c5066e1ecc13283b70346063400385f4803b0cac185805e803700141d0804300ee49a42dd935b0022001418e8249009a005400d801d038e038200ec2bf0412086400e817113be527a00dc45906ea039200ac021008200141d1802100220b04002804300ee006c9cd8a53245a))) (q (ReplayFast.packedGroup 3 0x12aca1040118002002400b85308003000c280820d00aa019cac2857911a2207447e801100da0004015847b003100462e984790912045a000c18702824c8c000400b8a620026001805d00da14ac01a877900a9000e01e837506d600245fe82f30746088425d805f0106002c320802f0746002400a8011001603f42b685bd0b8a0dd41b580a905e608849758003000e07640e081cd08be078427783c901a202b2005c36b06ea00245fe83a304420a7c4c884bb00be00541858d41258e14ac39b8a7f024100261ba8003000e0024125922d0b7a004c300806280130124001c0150022000c006907e8007000c004845300b1) (q (ReplayFast.packedGroup 2 0xda4005801106a6094c79c401180020db41b48003001200943f080550742002c39b8007002a06440908d0d0b320d2c9cd80d68017055402f8067025a01b2000c0090006001c00087dd0022002c02a802706ee02ac009837702aa01543ee8007284212b41858259003e150c039401382aa001c072820f003e) (ReplayFast.packedGroup 1 0x1803d0002012a001c00f00ed000600280090a6200040128003000e0054006805506da)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38850 : (runProg 6 (evenMask 217) (s38850,get4 s38850 0) p38850).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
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
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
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
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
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
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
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
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4413 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [35, 42] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [37, 55] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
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
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5902 := (m.poolC false [24] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5950 := (m.poolC false [57] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5981 := (m.poolC false [3, 27] [30] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6481 := (m.poolC false [27, 51] [30] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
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
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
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
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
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
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h28 h40 h48 h76 h84 h86 h88 h92 h94 h98 h103 h104 h106 h112 h116
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s38850 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3375,(R Z6993 u98 98),(R u1 Z3 1)⟩,⟨(R u79 Z752 79),(R Z4340 u103 103),(R Z7843 u116 116),(R u79 Z752 79)⟩,⟨(R (R (R Z1865 u98 98) u104 104) u116 116),(R Z5027 u76 76),(R (R (R Z1865 u98 98) u104 104) u116 116),(R (R (R Z1865 u98 98) u104 104) u116 116)⟩,⟨(R u49 Z2607 49),(R Z5831 u103 103),(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨Z163,Z3617,Z7159,Z163⟩,⟨Z1025,Z4548,Z1025,Z1025⟩,⟨(R u48 (R u40 Z2044 40) 48),(R Z5339 u86 86),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u63 Z2815 63),(R (R Z6186 u28 28) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z349 u103 103),Z3830,(R (R Z7320 u28 28) u92 92),(R Z349 u103 103)⟩,⟨Z1285,(R Z4741 u76 76),Z1285,Z1285⟩,⟨Z2242,(R Z5534 u103 103),Z2242,Z2242⟩,⟨(R u63 Z3019 63),(R Z6552 u98 98),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z588 u28 28),(R Z4086 u76 76),(R (R Z7658 u28 28) u92 92),(R Z588 u28 28)⟩,⟨(R u94 Z1549 94),Z4870,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u48 Z2364 48),Z5722,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3211,(R (R Z6820 u28 28) u92 92),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3455,Z7015,(R u65 Z27 65)⟩,⟨(R u79 Z787 79),Z4388,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1919 u103 103),(R Z5079 u86 86),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2668,Z5930,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z221 65),Z3665,(R (R Z7190 u28 28) u92 92),(R u65 Z221 65)⟩,⟨Z1075,Z4604,Z1075,Z1075⟩,⟨Z2108,(R Z5370 u86 86),Z2108,Z2108⟩,⟨(R u88 Z2900 88),Z6264,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u1 Z420 1),Z3875,Z7368,(R u1 Z420 1)⟩,⟨Z1324,(R Z4785 u86 86),Z1324,Z1324⟩,⟨(R u48 Z2259 48),(R Z5561 u103 103),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3073,Z6625,Z3073,Z3073⟩⟩,⟨⟨(R u79 Z658 79),Z4132,(R (R (R Z7682 u28 28) u92 92) u116 116),(R u79 Z658 79)⟩,⟨(R u94 (R u88 Z1646 88) 94),(R (R Z4905 u76 76) u86 86),(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5753 u103 103),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3241 63),Z6854,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3512,(R (R Z7056 u28 28) u92 92),(R u1 Z44 1)⟩,⟨(R u20 Z878 20),(R Z4442 u106 106),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u40 Z1936 40),Z5147,(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨(R u113 Z2744 113),Z5994,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z263,Z3733,(R (R Z7232 u28 28) u92 92),Z263⟩,⟨(R u88 Z1162 88),(R Z4632 u103 103),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2144,(R Z5389 u86 86),Z2144,Z2144⟩,⟨(R u113 Z2955 113),(R (R Z6402 u28 28) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z472,Z3996,(R Z7448 u98 98),Z472⟩,⟨(R Z1389 u92 92),Z4817,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2319 u47 47),Z5607,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6721 u98 98),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R u94 Z703 94),Z4180,(R Z7747 u98 98),(R u94 Z703 94)⟩,⟨Z1737,(R (R Z4950 u76 76) u86 86),Z1737,Z1737⟩,⟨(R u113 Z2528 113),(R Z5773 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3263 127),Z6911,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3566,(R (R (R Z7115 u28 28) u92 92) u116 116),(R u65 Z115 65)⟩,⟨Z943,Z4492,Z943,Z943⟩,⟨(R Z1975 u98 98),(R Z5173 u106 106),(R Z1975 u98 98),(R Z1975 u98 98)⟩,⟨Z2779,Z6104,Z2779,Z2779⟩⟩,⟨⟨(R Z294 u86 86),Z3769,Z7263,(R Z294 u86 86)⟩,⟨Z1242,(R Z4672 u106 106),Z1242,Z1242⟩,⟨(R Z2212 u47 47),(R Z5411 u86 86),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2990,(R (R Z6472 u28 28) u92 92),Z2990,Z2990⟩⟩,⟨⟨(R u15 Z518 15),Z4040,(R (R (R Z7575 u28 28) u92 92) u116 116),(R u15 Z518 15)⟩,⟨Z1491,Z4849,Z1491,Z1491⟩,⟨Z2348,Z5669,Z2348,Z2348⟩,⟨(R u127 Z3164 127),Z6762,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4286 u86 86) u106 106),(R Z7788 u116 116),(R u15 Z727 15)⟩,⟨Z1822,(R (R Z5005 u76 76) u106 106),Z1822,Z1822⟩,⟨(R u49 Z2545 49),(R Z5799 u106 106),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3297 127),Z6937,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3397,(R (R Z6998 u98 98) u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z757 79),Z4348,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5036 u76 76) u106 106),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u113 Z2634 113),(R Z5841 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3632,(R Z7164 u116 116),(R Z189 u76 76)⟩,⟨Z1038,(R Z4562 u106 106),Z1038,Z1038⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z5345 u86 86) u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u127 Z2837 127),Z6200,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3848,(R (R Z7337 u28 28) u92 92),(R Z374 u24 24)⟩,⟨Z1296,(R Z4748 u76 76),Z1296,Z1296⟩,⟨(R u48 Z2247 48),(R Z5543 u103 103),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u63 Z3037 63),(R Z6568 u98 98),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z618,(R (R Z4096 u76 76) u106 106),(R (R (R Z7664 u28 28) u92 92) u116 116),Z618⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z4876 u103 103) u106 106),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2368,(R Z5729 u103 103),Z2368,Z2368⟩,⟨(R u94 Z3216 94),(R (R Z6825 u28 28) u92 92),(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,Z7029,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4404,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1924,(R Z5085 u86 86),Z1924,Z1924⟩,⟨(R u49 Z2706 49),Z5960,(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3691,Z7196,(R u65 Z232 65)⟩,⟨Z1095,Z4612,Z1095,Z1095⟩,⟨(R Z2130 u106 106),(R (R Z5374 u86 86) u103 103),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u49 Z2921 49),(R (R Z6301 u28 28) u92 92),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3880,Z7394,(R u65 Z437 65)⟩,⟨Z1334,(R Z4790 u86 86),Z1334,Z1334⟩,⟨Z2266,(R Z5567 u106 106),Z2266,Z2266⟩,⟨Z3085,Z6672,Z3085,Z3085⟩⟩,⟨⟨Z671,Z4148,(R (R (R Z7686 u28 28) u92 92) u116 116),Z671⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z4914 u76 76) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u48 (R Z2477 u47 47) 48),Z5759,(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨(R u127 Z3250 127),(R Z6881 u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3528,Z7067,(R u65 Z64 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4460,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨Z1941,Z5152,Z1941,Z1941⟩,⟨Z2755,(R Z6018 u116 116),Z2755,Z2755⟩⟩,⟨⟨Z269,Z3741,(R (R Z7236 u28 28) u92 92),Z269⟩,⟨(R u88 Z1216 88),(R Z4644 u103 103),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2148,(R (R Z5395 u86 86) u103 103),Z2148,Z2148⟩,⟨Z2965,Z6428,Z2965,Z2965⟩⟩,⟨⟨Z483,Z4008,(R Z7458 u116 116),Z483⟩,⟨Z1447,Z4821,Z1447,Z1447⟩,⟨Z2329,Z5614,Z2329,Z2329⟩,⟨(R u63 Z3125 63),Z6735,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u94 Z707 94),(R Z4258 u86 86),(R Z7758 u98 98),(R u94 Z707 94)⟩,⟨Z1788,(R Z4970 u76 76),Z1788,Z1788⟩,⟨(R u113 Z2532 113),Z5780,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z6915,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3578,(R Z7131 u98 98),(R u65 Z126 65)⟩,⟨(R Z964 u84 84),Z4514,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u40 Z1981 40),Z5184,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨Z2790,(R (R Z6124 u28 28) u92 92),Z2790,Z2790⟩⟩,⟨⟨(R Z299 u86 86),Z3793,(R Z7280 u116 116),(R Z299 u86 86)⟩,⟨Z1259,Z4692,Z1259,Z1259⟩,⟨Z2219,Z5429,Z2219,Z2219⟩,⟨Z2998,(R (R Z6478 u28 28) u92 92),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z550 79),Z4048,Z7629,(R u79 Z550 79)⟩,⟨(R u94 Z1527 94),Z4856,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u48 Z2352 48),Z5700,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3177,Z6770,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z738 15),(R Z4302 u86 86),Z7803,(R u15 Z738 15)⟩,⟨Z1826,(R (R Z5013 u76 76) u103 103),Z1826,Z1826⟩,⟨(R u49 Z2549 49),Z5805,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,(R (R Z6959 u28 28) u92 92),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3420,(R Z7006 u116 116),(R u65 Z19 65)⟩,⟨(R u48 (R u15 Z762 15) 48),Z4360,(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1885,(R (R Z5041 u76 76) u106 106),Z1885,Z1885⟩,⟨Z2652,(R Z5850 u106 106),Z2652,Z2652⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3639,Z7169,(R (R Z193 u76 76) u84 84)⟩,⟨Z1049,Z4580,Z1049,Z1049⟩,⟨Z2086,(R (R Z5356 u86 86) u106 106),Z2086,Z2086⟩,⟨(R Z2855 u103 103),Z6220,(R Z2855 u103 103),(R Z2855 u103 103)⟩⟩,⟨⟨Z390,Z3860,(R (R Z7341 u28 28) u92 92),Z390⟩,⟨(R (R Z1309 u28 28) u30 30),Z4758,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨Z2251,Z5549,Z2251,Z2251⟩,⟨(R u127 Z3051 127),Z6588,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4110 u76 76),(R (R Z7674 u28 28) u92 92),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z4882 u103 103),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2384,(R Z5733 u106 106),Z2384,Z2384⟩,⟨Z3220,(R Z6839 u98 98),Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,(R Z7035 u116 116),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4420,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z1928 40),(R Z5108 u106 106),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨(R u49 Z2719 49),Z5972,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3704,Z7200,(R u65 Z239 65)⟩,⟨Z1148,Z4618,Z1148,Z1148⟩,⟨Z2135,(R Z5380 u86 86),Z2135,Z2135⟩,⟨(R u49 Z2930 49),Z6314,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z447 65),Z3886,(R (R Z7425 u28 28) u92 92),(R u65 Z447 65)⟩,⟨(R Z1363 u28 28),(R Z4797 u86 86),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5574,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R Z3095 u28 28),Z6700,(R Z3095 u28 28),(R Z3095 u28 28)⟩⟩,⟨⟨Z689,(R Z4158 u103 103),(R Z7737 u98 98),Z689⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z4941 u76 76) u86 86),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2515 49),(R Z5763 u103 103),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3254 127),(R Z6891 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨Z88,Z3539,(R (R Z7095 u28 28) u92 92),Z88⟩,⟨(R Z915 u86 86),Z4470,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1958,(R Z5158 u106 106),Z1958,Z1958⟩,⟨Z2767,Z6032,Z2767,Z2767⟩⟩,⟨⟨Z273,Z3759,(R Z7252 u98 98),Z273⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4652 u106 106),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2152,(R (R Z5400 u86 86) u106 106),Z2152,Z2152⟩,⟨Z2977,Z6448,Z2977,Z2977⟩⟩,⟨⟨(R Z506 u76 76),(R Z4018 u103 103),Z7485,(R Z506 u76 76)⟩,⟨(R Z1471 u30 30),Z4827,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2339,Z5622,Z2339,Z2339⟩,⟨(R u63 Z3139 63),Z6744,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u94 Z711 94),(R Z4272 u86 86),(R Z7765 u98 98),(R u94 Z711 94)⟩,⟨(R Z1812 u103 103),(R Z4977 u76 76),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u113 Z2536 113),(R (R Z5789 u103 103) u106 106),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3271 63),(R Z6922 u98 98),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3593,(R Z7136 u98 98),(R u65 Z130 65)⟩,⟨Z969,(R Z4522 u103 103),Z969,Z969⟩,⟨(R u48 (R u40 Z2032 40) 48),(R Z5317 u86 86),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨Z2800,Z6148,Z2800,Z2800⟩⟩,⟨⟨(R u15 Z317 15),Z3811,(R Z7287 u116 116),(R u15 Z317 15)⟩,⟨Z1264,Z4708,Z1264,Z1264⟩,⟨Z2229,(R Z5465 u103 103),Z2229,Z2229⟩,⟨Z3009,(R (R (R Z6484 u28 28) u92 92) u116 116),Z3009,Z3009⟩⟩,⟨⟨(R u79 Z557 79),(R Z4062 u76 76),(R (R (R Z7647 u28 28) u92 92) u98 98),(R u79 Z557 79)⟩,⟨(R u94 Z1533 94),(R Z4860 u103 103),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2356,(R Z5710 u106 106),Z2356,Z2356⟩,⟨Z3198,Z6777,Z3198,Z3198⟩⟩,⟨⟨(R u79 Z744 79),Z4318,Z7811,(R u79 Z744 79)⟩,⟨(R u40 Z1831 40),(R Z5018 u76 76),(R u40 Z1831 40),(R u40 Z1831 40)⟩,⟨(R u113 Z2574 113),Z5815,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3324,(R (R Z6974 u28 28) u92 92),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,Z7011,(R u65 Z23 65)⟩,⟨(R u15 Z766 15),Z4370,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1905,(R Z5055 u76 76),Z1905,Z1905⟩,⟨(R u20 Z2660 20),Z5872,(R u20 Z2660 20),(R u20 Z2660 20)⟩⟩,⟨⟨(R u1 Z200 1),Z3645,Z7179,(R u1 Z200 1)⟩,⟨(R Z1070 u86 86),(R Z4592 u103 103),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2099,(R (R Z5365 u86 86) u103 103),Z2099,Z2099⟩,⟨(R u40 Z2871 40),(R (R Z6245 u28 28) u92 92),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨(R Z401 u104 104),Z3866,(R Z7357 u98 98),(R Z401 u104 104)⟩,⟨(R u94 Z1320 94),Z4763,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u48 Z2255 48),Z5556,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u127 Z3062 127),Z6608,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4120 u76 76),(R (R Z7678 u28 28) u92 92),(R u79 Z647 79)⟩,⟨Z1606,(R Z4888 u106 106),Z1606,Z1606⟩,⟨(R (R Z2397 u106 106) u112 112),Z5742,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3224,(R Z6846 u98 98),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3496,Z7047,(R u1 Z40 1)⟩,⟨Z864,Z4428,Z864,Z864⟩,⟨Z1932,Z5139,Z1932,Z1932⟩,⟨(R u113 Z2733 113),(R (R Z5982 u28 28) u92 92),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z255,Z3718,(R Z7224 u116 116),Z255⟩,⟨(R u88 Z1156 88),(R (R Z4624 u103 103) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2140,(R Z5384 u86 86),Z2140,Z2140⟩,⟨(R u113 Z2946 113),Z6336,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z455,Z3980,(R (R Z7430 u28 28) u92 92),Z455⟩,⟨Z1382,(R Z4806 u106 106),Z1382,Z1382⟩,⟨Z2295,Z5586,Z2295,Z2295⟩,⟨Z3109,Z6714,Z3109,Z3109⟩⟩,⟨⟨(R Z695 u30 30),Z4168,(R Z7742 u98 98),(R Z695 u30 30)⟩,⟨Z1733,(R (R (R Z4945 u76 76) u86 86) u106 106),Z1733,Z1733⟩,⟨(R u49 Z2524 49),(R Z5768 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3258 127),Z6902,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3559,(R (R Z7110 u28 28) u92 92),(R u1 Z100 1)⟩,⟨(R u20 Z924 20),Z4480,(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R (R Z1971 u98 98) u104 104),Z5164,(R (R Z1971 u98 98) u104 104),(R (R Z1971 u98 98) u104 104)⟩,⟨Z2774,(R Z6064 u98 98),Z2774,Z2774⟩⟩,⟨⟨Z284,Z3763,(R Z7256 u98 98),Z284⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z4662 u106 106),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2156,(R Z5405 u86 86),Z2156,Z2156⟩,⟨Z2984,(R (R Z6460 u28 28) u92 92),Z2984,Z2984⟩⟩,⟨⟨(R Z510 u106 106),Z4028,(R (R Z7570 u28 28) u92 92),(R Z510 u106 106)⟩,⟨(R u94 Z1481 94),(R Z4841 u103 103),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2343,Z5660,Z2343,Z2343⟩,⟨(R u127 Z3153 127),(R (R Z6752 u28 28) u92 92),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u94 Z716 94),(R Z4278 u86 86),Z7770,(R u94 Z716 94)⟩,⟨(R Z1817 u103 103),(R Z4992 u76 76),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2541,(R Z5794 u103 103),Z2541,Z2541⟩,⟨(R u127 Z3291 127),Z6930,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3613,Z7146,(R u20 Z155 20)⟩,⟨(R u20 Z986 20),Z4532,(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R (R Z5333 u86 86) u106 106),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨(R Z2804 u86 86),Z6168,(R Z2804 u86 86),(R Z2804 u86 86)⟩⟩,⟨⟨(R u79 Z331 79),Z3817,Z7292,(R u79 Z331 79)⟩,⟨Z1274,(R Z4733 u76 76),Z1274,Z1274⟩,⟨Z2237,(R (R Z5481 u103 103) u106 106),Z2237,Z2237⟩,⟨(R Z3015 u106 106),(R (R Z6492 u28 28) u92 92),(R Z3015 u106 106),(R Z3015 u106 106)⟩⟩,⟨⟨Z576,(R Z4072 u76 76),(R (R (R Z7651 u28 28) u92 92) u98 98),Z576⟩,⟨(R u94 Z1542 94),Z4866,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u48 Z2360 48),Z5716,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R Z3202 u30 30),(R (R Z6806 u28 28) u92 92),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z748 79),Z4328,Z7833,(R u79 Z748 79)⟩,⟨(R u40 Z1835 40),(R (R Z5022 u76 76) u106 106),(R u40 Z1835 40),(R u40 Z1835 40)⟩,⟨(R u49 Z2595 49),(R (R Z5820 u103 103) u106 106),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3352,(R (R (R Z6979 u28 28) u92 92) u116 116),Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3378,(R Z6995 u98 98),(R u1 Z4 1)⟩,⟨(R u79 Z753 79),(R Z4342 u106 106),Z7845,(R u79 Z753 79)⟩,⟨(R (R Z1866 u98 98) u104 104),(R Z5028 u76 76),(R (R Z1866 u98 98) u104 104),(R (R Z1866 u98 98) u104 104)⟩,⟨(R u49 Z2610 49),(R Z5835 u103 103),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨Z174,Z3618,(R Z7160 u116 116),Z174⟩,⟨Z1027,Z4552,Z1027,Z1027⟩,⟨(R u48 (R u40 Z2045 40) 48),(R Z5341 u86 86),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u63 Z2826 63),(R (R Z6188 u28 28) u92 92),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z353,Z3832,(R (R (R Z7333 u28 28) u92 92) u98 98),Z353⟩,⟨Z1286,(R Z4742 u76 76),Z1286,Z1286⟩,⟨(R u48 Z2243 48),(R Z5535 u106 106),(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u63 Z3023 63),(R Z6556 u98 98),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z589 u28 28),(R Z4088 u76 76),(R (R Z7659 u28 28) u92 92),(R Z589 u28 28)⟩,⟨(R u94 (R Z1550 u86 86) 94),Z4873,(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨Z2365,Z5723,Z2365,Z2365⟩,⟨(R u94 Z3212 94),(R (R Z6821 u28 28) u92 92),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3456,Z7026,(R u65 Z28 65)⟩,⟨(R u79 Z792 79),(R Z4390 u103 103),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1920 u103 103),(R (R Z5080 u86 86) u103 103),(R Z1920 u103 103),(R Z1920 u103 103)⟩,⟨Z2700,Z5950,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z225 65),Z3668,(R Z7192 u98 98),(R u65 Z225 65)⟩,⟨Z1082,Z4609,Z1082,Z1082⟩,⟨Z2121,(R Z5371 u86 86),Z2121,Z2121⟩,⟨(R (R Z2906 u104 104) u116 116),Z6280,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z423 1),Z3876,(R Z7374 u116 116),(R u1 Z423 1)⟩,⟨(R u94 Z1331 94),(R Z4786 u86 86),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u48 Z2260 48),(R Z5563 u103 103),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3079,Z6628,Z3079,Z3079⟩⟩,⟨⟨(R u79 Z659 79),Z4136,(R (R Z7683 u28 28) u92 92),(R u79 Z659 79)⟩,⟨(R u94 (R u88 Z1647 88) 94),(R Z4910 u76 76),(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5754 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 (R Z3247 u47 47) 63),Z6861,(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3517,(R Z7058 u98 98),(R u1 Z45 1)⟩,⟨(R u20 Z879 20),(R Z4444 u106 106),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u40 Z1937 40),Z5148,(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨(R u113 Z2745 113),Z5996,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z264,Z3735,(R (R Z7233 u28 28) u92 92),Z264⟩,⟨Z1167,(R Z4638 u103 103),Z1167,Z1167⟩,⟨Z2145,(R (R (R Z5390 u86 86) u103 103) u106 106),Z2145,Z2145⟩,⟨(R u113 Z2956 113),(R (R Z6404 u28 28) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z475,Z4000,(R (R Z7450 u98 98) u116 116),Z475⟩,⟨(R Z1390 u92 92),(R Z4818 u103 103),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2326,Z5608,Z2326,Z2326⟩,⟨(R (R Z3122 u92 92) u116 116),Z6722,(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨Z704,Z4184,(R Z7754 u98 98),Z704⟩,⟨Z1765,(R (R Z4951 u76 76) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2529 113),Z5774,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3264,Z6912,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3572,(R (R Z7116 u28 28) u92 92),(R u65 Z116 65)⟩,⟨Z960,Z4496,Z960,Z960⟩,⟨(R (R Z1976 u98 98) u104 104),(R Z5175 u106 106),(R (R Z1976 u98 98) u104 104),(R (R Z1976 u98 98) u104 104)⟩,⟨Z2781,Z6108,Z2781,Z2781⟩⟩,⟨⟨(R Z296 u86 86),Z3771,(R Z7269 u116 116),(R Z296 u86 86)⟩,⟨Z1248,Z4676,Z1248,Z1248⟩,⟨(R Z2214 u47 47),(R Z5415 u86 86),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2991,(R (R Z6473 u28 28) u92 92),Z2991,Z2991⟩⟩,⟨⟨(R u15 Z519 15),Z4042,(R (R Z7576 u28 28) u92 92),(R u15 Z519 15)⟩,⟨Z1492,Z4850,Z1492,Z1492⟩,⟨(R u48 Z2349 48),(R Z5673 u106 106),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3165 127),Z6763,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4288 u86 86) u106 106),Z7792,(R u15 Z731 15)⟩,⟨(R u40 Z1823 40),(R Z5009 u76 76),(R u40 Z1823 40),(R u40 Z1823 40)⟩,⟨(R u49 Z2546 49),(R Z5800 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3299 127),Z6941,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3412,(R Z6999 u98 98),(R u1 Z12 1)⟩,⟨(R u15 Z759 15),Z4350,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R Z5037 u76 76) u106 106),(R (R (R Z1870 u98 98) u104 104) u116 116),(R (R (R Z1870 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2635 113),(R Z5844 u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3633,Z7166,(R Z190 u84 84)⟩,⟨Z1044,(R Z4564 u106 106),Z1044,Z1044⟩,⟨(R u40 Z2053 40),(R Z5346 u86 86),(R u40 Z2053 40),(R u40 Z2053 40)⟩,⟨(R u127 Z2841 127),Z6204,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z380,Z3849,(R (R Z7338 u28 28) u92 92),Z380⟩,⟨Z1297,(R Z4750 u76 76),Z1297,Z1297⟩,⟨(R u48 Z2248 48),(R Z5544 u106 106),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u127 Z3045 127),Z6572,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4098 u76 76),(R (R Z7665 u28 28) u92 92),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4878 u103 103),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2373,(R Z5730 u103 103),Z2373,Z2373⟩,⟨Z3217,(R (R (R Z6826 u28 28) u92 92) u116 116),Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,Z7030,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4410,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u40 Z1925 40),(R Z5087 u86 86),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨(R u49 Z2707 49),Z5964,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3696,Z7197,(R u65 Z233 65)⟩,⟨(R (R Z1097 u24 24) u30 30),Z4614,(R (R Z1097 u24 24) u30 30),(R (R Z1097 u24 24) u30 30)⟩,⟨(R Z2131 u106 106),(R (R Z5375 u86 86) u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u49 Z2926 49),(R (R Z6302 u28 28) u92 92),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3881,(R Z7395 u116 116),(R u65 Z440 65)⟩,⟨(R Z1338 u92 92),(R (R Z4791 u86 86) u103 103),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2276,(R Z5569 u106 106),Z2276,Z2276⟩,⟨Z3088,Z6676,Z3088,Z3088⟩⟩,⟨⟨Z676,Z4150,(R (R Z7687 u28 28) u92 92),Z676⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z4918 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2509 49),Z5760,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3251 127),(R Z6882 u116 116),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3533,Z7069,(R u65 Z66 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4462,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨Z1942,Z5154,Z1942,Z1942⟩,⟨Z2757,Z6022,Z2757,Z2757⟩⟩,⟨⟨Z270,Z3746,(R (R Z7237 u28 28) u92 92),Z270⟩,⟨(R u88 Z1217 88),(R Z4646 u103 103),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2149,(R (R Z5396 u86 86) u103 103),Z2149,Z2149⟩,⟨Z2966,Z6432,Z2966,Z2966⟩⟩,⟨⟨Z484,Z4012,Z7459,Z484⟩,⟨Z1464,Z4823,Z1464,Z1464⟩,⟨Z2330,Z5616,Z2330,Z2330⟩,⟨(R u63 Z3127 63),(R (R Z6736 u28 28) u92 92),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z708,(R Z4262 u86 86),(R Z7759 u98 98),Z708⟩,⟨Z1789,(R (R Z4972 u76 76) u106 106),Z1789,Z1789⟩,⟨(R u113 Z2533 113),Z5786,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3268 63),Z6916,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3579,(R Z7132 u98 98),(R u65 Z127 65)⟩,⟨(R Z965 u84 84),Z4516,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u40 Z1983 40),Z5186,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨Z2791,(R Z6132 u98 98),Z2791,Z2791⟩⟩,⟨⟨(R u15 Z308 15),Z3794,Z7282,(R u15 Z308 15)⟩,⟨Z1260,Z4698,Z1260,Z1260⟩,⟨Z2223,(R Z5457 u106 106),Z2223,Z2223⟩,⟨Z3002,(R (R Z6480 u28 28) u92 92),Z3002,Z3002⟩⟩,⟨⟨(R u79 Z551 79),(R Z4052 u76 76),(R (R (R Z7643 u28 28) u92 92) u98 98),(R u79 Z551 79)⟩,⟨(R u94 Z1529 94),Z4857,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2353,Z5706,Z2353,Z2353⟩,⟨Z3182,Z6774,Z3182,Z3182⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4306 u86 86),Z7804,(R (R u15 Z741 15) u47 47)⟩,⟨Z1828,(R (R Z5014 u76 76) u106 106),Z1828,Z1828⟩,⟨(R u49 Z2550 49),Z5808,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3320,(R Z6961 u98 98),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,Z7007,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),Z4362,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1893,(R Z5044 u76 76),Z1893,Z1893⟩,⟨(R u20 Z2654 20),(R Z5851 u106 106),(R u20 Z2654 20),(R u20 Z2654 20)⟩⟩,⟨⟨Z194,Z3641,(R Z7171 u116 116),Z194⟩,⟨Z1063,Z4582,Z1063,Z1063⟩,⟨Z2089,(R Z5360 u86 86),Z2089,Z2089⟩,⟨Z2859,(R Z6222 u116 116),Z2859,Z2859⟩⟩,⟨⟨(R u88 Z391 88),Z3861,(R (R Z7342 u28 28) u92 92),(R u88 Z391 88)⟩,⟨(R (R Z1310 u28 28) u30 30),Z4759,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2252,(R Z5551 u103 103),Z2252,Z2252⟩,⟨(R u127 Z3056 127),(R Z6590 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4112 u76 76),(R (R (R Z7675 u28 28) u92 92) u116 116),(R u15 Z634 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z4884 u106 106),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2394,(R Z5735 u106 106),Z2394,Z2394⟩,⟨(R u94 Z3221 94),(R Z6842 u98 98),(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3489,Z7038,(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4422,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1929,Z5112,Z1929,Z1929⟩,⟨(R u113 Z2727 113),Z5978,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z244,Z3706,Z7201,Z244⟩,⟨(R Z1150 u24 24),Z4620,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2137,(R Z5381 u86 86),Z2137,Z2137⟩,⟨(R u49 Z2932 49),Z6320,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z449 65),(R Z3911 u86 86),(R (R Z7426 u28 28) u92 92),(R u65 Z449 65)⟩,⟨(R Z1364 u28 28),(R Z4798 u86 86),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2292 u76 76) u106 106),Z5578,(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R Z3096 u28 28),(R Z6702 u116 116),(R Z3096 u28 28),(R Z3096 u28 28)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4160 u103 103),(R (R Z7738 u98 98) u116 116),(R Z692 u30 30)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z4942 u76 76) u86 86),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2518 49),(R Z5765 u103 103),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3255 127),Z6895,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3540,(R Z7097 u98 98),(R u1 Z89 1)⟩,⟨Z917,Z4472,Z917,Z917⟩,⟨Z1959,Z5160,Z1959,Z1959⟩,⟨Z2768,Z6036,Z2768,Z2768⟩⟩,⟨⟨Z275,Z3760,(R Z7253 u98 98),Z275⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4654 u106 106),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2153,(R (R Z5401 u86 86) u106 106),Z2153,Z2153⟩,⟨Z2978,(R (R (R Z6453 u28 28) u92 92) u98 98),Z2978,Z2978⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4020 u103 103),(R Z7486 u116 116),(R (R Z507 u76 76) u106 106)⟩,⟨(R u94 Z1478 94),Z4828,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2340,(R Z5629 u103 103),Z2340,Z2340⟩,⟨(R u63 Z3140 63),Z6747,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u94 Z713 94),(R Z4274 u86 86),(R (R Z7766 u98 98) u116 116),(R u94 Z713 94)⟩,⟨(R Z1813 u103 103),(R Z4978 u76 76),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u113 Z2537 113),(R Z5790 u103 103),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z6923,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩⟩,⟨⟨⟨Z139,Z3594,Z7139,Z139⟩,⟨(R u20 Z973 20),(R Z4524 u103 103),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u40 Z2034 40),(R Z5318 u86 86),(R u40 Z2034 40),(R u40 Z2034 40)⟩,⟨(R Z2801 u86 86),Z6152,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z318 15),Z3813,Z7288,(R u15 Z318 15)⟩,⟨Z1265,Z4724,Z1265,Z1265⟩,⟨Z2230,Z5470,Z2230,Z2230⟩,⟨(R Z3012 u106 106),(R (R Z6485 u28 28) u92 92),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4064 u76 76),(R (R (R Z7648 u28 28) u92 92) u98 98),(R Z562 u76 76)⟩,⟨(R u94 Z1536 94),(R Z4861 u106 106),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2357,Z5711,Z2357,Z2357⟩,⟨(R Z3199 u30 30),(R (R Z6781 u28 28) u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u79 Z745 79),Z4320,Z7814,(R u79 Z745 79)⟩,⟨Z1832,(R Z5019 u76 76),Z1832,Z1832⟩,⟨(R u113 Z2576 113),Z5816,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3325,(R (R Z6976 u28 28) u92 92),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,Z7012,(R u65 Z24 65)⟩,⟨(R u48 (R u15 Z767 15) 48),Z4372,(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨Z1906,(R Z5074 u86 86),Z1906,Z1906⟩,⟨(R u20 Z2665 20),Z5886,(R u20 Z2665 20),(R u20 Z2665 20)⟩⟩,⟨⟨(R u1 Z201 1),Z3649,Z7180,(R u1 Z201 1)⟩,⟨(R Z1071 u86 86),(R Z4593 u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2104,(R (R Z5366 u86 86) u106 106),Z2104,Z2104⟩,⟨(R u40 Z2876 40),(R (R Z6246 u28 28) u92 92),(R u40 Z2876 40),(R u40 Z2876 40)⟩⟩,⟨⟨Z406,Z3868,(R (R Z7359 u98 98) u116 116),Z406⟩,⟨(R u94 Z1321 94),Z4765,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2256,Z5557,Z2256,Z2256⟩,⟨(R u127 Z3063 127),Z6616,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4126 u86 86),(R (R (R Z7679 u28 28) u92 92) u116 116),(R u79 Z648 79)⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z4897,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨(R Z2398 u112 112),Z5746,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3232 63),(R Z6847 u98 98),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3498,Z7049,(R u1 Z41 1)⟩,⟨(R u20 Z875 20),Z4432,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨Z1933,(R Z5141 u106 106),Z1933,Z1933⟩,⟨(R u113 Z2738 113),(R (R Z5984 u28 28) u92 92),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z259,Z3719,(R (R (R Z7228 u28 28) u92 92) u98 98),Z259⟩,⟨(R u88 Z1158 88),(R Z4626 u103 103),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2141,(R Z5385 u86 86),Z2141,Z2141⟩,⟨(R u113 Z2947 113),(R Z6338 u116 116),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z459,(R Z3986 u86 86),(R (R (R Z7431 u28 28) u92 92) u116 116),Z459⟩,⟨Z1383,Z4814,Z1383,Z1383⟩,⟨Z2300,(R Z5600 u103 103),Z2300,Z2300⟩,⟨(R Z3118 u116 116),Z6715,(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨(R Z696 u30 30),Z4170,(R Z7743 u98 98),(R Z696 u30 30)⟩,⟨Z1734,(R (R Z4946 u76 76) u86 86),Z1734,Z1734⟩,⟨(R u113 Z2525 113),(R Z5769 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3259 127),(R (R Z6905 u28 28) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3560,(R (R Z7112 u28 28) u92 92),(R u1 Z101 1)⟩,⟨(R u20 Z925 20),(R Z4482 u103 103),(R u20 Z925 20),(R u20 Z925 20)⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R Z5165 u103 103) u106 106),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨Z2776,Z6072,Z2776,Z2776⟩⟩,⟨⟨Z286,Z3764,Z7257,Z286⟩,⟨Z1235,(R Z4664 u106 106),Z1235,Z1235⟩,⟨Z2159,(R Z5406 u86 86),Z2159,Z2159⟩,⟨Z2986,(R (R Z6462 u28 28) u92 92),Z2986,Z2986⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4030,(R (R Z7572 u28 28) u92 92),(R (R Z511 u76 76) u106 106)⟩,⟨(R u94 Z1482 94),(R Z4842 u106 106),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨Z2344,Z5663,Z2344,Z2344⟩,⟨(R u127 Z3154 127),Z6755,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u94 Z717 94),(R Z4279 u86 86),Z7774,(R u94 Z717 94)⟩,⟨Z1818,(R Z5002 u76 76),Z1818,Z1818⟩,⟨(R u49 Z2542 49),(R Z5795 u103 103),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3292 127),Z6931,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3614,Z7148,(R u20 Z158 20)⟩,⟨(R (R (R u20 Z991 20) u24 24) u28 28),Z4536,(R (R (R u20 Z991 20) u24 24) u28 28),(R (R (R u20 Z991 20) u24 24) u28 28)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5335 u86 86),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨(R Z2805 u86 86),Z6176,(R Z2805 u86 86),(R Z2805 u86 86)⟩⟩,⟨⟨(R u79 Z334 79),Z3820,(R (R Z7295 u28 28) u92 92),(R u79 Z334 79)⟩,⟨Z1277,(R (R Z4735 u76 76) u86 86),Z1277,Z1277⟩,⟨Z2238,(R Z5491 u106 106),Z2238,Z2238⟩,⟨(R Z3016 u106 106),(R Z6536 u98 98),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨Z580,(R Z4076 u76 76),(R (R Z7652 u28 28) u92 92),Z580⟩,⟨(R u94 Z1545 94),Z4867,(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u48 Z2361 48),(R Z5717 u103 103),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R Z3203 u30 30),Z6812,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z749 79),Z4332,Z7836,(R u79 Z749 79)⟩,⟨(R u40 Z1837 40),(R Z5023 u76 76),(R u40 Z1837 40),(R u40 Z1837 40)⟩,⟨(R u49 Z2596 49),(R (R Z5821 u103 103) u106 106),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3359,(R (R Z6980 u28 28) u92 92),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3380,(R Z6996 u98 98),(R u1 Z7 1)⟩,⟨(R u79 Z754 79),(R Z4344 u106 106),Z7851,(R u79 Z754 79)⟩,⟨(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z5029 u76 76) u103 103) u106 106),(R (R (R Z1867 u98 98) u104 104) u116 116),(R (R (R Z1867 u98 98) u104 104) u116 116)⟩,⟨(R u113 Z2632 113),(R Z5836 u103 103),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨Z180,Z3619,Z7162,Z180⟩,⟨Z1031,(R Z4558 u103 103),Z1031,Z1031⟩,⟨(R u48 (R u40 Z2047 40) 48),(R Z5342 u86 86),(R u48 (R u40 Z2047 40) 48),(R u48 (R u40 Z2047 40) 48)⟩,⟨Z2829,(R Z6194 u98 98),Z2829,Z2829⟩⟩,⟨⟨(R u40 Z366 40),Z3842,(R (R Z7334 u28 28) u92 92),(R u40 Z366 40)⟩,⟨Z1287,(R (R Z4743 u76 76) u103 103),Z1287,Z1287⟩,⟨Z2245,Z5540,Z2245,Z2245⟩,⟨(R u63 Z3024 63),(R (R Z6558 u98 98) u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z590 u28 28),(R (R Z4090 u76 76) u103 103),(R (R Z7662 u28 28) u92 92),(R Z590 u28 28)⟩,⟨(R u94 (R Z1551 u86 86) 94),Z4874,(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨Z2366,Z5724,Z2366,Z2366⟩,⟨(R u94 Z3213 94),(R (R Z6823 u28 28) u92 92),(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,Z7027,(R u65 Z29 65)⟩,⟨(R (R Z810 u76 76) u112 112),(R Z4392 u103 103),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1922,(R (R Z5081 u86 86) u106 106),Z1922,Z1922⟩,⟨(R u49 Z2701 49),Z5954,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3686,Z7193,(R u65 Z226 65)⟩,⟨Z1083,Z4610,Z1083,Z1083⟩,⟨Z2122,(R Z5372 u86 86),Z2122,Z2122⟩,⟨Z2912,Z6288,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z426 1),Z3878,Z7387,(R u1 Z426 1)⟩,⟨(R u94 Z1332 94),(R Z4788 u86 86),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u48 Z2261 48),(R Z5564 u103 103),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3082,Z6660,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z660 79),Z4140,(R (R Z7684 u28 28) u92 92),(R u79 Z660 79)⟩,⟨Z1659,(R Z4911 u76 76),Z1659,Z1659⟩,⟨(R u48 (R u40 Z2465 40) 48),Z5755,(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3248 127),Z6873,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3524,Z7062,(R u65 Z62 65)⟩,⟨Z889,Z4448,Z889,Z889⟩,⟨(R u40 Z1939 40),(R Z5149 u103 103),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2750,Z5998,Z2750,Z2750⟩⟩,⟨⟨Z267,Z3737,(R (R Z7234 u28 28) u92 92),Z267⟩,⟨Z1174,(R Z4640 u103 103),Z1174,Z1174⟩,⟨Z2146,(R (R Z5392 u86 86) u103 103),Z2146,Z2146⟩,⟨(R u113 Z2958 113),(R Z6412 u98 98),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z478,Z4002,(R Z7451 u98 98),Z478⟩,⟨(R Z1392 u92 92),(R Z4819 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2327,(R Z5609 u103 103),Z2327,Z2327⟩,⟨(R (R Z3123 u92 92) u116 116),Z6723,(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R u94 Z705 94),Z4188,(R Z7755 u98 98),(R u94 Z705 94)⟩,⟨Z1783,(R Z4968 u76 76),Z1783,Z1783⟩,⟨(R u113 Z2530 113),Z5776,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3265 63),Z6913,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,(R (R Z7117 u28 28) u92 92),(R u65 Z117 65)⟩,⟨Z961,Z4508,Z961,Z961⟩,⟨(R u40 Z1978 40),(R Z5176 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z2782,Z6112,Z2782,Z2782⟩⟩,⟨⟨(R Z297 u86 86),Z3773,Z7270,(R Z297 u86 86)⟩,⟨Z1256,Z4684,Z1256,Z1256⟩,⟨Z2217,(R Z5416 u86 86),Z2217,Z2217⟩,⟨Z2992,(R (R Z6474 u28 28) u92 92),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z525 15),Z4044,(R (R Z7577 u28 28) u92 92),(R u15 Z525 15)⟩,⟨Z1493,(R Z4851 u103 103),Z1493,Z1493⟩,⟨(R u48 Z2350 48),(R (R Z5680 u103 103) u106 106),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3166 127),(R (R Z6767 u28 28) u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4290 u86 86),Z7793,(R u15 Z732 15)⟩,⟨(R u40 Z1824 40),(R Z5010 u76 76),(R u40 Z1824 40),(R u40 Z1824 40)⟩,⟨(R u49 Z2547 49),(R Z5801 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R Z3316 u112 112),Z6942,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3415,(R Z7000 u98 98),(R u1 Z14 1)⟩,⟨(R u15 Z760 15),Z4352,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1871,(R (R Z5039 u76 76) u106 106),Z1871,Z1871⟩,⟨(R u113 Z2636 113),(R Z5845 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3635,(R Z7167 u116 116),(R (R Z191 u76 76) u84 84)⟩,⟨Z1046,Z4565,Z1046,Z1046⟩,⟨Z2083,(R Z5349 u86 86),Z2083,Z2083⟩,⟨(R u127 Z2847 127),Z6212,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u88 Z382 88),Z3854,(R (R Z7339 u28 28) u92 92),(R u88 Z382 88)⟩,⟨Z1298,(R Z4752 u86 86),Z1298,Z1298⟩,⟨(R u48 Z2249 48),Z5545,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u127 Z3049 127),Z6580,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4100 u76 76),(R (R Z7666 u28 28) u92 92),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z4880 u103 103),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2382,(R Z5731 u103 103),Z2382,Z2382⟩,⟨(R u94 Z3218 94),(R (R Z6827 u28 28) u92 92),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3465,Z7032,(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4413,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u40 Z1926 40),Z5104,(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨(R u49 Z2712 49),Z5968,(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3697,Z7198,(R u65 Z237 65)⟩,⟨(R (R Z1098 u24 24) u30 30),Z4616,(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨(R Z2133 u106 106),(R Z5377 u86 86),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u49 Z2927 49),(R (R Z6304 u28 28) u92 92),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3882,(R (R Z7411 u28 28) u92 92),(R u65 Z441 65)⟩,⟨Z1341,(R (R Z4792 u86 86) u106 106),Z1341,Z1341⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z5570 u106 106),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R Z3093 u28 28),Z6688,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z678,Z4152,(R Z7735 u98 98),Z678⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z4920 u76 76),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2510 49),(R (R Z5761 u103 103) u106 106),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3252 127),Z6884,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3534,(R (R Z7070 u28 28) u92 92),(R u65 Z67 65)⟩,⟨(R (R Z913 u84 84) u86 86),Z4466,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨Z1943,Z5156,Z1943,Z1943⟩,⟨Z2762,Z6024,Z2762,Z2762⟩⟩,⟨⟨Z271,Z3756,(R Z7248 u98 98),Z271⟩,⟨(R u88 Z1218 88),(R Z4648 u103 103),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2150,(R (R Z5397 u86 86) u106 106),Z2150,Z2150⟩,⟨Z2971,Z6436,Z2971,Z2971⟩⟩,⟨⟨Z491,Z4014,Z7481,Z491⟩,⟨(R Z1469 u30 30),Z4824,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2331,(R Z5617 u103 103),Z2331,Z2331⟩,⟨(R u63 Z3128 63),(R Z6738 u98 98),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u94 Z709 94),(R Z4266 u86 86),(R (R Z7760 u98 98) u116 116),(R u94 Z709 94)⟩,⟨Z1799,(R Z4973 u76 76),Z1799,Z1799⟩,⟨(R u113 Z2534 113),Z5787,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3269 63),Z6917,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3589,(R Z7133 u98 98),(R u65 Z128 65)⟩,⟨(R Z966 u84 84),Z4518,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u40 Z1984 40),Z5191,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨Z2793,Z6136,Z2793,Z2793⟩⟩,⟨⟨(R u15 Z309 15),Z3799,Z7283,(R u15 Z309 15)⟩,⟨Z1261,Z4700,Z1261,Z1261⟩,⟨Z2224,Z5463,Z2224,Z2224⟩,⟨Z3004,(R (R (R Z6481 u28 28) u92 92) u116 116),Z3004,Z3004⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4058 u76 76) u86 86),(R (R (R Z7644 u28 28) u92 92) u98 98),(R u79 Z555 79)⟩,⟨(R u94 Z1530 94),Z4858,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨Z2354,Z5708,Z2354,Z2354⟩,⟨Z3188,Z6775,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z742 79),(R Z4310 u86 86),Z7807,(R u79 Z742 79)⟩,⟨(R u40 Z1829 40),(R Z5015 u76 76),(R u40 Z1829 40),(R u40 Z1829 40)⟩,⟨(R u49 Z2551 49),Z5810,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3321,(R (R (R Z6972 u28 28) u92 92) u98 98),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,Z7008,(R u65 Z21 65)⟩,⟨(R u15 Z764 15),Z4366,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1894,(R Z5045 u76 76),Z1894,Z1894⟩,⟨(R u20 Z2656 20),(R Z5852 u106 106),(R u20 Z2656 20),(R u20 Z2656 20)⟩⟩,⟨⟨(R u1 Z195 1),Z3642,Z7173,(R u1 Z195 1)⟩,⟨Z1064,Z4584,Z1064,Z1064⟩,⟨Z2095,(R Z5363 u86 86),Z2095,Z2095⟩,⟨Z2860,Z6228,Z2860,Z2860⟩⟩,⟨⟨(R u88 Z393 88),Z3863,(R Z7354 u98 98),(R u88 Z393 88)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z4760 u103 103),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u48 Z2253 48),(R Z5552 u106 106),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R u127 Z3057 127),Z6596,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4114 u76 76),(R (R Z7676 u28 28) u92 92),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4886 u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5736 u106 106),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u94 Z3222 94),(R Z6843 u98 98),(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3491,(R (R Z7041 u28 28) u92 92),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4424,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1930,Z5113,Z1930,Z1930⟩,⟨(R u113 Z2731 113),Z5980,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨Z247,Z3710,(R (R Z7215 u28 28) u92 92),Z247⟩,⟨(R Z1153 u24 24),(R (R Z4622 u103 103) u106 106),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2138,(R (R Z5382 u86 86) u103 103),Z2138,Z2138⟩,⟨(R u113 Z2940 113),Z6328,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z450 65),(R Z3943 u103 103),(R (R Z7428 u28 28) u92 92),(R u65 Z450 65)⟩,⟨(R Z1366 u28 28),Z4804,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2293 u76 76) u112 112),Z5579,(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R Z3097 u28 28),Z6712,(R Z3097 u28 28),(R Z3097 u28 28)⟩⟩,⟨⟨Z693,(R Z4162 u106 106),(R Z7739 u98 98),Z693⟩,⟨Z1729,(R (R Z4943 u76 76) u86 86),Z1729,Z1729⟩,⟨(R u49 Z2520 49),(R Z5766 u103 103),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u127 Z3256 127),Z6900,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3542,(R (R (R Z7108 u28 28) u92 92) u98 98),(R u1 Z91 1)⟩,⟨(R u20 Z922 20),Z4476,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨Z1960,Z5162,Z1960,Z1960⟩,⟨Z2769,(R (R Z6054 u28 28) u92 92),Z2769,Z2769⟩⟩,⟨⟨Z277,Z3761,(R (R Z7254 u98 98) u116 116),Z277⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4656 u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2154,(R (R Z5402 u86 86) u106 106),Z2154,Z2154⟩,⟨Z2979,(R (R (R Z6456 u28 28) u92 92) u98 98),Z2979,Z2979⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4022 u106 106),(R (R (R Z7568 u28 28) u92 92) u98 98),(R (R Z508 u76 76) u106 106)⟩,⟨(R u94 Z1479 94),Z4829,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2341,(R Z5635 u106 106),Z2341,Z2341⟩,⟨(R u127 Z3151 127),Z6749,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u94 Z714 94),(R Z4276 u86 86),(R (R Z7767 u98 98) u116 116),(R u94 Z714 94)⟩,⟨(R Z1814 u103 103),(R Z4980 u76 76),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u113 Z2538 113),(R Z5791 u103 103),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3273 63),Z6924,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z141,Z3595,Z7141,Z141⟩,⟨(R u20 Z974 20),(R Z4526 u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u48 (R u40 Z2035 40) 48),(R Z5329 u86 86),(R u48 (R u40 Z2035 40) 48),(R u48 (R u40 Z2035 40) 48)⟩,⟨(R Z2802 u86 86),Z6156,(R Z2802 u86 86),(R Z2802 u86 86)⟩⟩,⟨⟨(R u15 Z320 15),Z3814,(R Z7290 u116 116),(R u15 Z320 15)⟩,⟨Z1267,Z4726,Z1267,Z1267⟩,⟨Z2235,(R Z5473 u103 103),Z2235,Z2235⟩,⟨Z3013,(R (R Z6488 u28 28) u92 92),Z3013,Z3013⟩⟩,⟨⟨Z567,(R Z4068 u76 76),(R (R (R (R Z7649 u28 28) u92 92) u98 98) u116 116),Z567⟩,⟨(R u94 Z1538 94),Z4863,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨Z2358,Z5714,Z2358,Z2358⟩,⟨(R Z3200 u30 30),Z6784,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u79 Z746 79),Z4322,(R Z7815 u116 116),(R u79 Z746 79)⟩,⟨Z1833,(R Z5020 u76 76),Z1833,Z1833⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z5817 u103 103) u106 106),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3326,(R (R Z6977 u28 28) u92 92),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R Z7013 u116 116),(R u65 Z25 65)⟩,⟨(R u48 (R u15 Z768 15) 48),Z4376,(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨Z1907,(R Z5077 u86 86),Z1907,Z1907⟩,⟨(R u20 Z2666 20),Z5902,(R u20 Z2666 20),(R u20 Z2666 20)⟩⟩,⟨⟨(R u1 Z206 1),Z3661,Z7184,(R u1 Z206 1)⟩,⟨(R Z1072 u86 86),(R Z4594 u106 106),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2105,(R Z5367 u86 86),Z2105,Z2105⟩,⟨(R Z2881 u24 24),(R (R Z6248 u28 28) u92 92),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z414 1),Z3873,(R Z7361 u98 98),(R u1 Z414 1)⟩,⟨Z1322,Z4766,Z1322,Z1322⟩,⟨Z2257,Z5558,Z2257,Z2257⟩,⟨Z3068,(R Z6618 u116 116),Z3068,Z3068⟩⟩,⟨⟨(R u79 Z656 79),(R Z4128 u86 86),(R (R Z7680 u28 28) u92 92),(R u79 Z656 79)⟩,⟨(R (R Z1629 u28 28) u30 30),Z4901,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R Z2399 u106 106),Z5750,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3233 63),Z6851,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3500,(R Z7050 u116 116),(R u1 Z42 1)⟩,⟨(R u20 Z876 20),(R Z4438 u103 103),(R u20 Z876 20),(R u20 Z876 20)⟩,⟨Z1934,Z5143,Z1934,Z1934⟩,⟨(R u113 Z2739 113),(R Z5990 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z261,Z3722,(R (R Z7229 u28 28) u92 92),Z261⟩,⟨(R u88 Z1159 88),(R Z4628 u103 103),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2142,(R Z5387 u86 86),Z2142,Z2142⟩,⟨(R u113 Z2952 113),Z6344,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z460,Z3990,(R (R Z7432 u28 28) u92 92),Z460⟩,⟨Z1387,Z4815,Z1387,Z1387⟩,⟨Z2304,(R Z5601 u106 106),Z2304,Z2304⟩,⟨(R (R Z3119 u92 92) u116 116),Z6716,(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨(R Z697 u30 30),Z4172,(R Z7744 u98 98),(R Z697 u30 30)⟩,⟨Z1735,(R (R Z4947 u76 76) u86 86),Z1735,Z1735⟩,⟨(R u113 Z2526 113),(R Z5771 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3260 127),(R Z6907 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3561,(R (R Z7113 u28 28) u92 92),(R u1 Z103 1)⟩,⟨(R u20 Z926 20),(R Z4484 u103 103),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R (R Z1973 u98 98) u104 104),(R Z5167 u103 103),(R (R Z1973 u98 98) u104 104),(R (R Z1973 u98 98) u104 104)⟩,⟨Z2777,(R Z6090 u116 116),Z2777,Z2777⟩⟩,⟨⟨Z288,Z3765,Z7261,Z288⟩,⟨Z1236,(R Z4666 u106 106),Z1236,Z1236⟩,⟨Z2189,(R Z5409 u86 86),Z2189,Z2189⟩,⟨Z2987,(R (R Z6464 u28 28) u92 92),Z2987,Z2987⟩⟩,⟨⟨Z512,Z4032,(R (R Z7573 u28 28) u92 92),Z512⟩,⟨(R u94 Z1483 94),Z4846,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2345,(R Z5664 u103 103),Z2345,Z2345⟩,⟨(R u127 Z3162 127),Z6756,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z719,(R Z4280 u86 86),Z7775,Z719⟩,⟨(R u40 Z1819 40),(R Z5003 u76 76),(R u40 Z1819 40),(R u40 Z1819 40)⟩,⟨(R u49 Z2543 49),(R Z5796 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3294 127),(R (R Z6934 u28 28) u92 92),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3615,Z7151,(R u20 Z160 20)⟩,⟨(R (R (R u20 Z992 20) u24 24) u28 28),Z4542,(R (R (R u20 Z992 20) u24 24) u28 28),(R (R (R u20 Z992 20) u24 24) u28 28)⟩,⟨(R u48 (R u40 Z2041 40) 48),(R Z5337 u86 86),(R u48 (R u40 Z2041 40) 48),(R u48 (R u40 Z2041 40) 48)⟩,⟨Z2806,Z6184,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z340 79),Z3823,Z7298,(R u79 Z340 79)⟩,⟨Z1282,(R Z4737 u76 76),Z1282,Z1282⟩,⟨Z2240,Z5530,Z2240,Z2240⟩,⟨(R Z3017 u106 106),(R Z6540 u98 98),(R Z3017 u106 106),(R Z3017 u106 106)⟩⟩,⟨⟨(R Z586 u28 28),(R Z4080 u76 76),(R (R Z7655 u28 28) u92 92),(R Z586 u28 28)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z4868 u103 103),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u48 Z2362 48),(R Z5718 u106 106),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3208,Z6817,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z750 79),Z4336,Z7839,(R u79 Z750 79)⟩,⟨Z1838,(R Z5024 u76 76),Z1838,Z1838⟩,⟨(R u49 Z2597 49),(R (R Z5822 u103 103) u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3372,(R (R Z6981 u28 28) u92 92),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3395,(R Z6997 u98 98),(R u1 Z8 1)⟩,⟨(R u79 Z755 79),Z4346,(R Z7852 u116 116),(R u79 Z755 79)⟩,⟨(R (R Z1868 u98 98) u116 116),(R (R Z5033 u76 76) u103 103),(R (R Z1868 u98 98) u116 116),(R (R Z1868 u98 98) u116 116)⟩,⟨(R u113 Z2633 113),(R Z5840 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3620,Z7163,(R (R Z188 u76 76) u84 84)⟩,⟨Z1032,(R Z4560 u103 103),Z1032,Z1032⟩,⟨(R u48 (R u40 Z2048 40) 48),(R Z5343 u86 86),(R u48 (R u40 Z2048 40) 48),(R u48 (R u40 Z2048 40) 48)⟩,⟨(R u127 Z2834 127),(R Z6196 u98 98),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u40 Z368 40),Z3847,(R (R Z7335 u28 28) u92 92),(R u40 Z368 40)⟩,⟨Z1288,(R (R Z4744 u76 76) u106 106),Z1288,Z1288⟩,⟨Z2246,Z5542,Z2246,Z2246⟩,⟨(R u63 Z3025 63),(R Z6564 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z591 u28 28),(R (R Z4092 u76 76) u103 103),(R (R Z7663 u28 28) u92 92),(R Z591 u28 28)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z4875,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨Z2367,(R (R Z5725 u103 103) u106 106),Z2367,Z2367⟩,⟨Z3214,(R (R Z6824 u28 28) u92 92),Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R Z7028 u116 116),(R u65 Z30 65)⟩,⟨Z811,(R Z4396 u106 106),Z811,Z811⟩,⟨(R Z1923 u103 103),(R Z5083 u86 86),(R Z1923 u103 103),(R Z1923 u103 103)⟩,⟨(R u49 Z2705 49),Z5958,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3690,Z7194,(R u65 Z227 65)⟩,⟨Z1086,Z4611,Z1086,Z1086⟩,⟨Z2125,(R Z5373 u86 86),Z2125,Z2125⟩,⟨(R u49 Z2920 49),Z6292,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3879,(R Z7392 u116 116),(R u65 Z434 65)⟩,⟨(R u94 Z1333 94),(R Z4789 u86 86),(R u94 Z1333 94),(R u94 Z1333 94)⟩,⟨Z2262,(R Z5565 u103 103),Z2262,Z2262⟩,⟨Z3083,Z6668,Z3083,Z3083⟩⟩,⟨⟨Z669,Z4144,(R (R (R Z7685 u28 28) u92 92) u116 116),Z669⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z4912 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 (R u40 Z2469 40) 48),Z5758,(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R u127 Z3249 127),(R Z6878 u116 116),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3527,Z7064,(R u65 Z63 65)⟩,⟨Z910,Z4452,Z910,Z910⟩,⟨(R u40 Z1940 40),(R Z5150 u106 106),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2753,Z6008,Z2753,Z2753⟩⟩,⟨⟨Z268,Z3739,(R (R (R Z7235 u28 28) u92 92) u116 116),Z268⟩,⟨Z1181,(R Z4642 u103 103),Z1181,Z1181⟩,⟨Z2147,(R (R Z5394 u86 86) u103 103),Z2147,Z2147⟩,⟨Z2961,Z6420,Z2961,Z2961⟩⟩,⟨⟨Z481,Z4006,(R Z7452 u98 98),Z481⟩,⟨Z1393,Z4820,Z1393,Z1393⟩,⟨Z2328,(R Z5610 u106 106),Z2328,Z2328⟩,⟨Z3124,Z6731,Z3124,Z3124⟩⟩,⟨⟨Z706,(R Z4254 u86 86),(R (R Z7756 u98 98) u116 116),Z706⟩,⟨Z1786,(R Z4969 u76 76),Z1786,Z1786⟩,⟨(R u113 Z2531 113),Z5777,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3266 63),(R Z6914 u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3577,(R Z7128 u98 98),(R u65 Z118 65)⟩,⟨Z962,Z4512,Z962,Z962⟩,⟨(R u40 Z1980 40),(R Z5177 u106 106),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨Z2787,Z6120,Z2787,Z2787⟩⟩,⟨⟨(R Z298 u86 86),Z3774,Z7279,(R Z298 u86 86)⟩,⟨Z1257,Z4686,Z1257,Z1257⟩,⟨Z2218,(R Z5417 u86 86),Z2218,Z2218⟩,⟨Z2995,(R (R Z6476 u28 28) u92 92),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z531 15),Z4046,(R Z7596 u98 98),(R u15 Z531 15)⟩,⟨Z1499,(R Z4852 u106 106),Z1499,Z1499⟩,⟨(R u48 Z2351 48),(R Z5690 u106 106),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3175,(R Z6769 u98 98),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z735 15),(R Z4292 u86 86),(R Z7794 u116 116),(R u15 Z735 15)⟩,⟨(R u40 Z1825 40),(R Z5012 u76 76),(R u40 Z1825 40),(R u40 Z1825 40)⟩,⟨(R u49 Z2548 49),Z5804,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3317,(R Z6943 u116 116),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3417,Z7004,(R u1 Z18 1)⟩,⟨(R u15 Z761 15),Z4358,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1873,(R (R Z5040 u76 76) u106 106),Z1873,Z1873⟩,⟨(R Z2645 u116 116),(R Z5846 u106 106),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3637,Z7168,(R (R Z192 u76 76) u84 84)⟩,⟨Z1048,Z4578,Z1048,Z1048⟩,⟨Z2084,(R Z5354 u86 86),Z2084,Z2084⟩,⟨(R u127 Z2850 127),Z6216,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3858,(R (R (R Z7340 u28 28) u92 92) u116 116),(R u88 Z385 88)⟩,⟨Z1308,Z4754,Z1308,Z1308⟩,⟨Z2250,Z5548,Z2250,Z2250⟩,⟨(R u127 Z3050 127),Z6584,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4104 u76 76),(R (R Z7673 u28 28) u92 92),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4881 u103 103),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2383,(R Z5732 u106 106),Z2383,Z2383⟩,⟨(R u94 Z3219 94),(R (R Z6828 u28 28) u92 92),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨Z35,Z3467,(R Z7034 u116 116),Z35⟩,⟨(R u49 (R u1 Z831 1) 49),Z4415,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z1927 40),Z5105,(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨(R u49 Z2717 49),Z5970,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3703,(R Z7199 u116 116),(R u65 Z238 65)⟩,⟨Z1129,Z4617,Z1129,Z1129⟩,⟨(R Z2134 u106 106),(R Z5379 u86 86),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u49 Z2929 49),(R Z6312 u98 98),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3885,(R (R (R Z7424 u28 28) u92 92) u98 98),(R u65 Z446 65)⟩,⟨Z1356,(R Z4796 u86 86),Z1356,Z1356⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),(R Z5571 u106 106),(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R Z3094 u28 28),Z6696,(R Z3094 u28 28),(R Z3094 u28 28)⟩⟩,⟨⟨Z682,Z4156,(R Z7736 u98 98),Z682⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z4938 u76 76) u86 86),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2514 49),(R Z5762 u103 103),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3253 127),(R (R Z6889 u28 28) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,Z7081,(R u65 Z69 65)⟩,⟨(R Z914 u84 84),Z4468,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1944,(R Z5157 u103 103),Z1944,Z1944⟩,⟨Z2766,Z6028,Z2766,Z2766⟩⟩,⟨⟨Z272,Z3758,(R Z7251 u98 98),Z272⟩,⟨(R u88 Z1228 88),(R Z4650 u106 106),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2151,(R (R Z5398 u86 86) u106 106),Z2151,Z2151⟩,⟨Z2976,Z6444,Z2976,Z2976⟩⟩,⟨⟨Z502,Z4016,Z7484,Z502⟩,⟨(R Z1470 u30 30),Z4825,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2338,(R Z5618 u106 106),Z2338,Z2338⟩,⟨(R u63 Z3136 63),Z6742,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z710,(R Z4270 u86 86),(R Z7762 u98 98),Z710⟩,⟨Z1800,(R Z4976 u76 76),Z1800,Z1800⟩,⟨(R u113 Z2535 113),Z5788,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R Z6920 u28 28) u92 92),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3591,(R (R Z7134 u98 98) u116 116),(R u65 Z129 65)⟩,⟨(R Z967 u84 84),Z4520,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z2003 u47 47),Z5192,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2796,Z6140,Z2796,Z2796⟩⟩,⟨⟨(R u15 Z315 15),Z3810,Z7285,(R u15 Z315 15)⟩,⟨Z1262,Z4704,Z1262,Z1262⟩,⟨Z2225,Z5464,Z2225,Z2225⟩,⟨Z3006,(R (R (R Z6482 u28 28) u92 92) u116 116),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4060 u76 76) u86 86),(R (R (R Z7646 u28 28) u92 92) u98 98),(R u79 Z556 79)⟩,⟨(R u94 Z1532 94),Z4859,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2355,(R Z5709 u103 103),Z2355,Z2355⟩,⟨Z3194,(R Z6776 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z743 79),Z4314,Z7808,(R u79 Z743 79)⟩,⟨(R u40 Z1830 40),(R Z5016 u76 76),(R u40 Z1830 40),(R u40 Z1830 40)⟩,⟨(R u113 Z2572 113),Z5814,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3322,(R (R Z6973 u28 28) u92 92),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,Z7010,(R u65 Z22 65)⟩,⟨(R u48 (R u15 Z765 15) 48),Z4368,(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨Z1896,(R Z5054 u76 76),Z1896,Z1896⟩,⟨(R u20 Z2657 20),Z5868,(R u20 Z2657 20),(R u20 Z2657 20)⟩⟩,⟨⟨(R u1 Z199 1),Z3644,(R (R Z7176 u28 28) u92 92),(R u1 Z199 1)⟩,⟨Z1065,(R Z4590 u103 103),Z1065,Z1065⟩,⟨Z2096,(R Z5364 u86 86),Z2096,Z2096⟩,⟨Z2870,Z6232,Z2870,Z2870⟩⟩,⟨⟨(R u88 Z396 88),Z3864,(R Z7356 u98 98),(R u88 Z396 88)⟩,⟨(R u94 Z1319 94),(R Z4761 u106 106),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u48 Z2254 48),Z5554,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u127 Z3061 127),Z6600,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4116 u76 76),(R (R Z7677 u28 28) u92 92),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z4887 u106 106),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2396 u106 106) u112 112),(R Z5737 u106 106),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u94 Z3223 94),(R (R Z6845 u98 98) u116 116),(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3495,(R Z7043 u98 98),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4426,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1931,Z5135,Z1931,Z1931⟩,⟨(R u113 Z2732 113),(R (R Z5981 u28 28) u92 92),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨Z250,Z3716,(R Z7217 u98 98),Z250⟩,⟨(R Z1154 u24 24),(R (R Z4623 u103 103) u106 106),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2139,(R (R Z5383 u86 86) u106 106),Z2139,Z2139⟩,⟨(R u113 Z2943 113),Z6332,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3976 u76 76),(R (R Z7429 u28 28) u92 92),(R u65 Z452 65)⟩,⟨Z1381,(R Z4805 u103 103),Z1381,Z1381⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),Z5584,(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨Z3100,Z6713,Z3100,Z3100⟩⟩,⟨⟨(R Z694 u30 30),(R Z4164 u106 106),(R Z7740 u98 98),(R Z694 u30 30)⟩,⟨Z1730,(R (R (R Z4944 u76 76) u86 86) u103 103),Z1730,Z1730⟩,⟨(R u49 Z2521 49),(R Z5767 u103 103),(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3257 127),Z6901,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3553,(R (R Z7109 u28 28) u92 92),(R u1 Z92 1)⟩,⟨(R u20 Z923 20),Z4478,(R u20 Z923 20),(R u20 Z923 20)⟩,⟨Z1970,Z5163,Z1970,Z1970⟩,⟨Z2773,(R (R Z6056 u28 28) u92 92),Z2773,Z2773⟩⟩,⟨⟨Z282,Z3762,(R Z7255 u98 98),Z282⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z4661 u106 106),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2155,(R Z5403 u86 86),Z2155,Z2155⟩,⟨Z2981,(R (R Z6458 u28 28) u92 92),Z2981,Z2981⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4024 u106 106),(R (R Z7569 u28 28) u92 92),(R (R Z509 u76 76) u106 106)⟩,⟨(R u94 Z1480 94),Z4840,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2342,Z5640,Z2342,Z2342⟩,⟨(R u127 Z3152 127),Z6751,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z715,(R Z4277 u86 86),(R Z7768 u98 98),Z715⟩,⟨Z1815,(R Z4981 u76 76),Z1815,Z1815⟩,⟨(R u113 Z2540 113),(R Z5793 u103 103),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6929 u116 116),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3596,Z7144,(R u20 Z149 20)⟩,⟨(R u20 Z980 20),(R Z4528 u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u40 Z2037 40),(R Z5331 u86 86),(R u40 Z2037 40),(R u40 Z2037 40)⟩,⟨(R Z2803 u86 86),Z6164,(R Z2803 u86 86),(R Z2803 u86 86)⟩⟩,⟨⟨(R u79 Z328 79),Z3816,(R Z7291 u116 116),(R u79 Z328 79)⟩,⟨Z1273,Z4732,Z1273,Z1273⟩,⟨Z2236,Z5478,Z2236,Z2236⟩,⟨(R Z3014 u106 106),(R (R Z6490 u28 28) u92 92),(R Z3014 u106 106),(R Z3014 u106 106)⟩⟩,⟨⟨Z574,(R Z4070 u76 76),(R (R (R Z7650 u28 28) u92 92) u98 98),Z574⟩,⟨(R u94 Z1539 94),Z4865,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u48 Z2359 48),Z5715,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R Z3201 u30 30),Z6791,(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z747 79),Z4326,Z7817,(R u79 Z747 79)⟩,⟨Z1834,(R (R Z5021 u76 76) u103 103),Z1834,Z1834⟩,⟨Z2594,(R (R Z5818 u103 103) u106 106),Z2594,Z2594⟩,⟨Z3327,(R (R Z6978 u28 28) u92 92),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,Z7014,(R u65 Z26 65)⟩,⟨(R u79 Z786 79),Z4378,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1918 u103 103),(R Z5078 u86 86),(R Z1918 u103 103),(R Z1918 u103 103)⟩,⟨(R u20 Z2667 20),(R (R Z5906 u28 28) u92 92),(R u20 Z2667 20),(R u20 Z2667 20)⟩⟩,⟨⟨(R u1 Z213 1),Z3663,Z7186,(R u1 Z213 1)⟩,⟨(R Z1074 u86 86),(R Z4596 u106 106),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2107,(R Z5368 u86 86),Z2107,Z2107⟩,⟨(R u88 Z2889 88),(R Z6256 u98 98),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3874,(R Z7367 u116 116),(R u1 Z415 1)⟩,⟨Z1323,Z4767,Z1323,Z1323⟩,⟨Z2258,(R (R Z5559 u103 103) u106 106),Z2258,Z2258⟩,⟨Z3071,Z6624,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z657 79),Z4130,(R (R Z7681 u28 28) u92 92),(R u79 Z657 79)⟩,⟨(R (R Z1630 u24 24) u30 30),Z4902,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R (R Z2400 u106 106) u112 112),Z5752,(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u63 Z3237 63),(R Z6853 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3510,Z7052,(R u1 Z43 1)⟩,⟨(R u20 Z877 20),(R Z4440 u103 103),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u40 Z1935 40),Z5145,(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨(R u113 Z2743 113),(R Z5992 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z262,Z3729,(R (R Z7230 u28 28) u92 92),Z262⟩,⟨(R u88 Z1161 88),(R Z4630 u103 103),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2143,(R Z5388 u86 86),Z2143,Z2143⟩,⟨(R u113 Z2953 113),Z6348,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z471,Z3992,(R (R Z7433 u28 28) u92 92),Z471⟩,⟨(R Z1388 u92 92),Z4816,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R Z2318 u47 47),Z5605,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3120 u92 92),(R (R Z6719 u28 28) u92 92),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z702,Z4178,(R (R Z7745 u98 98) u116 116),Z702⟩,⟨Z1736,(R (R Z4949 u76 76) u86 86),Z1736,Z1736⟩,⟨(R u113 Z2527 113),(R Z5772 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3261 127),Z6908,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3563,(R (R Z7114 u28 28) u92 92),(R u1 Z104 1)⟩,⟨Z937,(R Z4488 u106 106),Z937,Z937⟩,⟨(R Z1974 u104 104),(R Z5169 u103 103),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z2778,Z6096,Z2778,Z2778⟩⟩,⟨⟨Z291,Z3767,(R Z7262 u116 116),Z291⟩,⟨Z1241,(R Z4668 u106 106),Z1241,Z1241⟩,⟨Z2191,(R Z5410 u86 86),Z2191,Z2191⟩,⟨Z2989,(R (R Z6470 u28 28) u92 92),Z2989,Z2989⟩⟩,⟨⟨(R u15 Z517 15),Z4038,(R (R Z7574 u28 28) u92 92),(R u15 Z517 15)⟩,⟨Z1490,Z4848,Z1490,Z1490⟩,⟨Z2347,Z5667,Z2347,Z2347⟩,⟨(R u127 Z3163 127),Z6760,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4282 u86 86) u103 103),Z7786,(R u15 Z726 15)⟩,⟨Z1821,(R (R Z5004 u76 76) u103 103),Z1821,Z1821⟩,⟨(R u49 Z2544 49),(R Z5797 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3295 127),(R Z6936 u98 98),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3616,Z7158,(R u20 Z161 20)⟩,⟨Z1023,Z4544,Z1023,Z1023⟩,⟨(R u40 Z2042 40),(R Z5338 u86 86),(R u40 Z2042 40),(R u40 Z2042 40)⟩,⟨(R u63 Z2814 63),(R (R Z6185 u28 28) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3829,(R Z7304 u116 116),(R u79 Z343 79)⟩,⟨Z1283,(R Z4740 u76 76),Z1283,Z1283⟩,⟨Z2241,Z5533,Z2241,Z2241⟩,⟨Z3018,(R Z6548 u98 98),Z3018,Z3018⟩⟩,⟨⟨Z587,(R Z4084 u76 76),(R (R (R Z7657 u28 28) u92 92) u116 116),Z587⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z4869 u106 106),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u48 Z2363 48),Z5720,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u94 Z3210 94),(R (R (R Z6819 u28 28) u92 92) u98 98),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4338 u103 103),(R Z7841 u116 116),(R u79 Z751 79)⟩,⟨Z1853,(R Z5026 u76 76),Z1853,Z1853⟩,⟨(R u49 Z2598 49),(R Z5825 u103 103),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3373,(R Z6992 u98 98),Z3373,Z3373⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38850 ok38850)
