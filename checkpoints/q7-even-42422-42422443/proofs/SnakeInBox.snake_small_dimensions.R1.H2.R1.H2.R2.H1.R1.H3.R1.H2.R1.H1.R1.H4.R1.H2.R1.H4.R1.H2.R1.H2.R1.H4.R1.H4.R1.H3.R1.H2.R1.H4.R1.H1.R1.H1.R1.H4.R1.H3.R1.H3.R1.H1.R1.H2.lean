import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s25934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212853395484) (lf 57349) (lf 57349)) (node (lf 127005875364007) (lf 981870486714056732) (lf 127005875364007) (lf 127005875364007)) (node (lf 2007261) (lf 882810540257738772) (lf 2007261) (lf 2007261)) (node (lf 16980599005) (lf 9003001981259928535060) (lf 16980599005) (lf 16980599005))) (node (node (lf 9740061028098481635332) (lf 1135014320964337722) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 6863008549520194945170) (lf 138552156323880) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12987084341976450695200) (lf 1098969576328912934) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3473693) (lf 9002776811174164250662) (lf 3473693) (lf 3473693))) (node (node (lf 14161207443) (lf 702640713149677584) (lf 14161207443) (lf 14161207443)) (node (lf 9224227823600260169882) (lf 927840484519837748) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 13282196226605860044840) (lf 945864779774967878) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3293511) (lf 1099005864776204392) (lf 3293511) (lf 3293511))) (node (node (lf 270363) (lf 8053424152) (lf 270363) (lf 270363)) (node (lf 1663051) (lf 1135020364117229646) (lf 1663051) (lf 1663051)) (node (lf 16443662515) (lf 747672312182259720) (lf 16443662515) (lf 16443662515)) (lf 3375481))) (node (node (node (lf 1335431) (lf 10939531304) (lf 1335431) (lf 1335431)) (node (lf 32438613270539) (lf 981870488727535644) (lf 32438613270539) (lf 32438613270539)) (node (lf 51133398278219) (lf 1004393987374891044) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056439) (lf 7231889378995314442276) (lf 2056439) (lf 2056439))) (node (node (lf 13624369291) (lf 13691543638) (lf 13624369291) (lf 13624369291)) (node (lf 12148170917) (lf 1135039055815114792) (lf 12148170917) (lf 12148170917)) (node (lf 1892515) (lf 105015709941810) (lf 1892515) (lf 1892515)) (node (lf 3375401) (lf 8560280133385698639910) (lf 3375401) (lf 3375401))) (node (node (lf 12147925125) (lf 810727105817378832) (lf 12147925125) (lf 12147925125)) (node (lf 1564855) (lf 1080962874132398132) (lf 1564855) (lf 1564855)) (node (lf 1126030764498567338) (lf 1098989367538212938) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3277139)) (node (node (lf 1237135) (lf 138552156323864) (lf 1237135) (lf 1237135)) (node (lf 8634058123378647646346) (lf 131949449314400) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16980549875) (lf 990893082218823688) (lf 16980549875) (lf 16980549875)) (lf 3506559))) (node (node (node (lf 10000343173) (lf 138549404860460) (lf 10000343173) (lf 10000343173)) (node (lf 164933992292388) (lf 1080959575597105192) (lf 164933992292388) (lf 164933992292388)) (node (lf 8191345281055680184474) (lf 945846088077295652) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8657969249) (lf 945857087824085028) (lf 8657969249) (lf 8657969249))) (node (node (lf 5301739535) (lf 1080977167783411747) (lf 5301739535) (lf 5301739535)) (node (lf 11437512784544503480342) (lf 5771886636) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 7852564549) (lf 122608835559494) (lf 7852564549) (lf 7852564549)) (node (lf 3227955) (lf 7453367404769078444074) (lf 3227955) (lf 3227955))) (node (node (lf 1946378251) (lf 927820696129224720) (lf 1946378251) (lf 1946378251)) (node (lf 178127595151426) (lf 1135020364117164096) (lf 178127595151426) (lf 178127595151426)) (node (lf 16175194343) (lf 127558314983528) (lf 16175194343) (lf 16175194343)) (lf 3293533)) (node (node (lf 1335331) (lf 85766202261532) (lf 1335331) (lf 1335331)) (node (lf 999912930287337614) (lf 1004393985495842824) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 135805928259766) (lf 1098953083654602760) (lf 135805928259766) (lf 135805928259766)) (lf 89619862323216))) (node (node (node (lf 9597689991) (lf 98966986031156) (lf 9597689991) (lf 9597689991)) (node (lf 1966254) (lf 102261024309288) (lf 1966254) (lf 1966254)) (node (lf 14832853149) (lf 1004400584578973734) (lf 14832853149) (lf 14832853149)) (node (lf 3227913) (lf 8560199067492894195748) (lf 3227913) (lf 3227913))) (node (node (lf 1224996691971784712) (lf 10939727968) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12416630964) (lf 131948912230444) (lf 12416630964) (lf 12416630964)) (node (lf 6912794663) (lf 1004413780731969604) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 891810590002561074) (lf 3408193) (lf 3408193))) (node (node (lf 51129505521685) (lf 85768349646872) (lf 51129505521685) (lf 51129505521685)) (node (lf 12027736546106338197510) (lf 13690994774) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 13577380161132323242088) (lf 7231862342004387381256) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211625)) (node (node (lf 88255274414894044026257412) (lf 85768349777948) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 50033618214931) (lf 105012488142856) (lf 50033618214931) (lf 50033618214931)) (node (lf 16980598971) (lf 7453250299084138692628) (lf 16980598971) (lf 16980598971)) (lf 10939531288)))) (node (node (node (node (lf 90119) (lf 107212853477404) (lf 90119) (lf 90119)) (node (lf 1035927981061849222) (lf 927853683893977116) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 2007189) (lf 1004413777510744084) (lf 2007189) (lf 2007189)) (node (lf 1056891) (lf 6567788577942053109796) (lf 1056891) (lf 1056891))) (node (node (lf 2885804043) (lf 113262784528448) (lf 2885804043) (lf 2885804043)) (node (lf 8929061901273685835922) (lf 113257751363624) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 843843) (lf 882810541734133802) (lf 843843) (lf 843843)) (node (lf 3408159) (lf 882806693175001126) (lf 3408159) (lf 3408159))) (node (node (lf 1220629) (lf 79169132494864) (lf 1220629) (lf 1220629)) (node (lf 16980025501) (lf 112162266333236) (lf 16980025501) (lf 16980025501)) (node (lf 131957033582820) (lf 1044957722384859206) (lf 131957033582820) (lf 131957033582820)) (node (lf 3244363) (lf 9002902928456405270596) (lf 3244363) (lf 3244363))) (node (node (lf 221207) (lf 1080962874132037656) (lf 221207) (lf 221207)) (node (lf 12175328513094792527882) (lf 1135020364117508174) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16846315699) (lf 7305676339897124077576) (lf 16846315699) (lf 16846315699)) (lf 3506553))) (node (node (node (lf 1597579) (lf 100066497314860) (lf 1597579) (lf 1597579)) (node (lf 90068884532267569981440010) (lf 98959536521256) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 51133398212635) (lf 1004400584444756004) (lf 51133398212635) (lf 51133398212635)) (node (lf 2023647) (lf 765702103854563364) (lf 2023647) (lf 2023647))) (node (node (lf 13758603403) (lf 13691543648) (lf 13758603403) (lf 13758603403)) (node (lf 12416622757) (lf 98960341893164) (lf 12416622757) (lf 12416622757)) (node (lf 1990851) (lf 1004410480989077554) (lf 1990851) (lf 1990851)) (node (lf 3522857) (lf 7453286339975785627690) (lf 3522857) (lf 3522857))) (node (node (lf 3691192343) (lf 79171280175120) (lf 3691192343) (lf 3691192343)) (node (lf 1441222253865320480) (lf 112162400632886) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 68727060930605) (lf 1044950569250971730) (lf 68727060930605) (lf 68727060930605)) (lf 3424599)) (node (node (lf 2214830105) (lf 1135020364117164056) (lf 2214830105) (lf 2214830105)) (node (lf 14832738501) (lf 122606552866852) (lf 14832738501) (lf 14832738501)) (node (lf 16980549813) (lf 7453367386077380771848) (lf 16980549813) (lf 16980549813)) (lf 10939293760))) (node (node (node (lf 1613957) (lf 927837191689322542) (lf 1613957) (lf 1613957)) (node (lf 11142328850567594852366) (lf 98961818288168) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 1810525) (lf 1004423674189283364) (lf 1810525) (lf 1810525)) (node (lf 17249042672) (lf 1098979475154960420) (lf 17249042672) (lf 17249042672))) (node (node (lf 9731956871) (lf 119859854393430) (lf 9731956871) (lf 9731956871)) (node (lf 135802102669479) (lf 113263388508204) (lf 135802102669479) (lf 135802102669479)) (node (lf 15638241477) (lf 115461540216914) (lf 15638241477) (lf 15638241477)) (node (lf 3424565) (lf 891806191956049962) (lf 3424565) (lf 3424565))) (node (node (lf 10537361555) (lf 981863891657768976) (lf 10537361555) (lf 10537361555)) (node (lf 1459221259480481796) (lf 1135026961187029056) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943791) (lf 134153237332076) (lf 16040943791) (lf 16040943791)) (lf 3408225)) (node (node (lf 417827) (lf 981870486713860124) (lf 417827) (lf 417827)) (node (lf 7584096335) (lf 105015709597704) (lf 7584096335) (lf 7584096335)) (node (lf 1693419988264583272) (lf 828752501322055700) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 10939105304))) (node (node (node (lf 11208351879) (lf 837769597188259894) (lf 11208351879) (lf 11208351879)) (node (lf 1966224) (lf 5771886632) (lf 1966224) (lf 1966224)) (node (lf 16980353181) (lf 882810541465698342) (lf 16980353181) (lf 16980353181)) (node (lf 3490065) (lf 945846088949710884) (lf 3490065) (lf 3490065))) (node (node (lf 1319057) (lf 1135039060579942512) (lf 1319057) (lf 1319057)) (node (lf 1515700) (lf 131948912312364) (lf 1515700) (lf 1515700)) (node (lf 16040911047) (lf 990899676537126980) (lf 16040911047) (lf 16040911047)) (node (lf 3522881) (lf 891820490707484740) (lf 3522881) (lf 3522881))) (node (node (lf 1279072873855819802) (lf 13690535960) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 1035941177349128326) (lf 119860458422362) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1990771) (lf 8117306057544056471560) (lf 1990771) (lf 1990771)) (lf 3195245)) (node (node (lf 1026919682161262724) (lf 6862972507520915324956) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 12470512453668770955282) (lf 1098953083654496264) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16846250171) (lf 7231925398996240449556) (lf 16846250171) (lf 16846250171)) (lf 138551552344088)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1134996726765027356) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727112241161) (lf 1080976071224852508) (lf 57727112241161) (lf 57727112241161)) (node (lf 1098999269451923604) (lf 1044957719029415956) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 974959) (lf 7453232293481722200100) (lf 974959) (lf 974959))) (node (node (lf 5033517067) (lf 10939531328) (lf 5033517067) (lf 5033517067)) (node (lf 64324987412501) (lf 119853210615848) (lf 64324987412501) (lf 64324987412501)) (node (lf 1892581) (lf 909832139498405930) (lf 1892581) (lf 1892581)) (node (lf 3522847) (lf 1044936279760633894) (lf 3522847) (lf 3522847))) (node (node (lf 83417800140907063963435012) (lf 1134986279256391696) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 138550948823196) (lf 112162266611764) (lf 138550948823196) (lf 138550948823196)) (node (lf 7315742763) (lf 1098987168514957382) (lf 7315742763) (lf 7315742763)) (node (lf 3178833) (lf 990900776921169990) (lf 3178833) (lf 3178833))) (node (node (lf 778255) (lf 113254932676632) (lf 778255) (lf 778255)) (node (lf 129206509478091) (lf 131948912312406) (lf 129206509478091) (lf 129206509478091)) (node (lf 68727597867123) (lf 765686710691774472) (lf 68727597867123) (lf 68727597867123)) (lf 3391869))) (node (node (node (lf 1089541) (lf 13691543596) (lf 1089541) (lf 1089541)) (node (lf 1053944579064422562) (lf 5771722792) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 104576584825608357357961242) (lf 882795691482013732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2105473) (lf 7305712384087305895972) (lf 2105473) (lf 2105473))) (node (node (lf 13758603397) (lf 13691543672) (lf 13758603397) (lf 13758603397)) (node (lf 134702591025317) (lf 981883680853491756) (lf 134702591025317) (lf 134702591025317)) (node (lf 1876069) (lf 1004423675128807474) (lf 1876069) (lf 1876069)) (node (lf 3375405) (lf 891813892698193962) (lf 3375405) (lf 3375405))) (node (node (lf 12282159251) (lf 112159850414096) (lf 12282159251) (lf 12282159251)) (node (lf 581699) (lf 113263388508224) (lf 581699) (lf 581699)) (node (lf 13429788191944845590572) (lf 1098993765584724050) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3391835)) (node (node (lf 2214797329) (lf 119854821228568) (lf 2214797329) (lf 2214797329)) (node (lf 7449731147) (lf 107764958093380) (lf 7449731147) (lf 7449731147)) (node (lf 8121147507) (lf 7748524298456525225992) (lf 8121147507) (lf 8121147507)) (lf 89619861700624))) (node (node (node (lf 1006706695) (lf 1080959579020197934) (lf 1006706695) (lf 1006706695)) (node (lf 16040452267) (lf 98964099989544) (lf 16040452267) (lf 16040452267)) (node (lf 68725987057693) (lf 90167202013220) (lf 68725987057693) (lf 68725987057693)) (node (lf 3252619) (lf 8117450188125295378468) (lf 3252619) (lf 3252619))) (node (node (lf 13892706443) (lf 119857706958938) (lf 13892706443) (lf 13892706443)) (node (lf 135801968418967) (lf 131955086458924) (lf 135801968418967) (lf 135801968418967)) (node (lf 1099005867796758692) (lf 127558315606120) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3359035) (lf 1044928579286925354) (lf 3359035) (lf 3359035))) (node (node (lf 12550627475) (lf 1134986279257047056) (lf 12550627475) (lf 12550627475)) (node (lf 15369609413) (lf 131949449314368) (lf 15369609413) (lf 15369609413)) (node (lf 1974385) (lf 828743704423596040) (lf 1974385) (lf 1974385)) (lf 3539297)) (node (node (lf 1466531) (lf 1134992876326158364) (lf 1466531) (lf 1466531)) (node (lf 184725470445646) (lf 1004410478170505224) (lf 184725470445646) (lf 184725470445646)) (node (lf 8389615731) (lf 7748371182666264117268) (lf 8389615731) (lf 8389615731)) (lf 10939269144))) (node (node (node (lf 13356032135) (lf 1135007172595253302) (lf 13356032135) (lf 13356032135)) (node (lf 92487031301390908245950482) (lf 8053588008) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 794719) (lf 1004413778718703654) (lf 794719) (lf 794719)) (node (lf 3326229) (lf 1044925280752042020) (lf 3326229) (lf 3326229))) (node (node (lf 3422740499) (lf 79171279847440) (lf 3422740499) (lf 3422740499)) (node (lf 11585104751532957843482) (lf 918833291707449390) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 9076870068535266164902) (lf 1044957722250641476) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3227973) (lf 107764488437828) (lf 3227973) (lf 3227973))) (node (node (lf 1286299) (lf 131948911853592) (lf 1286299) (lf 1286299)) (node (lf 1908935) (lf 131955086458976) (lf 1908935) (lf 1908935)) (node (lf 7852679219) (lf 6272640657369000624136) (lf 7852679219) (lf 7852679219)) (lf 3285391)) (node (node (lf 25841275035655) (lf 8043591149838238384156) (lf 25841275035655) (lf 25841275035655)) (node (lf 1810643) (lf 1004392886789505044) (lf 1810643) (lf 1810643)) (node (lf 68727732084829) (lf 909828289731313684) (lf 68727732084829) (lf 68727732084829)) (lf 810737553593761820)))) (node (node (node (node (lf 1335429) (lf 10939269160) (lf 1335429) (lf 1335429)) (node (lf 1400875) (lf 981870486714236956) (lf 1400875) (lf 1400875)) (node (lf 12617996332616565440534) (lf 1098983322371915796) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 2105591) (lf 747687705345048612) (lf 2105591) (lf 2105591))) (node (node (lf 1663115) (lf 13087211584) (lf 1663115) (lf 1663115)) (node (lf 12416622771) (lf 131948912312360) (lf 12416622771) (lf 12416622771)) (node (lf 1876131) (lf 1044957720505810986) (lf 1876131) (lf 1876131)) (node (lf 3260709) (lf 7453367402570055188518) (lf 3260709) (lf 3260709))) (node (node (lf 10182836931262867980292) (lf 918833289694183440) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 516155) (lf 927840487338524724) (lf 516155) (lf 516155)) (node (lf 16040943787) (lf 1004423676739420234) (lf 16040943787) (lf 16040943787)) (lf 3293521)) (node (node (lf 1269911) (lf 119860458373144) (lf 1269911) (lf 1269911)) (node (lf 129207314800843) (lf 119854821277786) (lf 129207314800843) (lf 129207314800843)) (node (lf 13724936103172250681444) (lf 9002812823478508863496) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3359103))) (node (node (node (lf 2483200005) (lf 119857706909740) (lf 2483200005) (lf 2483200005)) (node (lf 59926403964965) (lf 138546786959400) (lf 59926403964965) (lf 59926403964965)) (node (lf 138003542139035) (lf 1004411579561197604) (lf 138003542139035) (lf 138003542139035)) (node (lf 8658067521) (lf 9002812838871671652388) (lf 8658067521) (lf 8658067521))) (node (node (lf 112160656146564) (lf 113260637110350) (lf 112160656146564) (lf 112160656146564)) (node (lf 9002839869819446395028) (lf 927841584031383596) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 7047258149) (lf 1098983324385181746) (lf 7047258149) (lf 7047258149)) (node (lf 3408175) (lf 1044936280029069354) (lf 3408175) (lf 3408175))) (node (node (lf 18143619751945) (lf 112159850692624) (lf 18143619751945) (lf 18143619751945)) (node (lf 1630403) (lf 131955086458944) (lf 1630403) (lf 1630403)) (node (lf 7449960527) (lf 120953527591004) (lf 7449960527) (lf 7449960527)) (lf 3178845)) (node (node (lf 6509830161) (lf 138546787385368) (lf 6509830161) (lf 6509830161)) (node (lf 43435743043599) (lf 860268901815189512) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986798679) (lf 909801898767892488) (lf 7986798679) (lf 7986798679)) (lf 89619862044688))) (node (node (node (lf 2617368583) (lf 112163273736244) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971407) (lf 100061329932328) (lf 131403384971407) (lf 131403384971407)) (node (lf 1567320846287716380) (lf 1099000915631702052) (lf 1567320846287716380) (lf 1567320846287716380)) (node (lf 3318163) (lf 7453376408669798318116) (lf 3318163) (lf 3318163))) (node (node (lf 7600842263877932630150) (lf 1135026963804553306) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 9076653869361651925142) (lf 113256140750892) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 7047274567) (lf 891820484734795844) (lf 7047274567) (lf 7047274567)) (node (lf 3506491) (lf 101167016017970) (lf 3506491) (lf 3506491))) (node (node (lf 14698373275) (lf 112160655245336) (lf 14698373275) (lf 14698373275)) (node (lf 47834057990151) (lf 1080977173957705806) (lf 47834057990151) (lf 47834057990151)) (node (lf 70926084186217) (lf 6125057697579801018376) (lf 70926084186217) (lf 70926084186217)) (lf 3260771)) (node (node (lf 55528357437477) (lf 112160655376412) (lf 55528357437477) (lf 55528357437477)) (node (lf 1513271053890732048) (lf 945860934235734024) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 8255135803) (lf 828753600833699860) (lf 8255135803) (lf 8255135803)) (lf 10939449368))) (node (node (node (lf 22541666164741) (lf 102265520832570) (lf 22541666164741) (lf 22541666164741)) (node (lf 100617462112403) (lf 119860458373160) (lf 100617462112403) (lf 100617462112403)) (node (lf 1827035) (lf 1044957720237375526) (lf 1827035) (lf 1827035)) (node (lf 3490073) (lf 7231889380094826070054) (lf 3490073) (lf 3490073))) (node (node (lf 10403094675) (lf 702640711002193936) (lf 10403094675) (lf 10403094675)) (node (lf 12550758555) (lf 1080976072432812078) (lf 12550758555) (lf 12550758555)) (node (lf 66528037642281) (lf 1098986074036666436) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162439) (lf 111063023321162) (lf 3162439) (lf 3162439))) (node (node (lf 14832378013) (lf 113254932512792) (lf 14832378013) (lf 14832378013)) (node (lf 1613961) (lf 1135039061183922288) (lf 1613961) (lf 1613961)) (node (lf 7718199347) (lf 7453232278088559411208) (lf 7718199347) (lf 7718199347)) (lf 3178869)) (node (node (lf 88859811084653856798556166) (lf 918836589034422300) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14832787653) (lf 1004396185324437524) (lf 14832787653) (lf 14832787653)) (node (lf 14020102025499227619436) (lf 1098979474081218580) (lf 14020102025499227619436) (lf 14020102025499227619436)) (lf 89620667170844))))) (node (node (node (node (node (lf 90117) (lf 981874339434151964) (lf 90117) (lf 90117)) (node (lf 819750800901554310) (lf 85768349941788) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1810581) (lf 882786897200971796) (lf 1810581) (lf 1810581)) (node (lf 17249050869) (lf 9003056024455457079316) (lf 17249050869) (lf 17249050869))) (node (node (lf 9740061028098951421956) (lf 13691543616) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 8929061901273753084066) (lf 981897974504865832) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 843877) (lf 1099000915765919782) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 828760199111524390) (lf 3490077) (lf 3490077))) (node (node (lf 12013756563) (lf 9297861653864642740240) (lf 12013756563) (lf 12013756563)) (node (lf 12550840477) (lf 98962489475124) (lf 12550840477) (lf 12550840477)) (node (lf 13282196226605860028456) (lf 1004418178912763974) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3342663) (lf 134152767570028) (lf 3342663) (lf 3342663))) (node (node (lf 270359) (lf 112162266054680) (lf 270359) (lf 270359)) (node (lf 50033081278475) (lf 981897974907617358) (lf 50033081278475) (lf 50033081278475)) (node (lf 16577880275) (lf 6567806576947399835656) (lf 16577880275) (lf 16577880275)) (lf 3424633))) (node (node (node (lf 1597575) (lf 131952334995496) (lf 1597575) (lf 1597575)) (node (lf 90068884532267570048622626) (lf 85769960816668) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 67626206978131) (lf 765702100834664484) (lf 67626206978131) (lf 67626206978131)) (node (lf 2056431) (lf 7305676355290286866468) (lf 2056431) (lf 2056431))) (node (node (lf 13624500363) (lf 13691805782) (lf 13624500363) (lf 13624500363)) (node (lf 12148170901) (lf 138546787581992) (lf 12148170901) (lf 12148170901)) (node (lf 1990891) (lf 122607895986226) (lf 1990891) (lf 1990891)) (node (lf 3424553) (lf 1044926380263669798) (lf 3424553) (lf 3424553))) (node (node (lf 810733704834072708) (lf 918834389205827600) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1564847) (lf 98964100350004) (lf 1564847) (lf 1564847)) (node (lf 68727060930667) (lf 1099000918181838922) (lf 68727060930667) (lf 68727060930667)) (lf 3293523)) (node (node (lf 1826967) (lf 113255469662232) (lf 1826967) (lf 1826967)) (node (lf 8634058124478159274122) (lf 1135039055815114848) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16443662517) (lf 1044936277747367944) (lf 16443662517) (lf 16443662517)) (lf 3539327))) (node (node (node (lf 11074084997) (lf 95668450885678) (lf 11074084997) (lf 11074084997)) (node (lf 1433647) (lf 819754091852234792) (lf 1433647) (lf 1433647)) (node (lf 9224371956933029675162) (lf 1004418176631062564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8657969217) (lf 990893084097871908) (lf 8657969217) (lf 8657969217))) (node (node (lf 5301723147) (lf 1080977171206242382) (lf 5301723147) (lf 5301723147)) (node (lf 101717107957927) (lf 6442975276) (lf 101717107957927) (lf 101717107957927)) (node (lf 7852564517) (lf 111063023042623) (lf 7852564517) (lf 7852564517)) (node (lf 3277107) (lf 8560172049193664806954) (lf 3277107) (lf 3277107))) (node (node (lf 3959660571) (lf 79171280355344) (lf 3959660571) (lf 3959660571)) (node (lf 178125514752004) (lf 6443155520) (lf 178125514752004) (lf 178125514752004)) (node (lf 16175194319) (lf 1099005865245966440) (lf 16175194319) (lf 16175194319)) (lf 3342685)) (node (node (lf 303139) (lf 112160655343644) (lf 303139) (lf 303139)) (node (lf 1071978770998050958) (lf 860280996443275272) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 70926621122665) (lf 6125057704176870785044) (lf 70926621122665) (lf 70926621122665)) (lf 1135014318145765392))) (node (node (node (lf 10134560903) (lf 107214464090164) (lf 10134560903) (lf 10134560903)) (node (lf 16107552912) (lf 1080966172666970152) (lf 16107552912) (lf 16107552912)) (node (lf 139103053766861) (lf 101166210342950) (lf 139103053766861) (lf 139103053766861)) (node (lf 3260681) (lf 909817291930681380) (lf 3260681) (lf 3260681))) (node (node (lf 1187983) (lf 13087211616) (lf 1187983) (lf 1187983)) (node (lf 12416630964) (lf 119853210615852) (lf 12416630964) (lf 12416630964)) (node (lf 16040927463) (lf 945863686705791044) (lf 16040927463) (lf 16040927463)) (node (lf 3440961) (lf 9002902918560800620594) (lf 3440961) (lf 3440961))) (node (node (lf 1279039888305635348) (lf 1134992876326060056) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 12027736550504384708614) (lf 131955086458966) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16175194345) (lf 7305649318299359805448) (lf 16175194345) (lf 16175194345)) (lf 3309929)) (node (node (lf 98967120789636) (lf 1080949679992438812) (lf 98967120789636) (lf 98967120789636)) (node (lf 12470512453668972421186) (lf 74774039224328) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16846315739) (lf 8560054943508725055508) (lf 16846315739) (lf 16846315739)) (lf 13087014936)))) (node (node (node (node (lf 155655) (lf 1080953531236483100) (lf 155655) (lf 155655)) (node (lf 8486322024707295297670) (lf 112160655720476) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16443482309) (lf 1004418175557320724) (lf 16443482309) (lf 16443482309)) (node (lf 1056887) (lf 828753601907441700) (lf 1056887) (lf 1056887))) (node (node (lf 5033287691) (lf 13086933056) (lf 5033287691) (lf 5033287691)) (node (lf 1482805) (lf 1135020364117164072) (lf 1482805) (lf 1482805)) (node (lf 843811) (lf 882798991828877354) (lf 843811) (lf 843811)) (node (lf 3440927) (lf 891813892429758502) (lf 3440927) (lf 3440927))) (node (node (lf 15944596496403) (lf 112159850037264) (lf 15944596496403) (lf 15944596496403)) (node (lf 12483723420) (lf 981896881033134132) (lf 12483723420) (lf 12483723420)) (node (lf 1925227) (lf 108858899480639) (lf 1925227) (lf 1925227)) (node (lf 3260747) (lf 1044942872938086468) (lf 3260747) (lf 3260747))) (node (node (lf 221199) (lf 98964099989528) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 119853210615894) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16309182643) (lf 7453250292487068925960) (lf 16309182643) (lf 16309182643)) (lf 3539321))) (node (node (node (lf 1335443) (lf 102265520603180) (lf 1335443) (lf 1335443)) (node (lf 102816082649227) (lf 4295327784) (lf 102816082649227) (lf 102816082649227)) (node (lf 50033349713947) (lf 101166076125220) (lf 50033349713947) (lf 50033349713947)) (node (lf 1958111) (lf 9002776810074652622884) (lf 1958111) (lf 1958111))) (node (node (lf 10537279621) (lf 13690994755) (lf 10537279621) (lf 10537279621)) (node (lf 12416622741) (lf 112162266054700) (lf 12416622741) (lf 12416622741)) (node (lf 1990819) (lf 1004411580500721714) (lf 1990819) (lf 1990819)) (node (lf 3162411) (lf 8560090984400371990570) (lf 3162411) (lf 3162411))) (node (node (lf 5838675991) (lf 79172890787856) (lf 5838675991) (lf 5838675991)) (node (lf 1441222253865320480) (lf 1080976072969682998) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 68726792429613) (lf 1044957723190165586) (lf 68726792429613) (lf 68726792429613)) (lf 3490135)) (node (node (lf 2214830097) (lf 6443155480) (lf 2214830097) (lf 2214830097)) (node (lf 120960038027460) (lf 122606687084582) (lf 120960038027460) (lf 120960038027460)) (node (lf 16443547829) (lf 8117450172732132589576) (lf 16443547829) (lf 16443547829)) (lf 13691805731))) (node (node (node (lf 11074183301) (lf 981880387217866798) (lf 11074183301) (lf 11074183301)) (node (lf 11142328850567594819598) (lf 981883680853491752) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725987057755) (lf 1044925280483532836) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162371) (lf 7305793448880598712356) (lf 3162371) (lf 3162371))) (node (node (lf 11745239183) (lf 10939531350) (lf 11745239183) (lf 11745239183)) (node (lf 135802102669463) (lf 13690912812) (lf 135802102669463) (lf 135802102669463)) (node (lf 15638241445) (lf 122609640865874) (lf 15638241445) (lf 15638241445)) (node (lf 3359031) (lf 8560199070791429079082) (lf 3359031) (lf 3359031))) (node (node (lf 10537361547) (lf 9298140877041540218896) (lf 10537361547) (lf 10537361547)) (node (lf 1679557) (lf 131948912312384) (lf 1679557) (lf 1679557)) (node (lf 16040911055) (lf 134148204101727) (lf 16040911055) (lf 16040911055)) (lf 3440993)) (node (node (lf 1351843) (lf 85768349745180) (lf 1351843) (lf 1351843)) (node (lf 6510206993) (lf 122607895642120) (lf 6510206993) (lf 6510206993)) (node (lf 1693423836756623464) (lf 7231862348601457147924) (lf 1693423836756623464) (lf 1693423836756623464)) (lf 13086588952))) (node (node (node (lf 13355835527) (lf 100066497396790) (lf 13355835527) (lf 13355835527)) (node (lf 1466419) (lf 119852807749672) (lf 1466419) (lf 1466419)) (node (lf 139103053652125) (lf 882796792805621798) (lf 139103053652125) (lf 139103053652125)) (node (lf 3178773) (lf 9002956954059747770404) (lf 3178773) (lf 3178773))) (node (node (lf 1204243) (lf 138551552344184) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 8053850156) (lf 1531963) (lf 1531963)) (node (lf 16040911015) (lf 1004423676336767044) (lf 16040911015) (lf 16040911015)) (node (lf 3547567) (lf 945863686236028996) (lf 3547567) (lf 3547567))) (node (node (lf 1279072873654468628) (lf 113254932480024) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 1630405) (lf 1080983771027472474) (lf 1630405) (lf 1630405)) (node (lf 7986913395) (lf 8560027915313891016712) (lf 7986913395) (lf 7986913395)) (lf 3244397)) (node (node (lf 1026919682161262724) (lf 918829991964557340) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 16309248211) (lf 1099000913752653832) (lf 16309248211) (lf 16309248211)) (node (lf 16846119099) (lf 9002812830075578630164) (lf 16846119099) (lf 16846119099)) (lf 89620667007004)))) (node (node (node (node (lf 1106053) (lf 1135014318951071772) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 112160655999004) (lf 57727112224777) (lf 57727112224777)) (node (lf 65426781003847) (lf 105013293449236) (lf 65426781003847) (lf 65426781003847)) (node (lf 909407) (lf 7748380198661611896868) (lf 909407) (lf 909407))) (node (node (lf 1171595) (lf 13087014976) (lf 1171595) (lf 1171595)) (node (lf 64324987297813) (lf 1080983764853276712) (lf 64324987297813) (lf 64324987297813)) (node (lf 1925349) (lf 1004413778987139114) (lf 1925349) (lf 1925349)) (node (lf 3178789) (lf 101166210711590) (lf 3178789) (lf 3178789))) (node (node (lf 10182728842672787832836) (lf 810727101253910544) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 16912908444) (lf 927840485056823348) (lf 16912908444) (lf 16912908444)) (node (lf 7449960523) (lf 1099000917913403462) (lf 7449960523) (lf 7449960523)) (node (lf 3211601) (lf 1044943972449714246) (lf 3211601) (lf 3211601))) (node (node (lf 86441664369572614215221262) (lf 6442975256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 113813212455051) (lf 8053850198) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727597867109) (lf 9002776794681489833992) (lf 68727597867109) (lf 68727597867109)) (lf 3416479))) (node (node (node (lf 1409359877) (lf 113260637044780) (lf 1409359877) (lf 1409359877)) (node (lf 1053937981793255562) (lf 6442811432) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 104576584825608357357895706) (lf 882810541331480612) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8658067577) (lf 7453286336677250744356) (lf 8658067577) (lf 8658067577))) (node (node (lf 85771571773572) (lf 13691805816) (lf 85771571773572) (lf 85771571773572)) (node (lf 12148056213) (lf 98962489376812) (lf 12148056213) (lf 12148056213)) (node (lf 7315726437) (lf 1044957721042681906) (lf 7315726437) (lf 7315726437)) (node (lf 3391789) (lf 909828291207708714) (lf 3391789) (lf 3391789))) (node (node (lf 12282159239) (lf 981896878617214992) (lf 12282159239) (lf 12282159239)) (node (lf 614467) (lf 13690912832) (lf 614467) (lf 614467)) (node (lf 1957999) (lf 1099000918718709842) (lf 1957999) (lf 1957999)) (lf 3440987)) (node (node (lf 4362346521) (lf 1135026961187029016) (lf 4362346521) (lf 4362346521)) (node (lf 5302214671) (lf 122608834625599) (lf 5302214671) (lf 5302214671)) (node (lf 8121147495) (lf 891787500258377736) (lf 8121147495) (lf 8121147495)) (lf 89619861864464))) (node (node (node (lf 1543577607) (lf 1135002774548742190) (lf 1543577607) (lf 1543577607)) (node (lf 11745419407) (lf 837769590141796392) (lf 11745419407) (lf 11745419407)) (node (lf 1567320846489067610) (lf 122606553235492) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3260675) (lf 8560172045895129923620) (lf 3260675) (lf 3260675))) (node (node (lf 11745222791) (lf 119859854442586) (lf 11745222791) (lf 11745222791)) (node (lf 135801968320663) (lf 13691191340) (lf 135801968320663) (lf 135801968320663)) (node (lf 1892455) (lf 14966784108) (lf 1892455) (lf 1892455)) (node (lf 3391803) (lf 9003056036550084984874) (lf 3391803) (lf 3391803))) (node (node (lf 14698111123) (lf 85764859985944) (lf 14698111123) (lf 14698111123)) (node (lf 13758931077) (lf 113263388573774) (lf 13758931077) (lf 13758931077)) (node (lf 62129856946281) (lf 8117233999950018412552) (lf 62129856946281) (lf 62129856946281)) (lf 3162467)) (node (node (lf 1351717) (lf 783712100156801052) (lf 1351717) (lf 1351717)) (node (lf 184724396556304) (lf 891787499385962504) (lf 184724396556304) (lf 184724396556304)) (node (lf 8389615723) (lf 738671709997269012) (lf 8389615723) (lf 8389615723)) (lf 13691543576))) (node (node (node (lf 7305658333200028598407) (lf 102265520652346) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 92487031319405306755432466) (lf 138546787123240) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 778331) (lf 945860936248999974) (lf 778331) (lf 778331)) (node (lf 3375385) (lf 1098968476817391652) (lf 3375385) (lf 3375385))) (node (node (lf 5570224147) (lf 1134986279256260624) (lf 5570224147) (lf 5570224147)) (node (lf 12550824107) (lf 918836590242381870) (lf 12550824107) (lf 12550824107)) (node (lf 1908841) (lf 107764958199876) (lf 1908841) (lf 1908841)) (node (lf 3260741) (lf 1044943977549987910) (lf 3260741) (lf 3260741))) (node (node (lf 14832345243) (lf 98959536521240) (lf 14832345243) (lf 14832345243)) (node (lf 1630345) (lf 13691191392) (lf 1630345) (lf 1630345)) (node (lf 7986896979) (lf 828753600028393480) (lf 7986896979) (lf 7986896979)) (lf 3408241)) (node (node (lf 56628003282983) (lf 810733701276532764) (lf 56628003282983) (lf 56628003282983)) (node (lf 1728709) (lf 860278798225293332) (lf 1728709) (lf 1728709)) (node (lf 70926889558125) (lf 990893083024130068) (lf 70926889558125) (lf 70926889558125)) (lf 878300893853155356)))) (node (node (node (node (lf 1597573) (lf 13691543592) (lf 1597573) (lf 1597573)) (node (lf 32438747504683) (lf 85768350122012) (lf 32438747504683) (lf 32438747504683)) (node (lf 12618104422856248672278) (lf 1098959680724262932) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2105583) (lf 9002758795676143108132) (lf 2105583) (lf 2105583))) (node (node (lf 11476787339) (lf 138549404860480) (lf 11476787339) (lf 11476787339)) (node (lf 101716973740197) (lf 8053850152) (lf 101716973740197) (lf 101716973740197)) (node (lf 1925351) (lf 122606955888682) (lf 1925351) (lf 1925351)) (node (lf 3309861) (lf 882796793678037030) (lf 3309861) (lf 3309861))) (node (node (lf 10182836931263069331460) (lf 7600869285471334072336) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 516151) (lf 98964100268084) (lf 516151) (lf 516151)) (node (lf 16846250187) (lf 1044946171204460618) (lf 16846250187) (lf 16846250187)) (lf 3342673)) (node (node (lf 1269903) (lf 13690994712) (lf 1269903) (lf 1269903)) (node (lf 8634058124478226456770) (lf 1135026961187078234) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13724918087124272316468) (lf 882806691161735176) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3383707))) (node (node (node (lf 4630683653) (lf 10939531308) (lf 4630683653) (lf 4630683653)) (node (lf 164929764409380) (lf 819750793317302312) (lf 164929764409380) (lf 164929764409380)) (node (lf 120410684874907) (lf 909817291058266148) (lf 120410684874907) (lf 120410684874907)) (node (lf 8658034801) (lf 882806693040783396) (lf 8658034801) (lf 8658034801))) (node (node (lf 112160656195716) (lf 981897979403911246) (lf 112160656195716) (lf 112160656195716)) (node (lf 1499191) (lf 100061329932332) (lf 1499191) (lf 1499191)) (node (lf 7852630117) (lf 1099000916571226162) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 101166479147050) (lf 3457327) (lf 3457327))) (node (node (lf 1261025489527685140) (lf 1135019265948090384) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 1663171) (lf 13691191360) (lf 1663171) (lf 1663171)) (node (lf 7449731119) (lf 122610311331932) (lf 7449731119) (lf 7449731119)) (lf 3195229)) (node (node (lf 6510092321) (lf 138546787581976) (lf 6510092321) (lf 6510092321)) (node (lf 61028197556239) (lf 1004384089891045384) (lf 61028197556239) (lf 61028197556239)) (node (lf 7986667575) (lf 945830695786921992) (lf 7986667575) (lf 7986667575)) (lf 89619862126608))) (node (node (node (lf 4764852231) (lf 927840490224205876) (lf 4764852231) (lf 4764852231)) (node (lf 8781505959233624260750) (lf 981884780365135912) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1567320846489067548) (lf 860280998456541222) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3326211) (lf 8560181053094384680996) (lf 3326211) (lf 3326211))) (node (node (lf 1187857) (lf 1135026965952036954) (lf 1187857) (lf 1187857)) (node (lf 9076653869361651826838) (lf 113257751363628) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 7047274535) (lf 1004411581708681284) (lf 7047274535) (lf 7047274535)) (node (lf 3522875) (lf 1098979476094484530) (lf 3522875) (lf 3522875))) (node (node (lf 8043618171440365453450) (lf 927827290380009496) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 56630687883271) (lf 113263388852302) (lf 56630687883271) (lf 56630687883271)) (node (lf 7584194665) (lf 6272631650169745866760) (lf 7584194665) (lf 7584194665)) (lf 3309923)) (node (node (lf 88255274414894044227608610) (lf 927827290380140572) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 184725470445584) (lf 1004423672310235144) (lf 184725470445584) (lf 184725470445584)) (node (lf 16980599027) (lf 747678909252026388) (lf 16980599027) (lf 16980599027)) (lf 13086933016))) (node (node (node (lf 22541666230281) (lf 102265520914490) (lf 22541666230281) (lf 22541666230281)) (node (lf 133602945179827) (lf 13690994728) (lf 133602945179827) (lf 133602945179827)) (node (lf 1827023) (lf 105014501408806) (lf 1827023) (lf 1827023)) (node (lf 3522841) (lf 7305676356389798494246) (lf 3522841) (lf 3522841))) (node (node (lf 12013707411) (lf 918820095554453520) (lf 12013707411) (lf 12013707411)) (node (lf 16845856939) (lf 819754093999734836) (lf 16845856939) (lf 16845856939)) (node (lf 13282196226605860044900) (lf 1098986069003329604) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3211591) (lf 115461069832274) (lf 3211591) (lf 3211591))) (node (node (lf 1286293) (lf 119852807585816) (lf 1286293) (lf 1286293)) (node (lf 15637979273) (lf 138552156323960) (lf 15637979273) (lf 15637979273)) (node (lf 16577896691) (lf 7748380183268449107976) (lf 16577896691) (lf 16577896691)) (lf 3277173)) (node (node (lf 88859811120682653817520134) (lf 112160655540252) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16443482323) (lf 1004400583371014164) (lf 16443482323) (lf 16443482323)) (node (lf 14020102025499227619420) (lf 9002893894868871446548) (lf 14020102025499227619420) (lf 14020102025499227619420)) (lf 107212853215260))))) (node (node (node (node (node (lf 155653) (lf 981891931620196380) (lf 155653) (lf 155653)) (node (lf 1035927981531652258) (lf 1080949679992602652) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 2007237) (lf 1004410478975811604) (lf 2007237) (lf 2007237)) (node (lf 17249050845) (lf 1098959680724369428) (lf 17249050845) (lf 17249050845))) (node (node (lf 79174032212100) (lf 13691805760) (lf 79174032212100) (lf 79174032212100)) (node (lf 8929043885775664726162) (lf 113256140750888) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 876647) (lf 1004400584847409194) (lf 876647) (lf 876647)) (node (lf 3522845) (lf 801732000385220646) (lf 3522845) (lf 3522845))) (node (node (lf 14161240211) (lf 79167790317584) (lf 14161240211) (lf 14161240211)) (node (lf 16980074677) (lf 98964100087860) (lf 16980074677) (lf 16980074677)) (node (lf 16175145191) (lf 990900776048754758) (lf 16175145191) (lf 16175145191)) (node (lf 3162443) (lf 7453376426261984362564) (lf 3162443) (lf 3162443))) (node (node (lf 270351) (lf 981883680853491736) (lf 270351) (lf 270351)) (node (lf 12175328519692063694914) (lf 8855419053356566134862) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577880243) (lf 828755799051681800) (lf 16577880243) (lf 16577880243)) (lf 3449251))) (node (node (node (lf 1204363) (lf 10939727912) (lf 1204363) (lf 1204363)) (node (lf 90068884478223274941366282) (lf 1134992876326617116) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 51133398278171) (lf 1004396186398179364) (lf 51133398278171) (lf 51133398278171)) (node (lf 2056415) (lf 7453250307880231714852) (lf 2056415) (lf 2056415))) (node (node (lf 10537279627) (lf 119860459233370) (lf 10537279627) (lf 10537279627)) (node (lf 16443154611) (lf 112161863352364) (lf 16443154611) (lf 16443154611)) (node (lf 1925315) (lf 882810542271004722) (lf 1925315) (lf 1925315)) (node (lf 3457321) (lf 1098969576329019430) (lf 3457321) (lf 3457321))) (node (node (lf 1237015) (lf 112159850233872) (lf 1237015) (lf 1237015)) (node (lf 175926223028256) (lf 1080962874669400116) (lf 175926223028256) (lf 175926223028256)) (node (lf 68726792478765) (lf 990907373118521426) (lf 68726792478765) (lf 68726792478765)) (lf 3359063)) (node (node (lf 1826959) (lf 981897974504865816) (lf 1826959) (lf 1826959)) (node (lf 13758980293) (lf 138546787582048) (lf 13758980293) (lf 13758980293)) (node (lf 16980549861) (lf 101164197445640) (lf 16980549861) (lf 16980549861)) (lf 89620667195420))) (node (node (node (lf 1220741) (lf 107214061174830) (lf 1220741) (lf 1220741)) (node (lf 25841409253391) (lf 98960341893160) (lf 25841409253391) (lf 25841409253391)) (node (lf 9224371956933029609626) (lf 990896932388569124) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8657838145) (lf 1044936279626416164) (lf 8657838145) (lf 8657838145))) (node (node (lf 5301723143) (lf 113260637388878) (lf 5301723143) (lf 5301723143)) (node (lf 135802102669491) (lf 131948912050220) (lf 135802102669491) (lf 135802102669491)) (node (lf 6778560549) (lf 122609103994954) (lf 6778560549) (lf 6778560549)) (node (lf 3309875) (lf 7453376411968333201450) (lf 3309875) (lf 3309875))) (node (node (lf 6107144219) (lf 1134986279256768528) (lf 6107144219) (lf 6107144219)) (node (lf 1459221259480481796) (lf 119853210615872) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16175194287) (lf 1099005860212703327) (lf 16175194287) (lf 16175194287)) (lf 3318163)) (node (node (lf 319523) (lf 927827290380107804) (lf 319523) (lf 319523)) (node (lf 1071978770998018190) (lf 1004396184519131144) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 13872528070710259515496) (lf 6272631656766815633428) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 89620666875928))) (node (node (node (lf 11208302727) (lf 98966986227764) (lf 11208302727) (lf 11208302727)) (node (lf 16107552912) (lf 13690732584) (lf 16107552912) (lf 16107552912)) (node (lf 16980353229) (lf 105015709843494) (lf 16980353229) (lf 16980353229)) (node (lf 3293449) (lf 9002920925262728740900) (lf 3293449) (lf 3293449))) (node (node (lf 10805715081) (lf 138549404860512) (lf 10805715081) (lf 10805715081)) (node (lf 12416630964) (lf 119854821228588) (lf 12416630964) (lf 12416630964)) (node (lf 16577798375) (lf 945863680263340100) (lf 16577798375) (lf 16577798375)) (node (lf 3473729) (lf 9003056040948131495986) (lf 3473729) (lf 3473729))) (node (node (lf 10478164982626875818004) (lf 2953117720) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 15503843527) (lf 13691191382) (lf 15503843527) (lf 15503843527)) (node (lf 17248952553) (lf 7453223270889304653832) (lf 17248952553) (lf 17248952553)) (lf 3342697)) (node (node (lf 125356406513826) (lf 85769960390684) (lf 125356406513826) (lf 125356406513826)) (node (lf 12470404365078690807826) (lf 122604674187272) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846315707) (lf 9002776801278559600660) (lf 16846315707) (lf 16846315707)) (lf 13087211544)))) (node (node (node (node (lf 286727) (lf 107212853674012) (lf 286727) (lf 286727)) (node (lf 22542605918217) (lf 981896879422521372) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832672917) (lf 990873288258060308) (lf 14832672917) (lf 14832672917)) (node (lf 1056863) (lf 7231871364596804927524) (lf 1056863) (lf 1056863))) (node (node (lf 2885902347) (lf 119857706909760) (lf 2885902347) (lf 2885902347)) (node (lf 29140480991253) (lf 6443155496) (lf 29140480991253) (lf 29140480991253)) (node (lf 942187) (lf 1004410480452206634) (lf 942187) (lf 942187)) (node (lf 3473695) (lf 909828290939273254) (lf 3473695) (lf 3473695))) (node (node (lf 29139004497941) (lf 79171279978512) (lf 29139004497941) (lf 29139004497941)) (node (lf 16912957620) (lf 112162266415156) (lf 16912957620) (lf 16912957620)) (node (lf 7449976939) (lf 108858899685446) (lf 7449976939) (lf 7449976939)) (node (lf 3293515) (lf 1098986069003436100) (lf 3293515) (lf 3293515))) (node (node (lf 516123) (lf 1135006070465789976) (lf 516123) (lf 516123)) (node (lf 99740291233317385788735498) (lf 1080983764853276758) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9224480056519836713138) (lf 8117333079141820743688) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3187075))) (node (node (node (lf 1597587) (lf 10939269164) (lf 1597587) (lf 1597587)) (node (lf 129205167055019) (lf 13690568744) (lf 129205167055019) (lf 129205167055019)) (node (lf 67626072694811) (lf 105015709827108) (lf 67626072694811) (lf 67626072694811)) (node (lf 1958079) (lf 828760198977306660) (lf 1958079) (lf 1958079))) (node (node (lf 13758505093) (lf 13691805792) (lf 13758505093) (lf 13758505093)) (node (lf 16443187381) (lf 927840484519739436) (lf 16443187381) (lf 16443187381)) (node (lf 1597603) (lf 1004413779524010034) (lf 1597603) (lf 1597603)) (node (lf 3309867) (lf 9002812842170206535722) (lf 3309867) (lf 3309867))) (node (node (lf 5838659591) (lf 1134986279256588304) (lf 5838659591) (lf 5838659591)) (node (lf 1597507) (lf 112162669068346) (lf 1597507) (lf 1597507)) (node (lf 13429788193594314408036) (lf 115455969452114) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3539287)) (node (node (lf 4362346525) (lf 131948912230424) (lf 4362346525) (lf 4362346525)) (node (lf 1695823) (lf 14966784063) (lf 1695823) (lf 1695823)) (node (lf 1135041812513980596) (lf 882780301003620360) (lf 1135041812513980596) (lf 1135041812513980596)) (lf 119857706909763))) (node (node (node (lf 13221798021) (lf 95668451147822) (lf 13221798021) (lf 13221798021)) (node (lf 11745452199) (lf 98962489376808) (lf 11745452199) (lf 11745452199)) (node (lf 53332555816989) (lf 1044957720103157796) (lf 53332555816989) (lf 53332555816989)) (node (lf 3187075) (lf 7453367401470543560740) (lf 3187075) (lf 3187075))) (node (node (lf 13892722831) (lf 13087014998) (lf 13892722831) (lf 13892722831)) (node (lf 100617327796375) (lf 119860458373164) (lf 100617327796375) (lf 100617327796375)) (node (lf 16443547813) (lf 122610311954524) (lf 16443547813) (lf 16443547813)) (node (lf 3424567) (lf 9002920928561263624234) (lf 3424567) (lf 3424567))) (node (node (lf 12550643867) (lf 79172891050000) (lf 12550643867) (lf 12550643867)) (node (lf 1876165) (lf 8053850176) (lf 1876165) (lf 1876165)) (node (lf 16040911023) (lf 134155384815724) (lf 16040911023) (lf 16040911023)) (lf 3490145)) (node (node (lf 1368227) (lf 1080949679992406044) (lf 1368227) (lf 1368227)) (node (lf 7583948817) (lf 882810539452432392) (lf 7583948817) (lf 7583948817)) (node (lf 1693423836756607080) (lf 7305649324896429572116) (lf 1693423836756607080) (lf 1693423836756607080)) (lf 107214463729688))) (node (node (node (lf 11208417415) (lf 981884785264377910) (lf 11208417415) (lf 11208417415)) (node (lf 92484965266054652776169490) (lf 6442975272) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1135028616763637916) (lf 1004410480183771174) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3277077) (lf 8560280132286187012132) (lf 3277077) (lf 3277077))) (node (node (lf 3422724115) (lf 79169132363792) (lf 3422724115) (lf 3422724115)) (node (lf 32439015923739) (lf 138546787385388) (lf 32439015923739) (lf 32439015923739)) (node (lf 16577781959) (lf 1044942878508122180) (lf 16577781959) (lf 16577781959)) (node (lf 3178821) (lf 990899682509815876) (lf 3178821) (lf 3178821))) (node (node (lf 1279072873855819796) (lf 119852807553048) (lf 1279072873855819796) (lf 1279072873855819796)) (node (lf 15637995717) (lf 119860458618970) (lf 15637995717) (lf 15637995717)) (node (lf 8255348851) (lf 738665112927502344) (lf 8255348851) (lf 8255348851)) (lf 3309933)) (node (node (lf 1368103) (lf 918833290499489820) (lf 1368103) (lf 1368103)) (node (lf 14698569875) (lf 860277698713649172) (lf 14698569875) (lf 14698569875)) (node (lf 2072701) (lf 882806691967041556) (lf 2072701) (lf 2072701)) (lf 783715955829489692)))) (node (node (node (node (lf 1138821) (lf 10939105320) (lf 1138821) (lf 1138821)) (node (lf 1333122667058085924) (lf 1135019266753396764) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 47834326425623) (lf 81371108990996) (lf 47834326425623) (lf 47834326425623)) (node (lf 115457138689183988937637950) (lf 8117315080136474017828) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1269899) (lf 131952334995520) (lf 1269899) (lf 1269899)) (node (lf 1387172460461703188) (lf 119854821228584) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1990885) (lf 1004423674591936554) (lf 1990885) (lf 1990885)) (node (lf 3195173) (lf 1098979475289178150) (lf 3195173) (lf 3195173))) (node (node (lf 10182836931263069331474) (lf 112159850070032) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 1564735) (lf 927840485727911988) (lf 1564735) (lf 1564735)) (node (lf 7181262891) (lf 1004418179181199434) (lf 7181262891) (lf 7181262891)) (node (lf 3244369) (lf 1044946171472969802) (lf 3244369) (lf 3244369))) (node (node (lf 1319067) (lf 113263388508184) (lf 1319067) (lf 1319067)) (node (lf 129207314784459) (lf 138546787385430) (lf 129207314784459) (lf 129207314784459)) (node (lf 68727597867061) (lf 828760197098258440) (lf 68727597867061) (lf 68727597867061)) (lf 3506557))) (node (node (node (lf 2483101701) (lf 10939449388) (lf 2483101701) (lf 2483101701)) (node (lf 1053944578863022218) (lf 131948911886376) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 104576584825607806998102042) (lf 882795693293994020) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8658067569) (lf 8117369123332002562084) (lf 8658067569) (lf 8658067569))) (node (node (lf 112159850840196) (lf 138552156643452) (lf 112159850840196) (lf 112159850840196)) (node (lf 16443154597) (lf 1080962874132037676) (lf 16443154597) (lf 16443154597)) (node (lf 7852597349) (lf 105015306715186) (lf 7852597349) (lf 7852597349)) (node (lf 3457325) (lf 945857088226738218) (lf 3457325) (lf 3457325))) (node (node (lf 100065692762246) (lf 112159850496016) (lf 100065692762246) (lf 100065692762246)) (node (lf 680003) (lf 119860458373184) (lf 680003) (lf 680003)) (node (lf 7584211023) (lf 1044956066809110620) (lf 7584211023) (lf 7584211023)) (lf 3490139)) (node (node (lf 6509830169) (lf 131948912312344) (lf 6509830169) (lf 6509830169)) (node (lf 7449731143) (lf 122609103093823) (lf 7449731143) (lf 7449731143)) (node (lf 8121147479) (lf 7748542312855034740744) (lf 8121147479) (lf 8121147479)) (lf 107212047908880))) (node (node (node (lf 2617319431) (lf 1135014320159031342) (lf 2617319431) (lf 2617319431)) (node (lf 16040452263) (lf 100059853537320) (lf 16040452263) (lf 16040452263)) (node (lf 1567305453124927516) (lf 1098983323445657636) (lf 1567305453124927516) (lf 1567305453124927516)) (node (lf 3285391) (lf 882795694166409252) (lf 3285391) (lf 3285391))) (node (node (lf 13892706439) (lf 1080983768276009050) (lf 13892706439) (lf 13892706439)) (node (lf 7010591510958326464662) (lf 138552156323884) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7449944167) (lf 134153237889140) (lf 7449944167) (lf 7449944167)) (node (lf 3440955) (lf 882806693980307506) (lf 3440955) (lf 3440955))) (node (node (lf 12550627467) (lf 810733698323546136) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 981897982155374670) (lf 1630279) (lf 1630279)) (node (lf 7584211053) (lf 666607518889443336) (lf 7584211053) (lf 7584211053)) (lf 3195235)) (node (node (lf 29140078370853) (lf 810733698323677212) (lf 29140078370853) (lf 29140078370853)) (node (lf 184725470298128) (lf 1004411577682149384) (lf 184725470298128) (lf 184725470298128)) (node (lf 8389615707) (lf 9002749779680795328532) (lf 8389615707) (lf 8389615707)) (lf 13691805720))) (node (node (node (lf 1122313) (lf 107214866481210) (lf 1122313) (lf 1122313)) (node (lf 92487031319406406267060242) (lf 113263388508200) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 778327) (lf 1004418176765280294) (lf 778327) (lf 778327)) (node (lf 3408153) (lf 6567806593440074252326) (lf 3408153) (lf 3408153))) (node (node (lf 5570453523) (lf 702640709391581200) (lf 5570453523) (lf 5570453523)) (node (lf 12550824091) (lf 981896880630480942) (lf 12550824091) (lf 12550824091)) (node (lf 66527500754985) (lf 107759388057668) (lf 66527500754985) (lf 66527500754985)) (node (lf 3293509) (lf 108864000065606) (lf 3293509) (lf 3293509))) (node (node (lf 14832345243) (lf 4295327768) (lf 14832345243) (lf 14832345243)) (node (lf 15637995657) (lf 138552156323936) (lf 15637995657) (lf 15637995657)) (node (lf 8255332435) (lf 7231871349203642138632) (lf 8255332435) (lf 8255332435)) (lf 3482023)) (node (node (lf 30239321546759) (lf 8855247889082935050268) (lf 30239321546759) (lf 30239321546759)) (node (lf 2007251) (lf 1004393986301149204) (lf 2007251) (lf 2007251)) (node (lf 70926889492573) (lf 1044936278552674324) (lf 70926889492573) (lf 70926889492573)) (lf 819744752848519196)))) (node (node (node (node (lf 1138823) (lf 113260637044776) (lf 1138823) (lf 1138823)) (node (lf 25841543503883) (lf 85769960734748) (lf 25841543503883) (lf 25841543503883)) (node (lf 12618104422856248573974) (lf 1099000914557960212) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2105567) (lf 6567806592340562624548) (lf 2105567) (lf 2105567))) (node (node (lf 13624270987) (lf 138551552344128) (lf 13624270987) (lf 13624270987)) (node (lf 101716973740181) (lf 138546787385384) (lf 101716973740181) (lf 101716973740181)) (node (lf 1990887) (lf 1098983323848310826) (lf 1990887) (lf 1990887)) (node (lf 3326245) (lf 9002893904764476096550) (lf 3326245) (lf 3326245))) (node (node (lf 12147925139) (lf 810727104206766096) (lf 12147925139) (lf 12147925139)) (node (lf 516143) (lf 981883681256456244) (lf 516143) (lf 516143)) (node (lf 16846250155) (lf 1044957722653294666) (lf 16846250155) (lf 16846250155)) (lf 3162451)) (node (node (lf 1564827) (lf 131955086458904) (lf 1564827) (lf 1564827)) (node (lf 8043708269824413548682) (lf 1080983765390327898) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13724936101522781798452) (lf 891813890416492552) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3408255))) (node (node (node (lf 4630814725) (lf 10939727916) (lf 4630814725) (lf 4630814725)) (node (lf 1351139264859291684) (lf 112161863352360) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 138003407790235) (lf 1004413778584485924) (lf 138003407790235) (lf 138003407790235)) (node (lf 8658034785) (lf 891813892295540772) (lf 8658034785) (lf 8658034785))) (node (node (lf 1171471) (lf 113260637192270) (lf 1171471) (lf 1171471)) (node (lf 11437512784544503578662) (lf 100062001020972) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 7315693637) (lf 107764958822468) (lf 7315693637) (lf 7315693637)) (node (lf 3522863) (lf 1098979475557613610) (lf 3522863) (lf 3522863))) (node (node (lf 1261025489527685128) (lf 927820693847523344) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1728707) (lf 138552156323904) (lf 1728707) (lf 1728707)) (node (lf 110620845065368920025317422) (lf 1099000919389798492) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (lf 3244381)) (node (node (lf 10805813393) (lf 85764860084252) (lf 10805813393) (lf 10805813393)) (node (lf 113813078204559) (lf 738665112055087112) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880247) (lf 8560280116893024223240) (lf 16577880247) (lf 16577880247)) (lf 107212048171024))) (node (node (node (lf 4764917767) (lf 981883685752750132) (lf 4764917767) (lf 4764917767)) (node (lf 16174669969) (lf 1080963973643681832) (lf 16174669969) (lf 16174669969)) (node (lf 14832853197) (lf 1004396186532397094) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 891802893421166628) (lf 3178761) (lf 3178761))) (node (node (lf 1140973577) (lf 131952334995552) (lf 1140973577) (lf 1140973577)) (node (lf 9076653868811560468630) (lf 1135020364117164076) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7449927751) (lf 909834881834975295) (lf 7449927751) (lf 7449927751)) (node (lf 3350935) (lf 7305793456577180106802) (lf 3350935) (lf 3350935))) (node (node (lf 1286173) (lf 85767678558232) (lf 1286173) (lf 1286173)) (node (lf 12027736550504854511682) (lf 1135020369486250062) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8657969261) (lf 6567779555349635563528) (lf 8657969261) (lf 8657969261)) (lf 3342691)) (node (node (lf 88255274378863047984037892) (lf 85767678689308) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1728595) (lf 1044909887320743944) (lf 1728595) (lf 1728595)) (node (lf 16980599019) (lf 9002758786880050085908) (lf 16980599019) (lf 16980599019)) (lf 119857706909720))) (node (node (node (lf 9739988966106397196292) (lf 107214866743354) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 102816485367955) (lf 131955086458920) (lf 102816485367955) (lf 102816485367955)) (node (lf 8657838173) (lf 122606687453222) (lf 8657838173) (lf 8657838173)) (node (lf 3391773) (lf 7453250308979743342630) (lf 3391773) (lf 3391773))) (node (node (lf 14161191059) (lf 702640712478588944) (lf 14161191059) (lf 14161191059)) (node (lf 16845856923) (lf 819754094670823476) (lf 16845856923) (lf 16845856923)) (node (lf 13282160193960349040680) (lf 1099000917779185732) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3227975) (lf 120958627971164) (lf 3227975) (lf 3227975))) (node (node (lf 14832345237) (lf 6442811416) (lf 14832345237) (lf 14832345237)) (node (lf 1908873) (lf 981897974504931406) (lf 1908873) (lf 1908873)) (node (lf 16846332147) (lf 8117315064743311228936) (lf 16846332147) (lf 16846332147)) (lf 3309941)) (node (node (lf 88859811120685952352403462) (lf 927827290380304412) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14832787605) (lf 105015709696020) (lf 14832787605) (lf 14832787605)) (node (lf 14020102025499227553884) (lf 9002902902068126203924) (lf 14020102025499227553884) (lf 14020102025499227553884)) (lf 927831143905607708))))) (node (node (node (node (node (lf 548869) (lf 89620667432988) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 1134992876326354972) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 1613973) (lf 1004411578487455764) (lf 1613973) (lf 1613973)) (node (lf 1153060609606975708) (lf 6272640672762163413028) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1138699) (lf 113260637044800) (lf 1138699) (lf 1138699)) (node (lf 8929061900174174208146) (lf 1080977167783411752) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 942183) (lf 122607895920682) (lf 942183) (lf 942183)) (node (lf 3359007) (lf 9002812839971183280166) (lf 3359007) (lf 3359007))) (node (node (lf 14161436819) (lf 810727101253877776) (lf 14161436819) (lf 14161436819)) (node (lf 16980074653) (lf 927853685504589876) (lf 16980074653) (lf 16980074653)) (node (lf 16175145189) (lf 1004423676470984774) (lf 16175145189) (lf 16175145189)) (node (lf 3195211) (lf 891820485607211076) (lf 3195211) (lf 3195211))) (node (node (lf 778273) (lf 98962489376792) (lf 778273) (lf 778273)) (node (lf 12175256455500754599946) (lf 981897976518230094) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16846315731) (lf 7231889363602151653384) (lf 16846315731) (lf 16846315731)) (lf 3473785))) (node (node (node (lf 1335435) (lf 107214463729708) (lf 1335435) (lf 1335435)) (node (lf 90068884532266470469812234) (lf 1134992876326813724) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 67626206978123) (lf 860285396368900132) (lf 67626206978123) (lf 67626206978123)) (node (lf 2023663) (lf 8560054952304818077732) (lf 2023663) (lf 2023663))) (node (node (lf 13758505099) (lf 13690994723) (lf 13758505099) (lf 13758505099)) (node (lf 134702322573477) (lf 95663954444332) (lf 134702322573477) (lf 134702322573477)) (node (lf 1925283) (lf 882803389875388466) (lf 1925283) (lf 1925283)) (node (lf 3506473) (lf 828760199379959850) (lf 3506473) (lf 3506473))) (node (node (lf 1677910035) (lf 981863889644290064) (lf 1677910035) (lf 1677910035)) (node (lf 175930450911294) (lf 1135006070466347060) (lf 175930450911294) (lf 175930450911294)) (node (lf 62129722662957) (lf 1004423677276291154) (lf 62129722662957) (lf 62129722662957)) (lf 3408215)) (node (node (lf 8191210140627507527822) (lf 113256140750872) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 14832738507) (lf 105012488036360) (lf 14832738507) (lf 14832738507)) (node (lf 139104664461493) (lf 1098979473275912200) (lf 139104664461493) (lf 139104664461493)) (lf 102265520676922))) (node (node (node (lf 1351813) (lf 112161864310830) (lf 1351813) (lf 1351813)) (node (lf 61026049777679) (lf 927840484519739432) (lf 61026049777679) (lf 61026049777679)) (node (lf 9224371956382669815962) (lf 990882084351082532) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17249050865) (lf 101166076493860) (lf 17249050865) (lf 17249050865))) (node (node (lf 5301985295) (lf 1135020368882270286) (lf 5301985295) (lf 5301985295)) (node (lf 101717107859607) (lf 8053588012) (lf 101717107859607) (lf 101717107859607)) (node (lf 16443580645) (lf 115461069619263) (lf 16443580645) (lf 16443580645)) (node (lf 3326259) (lf 8560181056392919564330) (lf 3326259) (lf 3326259))) (node (node (lf 6107389979) (lf 981863890047156240) (lf 6107389979) (lf 6107389979)) (node (lf 1459221259480481796) (lf 1080983764853276736) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 16040943823) (lf 1099005867393450088) (lf 16040943823) (lf 16040943823)) (lf 3375457)) (node (node (lf 352291) (lf 85767678656540) (lf 352291) (lf 352291)) (node (lf 8781650092016033906830) (lf 1004400582565707784) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1693423836756623476) (lf 6567779561946705330196) (lf 1693423836756623476) (lf 1693423836756623476)) (lf 107212852920344))) (node (node (node (lf 13355786375) (lf 107214464286772) (lf 13355786375) (lf 13355786375)) (node (lf 16107552912) (lf 113254932676648) (lf 16107552912) (lf 16107552912)) (node (lf 14832738461) (lf 122607895887910) (lf 14832738461) (lf 14832738461)) (node (lf 3326217) (lf 8560235096289913225252) (lf 3326217) (lf 3326217))) (node (node (lf 1187977) (lf 138551552344160) (lf 1187977) (lf 1187977)) (node (lf 1515702) (lf 1135026961187029036) (lf 1515702) (lf 1515702)) (node (lf 15638257831) (lf 1004418178778546244) (lf 15638257831) (lf 15638257831)) (node (lf 3506497) (lf 1098976173398786098) (lf 3506497) (lf 3506497))) (node (node (lf 10478164982626875818004) (lf 100059182333976) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 13893165191) (lf 138552156323926) (lf 13893165191) (lf 13893165191)) (node (lf 140753663541480) (lf 7748371176069194350600) (lf 140753663541480) (lf 140753663541480)) (lf 3178861)) (node (node (lf 125355399856260) (lf 1134992876326191132) (lf 125355399856260) (lf 125355399856260)) (node (lf 12470512451469747699730) (lf 1098983321566609416) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16846250203) (lf 828760197903564820) (lf 16846250203) (lf 16846250203)) (lf 138549404860440)))) (node (node (node (node (lf 155659) (lf 1134992876326117404) (lf 155659) (lf 155659)) (node (lf 57727112241189) (lf 112160655802396) (lf 57727112241189) (lf 57727112241189)) (node (lf 16443285653) (lf 1004423673115541524) (lf 16443285653) (lf 16443285653)) (node (lf 1007735) (lf 7305658340891777351716) (lf 1007735) (lf 1007735))) (node (node (lf 5033385995) (lf 119859854393408) (lf 5033385995) (lf 5033385995)) (node (lf 64324987412517) (lf 138546787303464) (lf 64324987412517) (lf 64324987412517)) (node (lf 106994141370981130044981282) (lf 1004411579963850794) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490079) (lf 990893084232089638) (lf 3490079) (lf 3490079))) (node (node (lf 29138736029701) (lf 79172890591248) (lf 29138736029701) (lf 29138736029701)) (node (lf 16912957596) (lf 1080976072835465268) (lf 16912957596) (lf 16912957596)) (node (lf 7315742795) (lf 122608834936902) (lf 7315742795) (lf 7315742795)) (node (lf 3342667) (lf 909835983628353606) (lf 3342667) (lf 3342667))) (node (node (lf 516119) (lf 13690732568) (lf 516119) (lf 516119)) (node (lf 120410416455883) (lf 1135026961187029078) (lf 120410416455883) (lf 120410416455883)) (node (lf 2007157) (lf 8560054936911655288840) (lf 2007157) (lf 2007157)) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 13086752812) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 837765199679471754) (lf 113254932512808) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 104576584825608357357961290) (lf 122607895871524) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 9445859000902036996286) (lf 7231925407792333471780) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 13758603409) (lf 131955086876784) (lf 13758603409) (lf 13758603409)) (node (lf 101716973625493) (lf 98961818288172) (lf 101716973625493) (lf 101716973625493)) (node (lf 8929278100447367282850) (lf 1004418177570586674) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326251) (lf 882806693443436586) (lf 3326251) (lf 3326251))) (node (node (lf 5838921751) (lf 927853683088670736) (lf 5838921751) (lf 5838921751)) (node (lf 565315) (lf 1080966172667281466) (lf 565315) (lf 565315)) (node (lf 13429734148749317144620) (lf 122609640243282) (lf 13429734148749317144620) (lf 13429734148749317144620)) (lf 3359067)) (node (node (lf 6509830173) (lf 119853210615832) (lf 6509830173) (lf 6509830173)) (node (lf 5302214727) (lf 12819300447) (lf 5302214727) (lf 5302214727)) (node (lf 2023543) (lf 9002893888271801679880) (lf 2023543) (lf 2023543)) (lf 89619861667856))) (node (node (node (lf 1105927) (lf 107214061436974) (lf 1105927) (lf 1105927)) (node (lf 11745452175) (lf 1080962874132037672) (lf 11745452175) (lf 11745452175)) (node (lf 68725718605853) (lf 105014367191076) (lf 68725718605853) (lf 68725718605853)) (node (lf 3219847) (lf 7748515306650433257508) (lf 3219847) (lf 3219847))) (node (node (lf 11745222795) (lf 138551552344150) (lf 11745222795) (lf 11745222795)) (node (lf 135801968418983) (lf 13690994732) (lf 135801968418983) (lf 135801968418983)) (node (lf 15369543845) (lf 127556168122472) (lf 15369543845) (lf 15369543845)) (node (lf 3506487) (lf 8560280135584721895466) (lf 3506487) (lf 3506487))) (node (node (lf 14698127515) (lf 1134986279256850448) (lf 14698127515) (lf 14698127515)) (node (lf 1613957) (lf 138546787385408) (lf 1613957) (lf 1613957)) (node (lf 16040714415) (lf 6272559592575707807752) (lf 16040714415) (lf 16040714415)) (lf 3514795)) (node (node (lf 1400995) (lf 85769960357916) (lf 1400995) (lf 1400995)) (node (lf 7584096273) (lf 882780300131205128) (lf 7584096273) (lf 7584096273)) (node (lf 2056315) (lf 7453223277486374420500) (lf 2056315) (lf 2056315)) (lf 102265520603160))) (node (node (node (lf 13355901063) (lf 100066497658934) (lf 13355901063) (lf 13355901063)) (node (lf 92487031319406406334308386) (lf 131948912050216) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1826911) (lf 1004411579695415334) (lf 1826911) (lf 1826911)) (node (lf 3293461) (lf 990882085223497764) (lf 3293461) (lf 3293461))) (node (node (lf 5570207763) (lf 112159849906192) (lf 5570207763) (lf 5570207763)) (node (lf 11585104751532957909018) (lf 131949449314348) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15503777959) (lf 1044942872669577284) (lf 15503777959) (lf 15503777959)) (node (lf 3195205) (lf 1044942878038360132) (lf 3195205) (lf 3195205))) (node (node (lf 10537361557) (lf 6442778648) (lf 10537361557) (lf 10537361557)) (node (lf 13356277897) (lf 1135026966556016730) (lf 13356277897) (lf 13356277897)) (node (lf 7852679251) (lf 9002749773083725561864) (lf 7852679251) (lf 7852679251)) (lf 3211631)) (node (node (lf 30239724216359) (lf 7600869292068403839004) (lf 30239724216359) (lf 30239724216359)) (node (lf 1089990970752647314) (lf 738671709124853780) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727732084845) (lf 891813891221798932) (lf 68727732084845) (lf 68727732084845)) (lf 878297595318222876)))) (node (node (node (node (lf 1204357) (lf 102265520603176) (lf 1204357) (lf 1204357)) (node (lf 1333122667058085896) (lf 9298086840443081441308) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 12618104422856248672326) (lf 122605479493652) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 2105595) (lf 8560036937906308562980) (lf 2105595) (lf 2105595))) (node (node (lf 1400971) (lf 131954482479168) (lf 1400971) (lf 1400971)) (node (lf 1387172460461588500) (lf 1135026961187029032) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 1876163) (lf 1044928579018416170) (lf 1876163) (lf 1876163)) (node (lf 3227941) (lf 7305793449980110340134) (lf 3227941) (lf 3227941))) (node (node (lf 10182836929063844724740) (lf 918829991159250960) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 532543) (lf 8855364995867386429492) (lf 532543) (lf 532543)) (node (lf 16040943819) (lf 990902975072010314) (lf 16040943819) (lf 16040943819)) (lf 3260753)) (node (node (lf 1319063) (lf 13690912792) (lf 1319063) (lf 1319063)) (node (lf 129206375243915) (lf 1080983764853325914) (lf 129206375243915) (lf 129206375243915)) (node (lf 66528306044981) (lf 801715507710803976) (lf 66528306044981) (lf 66528306044981)) (lf 3539325))) (node (node (node (lf 4630585349) (lf 13086933036) (lf 4630585349) (lf 4630585349)) (node (lf 8633913991695749628042) (lf 8053424168) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510733439179) (lf 1004410480049553444) (lf 121510733439179) (lf 121510733439179)) (node (lf 8658067553) (lf 801730900873592868) (lf 8658067553) (lf 8658067553))) (node (node (lf 112160656195722) (lf 138552156905596) (lf 112160656195722) (lf 112160656195722)) (node (lf 134702322458773) (lf 112162400288812) (lf 134702322458773) (lf 134702322458773)) (node (lf 7047258181) (lf 122607492759602) (lf 7047258181) (lf 7047258181)) (node (lf 3359023) (lf 990893084500525098) (lf 3359023) (lf 3359023))) (node (node (lf 13745439023113) (lf 1080976070419546128) (lf 13745439023113) (lf 13745439023113)) (node (lf 1614019) (lf 13690994752) (lf 1614019) (lf 1614019)) (node (lf 7584210991) (lf 1044957723861254236) (lf 7584210991) (lf 7584210991)) (lf 3539291)) (node (node (lf 4362346513) (lf 8053850136) (lf 4362346513) (lf 4362346513)) (node (lf 5302181903) (lf 127558314950719) (lf 5302181903) (lf 5302181903)) (node (lf 8121147447) (lf 8560199052099731406856) (lf 8121147447) (lf 8121147447)) (lf 927831143100301328))) (node (node (node (lf 4764803079) (lf 98966985769012) (lf 4764803079) (lf 4764803079)) (node (lf 16040452239) (lf 927841584031383592) (lf 16040452239) (lf 16040452239)) (node (lf 12839492374438441861148) (lf 1098968476817285156) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 3293443) (lf 9002893903664964468772) (lf 3293443) (lf 3293443))) (node (node (lf 13892968591) (lf 119859854639194) (lf 13892968591) (lf 13892968591)) (node (lf 9076653869361651925158) (lf 981897974504865836) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7986815079) (lf 134155385372788) (lf 7986815079) (lf 7986815079)) (node (lf 3473723) (lf 1044936280565940274) (lf 3473723) (lf 3473723))) (node (node (lf 14698111115) (lf 85766202163224) (lf 14698111115) (lf 14698111115)) (node (lf 56630687948871) (lf 113263388655694) (lf 56630687948871) (lf 56630687948871)) (node (lf 7584211049) (lf 9002677715489687502856) (lf 7584211049) (lf 7584211049)) (lf 3228003)) (node (node (lf 24741763391493) (lf 85766202294300) (lf 24741763391493) (lf 24741763391493)) (node (lf 1513271053890732048) (lf 1004413776705437704) (lf 1513271053890732048) (lf 1513271053890732048)) (node (lf 8389615675) (lf 6272640663966070390804) (lf 8389615675) (lf 8389615675)) (lf 113260637044760))) (node (node (node (lf 22541666164743) (lf 112162669617210) (lf 22541666164743) (lf 22541666164743)) (node (lf 102816619602099) (lf 13690912808) (lf 102816619602099) (lf 102816619602099)) (node (lf 778319) (lf 1004423674323501094) (lf 778319) (lf 778319)) (node (lf 3424537) (lf 828755801064947750) (lf 3424537) (lf 3424537))) (node (node (lf 10134659219) (lf 702640709660016656) (lf 10134659219) (lf 10134659219)) (node (lf 16845856947) (lf 112161863761966) (lf 16845856947) (lf 16845856947)) (node (lf 66527500738601) (lf 122608700719172) (lf 66527500738601) (lf 66527500738601)) (node (lf 3342661) (lf 1044946176573243466) (lf 3342661) (lf 3342661))) (node (node (lf 1319069) (lf 13690568728) (lf 1319069) (lf 1319069)) (node (lf 1908933) (lf 131955086524528) (lf 1908933) (lf 1908933)) (node (lf 8255332403) (lf 7305658325498614562824) (lf 8255332403) (lf 8255332403)) (lf 3506545)) (node (node (lf 56628540137479) (lf 810733702887145500) (lf 56628540137479) (lf 56628540137479)) (node (lf 1728661) (lf 860280997248581652) (lf 1728661) (lf 1728661)) (node (lf 68727329366109) (lf 101165002752020) (lf 68727329366109) (lf 68727329366109)) (lf 878304192388087836)))) (node (node (node (node (lf 1204359) (lf 5771911208) (lf 1204359) (lf 1204359)) (node (lf 58827026571307) (lf 1134992876326535196) (lf 58827026571307) (lf 58827026571307)) (node (lf 1794139) (lf 860278799299035172) (lf 1794139) (lf 1794139)) (node (lf 2105535) (lf 828755800930730020) (lf 2105535) (lf 2105535))) (node (node (lf 11476885643) (lf 113263389204558) (lf 11476885643) (lf 11476885643)) (node (lf 134702591025331) (lf 131949449314344) (lf 134702591025331) (lf 134702591025331)) (node (lf 1892547) (lf 1099000916034355242) (lf 1892547) (lf 1892547)) (node (lf 3162407) (lf 891803992932794406) (lf 3162407) (lf 3162407))) (node (node (lf 12147990677) (lf 8855247882485865283600) (lf 12147990677) (lf 12147990677)) (node (lf 1564859) (lf 981883682867068980) (lf 1564859) (lf 1564859)) (node (lf 15772246187) (lf 122609103372362) (lf 15772246187) (lf 15772246187)) (lf 3195219)) (node (node (lf 1826971) (lf 13691191320) (lf 1826971) (lf 1826971)) (node (lf 8634004080183119200394) (lf 1135026961187274842) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13724936103172250566708) (lf 909828288926007304) (lf 13724936103172250566708) (lf 13724936103172250566708)) (lf 3441023))) (node (node (node (lf 1122437) (lf 13087211564) (lf 1122437) (lf 1122437)) (node (lf 164933992292394) (lf 927837185984806952) (lf 164933992292394) (lf 164933992292394)) (node (lf 9224371956933029675210) (lf 945860936114782244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8658034753) (lf 909828290805055524) (lf 8658034753) (lf 8658034753))) (node (node (lf 3154255887) (lf 113262784675918) (lf 3154255887) (lf 3154255887)) (node (lf 11437512784544503578646) (lf 13690732588) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 7315693605) (lf 122608701341764) (lf 7315693605) (lf 7315693605)) (node (lf 3162419) (lf 7305793452179133595690) (lf 3162419) (lf 3162419))) (node (node (lf 1269787) (lf 927820694518611984) (lf 1269787) (lf 1269787)) (node (lf 1613893) (lf 981897974504865856) (lf 1613893) (lf 1613893)) (node (lf 16175194347) (lf 127550597431391) (lf 16175194347) (lf 16175194347)) (lf 3277149)) (node (node (lf 10805805200) (lf 819740897712603164) (lf 10805805200) (lf 10805805200)) (node (lf 1071978770998051014) (lf 1004392885984198664) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16577781943) (lf 1044909887589253128) (lf 16577781943) (lf 16577781943)) (lf 1080953530431176720))) (node (node (node (lf 4765048839) (lf 981891933230809140) (lf 4765048839) (lf 4765048839)) (node (lf 1425552) (lf 112162668757032) (lf 1425552) (lf 1425552)) (node (lf 16980353243) (lf 860285396503117862) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 9002902910864219226148) (lf 3211529) (lf 3211529))) (node (node (lf 2214731785) (lf 131954482479200) (lf 2214731785) (lf 2214731785)) (node (lf 12416630964) (lf 119852807929900) (lf 12416630964) (lf 12416630964)) (node (lf 7986798663) (lf 909834883244310596) (lf 7986798663) (lf 7986798663)) (node (lf 3375425) (lf 9002893911361545863218) (lf 3375425) (lf 3375425))) (node (node (lf 51129237069845) (lf 981870486713761816) (lf 51129237069845) (lf 51129237069845)) (node (lf 12027664488512300269574) (lf 119860458373206) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 8657969257) (lf 828752500516749320) (lf 8657969257) (lf 8657969257)) (lf 3178857)) (node (node (lf 88255274414891845003001860) (lf 981870486713892892) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 63228026216531) (lf 1044957718224109576) (lf 63228026216531) (lf 63228026216531)) (node (lf 16980599003) (lf 828755799856988180) (lf 16980599003) (lf 16980599003)) (lf 119859854393368))) (node (node (node (lf 9740061023700435124228) (lf 102265521111098) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 133603213615283) (lf 13691191336) (lf 133603213615283) (lf 133603213615283)) (node (lf 6510321697) (lf 1098983323579875366) (lf 6510321697) (lf 6510321697)) (node (lf 3440925) (lf 8560054953404329705510) (lf 3440925) (lf 3440925))) (node (node (lf 12013723795) (lf 8043483056850111528976) (lf 12013723795) (lf 12013723795)) (node (lf 102816351084699) (lf 112162266153012) (lf 102816351084699) (lf 102816351084699)) (node (lf 13282196222757368004648) (lf 1004413780866187334) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3260743) (lf 127555697737832) (lf 3260743) (lf 3260743))) (node (node (lf 1810589) (lf 131948911886360) (lf 1810589) (lf 1810589)) (node (lf 127556637982856) (lf 113256140816462) (lf 127556637982856) (lf 127556637982856)) (node (lf 16443662547) (lf 8560036922513145774088) (lf 16443662547) (lf 16443662547)) (lf 3252619)) (node (node (lf 100617059360903) (lf 85767678853148) (lf 100617059360903) (lf 100617059360903)) (node (lf 1810629) (lf 122607895740436) (lf 1810629) (lf 1810629)) (node (lf 16980599029) (lf 9002920916466635718676) (lf 16980599029) (lf 16980599029)) (lf 927848736091652124))))))
set_option maxRecDepth 524288 in
private def p25934 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1dc43bd473f8ee21cfa39ec77f0e791c563bf87148e131dfc384453d8f1e14f2389c78f0e251d4e3c687528c971e34325471d8f1a1c7230ac7a30c291dbe3ce86148ebb1e8430a475b8f3e18523acc7990c2914f63b7853c891f1d6424747578eae123a3aac755091d1d4e3a9848e8d231d74247468f8eb6123a0c9c68f03251a3634681928d171a440c946878d16064a32dc6870325004632d80108caf195c00846538ca60042325c64b00210bc618c82f0886b11cc21a443188e610c220bc475082d106e23a841a883311d420c441d88ea10721c3c333070d0e2e199838a870b0ccc1c243e9866a0fa2240c47109013fd60e78ff49fdb06ec7f64fcf839a3f3a7edc1cf1fb53eee2648fba9f4f13bc7d341e38396078a7f8c6451e2d3e8e19d8fa29f4b0cec7d24faf8b163eba7cac33b1f293d6e1978f5a85df0c6417741e5839607927cec33b1f393dfe1988f7e9f2711e47c94f2789963c9a157c04b055d096e191825a878f11ec1e3422f839e08ba119c1cf046508c60e78230887f11e421f43a386760e8a1cec33b07390e6e19d839a878311ec1e043bf88f60efa1e2c47b07890b5e19082d685b70c8416d42dd86420b72180c31f060108260e68208840b0734102420b839a082a11ac1cf04690a060e88280850b074414243ef867a0fba101c1cd04050b5619082d485b30c8416c428983a20a22141c1d105050a1e0e88286846f073c11b436986720da21cfc33b073d0e8619d83a09e37150c78d444788f2111a221c4790885110623c8440888b11e42224fd586723fc27e4c1cf1f9112b62568fd4856f133415b404d839601327c2c1d11f093d260e68f48a00f04ec3a586778f0a19da103c4ef040d1a263448192a00b00ec1a4500382323f041a4500181de0d1a7ffc4c70a1212742d646a38f0a1a8a7fec6cf0e571d3c39546cd8f0a1b327fdc59b1ff30d240f4877c9fef03b41a34ff5849e026c1194ff38cde1df27f8c07109de0da27f7c0d3019e00ba7f6c4710c8a1202342c6eb0d093e460dd8f909ccf399c1bb8e4e9fd7150429f84ae9fd31d2c3c1c7850f053f9e27385089fcb01947f1c04101093f8612a856304c13ece2678fb29fbf1afc3764fdd8c3218843034347865e00ec08b8fc1068d3e46238864509023e441954fdb8676147c2574fd9808a3d2a7ebc9b7153601ec4a64fd5893e008c1044fd38086019404246af8dba1aba7e8c01f01093f3e032820884e307241384f898c8e3e227e6c7630ccb1d143324fcb839a139c1024fc98a3e028c11a4fc78c6616542fd4fc5896e13fa37ac4b7068d1ab65b58b7908962dc2113c3330a2a1ab40e38091044d07ae0e581ea83d31d1437a404d899e01340f4466f8e8a19ba7e1c5650ac618ba0f1c04703c507ae02381ea9f831bdc338c6dd0ce13efe26585669f6701340f34f1d89de3c723b9c7910f261dca194c63906510ade0e582b71f650d1619784bd06893ef635586929f77132c72a4fb9867211ec1b44fb78122089235fc78d0d7d3ed6567852916e93ece02581e89f633a241068e3a9e1b3ec426184bf1e193ec672a84bb1cad3ebe08383ee857f0c6c15f4fad806e0d1403e865f8cbe1bba78bc3171e2d3eae01b83449f530ce403580d706d1081e0e6807104aa081a7d3c2c31e393e9604c839c9f47053c0a5839c925f0f3c1e4892e9f431b7c35bc79b0d6d19f63a485db8f2619f205dc5dd0bb612ba05bc0b7002a02ea7cfc1cd040d3e7604c839e9e3b073478e4f9b8a360e7c1cd80270bc612ba7ccc4c70a113e5e0a28432878711ec06b83c29f2b02641d04f938bc60fac2214f918dce1d363a7874c9f1f132c7c6c04703cd0bbe2ec814705dd3e2e18f85e91f1314fc3174f8788f20c7c2f5862e9f0b162c08382849f070a4407681189f0312e40ef4f7f89c2017c1b14f7d841a07747bdc07f1ef31a5432fc78f0cbd3dde2f0862e9eeb191c3034f7381b602d27b8cf5f0d2d3dbe392879b0ce51dae10981dc8ca31bc42ad86510ed614ba7b6c64d0dd90d0619783409ed717dc2ce4f698a1e14ba7b3c03f01ce02d27b2c15d02310d2619783489ec70d142988f618de23d7e3bf876a81cb05dc07280b28cab19543bd859c9ebb126424a82a105e60a1a382c7050f1a1bb27adc4c100760d227acc0ef02313d5e261829303c13d5634c866d8ee219b27a9c12b0b6a04f42e58f518cf21d3c3c44f4f863604a42db82c10b963d36365879b0f01079626581e49e97025c0594f4989ce0b1c03682089e8f0ecc1db8f0e9e8b143c2984f43856a0aa46fc4f41812e09341194f3f8246009407c80e9016503e607c80f7034d3cd635f878d0ef11a7e79a869e8787153c1e14f2b80de00ba001c00700063caa79ec47b07851c063a287009e7709341314f398f1a1c1237cc4cd1e41193632686f89e6f1be479ac78d0ebd3cce288850f1c491aae3c686aa9e631bec3834f2f8a22143c76047218caa1c82796c00700021d8626c83608c9f193c3b046c38caa1b0a37dc64f0df53cae2878388855f072c15781e29e53132c0f346ad871219643564f27898e132472b470d8396078a32cc6590e193c966e582ab1c75079e0e581e69e471e3434f4f21839607aa78fc133026200ba78ec07104113c6e23c838f07850cae18b832a83bb070c0ee4f1980d201b40d34343865e0d0a78bc1bb0651) (q (ReplayFast.packedGroup 6 0x42d6262803d02960782856c4d906b931fe21b8f9498e7024428a838a98b7428c62d8c1e98cb05fc1874c5fa146307c0e18c6518fe317c62d877e98bf319463f8c5f2146307c2618c730072423c14590938d361a6433787712125319684782ad18c9429e19190a6a12704642ce85ed215931ee191909298b7429462d823918f542b60ae831f061d317e2b890ad18bd31ce07780ed18e642c462f50b38c663d3a858c31f064242be083858b051142b618f83210ad215bc144810718e542ae7af85308d771aec34650a9899a079a853c0e704bd429618f8323212d428e316861f064642867c79092a13f16041414ffd9ffa41e27aac1171eaa077a84ec03d20e9426e2bc80f507cd42664c389850896263284bc097045d425618f832105060a0424a80171e41424e2b3826084cf036c2a88266a1233ff420e508f86420b8463246f980861be2846c3190bae1d62845c6cb0dbd422601e8589868240940ee45858b1216127bcc0811ef2077a843c055006e0204842c65f06853cae0d381011e55420e2da812b0c7a06d409d86730cf21c943c4841d0b960d54840c4f306fd41fe0ac85eb0885294631b8a50a0fb16fc16e507b8696104283cc5bb025e0b0283bc12b0b6a106a4bcc3c912f141d6262834896db112c5b650739e3e00bc13c82d8a0e306bc0a2844d0cfb19f42404fb5825216dc1604ae79f6a2dc24f3d07115ce11344f35071889611444ef49638896258a837c1b5027941b62da85c6957704a40958aba8203041408081a6a0d726842288958a0d306cc194503b81aa150c81d50418466151c82050678a9e035c1e2506585e2419419550118376086c2ec814720220bc4832c6d30dc11b96372823e9f433e84124501b8bb2406a831c93916e60f3c5bb506186961194592505f807e02ca82ec05503f5416e28e82348bfb17542fe505981f60a02528c48114a217ea82bc33d0676110233ac67502c5415630b861b20a71114828c19b1e791a163428168a09f0114059504d83361112825c64f0ddd41262258feca08f018404250458cee410e371832aa083147c79e503f835a0ca4373874d08a23fb281ec4cd03d540ee1b383c4a0730cac0b486830dcd052e8128348829305240a5802ea06f04a409e45858b0a18ba81ac53b049113fe27f864f0d2940ce313825aa063050c2eb82f0a05f0d2c1d5502d865617f4815c77b0dc13c6e78d838f01aa034422083ed005d40a63ad87290839409e0ef90258d3a1bda811c32b1f3604f24c5cf1f05b524862f584468f2f176c0b446858d0a1e5a235c9211316191c23550218b42181a80dc147086540660578312a02f139c5914b25871e0eaa591c0651f3d2c7e0c082f0963315142b34b1189ce3e7a582c12b027924861349017124127de0a7844492432c8c588901b0c362c94324860513ee2c1443386e70d060f3c1e4892116322c7c0668f3d071e406280fc145089e17542194b1f93ee2c140d6830b0bc205a409f8145163e0e3c222501d9ee214c280cc44d163d40261c783c29f2f05642f584448cf719ec39b4867835a2196321832a88d7262c588901b203224847cb846b1646219c432825f0a8a159c28385050176181c804832308f60f0c31783910af612ba80dc26920333e5c80bc0af162140560dd864506561b84809c6b304751b9635a86e4a0231914195500f80863c82806c5a50c0d19f633e8168a0170dc42b3500987962c627d6c14302d13e5e5918fad13ee3e5c2268b1f1316177c303830b02b20fd42214f979f2e2c8a7dbc09901713eb64c5846516213eae2ef84448ceb176c33a4f9b8cf21b9a7cbcf911609092e29d824a964f1c843794b1b8baa10c2528c77b0e91262e4c58313160a2944593863903660cac371867716222c6c095813d00f602bc4904f8983d21a3a7c1c04b09963c827c0c7590e8d3df632d874680c7018401f808480c3018403181a69ed7195c3474f6383261d727abc54307893d0601f80b31e7f007404247a389823fea3d0c0430e191e7e22884808f3b011479f479b865e3d8a3ccc32f1f591e4e01a8f7c8f2312ec7b546f5806e1bd22eec5dd1f11089e048822686530c5c194478f865e3eaa3c6c5151f6d1e162398f968ec30cc43b0477f80723d5a3bac1c31f01039601f80e48e9f0cec7cd474580763e0a39ac1cf1e8109b60e4826c84930c741244223838e088a114c1c7045108960e38224871b0ccc1c6435d86620d721b1c33106c50b0618d82c083f707140fd41f9838a07e20fec1c503f9092e18e824a87130ccc1c442bd86360af20efc1c303bd076e0e181da83c3070c0f04275839209d2139c1c904e509be0e4826e864f0c5c1934325862e0c92375c03b06850f9e19a83e686bf0cc41af436186620d821f1c33507c50f9619a83e4886711cc219442f88e610ba345c6eb0d151ba637586e88db71bac36d46bd8dd61af2354c6eb0d5119ee375867a83271d3c0c946838e9e1a0a36ec74f0e6919a63a786688cf31d3c33c40118dba004234ec6dd0d39199e36e86668d8f1b7436346578e8a195a3a0c7450e811c663a287188e471d1439146bb8eea1aea35ac7750d691a963ba86a48d931e1436447298f0a1ca23bdc7930f211cc63c987308da71e4c36946b38f261aca3acc79b0eb1196e3cd865a8e5f1e6c39747258f361c92368c79b0da11b2e3cd86ca8ee3) (ReplayFast.packedGroup 6 0x1bb437b8671022605840af895b135e26944d883590c7a173432587890186064a4add0e5182226cc84a828d1966269c6958d3712b6438a4d3c4791a85256e69b895b21ca30444d99095051a32cc6a084bf0072070c4d1847906763ebc69580ef07be269c6849087880a11ec7ea8c7919e20dcc8438bde934f0cd423c847b06b20d5c2028cf106921bb43a9864b0a16021c1d1495b88f6256c22689a6a1cb102487050e388423472870c6250c3a181a861c2f3061542c62268998a14f03ec84fc2dd05c9421e1069086936726cc6684ff39fe616724d9c6250c3a0ab430348f3934202bc1e588f292bf257c84f89af08a226ca84fc44d089e26e284acd370c4a187423c8987130a112c4c6900d081210141fa8c1119e234ac0f580ef068e350425f8c4ca06b031c81a509388f22d7c2258b66a0b3189430e8fa18b52181a157c03d007631341578c109e2f191478b80c70a763e825c6c47908f63e925bec3c916a526b623c847b17162e341e48b7c934711ec4d189ab20b20f244d650598c5618742b3502d837619142ea844b065240ae81585fa9eef03f41f742df85860b7a6a4c6710231350e19e8fae92c71bbc32786f70cce1bb432690de8baf18e42ea902c850312f414045778aee175c139495f92be258c4b04cf98c8e3dda679d04b09f933b6175823499c7017c0fc4cd589ce2ee265ec24d1f3d32d639186c4994b189c2b34c8989363e7a63fc51f074131ee287855b0a5d31a617982869827136402b83609803136463d4bf787d231a43b04bb985860822219c4db20b908de01e81e082972ee45f38237214a052c1458bf68297131401e814b098a00f42194bfd988a171a5fbcbf718260a3465a4bf7898a00f41a486f70d3a30045fb823917f930061468c7e97732f9c1908c01197a2ee46798c8919f20ab41714c89807208dc65280ed051a4294644823903c215c48494cc9898615c40ef82710d7e1a4a650c1ad2071319607a8c6497fb131401e832117fa078263fc32105c23282632c57907d1315662d875c88670c8c0ef81e10866097a622c6e90f1530fe1d38c7e8d2309cc3638690986706cc1954c278f161ba41954bed8c7e0caa5f3c237184e30cc6168be706420b7a5f3c31f05160aac1568bed18aa03b401d8571187e1df4337811902ba2f9c1874c3f898200ec18f859d0bda0c3c0ae900297cf31542b884c100760a2c2f68ff90b3901660e2808900b200425f0c57901ea1d9c35f8270979b10841f44237846e2f846648bcd054a31525e6c23717c22f346648c33189e2f9c1518bec97cf42c461f856f05162f9c3be859d0bda0c7c2fb8c6518893326858831f064241641418581063e0c2c64ec17f08212f9e0f48f5a97c30a8484a4bd99e4607e25e6c237179a12d42608ced1f1e30ca5e6c237179a12dc5ec8c551f1e350a5ecc4bd063e0c842c08283054e313a5e6c26b1866427c1538cf8846f08dc2628bb9897e33ca11bc23721852ebe00b802501691dd6288852e862b007405a428186923d842974267802e009405c42378502099c11b8775177200f4858831f06422f345d78cc9062a33542c082a505050c56149831503bd2f3619082e69773036c5f980e717722e9e02a90c68eeb2fcc106877501ce2ee23bacbf3041a2e9c1498774974f039c1908bc917ce0a7c170477597e6083401e90b1086607840738ba7062a2f62219d0a517e608340738be08503099c11b90b104d62fcc5d88ce3180200e414090c3179a0c540ef820d0ee90c562b780ef066a2fcc0e283150d261a6c34c871d0cde1dc41f383e91eb2045c2cd859d0b6a04ac2ea844f028a06a431985cb1ea61e2402a86dd0326192c0458432979b09ac84f8cf9053e32f23bac0e717990a061458293213d099e18f83210546416211bcbf3063e0c841078267007a08dc82c828b050108de1338237007a0cbc5f9820f064232745dc86f50dee1a743ba8bfd85160b8c5fe4c9d807a2fcc26d820f06921bbc32790e109f908de1338237193919ee33d813c993b00f45f9820f0503052c3ba423784ce00f45f984db041e0c7c190832305160a4c1408283004a15a42518581046e327485381dd04723522853c32f17e6071434987530a223522133c26b063e0c84133828b20b2427c1498c0084cf42c4671833517e6136c10781c5063e0c841918267050241641418025180215a42518039046e1dd464486930ea61444679426797e6083c133877500720a8c600426784ce429c5e650e18aa20c8c073826484cf1a54327869b0cca2fcc26d820f0646015401a8266a1bf136402b84fd00fe0f341b041db83b63dc67b8852e98f7015c8694bf38c5a187c5f98c7aa1bb136486dc55b09f9436603f8fcd09f9435e326836097c32f0c11c8be0a1ab0ebc1c450d3875e0d82798c3af00063cc479650d189b213f2867cf31071143360778116a19717dc3cd50c982f602e2863c0370692197c03f47018e021a3a862c6ed06911bfe32a86fea1870c8c12f50c19ea204ea85fc057010142f625185aca17707a43c750b9807a052c0ef509f863e0c8467c909f1949099e03f826709f942de01a828f0ee9428e288875297e7307c5f9508f8a2a0e22634c7210dfd13fe25c84ff0ee9317e261828f03bd316e23b80c70325307e19083231f952fce62f8bf3183e101c6344c1f98b6428c60f908f0516))) (q (q (ReplayFast.packedGroup 6 0x1640088d1d00b710841d783e9091a0e12008c24519e203cc2048c110076100469b834300b21bbc38986ed0e3a1bdc088805b02560fd469580ef065e2edc23789a31932071c046805d090e0d6c1ab83e900221094044868b036a06c41e9405d811a091467884791a8212f44d18c990a22071c315861d0ace03cc1fa8d2b00b61024608803b080234dc1a1805908261bcc39f86ed022204ac077832f0b1e2edc237847b00ba1d4c2ba835d06c611545c181a902be0314345436388de11e423d847d0eb21e042e28b9d07922e1a1aec47908f60ed41b1408d848a33c423c8d41097a268c64c8511038e18ac30e856701e60fd4695805b0812304401d84011a6e0d0c02c84130dde1c4c379873f0dda1c74077832f176e11bc23d808d00ba1d4c2ba835d08fa10ac30a83638aaa2e121aec46f08f2114c5cb85f50aaa1852046c413090e13741ab83e90846185423e855d07a1016637b86ed0222016c09580f3080234dc1fa8d2b08f634247ea8c79038a0234210805d1a3a16e402c872d0839023623d8d091faa31e40e286f30e7e1bb438e8f390dee044402d812b048a33c40798409182200ec2008d3707ea34ac077832f176e11bc1f4848d0aea15cc20e872d0e56016468e8385071603141d8808f0eba1a2c23e81a908a9016623d8fd518f20714088805b0256091467880f30812304401d83f51a5603bc1978bb708de268c64c837300b22f7c09c80550d160234008405d80b603cc2008d3707ea34ac1228cf1065e10841ef8d1d134632646a08511097a1d4a02dc24519e203cc2048c110076100469b83f51a5603bc197858f02222edc315861d08de11e423d845b1a3a268c04c8c991a820e8c2b383450936124c25189ad0dda1bdc21284230c9a1c741f384870ae615e4659805b1a123f547dc8c79003e019c02c8bdf027204dc668868b053e1e2c2d682870b920c1c235810d1439016e237836306ba017402d83b50cf22e4c5c8855d0b8a1b6e3c1875a8cf306d4345842a88b7091467880f30812304401d84011a6e0fd469580ef08420f9439086f3068510ae1da847d0c290f8602f84e106c10abe2b78ff31eb103ce0798cf1048b0ffc69b83f31a560d2c23c847b1f4a3474210847908f62d541d7836b1a1103ce07982af19a103ce6a384c106921bcc3b886db0ade03cc122895b0b3509160888d470db615bc26083490dda1c7407980ef07ce04ac08483dd17360cfc1978bb70b6a104422482450b2a04341dd8d1d08560f8422d8599836a144e31e84811fd2172a22dcb7508d2283a1f0c44908de11ec2328467144a285c40781b50c7a12040628f7c87770e9c5c64245889204442b784c106921bb438e80ef07ce16d409586f30ee21bdc3388f39176e11bc7ac859d0352175431985cb028a1e243c086dd03261d643c2808b0776144c1c440f39a8e1b6c2b784c106921bcc3b88c1101e61ccc2ce40f38b3230446a386db0ade2e6c26083490de61cfc376871d1e46193419f832f02222edc312861d08de16542018d370842109468e89a3193203cc22d81a9048a181c5ca4245838e04ac2da83e1027619cc392865b083a022402d864a81e704440da863d2106044431e81b5176e11bc23d83e7001603cc09d86730cf2196c3c485cb0b6616dc1b18d091faa31e412281fc8b3330446a386db0ade13041a486f30ee21664399c98721291b6e5cd8d4709820d2437987710dda1afc37b8111176e11bc23c8d2b067a3ebc659857707ee30422bbc5710ce2130419782910e8a03b42ce859b035205142bb827304e2113c21881290e661cdc36686db0d163ed402c90309737351c26083490de61dc437b86710dda1afc1978111176e11e45cd8d2b067a3ebc65981c90ae20fc469b83f718220a443a280ed0b3606a40af8271025e11442ce412f88de11e423d8b8b170604bc83b80c50d0f1ca43434b9b9a8e13041a486ed0e3a15bc1f480ef18222e6c84ac4031a6d401e09581b50c6e401c2404b9b8222351c26083490de61dc42b786ed0e3a0f8c1f480ef1a821124260833f0c4a187423c85f70c0e2e6c2cc81b50c7a420e7a980752105421e0338fb8989b195437949ed961a27b42268b0a936717b418749a981320e8a1cdc47908f60e741cd8025134b128c1f749a388f211ec051851f074504460888403182210046a383f11a5603bc1ff8cf100763d6c37b8671022e256e1498c4d12ab0a2c0f148f3803a02ca1acc3c91339031606180c50c95044623c847b1a6e0d644af8111135223cc4dc41119a6e256c0888d3708f20d644af8cd1055a25544d18d4102f6304481e8c4d04720a3464c82f31965268e156830c930f17dc6a0498585e60c324adc95b089625f24adc47912f504460888c111a6e11e41ac817b12bd04466a38d3708f20d644af815d19a2256c1458299055232cc62680ed0ae200e4088866b0d7e09c415d82e692b734dc1ac81091a8e25541498291189a32cc0f589a7099e10424aac47921310d66312861d0c0e0d6462689b320790d668728c11136600e41ac815d060e438484a8d41051a12fc6598581050e03ac089866d0de610141a48cf086b3439460889b31a6e11e41ac8d470526261c4c2844d12a90d668728c110072070c4d98d3713462edc237847908f6163c84a8d41051a12fc65989a71a560cd407790871a1210542028cf10692) (ReplayFast.packedGroup 6 0x12e40ef869b03d20d241b58c6c848b044c7bb828b05260a341ad8c67010616044d38d03066a0b7c63e82450d3607a437a840518d9091663781131eee00d43b5823918ba025c1798235050e126c00f8fb88227091408982ad18cd044e1b98c6f0226126c39a8c8f048a134c61c848b0c5618742798d0f0ace08e42138ab5051a020c16f8c6689a70ad437c448b86e6156c687448988f203ac07783ef1a0510ae0bd904e848b044c24f835b084a0dcc122442588f215bc2b88d031f5e020a122c4251872070c637835b096a044c24e849b00a613cc122842b07be0d5c4d48d0319fe0cd43a984558a2a1cd4647442b98ce31bc032835b084a30e412286bf05261d6c10184b50226126c029824d191e10ac1bc8cda8857070c19787530a2a26a467f4245896a1bb4213803906f20912213c4f307be1d5c63744258226124415ec04303cd09161a48cda83571afc0e4875304e6142c6764113a10e00fc63780c380ca3262029c4f309a6136c26c80c300a63ddc8438113170e0f7c2dc81ab01060a3c4ad41ab89a6136c26c80531eee319c8438fe88227136c26c80531eee030c14584d318de06ac2dc900f0df212541ad829118ce044c04141ab851a020c7f28c66822731bc1618285003e2ee2029c0c30516136426d84f300a60d6c0898b8707be16e4022828f010603ee07d8d2a8227136426d805306b63df4061828b09a60a4c14885b90106044c009870c82273ee45dc8c6e810711ec7e2405389b2136c15e8427006e2ecc26b8483090e1224245846f08f6102422a840107ea0d241228d030dda03bc38e83e707d21084212842b1346014c09c8137083a1cb434580510c9602244c3405389b613641fa8d0308020914243840908aa03bc15e8427006e120c1a486ed0e3a0fa421283e70dee199c3388bb309ae11bc089844d00a613d44db4053810602040d5805300a21a1c20e42bd89b2136c63384f30b36136426d82bd080a0d6a15ec0c30526290c2dc40c389b2136c27980c3084e0de47bb82bd0b37101c1ef42bd89b2136c15e835b0186109c5d984d709aa120c243846f0066292c2dc829f0d261a6c34c871d0cde1dc42cd83f31a05166e07783e7022e0fa42cd859d0256170c2ea902894973df4061842714870aa402642bd81861014213429f8426077a061d0270076136426d8f7d1766135c24184870912122c269846f08f60af41ad83490dda1bdc38e867114963f547dc8373009e3ddc5218c61134e0a7c68180ef07d20f9c1a381190c960514095841d02723de406186869497409c01d84831efa136426d82bd06b60d2437686bf09ae121c2698c6f0eb63f3c7bb8a431956160414f8285003e0822521c03b06921bb438e86bf01da0d1c138813705821b3c1fa872b1a0610741f3475b85760b0c65580ed04e10af6813803b1fe616e426c84db1efa135c26a8483090e134c7fd85c309ea0af46378fb900262e0a15ec03b06921bcc3b8859d1ff62ecc237847b1faa292c3ad86cd206232ac15e829b0586290a818c03b06921bb435f80ed04e23ed41a34a4b88f217541548a4a976711ec5d98fd517553fce24184871fe5409e26c84db0906121c2798b8707be16e4204803d06b63fce7fd834909ea409a7f4cc6f1fcb01945dc4fd18de23d7c2964fc599563f546304f7d89b613646334d0388f631d47ea8d029ef311ec58a8401089a09127bbc47b17aa3f545e04d4787be350607d828b1a6f0114695c17b0245319e23d8cc11faa319a68ec213216d3426791865c99e3083c1098bc099a3167401e8ff88b7311ec2dc4cb3812e08ca2e2c17b0b8932660738084982310241ef4bdf80aa3de23abc0e71fc90f7e60b8011170e2fc425c847908f632641ef8c1d0eae30244d18fa518f62fe41d38c050472303c01e90ca8eaf2e1c5f881c307be004425c8c9908aa30745ef83330eae3d7c2ad852d182217dc60283ff181d0f7e64c83de935311e423d89a89933143c2888c0913462fe21efc3df170b0fd4605440b849a097a1efcb8717e20044315861d08f211ec1ef8c050816303c63d8c090842159c2ad8b85075e0dac6034c7b88f211ec1d28fa487bf12e401e83df1812268c5fc82390ca319441a443df838612e422a8335007a0d2437687530af22fec3788f5f0dde193c2ad8c7b09fa08e45fc820f04262ffc5fa83df177531a60238b8298231a3c0f4834097bf11e42b785711816350c5fd4bb78c9a3dfa5cec1c70966428a5c3c5f5170d2e6e2108cc4972f411409d4b8d9a3e10846974b87808e2ffc5c1c2a90e19289602390a8943b03d42bc8690935b412c7e24987991e3f5462e495b88120d6a15bc2b71a991e4e02a8792901f03ec0914785875e0f820fcc4db00aa08440fc476b89721daa399c4b7069119e623d805700aa0d8a2fac04b05661c322e2c2ab062516e626d84d90ae730847ea8c3888b73e44515445588f6136c26c8bf51faa301a215c47b09b613646388fd519fd10a63768f3921a9109e23d84db09b210566368fd519b5104e1aa837e87bf0194161824d04050ec621484271ec50d8e63e835d9faa343a1adc47b19063f54689435788f23dda122c47b09b6136411bcc771faa341a088c4151ec503ce2108c64811b131411b405d8b0231a202cc0171fa100461228cf101e61024608803b080234dc1a186ed0e3a3ce41fa8d2b01de)) (q (ReplayFast.packedGroup 6 0x43ae0bf8312a1d318fc8114b478c8241c2502ca0506b62d1a873c303017143960368208a04706cc81150e3812a420a870c3ab0169437615487a0a1b7118c30350d582b20c02865c0711f3d1a7e26d81f90d3e13f2365c63f03661b2a861c1b3216f0cac62285caa1470bd414350998cee1b343c182bf02760a442e350958c6616542e350918b6e04a47b148f3802623ca845c0132071420e0b880b29ff701147fd504b8baa1d6281cc09502e202e2814c057218d1b2e7da908b06550b060198d6083071e043c586cb0dd20b040c1832aa04f0be411a500f827606240b1500d82fe02da802c0f902453ff62328469016d3f367e6807e9f0317647c04ffb82f6048c01280b29fe704041f74fe98b6e172a7f2cf891eb5197e32f878e9f9f0e9c7ce46db8db6172a7e2c09701693df63658f7c9f7b03fc1424d09806e01540fc8d0900fd3ee61218cb29f5f15c4076827299e733cc1a44fad81da16ea7bec7810b8d287619a8a1c83b712fc0ed479b897a1e6a7bcc4b321b53d5625e83408fb706bc3ed475b889a1d6a14fc4b9053d3c26073905e9dbb12dc8024cf9863e33e26a3c4b321b9316e18e8c5a9a571194806476b806a1daa219c211086534760d683288f1b071c3c6477f83861dfa681c0431e5133fe0848b8699db03347ab4c79801a31e2667c03d069133261868313029a0c0265ec4b70f1d317602483a51f6d304653a83cb14f52f3627184e50c5d2ee62738cbc857f16dc15f4bb3829e110a2c6c6270c4616347f54bab8a2e0e8a035c06b034d2e0e0de80c9034d292e784828f1db9290e5f9820f199d27160d9813a8fb7113424047d98fb21f6c25749878a8e12ba4c2c1af0c8a40e24adc0970469207e30d86230c0d1d6e0a2870d835e05a237cc1ad1f591bd631e906c8d0f0ebc5ac45c39a46268c64f45bb8ae209c22dcc293052230a22cdc479089a2d7a2c5c44b134115fe0778bcc8aef03b414683468ae711e42bf83ee89eb143c29644d38b0216b20b0c161080a0a9c65f44ad938a0f244e544898e4a1e02158c4cd056207aa212c7530a1626a21adc63d20e105862798083067e00341aa8160854f0ab4174416181860dfa097cbcb018700fc061405b849a08ba006c4f3001a0f7c5c38c2107ee31d425c81c301060cc4029805b190615bc2038c6d02c20d2437687530b1631f202dc4f31822003663e812f18ea020c1ad8c6d02c212dc1a486ed00b631dc2008c830ade0a9c638864d0662014c2878753001a0d8e1d78760854f020c1988053134631745ce8c7c80b70d6c097810908921044041835b18da058425b83490dda1c7479c812f18ea0a9c1b1805b18e10d8e0978c7506b631b40b08083096e0d2437686f11ebe0cc402989a31352317463e850b0926128c5ce855b0a5a15e42f68c61054a16b21adc12f18ea10141ff8c770212020c1ad8c7b18e10d6e23c847b075e108483d8b54825f04bc1f98c6c825f020c19884b702c20d2437987710dee19c437686bf08f20cf47d78c6103920f741538bab08de0fc41fa8c7719060a442b8812e854f11e407780ed18ea350c6304245804a005c0594161807600f45c38c208227070c3bf8fbd0f1903ce1a580b48107020c25a835b096e101420a4083848a109c0418a4318cd020e0418d0307ea020c681847b09a63f5420a832f02263ddc37a86f30ee21bdc3768245084e2e1c019816107e231da041c41502263ddc1228427170e1224153808301e612b41ad40f38802105419781131eee1bd43768053054e020c0e485790ea6142c23d84d31faa1c7463b80f309e90a9e122842706c60a9c122903d084d0d8e1ee8245084e2e1c084835b0822091421381131eee319c14d84d30672109423d8fd5082a0cbc37a86ed00a60d8c5ce857318ba11a44c2457388f6134c7ea8415065e044c7bb86f50dda014c5ce90c318b9134e20a832f02263ddc37a86f30ee21bdc3768245084e2e1c244803309a60d6c0b08d0707e2340c256808318de09142138c6705360b7a256c32f0dea1bb438e86bf05220d1c09b84ac82c30d6c33886bf082a0cbc2448109176611bc23c844908220cf41ee8faf084a020c0e48291025f1d147fd83470b3a09c40af81610aee114409744d398de105419781131eee1bd43768245084e014c26683f51a0610046838c6705623c8400a84d305ca0b0c04144d38e3a11e423d81c90af203cc3a98cff0a160e8a22ac28b03d5109e23d857286c711ec1b1424589e609141ef842707ee340a213c4f3048a044c7bb80350972070c029833509a60d6c2b7842718de11543a98693053e34746a3808288ab142c4d4845519fd109e23d8fd509a60d6c2b783350972070c0298c7d0b161d4c3af84268b17142c28784f5935231c2269c335048a13cc1ef84d3081e1052269c1131eee084c25c805308f61bd4377864f084e3f54245d0db1a1d109e0898f77042612e402990db18f9105623d8414848b12240898f77006a084c25c847b048a077c349869b0d321afc38e866f03d21dc47aa8119084e319c09b8fd50916020c2568d0309ea134c66483f506b513d640f86f507e6336a269cffd083112b62bc827107ce41e42dd9090891711ec7ea81131eee269c1618d03095a0cd437a8cdb080a0d6c212859d07d2113c1ff8d06891303bc07684891a06162c041442798de044c7bb8213006a) (ReplayFast.packedGroup 6 0x1adc36986df05e20604432411582c20042002c11b000a04528c6cb4f089e2d128c2ca9d089e272a6d8c4c51b61452e31e914aa28718ec8a1429f806a0a7a884c5e32211432e27790ca876311cc1d84f2b86723caa348c1c90d213c6e82b8f1aa2ef153c2a18260a2bb14b487bcf610681423e29687130ed1044e07381128853145404884289ff3396c11c8ec69f6f0e9c7db4fbb95922b3c1e48ad09e4f085c35186e28e7b1cf43784ea1814210ec0ad4e67898a42e22cfc4c100763fe42cf4d7d9cce29f20b5cd7d02d6084c1068ea089d713ac1024f0b9c8a08e475c4ea38a1e14447594e9d8972015c7bd4b2f9b4a3a4c7788b2f1dfd39c67238da5041a3a4a590ca35164228ba733ca7b079229d26dfce671d4639c41068dbe9ccf399c6b6820f1b01399e1098e669cdb06ec0d789c09b7b02448474d7d9afa35a41078dbc9c2b0f244ed4db5841a3a520b5ce6d04223852089c11301c603a40b585a90c46186c6da4e679c3208447384e1380aa015c707416b8b52188c313862d0c563f0c1bf85430c360c24303830502d5044e8ae81129a13384c6af8d091b45384e7098e0b04223912709c213041a3a42089c6230c36044c2d48db587fe181a6d8c4bd096e39c26d7c4b9097e13147854d7b89d63e7a089c11309c60c24895837f04c235be2a791469a13083c6b945a7806e1e8a089c34d0c36188c2d3860704c2153c07480e3060a0c240898f8f06fe05ae0b59146965f0844684416b8c5a18ac00e801f00de44ac0d3846302b5044e30d86230b4e181c20190f706e2124c30d86230b4e181c130854f1f9e090c074918d01c60c144ad84490612125425885ed0516036c8ae83f1165e0aec089816b1af635b46b08d671ade358a089c37109620a2c0898e131b5e1e3c6e54daf896200cc1a4803306e213cc2588fbb1e4e38347268e671c42392c79981c500aa0ccc048856f01de4612089c11302d744ec0b59176822700d4145918b02260d2437686f70de61afc34e8771232a0782089ce9b1d3239e40898e9c9adf35646ad8d651ade3ccc197856f01de138402f803b038a02447b54d7b807236bc1a486ed0dee1bcc326869d0ee207848cc859d0ade36c46bd87851b6946666c982391b81384e37686f31e461dc47098055233207f2597c2e7165d466624384e10b3a397a709ce132322386a8cac28b2316465c14c82e7057646528cbce93047239da8cad195047239d47d68e80a32b3a948c98e849b5f36b46d78d87022636a28c5c20d2315464e2b8859ca32315bc2ce47058e0a0e228c4c20d2311463e1098f7a9f2b116c51945478a8e3e548a2518d84aa09828c5c0551ef5462602a84bf1ef700d47bd81dea30f05144c2518589c23daa8c1c05700aa3a7a8c0c03b0f4545fe25f81de9cff12f47864e179c2e08e473f517d9b0a08e46af517b9d5e08e471d515d8c46186c88cc5a92231044e11c8112a1ef169c2684b2fa1ee0ae2501d15d140505ae0b585db0dc2219c7f88ba1165e18fc0a18ca0a2f306b48a64a0392ae280a8bbcf91141d456631f9159065545d62da90b6a2e7006401380b8a2e3086c81a516f837606cc3f0516d889a3e428b5cf9122d3202c22688d4a2cf1314844516585ae04d28b1c38f0781458605380ad1e3d457e2da8416a2bb255c0d981ad12c143de87b8288a28345045bb445f88be181a8adc59520d2456662285c8a2af017c0fd479f8c661e7a7b1c4750b6a3d8a8a5c63f229545562ca8633036e0ca48a9cc4520d945462258a00a29f05dc0df514d8b6e42da807c1a9021a403a810c6230c3640828a5c633169d43de316862b01fe43da8a4c44d16693e0618c8f80a28f13a41b45145819a0f028a1c63d0c7e2d2a8a0c3c916b542de31f90b6a27f032403950c38c7e430a4abc1bb035e06d44ab4b49940e11345a44a03932606a4501513d825620fa89dcb39166e0f2459851398b4a207a57dc5b515f544de25e90c6a26b025404981a6982330444855133809202ca898c519046544be04f81a6a25b0a84180416f82de02e2895c013003a02e2894c19b0601449e2c785c89f0311c47c087da9f8f165431e8fc6a24b0cf483f88daa2471cac37350c18b6a04ac86085caa243011c7a5510988c2442284cc1290b6e426288fc4490821059e08681a906561b8c37386770d06059a880c1290b6e440288ec14318b5446e16c82d702663e7a88cc4650c0d445688a82dca22f41a42ca8bfc943b072450e511583320c02889c3eb071e10fa888c0450245443e0e681d105ad443628c8cb282cf059c09d4fc79f8e1202271c4e30a11261e2a58986a217006c01480b8a2130fac5d9510782b20c3a41fc1b3021a2e5a305c7c90f9612ba2e6c83d107e12ba2e4c5cd0c1617227e3c74b0e921e0c3bd85c70c1e3f1a882c09b0465408e0959022a20701d420945f98f061dec2ca85f8a20343042e350ff8c7a2a7a87dc12b21f517e62fc860f0b8d3dbe7b7813ca1fb0b9c0cc82dc857f04a415f50fb821a19d220ec5b5083943e6094813a8ceb06a433a813a9f9b015c7e690d085ff0bfc0d350f78206069a87ac0ef07cd43ce31d8f4ea1e300d401e8d8699c7138467150a38206428a877c7310dc12c861e48a328d0b051434285fc82db0bcc15c416b82d606040b641678312059a58bc2932169247e58b891f07962c82876c2f3061d)))) (q (q (ReplayFast.packedGroup 6 0x31721c2c47708e20e141e886c78e261c1a22bc55b08ee11cc23885f707a21c4438b87130e323ce439f87690ec60e1422b852d02ba12147bc8c5d042630ea07ec55b08ee11c41d483a507a21c4438b8f390e7e0e1407e8d168d5f019c0208061071a0de42ad86af07ca0dac5e946af88ee11c437e871507a10e362678c51080e30541c68293053e0de45f1438d8d261c74131c3e307e634b2033c061099e13246258d3f0962010423b847308e2012403383a9074a34d468d85f7070a1c2c3838f390e7e1c4c3b3845707a63d140ae80db04723d2c64b406780c201242648d3f008211cc238806702ba05fc69a85f704c6115c04380990e72346c79c838a84c711dc23984710bee115c39d87131ee60f4a033c0610092132469f847708e611c405c80870132346c287838d0e0e1c4c3a083d280c301840338041092611dc2388cf515b21a4c38883d307a2036c2a8855b19de132c61a8adf074e337c1c2870f0d8e05fc13182391916256c7ec82eb05e6300c6538dcb1f5d098e1c2870f0d5e1dfc6018fd91916098c3c64adf81b6403256cc4931e721c741c28cdf187e1d0e1f18ce480c3019c0208cf519d217dc23b847308e2018466f83ab070a1c2c383873f0e26115c1e9815d0e83036c05b40618132019c0208c5719de132c61a8741179e039c01f8ce919ea17dc5d88499092e11cc237847120be420c072815d02f6018422b8c03005e1d0c01c829301d635223a0c067008233a462b8cef19ea132c61a8493006a336456c823919163f2439a82f318d6329c106828f22fe1a6c3a080fc95b311dc2388ad908e611d41c78ade99b301040338ce918ae33bc2498f9d19ea17dc2658c3506e2124c258847708ea3364833805719660d7c64586fd0a2208e48554c5780ce306e0208ce9183633d2620c0990169306e23b84710ab62fbe1e887170e7e03f2033c0670eed2ef660d86128eef1834390c38707560e3c1fe461388ee11c42ad83d08c1b11cc23a847117150ff623b847508e22dfa1c3c47508e22d82033c0410962019c1f187210de60d02033c04100ce11dc23883871eb61bbc38983d10ab60fc46964387896211dc23883410dde1c4c1e8855b1a5a0fdc60a40678082019c1c384cb07fa18320bec17d209d09be2b8828f04dd1836258878f17c62ef401e834487fb1bbc38984b108ee11c462b83d10323036c0c8438789622f741c38d350f1e1bcc39f80fd1a7d0e1e2588037164e0fc46944187886e346c3c786ed1e720e1469f4067808212c40c3806706821bb4379871d0e7e0f8c07e8d2907e234d2033c187096211dc23a860d009e019c1a086ed0de6193438e873f06be0f8c07e8d011a0a0ff41c3460d8962183437683408c1b1c741f180e71fc60e1e0c38f39070a132c2498387187631045f78f5b0de61cfc07e8c3f188d098e1218262870f039c79681918aa209a20c3c0750c26061c0c8860d19f60e1c79685610eee344633480e099f733ec69f4b2786922c9c1f14cfb8996314262bc47708e20f4c60dc57d06810f8e2b7847308ea0f8a5f4c065177103f6239847101f9114e04c802e81fb17dc229404b8126026479e4041808233ec07e8be91836351402587111e72352c1c28d21074a34441098fb318ad344623a8a76870b11dc239850f0709012e60d804b1a89320603f86670e35306e020837719f503f60208cfb01fa0dec6a240fd81fa1c44326804119f60f941b78d1087cb11dc23a90ac81fb012c1be8d44809711c423b91a88083010460d803b235a11dc23a84710dda1bbc326871307a2469c6a2837106fa012a020c0412341012e5f48d1100ae0d7a020c47708ea012c62b84c500822fa407e8d1100ae0d7c32686ed0f1d0e1e23b8471233d03f60258c5700822fa48d28c8100e20ce40e6847708e642743768f390e3a011407e802f010e02641c38d2081fb11cc23a80eb01fa0f9469840418082012c62b847708e2427437686ef0c9a1c4c1e980db010a11dc23a804f00ce0d7c688519fa13a15f41e94f2d88ee11c48cf404ba3562fa47c78d45009611dc23880e71a96156c1e887110e26193437783451e5a34440338084a35b0d146a551ab88ee11c47c78d45197a1bbc38991a987a2469e2ad8d4aa34b08348d180db1cce0a2c7fd51a3898a08345d351a1880e33ea78cc57904e10e2e287838a962b0f3c1e68b149bd306c403d8f5298ff028c63f420b9e32082a6e5cdcb05260a3c6f4505b85f6416a6e5cdcb052238ba2c3c5850505160e2c385830c5d467e84e857d07a1454e15481e4a227139c104457d8e2a1bc22bdc57d0af618ba7cdc1b717ef18fc8a9832a8bc3178c88945758bc20c02125c0c70495155e32281bb06561b8c3c185b50b9604ac7cd85b50c8a06ec23883170792155c7c8832b0dc61b7c33b87290eb2271420e90770aea108c077805717ed3cde3718729083a0f2c8688f370ec146762da85caa33701ec7cdd06f1f363fc220ec12b083921967cd8864984f18f461386f4885b14ec18e84730dc61b9c36f872918b61d64216841aa01733b42a1864720151cf60ea824088b33d6c39e8458a33313b43175195839a096a819d03305b941960db832aa05706dc8ac4c4586760cdc1d54249988a0c9a0c2c639205641a20c0c6230c2e159a0b0c5050a0e02ea08dc21b0c8614dc08d8249030a062c832411b8d72) (q (ReplayFast.packedGroup 6 0xf3c3da41af91261e5444c86330eee1c34422831d06760cf423881af08a212043a3874d0eba42343b147958e1a211419c833b0a6614ec1df88888e870ce419d87428ed34514444470d9242222c1878921111622743b488970c6a1fec19d833d00ce223c0a2844f105e14a42fe87950d061c34449476984ba1da23eac77f0faa204a490c88b0052006c05c88f5866e0cec465c4650755222e3b480af110921d62308740900b04ac46647d591ce113446d478d8c7613e46f4477f8efe113c22888d28eff202422588048eef16d44454769910a0cec19b876907551dce08f84108ed3119c014801b01651d5e2a787568ec721d42ea8067111d1d5e19c833b01ae0f1a3a1c543077d1d060a790568e771cec53d4175802e00540ba815a8e7f3fc47c886e308921e0c89384108afb15f41ea473b938640fc5404739a07e23d217fc2cd05fd1cc65198a2b137a40fc51c4727892642f2390cdaf1b6239542598e528e3f147c1d5471786d2126c1d1470f8ae209ca385c4b709b633ca383c12b1ede1072382c543228d0f6606683d88ac31dcc2b046af935a32f2051c0a30a3e08ca34bc0c11a221b9a342c44f0d091a2e1e489ee83ef1afc0e2857101da1d4c32581f70b75054e0a983ed088119f61298f9e8c27093464487348bf30c6c094868a86b3266c1ac89948bcf18e40a2844f194109ee2de82db05ba09ec174409b845e026c89745e38faa1f4c01745898366411222bc0f51e31114e24d84930a11111e1d781aa86f7128424c850886c7073c8ca427984f20b5211bc1b3036e23c20c8c6e30f061ca433b83cf0c7a1074095919d0dea466c83784b500ae3cda02ec5110a61016e02d8c4900ba2f6c86e8ccc80bb064411b8ceb00b631241b18b870066017400882111f1a020c24985e7135234620c8c363002208dc6758cbd0dde193c25b805d00a6431c0c884fc86c7016c7c78c48846f016c7d98c4880b7016c11b834b19d5016e1b1805b06df11ec7dd436386c612fc69d43638aa208dc6758c7b1a32016c223836317b600d40ee86971ebe3da469d4363846e33ac2a8844706c60dec0084363846e33ac63d8d1900b6014c27e875f0eca193434e81dd0ed600045ed836f06c6341a223c44700b6115a223c23719d6154463d8d1900b634ec287852f0ece1db479c8719088e0dec5ed4447846e33ac63d8d1908f6083463b8fd51a0e0ebc1ea8dbd01b6102c64a423780b6131411b8bdb088e15443c790890de208347af8c771a761dd42978c950a161cd2223c23717b6131402d878f21121bdc22b820d0d3a31dc04684e705163e6469e8293051e303c65880fb808a03ea11bc4c5007a016c1be84570b11017623d805500ae08da02dc05b0bc62f6c22386130bf23464229847b075601740ea820d18ee33347ea82ad1a0e0ebc5834613809e015408a8bb918ed01762298ceb1a76399c14585e317b6111c02d913701b63fec5d78c0f051a017465845f99346111a2f3c3af0e663db43b045e39a7600fc2298239192a268c04b80e721c1114e202805b80b6111e2f18c9483571c1484e405b9a7a17e414984471346346419984530986025c30985e719621abc35f81ab04e619f4175805b18ed1abe04b82930072130c335869303be1c1c357873518ed1c1e261829300721a4c0ef866b012e126c3578c77049a2c8c5ed86fb84260ddc00846af8072111c1068bdb1eca3c222f3c097052600e44d18d190666114c26181c3134e0bcc6938235045e142c1268c770cfa1d4c33586931eb2077c0ae820d0bcd19f602984e100220db468346138bf2042467586131962269c20846138bf234f41498039088e114c312861d1a76181c1a286ed0dee1afc33882730e8a1836175815d061d17e660789a3012e01140bd80b9080e0eaa2f3cf0917b5178e11c8d3a888f03bc076844688af0044109820f17b604540068d3d08ae0a4c85a837919d5115e3ab8c0e88a715c42b784479962269c69343fd8c720ca437185f90dc10fae2b783e887a31cc43934387835e19f20abc15707a1061e01f845280830ff41f5847108ea11cc5c58041030e0e1a21bc3e3095e0e642224187871e0fd40c343eb880201021e8c153005d0e161df83c10c4641320c3c43f0882188c828406782b22482020c47708ea11c45bf860d008211d42388b9520c22d82030cfe91e9a0afa020c3d100ce0184020847708e611d423888cd17162dfc4658b930b26061c311898707d60e14223819b0781061e23a847108ee2dfc2398b8b07a20efc1b5872100ce01041b88373070a33bc0c38bdc87c7178c2f384ae87b3150c79e43d188e211d45b0847508e211dc306838f16fd0e3606683c4870b0dac1b9837117ba33bc694803709822c9a033c3e307a2010403383d9070a337c30987110e3a0e343a143858ab60e121f2c24d21950f8e1ff83d187ca019c2ad804108ee11c421b83f31a4a0f8c38f871307a110de033855b008211dc2388bee87cb01040338c1b07b312d45de438d88e611d41d3843716bd098e02380b281fb1c5437e406780ce03f438f86fb07ca0dac68640fd84c60102033ccf5008212d40308067164e00f47c68c5080cf019c224877680cf34b41f88d3880c3018402080670d5e12c4267838d07fe156c1c2845701fa012423b8471188e345c04c87070d361c647b983d88e0f0a7c1498c0d02f6) (ReplayFast.packedGroup 6 0x11c446e880b230e2352238c385078e190c23884739fe21b9c1e486830ffa1d6c45d447191a211c44034469870a032c1b180af08e611a48b588dc88d30e141e3846908ee1ff41e4880688ef190c01384a7070a0f1c1d181ad10ce1b9c341847711760f244684477a0e20514472816908920eac202881e88e722543fc888d168e2242238c145194111a629487eb0bce20e2231c1d1039a073c30c861b05ba0f9e0d0825a878f035c2a78362870b211c1f38385078e0ff614a830e870b210c42687fb07ce21343f6875b1096177c14a8463061616a41c2860687cf02bc12f43c790a6212c421884d08963e4214ac15905290e16426864710a2177c30d83c910920e0e1c79052867b152412d423f828e1764178823f0d6a1b5a19dd14116e50ce6262918a866f1474659432da33a122420e4319931214a44c642978fe22184226885c852b07440e785eb0601092643289c4835f13041a4418fa32e382a0c6cd9d075e367a0c5d17d1b49061631b848082cf00dc32f40c78ba617443aa40c18b2616447f2402d8b6e171a014c4f9216d006e00d80c111ea22ca00dc01b018223d44514023896e3b7426c8f8880370304063802d004600a400d88f50bc5031e06386770dc606bc091c63f1865031e06080c70b5204ac0918337067a06bc4e28109082211948854127896a1bfc3b040c7818e049c0604123818e0304091812791ea2162091c469066e0cf42d48772818f030447a80c7005a008c014801b0bc5031e09585b5018206bc31f913d036618fc19b833d06562e5c37186e702121e0c3a685c70b1e104422484691fda2022060c0c1018e23ac3f487410952125c2d68337067a06bc31f81b306562e5c37381090e9a10442248fed11cd031e06081af018e1f340d983290dce1d344318fed089640fc42f88750fe5031e06081af018e18e424b801b1e4212a42d681270fca41a4373874d0246203443a88e32092235a091c02d066e006c19e815d02ce048c88f413d82562712093c639024e04f41249094827b12a424b84a5093e16d43ec41278b2a18e41968337067a41a40d991170dc61b7c1fe860f0b6216cc2db86770d921b442928e7f030a11242088109138a0a5c14a8189024e070c11c848f05e21b0c13a40c78c7212a424b84a5093e209c3e585cd0fde445a060c13d115a04f4060880908ce3112060c13d11ce04f43f188e3115a03043de818b109e1d8c45f80c70a76063a0c5c0c10f7a18cc0d4833b067a1d5c38688bf1a3a11dc37386df0d06097446f8845031e062c18c88d300ce21f40c6908c8633113c0b440c1900a0cdc19c80c1031e184442288df0e8622fc29d884f0e1a430c87484f300ea0dfa0c7c63303522014442833b067a063c469845d20ae10fc09f85cf1ec623320c7c6330352201444284730baa05140c9875d031b16d446640c1818202fc417416589f2467209ec165027a40fc0d7413d878e00b40118029066e006c19e813d0f8e047c20884670bc504f61e38337067a04f4406811f0822119c459413d836a059431b83c708e20cdc19c833b067a04f433986770e4a1d2c24084490822047c3ef877f00ce0e143fb87ff211a0ed420e8800827b05941e3828b066e0cf418c811f082211242338461027a16d4451413d8f5618dc0da84810e961e0c2e385930b22172c394832d027a0634837813b031e41dc451418f806613540778f590cd6193438e875307ce14e4609841c831b04ac451413d8c6e06d4240874b0f06172c2e387470e5e1ca43a68471031a1f541c1813d031e04ac3e147d5836a18dc240874708e204ec803818f0f87412c464418da0ee23242ea8b1b031a1d721c1c0330b221d2c394874d065a0cdc19d80ef1eb219ac336864d0e3a1bcc1f583e7197a175420e875d00ae304c66e83830c950c660da8637066e0ce419e87df100204ac837813b00ea0424208844909021d2c3c190810b9505963f488eb036a18f40b2844909021d1c3a886e90f86204c23088db0632204c0a3830311011f0e19d833d0f8605140a188db00ce22023e1c7e9036a23ac31e8165089212043a886e90e8e0c663f48741036a11c418c88551fe21c3218cc31d0cb602fc063888882cb1fa447583c7066e0cf42088109023e204c18c87490bb605923a0c12b119d059640987c3036a1d040b247c3827e051482b88da8e83204c3ea9057027e058a18cc63d036a11c419c833b067a1f6c46d912520ae10fc4408385027e173c18c88c707960f2446787c311d204ac2da825d111621521e3c3c70802311445b43c78e8210041e3483780f604f23f7c5b5106d1f7e2da8800878f163c3ef863708e20ce419d833d08a21dfc3e3880d00ce415c21f81b50fee04fc0cd85cf0c460c641e387ff100204ac2da888b0fde1c345fe8328911714ec62a47df835e06ec7f687510dd20ca23a0c58f08020cdc19d87410fbe0eac44547df8fbe3fb40d747df8c6e1d243a8877b0dd21f7c0da8329035d1f7e3a087df0baa17ea445c44b114922263e18763118d221618b831d0e1a213a422c5350a6e20be45f8757109d1fee2ed86e11fe1067e0cf862e8f6b00d425f8f7103b91e5625e878e8eef13140ee465f8cbe02023b4c4e122ad1d8e19c833b228906be0d78921113906be4428763112e224c0d787fb0e8622241e580af0f691d8e449876306720cec1e487688ec7))) (q (q (ReplayFast.packedGroup 6 0x6c0a443d78036262a0b0c01b02c10bb600d9160852b006c4c3423b8036163210fc01b20e507c600d8fea8177006c05d41d780363c7a017c01b005d067e00d84ae824f00f404690250689006600c8468810b0e3c24f4019804e076400c81b704860984416819f0fd606b419286e30d9a41e441a401983b2009c01081cd003220a409382e90a4a1f240eb81f10f62021410f4127804e20d40db8243047620f40eb812704bd087e03d8d72824f009c14a882b0b6a04ac14581d9036e07440e581cd033e087c3f5882d0bda06a40a1863f218643a4193821300ee1b8c37385a91c12386c3948c5b0ae2049c20e429586060c1414a87eb108220e42f3882c847712ac24c84a70942182a10fc19f061d07ce176819283e3067c18541d9804e20d43e4812b105a20f40d990e90b6a084485b41d7836e090c13041c1897a1e62013c469004e0ba40db824303a2073c130819f06160c4c14a85250aea129409f849710da1fd4437802b889a2612013c1b7048607440e581cf0516075c130825f0aa2036c0ec82ab055a0f5c0f78027047638746e28e2b0d6203b435b85bb206a1b1438c83d4804f06dc10d83d703e207bc0f981d9055a0aac247824304c2097c0cf81d709e607042398027052a21cc43c917510fd009e0138019017212ac01583ef20f611242328811113623948c388d88383009c00c80b9036e090c12f80e7043a0ab41558261051617b418782950bae087c0e881cb038238dc7398dd301da16ec3618d6d0066194a10fc1b70436087c155828b0956074401581cb0a5618443048dc7143a0fbc6e84611855a0a2c25581d10056072c71c8a1d07de39aa304c1d1039607042fb85e31c6a0ea41d38e2f07b238cc1b880c11c620ebc46245e381da15c434845d78f4a1ea42f387ac87af076415682ab036e090c12f80db091e09840cf855103ae0a2c27981d1039607340e782151c0e382470c8dc31c361a9c350821f043603b42b884bb0e9a1adc139824b0d8a1b0435f87191ebe1de41eb852d0f22255c0c241d983ae072c0e68e0b036e090c12f8261033e07bc0ec8305052a149425287f510e2179c4364525836e090c0e881cd0942073c29241d9836e07bc247824303ae13cc0e884a103b2446c2d785d704361f3c43990c310fd175e0e581cf1c3d07660db81cb039e21a410d8e1e83af06dc121825f03b2123c14581b70486009c00c80e70bc60aac1568261033e02e40eb85d7036e07440e681cf047235c46c18d4f1b2607bc07685710b761b1435f81e90ef23d6c3c88d87075236322ebc1b70956074401581cd039e365c6e08d811b2235542b881f3043e086c0768691143a1e9c6dd829507dd075e15682ab03b2075c14581b703a207040e6820d0c12086c10e82390bae3a947428ddb00ee15c407682730d8a07a432b837106ee1e3c1988e968c1307440e681cf1bae3a0473a80ed05ce0ddc15d8e790b7642ec36245e3839607340e78e710472178c10691968bc7073c6c2448f8bc60ba40db824304be09840cf848f061e17f60898470891f06dc12185e304be039c130819f004e006405c81d1039a073c1828295091e186430b90fd0601123e0cf8021039607342b3870506fe0ea40b5848f1022236422688e48baf1f3c3e287d1060a0a540d687e70fba113c2eb45e38042072c0e6801919323422292c2d5223606643108300892f06dc0e581cd039e125a252c1b7039607340e7886b092f07bc0c744638e260f520cfc0e708c506760ce819e88c7118c05784a502fe072c0e6852502d636fc23f847d110622d419585f70dc61e0c24b445f8bbe117a2f0c03d0eed17662768368846f06ec11b4279826209e22e9c45d0bc1173600d8243036e3fba2d9c31b2121164e22e8f1a8a8f151c1c6456184263a722a4c1a90f3d14ee31f8fe88a4b129429280af1105149627986451fe21b8c3c180af1162467445044a5815e22a2231c1b7094a11a4292821b08c514962348307015e21da254c4bd0a5912960db824304be0c1c0db900b0a4a12944168f1710651296183900b0612129429281d5095114960db887b112222f481a86b90d6e1b4c36f8327064a182458f44a9a01606dc80a8887206a404c35c44a5836e218442b8f1710b5127e0668f3c892f228437a88b0891f125c228848e892f200c2258806891f113c46844898e1236f2239d16f112206d43e84469836e090c12f4463815e20c21c2c6bd0e6d0a5e2b085fc836f0e140db829708d2118c1e587ae88d30f1c12e881d0792208a231c3c710390a5e41081b7870a0a5c12e81b70f7611cc0e6825d0f661f047f886e30f0615140e5846909e634242b3846305cd11a6322919d0f7106de1c283c708d222440db88e10c7e41920dbc385078e0a5c0e68545039e096c05e8469112206dc37386690fc201ec07044778aea0c2a239c25d004200640424469879611a2238c6470acd11a644388b91fe223140c887d6852f0a5c1c283c71152227c1e488ae852f0a5c2388385078e11cc23487ba88e70e141e383cf079a22f2238c385052e0f1c3df88c307962372234c3c90f6d0a5e14b8469052a02bc1874469852e0e14065836302260a54057830a852f11a40578489070a032c1b183c708e211dc239883b11a2201c2f3886711ca1b8408986b30e7a0a5a244c385078e221c44a83c9112111de8b488dc88e3) (ReplayFast.packedGroup 6 0x2faa1cdc1e906920fcc67e436f82120d7608d844920f50b86084811b08920b841ee907a85c30a4c01c861d0c4a112430382e118ea31f44d38c6101da15c43c887790efa1afc33782730c1a0462170c2930072042414d804d023611241a5907b05c2269c1be820d17ca2f445e385710ae90ac623c8cad1a86345214dc04d002231e4305829b041e0ac40848039047e0b82177c479196e350c69742e1889210444d386732172077c67e8cf719521a642fb85710ca90ac61ef82af8892189430e86070b890a6e0268011047e0a6c1ef817b009a004411f829b07be0aac02281a30c52203c84f429b986e316430584490212104476e89a70dda1bdc3798c290ce61afc338877101da15c43a282730b3a057417589b2847f0d2c08d41eb934e30a20afc90311fe112c480404d856233fc0d18629009a0b7415482e0809b112423c8d4305360134208414783da33c41088bbe827b268c5fc8239182d04ee0d984aa82371124312861d027604f45868fa1027604f4586811b07ba11e45b4823f16ea0c0c59b8b2d028e266c18b847916d2175423d8b5716c211bc09581b306521b8c37387290dba064c20c83b90869046e08d813b027a2c342249058823704ec09e8b0d08f22da408d844908f608fc08f8fa502be0ab45cd8cca82bf18ac30e841106ee159a09ec28b02be40f423c813d1a8604ec5b48acf08f63e94157415f88f204f46a1813b16d21124312861d08f6181c5ba8fa5171a17dc69184211a6504f61458479089211ec0af81eb05de3e9409e42ef809a33fc20841eb82be0a2c08d839b027a18ac30e8fbf03d5057e1fa828b05de40f423c813b16d211ec7d2815f06ba1084657817b051a302a1aeccad02f60a3460442ef851640f423c847b06ba3e94177435d84ce15ca177c47902762da456782af86ba057e61e8421188504f623c813b16d204f433983f702be1084691828f1959057e699828f195d04f661e84211886269c1fb8672827711e409e811b0c6e166c157813b0d720bbc0da812b08f2191441f8a0d07963fc447d8a1304ba16d421689ea827704f42cd8479055e04ac31b811b14060bbc7f886e30dce0f2c33b813b06de2834499815f18b6097457a436f827a18dc11f847905de046c1e58305089a27644fc88fb202209744f542efa29227ea157d0b112b104f609e82af061211e41b742af827a11ac09e8ad303c60ba453f81d5185d04f609e863d023611e423d8a7914ea29dc4b485b5025606d45328ff1182210b412e8a3c848324ec2258932827b046c177858b051606ec31e815d08f20c2484986a108fe408c7f885b500f21b8c37090b70cee1ca43c186b309ee084c09e90770dea09042fb82ae8b1706ec31e847908f6078c1748c2f0b162b2c5648acd12ee16d4095919b122a0974552842d1fe1162e0dd863d08f211ec0ea8ff116122c2c58389830b6a04ac0c8842d0b150bbe23c8abf05de0c2457f82e903aa078c617458b95e2097448c436f96da2dea177cb3508962cf2124ca81089629e208dc11b02120bbc5b88249166d0bbe1b7815d05dd0dbe08d817b06dd09264cd81b316c204ac124447f8b1626621b7c4790c6e195c507435d83aa29ea11fc479034b06945ba8b69089e283a0d2c47f142a112c506411b8892189430e847908f63e9408d8c09034a181c11f835d16d108fe08d86250c3a11240d2860708f211ec7d28c0905de08fc5b5835d88422e12177c4790d9108fe312861d0892181c5128bf1182e11ec183823f07922b2211fc47908f63e94604823917f2025c1178f67049a2eec5fa820d07ea302c2108a78834b046c3588c16823711e423d8fa5089218ac0d282ef134e0dbc35686a715ce2dd45678b5716d2347c22785d5141e1af45868303166e2cb408d823f15ee086412d83af06b91af665b828b0d7a0a3481e8c528d4f11e422482ef06de1a9c35646bd996e0a446a646a788f211ec353844b0d791a9e23d86a688ff11342288b6e86df189430e83f50c0d0bbe23c847b1f4a1124312861d08de0dbc3608bb51a3e1ac43038a250b5230f423f8b61159e2d5c5b48b7116e62c3411c84230c7614d42da828d19261dbc65686d305e60bbc59646c98cae18da23fc6c108f211ec7d286250c3a112468f86b10c0e163c89d847f2282101439f8c270ab62d8a360c36f08f211ec2108b6b16d21af61e48b5486df1124312861d08f634bc3588607144a310c2d4836f0cbf197c586436f86de11ec0ea8d7c8d7311e44f646b188f211ec57386ad0d4214a4353c3c916b91a86566844b15a91a466998293188519ce2dc8c1d17e20a3c5fd45b98b7232ec1468c588cbf2c3c1e48b068caf0f24508844d16d518de23c847b16aa2d5c2268a088c23015402b8082862b004c18a460b896a12e462c46098ade15c467389a71951166e2cd8a0a8baf290c616459382ee3d2a2c6c4c519a115d626085f7189a0d12295c3a7201914964f9844f1639140e1498de68a03177c86d44e99e4610cc257c2bb05c512ae0958b96894b006440a407383460694039406b80de01aa250c0d5005d127e0ff903289331c041b0449781de0fa2247c0191031060e31f853b0b6e060a0b7c09502dd019e83f8fcf00cd11ce28184830a0110be274919887a3457c1e8842e830f053c05885928037006c0c34437803610da1f1c01b07c5055e00d81568293)) (q (ReplayFast.packedGroup 6 0xd40408c670df642fa0f5c04d001a016c262900119960fec4d38cd701ba328a08cc035041a2f7a05fc0bf001a0fc402d40dd8982109205fcc69199603ec6348cd70ade2f2c026800d00b611bc1ff8403197e2ffc17784c10f4606bc07786ed0dee1bcc1a38f230e3a19c43b88139092e43d408c859d028a18cc06e835518ce0cb420e821100aa07e4219872d218e02fc2fc40dd801a016c02680fb18d2335c2b783ff197e13045e5840305de06bc37987710b3a2ffc07786f70ce20464376871d092e1e8c319814521ea16d41a3813702721bbc3898cc106fe2eb4006846f09e6172c3c4874d0326120406e83b707a504be1e58a6680e717b4189405f865e0cc466d404d92aa003402d840301f601cc0268bf101de31640f5835d066a19cc23c847b025e0df41bc823f002230dc61080530c1600ec76e81c500be1bb432587530c9a021c2858785074630f2097c04d01f619cc097828b05be30841ae84e1038a01345f88bbf006603ec0398c5903d60cd421a8c3709820dba026c0fb009a04bc14983df086a1034261837d05de0d7421083490dda3c8c339828b05be2fd414d84e1062312bc82e404d801a016c1ff80fb06ba19cc145800d00b61034262842d06fa108402b845522ce431c02680db193e0bcc0bf80b708ca0c4222ac0fb025e0a2c10682df190510b607d8673025e0a2c008842d041e0b7c63c442d81f61034008835d183a3b743768f230c9a00e403980ef03860cd43399167047e31e43c2805f19c6170c10e864a86bb04bc145847b06ba10b47ea837106e631e40088421086a103465e84e90dd910d600683ff00b50d7607d8073066a003402d8c5903d630e4213837106e600445df860b06ba1bb465e83ff186d0d7602981c506b910b607d8c070526344a210c0fb17d60a4c5dd440d81f633f41498c04847f04bc14582de810300d402a820d010104be07d8cd7025e30bc14981a382362ffa097c12f01f6335c006805b034630bc149840317fd068e22a80fb19ae068c651800d00b608fc66984930022014c23c8d43199615bc19a8b87099e32fc7ad86ed173a321c1798f5d004a08d211fcc2f05262ffc20684d08347068c084826b001a016c4aa823e86df0d24376835d8ea60dbc62941a384d6003402d811b17fe068c11fc4010ce5068e8a983de825f0a2c0f2411b801a100c02d40fb801a100402d404d84723532006c1a3081203ec0d18407023633fc008860b009a30bc65f90b9041e084c097800c81f7068c67f804d051630bc66b828f01f6328a0d1c35d02360f7c008804d047e32fc76e86ef0c9e014c25b842109fa1bc47af81a30c5204540f682db144a30bc8b390b905160a34651858105060bcc6698c870a520172210c11b002201341ae8115041e10821aec11b07be0044026823f197e3b74379877106ba335c4d38ca3052215c43c88cd2884b0a447fb4421944a30ba08dc23f009a046c65f43b98a4a114422589f0855f0a8c07d411b855e0a2c08d804d07723e0c61743b9855e013408d840919ae0a3c6a08ca2855f046c204804d19ae0fdc665856f06fa2f2c01b83b882370df4157804d0892046c20882ef17fe269c0268cd7194615c414883b98aea334a177c2ef007600dc5dd42ef980a00cc5e8411b82360abe0268cbe827b45fc67b411b809a046c2248a25027a0abc85a8cd3075608e44d18c86855f0134617413d944a0134617828b098e013408d8449098a333c3788f5f027a0a3465184d30bda334c02e82ef190d04f60268bfe80bb08e402e404d854e0abc1dc811b069611ec0268fd5089211e483d83dd134e0dfc27383ab084a3e3c04c89a91f3e082403984a308a60aec1f7825d002e03ac059815d08422fc4602813d2169108608d834b023a33f461b8ca908423eb479a82b0884b11e423d801d003e26941d142af88120aba1dcc0c300990e6e7c684930e690d5e2498f8c85df268c1d542e188962722026c2a700990a6e5fa820d1775047601d81191f820d0a039c4790ce6350c3488c0a809b0a6c08e804d06e2344a026c11d05c20a6c026807306da101c603407386e2336a026c11d053601342fb83711a1d013602684c3199e1bcc3b8833f023a0b8414d844905620bbc208837100e50bbe4d38cab17f60ee41cd83568563130c1479192823b0134170829b08920d54198823f084a10b42618073180a2fd42088ccf09c20f744d382b10ae22fea039c11b0892068c314837d00e60eac02280991352129c017811d214d0ac626181c30dda1bcc3a987710b3a0a3c177850f0a220ac44d18c84885b0a6c026823f190633f46a6811b08920df45f583ab041a0e048b382390b851096170861d0c4a112430384250b8a3072212c04d05c208fc21084c5023600f41a486ed0662070c22485f718fa305c27083f71a5e15bc21283aa884333f42fb8cf6809b0b8402682af17e10ee608d844907710e6e25189a885c30a6c026811b05c231646108c53097607141b781eb073630f41b88c390662138434781e91eb60e9461b439b98b207ac0e28c53070210841cd41eb8ade15c40f58c428843046c22484e118720ee61b683aa87370ccc1b78c5909761a3c3a987230ef215fc3c88c43134e16e21b7c50f0a2230f44d18c2485c30b8425f84c31a990b8601c8109053601341708c831a9a0dbc4d3867307361a6c8bf820d06fa) (ReplayFast.packedGroup 6 0x184c612404381020dd402680431f1e30e2026cf8f1841010e0438f8f00be30f41a08f6d0f090026246848700110046040837d002100261c4800906c10046043805f0076004439986f30ee21bdc33886ed0e3a12dc0408075009a003402d80530086045469183f11a2a03bc2b78f5907d6464480090f50352407c095867a8087004402980430102083c66290dd1879014e00880430102014c07d8083041e0dcc61c405380be00ec00887330dda3ce4326805300860134060855b09f2045c3c283af022a0d846a68009230212341c4411781020dcc68740c181f63e340088083038a017c25b805300761ccc377864f09f61bc47af832f0102124426690871a1e344c28780c10a5903ee02f803b00221ccc376864d01021e140618c788087010c375805e808705f407d817d0dde193c08b805f0022014c25b84fd0ab6314c00880810086156c0f384cd1a9903ee0408d03022e03ec62c417d82fa0df4040417d822e1bbc32781ab02fa00446a38c5318d2334a0d5c373010105f602f84c10dde193c08b8c3902fa0044029848a82fb340c0404117822e017a0a3cb5b12720f2c5b9405f886a02041b98cdb010e338402f80fb19fa182467b84bb0a1e0ebc040862b0c3a11ec1be80110ace014c2ad88c10d1e126432c8009071104f62708752822f013473340bf8ade1632047caa91f222aca040c081010e2f5c05f8c3d001a016c1ff808719c2131401b804d0692399c68f86ed0dee084c10686bf0d3a0044638808d0472324c2008097049a08bc6918fcb05d60bcc15d826f1959021e00683bb00b50206006805b07fe02040088053017e021c5df8c37006e0bbc25b83490dda1bbc326864f011e0f341d784fd028e109a047c0bf177e014c6098427028e3de4629408780a602fc02684b9010e00f41a48e670dda084c0a38cf10c9a3ce47bb83af06c236f402786131789021e029804d17a2084c14f86950c9e3de467b4081811e003402d83ff017e01341b8808117a230dc66d8035075e04f4636811719ee12fc0f086931e7236f4043413d806a013410687850e061a7409e411799ee08e4043c40b191902061b8808f017e02045df8bd5098a00f41d783490dda193479c87851b7a2f042058bc48103020404780bf009a00dc1138297213a399c37b820d00f61a74046829b0a1e08e4026909d0dee19c41b8800d00b60d1c1d781ab001e021c0be836f0816045c5fa436f809a045c5fc434798de102c647429b86e2343c05f808f052e013484e86ed1e72399c10683af1b7a31f42058c9a852f0dc461c8c53075e1e54376864d1e721e146de8c2108163092113c37109e6003423d82271872015c1d7893d127e25042da863d0b96314c3c481c10e9a06d4240422789e60134006805b0672427437686ef1e721c4c113829706de119c20a4297809a427437b869d011a08e41b8800d00b60fe4647817f012e1082113c371044e0ebc68742279b7a0f5464d85511e7631f2047c00d00b60ffc05f804d01b6023c5f28cf718a619e401b82ef098a0d2400886ed0de61bbc1b884030c9a1c743b887131a1e10041f88c17075e3534697836107aa15bc077919107d2137431a8296811f0a6c006805b015e036c1ff8081017e01341a38371011e2f4461b8cdb097e015c1d7918b18da089c38886bf1e7236f4646824d08063f2c2008c0505760b0c67e8fad1951089e27383af097e070c287833308f211ec1ea83d30aa215742aa84531f321cd467e8c8d0c1208e4113849913b62b5c26f8f80811f0204006805b07fe036c14d834706e213cc28780a7015e02fc23784bd081a1e5437686ef0c9a3ce43898421175230e402b83af0f0a431c0e0838906be0f4c10a812b036a023c04586a50d1910863ca86f70d3a1bb435f8371009a003402d8339011a08e420a8c6f191e09342008fcb045e344c15d82c305d609bc65544158f2a1bdc34e804d011a1bbc389850f001a016c23d83af03560f541e9808f0aba14a41c38465142d103605f8bbf17aa00f41d7834903561bb437780910c9a1c4c5e2878507aa2f042a883fb88a61cd21a3c0bf009a0044390855b068e0bbc5df909d1cce1bbc0a387131eee0ebc1ea4347817e01345e88c370c22463a14dc0db001a016c1ff80bf009a18ac30e847b05360fec00883470ace1c842ad8bd1186e1a1c8c5841487f7003402d83ff08f60dc41fd8cdb075e2d5c7c88b3087f70dc4279829b01b602fc026847b097a0fec5df8bd5007a0ebc1a48e6716a62d5c5ad86ed0b6a18f42e5864d0f161e14354821687f71e5437b869d06de30e41fcc04d001a016c19c808d047231bc647817f2256184a1b7c00d08f6015c1d7836f03810a6e06d800d00b60ffc05f847b05360d1c279837117ca314c33c8d0f098a0ebc3cc836f96a62d5c5ad835d836a16d42894347817e013423d801105de2efc7338cf1066b3f541bf42ef896e014c05f8cbd0c221bb4863864d0426051c86984268537003402d83ff19ed08fe34a864f21a107e624a8508834700d427f408183462f2c05f8c2f009a020421a8cbf1cce01ec21a8cbf006a03ec66b90750dde1c4c37987710dee19c4376871d009a42d4262800d00b60fc46658cd301de15bc7ac83eb232214a48c0863320e20f6a0f5c2131ccd020601a804d03d632fc04086630cda07e48668cca83f300341fc805a8103))))) (q (q (q (ReplayFast.packedGroup 6 0x158c2b280fd1b1602642478421082a0454261c4c3033205440ac913f005e02b47d244c3882e0c0416884c2891f427437b869d007a07440ec848f104a360c62f85d98376456220ac099047215942b18bc3097e141c2828f8f0aa2176420b8171061e17b4296850b033e069c20a45d98132176405581d705ce062a2ecc4bf061e17b4296850b1f3a1b040c5445581ce35c21ecc45501ce0f641b8825d01463e3c2a880db01c6159407485d91c96383407e8e4c8bb30974051910d0aa2036c24586c90b0d0f6612e80a307b232cc28e9097214a3e3c2a880db1ab2359408a80fd1ac60be42ec40fd8f0a0ebc07e445588aa0dc401a84bf04ba32cc28e84a30a16425c852855101b6159408a86d70c5246241068055051601fc32e86611e463d7c368852d0bda0bcc3938a4a8daf03a40718035014644347c780db0dae1b7474c80110d923ec236ec0a309160ebc3648e8c8daf03a40718cb30946443434c809b1d151156073837108a9176607485d888ab0974659851d0946028c88690a50aa2036c22a80e30aca03a408a86d70dba1bb4388909d07aa0ebc6d446dd814619343c286990136367a36bc0e901c632cc251910d0d32026c6ce44559aea35dc6bc803d08aa0d12368c76905761a622ecc00d0bb11b2604d82e68d830bb417346b19ac6356c6ac86b11ac9145628a86b08d7b423c1ea46b986260c3c14c862e8d6712f42fb915c8d6302441d790cf0f091ab61d7857d21390ce627982a705d20a2c14c82ab06723a146ed8ea50ae209c6138918089330b9c15d82a705d2370414582990556365c24c8d548d53039c6c842fd83da2fcc08d82fd207118a602a820d226d10567e783a3082a3dd488342fd85fa0eac2b9830e8c4b358c11c8d8883830c840cf851301f6446a03ecb0d1f222bfa001c1c11c9a392c1d783d50e221c6c79c8667000601f219bca6514f629d478b8a3c8463141c28281cf0aca158c5dc82c9003a0c7c11740bf9c8e3c0c77880bf1df5026e04d8321066e0be4314409b864208c404d851d0c491a9e63482a122351a8615082a905b11a6627285c0886328044ff8a07089610c2348c0910a2a111a346c44b1f8d1a1e187912d0625027e04f90268cf70bcc14184a312b5137630184dc8af7069c2bd46798a42067a339c31f061d195e1898657061d046e0de81710156046c24b46719f0a18ba08bc1171f3119be31d85ca8c6718f43198ba28bcb13042628e7f1ce513760d385ff09b915de18085e50aed19b626381a70b5905be022816e8cc709dc187440b8816017a32cc09721ce425a31bc403085d0c7e18f805f0b0b020c2c244af8c4218da21cc4af013505d617e843902e9195e14c83008cab11448a846378a42144a317c5eb21a914060bb85008c57079c05c427d814e02bc017830f02a209f2267c01d099d18a602d86258596017a30ec301061d0e4e1c98f3c8c230d2c1bf460d9f1a124488d46018562080a2b9c6010ae5182e1878113061518267248e2d052237222f4c0ab092d177616d82dd05320ba22e1c1e322423e3426fc30309bd13a672384e91bed16e65028b508b37099c888458d8592017a2c5c1bf05ce0b1c02d45879c7a0ebc71f427d84fa0c022c2c5e5033d160e1e58b308aff06d4476457b835610422bbc5e9033d15ce302805e8a4b0be40b8830e8a2716fc2de819e8a13363c11c8d6a888b055c22240f3809203ca280cbaf016a04d40f344ff8a36017a27bc2ad062513a61468ed889bf124c4ad44dd8b82017a267c0250269130e02f830101f61702257c2f900b50d5e1ab8cb2895700dc25b8fcc812b025405940238ae2008a24ccfad1fbe06ba0bec099073e02e424d8fa303da2fcc02d81d702f9125e104814903ae016a245c4bd0afa1e3a23dc03700aa11ea241c3d50e22193479c80090ea5019e04b851f1f92019c1d1447b80fe431c32e848317b111e61d7846f982603f607e83d488c70a4c73344558dde0ebc231443f896e33ca21ec05509b6436221ac1e70169105e07480e300b506263a587470e521cbc20b84190c1e0622218c5d5030a1d2c3a387290e5e10640c4c189086102ee05d860688430f8c210442f862643b415c442d87c610fa213c4bf09863812212cf930745108628d83a2882b10f41d1440d9e4e0caa205c3e300a50fe6280815a87d7029c01743df847238f21e9c15502a200ba1ddc5cd04b50d1e12680a2856301b4034805a84e300e40d786f30ee21bb435f80ed0ae20d1c15890b304e10dbe83e813107dd0d1e262857685ff0a447d642ef8e8a3f040d742b781ae3d5a035ca8308962a2a006c00d00d50a6e006904680c700340314297801a10ba137c00d0b0d089e00690048417003417f409b801a026a0f3c00d226906ae0068582834f00342bd417d801a082a08dc00d1705045e0068bcc822b00347e14101801a33e207dc00d0b0903e60068f2a818300340804087801a1772041c00d1f15020600680f880cb00343ce405f801a18ba02dc00d034d014e00685831fe5013601f8c9880870f0c8204011875e015c64083d4801b021c006811b00be1314008808107be30241ba8c07199e0ebc376864d1e721e146de8bf517d22fe2006c01100be003425e84c1182e0adc629400d8022003402d804308060f7a021c08106ea021c02f804300ca3e3c61c8c3d06820ebc3768f391b7a) (q (ReplayFast.packedGroup 6 0xb9a105ccb309360d5c84b80db04160d847458e3d1de6367425f839d806a0f4a1b0c357212e32cc24d820b1a12028c06d839d03fa38fc1b08e4484170814105911a873b32cc24d8357212e025c06d84bf06fe012420582051a120f64868875f0c9a0fa401a839c87d3028c6cf87851ae50f6605183e907b1102e0e7911b04160f5a1f4c035040a34240088ef687b3028c0e78db7087203f40eb90e51afd0f4e108843c876b0a94269439d89663f321b0cf3100210ce61e9830e80471444011421d854218bc187421b84263f32050c0a102ae0e8a0fec0db1ac6359407e848e83b315f41a2417d9b160ebc6c4400986e20022088cef109d2399a077c0271035002608885070a0a3e3c2a880db19da039c071825d0ac6159407481d9189e35b472e805701de07347e58b110576004c00e801f05620024731819d02fa108472a80af022a00dc16785131c6e0e540ad805305d639a407a857908160d0a004c3af0576313c1ea87110c9a1afc79c8361001236f42428e290712425c105800f05d609d471b40ef82223e3c0ec8e191cba313c67685070a0a154406d80fd1cc602640778049074a1d3c7ce839d03fa0454251833881df3e3c0ec811104ba036c2a88e5d1c3203f473180a31c5202640e280e71ada015c1988c4f0aca158c67685070a0a395401b80ef015e02b41d38e6f0436009c73884210d82045420b913f098600bc0758105020639a471b83430af21bb4377871d0c961c4c1f48221043a0f6c22689e8843700dc02b908500fd03be08880e71f1e07646b68e55006e097406d85511cba386407e8e63014638a404c81c500ae0cc462785650ac633b428385050e9e3e741ce81150946129c26183390026005c0228dd3043639c41da843b1cd20d0c07786ed0c96088410e8af2876b105c1658134843711ec10d8a5e867302e4358814f082d0bf60099039056107661bb81d884630ebc1ea86c71b79076607485650ac6097407180e719da0444283850501b607640e681ed1f962c445f982bb0026013c00e823102fa108408a82c9059e144c1ca805306723692118c0e903b207b45f9825d16220ac4036801d009e004c7e581cd0ac6038c07381110a0e14142a880db05f208c425782fd022908c615d81ed17e615942b190970462082c0ac805306733bc4262909d218e1bb40ea86bf1db2115c77d42f99b6636b43568db883b3044417c9183006a036c0738f8f03b23a6c78384e1041a01fc32e8f2320ba0aec1738ef085f304440738dad007a12646d241d9898a431c19c8e7082230764088825d219504461bb8110833b07341d2817c8223076417c825d162201b40f68bf307b2105c09f80e9202e01a400f801d00263f2c15d85051f1e010467681cd0a0e154406d819d02fa10841d380af022a16bc16482cf0a2616f4285839507de056c17584150ad2392c6188e511c5e393c07a857904ea1b14391871907aa0f6c1db83b508fa280c632909b084604422b4c4bd0f1e1bb437886bf1ebe14b42f68313051638b422b8e40882b19c46ae8d67097a03d42bc834108173f7c13a419d84ba2c4403681ed17e6105c2b2856300d2007400985051f960734283819c87b30ddc0ec82f904ba2c44034806d003e007402780131f960aec2829017047233b40f68bf3039a141c7c780db0ac61594074841707b205f4210811505920b3c28985bd072a0fbc8be8eaf0472427489b86ed03aa1afc75384571d690f660e6819d895e0bf40ce42f983b207b45f9825d01d22ee484b82f9056107661bb81d883fb009c1a5881a83b30dc47c783d9082a33b42058e211c1a392c28a8e4d0132076420a840b1f1e0f647108e0d1c96145472680990c5201d47098ced0aa215942b18be70a0e1414210811509861b2436b830b0bda07f478682ad1c7507f61458e0d09c20cc428881c70a5a1d9c79187530ad21a6436882bb1f6207f415382991e4a086c72b85e31c5d102e3148075082a3e3c7098ced01b615441ec80e90aca158c0718be70a0e141425e848b0f1e44dc3cc86ed0dde1bc4013864d1e461c4c7af83db036a102c04c8421022a1aec288852d0bda1b7626186d78d920c3a261c09909851aee70980411846381c71184e1076e3dfc70f812b05ce0aec16581fd082e40d409f86ba8817154425e878f0de23d7c7099137004e122c5f38f330a5a17b42c382e7054e1714257831f081632741874629882a3e3c314867181ce3582314c41507b218a41b88f8f01ce356c2888099091e2f9c283850519da19c40ecc4a703a206dc0ec83a3043618bc40b467199da15942b180e70132154421081150d92130c33846c9813202ac05781711f3a105c25186b183ae1a62338c4bd061e17b48ae46299f1e10541ec8f3301ce0dc4358448f81ce356220ac4bf04720f6412e855101b6105473c80e721e2361c8c4820d00aa0a2c03f865d0cc23c8c38a8f5f07aa0eb419b80af014e0c2c18985ed0a5a12142858f2f20ba3f3c1d182bb0ce241fa20ac3d90a0e14142a880db213a1bbc38983d5082a18a4247809906e208e43148bf30aa24274377871307aa0eb437686bf1cf6465c02b9137004e075421082e7054e0ba408a82bb058a3a041558e751f5a375a247c2391cfa0ebc1b88e7a882b0dc41ec823908aa036c2a8909d0dde1c4c1ea83ad07b61bc47af85070a0a13cc0738bc31b12) (ReplayFast.packedGroup 6 0x2e74157840f1c5a15c4724417d9d263bfc6d2840b1de103d673b80f51bbd03f61458d851b4635cc6d38d9b038e144426d832f05420acc6ca8d510bc615c401d80ed04423daa078c0f11dfd03d601983d281e312e41ce404f81d2038c12e8003214a013c0378438809f097404b8cb30936038c82083690005009e30c8ca4804707bc3654011861e0c4c13b83008007002412e855101b633b401385670a82039c07180e9000600447898db3004639747d981e31f1a12c407a4023a21a3b24685862d0a66036c01a84b904260f4c74f81cd09d635ec15d8013009e007403682b100fe046c315865d0cc2199c30586bf1e721c543b282eb02b20bd486383d507b613f42398bab1dc23c1c7a38e6d0c7a121c26b8f0f075209d46398f1101e20ec2008c00901ce000c013856704ba443429f8ced0aa2036c0118fb303c603f40088c690c4e086a008c0db00220fa207ed10d18d23aea011c00901ce000c013856704ba443429f8ced0aa2036c2b4833700460fa424282f90461008e06d8e290d520be476840038012009c2b3825d01ce15042a880db00063ecc0f18f8d0962008c13e80f58c4e03d2011c5510012097467680270ace039c001862d0c4e31a401140118226004207acc690905004604c8f9d175602bc10e40038012009c2b3825d221a03a407180e70a8218b43118ced0aa2036c00186251ff200440e681ed09d635ec0998013009e0074158813f01fa388c08d90390c160bac17a81591c622eac1a58e5901220ccc28881c70966392c1d58037091632f422486ed0de21aac79c864b1ebe08a463980f50a5a092c1c28b1a81fb073425980db047200d4109807f226e067408d86611d7e17b462e8f5f09ea3b12008c009004e159c12e910d00063fe425980e70c4a154406d80111c1e384c10883d3226e00cc72584071b9900462598239006a0f4c73d40038012039c013856704ba03a429f862d19da154407e8d7b00260ac4001834b2071000e06d85510012039c013856704ba44340088ced0a82038c29f80fd1af613ac099801d0c5a03a415884b309b205f4027801300063e745d580af08a9000e23c82f909b212cc1988e4d1e66000c7128cbd20721bb437786f107562e7432787131ebe112427d83db0a5a06d42e8859114a105f60e6862d01b6046c3058159175611ec0e1817c80231544004825d19da009c2b3853f01ce03f431680e91af60ac400e801309d604cc0e6910d01c6150431380db0a120f6411c84bf006a07f408d9039066e182c1d48ecb05ea05642bc8ecf0a1e0ebc008911b0d7a075415683b887b3073431680db07b2046c5d5845582b2182a0fec1cd0c5a036c11c80351d86076408d83af0c163b2c0ac8baa81fb0cc488680db01fa12cc26c837f066e07f417c8f3308aa071410883d321a200cc3af875308f2373c1578e33081e15c4732445585f211e470841fd81b611540fe81c502fb08e40be4455891e08e422a40fda21a036c2848e1706fe0cdc1ec823901fa3b2a1ecc46f1cc10cde1d28f9c841700f426d820f087d009e676800904ba154430b861f0c8e039c013820b066e0f646348e5c87b336cc78980e901c6036c01a84b904260f4c74f81cd0932105c1bf80490872067219bcef50417036c10584a706fe0f642be80db1f660be47148337046308c4731457d81b63b4419b848584623c521eccfb307b1086e10d81e31f1a124477f86a7040a3bc42428e9284371c84723821b1dfd129e10580db1b220dfc7d9818b066e0fa61188db8841703a407181cf012e082c1f4835701b60f667238eff05f312e410d420b86ae028c04b81cf01d2038c06d8d6d05f201241ec8da4804f002407386470c3e185c30c8ced04ba1544013820b04fa31a47c684b109223ecc0f180db09071a9c1028ef31dd23a2c205c03707a509f66348d9c8417082c06d862506fe01242058e231cb6071c2598e3d0b8a0cdc6e68e5900660ccc04883d31c1e073424c841702e210f481c8313061e38c413e828b055a0bac076804f1cbe194c361870e8817012406d8239097e00d476383d3042639ec0e6819d082e1264758419d81b605c481c831304fa0a2c0278f7a804f1544004825d19da186430b861f0c8e039c10580e901c6036c19880230ad23ecc2e28337033a102c799846f1cc2373c25984d900663f3401384d3082e05c421e8313061e38cc14582ad05d6178c732440b847212fc10d80351d96378c1d7801107aa07542058710833b3ecc284819d08f711ec6ad433780920e9481c8f9d082e129c269419d89b212cc02481c3047205f41d2819d066e35c20bec3311b1605f428784828af308e425f8ecb1da63b3c28783af0bee1af22b4c00909c3039c1bf44d38332195c05284ab81560d8224cc2c705cd102e35f82e905ce0a9c14c82bb1da63eb475540238416036c205802309320dfa237c231075e11bc713449981b6038c0748fb30092391425984991a1206742c3846e89333f3401984071b91121610884aa88fb0a8430e402380463ecc6af447b84623592011cda30662357c0f18f8d144a0a8415984910c1a08146b98d851b36369c6ca8d51038a008a21ec17105ea0c3a205c239097e102c10d8eb8882b10141bf440b83a6062a105c0e901c6102c1054337841e0cda10dc0350435102e04b81cf01d2038c1f4c37f00920f6621c836183ae))) (q (q (ReplayFast.packedGroup 6 0x2472177ca4d148e0f2452742d98b7e144c1c883688567198c15c427d926a2d5c1e68b7084f73db41f041f9893a07e213ac295078909ce53e890b079e29ea12eca1114120f24507424b94222ce45b8903f16f108ce50884f9142508a609885dc8347084c0d1421f80760bba02ec4bf00b900b631f802c843b18ec319421b800211a2102c1b10d2d07de108869e83eb443c10f41f18786432a0edc9250b062cda0b9c17902e6018a0eac0151e7d0706567891507962b2207ac00108d203d20d6c1db1c7506766328cb508ad065659e845113f505f616c910f03ad055e32590c482a3443c1eb41038206016a0a6cb0315fa11ac8bc89f2827706b48a690b70b6a2962087c5a503e10406251851d0d32017a07ac1f10cf103260da898e811f0114864404f8a0e067a015c425033d008e05280ab005d002e3828566801318fc1934001800200240058a291456154406d8965146e28c431f81b3064a1b8c3c18729027641b420e919d2046043c2cb8fcc8017039c005856309e600240278001094a097401180c9029a03d4057813f06260c2c0808159140616bc0478151216e00ac5754151958225d487d89d6829b000425282ed03ca086c13d82d52146105a064c023009e002400580e70ac6097400080af06260c2c08084e50b5e079410d84f302fa067422484dd1fb9008e00580010045002e004800b0002129480c864708e2188c0fb400b8012078c073804f04ba175c684800b0c8e159c2a0815680170974027800901ce032468485d706260c340de814d0302002c24d8cb302360b3418040c99a12080c10281d5003a007c24d849d032a06f41198285013711dc1894009801205442798001146e28ac31f83270dc61e0c8ce8a30804713cc04d8ad30b6a2b2a004c15106ee054402781f50012008c2828001094a158c12e85650a0e0704285821d1622004c0648f2903e6097400084a505da0704285832105760a2c2a880af061e09dc0748417087205640298221045208c625e90f70a5d08a671d8eaf1daa3bac25f8be10ee9088677890b51c8d087600085511f1e021e73881fd097a14bc3b681e90f1e42746af402382a2141400084a50ac6013c12e85650a0e00240e0832109e6008c04385af0135008e0008009064207d40a88505009e0974011815781d2002a011c4f31f1e39c456a8abf15a62b3c0ab85f70bb1002601181510aca0004252800903e7058488c419d83e63e442cc89748013008c0a881f5009e09747e585050a0e15942b183711f1e086c6768001094a0974057830f033a0c7c0cf862104fe00241d580a30985008e12e80010045086e5f98bc9041a30b20fecfb11b3507d61be8151800205440fa834b145907d60a8834b01ce013c0a88fb31a1207d47d98321080a101c1a782b920720b3420b41f583ea0d2c0a841f5800228b4027815101ce3ecc12e80e903ab34242eb8203211618020a8c04f04ba039c1bf90cb000207542fe81f51a120acc51280af061e06047c68357092a11f410e813f02a20fbc83d844903e6452c0fe8ac3194227820fecf91070e275a0f9c1f3158d07d65198f951472114405789bc83ab0974073837f2196013c0008a2d1a12075430f862d214107562fe804f04ba432c0738001145a342451284a5030203a407182b3008e0d5c81c847d014a05fc07c84108293052419c4023954a2afc5698ab7004625da0c1d13903e905f65618aa714662af457581ef0305013e174804f02260a9c0ea86470ace13cc1738321000212940b08a0302f9023e5598ab113aa1134047402b958e27940158ae483ef119469581f5a04207c20bec60700be11242d7817d216e07ce7c88aea83ab013c18482e8833b126c25185c10105046e0b88416809f013c1a5804f06ee046c027837703020b9c19082e90002129412e80e900921964269862a82370604173832105d20004252825d037a038c05581710cb2134c02d409b92ee2afc8618ad2809f039c0ce85070a0a0dc42b285630002129412e82e7064203a4071809b009e0074099913f0592046c339404f81c60c8467685650ac60004252825d1622013c31086dd095d013e0748001094a0c7c027830e833b039c00084a504ba009c0c0837f21960b9c2ee81a10266134c6598097093641041b4417d95862b04563835d12e9055e5678f91157d03f625a83d281eb07b45f980e9082e0bb430040f182ae1102027c0a50156013a077c04b06d1013e19081d7005e016c08182dc80170bf47cf40098806119c20082b90625001e09590e880071cec532400180120004173804f004e097400190cb0bba066403787050ace185c32384d30cae02bc0774001809e0024073825d0006432c2a880db000e3ecc0f18f8d008e42a4258817d00820004005828b05660a8407a80f100aa08441e99137006637b2078c1c718c63a246ec8e951d060cbc24580370f1e03b406e8139026e15c437685a720621afc06286cf03e609ca005c28b1d723a447778f010a220acc150832f006e1e3c6fa8ed70dda03b42b881f70d7e088413940018516368c6b980fd1b36369c26d800100160d1421f86ed054207d435f85bb1b29001e027800901ce097400190cb0aa2036c003818b1c8e03c40c740078012039c12e800321963424027855101b6062c78584b3031e01541e984db226e001c01a80331ef245ec70f8dc90ebe) (ReplayFast.packedGroup 6 0x272c1e9890087a32d345a28b43169e17541e843879f220e1c218439788820c921adc41d089e2e2a18fc31f064a1b8c394841d06b6287c2258a1886b711441ad8b8e863f19545a442639f1a098c890825f0922012c28a42018936080483e823507cd07ce1cb80b6801711a400585050a0e02dc47982e7053207cc18781730c4e188c2a2910d1af644520b9c25f063e0b240b9400b9e8223cc005837e8afb2e945ca841d137106e60dc857e825f3e4409740cf83b6033c0a3457986420b1c8658fa907090f4e5118961143601ec1e94569865e0cc4782453f88a224ea29bc2ad1ffd13fe28284fe8a6b0dac1e044dd8c321372120c241126914be1b282748a330dfc8658008830f086c0c3446188c206b212cc51904b114b62348001115d14ae2348001104514760de85e8892f073424b450995da2b8c22789e08727153c1b3839281f703ec5118a27089628821b3c3670a11145e128805e81f703ec228844d173d0f6e1ed847c84b30964882426584ae099228acfa91faa096a06ac3c321960352289c0d1052b0a5479e42f7858a0bdc02f450981a20f121c9c02f01a20e4a280c5b715f511ee23d8f9e89ff0d941bf40fb81f62e9227dc07b0e0d13d65518a9b08a2273a250c63d0b8d0ec61d8837e86df12746a1836e81ab0f041df80d51af5034606884a089e32d8c5be8b6089bb186c27844d78a6e14d451f4441a246107216fc14f08810a7614e82de820b041475044d3a0ce3c7423e44a98a363e72245c92d08a223e2151c30f054618ba215ca6d14c22a4454d890d0c7e4194877901a83ef413c04c81f687db0bd416a42e1800202da13fc3f500cd08b605b80b5003a14020fbc4030755066e4be898112a60d6c4bd418f9212243439c891082431444140408780d608841e589108013021c000818f0c36097c1bf819b1a1204844b4890b14fe29ec5328009032229da0cdcf8d0b8612447d4825a824300040c7914f010e0dfc12f86470c36185c30c863104c211a4684812102f605fc0b880b101520eac0068151005e06b438b80d70722096c07c895b20f60c0c2c781f7033608b44868a9b151a4554536422d845a08dc7f8902d0dc6296c4b69099152908b64848a7114d606e434641f788d629144838f9b149106b61f68bb28243021c6848001031e453c12f82430c8e1864130855111e60c3c189873105160484292824f1e960bcc02d801722c904863908d090242130c7338e4483372a3c5398aa31f3624420c7c087031e09840b881770ace0dfc0068704831f000405b88f300161842090c18b03ee063a080c3cb151103ee2278b98810f3e3c04340cf846e42da043c37104be0adc12182610a0e14142b284f3000211a40438161022a16bc067810101f6181c2328c1081f717b400084690aa21004118850b18221c7c07d4101946e28ac861896481f7062c261803706861bb43788f231ebe12a477a8ce31d25033e2f6800108d2154473881fd097a0d043788f5f0a5a142c11884d2810f09842b2856309e600040678087035a03ec5198905079628ba07dc0011ce214440e080fb0949033e12f82610aca158c000810109ae048412d819b0342033c6088001085611a411683ab0af61044245802b05aa0e546a1422d800211a423390eb061e09fc18f41218002304407dc00102420eac07d8fda8243119c31b41018aca158c00085511ce207f426b81010316129421c82390a220b82080c5650ac600042348101033e03ee07d8097085615ec15c90ea8203093c2b28563094608b428e8101061a0c3c08a812105720b441c244d789e611a42c78401034e19b40cf82a509ae0eac245851f07ce0b5226bc1db028e08dc8ac41ad800211a42a881a70cda067c145850b0359134e7fe860685c30b8425844c3a2f63bc2258ce3d1c3e382c28a8e3e85c314ac3598e428443114417040878aa2021c51b8a2b12ca28e48ad8220895f12f47e88344894f3bbc6cd82131c7508c62d085a5033d06b604381ac844315440d6c221046206b2252ce1f1cee08346c240ef9e3a080407781d688f7007c23d427f85660ae413f8698893302e404b8472891f07fc12f448b833e1a641804429806e10a41a4448792fa25e44bf4485878a0354588448389923f9a23ec54f01ae096a22bc24d04bd0e5e22b904e8243000408f8121085602dc7a5839701e90a5e02f82970b8111ee00e815b056111e628982d688ef00dc01d8d5088e7097c13480e304b50a2607f828888df025c05c445781320eaa0f8c1f11fa90e0e22e838288ab0e441d5406581c60192128c251226110fe0f48f54887336d4724442585622c42207c44f128d102e6d38da10bee3692191c0ff050d03ce07982618646097e130825e87d33f241e1439d98fe096a079c0f305d10cf601f80c3077505ce13b831f0c42144c1169129067903ce073825f01ce0f8402c81d50a8a00fc061839d20be173412d830302e63f2407983aa87730ee44c943e181ce09a21eac3d504d10986000826087b731fc1e143d9a2ee451a1ebc00107ab2c6412f43d383621c1a1e6c3650722067a1dcc8ed079626421d8c3c31fa90e7601f81d501690e160bb817100b50d7631384ae820700ec80140ff81fe040a1abc23921690ce66fa8e45051a3b5a180c51709fd09f6180827c866f0a541c64301925e24dc1e58b5885fb247c58a891b0792)) (q (ReplayFast.packedGroup 6 0x3aa20d1c1271b16084c262807f1cfa036c6488081034640a476241a3808a0734038831f0046029c2cd828b03d5049e03f80c31cf901fe0738d8b03da01fc76581a3024e3b0203fc20d006a015406d84b9231601fc145865d1e4610cc15d82e51d65068e73e80db01ce468c6c5412789920004271847281d713cc000848300023b2c2738f991d9a3d240f68ec119223e3c20b8e25024e068c754857101d605bc1388de083470b0c17340eb8002139c7cc8ecd19223d2407481e71f1e389409380ad1d82427437686bf01d6123c17340eb839a3354889802f1d520aec07585ba824f0a4c1478de1053a3aa2079c1271d0e03cc6cc842b1c7207a477284b91db6068c14584db041e0dd427e875f1e460c420d1c4b909b6083c14f811903461a4c34a8f230c9e417427e82bf0b6e157c7be40f381e63b6a1bac1e91dca156c77341e9824e3a1c1be8d99085638e410681e919720dd476f8e67051610da1bac40703d307a41ba8d9908620db476f4431824e3a1c2158e39041a399c145843086eb0dd40f4c1271d0e3b8c2158e391bd60df46cc820d03d210ea0efc1df08830a2c17441e9807213141a486ed1e46052c671412783d23b94093837d1b31049e12f824d1d5a10ac71c81e91dca3b9c11c844109063b7c218828b024d110612f81e91dca3b9c2158e39006a0934756851104721544140843b86ee3b7a0f4c25f049a3ab42158e3903d208e477341e9885638e40618d99042600d425c876b0d261a6c34a864d0cca193c21d842b1c72030c6cc876b0d3607a401a8ee706d60d1476f423f8972084c11f876a8877437c771443782f601960328ffa88630ba476d442b98d23b6a1efc2b122250cb675883df1de906464b98191156a0f3c1e4891315562ab419684f914510cb606685b50c7a0cb42e583550f1202bc8b1874d02561f6c558419192e60004489819115511086000800a863b02c405481d68257254c4f289dd137a278431e831d025600044f184f907921082095c8f702562782211c1b317ed108619689db06aa0e3218ec9e1063a278c2a1842113b50c7670a89dd08ea14cc2a1854f13c6274c18e89e10c820f3c4ec88f7019a254c4f289bd0b6a13e48ce8599065a1e243c083550e561d648b190770846277a210c001079623da095c3cf13c6254c4ee800113c223dc4de812b2336275a0c8c1911fe110661e48a8887d30fa432090fe87d32a6431d8a9a87cf416c28b43d39dda42d472140c981922cdc0d9899a819306ec06442c5951a271c2288a8e84df017c162826e87a30a447d743b9880e0dfa1cec4651fb90e1e5bd852916ed0e0e2fb919081fb00cc07e438187922c042ab8b1286df000424341f78a2207da1adc3e909a50c963cc84c286431794786431f839a01c401743159d6e390c11c8efc85bb317429a42638c0a3eaa11bc2550b1908160a581b683ef12ec2988f611eb506e67c885b883570acc18941738982313202dc26100b5052e121825e825f09841c2410384c218aa070c9e70a11037e33b8729160a440c20e40cf846e06e205ec237035606c4494402b82c20602005c2e90016047c067846708220eac1c08309015202c40ae828b08d203cc17383610642097c2a2814b09e60dc428285071f1e159415b817308420e1408a802b017a17342d780eb01be040c07081ab025e42dc4d889b7089626ea0d5c2370372264a070c103036204bc19290b70dce19a4070807b1fae0f2c035412f825e0f2c131844b167d04be0fb914b1699040e0818237216e25244a6844b12a1040e4938929089624b206fc1ab0206037c10283b900f604bc21542059f2242dc7eb41039b5635a42628102835708140d5894d1f2224aa0d5d14b035508161dc8f9111e106ae861859903ed052e12f854505ce0c8400580cf015211a4058836101e618441818299070a08047d441039b56040c6a940cf8016047c2348baf040a104416e84f306e214142838f8f029615942b1825f03560adc1f783e3022a16bc06742dd862a03cc1bf87050302002c08f8205082211a4173825f0552134416e8fd506d2126c1b78f9d13ed0b760b884ff0786035c07d8579073908160bf800a81f7442421b400b8016159407d402b870610ec1ca802a83ef29b45a68b43125237a44c94189924a3e4449a40fb816e07dc05b800b01e60dfc1aa81bf1406191c30f861b0c2e186414c835b0a4a0f940c4844908220eac1ee80a3049e016c09282050706257c07d831f05b90816501838707ce0c94371872908322dfc4d58a8d128601ec1024387870e0c94371872908320f4422889c711fa466c4ae43d197020f2c4a243878916098c22883cb13f9098e1e58b4083130d6c00580f306fe0f9414c861b04c602dc1aa8a030c8e185c30c8631070e0f44208816b07ba0b747c8848114d6062453443d1853202dc50183a707a20b7650182e705ba04941f383250dc619dc394857d0862179c1e94431935e251c41b8a9087cf29b45a68b43125213ec4c943d19f2212043a485db07a20f0c12f43d187a21d6c4fe83cb11f10f4649383cb167d0e1e501845d070605ac0c7812f14da2a6c546839712dd0d6e14c80b7001603cc1bf83551406191c30b86190c62195c35c813f03320b9c16e81f107020e9c20883dd070e257c07d831f07a6463419286e30e520d6c2be438794060e1c1e88ca107a7) (ReplayFast.packedGroup 6 0x23ec3c68958845f28445098a0b0b6a270c119866f0f121cac31d895920ee10741ee835501ce283c14a85992182112412e8109071a45142a58c5d06fe3e64208415fa296172a099c00108d20c341718cc8821f057c14e894b089a253a06cc3e304822ecc47d853f1269020e1ca842c8037006c0418581054a428c07382f102660b4402f80d907b2105206cc001098e138a041c581054a3ef485182f1003709a4087860303a2006c02f80830a8208c200dc0d90bfe180c08788f3048a009c2c082a5050a0bcc0e884c70ac6045417b82cf06ba317400d410f8b020a9406c8245050d03662c085ff0612180c18382870506009400f8131021e2ebc09783a501b2017c13782cf04d20134004410f86120c1c30185ff045e09bc134858103a2043a06cc25701b20992117c58106120c1c1418287026208bc02f82db04aa097a117c3070b020c241438025050604c409781af03a216941ae41af849e08ba06cc54301b1010602081ae87cf010436d43df80821a221e8c0410cb50f060208614877f01043ac405f8c0617fc02f439f8c2e191c6644385898e069c0cf41dd806a08340ee428f85a60b2c00441178a6e180c08b428986e20ddc15f837d001103ce304828900160a340794289851e140a130c2610511083e130820e86eb098421b436d84c20f7a1b3c26107cd09be130826e846f098411b42f784c20bda116c26104590cce130847a8663098421a429784c20a5a191c261064503fe13080fe86030984180411b84c2046a18fc2610ae50c6e130857a862309842c541df84c2077a158c26105610bfe130849685e3098420b405384c2014a006c26100190a6e130829a80c70984031422784c2089a0f3c26103cd069e13081a6822b098408a40f984c203e2060c26101810206130808080bf098402f42e5836640da171c6210b090b5e4c7807b14c90b0e2db82c31ea219ba161c1a921f1045e13081170bfe14da14ac1b50352283a0cac195166d08ae1e682948147419c051822a857f150c833848485470e94620429f8472459a105c55b0415091e11c877484470954588421f83320fb20fdc5891389046625f81188393307c21241af863616dc36d4193800225c20abc32f00ae055a044c041097615c401981731eb646042f985ef0dda022437740dd807605ca044c21f01ba06a435f83d102860bfc2b880ed039200ec197819305e214443a98051035e13542d9405180a2022432541938b6e0c6c09480ed039200ec19786d50db21b4c366878303261dbc8188fe9018a13542a9850d048e14f20f8c2110e1506be2fc878b1fd105ce0b981ae827b0cc409e41c1808e02e20b3c0af1af903467dd80010381027604e80d1073d00860108166819f01a433e40bd819e02f20f0c3330ad10196130806481df073407741df839a14720d8c2a30625059e009836681eb067c1ca80f4816700c4059406b80d6190c31c8b7880d72ce431a8b3c80ab08e475e400b80d6380c0b38e05044637ec0058d5706fe01540f88ddc80d7077c70282231bf607841a286ed0c9a059c6ff806b1f1e375411c8de506e237f43c281b11bba036c79d41df9c0a059c6ff850f044637ec0f084bd0ca2077c70141e1844637ec01e80371baa0a7c6ab41df844637ec1be8d571f1e07846ea416782ce077c1b88e0283bf002c6ab81fb05c5059e6fe82e30016355c70282231bf612f40fd8e0302ce459c0ef8df883c3459c0b3c20d02cd06c61118dfb06fa355c7c78dd52346059e6ee81e11bf1015602a8037097a32f410884db0dda1c2c86381670d5e3c8c2ac81b1220210ca0fdce05044637ec10981fb22ce08e41a38de484470ddc11141df8472077c6f242238446002c6ab42239c060afc1118e031f6637540fd82c31c09088e701831100d6084c51a406b85c6002c6ab806b1bf600dc70283450dee1a7425e82e503ba0b0c16b406b862200041118de500923f141d480971c0a0b941d28dff0a1e002c6ab85510f6a416c7ba80b313ee380416181fb1c060db46fe822b075e01aa188cfb31ba9088e1728e050a22002c6ab85511f66088c6ea42e59bf20b94701800b1aae07846ee820d1f1e3752172c00b1aae084c171cdd51e86078a111c2390f69078612f81e106fa355c1268de51c0a454c6ea803505c50786702825f06fa355c121824d1bca14447c78dd5006a109c11c82230d561a4c22081e085c708e42888f4905d6097c12984bf18320e14185830f051617b480e81e083bf00d422b825f1bba090c1068ce31e461a4c0ef42d79aae0cfc6ee8009041a110473342c38472115c6f2400b80160de46fd400b9bf20cfc073800b04d10a7e7a187a083f7377410884db00aa38147bc875f0eca3c8c34e81fb053e0aec14582e31bf10afe2ad8e048037006c00441f3880e100c0bd81f2853b114420742719faa0b5a12cc26904be151412d4249849229ea035c06b150908ae1df82590781083e06083ea83d7156c72241e985421e820c8c46b1566064455741a387922e22093c1a9223903ae075822b04ee189c311911481d7009400a822b077501fe03f8e2518d23aca03fc1271b1601fc76281a306d63b0203fc07f05160ba4759407f9d6601fc73e80db0ac203ac76541a383463b2c03f8e7d01d63aca0d1c1271b16038c07481a31bc21314109807f1cfa3acc01e909d1cce258c1468ec51f4e)))) (q (q (ReplayFast.packedGroup 6 0x1d443c1877b0dd21284836860f058a06b41958a72835b163c2fd40878002280c240844900060d2c1d583950722021a0c3ca6d1f362a320c1c05d06fd057e2518699060104f60008047027a02d404980991f8a3e3c7d9825f04b207541d84153848a07d209ecfb303c604f4150830302ee05fc023800121c602a41548f8f1f1a097c24884930a8a08d40a983bb04be009c0c083ab02fa0d6c0d683a282a7094c15882fe827b3e3c0238001012a3d2c09e86870c2e0f5209ec0011f1e191c1ea41338d6612342ba4103838a04f207ac0e71e8100862488132802b0054081401b80360ed200fc01f004103be10d80f480df01bc077414b814a077a09ac54d040104ce24e852e825b0f1c1c9411f84ee0b52075c0eb1c5904061c780d481f70e3c0a985d30a260d4c1d540bb83d6391a04ed06704bd00f61c38ad280532a6c5388029007a13d47c8403d94fe00f454f8a71013a418420c409d8052273c8b68a94807b29fc000890f020200a44e78a7104be45b48048a948053209401e8a9f0002243c1e58a7f151240ec2a1809d154611c412f8307005604542838028813b00f454f8001121e0f2c5448a7f14e206ec19486e7030e1d3454a844b030900f62a88269015e29fa014c35b056e0b641e140058192265c4c78005133a267c2da802912d100164cd80bb000223bc1e589950a8611c44cd898f1fe219143718783000a163c4cf906d132d00163e980bb1336263c7c884491fe20004477864507962654835847f134200f481f86e30f061ca436f8317133e265c37a85b522aa17c40af83bf1306135408f8004807b053c7c9903b069e0d340c0844501f611841cc809d0a5d00162da841108420f7401e915f0836001409690d70cd502ee4c7800111de266c4cf8ff10dc61e0c27987d30a0a141c09a902b1f2204cc2c78449017504d64cf86470267057c2da8996826329ec540824908a22ecc1174121830611c208dc92316520f3c5954103804a025c1dd404f8a0a013a07bc563070903ce204800a81130a44044409b821a066a01dd0cb09d60f12011cf8f1e9201b401184e704120b345dc82d30aca073428380f7033215dc08a802b06e20afc00084f3017a04cc18782b9063a163c0a3915903b5008e079806d1772139c0368f9f09ce0dc407b803b00da3d240cc81cd04123e6409882cd0572419c17e8023013503de0368125039a03dc5888371080e040c8338045080600bc04c83ab067604241ac914303f644ea081c00103e503ce2658fe68077139c0368209059a3d24098828b03ca00ec0798f9880770a2c01d40f380da2c4412684e704120b3416981cd0aca0454283802b026503ae6328e40807734dc0794039807600e4160406381ce018a072c0a503ae04ba02ec05d01ca012404680eb014a03c612f8243036e0d82075c04901ca02340d08fc500ba08b4163825880bb3ecc1bb836b01d6040c08d80e700ba03c208dc04901ca02340d08fc504b1040e075826900920394046806d039a03ac20281a102ee05ec7d9836b0046017407f8547057203cc32f40f19a1209cc2a38d7c81d70fcc202804901ca02340bd8fb306ee00047e280b5069a133c075800108d2068412c82cd04760e7c2b340eb83420ae4166825881cb3ecc05b80e5009211bc07483ff080a40e48958267020604d400083130136207c166847281cb02dc073836b00ba151c0748001009211bc1bb8405077202e48958267020604d407282b904be0b1c23980eb0c15039614c82cd1a1235f202ec3ff06d603941f98bb305be188c02e84a881cb01248b9912b18ba0fcc078405d871a0172046c11b02ee0cc203ac1d103ae42ba02ec0490545002e0058ded06ee00f60058ded00ea002c6f683a9074a40ba005cdf7007a002c2ad8df500ba3e3c6e4405d9aa20cfc02e403d801615441f0400b8016377c04b833f011a37d47c78dc900ba354401f80e701ca438c14d400b801637240d7800b1b9200f40908df68017002c6a88df7067e340c6fa80e71fa6052a005c047006e3e3c6fa81f11bb228940058df70a221acc6f9817f1f6e37c406a82711faa37ba0a5cded1bb2082c6e484db096e023415e84cd0016377c2888dd9038a37b419781e91bce15c421f868e811b37dc0468ded0ab6025c1cd8dd90296039c7c6905f09be1e820a5cd5108ee07c2046cded0ab612cc6e4820b213a37643788f5f048e115c6ef407586f237dc7d98d511bea156c6e4804900ea0dac6f74075847e0be411c80db1f8a377a02ec14b1bbe01d40e98ded006e37dc1a282390dee1a7402e808c829701d46f6803708ae3764106814b1bed077617980f28297074c6f683450dee1a740a540759bda28946e484c5006e131c1b883491bde1bb437b86f11e461a747af80751bbe07747f38551048e37da0eecded098a37640ee81af847237da03ac07508ae3764004820d08a63ee4671414b9b9237b42f08e67047206bc6ef405d801637246f68239213a1bc47af805d0b2a17dc6f98225029637c2112c3a715a5052e6e48ded035e377c28882390122427437686ab029608920d7c0f305160bcc4ad80970cf6128c0d7828721460c8c00b813105e2164a138cc01075e122437e401180220e6c217426f89de01c417f426586d213b4138425786ee0022122c013003a123c0a842338f2e0f7a117c2e11426270c5088a0b045e) (q (ReplayFast.packedGroup 6 0x1ce0008035005a02bc02e800d801a1c8404d403581ce01cc01a80c70196432c06740c7839a031c0798034818f00d406380cf815e016a063c0e71e3a01ca050c56b0ada0f9a01ac03501ce01ce0068d08806b0034073800108ae028409480351b46156c6d24035800204a405d803504263ae477f8511000204a405d80e70286129c85a879b051601ca050c0e708ae036c0c58143094e0dfc7ea8037075a028472381eb03b102861098eb904723bfa04fd177071901ae0008d7d22760d640d9806b06561b8c3c1824b0676028427c919d16f90226073808922fa015c196409b81ce036c07b855b1b463a445d38eee8117039c06d809a8113039c06d917b226e062a038cd09003610e46d3406f80de0504045823280df143c1c58389028a0ecc119402b805600047fe402b800211a40158f750036033a023c1c3038e08f2003c1b317da001c37186e900f6031a006cf8f008e0034073800103c63e347d98113060a124c4ad84731e3a0dfa02dc0e70305011e634800d0396289402380e31f1e039402d8fb303c6097c0ff806f03ea0e740e0406f81ce02641d8405b81c6072c02380e501d22894006800100de044c02d849880df038c0e5804701ca17d4185821f05e20bb4000800b000a08bc0868aff08d62c245868557161d00366348f8f1f663e3424a849303c60a842fa80e3008e289407381cb01d201bc1bf800d014a05fc0b880f908210036073837f04be03a4000830f00e20bc40068d6f04b6005417d81d70c920a5a038c30f01ce0dfc1aa80db04be090c597800b0002055404f903902b211f41d183ab089202242ad81b9172226d45a581af174101be02380e703960dfc12f825500e201bc0a482f08113368c76b8f0101123bba07bc0e71de23bfc7498da5042203da087c0f71de103f655e83c9157103de07380db1b4a2e9c74940f38156039202dc279015e029c05682ed02a2016c16a811f0c320fe421e40ef8502142c1d08ea280c703bc0cc819700c503be000837d00b20f5c12f861b067a093c097407d83ba01f2076c3770841033e0008469024102d61b9836b1faa0022059c10d001500ee833803a81432dc45b08a7b16e6190c0b2409b8326391a043ca330a522a72041c41f230a088422689d080d30aac1ba404f9d1e3bf408c8e428083012405a403d80f600a200dc3f506e2101401e801b08020eac0518066807b0104234803d093a128c07b81f8807b0104234803d009e09a201ec4c700d216b415682b50516100400d840507560fd41be804108d2126c229851b010600242b28115019e057c147812f007a021c042807b021e0c541e9408592be0c540cd40698802006c20285a903ca17b41d5809908120df40208469098e026c04284e71fce033c3108699059e067c2a882a7051e03bc09782bb0a1602cc185800b05d601a40508ed91c8e13a477880ed04da3f7c84e40a1895e45ea034c0690255026e1be8041010a13947cc82a704ad0216234826902c20452020c01b098e00041b88041080210141fa85a106f6138c7f383370756019c239406981360642020c04100023ffa020c06900020dc4073801b098e163c279828b06ee0dec2008f9909c607e47f38453066e0eac2728f8d015e02b405381510746107c1fa806720fe102404281250332065c0d0844304b609842e780411ce2002c25281fd00720d0c376871d06ae03aa020c001005200b41f484d70b9201043c48a5714a6259c51d8127137d021689f80a105e101a600081168037006c2638069000203f2034c2a706fa00f42c784f3000a0324034807b05ae4564014406992724564492401b88020fd4153837d003615440008505051214b40a38c11000a131c2c784f3007a172403d87890e9a01a200dc2a706e2131c2798fe708a60dec2048005003611e4079906304e609f408d821d20ce3d3c0f7808481e7131c27182a706fa0dc42c784f3071a0cec01e800b0272456489d40d984721292034c931126a01a42da80d90b3101a649d8935048206d40c2403d807a01a420280f280d300042c784f300ba002414481ed182201a40a3403d9b4a131c279837706e23f9c6cd8d9d1ae612f407981bb007a08741a0800515ce1bb40da8f53176d06ee26380fd9f321394271805e81e703cc20083aa81e7366c7c78d5f01fa42d47c78d5f098e006c6ca828d01e503f67c784c70316073c1a3851f04ae3fd40fc80fd04fd064e6d287931d25031e33b87290f0606bc58280570c720c5c8ce841d084616d425a90d109b216443af864f0c9a1d4c06387610a720f020a1c34b00b903de2b280f680d3085c35287870b9100ee10180690075015602a8f02810b2bdc57c83cf122d00b61348a6f0376273454c802d207e2a82016ca991fe23e4437186e70dbe19dc36687830d061adc0dd89cd032600b48078a4e805b00a453e81bb139a113454981c5032606cc06d852b022616a4094808506962a1c01680e31fba297418280ad05da298c2ee814322e2058c520810903fe1044074820e838b11247c88a98837702bc53e41af83660e5a0d6c3c91515056e0ad82f082532b445628ae915de18f44bf81b515c23fc4371834b0f06037c279919c81fb08ac13a402d825214ec01682e51f6a03f44e2418f8696061e22e8b24810f16a4014914b0aa214ac2d585a3033e00042c7818f030e280c043874b0e92) (ReplayFast.packedGroup 6 0xca2019c5ed0016280c0198a6d13960ca437386830df205a4530813f028a2a442f586568067097c000802d079218d42f680031f222704533907108fa04045354021848606dc07180ad05da0bc40a48525093d006635c8159012e0d9c16582f0801f086435c400d85d2002e0068f8f001a0dc404f800d0002003c01b802107f6003c0068001006e008401182f102de002c1ac803500320c54019903904ba44ac0ba82230a4200e2010c02100bd00de00084531f39008600680190036000404b808f08a6256c0b6807c801f03a4071801901ce02bc056800f004200dc11384030516115c0278da0806f003c0108035001a006c0008453008a119439a895b03ba00dc0b68318804300d4073800d00360ddc190837101b6062c19680570649003e05680e7006a02bc006801b06ee0c841b8800108a601147db84030076002c023818b065a003c71d8e3f0852387a007c00d06e200d41968377001e3bc477c86911d75003e006801b006a00841498371065a0ddc8bd8ea30472047403f800f088d017e01a80e7001a0dc41bb80370962036404440478002256c0ee816d13e61a2c4fa4045806a00341bb801901ce036c6d08e43062a3bb48d187351d1d00ee0578001001a114c05683771f6e100c0058039119600ea01cc10b021a039c0068377007206a401a801b06420dc400c84f301b6008c39a82f103160084196813f026e05a433f86810f061ad4023917b008a07641db83af198608ca023cef11df2011c75d809102ad0116294855d22f605cc2cf856b0b9500ee08680e7001a0ddc01c8035006e0114294803b03462e92022c03701ce00341bb80390352006c19083710032000406d802d03fa07641a08587031a1bb410681371e72318c0378e8c8077000410e8035001a0ddc27980e70a521554040807103fa05cc2b7856b0ada0f9c1f88cc6806f039c006801b06ee0c84738810e806b039c006801b06ee0c841b88019000204a4032812b00be00ec045804516420dbc01b807103fa01841a084030dda002c2328b17006a382c71e852300cd0116006801b06ee017c071806502560dc400c838d228a028c8b1861b0c460e9c3038061010900ee006805f01c603a405380ad00ca0dc4273802305e201ac022803a80d700340f68001025213cc1b7803721e6003400d801906ee0194095805f06de0184000812901fa100c005810d08ca0acc0c8406180c20f4a02fc00d06e2017a033c591020501960068371015e017e04f80d0806f2b6c1e48aea806b00040948add07922bb200cc0350032112402f80d1015e04ac0068f8f014e02b41bb83ab06de000400d80371fba114c07480610322054c1828abb046a01d4239810906da04fc33a40618516019201bc035001a006402f80d1015e029c056800101c20ff40fc864900d60c3a01ac00d0892006402f80d11f1e02bc05383770756000459080e70036207c5d58fe104a201c473881fd094a06c42fb81f70015006600c805f00da0a2c000802d1afa02bc2568449001a0ddc1d580a7015a00d41b88f8f003613cc01483e9006e020c03382b900ea09ac13b806102762952033c001005a35f405784ad006a00347c784f302120fdc15782c300ce022403c4081835a021a03ac2b9082201d4039c10505e101b6000802d1afa02bc256803505de01961ba80b280ab020c54b8221152100ce00684e701c6052c05780ab00da0232010c0551c910066000800d08a611241bb8f8f00420eac05380af0032039c1b880e3003613cc019881f071a0e8c12f8a03006e0194185800b02b200e4178802305da01c473881fd04b60774235814d0a0204cc1e490b70702264201bc001001a114c22483770756029c07383710036207c1c683a3083e3f742f681f9015a03a47c7832101c60a2c182815312b609840c582b907ee00dc05f4033800200340fc845308920ddc1d580a7015a02bc00c8f8f09e6039c02f83a306260c3c324828b20fe01ac1fb85331fc2094400580711ce207f4252818b006617dc11c81330aea167c615855d014100de8bd803700e501e677d819d1db101ce8bd83450dda1bcc38e877101d608e475e83831d6901ae7c381590d620bc202fc00d06e20272022c00d06e2458c833838d0666189c17a817c804303a4000802100be0cec00684f30002032489d90b70b6a011202fc15d01ce00341b883771f1e006c2a380a320ce107c0a7818b039205ec21c8fb11ce2002c2fb84588043006400280e7001a006c7c7837706420dc407184492256017c03583ad0042028c8338f9f094a062c1968e7103fa08e403c834904f6382a02fc001001a001400d84f3103e0e3419d80450b6a430c89d4045800213c201ac001005a25ac1e4896e801b000401a802d001a2c8412f824301ce036c0a1837f1faa026c2938b2e801b03a40068073019a039c16e837f06ca02b4000825f22ee0d8c1e1812d07220e9c060808120f608c432481a7079a16ac189400d806a00046be805d005a011404c80d50019011601a800100e6017401681c10e42026c03980b9008a070401a80e7030600046be83652256017401682090c26081c06380cb059e002c05d80cf1de2118c02f8f02819f156c75c829f1ddd032e01a8001005a02ec088855b1dde0ce473340c7806a000c039c0e7037a031c0578073015602941378182818f00d400080cd02cd))) (q (q (ReplayFast.packedGroup 5 0x1052005c015007e002c0588181004e150c238805106fe002478e8011062606ac0cc86a08017150c2b3863108e2010c2a88005000e1124001800b064e065400b80630825002e37186e70e9a002c5b28b6116ce29dc2a4807b045e018c205400b8cee037c01e8b0480070034005800301be410a003c02116e622ac59b88a716c22dd4003804e80433e442408b3b1666037c3a54017800a2cec16b87071665005600a8543003e012c00c4015804e014400b8025006e146400480d7049a134c0be810701fe10440bc8020800300b4014825f0a8a0a9c1738053004e015409782c7002a000421040558342094c2ee40538052010615380ec800300040204051800207ca027c0010311011e0008258808b00048994043800202f201dc205079900e600088f2806f000402c403580020c42019c001012900c60008f4a805f08140eb402d800202da014c00104d1008600081be80330814017400f840a067a006c0011271002e000893080072494000c00301c60014000852d110622a4450855711610006000812f014a12ac0054003815e000600582e705d20a6400080030042097a001c00d0003002c174800f060a044c14c82e70002097c00c800305e20b1c1658473002a0d9c7e482628007003c00582e90532044c18280190bbe097c2f682ad05560a2c63482e71406000c000813f207200c40248321005207b422b82c9046e0c7c318841107ba041482a913b04ba0d6419d8fd5062e048c02d81e10dc61b9c36f84f30e521a8c341840d2186456483b821502c601dc09b85b10386042c1e8859d01ba1de43268051018a0d7c75f40298332002c17482ad05ce177430c845e803303a4133801903ce056a00cc25f2256002c1738001058e11cc00a83db046a04d41b4845300b5003e0058c6905ce000c073801908da0694007804906ee40e40b582c705e1006618780010c92002c00c82e6801f002c17482ab055a097c208830f04ce44ac000800f03f20dc41f79067006e3e5a007c00b05d20aac156841101c603a418780010c9231a427084d107b20c6c02986b91f0e3e5c2768fda8007000c53d8029000a00040168a650aae29da001c003001b003c12f8243036e029c056800b08ca00341a588cb0b521044182836100e5003e034800a8007000c000802d153a274453983c922da2a2c0c78a968007000c50185ed006601542248001005a002c1fe8039095a11440078034807303ec1a88186800717b400140338bda00cc01c80028067000401680330432280c01a852908b500e6000802d0066086450180350792025c31a8f911382299c34280e300860e3c53540358bda29b451980870dca) (ReplayFast.packedGroup 3 0x1c12f800900920174054802f0016094c097400b85b60ddc0134009800a097c00482530016008c097400b800602d41bf4007800a05c40bb8007028600241b6837e800b00ac09e8051007200b4002800702860024889837e800f0dac78e8008800b0c3c1898003035609dc00d82650c21000e00180410511000e0a18003054e1082001c0430a86159c318818108e2154400583f5080200340028007000604c403d818100a2150c00f8551009601341bf80091b4a366c1f28a25005a11dc0c58bb301dd00362a1856708e2007c22a83ab00960034026837f00120ef418980b102ee09ba006c5a30b56003c01d84dd0186)) (q (ReplayFast.packedGroup 2 0x10400280010012001c0018334801300140038009001600ac27b84208017001401380b10152006411482e6801300140138013003a0b9c01785dc800f001402480070012017405482e70032097c01780d3025d0026012804905ce03c4097802700aa097a003c049006200140228033012600d40234005800a) (ReplayFast.packedGroup 0 0x290002018c07a4001800a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25934 : (runProg 6 (evenMask 217) (s25934,get4 s25934 0) p25934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1.H2 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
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
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3955 := (m.poolC true [44] [16, 32] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4605 := (m.poolC true [37, 47] [16] 0 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4607 := (m.poolC true [37, 47] [32] 0 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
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
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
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
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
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
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [30, 46] 1 0 (by decide))
  have Z5886 := (m.poolC false [17] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5906 := (m.poolC false [27] [30, 46] 0 1 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6173 := (m.poolC false [17, 20] [30] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6185 := (m.poolC false [17, 27] [30] 0 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [18, 27] [30] 0 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [27, 40] [30] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [30] 0 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 53] [30] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [20, 27, 40] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  intro h28 h36 h38 h40 h70 h84 h86 h88 h94 h96 h100 h104 h106 h108 h118
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u108 (R u106 (R u100 Z2270 100) 106) 108)
  have u112 := (R u108 (R u106 (R u100 Z2279 100) 106) 108)
  have u124 := (R u108 (R u106 (R u100 Z2282 100) 106) 108)
  have u76 := (R u108 (R u106 (R u100 Z2283 100) 106) 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s25934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4168 u107 107),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z961,(R Z5143 u96 96),Z961,Z961⟩,⟨(R u108 (R u106 Z2174 106) 108),Z6130,(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u94 Z3213 94),Z7169,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩,⟨⟨(R Z165 u36 36),Z4512,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨Z1282,(R (R Z5284 u38 38) u84 84),Z1282,Z1282⟩,⟨(R Z2477 u44 44),Z6291,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3455,Z7306,Z3455,Z3455⟩⟩,⟨⟨(R u65 Z447 65),(R Z4764 u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1499,(R Z5534 u96 96),Z1499,Z1499⟩,⟨(R Z2672 u36 36),Z6579,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3649,(R Z7686 u28 28),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4950 u76 76) u86 86) u124 124),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1871,(R Z5827 u107 107),Z1871,Z1871⟩,⟨(R u113 Z2947 113),(R Z6777 u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3858⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z4238 u84 84) u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1031,(R Z5185 u124 124),Z1031,Z1031⟩,⟨Z2300,Z6172,Z2300,Z2300⟩,⟨(R u127 Z3253 127),Z7192,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4598 u38 38) u107 107),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u94 Z1319 94),(R Z5311 u84 84),(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨(R u113 Z2533 113),(R Z6402 u28 28),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3508,Z7392,Z3508,Z3508⟩⟩,⟨⟨(R u106 Z505 106),(R Z4824 u124 124),(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5581 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R Z2750 u118 118),Z6627,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3703⟩,⟨⟨(R u79 Z751 79),(R (R Z5028 u38 38) u76 76),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1922,(R (R Z5869 u112 112) u124 124),Z1922,Z1922⟩,⟨(R u106 Z2997 106),(R Z6825 u28 28),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3885⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4310 u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R Z1102 u6 6) u24 24) u30 30),(R Z5219 u84 84),(R (R (R Z1102 u6 6) u24 24) u30 30),(R (R (R Z1102 u6 6) u24 24) u30 30)⟩,⟨Z2343,Z6211,Z2343,Z2343⟩,⟨(R u63 Z3272 63),(R Z7232 u28 28),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4637,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1366 u28 28),(R (R (R Z5367 u86 86) u96 96) u107 107),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2549 49),(R Z6460 u28 28),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3557,Z7445,Z3557,Z3557⟩⟩,⟨⟨(R u15 Z620 15),(R Z4881 u124 124),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),(R Z5731 u96 96),(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2837 127),(R Z6704 u118 118),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3747⟩,⟨⟨Z811,(R (R Z5062 u84 84) u96 96),Z811,Z811⟩,⟨(R Z2025 u104 104),Z5968,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R (R Z3068 u107 107) u124 124),(R Z6883 u118 118),(R (R Z3068 u107 107) u124 124),(R (R Z3068 u107 107) u124 124)⟩,(R Z4042 u124 124)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4406 u112 112),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z5254 u84 84) u112 112),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2381 106),Z6244,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3353,Z7269,Z3353,Z3353⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R (R Z4714 u112 112) u124 124),(R (R Z374 u6 6) u24 24),(R (R Z374 u6 6) u24 24)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5405 u86 86) u107 107),(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R u49 Z2610 49),Z6540,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3615,(R Z7603 u118 118),Z3615,Z3615⟩⟩,⟨⟨Z684,(R (R Z4917 u76 76) u112 112),Z684,Z684⟩,⟨(R Z1788 u36 36),(R (R (R Z5803 u38 38) u107 107) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R Z2881 u24 24),Z6754,(R Z2881 u24 24),(R Z2881 u24 24)⟩,Z3794⟩,⟨⟨Z889,(R (R Z5084 u86 86) u112 112),Z889,Z889⟩,⟨Z2096,(R Z6022 u118 118),Z2096,Z2096⟩,⟨(R u127 Z3154 127),Z7074,(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R (R Z4106 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4176 u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),(R Z5157 u38 38),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u108 (R u106 Z2178 106) 108),Z6140,(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨(R u63 Z3232 63),Z7175,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4524 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1287,(R (R Z5290 u84 84) u124 124),Z1287,Z1287⟩,⟨(R u49 Z2516 49),Z6310,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3462,(R Z7333 u28 28),Z3462,Z3462⟩⟩,⟨⟨Z459,(R (R Z4773 u84 84) u96 96),Z459,Z459⟩,⟨(R u94 Z1545 94),(R (R Z5553 u38 38) u107 107),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R (R Z2695 u84 84) u124 124),Z6592,(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3665,Z7740,Z3665,Z3665⟩⟩,⟨⟨(R u15 Z731 15),(R Z4976 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1894 u38 38),(R Z5837 u124 124),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2956 113),Z6784,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3863⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4262 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1049,(R (R Z5194 u84 84) u86 86),Z1049,Z1049⟩,⟨Z2304,Z6184,Z2304,Z2304⟩,⟨(R u127 Z3258 127),(R Z7200 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u70 Z282 70),(R (R Z4606 u38 38) u112 112),(R u70 Z282 70),(R u70 Z282 70)⟩,⟨(R u94 Z1325 94),(R (R Z5329 u86 86) u96 96),(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨(R u113 Z2537 113),Z6412,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3515,Z7415,Z3515,Z3515⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4855 u96 96) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1629 u28 28) u30 30),(R (R Z5621 u38 38) u112 112),(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨Z2768,Z6663,Z2768,Z2768⟩,Z3719⟩,⟨⟨(R u15 Z759 15),(R Z5035 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u70 Z1968 70),Z5886,(R u70 Z1968 70),(R u70 Z1968 70)⟩,⟨(R u106 Z3010 106),Z6840,(R u106 Z3010 106),(R u106 Z3010 106)⟩,(R Z3931 u96 96)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4338,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R Z1153 u24 24),(R (R Z5229 u84 84) u107 107),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2348,Z6220,Z2348,Z2348⟩,⟨(R (R (R Z3316 u96 96) u112 112) u124 124),(R Z7237 u28 28),(R (R (R Z3316 u96 96) u112 112) u124 124),(R (R (R Z3316 u96 96) u112 112) u124 124)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4676 u107 107),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1376,(R (R Z5382 u38 38) u86 86),Z1376,Z1376⟩,⟨(R u113 Z2570 113),(R Z6470 u28 28),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3566,(R Z7459 u118 118),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z645 79),(R Z4896 u124 124),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R (R Z1737 u38 38) u42 42),(R Z5746 u96 96),(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R u127 Z2847 127),(R Z6710 u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3759⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5068 u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u40 Z2038 40),(R Z5982 u28 28),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R (R Z3095 u28 28) u44 44),(R Z7041 u28 28),(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4422,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R (R Z5262 u84 84) u96 96) u107 107),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2393 106),Z6254,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3397,(R Z7281 u118 118),Z3397,Z3397⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),Z4728,(R u88 (R u70 Z393 70) 88),(R u88 (R u70 Z393 70) 88)⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R Z5412 u86 86) u112 112),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2632 113),Z6555,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3619,(R Z7643 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R (R Z695 u6 6) u30 30),(R (R (R Z4928 u38 38) u76 76) u84 84),(R (R Z695 u6 6) u30 30),(R (R Z695 u6 6) u30 30)⟩,⟨(R Z1817 u107 107),(R (R Z5807 u38 38) u112 112),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2912,Z6760,Z2912,Z2912⟩,Z3811⟩,⟨⟨(R Z914 u84 84),Z5090,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R Z2108 u42 42),Z6027,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3165 127),Z7097,(R u127 Z3165 127),(R u127 Z3165 127)⟩,(R Z4120 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4186,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z980,(R Z5162 u38 38),Z980,Z980⟩,⟨(R u106 Z2187 106),Z6160,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u63 Z3241 63),Z7180,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4538 u96 96) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1298,(R (R Z5303 u84 84) u112 112),Z1298,Z1298⟩,⟨(R u113 Z2525 113),Z6318,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3467,(R Z7340 u28 28),Z3467,Z3467⟩⟩,⟨⟨Z480,(R Z4783 u84 84),Z480,Z480⟩,⟨(R u94 (R Z1551 u86 86) 94),(R (R Z5557 u38 38) u124 124),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u49 Z2707 49),Z6599,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3689,(R Z7792 u118 118),Z3689,Z3689⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5004 u76 76) u96 96),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1900,(R (R Z5857 u107 107) u112 112),Z1900,Z1900⟩,⟨Z2966,(R Z6791 u118 118),Z2966,Z2966⟩,Z3874⟩⟩,⟨⟨⟨Z35,(R (R Z4278 u38 38) u86 86),Z35,Z35⟩,⟨(R Z1071 u86 86),(R (R (R Z5202 u84 84) u86 86) u107 107),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2318,Z6193,Z2318,Z2318⟩,⟨Z3264,Z7218,Z3264,Z3264⟩⟩,⟨⟨(R u70 Z291 70),(R (R Z4614 u38 38) u124 124),(R u70 Z291 70),(R u70 Z291 70)⟩,⟨Z1329,(R Z5335 u86 86),Z1329,Z1329⟩,⟨Z2541,Z6436,Z2541,Z2541⟩,⟨Z3527,(R Z7425 u28 28),Z3527,Z3527⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4870 u38 38) u107 107),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5717 u38 38) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2778 u38 38),Z6671,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3735⟩,⟨⟨(R u15 Z763 15),(R (R Z5049 u76 76) u124 124),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u40 Z1980 40),Z5915,(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z3019 63),Z6850,(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4358,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u88 Z1159 88),(R (R Z5233 u84 84) u124 124),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2364,(R Z6227 u118 118),Z2364,Z2364⟩,⟨Z3322,Z7253,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z341 79),(R Z4694 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1383,(R (R Z5387 u38 38) u86 86),Z1383,Z1383⟩,⟨(R Z2593 u118 118),(R Z6484 u28 28),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3589,(R Z7486 u118 118),Z3589,Z3589⟩⟩,⟨⟨(R u79 Z656 79),(R Z4903 u124 124),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z1755 106),(R (R Z5750 u96 96) u124 124),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2859,(R Z6736 u28 28),Z2859,Z2859⟩,Z3764⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5072 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z5992,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨(R u63 Z3125 63),Z7047,(R u63 Z3125 63),(R u63 Z3125 63)⟩,(R (R Z4078 u76 76) u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4466,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1259,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1259,Z1259⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6264,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3420,(R Z7290 u118 118),Z3420,Z3420⟩⟩,⟨⟨(R u1 Z420 1),(R (R Z4747 u76 76) u112 112),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1471 u30 30),(R Z5422 u38 38),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2645,Z6560,Z2645,Z2645⟩,⟨Z3635,(R (R Z7650 u28 28) u118 118),Z3635,Z3635⟩⟩,⟨⟨(R u94 (R u70 Z705 70) 94),(R (R Z4934 u76 76) u84 84),(R u94 (R u70 Z705 70) 94),(R u94 (R u70 Z705 70) 94)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5811 u38 38) u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨(R u49 Z2921 49),Z6764,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3823⟩,⟨⟨Z923,Z5110,Z923,Z923⟩,⟨(R u108 (R u106 Z2163 106) 108),Z6104,(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨Z3183,(R Z7110 u28 28),Z3183,Z3183⟩,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4210 u84 84) u96 96),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1023,(R Z5178 u107 107),Z1023,Z1023⟩,⟨(R Z2211 u44 44),Z6166,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3249 127),(R Z7186 u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),(R (R Z4548 u96 96) u124 124),(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u94 Z1315 94),(R (R Z5307 u84 84) u112 112),(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨(R u113 Z2529 113),Z6340,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3493,Z7354,Z3493,Z3493⟩⟩,⟨⟨(R Z484 u42 42),(R Z4817 u38 38),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5564 u124 124),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2739 113),Z6616,(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3694⟩,⟨⟨(R u79 Z747 79),(R (R Z5024 u38 38) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1911,(R (R Z5864 u112 112) u124 124),Z1911,Z1911⟩,⟨(R Z2986 u42 42),Z6817,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4294 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1083,(R (R Z5207 u84 84) u86 86),Z1083,Z1083⟩,⟨Z2331,Z6200,Z2331,Z2331⟩,⟨(R u63 Z3268 63),Z7226,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R (R u70 Z298 70) u86 86),(R Z4626 u107 107),(R (R u70 Z298 70) u86 86),(R (R u70 Z298 70) u86 86)⟩,⟨Z1338,(R Z5344 u86 86),Z1338,Z1338⟩,⟨(R u49 Z2545 49),Z6446,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3538,(R Z7431 u28 28),Z3538,Z3538⟩⟩,⟨⟨Z576,(R (R Z4874 u38 38) u124 124),Z576,Z576⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5722 u38 38) u96 96),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2820 63),(R Z6695 u118 118),(R u63 Z2820 63),(R u63 Z2820 63)⟩,Z3742⟩,⟨⟨(R u15 Z767 15),(R (R Z5053 u76 76) u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1990,Z5958,Z1990,Z1990⟩,⟨(R u63 Z3035 63),(R Z6861 u118 118),(R u63 Z3035 63),(R u63 Z3035 63)⟩,(R Z4026 u107 107)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4388 u38 38),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1171,(R (R Z5241 u84 84) u107 107),Z1171,Z1171⟩,⟨(R (R Z2373 u38 38) u42 42),Z6232,(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,⟨Z3326,Z7257,Z3326,Z3326⟩⟩,⟨⟨Z349,Z4706,Z349,Z349⟩,⟨Z1390,(R (R Z5393 u86 86) u112 112),Z1390,Z1390⟩,⟨(R u49 Z2597 49),Z6535,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3595,(R (R Z7576 u28 28) u118 118),Z3595,Z3595⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4912 u38 38) u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1783,(R Z5793 u38 38),Z1783,Z1783⟩,⟨Z2870,Z6748,Z2870,Z2870⟩,Z3771⟩,⟨⟨Z877,(R (R Z5079 u38 38) u86 86),Z877,Z877⟩,⟨(R u40 (R Z2055 u36 36) 40),Z6006,(R u40 (R Z2055 u36 36) 40),(R u40 (R Z2055 u36 36) 40)⟩,⟨(R u63 Z3140 63),(R Z7056 u28 28),(R u63 Z3140 63),(R u63 Z3140 63)⟩,(R (R Z4098 u76 76) u107 107)⟩⟩,⟨⟨⟨Z155,(R Z4490 u107 107),Z155,Z155⟩,⟨Z1264,(R (R Z5280 u38 38) u84 84),Z1264,Z1264⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6284,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3437,Z7297,Z3437,Z3437⟩⟩,⟨⟨(R u65 Z437 65),(R Z4757 u96 96),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1481 94),(R Z5478 u38 38),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨Z2665,Z6566,Z2665,Z2665⟩,⟨Z3642,(R (R Z7665 u28 28) u118 118),Z3642,Z3642⟩⟩,⟨⟨(R u70 Z712 70),(R (R Z4944 u76 76) u86 86),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u108 (R u100 Z1859 100) 108),(R Z5815 u38 38),(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R u49 Z2932 49),Z6771,(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3842⟩,⟨⟨Z940,(R Z5129 u38 38),Z940,Z940⟩,⟨(R u106 Z2167 106),Z6112,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R Z3199 u30 30),(R Z7117 u28 28),(R Z3199 u30 30),(R Z3199 u30 30)⟩,(R Z4146 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4170,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R (R Z5144 u96 96) u112 112),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u108 (R u106 Z2175 106) 108),Z6131,(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u94 Z3216 94),Z7171,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩,⟨⟨(R Z167 u36 36),(R (R Z4518 u38 38) u96 96),(R Z167 u36 36),(R Z167 u36 36)⟩,⟨Z1283,(R Z5287 u84 84),Z1283,Z1283⟩,⟨(R u49 Z2509 49),Z6292,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3456,(R Z7320 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u65 Z449 65),Z4767,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u94 Z1532 94),(R (R Z5538 u96 96) u112 112),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R Z2673 u36 36),Z6580,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3651,(R (R Z7687 u28 28) u118 118),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z4970 u38 38) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1886,(R Z5828 u112 112),Z1886,Z1886⟩,⟨(R u113 Z2952 113),Z6780,(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3860⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z4242 u84 84),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1045,(R (R Z5188 u112 112) u124 124),Z1045,Z1045⟩,⟨Z2301,Z6173,Z2301,Z2301⟩,⟨(R u127 Z3254 127),Z7193,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4600 u38 38) u107 107),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u94 Z1320 94),(R (R Z5312 u84 84) u124 124),(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨(R u113 Z2534 113),(R Z6404 u28 28),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3510,(R Z7395 u118 118),Z3510,Z3510⟩⟩,⟨⟨(R Z506 u76 76),(R Z4829 u38 38),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5582 u112 112) u124 124),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2755,Z6628,Z2755,Z2755⟩,Z3704⟩,⟨⟨(R u79 Z753 79),(R (R Z5030 u76 76) u107 107),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1923,(R Z5870 u112 112),Z1923,Z1923⟩,⟨(R u106 Z3001 106),(R Z6826 u28 28),(R u106 Z3001 106),(R u106 Z3001 106)⟩,Z3886⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4326 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1129,(R Z5222 u84 84),Z1129,Z1129⟩,⟨Z2344,Z6212,Z2344,Z2344⟩,⟨(R u63 Z3273 63),(R Z7234 u28 28),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4638,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨Z1369,(R (R (R Z5369 u86 86) u96 96) u112 112),Z1369,Z1369⟩,⟨(R u49 Z2550 49),(R Z6461 u28 28),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3559,Z7450,Z3559,Z3559⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4890 u107 107) u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z5739 u96 96) u107 107) u112 112),(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R u127 Z2840 127),Z6706,(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3749⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R (R Z5064 u38 38) u84 84),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2027 u104 104),Z5970,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z3082,Z7037,Z3082,Z3082⟩,Z4048⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4408 u112 112),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z5255 u84 84),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2382,(R Z6245 u28 28),Z2382,Z2382⟩,⟨Z3355,(R Z7270 u118 118),Z3355,Z3355⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R (R Z4716 u112 112) u124 124),(R u88 (R u70 Z382 70) 88),(R u88 (R u70 Z382 70) 88)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z5408 u86 86) u112 112),(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨(R u113 Z2621 113),Z6546,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3616,Z7604,Z3616,Z3616⟩⟩,⟨⟨(R (R Z692 u6 6) u30 30),(R Z4920 u76 76),(R (R Z692 u6 6) u30 30),(R (R Z692 u6 6) u30 30)⟩,⟨(R Z1789 u36 36),(R (R Z5804 u38 38) u107 107),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u88 Z2892 88),Z6755,(R u88 Z2892 88),(R u88 Z2892 88)⟩,Z3799⟩,⟨⟨(R (R Z911 u84 84) u86 86),(R Z5085 u86 86),(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R Z2104 u42 42),(R Z6023 u118 118),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3162 127),Z7079,(R u127 Z3162 127),(R u127 Z3162 127)⟩,(R (R Z4108 u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4178,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z969,(R (R Z5159 u38 38) u107 107),Z969,Z969⟩,⟨(R u106 Z2179 106),Z6148,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u63 Z3233 63),(R Z7176 u28 28),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u1 Z207 1),(R (R Z4532 u96 96) u107 107),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1288,(R Z5291 u84 84),Z1288,Z1288⟩,⟨(R u49 Z2517 49),Z6311,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3463,(R Z7334 u28 28),Z3463,Z3463⟩⟩,⟨⟨Z460,(R (R Z4775 u38 38) u84 84),Z460,Z460⟩,⟨(R (R u94 (R Z1547 u86 86) 94) u96 96),(R Z5554 u38 38),(R (R u94 (R Z1547 u86 86) 94) u96 96),(R (R u94 (R Z1547 u86 86) 94) u96 96)⟩,⟨Z2700,(R Z6593 u118 118),Z2700,Z2700⟩,⟨Z3666,(R Z7766 u118 118),Z3666,Z3666⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z4977 u76 76) u124 124),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),(R (R Z5853 u107 107) u112 112),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2958 113),Z6785,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4266 u86 86),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1063,(R (R (R Z5197 u84 84) u86 86) u96 96),Z1063,Z1063⟩,⟨Z2313,(R Z6185 u28 28),Z2313,Z2313⟩,⟨(R u127 Z3260 127),Z7201,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u70 Z284 70),(R (R Z4607 u38 38) u112 112),(R u70 Z284 70),(R u70 Z284 70)⟩,⟨(R u94 Z1326 94),(R (R Z5331 u38 38) u86 86),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨(R u113 Z2538 113),Z6416,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3517,Z7420,Z3517,Z3517⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4857 u96 96) u124 124),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1630 u24 24) u30 30),(R Z5622 u38 38),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨Z2771,Z6664,Z2771,Z2771⟩,Z3722⟩,⟨⟨(R u15 Z760 15),(R (R (R Z5043 u76 76) u107 107) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5890,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u106 Z3011 106),Z6844,(R u106 Z3011 106),(R u106 Z3011 106)⟩,(R Z3938 u38 38)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4350,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1154 u24 24),(R Z5230 u84 84),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2351,Z6223,Z2351,Z2351⟩,⟨Z3317,Z7248,Z3317,Z3317⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4678 u107 107) u112 112),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1377,(R (R (R Z5384 u38 38) u86 86) u107 107),Z1377,Z1377⟩,⟨(R u113 Z2571 113),(R Z6472 u28 28),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3572,Z7465,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z646 79),Z4897,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u106 (R u100 Z1749 100) 106),(R (R Z5747 u96 96) u112 112),(R u106 (R u100 Z1749 100) 106),(R u106 (R u100 Z1749 100) 106)⟩,⟨(R u127 Z2849 127),(R Z6711 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3760⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R (R Z5069 u84 84) u112 112),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u40 Z2039 40),(R Z5984 u28 28),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨(R (R Z3096 u28 28) u44 44),Z7043,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩,(R (R Z4060 u76 76) u86 86)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4426 u96 96),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1235,(R (R Z5263 u84 84) u96 96),Z1235,Z1235⟩,⟨Z2394,Z6255,Z2394,Z2394⟩,⟨Z3412,Z7282,Z3412,Z3412⟩⟩,⟨⟨Z406,(R Z4732 u124 124),Z406,Z406⟩,⟨Z1447,(R (R (R Z5413 u86 86) u112 112) u124 124),Z1447,Z1447⟩,⟨(R u113 Z2633 113),Z6556,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3620,(R Z7646 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R (R Z696 u6 6) u30 30),(R (R Z4929 u76 76) u84 84),(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨(R u108 (R u100 Z1846 100) 108),(R Z5808 u38 38),(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨(R u49 Z2914 49),Z6761,(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3813⟩,⟨⟨(R Z915 u86 86),(R Z5093 u38 38),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨(R u106 Z2115 106),Z6028,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3166 127),Z7106,(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R Z4126 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4188,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z986,(R (R Z5163 u38 38) u124 124),Z986,Z986⟩,⟨Z2203,(R Z6162 u118 118),Z2203,Z2203⟩,⟨(R u63 Z3244 63),Z7182,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),(R (R Z4540 u96 96) u112 112),(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1308,(R Z5304 u84 84),Z1308,Z1308⟩,⟨(R u113 Z2526 113),Z6320,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3488,(R (R Z7341 u28 28) u118 118),Z3488,Z3488⟩⟩,⟨⟨(R Z481 u42 42),(R Z4785 u86 86),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R (R u94 (R Z1552 u86 86) 94) u96 96),(R Z5560 u107 107),(R (R u94 (R Z1552 u86 86) 94) u96 96),(R (R u94 (R Z1552 u86 86) 94) u96 96)⟩,⟨(R u49 Z2712 49),Z6600,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3690,(R Z7794 u118 118),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z741 15),(R (R (R Z5008 u76 76) u96 96) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1901,(R (R (R Z5858 u107 107) u112 112) u124 124),Z1901,Z1901⟩,⟨Z2976,Z6792,Z2976,Z2976⟩,Z3875⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4282 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1072 u86 86),(R (R (R Z5204 u84 84) u86 86) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2319,Z6194,Z2319,Z2319⟩,⟨(R u63 Z3265 63),Z7219,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R (R u70 Z294 70) u86 86),(R (R Z4616 u38 38) u124 124),(R (R u70 Z294 70) u86 86),(R (R u70 Z294 70) u86 86)⟩,⟨(R u94 Z1331 94),(R (R Z5336 u86 86) u112 112),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u49 Z2542 49),Z6440,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3528,(R Z7426 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R u79 Z555 79),(R Z4871 u38 38),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5719 u38 38) u96 96) u107 107),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2806,Z6672,Z2806,Z2806⟩,Z3737⟩,⟨⟨(R u15 Z764 15),(R Z5050 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u40 Z1981 40),Z5918,(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z3023 63),(R Z6854 u118 118),(R u63 Z3023 63),(R u63 Z3023 63)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4366,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u88 Z1161 88),(R Z5235 u84 84),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6228 u118 118),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3323,Z7254,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z343 79),(R Z4696 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1387,(R (R (R Z5388 u38 38) u86 86) u124 124),Z1387,Z1387⟩,⟨Z2594,(R (R Z6488 u28 28) u118 118),Z2594,Z2594⟩,⟨Z3591,Z7487,Z3591,Z3591⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4905 u76 76) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z1756 106),(R (R Z5790 u38 38) u107 107),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨Z2860,Z6744,Z2860,Z2860⟩,Z3765⟩,⟨⟨Z864,(R Z5073 u86 86),Z864,Z864⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z5995,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨(R u63 Z3126 63),(R Z7051 u118 118),(R u63 Z3126 63),(R u63 Z3126 63)⟩,(R (R Z4086 u38 38) u76 76)⟩⟩,⟨⟨⟨Z139,(R Z4470 u96 96),Z139,Z139⟩,⟨Z1260,(R (R Z5267 u84 84) u96 96),Z1260,Z1260⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6270,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3432,(R Z7292 u118 118),Z3432,Z3432⟩⟩,⟨⟨(R u1 Z421 1),(R Z4750 u76 76),(R u1 Z421 1),(R u1 Z421 1)⟩,⟨(R u94 Z1478 94),(R Z5445 u38 38),(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨Z2647,(R Z6562 u118 118),Z2647,Z2647⟩,⟨Z3637,(R Z7657 u28 28),Z3637,Z3637⟩⟩,⟨⟨(R u70 Z706 70),(R (R Z4938 u76 76) u86 86),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R (R (R Z5812 u38 38) u112 112) u124 124),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨(R u49 Z2926 49),(R Z6767 u28 28),(R u49 Z2926 49),(R u49 Z2926 49)⟩,Z3827⟩,⟨⟨Z924,(R Z5111 u112 112),Z924,Z924⟩,⟨(R u108 (R u106 Z2164 106) 108),Z6106,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3188,(R Z7114 u28 28),Z3188,Z3188⟩,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4218 u38 38) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1025,(R (R Z5179 u107 107) u112 112),Z1025,Z1025⟩,⟨(R Z2212 u44 44),Z6167,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3250 127),Z7187,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4550 u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1316,(R (R (R Z5308 u84 84) u112 112) u124 124),Z1316,Z1316⟩,⟨(R u113 Z2530 113),(R Z6344 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3495,(R Z7360 u118 118),Z3495,Z3495⟩⟩,⟨⟨(R Z485 u42 42),Z4818,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5575 u107 107) u124 124),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2743 113),Z6619,(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3696⟩,⟨⟨(R u79 Z748 79),(R (R (R Z5025 u38 38) u76 76) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1918,(R Z5865 u112 112),Z1918,Z1918⟩,⟨(R Z2989 u42 42),(R Z6819 u28 28),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4298 u86 86) u112 112),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1097 u6 6) u24 24) u30 30),(R Z5209 u84 84),(R (R (R Z1097 u6 6) u24 24) u30 30),(R (R (R Z1097 u6 6) u24 24) u30 30)⟩,⟨Z2339,Z6203,Z2339,Z2339⟩,⟨(R u63 Z3269 63),(R Z7228 u28 28),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R (R u70 Z299 70) u86 86),Z4630,(R (R u70 Z299 70) u86 86),(R (R u70 Z299 70) u86 86)⟩,⟨Z1341,(R (R Z5346 u86 86) u107 107),Z1341,Z1341⟩,⟨(R u49 Z2546 49),Z6448,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3540,(R (R Z7432 u28 28) u118 118),Z3540,Z3540⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4875 u38 38),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R (R Z5723 u38 38) u96 96) u124 124),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2826 63),(R Z6696 u118 118),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3743⟩,⟨⟨(R u15 Z768 15),(R (R Z5056 u76 76) u124 124),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1993,Z5960,Z1993,Z1993⟩,⟨(R u63 Z3037 63),(R Z6872 u118 118),(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4390,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1181,(R Z5242 u84 84),Z1181,Z1181⟩,⟨(R (R Z2374 u38 38) u42 42),Z6234,(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3327,Z7262,Z3327,Z3327⟩⟩,⟨⟨Z353,Z4708,Z353,Z353⟩,⟨Z1392,(R (R Z5395 u86 86) u124 124),Z1392,Z1392⟩,⟨(R u49 Z2598 49),Z6536,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3596,(R Z7577 u28 28),Z3596,Z3596⟩⟩,⟨⟨Z669,(R Z4913 u76 76),Z669,Z669⟩,⟨Z1785,(R (R Z5794 u38 38) u124 124),Z1785,Z1785⟩,⟨(R u40 Z2871 40),Z6749,(R u40 Z2871 40),(R u40 Z2871 40)⟩,Z3773⟩,⟨⟨Z886,(R Z5080 u86 86),Z886,Z886⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),Z6016,(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨(R u127 Z3151 127),(R Z7066 u118 118),(R u127 Z3151 127),(R u127 Z3151 127)⟩,(R (R Z4100 u76 76) u107 107)⟩⟩,⟨⟨⟨Z158,(R Z4498 u112 112),Z158,Z158⟩,⟨Z1265,(R (R (R Z5281 u38 38) u84 84) u112 112),Z1265,Z1265⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6286 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3439,Z7298,Z3439,Z3439⟩⟩,⟨⟨(R u65 Z440 65),(R Z4759 u38 38),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u94 Z1482 94),(R Z5515 u107 107),(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R Z2668 u36 36),Z6567,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3644,(R (R Z7676 u28 28) u118 118),Z3644,Z3644⟩⟩,⟨⟨(R u94 (R u70 Z714 70) 94),(R (R Z4947 u76 76) u86 86),(R u94 (R u70 Z714 70) 94),(R u94 (R u70 Z714 70) 94)⟩,⟨(R u100 Z1860 100),(R (R Z5816 u38 38) u124 124),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u113 Z2940 113),Z6773,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3847⟩,⟨⟨Z941,(R (R Z5139 u38 38) u96 96),Z941,Z941⟩,⟨(R u106 Z2168 106),Z6120,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R Z3200 u30 30),Z7136,(R Z3200 u30 30),(R Z3200 u30 30)⟩,(R Z4148 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4172,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z965 u84 84),(R Z5145 u96 96),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u108 (R u106 Z2176 106) 108),Z6132,(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u94 Z3219 94),(R Z7172 u118 118),(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z4520 u38 38) u96 96),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1285,(R (R Z5288 u84 84) u112 112),Z1285,Z1285⟩,⟨(R u49 Z2514 49),Z6300,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3458,(R Z7330 u118 118),Z3458,Z3458⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4768 u84 84) u86 86),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u94 Z1533 94),(R (R Z5540 u96 96) u124 124),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u100 Z2679 100),Z6587,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3661,Z7733,Z3661,Z3661⟩⟩,⟨⟨(R u15 Z728 15),(R Z4974 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1892 u38 38),Z5829,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2953 113),(R Z6781 u28 28),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3861⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z4246 u84 84) u124 124),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1046,(R Z5189 u112 112),Z1046,Z1046⟩,⟨Z2302,Z6176,Z2302,Z2302⟩,⟨(R u127 Z3255 127),Z7194,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u70 Z275 70),(R Z4604 u38 38),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u94 Z1321 94),(R (R Z5318 u38 38) u86 86),(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨(R u113 Z2535 113),Z6410,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3512,(R Z7397 u118 118),Z3512,Z3512⟩⟩,⟨⟨Z512,(R (R Z4850 u38 38) u96 96),Z512,Z512⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),(R Z5584 u124 124),(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2762,Z6659,Z2762,Z2762⟩,Z3716⟩,⟨⟨(R u79 Z755 79),(R Z5031 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u70 Z1957 70),(R (R Z5871 u112 112) u124 124),(R u70 Z1957 70),(R u70 Z1957 70)⟩,⟨(R u106 Z3008 106),(R (R Z6827 u28 28) u118 118),(R u106 Z3008 106),(R u106 Z3008 106)⟩,Z3903⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R Z4328 u96 96),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1141,(R (R Z5224 u84 84) u96 96),Z1141,Z1141⟩,⟨Z2345,Z6218,Z2345,Z2345⟩,⟨(R u63 Z3274 63),(R Z7235 u28 28),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4642 u124 124),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1371,(R (R Z5370 u86 86) u96 96),Z1371,Z1371⟩,⟨(R u49 Z2551 49),(R Z6464 u28 28),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3560,Z7453,Z3560,Z3560⟩⟩,⟨⟨(R u15 Z622 15),(R Z4893 u107 107),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5743 u96 96) u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u127 Z2841 127),Z6707,(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3756⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5065 u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2028 u104 104),Z5972,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3092 u44 44),Z7038,(R Z3092 u44 44),(R Z3092 u44 44)⟩,(R Z4050 u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4414 u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R (R Z5259 u38 38) u84 84) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨(R u106 Z2391 106),(R Z6246 u28 28),(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3357,Z7271,Z3357,Z3357⟩⟩,⟨⟨(R u70 Z390 70),(R Z4718 u112 112),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R Z5410 u86 86) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2622 113),Z6547,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3617,Z7631,Z3617,Z3617⟩⟩,⟨⟨(R Z693 u6 6),(R (R (R Z4921 u76 76) u84 84) u86 86),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R u100 Z1797 100),(R (R (R Z5805 u38 38) u107 107) u124 124),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u88 Z2903 88),Z6756,(R u88 Z2903 88),(R u88 Z2903 88)⟩,Z3800⟩,⟨⟨(R (R Z912 u84 84) u86 86),(R (R Z5086 u86 86) u124 124),(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R Z2105 u42 42),(R Z6024 u118 118),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3163 127),Z7081,(R u127 Z3163 127),(R u127 Z3163 127)⟩,(R (R Z4116 u76 76) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4184 u124 124),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z973,(R Z5160 u38 38),Z973,Z973⟩,⟨(R u106 Z2180 106),Z6155,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u63 Z3235 63),Z7178,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4534 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1296,(R (R (R Z5299 u84 84) u107 107) u112 112),Z1296,Z1296⟩,⟨(R u49 Z2518 49),Z6312,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3464,(R Z7335 u28 28),Z3464,Z3464⟩⟩,⟨⟨Z471,(R (R Z4780 u84 84) u112 112),Z471,Z471⟩,⟨(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R Z5555 u38 38) u112 112),(R (R u94 (R Z1548 u86 86) 94) u96 96),(R (R u94 (R Z1548 u86 86) 94) u96 96)⟩,⟨(R u49 Z2701 49),(R Z6595 u118 118),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3668,(R Z7768 u118 118),Z3668,Z3668⟩⟩,⟨⟨(R u15 Z733 15),(R Z4978 u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1897,(R Z5854 u107 107),Z1897,Z1897⟩,⟨Z2961,Z6789,Z2961,Z2961⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4270 u86 86) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1064,(R (R (R Z5199 u38 38) u84 84) u86 86),Z1064,Z1064⟩,⟨Z2314,(R Z6186 u28 28),Z2314,Z2314⟩,⟨(R u127 Z3261 127),(R Z7215 u28 28),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u70 Z286 70),(R (R Z4608 u38 38) u112 112),(R u70 Z286 70),(R u70 Z286 70)⟩,⟨(R u94 Z1327 94),(R Z5332 u86 86),(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u113 Z2539 113),Z6420,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3524,Z7422,Z3524,Z3524⟩⟩,⟨⟨(R u15 Z530 15),(R Z4858 u96 96),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1659,(R (R Z5676 u38 38) u112 112),Z1659,Z1659⟩,⟨(R Z2774 u38 38),(R Z6667 u118 118),(R Z2774 u38 38),(R Z2774 u38 38)⟩,Z3724⟩,⟨⟨(R u15 Z761 15),(R (R Z5044 u76 76) u107 107),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1977,(R Z5906 u28 28),Z1977,Z1977⟩,⟨(R Z3013 u124 124),(R Z6846 u118 118),(R Z3013 u124 124),(R Z3013 u124 124)⟩,Z3955⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4354 u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u88 Z1156 88),(R (R Z5231 u84 84) u112 112),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2352,Z6224,Z2352,Z2352⟩,⟨Z3318,Z7249,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4680 u107 107) u112 112),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1381,(R (R Z5385 u38 38) u86 86),Z1381,Z1381⟩,⟨(R u113 Z2576 113),(R Z6480 u28 28),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3575,Z7467,Z3575,Z3575⟩⟩,⟨⟨(R u79 Z647 79),(R (R Z4899 u112 112) u124 124),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u106 (R u100 Z1752 100) 106),(R (R (R Z5748 u96 96) u112 112) u124 124),(R u106 (R u100 Z1752 100) 106),(R u106 (R u100 Z1752 100) 106)⟩,⟨(R u127 Z2850 127),(R Z6712 u118 118),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3762⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5070 u84 84),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u40 Z2040 40),Z5990,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R (R Z3097 u28 28) u44 44),Z7044,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩,(R Z4068 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4450,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1256,(R (R (R Z5264 u84 84) u96 96) u112 112),Z1256,Z1256⟩,⟨(R Z2398 u112 112),Z6256,(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨Z3417,Z7287,Z3417,Z3417⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4740 u76 76) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1464,(R (R Z5414 u86 86) u112 112),Z1464,Z1464⟩,⟨(R u113 Z2634 113),Z6558,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3632,(R Z7648 u28 28),Z3632,Z3632⟩⟩,⟨⟨(R (R Z697 u6 6) u30 30),(R (R Z4932 u76 76) u84 84),(R (R Z697 u6 6) u30 30),(R (R Z697 u6 6) u30 30)⟩,⟨(R u100 Z1847 100),(R (R Z5809 u38 38) u124 124),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u49 Z2917 49),(R Z6762 u118 118),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3816⟩,⟨⟨Z917,(R Z5106 u38 38),Z917,Z917⟩,⟨(R u106 Z2116 106),Z6102,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3177,(R Z7108 u28 28),Z3177,Z3177⟩,Z4130⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4190 u84 84) u86 86),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z992 u24 24) u28 28),(R Z5164 u38 38),(R (R Z992 u24 24) u28 28),(R (R Z992 u24 24) u28 28)⟩,⟨Z2204,(R Z6163 u118 118),Z2204,Z2204⟩,⟨(R u63 Z3247 63),Z7184,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),(R Z4542 u96 96),(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R Z1311 u28 28) u30 30),(R (R Z5305 u84 84) u124 124),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R u113 Z2527 113),Z6336,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3489,(R Z7342 u28 28),Z3489,Z3489⟩⟩,⟨⟨(R Z482 u42 42),(R (R Z4790 u38 38) u86 86),(R Z482 u42 42),(R Z482 u42 42)⟩,⟨Z1553,(R Z5562 u112 112),Z1553,Z1553⟩,⟨(R u49 Z2719 49),Z6608,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3691,(R Z7815 u118 118),Z3691,Z3691⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z5021 u38 38) u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1905,(R (R Z5859 u107 107) u112 112),Z1905,Z1905⟩,⟨Z2978,(R Z6806 u28 28),Z2978,Z2978⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4290 u86 86) u107 107),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1074 u86 86),(R (R Z5205 u84 84) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2321,Z6195,Z2321,Z2321⟩,⟨(R u63 Z3266 63),Z7223,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R (R u70 Z296 70) u86 86),(R Z4618 u38 38),(R (R u70 Z296 70) u86 86),(R (R u70 Z296 70) u86 86)⟩,⟨(R u94 Z1332 94),(R Z5337 u86 86),(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨(R u49 Z2543 49),(R Z6442 u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3531,(R Z7428 u28 28),Z3531,Z3531⟩⟩,⟨⟨(R (R Z562 u76 76) u107 107),(R (R Z4872 u38 38) u112 112),(R (R Z562 u76 76) u107 107),(R (R Z562 u76 76) u107 107)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5720 u38 38) u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u63 Z2814 63),Z6691,(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3739⟩,⟨⟨(R u15 Z765 15),(R (R Z5051 u76 76) u112 112),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u40 Z1983 40),Z5922,(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z3024 63),Z6857,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4368,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u88 Z1162 88),(R (R Z5236 u84 84) u96 96),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2370 u38 38) u42 42),Z6230,(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,⟨Z3324,(R Z7255 u118 118),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z344 79),Z4698,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1388,(R (R Z5389 u38 38) u86 86),Z1388,Z1388⟩,⟨(R u49 Z2595 49),(R Z6490 u28 28),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3593,(R Z7568 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u79 Z658 79),(R Z4907 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R Z5791 u38 38),Z1765,Z1765⟩,⟨(R u40 Z2862 40),(R Z6746 u118 118),(R u40 Z2862 40),(R u40 Z2862 40)⟩,Z3767⟩,⟨⟨Z875,(R Z5074 u86 86),Z875,Z875⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),Z5996,(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨(R u63 Z3127 63),Z7052,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R (R Z4088 u38 38) u76 76)⟩⟩,⟨⟨⟨Z141,(R Z4472 u96 96),Z141,Z141⟩,⟨Z1261,(R (R Z5277 u38 38) u84 84),Z1261,Z1261⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6272,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3433,Z7294,Z3433,Z3433⟩⟩,⟨⟨(R u1 Z426 1),(R Z4751 u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u94 Z1479 94),(R Z5476 u38 38),(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨Z2656,(R Z6563 u118 118),Z2656,Z2656⟩,⟨Z3639,(R (R Z7658 u28 28) u118 118),Z3639,Z3639⟩⟩,⟨⟨(R u94 Z707 94),(R (R (R Z4941 u76 76) u86 86) u96 96),(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u100 Z1854 100),(R (R Z5813 u38 38) u112 112),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R u49 Z2929 49),Z6769,(R u49 Z2929 49),(R u49 Z2929 49)⟩,Z3830⟩,⟨⟨Z925,Z5112,Z925,Z925⟩,⟨(R u108 (R u106 Z2165 106) 108),Z6108,(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨Z3191,(R Z7115 u28 28),Z3191,Z3191⟩,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4222 u84 84),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1026,(R (R Z5181 u107 107) u124 124),Z1026,Z1026⟩,⟨(R Z2214 u44 44),Z6168,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3251 127),Z7189,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4552 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1317,(R (R Z5309 u84 84) u112 112),Z1317,Z1317⟩,⟨(R u113 Z2531 113),Z6346,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3496,Z7361,Z3496,Z3496⟩⟩,⟨⟨(R u106 Z495 106),(R Z4822 u112 112),(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5577 u112 112),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2744 113),Z6620,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3697⟩,⟨⟨(R u79 Z749 79),(R (R Z5026 u38 38) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1919,(R Z5866 u124 124),Z1919,Z1919⟩,⟨(R Z2990 u42 42),(R Z6820 u28 28),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3882⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4306 u86 86) u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1098 u24 24) u30 30),(R (R Z5213 u38 38) u84 84),(R (R Z1098 u24 24) u30 30),(R (R Z1098 u24 24) u30 30)⟩,⟨Z2341,Z6204,Z2341,Z2341⟩,⟨(R u63 Z3270 63),(R Z7229 u28 28),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z300,(R Z4634 u112 112),Z300,Z300⟩,⟨(R Z1363 u28 28),(R (R Z5348 u86 86) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u49 Z2547 49),(R Z6454 u28 28),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3543,(R Z7433 u28 28),Z3543,Z3543⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4877 u107 107),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5724 u38 38) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2829,Z6700,Z2829,Z2829⟩,Z3745⟩,⟨⟨(R u79 Z786 79),(R (R Z5057 u84 84) u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2016,Z5963,Z2016,Z2016⟩,⟨(R u127 Z3057 127),Z6878,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4402,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u88 Z1218 88),(R Z5244 u84 84),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2379 106),Z6236,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3351,(R Z7263 u118 118),Z3351,Z3351⟩⟩,⟨⟨(R u40 Z360 40),(R Z4710 u112 112),(R u40 Z360 40),(R u40 Z360 40)⟩,⟨Z1393,(R Z5396 u86 86),Z1393,Z1393⟩,⟨(R u49 Z2606 49),Z6537,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3613,Z7588,Z3613,Z3613⟩⟩,⟨⟨Z671,(R (R Z4915 u76 76) u107 107),Z671,Z671⟩,⟨(R Z1786 u36 36),(R Z5795 u38 38),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u40 Z2873 40),Z6751,(R u40 Z2873 40),(R u40 Z2873 40)⟩,Z3774⟩,⟨⟨Z887,(R (R Z5082 u86 86) u107 107),Z887,Z887⟩,⟨Z2083,Z6019,Z2083,Z2083⟩,⟨(R u127 Z3152 127),Z7067,(R u127 Z3152 127),(R u127 Z3152 127)⟩,(R Z4102 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z4500 u112 112),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1267,(R (R Z5282 u38 38) u84 84),Z1267,Z1267⟩,⟨(R u40 Z2468 40),(R Z6288 u118 118),(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨Z3452,Z7299,Z3452,Z3452⟩⟩,⟨⟨(R u65 Z441 65),(R Z4762 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u94 Z1483 94),(R Z5517 u112 112),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R Z2670 u36 36),Z6568,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3645,(R (R Z7683 u28 28) u118 118),Z3645,Z3645⟩⟩,⟨⟨(R u70 Z715 70),(R (R (R Z4948 u76 76) u86 86) u112 112),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5823 u107 107),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R u113 Z2943 113),Z6775,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3848⟩,⟨⟨Z943,(R Z5140 u96 96),Z943,Z943⟩,⟨(R u106 Z2169 106),(R Z6122 u28 28),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3201 u30 30),Z7144,(R Z3201 u30 30),(R Z3201 u30 30)⟩,Z4158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4174 u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z966 u84 84),(R Z5147 u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u108 (R u106 Z2177 106) 108),Z6136,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨(R Z3224 u118 118),Z7173,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z194,(R Z4522 u96 96),Z194,Z194⟩,⟨Z1286,(R Z5289 u84 84),Z1286,Z1286⟩,⟨(R u49 Z2515 49),(R Z6304 u28 28),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3460,Z7331,Z3460,Z3460⟩⟩,⟨⟨(R u65 Z452 65),(R Z4770 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u94 Z1536 94),(R Z5551 u38 38),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u100 Z2685 100),Z6588,(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3663,(R Z7739 u118 118),Z3663,Z3663⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4975 u76 76) u112 112),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1893 u38 38),(R Z5830 u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2955 113),Z6783,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3862⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4260 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1048,(R Z5192 u124 124),Z1048,Z1048⟩,⟨Z2303,Z6182,Z2303,Z2303⟩,⟨(R u127 Z3257 127),Z7199,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u70 Z277 70),(R (R Z4605 u38 38) u112 112),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1323,(R (R Z5323 u86 86) u112 112),Z1323,Z1323⟩,⟨(R u113 Z2536 113),Z6411,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3514,(R Z7411 u28 28),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z513 15),(R Z4854 u96 96),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),(R Z5586 u124 124),(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨Z2766,Z6660,Z2766,Z2766⟩,Z3718⟩,⟨⟨(R u79 Z757 79),(R (R Z5032 u76 76) u112 112),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u70 Z1959 70),Z5875,(R u70 Z1959 70),(R u70 Z1959 70)⟩,⟨Z3009,(R Z6828 u28 28),Z3009,Z3009⟩,Z3927⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z4334 u38 38),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1148,(R Z5227 u84 84),Z1148,Z1148⟩,⟨Z2347,Z6219,Z2347,Z2347⟩,⟨(R u127 Z3292 127),(R (R Z7236 u28 28) u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z320 15),Z4648,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1375,(R (R (R Z5371 u86 86) u96 96) u124 124),Z1375,Z1375⟩,⟨(R u113 Z2569 113),(R Z6469 u28 28),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3561,Z7458,Z3561,Z3561⟩⟩,⟨⟨(R u15 Z634 15),(R Z4894 u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5744 u96 96),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u127 Z2846 127),Z6708,(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3758⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5067 u84 84) u107 107),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2029,Z5980,Z2029,Z2029⟩,⟨(R (R Z3094 u28 28) u44 44),Z7040,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩,(R Z4052 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4416 u124 124),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z5260 u84 84) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨(R u106 Z2392 106),(R Z6248 u28 28),(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3359,Z7280,Z3359,Z3359⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4720 u112 112),(R u88 (R u70 Z391 70) 88),(R u88 (R u70 Z391 70) 88)⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R Z5411 u86 86),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨(R u113 Z2624 113),Z6548,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3618,(R Z7632 u118 118),Z3618,Z3618⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z4924 u76 76) u84 84),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨(R u100 Z1798 100),(R (R Z5806 u38 38) u107 107),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R (R Z2906 u104 104) u118 118),Z6758,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩,Z3810⟩,⟨⟨(R (R Z913 u84 84) u86 86),(R Z5087 u86 86),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R Z2107 u42 42),Z6026,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3164 127),(R Z7095 u28 28),(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4118 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4185,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z974,(R (R Z5161 u38 38) u112 112),Z974,Z974⟩,⟨(R u106 Z2182 106),Z6156,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u63 Z3237 63),Z7179,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u1 Z212 1),(R Z4536 u96 96),(R u1 Z212 1),(R u1 Z212 1)⟩,⟨Z1297,(R (R Z5302 u84 84) u107 107),Z1297,Z1297⟩,⟨(R u49 Z2524 49),Z6316,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3465,(R Z7339 u28 28),Z3465,Z3465⟩⟩,⟨⟨Z473,(R (R Z4782 u84 84) u124 124),Z473,Z473⟩,⟨(R (R u94 (R Z1550 u86 86) 94) u96 96),(R Z5556 u38 38),(R (R u94 (R Z1550 u86 86) 94) u96 96),(R (R u94 (R Z1550 u86 86) 94) u96 96)⟩,⟨(R u49 Z2706 49),(R Z6596 u118 118),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3670,(R Z7774 u118 118),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z736 15),(R (R (R Z5003 u38 38) u76 76) u96 96),(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1899,(R Z5856 u107 107),Z1899,Z1899⟩,⟨Z2965,Z6790,Z2965,Z2965⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4272 u86 86) u96 96),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z1070 u86 86),(R (R Z5200 u84 84) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2316,(R Z6188 u28 28),Z2316,Z2316⟩,⟨(R u127 Z3263 127),Z7217,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u70 Z288 70),(R Z4610 u38 38),(R u70 Z288 70),(R u70 Z288 70)⟩,⟨Z1328,(R (R Z5334 u86 86) u107 107),Z1328,Z1328⟩,⟨(R u113 Z2540 113),Z6428,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3525,(R Z7424 u28 28),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z531 15),(R Z4868 u38 38),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5702 u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2776 u38 38),(R Z6668 u118 118),(R Z2776 u38 38),(R Z2776 u38 38)⟩,Z3733⟩,⟨⟨(R u15 Z762 15),(R (R Z5047 u76 76) u112 112),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u40 Z1978 40),(R Z5907 u28 28),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨Z3018,Z6847,Z3018,Z3018⟩,(R Z3982 u84 84)⟩⟩,⟨⟨⟨Z88,(R Z4356 u112 112),Z88,Z88⟩,⟨(R u88 Z1158 88),(R Z5232 u84 84),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2358,(R Z6226 u118 118),Z2358,Z2358⟩,⟨Z3320,Z7251,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z340 79),(R Z4692 u107 107),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1382,(R (R (R Z5386 u38 38) u86 86) u112 112),Z1382,Z1382⟩,⟨(R u113 Z2577 113),(R Z6482 u28 28),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3578,Z7483,Z3578,Z3578⟩⟩,⟨⟨(R u79 Z648 79),(R Z4900 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 (R u100 Z1753 100) 106),(R (R Z5749 u96 96) u112 112),(R u106 (R u100 Z1753 100) 106),(R u106 (R u100 Z1753 100) 106)⟩,⟨(R u127 Z2852 127),Z6733,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3763⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5071 u84 84) u124 124),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z2050 40),Z5991,(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z3124,Z7045,Z3124,Z3124⟩,(R Z4074 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4454 u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1257,(R (R Z5265 u84 84) u96 96),Z1257,Z1257⟩,⟨Z2401,Z6260,Z2401,Z2401⟩,⟨Z3418,(R Z7288 u118 118),Z3418,Z3418⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4742 u38 38) u76 76),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1470 u30 30),(R (R Z5415 u86 86) u124 124),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2636 113),Z6559,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3633,(R Z7649 u28 28),Z3633,Z3633⟩⟩,⟨⟨(R u70 Z702 70),(R (R (R Z4933 u76 76) u84 84) u112 112),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R u100 Z1848 100),(R Z5810 u38 38),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u49 Z2920 49),Z6763,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3820⟩,⟨⟨Z922,Z5107,Z922,Z922⟩,⟨(R Z2135 u107 107),Z6103,(R Z2135 u107 107),(R Z2135 u107 107)⟩,⟨Z3182,(R Z7109 u28 28),Z3182,Z3182⟩,Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4206 u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z995 u24 24) u28 28),Z5171,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R Z2210 u44 44),(R Z6164 u118 118),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3248 127),Z7185,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),(R Z4544 u96 96),(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R Z1314 u28 28) u30 30),(R Z5306 u84 84),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R u113 Z2528 113),Z6339,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3491,Z7353,Z3491,Z3491⟩⟩,⟨⟨(R Z483 u42 42),(R Z4804 u38 38),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5563,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2738 113),Z6615,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3692⟩,⟨⟨(R u79 Z743 79),(R (R (R Z5023 u38 38) u76 76) u107 107),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1907,(R Z5863 u112 112),Z1907,Z1907⟩,⟨Z2980,(R Z6816 u118 118),Z2980,Z2980⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4292 u86 86) u107 107),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1075,(R (R (R Z5206 u84 84) u86 86) u124 124),Z1075,Z1075⟩,⟨Z2326,Z6196,Z2326,Z2326⟩,⟨(R u63 Z3267 63),(R Z7225 u118 118),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R (R u70 Z297 70) u86 86),(R Z4620 u38 38),(R (R u70 Z297 70) u86 86),(R (R u70 Z297 70) u86 86)⟩,⟨Z1334,(R (R Z5343 u38 38) u86 86),Z1334,Z1334⟩,⟨(R u49 Z2544 49),(R Z6444 u118 118),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3536,(R Z7430 u28 28),Z3536,Z3536⟩⟩,⟨⟨Z567,(R Z4873 u38 38),Z567,Z567⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R (R Z5721 u38 38) u96 96) u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2815 63),Z6692,(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3741⟩,⟨⟨(R u15 Z766 15),(R (R (R Z5052 u76 76) u112 112) u124 124),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1984 40),Z5942,(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z3025 63),Z6860,(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z4018⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4378 u96 96),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u88 Z1165 88),(R Z5239 u84 84),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R Z2372 u38 38),Z6231,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨Z3325,Z7256,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z346 79),(R Z4704 u124 124),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1389,(R Z5392 u86 86),Z1389,Z1389⟩,⟨(R u49 Z2596 49),(R Z6492 u28 28),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3594,(R Z7575 u28 28),Z3594,Z3594⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4910 u76 76) u96 96),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1782,(R (R Z5792 u38 38) u112 112),Z1782,Z1782⟩,⟨(R u40 Z2865 40),Z6747,(R u40 Z2865 40),(R u40 Z2865 40)⟩,Z3769⟩,⟨⟨Z876,(R (R Z5077 u86 86) u96 96),Z876,Z876⟩,⟨(R u40 (R Z2054 u38 38) 40),Z6000,(R u40 (R Z2054 u38 38) 40),(R u40 (R Z2054 u38 38) 40)⟩,⟨(R u63 Z3128 63),Z7053,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4090 u76 76)⟩⟩,⟨⟨⟨Z149,(R Z4478 u38 38),Z149,Z149⟩,⟨Z1262,(R (R (R Z5279 u38 38) u84 84) u107 107),Z1262,Z1262⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6280,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3434,(R Z7295 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u65 Z434 65),(R Z4752 u86 86),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u94 Z1480 94),(R (R Z5477 u38 38) u112 112),(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨Z2662,(R Z6564 u118 118),Z2662,Z2662⟩,⟨Z3641,(R Z7664 u28 28),Z3641,Z3641⟩⟩,⟨⟨(R u94 (R u70 Z711 70) 94),(R (R (R Z4943 u38 38) u76 76) u86 86),(R u94 (R u70 Z711 70) 94),(R u94 (R u70 Z711 70) 94)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R (R Z5814 u38 38) u124 124),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨(R u49 Z2930 49),Z6770,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3831⟩,⟨⟨Z937,(R Z5113 u124 124),Z937,Z937⟩,⟨(R u108 (R u106 Z2166 106) 108),Z6110,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3194,(R (R Z7116 u28 28) u118 118),Z3194,Z3194⟩,Z4144⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4231 u84 84) u107 107),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1027,(R Z5182 u107 107),Z1027,Z1027⟩,⟨Z2295,Z6170,Z2295,Z2295⟩,⟨(R u127 Z3252 127),(R Z7190 u28 28),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4590 u38 38),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1318,(R (R Z5310 u84 84) u124 124),Z1318,Z1318⟩,⟨(R u113 Z2532 113),Z6348,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3498,(R Z7368 u118 118),Z3498,Z3498⟩⟩,⟨⟨(R u106 Z504 106),Z4823,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5579 u124 124),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2745 113),(R Z6624 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3699⟩,⟨⟨(R u79 Z750 79),(R (R (R Z5027 u38 38) u76 76) u124 124),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1920,(R Z5868 u124 124),Z1920,Z1920⟩,⟨(R Z2991 u42 42),(R Z6821 u28 28),(R Z2991 u42 42),(R Z2991 u42 42)⟩,Z3883⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z4308 u86 86) u124 124),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R (R (R Z1100 u6 6) u24 24) u30 30),(R Z5214 u84 84),(R (R (R Z1100 u6 6) u24 24) u30 30),(R (R (R Z1100 u6 6) u24 24) u30 30)⟩,⟨Z2342,Z6210,Z2342,Z2342⟩,⟨(R u63 Z3271 63),(R Z7230 u28 28),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4636 u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1364 u28 28),(R (R (R Z5364 u38 38) u86 86) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2548 49),(R Z6456 u28 28),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3553,Z7444,Z3553,Z3553⟩⟩,⟨⟨Z618,(R Z4879 u112 112),Z618,Z618⟩,⟨Z1712,(R Z5727 u96 96),Z1712,Z1712⟩,⟨(R u127 Z2834 127),(R Z6703 u118 118),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3746⟩,⟨⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z5060 u84 84),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨(R Z2024 u104 104),Z5964,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z3062 127),(R Z6881 u118 118),(R u127 Z3062 127),(R u127 Z3062 127)⟩,Z4038⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4404,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z5249 u38 38) u84 84),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨(R u106 Z2380 106),Z6242,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3352,Z7264,Z3352,Z3352⟩⟩,⟨⟨(R u40 Z371 40),(R Z4712 u112 112),(R u40 Z371 40),(R u40 Z371 40)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5403 u86 86) u107 107),(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u49 Z2608 49),Z6539,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3614,Z7596,Z3614,Z3614⟩⟩,⟨⟨Z678,(R Z4916 u76 76),Z678,Z678⟩,⟨(R Z1787 u36 36),(R (R Z5802 u38 38) u107 107),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u40 Z2876 40),(R Z6752 u28 28),(R u40 Z2876 40),(R u40 Z2876 40)⟩,Z3793⟩,⟨⟨Z888,(R Z5083 u86 86),Z888,Z888⟩,⟨Z2095,Z6020,Z2095,Z2095⟩,⟨(R u127 Z3153 127),(R Z7070 u28 28),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4104 u76 76)⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4506 u124 124),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1268,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1268,Z1268⟩,⟨(R u40 Z2469 40),Z6290,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨Z3454,Z7304,Z3454,Z3454⟩⟩,⟨⟨(R u65 Z446 65),Z4763,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1490,(R (R Z5533 u38 38) u96 96),Z1490,Z1490⟩,⟨(R Z2671 u36 36),Z6572,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3647,(R (R Z7685 u28 28) u118 118),Z3647,Z3647⟩⟩,⟨⟨(R u94 (R u70 Z717 70) 94),(R (R Z4949 u76 76) u86 86),(R u94 (R u70 Z717 70) 94),(R u94 (R u70 Z717 70) 94)⟩,⟨(R (R u100 Z1867 100) u104 104),(R (R Z5824 u107 107) u112 112),(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u113 Z2946 113),Z6776,(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3854⟩,⟨⟨Z960,(R (R Z5142 u96 96) u107 107),Z960,Z960⟩,⟨(R u108 (R u106 Z2173 106) 108),(R Z6124 u28 28),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u94 Z3210 94),Z7151,(R u94 Z3210 94),(R u94 Z3210 94)⟩,Z4160⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25934 ok25934)
