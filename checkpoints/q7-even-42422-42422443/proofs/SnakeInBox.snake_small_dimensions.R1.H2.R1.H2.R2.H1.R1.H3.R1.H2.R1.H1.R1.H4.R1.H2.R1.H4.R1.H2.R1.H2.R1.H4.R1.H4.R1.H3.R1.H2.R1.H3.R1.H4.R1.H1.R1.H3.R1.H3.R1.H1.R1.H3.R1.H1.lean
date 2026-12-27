import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1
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
private def s27321 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539291) (lf 57349) (lf 57349)) (node (lf 8117288054694580748428) (lf 12482871354) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 128107668906183) (lf 945864786217418822) (lf 128107668906183) (lf 128107668906183)) (node (lf 7449960527) (lf 127550328602660) (lf 7449960527) (lf 7449960527))) (node (node (lf 9740205143287027277830) (lf 900827139535339566) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 3959808043) (lf 16912449620) (lf 3959808043) (lf 3959808043)) (node (lf 63227757764691) (lf 7231871349203642138632) (lf 63227757764691) (lf 63227757764691)) (node (lf 16577880247) (lf 118759201636402) (lf 16577880247) (lf 16577880247))) (node (node (lf 9346855575561) (lf 136349106503696) (lf 9346855575561) (lf 9346855575561)) (node (lf 30239992635415) (lf 990896930777956364) (lf 30239992635415) (lf 30239992635415)) (node (lf 121510733373595) (lf 765688906225369100) (lf 121510733373595) (lf 121510733373595)) (node (lf 2105535) (lf 1044956074325377116) (lf 2105535) (lf 2105535))) (node (node (lf 14429905047) (lf 9298023790048298139676) (lf 14429905047) (lf 14429905047)) (node (lf 1581247) (lf 122610043371558) (lf 1581247) (lf 1581247)) (node (lf 7852564517) (lf 1098959680723779604) (lf 7852564517) (lf 7852564517)) (lf 3162407))) (node (node (node (lf 1204363) (lf 3375473) (lf 1204363) (lf 1204363)) (node (lf 1269911) (lf 1116998268757901376) (lf 1269911) (lf 1269911)) (node (lf 58829979623499) (lf 122610043732050) (lf 58829979623499) (lf 58829979623499)) (node (lf 16175194345) (lf 1098987168514752548) (lf 16175194345) (lf 16175194345))) (node (node (lf 1138699) (lf 13087752250) (lf 1138699) (lf 1138699)) (node (lf 499749) (lf 1004379691844468744) (lf 499749) (lf 499749)) (node (lf 64327672045651) (lf 7453331357280361742344) (lf 64327672045651) (lf 64327672045651)) (node (lf 141303956283609) (lf 127557845188664) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1187981) (lf 9297978751853001097240) (lf 1187981) (lf 1187981)) (node (lf 1405158271937331224) (lf 891817739512496148) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 68725718605853) (lf 882782497342423052) (lf 68725718605853) (lf 68725718605853)) (lf 17249050873)) (node (node (lf 720660063086346376) (lf 7084369475098456277038) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 680003) (lf 990896932791222314) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 1044916484390191124) (lf 16577781959) (lf 16577781959)) (lf 3277113))) (node (node (node (lf 4630814725) (lf 3391869) (lf 4630814725) (lf 4630814725)) (node (lf 10805813401) (lf 131954818023496) (lf 10805813401) (lf 10805813401)) (node (lf 8634058124478159274122) (lf 1099005865245966440) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16577880243) (lf 765703199876530214) (lf 16577880243) (lf 16577880243))) (node (node (lf 1155085) (lf 1597524) (lf 1155085) (lf 1155085)) (node (lf 1581231) (lf 909832137216704520) (lf 1581231) (lf 1581231)) (node (lf 135804250415303) (lf 6272559594774731063308) (lf 135804250415303) (lf 135804250415303)) (node (lf 16846315739) (lf 9003056046445689634876) (lf 16846315739) (lf 16846315739))) (node (node (lf 12013756563) (lf 9150485864056349065240) (lf 12013756563) (lf 12013756563)) (node (lf 138001260044443) (lf 105015306240036) (lf 138001260044443) (lf 138001260044443)) (node (lf 1827031) (lf 972885281047347212) (lf 1827031) (lf 1827031)) (lf 3178761)) (node (node (lf 14698111123) (lf 837769591349788726) (lf 14698111123) (lf 14698111123)) (node (lf 125357547602052) (lf 1044957721042681906) (lf 125357547602052) (lf 125357547602052)) (node (lf 136905372803301) (lf 8117477200926966628372) (lf 136905372803301) (lf 136905372803301)) (lf 3178821))) (node (node (node (lf 10134560903) (lf 963859940119330832) (lf 10134560903) (lf 10134560903)) (node (lf 1368103) (lf 16643981388) (lf 1368103) (lf 1368103)) (node (lf 13893197967) (lf 666607514057605128) (lf 13893197967) (lf 13893197967)) (node (lf 16712114419) (lf 7305712387385840779306) (lf 16712114419) (lf 16712114419))) (node (node (lf 1140973575) (lf 85771570872336) (lf 1140973575) (lf 1140973575)) (node (lf 16308986035) (lf 860280996711710732) (lf 16308986035) (lf 16308986035)) (node (lf 136354006221000) (lf 909804095509135372) (lf 136354006221000) (lf 136354006221000)) (node (lf 139104664395965) (lf 9003056050843736145988) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 10537345173) (lf 138548666662936) (lf 10537345173) (lf 10537345173)) (node (lf 8389107741) (lf 120959097602084) (lf 8389107741) (lf 8389107741)) (node (lf 1892515) (lf 1044953870201847820) (lf 1892515) (lf 1892515)) (lf 3424537)) (node (node (lf 85837127663781805736230924) (lf 1116992771199696950) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 7896134315035445444742) (lf 1004423675799896124) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846250187) (lf 846770192460890148) (lf 16846250187) (lf 16846250187)) (lf 3359055)))) (node (node (node (node (lf 155659) (lf 3195235) (lf 155659) (lf 155659)) (node (lf 8117414157133615890572) (lf 138550948364346) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 13490495625) (lf 1004423676470984774) (lf 13490495625) (lf 13490495625)) (node (lf 16175194319) (lf 990895278289027108) (lf 16175194319) (lf 16175194319))) (node (node (lf 10268778631) (lf 1135014320159031342) (lf 10268778631) (lf 10268778631)) (node (lf 129204361715851) (lf 138553095848026) (lf 129204361715851) (lf 129204361715851)) (node (lf 102158438020456222141603906) (lf 7231889363602151653384) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 9150697582724241866934) (lf 118759872757816) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1224996691971784716) (lf 7379400274593406222360) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 135801968418983) (lf 1098983321835044876) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407790235) (lf 972870987395973132) (lf 138003407790235) (lf 138003407790235)) (lf 2056383)) (node (node (lf 31338296188949) (lf 109961632350236) (lf 31338296188949) (lf 31338296188949)) (node (lf 1581121) (lf 801734198536060970) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 765693304271880212) (lf 16443547845) (lf 16443547845)) (lf 3326247))) (node (node (node (lf 1597587) (lf 3539313) (lf 1597587) (lf 1597587)) (node (lf 1237135) (lf 136352327729216) (lf 1237135) (lf 1237135)) (node (lf 58829174300683) (lf 1044957723190165586) (lf 58829174300683) (lf 58829174300683)) (node (lf 2105585) (lf 1044946171204288548) (lf 2105585) (lf 2105585))) (node (node (lf 5033287691) (lf 109956800512035) (lf 5033287691) (lf 5033287691)) (node (lf 11142112669538808283150) (lf 122604673597448) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 64327135158293) (lf 8560136001704948105224) (lf 64327135158293) (lf 64327135158293)) (node (lf 1153058410315284696) (lf 7748515319844572790844) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1204243) (lf 102264782405656) (lf 1204243) (lf 1204243)) (node (lf 1531963) (lf 1004418175557320724) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 118756651499532) (lf 68725718491165) (lf 68725718491165)) (lf 17249018049)) (node (node (lf 972865490711134344) (lf 105564793733166) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1728707) (lf 1098983323848310826) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 8560136008302017871892) (lf 1908841) (lf 1908841)) (lf 3391803))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 12953329817) (lf 13825065036) (lf 12953329817) (lf 12953329817)) (node (lf 51132458688525) (lf 6124949611188743929864) (lf 51132458688525) (lf 51132458688525)) (node (lf 9224480056519836713138) (lf 972880884745601062) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5167521805) (lf 14631329882) (lf 5167521805) (lf 5167521805)) (node (lf 1974465) (lf 118760074706952) (lf 1974465) (lf 1974465)) (node (lf 118211661586583) (lf 7453151215494289850380) (lf 118211661586583) (lf 118211661586583)) (node (lf 16846119099) (lf 8117477227315245695044) (lf 16846119099) (lf 16846119099))) (node (node (lf 1220629) (lf 10201169944) (lf 1220629) (lf 1220629)) (node (lf 9224227824150619963546) (lf 105015977410596) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 876647) (lf 972886380558991372) (lf 876647) (lf 876647)) (lf 3326217)) (node (node (lf 8043618171440365453450) (lf 7379562420672666271798) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 47833655336967) (lf 122608834625592) (lf 47833655336967) (lf 47833655336967)) (node (lf 136905372803273) (lf 8560235087493820203028) (lf 136905372803273) (lf 136905372803273)) (lf 3293509))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 10847144912192639614982) (lf 963883575726997582) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8781650092016033906830) (lf 9002677715489687502856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16712114405) (lf 7748479281151949111338) (lf 16712114405) (lf 16712114405))) (node (node (lf 3154239495) (lf 100065222246416) (lf 3154239495) (lf 3154239495)) (node (lf 16443220147) (lf 122604942196748) (lf 16443220147) (lf 16443220147)) (node (lf 1117012018962432152) (lf 1044912086343516172) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1153060609606779068) (lf 1098997069622706246) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1237015) (lf 6863008536317934354460) (lf 1237015) (lf 1237015)) (node (lf 12685107357) (lf 134153237332004) (lf 12685107357) (lf 12685107357)) (node (lf 1990851) (lf 9003056020057410568204) (lf 1990851) (lf 1990851)) (lf 3473693)) (node (node (lf 121506572230797) (lf 131953610063926) (lf 121506572230797) (lf 121506572230797)) (node (lf 1646665) (lf 1004411581708681284) (lf 1646665) (lf 1646665)) (node (lf 8389533803) (lf 118758664650788) (lf 8389533803) (lf 8389533803)) (lf 3539279)))) (node (node (node (node (lf 1138821) (lf 3342691) (lf 1138821) (lf 1138821)) (node (lf 221199) (lf 9298059838636526469184) (lf 221199) (lf 221199)) (node (lf 15638143177) (lf 1099000917913403462) (lf 15638143177) (lf 15638143177)) (node (lf 16040911055) (lf 909834881834975268) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731907717) (lf 107214598144054) (lf 9731907717) (lf 9731907717)) (node (lf 1053944578863022218) (lf 105012756471820) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 102158438020456222074355730) (lf 801715504221143048) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 66528306077753) (lf 118760409694264) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 9731956877) (lf 7084333434206809341976) (lf 9731956877) (lf 9731956877)) (node (lf 1107989974220161190) (lf 860280997248581652) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 9224371956933029609626) (lf 801717703244398604) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 1958111)) (node (node (lf 10330428900450345598984) (lf 10469670940) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 11806492703664705601568) (lf 882810541734133802) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7047274535) (lf 9002776801278559600660) (lf 7047274535) (lf 7047274535)) (lf 3506479))) (node (node (node (lf 1409359877) (lf 3342709) (lf 1409359877) (lf 1409359877)) (node (lf 1826959) (lf 109956800544840) (lf 1826959) (lf 1826959)) (node (lf 99740291233317385788735498) (lf 127557845901416) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986896947) (lf 1098993765584617508) (lf 7986896947) (lf 7986896947))) (node (node (lf 11476770955) (lf 13086916684) (lf 11476770955) (lf 11476770955)) (node (lf 11745452199) (lf 1004400582565707784) (lf 11745452199) (lf 11745452199)) (node (lf 64327135043605) (lf 8117450172732132589576) (lf 64327135043605) (lf 64327135043605)) (node (lf 2056315) (lf 972886383780216892) (lf 2056315) (lf 2056315))) (node (node (lf 3422773267) (lf 864774696976515096) (lf 3422773267) (lf 3422773267)) (node (lf 103916399648923) (lf 1004423673115541524) (lf 103916399648923) (lf 103916399648923)) (node (lf 138553297944732) (lf 7231970430594467725324) (lf 138553297944732) (lf 138553297944732)) (lf 3187075)) (node (node (lf 6107144219) (lf 1116988373153185838) (lf 6107144219) (lf 6107144219)) (node (lf 97926681079912863791333380) (lf 891817741525762098) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 13282160193960349040712) (lf 972885281584218132) (lf 13282160193960349040712) (lf 13282160193960349040712)) (lf 3350935))) (node (node (node (lf 1105927) (lf 819744752043212816) (lf 1105927) (lf 1105927)) (node (lf 303139) (lf 119852807913548) (lf 303139) (lf 303139)) (node (lf 5167947789) (lf 6936606350433440595976) (lf 5167947789) (lf 5167947789)) (node (lf 68727597867093) (lf 972885282792177702) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321394720901) (lf 16912769148) (lf 86321394720901) (lf 86321394720901)) (node (lf 11289668611578869858322) (lf 1098983321566609416) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 8191327264458147414166) (lf 8559955859918876213260) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8389369917) (lf 8117513256112264724548) (lf 8389369917) (lf 8389369917))) (node (node (lf 83418980732527781374738436) (lf 10201235480) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 35738222026781) (lf 108864469516324) (lf 35738222026781) (lf 35738222026781)) (node (lf 1892581) (lf 8117477196528920117260) (lf 1892581) (lf 1892581)) (lf 3457297)) (node (node (lf 51129237020685) (lf 8855301946572114755638) (lf 51129237020685) (lf 51129237020685)) (node (lf 98531217821732469624815622) (lf 14967046200) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063176) (lf 1098997066267262996) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260743))) (node (node (node (lf 7305658333200028598407) (lf 864780749122306076) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503646887) (lf 136353267253326) (lf 15503646887) (lf 15503646887)) (node (lf 16174882961) (lf 882780298319003656) (lf 16174882961) (lf 16174882961)) (node (lf 8121147479) (lf 7305793452179133595690) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892722831) (lf 9150449830861283524624) (lf 13892722831) (lf 13892722831)) (node (lf 16376103090) (lf 891817738975625228) (lf 16376103090) (lf 16376103090)) (node (lf 67626206978123) (lf 6936723446222775697420) (lf 67626206978123) (lf 67626206978123)) (node (lf 1056879) (lf 1044953874362597450) (lf 1056879) (lf 1056879))) (node (node (lf 10268893331) (lf 100066027552796) (lf 10268893331) (lf 10268893331)) (node (lf 16980123837) (lf 1004396186532397094) (lf 16980123837) (lf 16980123837)) (node (lf 860261) (lf 846758097832935444) (lf 860261) (lf 860261)) (lf 3473695)) (node (node (lf 103914654638221) (lf 9298276005921082507318) (lf 103914654638221) (lf 103914654638221)) (node (lf 57729259970569) (lf 122610043617348) (lf 57729259970569) (lf 57729259970569)) (node (lf 8389533773) (lf 118759201587236) (lf 8389533773) (lf 8389533773)) (lf 3293523)))) (node (node (node (node (lf 1138823) (lf 3309929) (lf 1138823) (lf 1138823)) (node (lf 1319063) (lf 1116998268757835840) (lf 1319063) (lf 1319063)) (node (lf 8560262138234951729288) (lf 1044946177043005514) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1974385) (lf 1044942872669356068) (lf 1974385) (lf 1974385))) (node (node (lf 110511187435657) (lf 1135014320695902262) (lf 110511187435657) (lf 110511187435657)) (node (lf 352293) (lf 122609640030271) (lf 352293) (lf 352293)) (node (lf 1089988771729391762) (lf 990866690986672136) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775554793) (lf 118760812396600) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 9731940489) (lf 819738700165857304) (lf 9731940489) (lf 9731940489)) (node (lf 35737953558553) (lf 122605479067668) (lf 35737953558553) (lf 35737953558553)) (node (lf 68725718605909) (lf 972875385442549772) (lf 68725718605909) (lf 68725718605909)) (lf 8658067521)) (node (node (lf 88520954912905) (lf 131951865233436) (lf 88520954912905) (lf 88520954912905)) (node (lf 1153027620231151776) (lf 909832139498405930) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15638257863) (lf 891794094777892884) (lf 15638257863) (lf 15638257863)) (lf 3277107))) (node (node (node (lf 2483134469) (lf 3506553) (lf 2483134469) (lf 2483134469)) (node (lf 4362346525) (lf 981894675970031688) (lf 4362346525) (lf 4362346525)) (node (lf 1053962173398212802) (lf 1044956072647655516) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846332147) (lf 1044956066809085988) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 138551552344140) (lf 11476885643) (lf 11476885643)) (node (lf 16040452263) (lf 882810539452432392) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248573974) (lf 1044953869933412360) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16980599027) (lf 8560235109484052758588) (lf 16980599027) (lf 16980599027))) (node (node (lf 12013707411) (lf 9298023787849274884120) (lf 12013707411) (lf 12013707411)) (node (lf 138001394393243) (lf 105014500835364) (lf 138001394393243) (lf 138001394393243)) (node (lf 778331) (lf 8560136003903971360780) (lf 778331) (lf 778331)) (lf 3293443)) (node (node (lf 10537361547) (lf 131953073193006) (lf 10537361547) (lf 10537361547)) (node (lf 125357748953282) (lf 1004418177570586674) (lf 125357748953282) (lf 125357748953282)) (node (lf 136905372803303) (lf 972886381095862292) (lf 136905372803303) (lf 136905372803303)) (lf 3473729))) (node (node (node (lf 2617368583) (lf 864780748316999696) (lf 2617368583) (lf 2617368583)) (node (lf 1368227) (lf 981902372551442508) (lf 1368227) (lf 1368227)) (node (lf 12322920488879339945998) (lf 972854494452875272) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724918087124272316500) (lf 1044953871946678310) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 85771571798154) (lf 83572547584016) (lf 85771571798154) (lf 85771571798154)) (node (lf 12550856883) (lf 105012755988492) (lf 12550856883) (lf 12550856883)) (node (lf 136903762043081) (lf 76969572335628) (lf 136903762043081) (lf 136903762043081)) (node (lf 139105067049149) (lf 1044953873959944260) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86321931657363) (lf 119856968712216) (lf 86321931657363) (lf 86321931657363)) (node (lf 68723570860061) (lf 115461539381284) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876131) (lf 8117513225325939146764) (lf 1876131) (lf 1876131)) (lf 3277077)) (node (node (lf 85837127537679366701088780) (lf 109963377180726) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 127008023060679) (lf 882810542942093372) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960523) (lf 91263223513124) (lf 7449960523) (lf 7449960523)) (lf 3244363))) (node (node (node (lf 9739988966106397196292) (lf 13087506460) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1908903) (lf 14630469716) (lf 1908903) (lf 1908903)) (node (lf 131955221397648) (lf 990866690986508296) (lf 131955221397648) (lf 131955221397648)) (node (lf 16712130791) (lf 8117513241818613563434) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892706439) (lf 1116971880478769168) (lf 13892706439) (lf 13892706439)) (node (lf 1499191) (lf 945860934504169484) (lf 1499191) (lf 1499191)) (node (lf 121510733439179) (lf 972868788372684812) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105595) (lf 990910679370924114) (lf 2105595) (lf 2105595))) (node (node (lf 12282159251) (lf 9150422815860589019164) (lf 12282159251) (lf 12282159251)) (node (lf 532543) (lf 1004410480183771174) (lf 532543) (lf 532543)) (node (lf 958565) (lf 945837291111481364) (lf 958565) (lf 958565)) (lf 3195173)) (node (node (lf 121506572181645) (lf 9150449853951027707962) (lf 121506572181645) (lf 121506572181645)) (node (lf 110514274869385) (lf 1098986074036666436) (lf 110514274869385) (lf 110514274869385)) (node (lf 13429788193594113032268) (lf 108856349229092) (lf 13429788193594113032268) (lf 13429788193594113032268)) (lf 3490135))))) (node (node (node (node (node (lf 90117) (lf 3318163) (lf 90117) (lf 90117)) (node (lf 8117414157133615939732) (lf 1135009369000869946) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 119310502125705) (lf 1004418178912763974) (lf 119310502125705) (lf 119310502125705)) (node (lf 7449731119) (lf 882808885621522468) (lf 7449731119) (lf 7449731119))) (node (node (lf 9740205143287027277828) (lf 927848737299611694) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 32438747488267) (lf 119861129461846) (lf 32438747488267) (lf 32438747488267)) (node (lf 50033483997203) (lf 6567806576947399835656) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577781975) (lf 8560136024794692288562) (lf 16577781975) (lf 16577781975))) (node (node (lf 18143082815497) (lf 138548129792016) (lf 18143082815497) (lf 18143082815497)) (node (lf 93696104730989123407855638) (lf 1004423672578670604) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 138003407855819) (lf 6936741460621285212172) (lf 138003407855819) (lf 138003407855819)) (node (lf 2056439) (lf 1098999269853921372) (lf 2056439) (lf 2056439))) (node (node (lf 7896026202252887867526) (lf 900805692481929244) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564859) (lf 1004423674323501094) (lf 1564859) (lf 1564859)) (node (lf 6778560549) (lf 6936723450620822208532) (lf 6778560549) (lf 6778560549)) (lf 3211559))) (node (node (node (lf 1335435) (lf 3441009) (lf 1335435) (lf 1335435)) (node (lf 1269903) (lf 117660629778496) (lf 1269903) (lf 1269903)) (node (lf 50032947060747) (lf 990907379560972370) (lf 50032947060747) (lf 50032947060747)) (node (lf 1974511) (lf 945866977925742628) (lf 1974511) (lf 1974511))) (node (node (lf 2885787659) (lf 1135014320964337722) (lf 2885787659) (lf 2885787659)) (node (lf 303117) (lf 860268901815189512) (lf 303117) (lf 303117)) (node (lf 51132995624981) (lf 7748479262460251439112) (lf 51132995624981) (lf 51132995624981)) (node (lf 136905641238745) (lf 134154915053624) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10805715081) (lf 7084387477402337886232) (lf 10805715081) (lf 10805715081)) (node (lf 1405189058732695606) (lf 1004411578487455764) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 68725718556749) (lf 891789696731381772) (lf 68725718556749) (lf 68725718556749)) (lf 17249050865)) (node (node (lf 7969714099905612644488) (lf 819750795330633774) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1614019) (lf 1004423674591936554) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 7231970434992514236436) (lf 16577781927) (lf 16577781927)) (lf 3309881))) (node (node (node (lf 9463472261) (lf 3416479) (lf 9463472261) (lf 9463472261)) (node (lf 10805813393) (lf 136352864600136) (lf 10805813393) (lf 10805813393)) (node (lf 5167996997) (lf 1099005867393450088) (lf 5167996997) (lf 5167996997)) (node (lf 16846315731) (lf 7231889380094826070054) (lf 16846315731) (lf 16846315731))) (node (node (lf 42333143932939) (lf 138551552344148) (lf 42333143932939) (lf 42333143932939)) (node (lf 1433745) (lf 1004413776705437704) (lf 1433745) (lf 1433745)) (node (lf 119311441649815) (lf 666609714423037964) (lf 119311441649815) (lf 119311441649815)) (node (lf 16846315707) (lf 972886384317087812) (lf 16846315707) (lf 16846315707))) (node (node (lf 14161240211) (lf 83568521478168) (lf 14161240211) (lf 14161240211)) (node (lf 7010609527555859234970) (lf 122607492284452) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1827023) (lf 8117450174931155845132) (lf 1827023) (lf 1827023)) (lf 3211529)) (node (node (lf 12550627467) (lf 837769591886659638) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 107764957872184) (lf 1630279) (lf 1630279)) (node (lf 136904835899593) (lf 9002920916466635718676) (lf 136904835899593) (lf 136904835899593)) (lf 3195205))) (node (node (node (lf 11208302727) (lf 13087408144) (lf 11208302727) (lf 11208302727)) (node (lf 10846928735012479320070) (lf 16912449612) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 16040714439) (lf 666607515399782408) (lf 16040714439) (lf 16040714439)) (node (lf 16980549875) (lf 846770192461004842) (lf 16980549875) (lf 16980549875))) (node (node (lf 3154255887) (lf 95667175669776) (lf 3154255887) (lf 3154255887)) (node (lf 133603213598867) (lf 765688908842614796) (lf 133603213598867) (lf 133603213598867)) (node (lf 119311374549144) (lf 945832893064970252) (lf 119311374549144) (lf 119311374549144)) (node (lf 1153060609606975708) (lf 972892981521170502) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 10268876933) (lf 9150666008041444212760) (lf 10268876933) (lf 10268876933)) (node (lf 12953559227) (lf 122610311200804) (lf 12953559227) (lf 12953559227)) (node (lf 1990891) (lf 1098997065730392076) (lf 1990891) (lf 1990891)) (lf 3490073)) (node (node (lf 86322065875085) (lf 12214501430) (lf 86322065875085) (lf 86322065875085)) (node (lf 8486430125394151096454) (lf 1044940129527726140) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16846250155) (lf 882798990016725028) (lf 16846250155) (lf 16846250155)) (lf 3408207)))) (node (node (node (node (lf 286739) (lf 3228003) (lf 286739) (lf 286739)) (node (lf 270363) (lf 900825484228100160) (lf 270363) (lf 270363)) (node (lf 128107668906181) (lf 1044943978019749958) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175194287) (lf 1044938474622779428) (lf 16175194287) (lf 16175194287))) (node (node (lf 110511187370119) (lf 878304194132918326) (lf 110511187370119) (lf 110511187370119)) (node (lf 837765199679471754) (lf 136355548954736) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 102157552558725185994768402) (lf 7305676339897124077576) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 2039929) (lf 1044938474622779448) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784712) (lf 702645110390882328) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 135801968418967) (lf 105013292859412) (lf 135801968418967) (lf 135801968418967)) (node (lf 9224371956933029675210) (lf 8117333081340843999244) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 2023663)) (node (node (lf 31337759285257) (lf 981870486714155036) (lf 31337759285257) (lf 31337759285257)) (node (lf 11806208975238779568160) (lf 105014769418282) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 134155989721284) (lf 6936741465019331723284) (lf 134155989721284) (lf 134155989721284)) (lf 3359023))) (node (node (node (lf 7158066364012550996100) (lf 3178869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1564823) (lf 138551351017536) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385855918146) (lf 1098993770618060882) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1990771) (lf 1098989367538040868) (lf 1990771) (lf 1990771))) (node (node (lf 5033517067) (lf 13423370312) (lf 5033517067) (lf 5033517067)) (node (lf 11142328850567594852390) (lf 1004393985495842824) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 64327672045637) (lf 7305793433487435923464) (lf 64327672045637) (lf 64327672045637)) (node (lf 1121531563521933528) (lf 972885284268572732) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 3422724115) (lf 9150422813661565763608) (lf 3422724115) (lf 3422724115)) (node (lf 33539064487979) (lf 118760074805268) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103053766813) (lf 990868890009927692) (lf 139103053766813) (lf 139103053766813)) (lf 17248952513)) (node (node (lf 972865490711117960) (lf 109962840309806) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 1613893) (lf 105015306289202) (lf 1613893) (lf 1613893)) (node (lf 66527500755017) (lf 9002857866071852417044) (lf 66527500755017) (lf 66527500755017)) (lf 3473723))) (node (node (node (lf 13221601413) (lf 89619861889040) (lf 13221601413) (lf 13221601413)) (node (lf 12953329809) (lf 1080977167783411788) (lf 12953329809) (lf 12953329809)) (node (lf 5167996941) (lf 6272523563778688778248) (lf 5167996941) (lf 5167996941)) (node (lf 2007157) (lf 8117414160427787976742) (lf 2007157) (lf 2007157))) (node (node (lf 5167620109) (lf 1135026965952036954) (lf 5167620109) (lf 5167620109)) (node (lf 1974417) (lf 122610043125768) (lf 1974417) (lf 1974417)) (node (lf 135804116164759) (lf 7748299120674179547148) (lf 135804116164759) (lf 135804116164759)) (node (lf 2072701) (lf 8560199085085080240196) (lf 2072701) (lf 2072701))) (node (node (lf 46730922074131) (lf 1116976278525280280) (lf 46730922074131) (lf 46730922074131)) (node (lf 9224227823600260169882) (lf 122608163455012) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 942183) (lf 8560181039900245147660) (lf 942183) (lf 942183)) (lf 3326221)) (node (node (lf 1286173) (lf 864791189114060854) (lf 1286173) (lf 1286173)) (node (lf 56630687948871) (lf 115461539381304) (lf 56630687948871) (lf 56630687948871)) (node (lf 16712081641) (lf 9002956945263654748180) (lf 16712081641) (lf 16712081641)) (lf 3342661))) (node (node (node (lf 11208417415) (lf 878297595318222876) (lf 11208417415) (lf 11208417415)) (node (lf 12282355879) (lf 13825114190) (lf 12282355879) (lf 12282355879)) (node (lf 16174932169) (lf 765686706262540296) (lf 16174932169) (lf 16174932169)) (node (lf 16980549861) (lf 972880885014036522) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301985295) (lf 9150404794865009737744) (lf 5301985295) (lf 5301985295)) (node (lf 16443138197) (lf 860290892316508172) (lf 16443138197) (lf 16443138197)) (node (lf 136354006106264) (lf 1098955282677268492) (lf 136354006106264) (lf 136354006106264)) (node (lf 1139548161054572732) (lf 8117513259410799607882) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3691192343) (lf 7084369465202851627036) (lf 3691192343) (lf 3691192343)) (node (lf 16980091067) (lf 134155384815652) (lf 16980091067) (lf 16980091067)) (node (lf 1990819) (lf 747678904554389524) (lf 1990819) (lf 1990819)) (lf 3490077)) (node (node (lf 121508719730843) (lf 136351656640566) (lf 121508719730843) (lf 121508719730843)) (node (lf 57729259987013) (lf 1004413780731969604) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584178253) (lf 990885382684229668) (lf 7584178253) (lf 7584178253)) (lf 3162451)))) (node (node (node (node (lf 1204357) (lf 3178857) (lf 1204357) (lf 1204357)) (node (lf 188431) (lf 105558754033728) (lf 188431) (lf 188431)) (node (lf 14564270217) (lf 1004418179181199434) (lf 14564270217) (lf 14564270217)) (node (lf 16040911023) (lf 945863679390810148) (lf 16040911023) (lf 16040911023))) (node (node (lf 10268778629) (lf 927848737836482614) (lf 10268778629) (lf 10268778629)) (node (lf 8633913991695749628042) (lf 122605479125012) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 120410953375891) (lf 7231925392399170682888) (lf 120410953375891) (lf 120410953375891)) (node (lf 70926621024313) (lf 990899676335603768) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 9731956877) (lf 95667712540696) (lf 9731956877) (lf 9731956877)) (node (lf 1107989974220161174) (lf 1004396185324437524) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 9224371956382669815962) (lf 7231925394598193938444) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 1958079)) (node (node (lf 84122774184073) (lf 1116978477548601372) (lf 84122774184073) (lf 84122774184073)) (node (lf 11806492703664705568800) (lf 1004410480452206634) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 6912794663) (lf 7231925398996240449556) (lf 6912794663) (lf 6912794663)) (lf 3522863))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 8191210140627507527822) (lf 981894675969966152) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 129207314800843) (lf 127558315868264) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255332403) (lf 120960775323684) (lf 8255332403) (lf 8255332403))) (node (node (lf 13624254603) (lf 1335372) (lf 13624254603) (lf 13624254603)) (node (lf 11745452175) (lf 105012487716872) (lf 11745452175) (lf 11745452175)) (node (lf 1761367) (lf 972886380290555912) (lf 1761367) (lf 1761367)) (node (lf 8389615707) (lf 8560181066288524214332) (lf 8389615707) (lf 8389615707))) (node (node (lf 5570453523) (lf 8043645190834743672856) (lf 5570453523) (lf 5570453523)) (node (lf 138001394393267) (lf 1044957719029415956) (lf 138001394393267) (lf 138001394393267)) (node (lf 138553297944732) (lf 7453331359479384997900) (lf 138553297944732) (lf 138553297944732)) (lf 3195139)) (node (node (lf 3959644179) (lf 113261375242286) (lf 3959644179) (lf 3959644179)) (node (lf 97926681115941660810297348) (lf 1004411580500721714) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 13282196222757368004680) (lf 8117450179329202356244) (lf 13282196222757368004680) (lf 13282196222757368004680)) (lf 3375425))) (node (node (node (lf 1006706695) (lf 878301992559493136) (lf 1006706695) (lf 1006706695)) (node (lf 319523) (lf 688204) (lf 319523) (lf 319523)) (node (lf 6241755149) (lf 7231754255613330292744) (lf 6241755149) (lf 6241755149)) (node (lf 112434676557187077582389332) (lf 972886382303821862) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 702640716170477700) (lf 16913031292) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920815357227327522) (lf 1099000913752653832) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9076798002144061571222) (lf 9002677717688710758412) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658288700) (lf 8560235113882099269700) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10182981044251920580612) (lf 1080947480969510936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 68723839311931) (lf 122608834625572) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925349) (lf 8560199054298754662412) (lf 1925349) (lf 1925349)) (lf 3490065)) (node (node (lf 51131384569877) (lf 9150449851752004452406) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821735768159698950) (lf 127556167467064) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1925227) (lf 9003001981259928535060) (lf 1925227) (lf 1925227)) (lf 3293511))) (node (node (node (lf 1122313) (lf 900827138327379996) (lf 1122313) (lf 1122313)) (node (lf 127005875364007) (lf 138552290541646) (lf 127005875364007) (lf 127005875364007)) (node (lf 16107815112) (lf 891787497707962376) (lf 16107815112) (lf 16107815112)) (node (lf 8121147447) (lf 8117450191423830261802) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 900799095412162576) (lf 11745222795) (lf 11745222795)) (node (lf 16376021140) (lf 1004411577950584844) (lf 16376021140) (lf 16376021140)) (node (lf 51133398212635) (lf 7231871351402665394188) (lf 51133398212635) (lf 51133398212635)) (node (lf 1007727) (lf 1098997069891141706) (lf 1007727) (lf 1007727))) (node (node (lf 10268893319) (lf 9150404801462079504412) (lf 10268893319) (lf 10268893319)) (node (lf 16980091037) (lf 1004400584578973734) (lf 16980091037) (lf 16980091037)) (node (lf 7852597349) (lf 882786895388770324) (lf 7852597349) (lf 7852597349)) (lf 3490079)) (node (node (lf 121506840682637) (lf 7379562422871689527354) (lf 121506840682637) (lf 121506840682637)) (node (lf 13490512069) (lf 1004423676336767044) (lf 13490512069) (lf 13490512069)) (node (lf 1024113) (lf 1098976173398310948) (lf 1024113) (lf 1024113)) (lf 3342675)))) (node (node (node (node (lf 1204359) (lf 3342697) (lf 1204359) (lf 1204359)) (node (lf 1319055) (lf 1135012667535753280) (lf 1319055) (lf 1319055)) (node (lf 1663051) (lf 1044957722653294666) (lf 1663051) (lf 1663051)) (node (lf 7584211049) (lf 1098986069003108388) (lf 7584211049) (lf 7584211049))) (node (node (lf 13490069641) (lf 864793393975787578) (lf 13490069641) (lf 13490069641)) (node (lf 499755) (lf 14967046207) (lf 499755) (lf 499755)) (node (lf 1089990970752647314) (lf 1098953083654176776) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 136905775554777) (lf 118761349333048) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9731940489) (lf 819738700702728216) (lf 9731940489) (lf 9731940489)) (node (lf 66524816023607) (lf 860290892853379092) (lf 66524816023607) (lf 66524816023607)) (node (lf 51133398294557) (lf 8560090967907697573900) (lf 51133398294557) (lf 51133398294557)) (lf 8658034801)) (node (node (lf 119307817394325) (lf 136349911810076) (lf 119307817394325) (lf 119307817394325)) (node (lf 565315) (lf 945860936517435434) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 945837291111645204) (lf 15638257831) (lf 15638257831)) (lf 3309875))) (node (node (node (lf 4630618117) (lf 3539321) (lf 4630618117) (lf 4630618117)) (node (lf 2214797329) (lf 13422461000) (lf 2214797329) (lf 2214797329)) (node (lf 981897982089117834) (lf 1044957723861254236) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662547) (lf 1098999263142838308) (lf 16443662547) (lf 16443662547))) (node (node (lf 13624369291) (lf 13826023502) (lf 13624369291) (lf 13624369291)) (node (lf 96218744414351) (lf 1004410478170505224) (lf 96218744414351) (lf 96218744414351)) (node (lf 119311441748167) (lf 1098997065461956616) (lf 119311441748167) (lf 119311441748167)) (node (lf 16980599019) (lf 990910677894529084) (lf 16980599019) (lf 16980599019))) (node (node (lf 14161191059) (lf 900803493458673688) (lf 14161191059) (lf 14161191059)) (node (lf 102816351084699) (lf 122606686879780) (lf 102816351084699) (lf 102816351084699)) (node (lf 778327) (lf 9002857861673805905932) (lf 778327) (lf 778327)) (lf 3318163)) (node (node (lf 12550643867) (lf 136351119769646) (lf 12550643867) (lf 12550643867)) (node (lf 109964384813188) (lf 122610043469874) (lf 109964384813188) (lf 109964384813188)) (node (lf 136904835915977) (lf 9002902902068126203924) (lf 136904835915977) (lf 136904835915977)) (lf 3506497))) (node (node (node (lf 4764917767) (lf 900827137522073616) (lf 4764917767) (lf 4764917767)) (node (lf 1400995) (lf 14362001484) (lf 1400995) (lf 1400995)) (node (lf 12322920488879339913230) (lf 8117197971152999383048) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936101522781798484) (lf 1098997067475222566) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 85771370446980) (lf 8855121781696298680336) (lf 85771370446980) (lf 85771370446980)) (node (lf 12282388627) (lf 122604942032908) (lf 12282388627) (lf 12282388627)) (node (lf 119311441666201) (lf 846753699786424332) (lf 119311441666201) (lf 119311441666201)) (node (lf 141304224719069) (lf 1098997069488488516) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10268876947) (lf 9298140881439586730008) (lf 10268876947) (lf 10268876947)) (node (lf 4362575901) (lf 122609640030244) (lf 4362575901) (lf 4362575901)) (node (lf 1925351) (lf 8560235083095773691916) (lf 1925351) (lf 1925351)) (lf 3293461)) (node (node (lf 85837127663781805736280084) (lf 9150485880549023481910) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 127008023109831) (lf 1004410481660166204) (lf 127008023109831) (lf 127008023109831)) (node (lf 7181262891) (lf 118758396182564) (lf 7181262891) (lf 7181262891)) (lf 3260747))) (node (node (node (lf 79791760533807327459983364) (lf 1080971123422527516) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1908873) (lf 1135026961187029076) (lf 1908873) (lf 1908873)) (node (lf 16107765904) (lf 1044909887320260616) (lf 16107765904) (lf 16107765904)) (node (lf 16712130775) (lf 990910676686569514) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892968591) (lf 113259361976336) (lf 13892968591) (lf 13892968591)) (node (lf 31339772796967) (lf 1004418175020449804) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003542139091) (lf 8560036924712169029644) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105591) (lf 1098997070428012626) (lf 2105591) (lf 2105591))) (node (node (lf 14429642899) (lf 9297996768450533867548) (lf 14429642899) (lf 14429642899)) (node (lf 516155) (lf 1004411579695415334) (lf 516155) (lf 516155)) (node (lf 827461) (lf 118757188206612) (lf 827461) (lf 827461)) (lf 3260709)) (node (node (lf 121508719730837) (lf 9298023806540972556346) (lf 121508719730837) (lf 121508719730837)) (node (lf 14564270279) (lf 1099000917779185732) (lf 14564270279) (lf 14564270279)) (node (lf 1957999) (lf 111055640920100) (lf 1957999) (lf 1957999)) (lf 3391835))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 155653) (lf 155653)) (node (lf 8117414157133615939724) (lf 1116994970223018042) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 14564270277) (lf 118760544919622) (lf 14564270277) (lf 14564270277)) (node (lf 16175194347) (lf 945859281344233508) (lf 16175194347) (lf 16175194347))) (node (node (lf 84122371432583) (lf 11678277678) (lf 84122371432583) (lf 84122371432583)) (node (lf 102816082649227) (lf 131955757547606) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026216531) (lf 765686707202113544) (lf 63228026216531) (lf 63228026216531)) (node (lf 16577781943) (lf 972885283597484082) (lf 16577781943) (lf 16577781943))) (node (node (lf 10035172900632860393480) (lf 6715317487938654404632) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 93696104730989123407757334) (lf 1044940126306500620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 120410684874907) (lf 7231889365801174908940) (lf 120410684874907) (lf 120410684874907)) (node (lf 2056431) (lf 1099005866923688040) (lf 2056431) (lf 2056431))) (node (node (lf 1253401) (lf 900805693018800156) (lf 1253401) (lf 1253401)) (node (lf 1564855) (lf 1099000915765919782) (lf 1564855) (lf 1564855)) (node (lf 16443580645) (lf 972868788909555732) (lf 16443580645) (lf 16443580645)) (lf 3260711))) (node (node (node (lf 1597579) (lf 3457393) (lf 1597579) (lf 1597579)) (node (lf 1564827) (lf 119859653066816) (lf 1564827) (lf 1564827)) (node (lf 58829979639883) (lf 1004423677276291154) (lf 58829979639883) (lf 58829979639883)) (node (lf 17248952553) (lf 118760812396580) (lf 17248952553) (lf 17248952553))) (node (node (lf 5033271307) (lf 13087801408) (lf 5033271307) (lf 5033271307)) (node (lf 499725) (lf 1004384089891045384) (lf 499725) (lf 499725)) (node (lf 64327135158341) (lf 972880882732335112) (lf 64327135158341) (lf 64327135158341)) (node (lf 141303956185305) (lf 7305793462074738245692) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 1187977) (lf 837753099212242968) (lf 1187977) (lf 1187977)) (node (lf 1405189058262908952) (lf 1004413777510744084) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 51132995575837) (lf 909804095509299212) (lf 51132995575837) (lf 51132995575837)) (lf 17249050817)) (node (node (lf 972865490711134356) (lf 100067235512366) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1630403) (lf 1044940128319766570) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 7453331363877431509012) (lf 15503777959) (lf 15503777959)) (lf 3326265))) (node (node (node (lf 10000343173) (lf 3383707) (lf 10000343173) (lf 10000343173)) (node (lf 12953329821) (lf 138551887888456) (lf 12953329821) (lf 12953329821)) (node (lf 42336231399437) (lf 5460866824533992112136) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846315699) (lf 7305676356389798494246) (lf 16846315699) (lf 16846315699))) (node (node (lf 1946296333) (lf 981902379597906006) (lf 1946296333) (lf 1946296333)) (node (lf 1974447) (lf 945860934235734024) (lf 1974447) (lf 1974447)) (node (lf 135804250415255) (lf 6936642381429482881036) (lf 135804250415255) (lf 135804250415255)) (node (lf 16846250203) (lf 7748542345840383574084) (lf 16846250203) (lf 16846250203))) (node (node (lf 14161436819) (lf 963853888912982040) (lf 14161436819) (lf 14161436819)) (node (lf 9224227824150620029098) (lf 12818251812) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 843877) (lf 8560172032700990390284) (lf 843877) (lf 843877)) (lf 3260681)) (node (node (lf 14698111115) (lf 9150422830154240180278) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 122608700391480) (lf 47834058006599) (lf 47834058006599)) (node (lf 16712016101) (lf 972892978165727252) (lf 16712016101) (lf 16712016101)) (lf 3227973))) (node (node (node (lf 13355786375) (lf 1134996725959720976) (lf 13355786375) (lf 13355786375)) (node (lf 10847144912193109418018) (lf 1117024657037197388) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 13893165199) (lf 6936642379230459625480) (lf 13893165199) (lf 13893165199)) (node (lf 139104933028069) (lf 118758664765482) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5301739535) (lf 7084369458605781860368) (lf 5301739535) (lf 5301739535)) (node (lf 8929061901273685835922) (lf 860285394758287372) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 136354006220952) (lf 118756651335692) (lf 136354006220952) (lf 136354006220952)) (node (lf 1153060609606975676) (lf 990910678565617734) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537312389) (lf 9298275989428408090648) (lf 10537312389) (lf 10537312389)) (node (lf 106115557187741) (lf 127556167467044) (lf 106115557187741) (lf 106115557187741)) (node (lf 1925315) (lf 8560280119092047478796) (lf 1925315) (lf 1925315)) (lf 3522841)) (node (node (lf 121506572230805) (lf 1116992771199762486) (lf 121506572230805) (lf 121506572230805)) (node (lf 8486466154191170060422) (lf 1044957721713770556) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15772246187) (lf 891806189405683748) (lf 15772246187) (lf 15772246187)) (lf 3440975)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260771) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 270351) (lf 109964048269376) (lf 270351) (lf 270351)) (node (lf 119310502109321) (lf 1044957722384859206) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943823) (lf 1098981670956531748) (lf 16040943823) (lf 16040943823))) (node (node (lf 13490004103) (lf 864791194952532022) (lf 13490004103) (lf 13490004103)) (node (lf 1053944579064422562) (lf 138554572243056) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 102158438002440724053245970) (lf 972870987127537672) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528440393833) (lf 909834881834975288) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1224996691971768328) (lf 85772107743256) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 135801968320663) (lf 122605478903828) (lf 135801968320663) (lf 135801968320663)) (node (lf 8191345281055680184474) (lf 8560054939110678544396) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 2023647)) (node (node (lf 31338296188937) (lf 10469605404) (lf 31338296188937) (lf 31338296188937)) (node (lf 11806492703664705601592) (lf 93464864161834) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892455) (lf 972870987932844052) (lf 1892455) (lf 1892455)) (lf 3408175))) (node (node (node (lf 1089541) (lf 3277173) (lf 1089541) (lf 1089541)) (node (lf 1826967) (lf 9150666030031676768320) (lf 1826967) (lf 1826967)) (node (lf 99740291179273090748661770) (lf 1099000918718709842) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852679251) (lf 118761349333028) (lf 7852679251) (lf 7852679251))) (node (node (lf 9597722763) (lf 1080973872671359048) (lf 9597722763) (lf 9597722763)) (node (lf 11142328850567594852366) (lf 860280996443275272) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 51132995510293) (lf 7453367386077380771848) (lf 51132995510293) (lf 51132995510293)) (node (lf 1153058410315186392) (lf 8117450201319434911804) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 5570207763) (lf 7379562404179991855128) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550600218) (lf 122610043224084) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16913244378) (lf 1044912086343680012) (lf 16913244378) (lf 16913244378)) (lf 1157563659344281792)) (node (node (lf 1269787) (lf 11677564974) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 882810542271004722) (lf 46734412161093) (lf 46734412161093)) (node (lf 66528037642313) (lf 7453367392674450538516) (lf 66528037642313) (lf 66528037642313)) (lf 3506491))) (node (node (node (lf 13221666949) (lf 734172510832263184) (lf 13221666949) (lf 13221666949)) (node (lf 864779649611399312) (lf 1117005965339246668) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 6241755205) (lf 6567671468958578475016) (lf 6241755205) (lf 6241755205)) (node (lf 68727597867123) (lf 8560136018197622521894) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 81000833945388945089052676) (lf 16107724912) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 131954281660560) (lf 1004423672310235144) (lf 131954281660560) (lf 131954281660560)) (node (lf 135804116066455) (lf 972858892767887372) (lf 135804116066455) (lf 135804116066455)) (node (lf 8389566557) (lf 9002920942854914785348) (lf 8389566557) (lf 8389566557))) (node (node (lf 46731190542357) (lf 7896134288639582126104) (lf 46731190542357) (lf 46731190542357)) (node (lf 1548349) (lf 107764957872164) (lf 1548349) (lf 1548349)) (node (lf 942187) (lf 7748542315054057996300) (lf 942187) (lf 942187)) (lf 3375377)) (node (node (lf 51129505521677) (lf 864791189650931766) (lf 51129505521677) (lf 51129505521677)) (node (lf 47834057990151) (lf 122609640030264) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175145161) (lf 990910675210174484) (lf 16175145161) (lf 16175145161)) (lf 3162439))) (node (node (node (lf 13355901063) (lf 878301993364799516) (lf 13355901063) (lf 13355901063)) (node (lf 15503581351) (lf 117661569302606) (lf 15503581351) (lf 15503581351)) (node (lf 13893181585) (lf 74770549080072) (lf 13893181585) (lf 13893181585)) (node (lf 1135043461982863588) (lf 8117414162626811232298) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956875) (lf 102264245534736) (lf 9731956875) (lf 9731956875)) (node (lf 16443220117) (lf 882810539720867852) (lf 16443220117) (lf 16443220117)) (node (lf 1794139) (lf 6272640659568023879692) (lf 1794139) (lf 1794139)) (node (lf 1153060609204125884) (lf 9002956974950468698186) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 5838675991) (lf 819740899189112860) (lf 5838675991) (lf 5838675991)) (node (lf 139100906021021) (lf 860280998456541222) (lf 139100906021021) (lf 139100906021021)) (node (lf 8929278100447367282850) (lf 765693303332306964) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3359007)) (node (node (lf 88521223348365) (lf 138550679928886) (lf 88521223348365) (lf 88521223348365)) (node (lf 40136939708425) (lf 945863686705791044) (lf 40136939708425) (lf 40136939708425)) (node (lf 8389484621) (lf 1044928579017981988) (lf 8389484621) (lf 8389484621)) (lf 3227987)))) (node (node (node (node (lf 1335429) (lf 3211625) (lf 1335429) (lf 1335429)) (node (lf 86441664369572614215221262) (lf 12885524544) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 15638012041) (lf 122610043666506) (lf 15638012041) (lf 15638012041)) (node (lf 16040714415) (lf 118760409694244) (lf 16040714415) (lf 16040714415))) (node (node (lf 13490004101) (lf 13087719478) (lf 13490004101) (lf 13490004101)) (node (lf 4093992997) (lf 12818571300) (lf 4093992997) (lf 4093992997)) (node (lf 1089990970954113218) (lf 882780298319167496) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 13872528070710259515448) (lf 1044942872669356088) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 1187983) (lf 6863008534118911098904) (lf 1187983) (lf 1187983)) (node (lf 1107989974220062870) (lf 1004400583371014164) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1810525) (lf 7305712370893166362636) (lf 1810525) (lf 1810525)) (lf 9445859000902036996286)) (node (node (lf 119307280507029) (lf 117658213859356) (lf 119307280507029) (lf 119307280507029)) (node (lf 12953559201) (lf 891817740988891178) (lf 12953559201) (lf 12953559201)) (node (lf 16040927463) (lf 846758097833099284) (lf 16040927463) (lf 16040927463)) (lf 3162419))) (node (node (node (lf 4630585349) (lf 3424633) (lf 4630585349) (lf 4630585349)) (node (lf 2214830105) (lf 13422395464) (lf 2214830105) (lf 2214830105)) (node (lf 120410416439435) (lf 134154915668084) (lf 120410416439435) (lf 120410416439435)) (node (lf 7718199347) (lf 127557845188644) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476787339) (lf 1597516) (lf 11476787339) (lf 11476787339)) (node (lf 16040452267) (lf 122604673761288) (lf 16040452267) (lf 16040452267)) (node (lf 12618104422856248672326) (lf 972892977360420872) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 8389615675) (lf 8117477222917199183932) (lf 8389615675) (lf 8389615675))) (node (node (lf 10134659219) (lf 105563317338136) (lf 10134659219) (lf 10134659219)) (node (lf 103916399583387) (lf 1098983322371915796) (lf 103916399583387) (lf 103916399583387)) (node (lf 16913244316) (lf 7748479264659274694668) (lf 16913244316) (lf 16913244316)) (lf 3219847)) (node (node (lf 6107389979) (lf 11677630510) (lf 6107389979) (lf 6107389979)) (node (lf 97926681115943859833552900) (lf 1004413779524010034) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 13282196226605860044872) (lf 8560172037099036901396) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3408193))) (node (node (node (lf 2617319431) (lf 837759150552727568) (lf 2617319431) (lf 2617319431)) (node (lf 352291) (lf 136347495596108) (lf 352291) (lf 352291)) (node (lf 1695823) (lf 7305541231908302716936) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 972888581327110182) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 702640716170477700) (lf 6715299469142098378768) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 11289920813158002606098) (lf 860268902083624972) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798002144061472918) (lf 747674506507878412) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 139105067245789) (lf 9002956971651933814852) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 10182981046450943836164) (lf 1134990677303263256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 4094124061) (lf 111063492804644) (lf 4094124061) (lf 4094124061)) (node (lf 1990885) (lf 9002920912068589207564) (lf 1990885) (lf 1990885)) (lf 3522833)) (node (node (lf 51131384569869) (lf 9298023804341949300790) (lf 51131384569869) (lf 51131384569869)) (node (lf 118211393167559) (lf 134153237332024) (lf 118211393167559) (lf 118211393167559)) (node (lf 876619) (lf 9003056024455457079316) (lf 876619) (lf 876619)) (lf 3342663))) (node (node (node (lf 40133852209159) (lf 107212853313564) (lf 40133852209159) (lf 40133852209159)) (node (lf 8486322024707295297670) (lf 981902372551442516) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13826064528) (lf 909801896485879816) (lf 13826064528) (lf 13826064528)) (node (lf 7986667575) (lf 8560172049193664806954) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706443) (lf 109960827043856) (lf 13892706443) (lf 13892706443)) (node (lf 134153036513428) (lf 909832137485139980) (lf 134153036513428) (lf 134153036513428)) (node (lf 104576584825608357357961242) (lf 7305658327697637818380) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 974959) (lf 8560280153176907939914) (lf 974959) (lf 974959))) (node (node (lf 12282175639) (lf 7084387479601361141788) (lf 12282175639) (lf 12282175639)) (node (lf 1135012671898730652) (lf 122606687027238) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7047258181) (lf 891794094777729044) (lf 7047258181) (lf 7047258181)) (lf 3522847)) (node (node (lf 121508719763613) (lf 864793388137316410) (lf 121508719763613) (lf 121508719763613)) (node (lf 119310502125765) (lf 1044942878508122180) (lf 119310502125765) (lf 119310502125765)) (node (lf 925773) (lf 103358120001572) (lf 925773) (lf 925773)) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 1564833) (lf 113262583201856) (lf 1564833) (lf 1564833)) (node (lf 50033081294923) (lf 1099000918181838922) (lf 50033081294923) (lf 50033081294923)) (node (lf 8657969257) (lf 118760543928356) (lf 8657969257) (lf 8657969257))) (node (node (lf 13490135177) (lf 900827140340645946) (lf 13490135177) (lf 13490135177)) (node (lf 352269) (lf 127556167467103) (lf 352269) (lf 352269)) (node (lf 8929206034056095482002) (lf 7231970428395444469768) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905775456473) (lf 990907372917112888) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10805715085) (lf 100065759117336) (lf 10805715085) (lf 10805715085)) (node (lf 66524279136281) (lf 882810540257738772) (lf 66524279136281) (lf 66524279136281)) (node (lf 68725718605901) (lf 9002812825677532119052) (lf 68725718605901) (lf 68725718605901)) (lf 8658034753)) (node (node (lf 119307280490633) (lf 138548935098396) (lf 119307280490633) (lf 119307280490633)) (node (lf 581699) (lf 118760074985514) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 118757188370452) (lf 16040911047) (lf 16040911047)) (lf 3326259))) (node (node (node (lf 2483200005) (lf 3187075) (lf 2483200005) (lf 2483200005)) (node (lf 4362346521) (lf 1117002666804412488) (lf 4362346521) (lf 4362346521)) (node (lf 1053955576127045770) (lf 1098999268176199772) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16443662515) (lf 1099005860212703268) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624500363) (lf 1135020368882270286) (lf 13624500363) (lf 13624500363)) (node (lf 131403384971431) (lf 891817738707189768) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804250415315) (lf 666609713080860684) (lf 135804250415315) (lf 135804250415315)) (node (lf 16980599003) (lf 1044953873423073340) (lf 16980599003) (lf 16980599003))) (node (node (lf 12013723795) (lf 900803493995544600) (lf 12013723795) (lf 12013723795)) (node (lf 138001260109995) (lf 105014769303588) (lf 138001260109995) (lf 138001260109995)) (node (lf 778319) (lf 7305793435686459179020) (lf 778319) (lf 778319)) (lf 3326211)) (node (node (lf 14698127515) (lf 138550143057966) (lf 14698127515) (lf 14698127515)) (node (lf 1026930679425286276) (lf 1004423675128807474) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16712016103) (lf 7748542319452104507412) (lf 16712016103) (lf 16712016103)) (lf 3522881))) (node (node (node (lf 4765048839) (lf 89619861962768) (lf 4765048839) (lf 4765048839)) (node (lf 1466531) (lf 14630469708) (lf 1466531) (lf 1466531)) (node (lf 13893198023) (lf 8559919828922833928200) (lf 13893198023) (lf 13893198023)) (node (lf 13724936103172250566740) (lf 801734195918815274) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 85771571798148) (lf 9150269686876188377104) (lf 85771571798148) (lf 85771571798148)) (node (lf 16308953267) (lf 860278797688422412) (lf 16308953267) (lf 16308953267)) (node (lf 136903762043033) (lf 882782497342259212) (lf 136903762043033) (lf 136903762043033)) (node (lf 141304224719037) (lf 8560280149878373056580) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 10537312403) (lf 131951596797976) (lf 10537312403) (lf 10537312403)) (node (lf 8389140541) (lf 14497079332) (lf 8389140541) (lf 8389140541)) (node (lf 1990887) (lf 9002956940865608237068) (lf 1990887) (lf 1990887)) (lf 3326229)) (node (node (lf 85837127663781805736280076) (lf 100061195894838) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393151111) (lf 1004411581171810364) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 1098969576328445988) (lf 16040943819) (lf 16040943819)) (lf 3293515))) (node (node (node (lf 9740205138888510980100) (lf 1135014318951071772) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 15570616456) (lf 16107044948) (lf 15570616456) (lf 15570616456)) (node (lf 1728595) (lf 1098953083654012936) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 8560280135584721895466) (lf 16712130743) (lf 16712130743))) (node (node (lf 7600842263877932630150) (lf 119856431841296) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 31339772796951) (lf 118760074739724) (lf 31339772796951) (lf 31339772796951)) (node (lf 121510733439131) (lf 9002758782482003574796) (lf 121510733439131) (lf 121510733439131)) (node (lf 2105583) (lf 9003002015344788996178) (lf 2105583) (lf 2105583))) (node (node (lf 12282159239) (lf 105563585773596) (lf 12282159239) (lf 12282159239)) (node (lf 516151) (lf 1004413778718703654) (lf 516151) (lf 516151)) (node (lf 827429) (lf 990873288056274964) (lf 827429) (lf 827429)) (lf 3309861)) (node (node (lf 121508719730829) (lf 109963645616186) (lf 121508719730829) (lf 121508719730829)) (node (lf 15638012103) (lf 909835989198389318) (lf 15638012103) (lf 15638012103)) (node (lf 7584211023) (lf 14495973412) (lf 7584211023) (lf 7584211023)) (lf 3440987))))) (node (node (node (node (node (lf 155655) (lf 3162467) (lf 155655) (lf 155655)) (node (lf 8117414155484147122316) (lf 131953878499386) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 15638012101) (lf 122610043633734) (lf 15638012101) (lf 15638012101)) (node (lf 16175194343) (lf 118759872757796) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731907719) (lf 13087653934) (lf 9731907719) (lf 9731907719)) (node (lf 129205167055019) (lf 131956025983066) (lf 129205167055019) (lf 129205167055019)) (node (lf 50033618214931) (lf 6936741458422261956616) (lf 50033618214931) (lf 50033618214931)) (node (lf 16577650871) (lf 972886383109128242) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224988445433233416) (lf 7084252369413516525592) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 100617327796375) (lf 1044957718492545036) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003407855771) (lf 7305676342096147333132) (lf 138003407855771) (lf 138003407855771)) (lf 2056415)) (node (node (lf 31337759301641) (lf 8043681221830785957916) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564847) (lf 860285396771553322) (lf 1564847) (lf 1564847)) (node (lf 15638241477) (lf 9002758786880050085908) (lf 15638241477) (lf 15638241477)) (lf 3309863))) (node (node (node (lf 1335443) (lf 3482023) (lf 1335443) (lf 1335443)) (node (lf 1826971) (lf 131954281152576) (lf 1826971) (lf 1826971)) (node (lf 50033081278475) (lf 1044950575089516626) (lf 50033081278475) (lf 50033081278475)) (node (lf 1974505) (lf 990902974870536228) (lf 1974505) (lf 1974505))) (node (node (lf 2885804043) (lf 109956263641123) (lf 2885804043) (lf 2885804043)) (node (lf 1433647) (lf 105012487553032) (lf 1433647) (lf 1433647)) (node (lf 46734814781461) (lf 8117414143935113560072) (lf 46734814781461) (lf 46734814781461)) (node (lf 1153058410315284712) (lf 7453367414664683094076) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1319057) (lf 8043618169236979400728) (lf 1319057) (lf 1319057)) (node (lf 1405189058732695576) (lf 945860935041040404) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 68725718556701) (lf 945832893065134092) (lf 68725718556701) (lf 68725718556701)) (lf 17249018097)) (node (node (lf 972861642219094152) (lf 102266258800686) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1663171) (lf 1044957720505810986) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 972880883537641492) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 3506559) (lf 13221568645) (lf 13221568645)) (node (lf 10805780625) (lf 981897974504865868) (lf 10805780625) (lf 10805780625)) (node (lf 6241755211) (lf 630578717038575624) (lf 6241755211) (lf 6241755211)) (node (lf 16309182643) (lf 118758396330022) (lf 16309182643) (lf 16309182643))) (node (node (lf 42333143965709) (lf 14362894422) (lf 42333143965709) (lf 42333143965709)) (node (lf 1581201) (lf 1004418174752014344) (lf 1581201) (lf 1581201)) (node (lf 135804116164807) (lf 7231790286609372577804) (lf 135804116164807) (lf 135804116164807)) (node (lf 16846250171) (lf 972888583340376132) (lf 16846250171) (lf 16846250171))) (node (node (lf 7748434236364146507923) (lf 981868287690899480) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 9224227824150620029082) (lf 14965735460) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 942181) (lf 9002893890470824935436) (lf 942181) (lf 942181)) (lf 3293449)) (node (node (lf 14698373275) (lf 9297996782744185028662) (lf 14698373275) (lf 14698373275)) (node (lf 56630687899719) (lf 108864469516344) (lf 56630687899719) (lf 56630687899719)) (node (lf 15638241481) (lf 8117513229723985657876) (lf 15638241481) (lf 15638241481)) (lf 3260741))) (node (node (node (lf 11208351879) (lf 1135014318145765392) (lf 11208351879) (lf 11208351879)) (node (lf 10847144907794593103878) (lf 1135043453861691468) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 113813078204559) (lf 972858892499451912) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980582645) (lf 7231970447087142141994) (lf 16980582645) (lf 16980582645))) (node (node (lf 3154239499) (lf 819734302656217104) (lf 3154239499) (lf 3154239499)) (node (lf 12685041813) (lf 105012756152332) (lf 12685041813) (lf 12685041813)) (node (lf 1117012018962432152) (lf 990868890009763852) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9445872513900345000124) (lf 1044953874094161990) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 702645114753925252) (lf 95667980976156) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 139101174472891) (lf 127558314950692) (lf 139101174472891) (lf 139101174472891)) (node (lf 1925283) (lf 9003001976861882023948) (lf 1925283) (lf 1925283)) (lf 3391773)) (node (node (lf 103914386186381) (lf 1135007169977679926) (lf 103914386186381) (lf 103914386186381)) (node (lf 8486466157489704943750) (lf 891820491177246788) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1126030764498567338) (lf 945849385739436068) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3490127)))) (node (node (node (node (lf 1106053) (lf 3309923) (lf 1106053) (lf 1106053)) (node (lf 221207) (lf 9150485886046581620800) (lf 221207) (lf 221207)) (node (lf 128106595131529) (lf 1098987173548294214) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040943791) (lf 891820483057057828) (lf 16040943791) (lf 16040943791))) (node (node (lf 84122371432581) (lf 900827140072210486) (lf 84122371432581) (lf 84122371432581)) (node (lf 1053937981793255562) (lf 138555109113976) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 102158438020455122562727954) (lf 8560054936911655288840) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 70926621122665) (lf 945863679390810168) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 79724190736521) (lf 9150287705672744402968) (lf 79724190736521) (lf 79724190736521)) (node (lf 855784546461073558) (lf 1004393986301149204) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 9224371956933029675162) (lf 9002776796880513089548) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 2023615)) (node (node (lf 10330428900450345598996) (lf 113260167282716) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 96718788228421268288241696) (lf 860290894329774122) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7047274567) (lf 8560054943508725055508) (lf 7047274567) (lf 7047274567)) (lf 3457327))) (node (node (node (lf 872488965) (lf 3309941) (lf 872488965) (lf 872488965)) (node (lf 1564815) (lf 9298276011418640646208) (lf 1564815) (lf 1564815)) (node (lf 99740291233316286277107722) (lf 122610312216668) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 7852679219) (lf 990907372917112868) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403029131) (lf 5637767203) (lf 10403029131) (lf 10403029131)) (node (lf 11142328850567594819598) (lf 860285394489851912) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327672045589) (lf 972885280778911752) (lf 64327672045589) (lf 64327672045589)) (node (lf 1153058410180968664) (lf 8560172059089269456956) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 3422740499) (lf 864774696439644184) (lf 3422740499) (lf 3422740499)) (node (lf 103916399648939) (lf 990896931314827284) (lf 103916399648939) (lf 103916399648939)) (node (lf 14832844956) (lf 1098955282677432332) (lf 14832844956) (lf 14832844956)) (lf 3162371)) (node (node (lf 3959660571) (lf 1080959575597350958) (lf 3959660571) (lf 3959660571)) (node (lf 97926090784102505085681668) (lf 1004410480989077554) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 13282196226605860044900) (lf 7748515297854340235284) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3522875))) (node (node (node (lf 882786900221427845) (lf 878297594512916496) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1335331) (lf 117653516222540) (lf 1335331) (lf 1335331)) (node (lf 51132458639373) (lf 630578718380752904) (lf 51132458639373) (lf 51132458639373)) (node (lf 66528306159701) (lf 7305793449980110340134) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86321394720907) (lf 16644595832) (lf 86321394720907) (lf 86321394720907)) (node (lf 1466419) (lf 1044940126038065160) (lf 1466419) (lf 1466419)) (node (lf 9076798002144061571270) (lf 8117234002149041668108) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389566525) (lf 972892981386952772) (lf 8389566525) (lf 8389566525))) (node (node (lf 10182728842672787832836) (lf 963853888913047576) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 4362575931) (lf 122608700391460) (lf 4362575931) (lf 4362575931)) (node (lf 106994141370981130044981282) (lf 972888579582279692) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3440913)) (node (node (lf 33537050976269) (lf 105565330604086) (lf 33537050976269) (lf 33537050976269)) (node (lf 98531217785703672605851654) (lf 14497079352) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16712016073) (lf 1044953870738718740) (lf 16712016073) (lf 16712016073)) (lf 3211591))) (node (node (node (lf 13356032135) (lf 878304192388087836) (lf 13356032135) (lf 13356032135)) (node (lf 12282290311) (lf 131955220676686) (lf 12282290311) (lf 12282290311)) (node (lf 16174932113) (lf 846751500763168776) (lf 16174932113) (lf 16174932113)) (node (lf 2023543) (lf 8560136020396645777450) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 105562780467216) (lf 9731956871) (lf 9731956871)) (node (lf 12617924756) (lf 1004410478438940684) (lf 12617924756) (lf 12617924756)) (node (lf 51133398278219) (lf 747674507715854348) (lf 51133398278219) (lf 51133398278219)) (node (lf 1056891) (lf 990910678834053194) (lf 1056891) (lf 1056891))) (node (node (lf 5838921751) (lf 819740899725983772) (lf 5838921751) (lf 5838921751)) (node (lf 12953559197) (lf 765703202493775910) (lf 12953559197) (lf 12953559197)) (node (lf 1876069) (lf 81367618846740) (lf 1876069) (lf 1876069)) (lf 3408159)) (node (node (lf 121506840682645) (lf 9150666024534118629430) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259986953) (lf 1004418178778546244) (lf 57729259986953) (lf 57729259986953)) (node (lf 876621) (lf 1098971775351734308) (lf 876621) (lf 876621)) (lf 3277139)))) (node (node (node (node (lf 1597573) (lf 3260777) (lf 1597573) (lf 1597573)) (node (lf 1319067) (lf 1080969471202000960) (lf 1319067) (lf 1319067)) (node (lf 128107668906121) (lf 1004423676739420234) (lf 128107668906121) (lf 128107668906121)) (node (lf 8855513644349823500462) (lf 990899676335603748) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10268844169) (lf 1080971125167358006) (lf 10268844169) (lf 10268844169)) (node (lf 2885984269) (lf 122608834625599) (lf 2885984269) (lf 2885984269)) (node (lf 981902380672499858) (lf 118756383064072) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 13872528070710259417144) (lf 118760543928376) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 88520417976457) (lf 7379517368183718068248) (lf 88520417976457) (lf 88520417976457)) (node (lf 9076653868811560468630) (lf 105013293023252) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398294605) (lf 7748434228663000907788) (lf 51133398294605) (lf 51133398294605)) (lf 8658067577)) (node (node (lf 119307280507017) (lf 119857237147676) (lf 119307280507017) (lf 119307280507017)) (node (lf 17248559293) (lf 1004411579963850794) (lf 17248559293) (lf 17248559293)) (node (lf 16577798375) (lf 882786895388934164) (lf 16577798375) (lf 16577798375)) (lf 3195187))) (node (node (node (lf 1409392645) (lf 3449251) (lf 1409392645) (lf 1409392645)) (node (lf 2214830097) (lf 113263120072776) (lf 2214830097) (lf 2214830097)) (node (lf 129206509461643) (lf 134155385634932) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577896691) (lf 134154915053604) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624270987) (lf 131952334995532) (lf 13624270987) (lf 13624270987)) (node (lf 11745419407) (lf 1004406080123928584) (lf 11745419407) (lf 11745419407)) (node (lf 12618104422856248672278) (lf 990910674404868104) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 8255135803) (lf 8560199080687033729084) (lf 8255135803) (lf 8255135803))) (node (node (lf 10403094675) (lf 8855301930079440338968) (lf 10403094675) (lf 10403094675)) (node (lf 138001394393259) (lf 1099000914557960212) (lf 138001394393259) (lf 138001394393259)) (node (lf 1826911) (lf 972880883000770572) (lf 1826911) (lf 1826911)) (lf 3285391)) (node (node (lf 10537361555) (lf 117659421818926) (lf 10537361555) (lf 10537361555)) (node (lf 125907571875973) (lf 945860937054306354) (lf 125907571875973) (lf 125907571875973)) (node (lf 13282196226605860028488) (lf 9002893894868871446548) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3440961))) (node (node (node (lf 4764803079) (lf 878304191582781456) (lf 4764803079) (lf 4764803079)) (node (lf 417827) (lf 138546787287116) (lf 417827) (lf 417827)) (node (lf 61028197556295) (lf 7453115184498247565320) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681428) (lf 972892979373686822) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 79174300680324) (lf 7084234350616960499728) (lf 79174300680324) (lf 79174300680324)) (node (lf 11289920815357025861650) (lf 1004384090159480844) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9076798001593970114710) (lf 765688905285795852) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 139105067245757) (lf 990910678431400004) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10182981046451145187332) (lf 8043744270026546003992) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 8389107771) (lf 122609103093796) (lf 8389107771) (lf 8389107771)) (node (lf 1876163) (lf 972892977628856332) (lf 1876163) (lf 1876163)) (lf 3178773)) (node (node (lf 85835946946058649289785356) (lf 900819986669961270) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 127007486189767) (lf 134155384815672) (lf 127007486189767) (lf 127007486189767)) (node (lf 876587) (lf 765703198936973348) (lf 876587) (lf 876587)) (lf 3162443))) (node (node (node (lf 40133852274697) (lf 10940022812) (lf 40133852274697) (lf 40133852274697)) (node (lf 1368201) (lf 14362001492) (lf 1368201) (lf 1368201)) (node (lf 16107815056) (lf 118756382900232) (lf 16107815056) (lf 16107815056)) (node (lf 16712130803) (lf 8560181056392919564330) (lf 16712130803) (lf 16712130803))) (node (node (lf 11745222791) (lf 9664299024) (lf 11745222791) (lf 11745222791)) (node (lf 16376103060) (lf 1004413776973873164) (lf 16376103060) (lf 16376103060)) (node (lf 104576584825608357357895706) (lf 7748380185467472363532) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 115457138689183988937637950) (lf 9003002010946742485066) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 14429659287) (lf 8855274910680699322396) (lf 14429659287) (lf 14429659287)) (node (lf 1564735) (lf 1004406082137194534) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 909808493555646484) (lf 7047258149) (lf 7047258149)) (lf 3178789)) (node (node (lf 103914386137229) (lf 105565599039546) (lf 103914386137229) (lf 103914386137229)) (node (lf 128106595147973) (lf 1044957722250641476) (lf 128106595147973) (lf 128106595147973)) (node (lf 1024077) (lf 107756703383588) (lf 1024077) (lf 1024077)) (lf 3424599)))) (node (node (node (node (lf 1597575) (lf 3285391) (lf 1597575) (lf 1597575)) (node (lf 1826977) (lf 12885590080) (lf 1826977) (lf 1826977)) (node (lf 58829174317131) (lf 118761350226002) (lf 58829174317131) (lf 58829174317131)) (node (lf 1657395039200723048) (lf 1044943972181000228) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 7379382255801213173892) (lf 12483584058) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 4093943821) (lf 860264503768612872) (lf 4093943821) (lf 4093943821)) (node (lf 51132995625029) (lf 7305757404690416893960) (lf 51132995625029) (lf 51132995625029)) (node (lf 141303956283625) (lf 120960775323704) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 10805715085) (lf 8855256894083166552088) (lf 10805715085) (lf 10805715085)) (node (lf 66524816023577) (lf 1004410478975811604) (lf 66524816023577) (lf 66524816023577)) (node (lf 51133398229021) (lf 846753699786588172) (lf 51133398229021) (lf 51133398229021)) (lf 8657969217)) (node (node (lf 119307817394313) (lf 9150666010240467468316) (lf 119307817394313) (lf 119307817394313)) (node (lf 614467) (lf 122610043404330) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 990873288056438804) (lf 16040911015) (lf 16040911015)) (lf 3424567))) (node (node (node (lf 4630683653) (lf 3219847) (lf 4630683653) (lf 4630683653)) (node (lf 4362346513) (lf 119860189937736) (lf 4362346513) (lf 4362346513)) (node (lf 1053962173196812426) (lf 1099000919389798492) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880275) (lf 6567806593440074252326) (lf 16577880275) (lf 16577880275))) (node (node (lf 7453250302387237781643) (lf 688163) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8781505959233624260750) (lf 1004411577682149384) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 119311441748119) (lf 6124985642184786214924) (lf 119311441748119) (lf 119311441748119)) (node (lf 16980598971) (lf 8560280145480326545468) (lf 16980598971) (lf 16980598971))) (node (node (lf 14161207443) (lf 109961363914776) (lf 14161207443) (lf 14161207443)) (node (lf 138001260109979) (lf 122606955348004) (lf 138001260109979) (lf 138001260109979)) (node (lf 1827035) (lf 7453367388276404027404) (lf 1827035) (lf 1827035)) (lf 3350935)) (node (node (lf 12550627475) (lf 7084387493895012302902) (lf 12550627475) (lf 12550627475)) (node (lf 1026930679425286276) (lf 1044940128856637490) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257865) (lf 972888580119150612) (lf 15638257865) (lf 15638257865)) (lf 3547567))) (node (node (node (lf 9597689991) (lf 927848735286345744) (lf 9597689991) (lf 9597689991)) (node (lf 1315106069256880132) (lf 16107044940) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 16040714443) (lf 9002641686692668473352) (lf 16040714443) (lf 16040714443)) (node (lf 139104933028083) (lf 7231925411090868355114) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1171471) (lf 7379400270195359711248) (lf 1171471) (lf 1171471)) (node (lf 12550824083) (lf 1004393985764278284) (lf 12550824083) (lf 12550824083)) (node (lf 136903761928345) (lf 891789696731217932) (lf 136903761928345) (lf 136903761928345)) (node (lf 141304224522429) (lf 9003002007648207601732) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 86321931657349) (lf 136349643374616) (lf 86321931657349) (lf 86321931657349)) (node (lf 68723839311901) (lf 14967046180) (lf 68723839311901) (lf 68723839311901)) (node (lf 1892547) (lf 990910674673303564) (lf 1892547) (lf 1892547)) (lf 3375385)) (node (node (lf 85837127663780156267462668) (lf 12214435894) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 8486466157489772093634) (lf 945860937725395004) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040943787) (lf 93462246801444) (lf 16040943787) (lf 16040943787)) (lf 3342667))) (node (node (node (lf 9740205143286557491204) (lf 878301994572759086) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1400875) (lf 16643981396) (lf 1400875) (lf 1400875)) (node (lf 50033618231379) (lf 6272640657369000624136) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880279) (lf 9003001993354556440618) (lf 16577880279) (lf 16577880279))) (node (node (lf 1187857) (lf 131951059927056) (lf 1187857) (lf 1187857)) (node (lf 31339772698647) (lf 122610043158540) (lf 31339772698647) (lf 31339772698647)) (node (lf 138003542139083) (lf 6567806579146423091212) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105567) (lf 9003056058540317540434) (lf 2105567) (lf 2105567))) (node (node (lf 14429642887) (lf 9150449837458353291292) (lf 14429642887) (lf 14429642887)) (node (lf 516143) (lf 1004418176765280294) (lf 516143) (lf 516143)) (node (lf 7852564549) (lf 1044916484390027284) (lf 7852564549) (lf 7852564549)) (lf 3326245)) (node (node (lf 6936696433977169445004) (lf 9298059835337991585850) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 13490512009) (lf 1004413780866187334) (lf 13490512009) (lf 13490512009)) (node (lf 7584210991) (lf 120952453529636) (lf 7584210991) (lf 7584210991)) (lf 3490139))))))
set_option maxRecDepth 524288 in
private def p27321 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x85c1044737896204ac0aa425f8aee097a39ac59300ba0f42398c07d08571de4091c83f0e8502ae40a81231d42161c7488f811a521df439d87c91f1a3a2421581231d421614751877d0e761f247c68e890e6e3a0431787770e621f5c3ca85871d220e6c6fe804104a215bc2ac85570aaa154c1da8f931ef6129439a8e9b1d32126c2ea84ed085e002405582d71cca0ca4148473782463a842c38e911f0234a43f7842b8886113474c8e9f03fa10ac7c08d290e6e325c0218f75823603523f7c1231d42161c748858507363a8c7b782e71b391cde0918ea10b0e3a441cd8dfd0082161475185570aa61cdc1f687ee902b048c75085871f0e3a42091c5a90246205413e4f69830a01fa40ac8151bf93d2e0e585329d2f048406b48158ab2154c14c8f751e9639923fac2510eee097a357c6bf0e291aae35786fb0d551fbe74b845d08791d7e128825e8eb31fd4422875e8e6b12c425584a51b3a3a7c74d813b0e691cde2b785570aa60ecc25584a51f0610fa39ac5570aaa12947bc43bb8aae15441ff83e282471cd409185a90b1610241dd473582463a8c2b785590aae154c39a8dfd04a21d64748804700563da46ce803d1f2209dc7238591102a1ddc3bd87310e6e201c3f7839f0baa153a3f7c7ef1d313e46316862f1d3605147404f858d9a12bc32d47ef8fde10fa7b4cdfd0e6a15642ab87591d22011c0158bcf17a20a8c69482a11f0a3a223accf9502463a8c2ab85531f0e1ddc39887eb0eb2010c0228d291b3a111422784b11d323a7c7b4843e8eb33e1c3be873b0f921dec39b87591f2a37f4020839b0e6a048c751856f0ab2155c2a8802b02523e446ce84b10766054c1f483eb030a3a5c04f83e30236117469484451d313e46094877d0e761f243bb87310fd60e6c0918ea30ade04e409d8e811d3618bc252848d076612cc7c84f879f0e37f27cbc0430f013e566fe8041073609440918ea30ade3e5c0228d9d1f2a3dba7cbcdfd0082094439a81231d4615bc2ac855700563e4c7cac7c90e761df412f4f9387363dbc1da8d9d094a04ec74d4f918aae15441f483eb07ca3a5a7c7c24103493e167c481f71e92043c06947358e6a37f401c8d291f1a3e147444f8d854237f27bec33504652076419881c8e6b1cd47be8dfc9f0b018402f800f179e2f447c24f8983e2045c0694f858232034c0f881e704653df60318e4704a63e1240ac2530ade3df239acdfd0e6a1f3614c8e648f03046406b47358aa615640328e970b1e018c72387770e621e04028825304ce0a9c14745498d9e196a091c56f0b1237f4748839b00823dec3e68f890ef21df409187350e76152440a87c907623e2e2f585b09f1337f42c48e911f0f01041288f858ade097a3e6cf7b1bfa1624748804104a215bc2ab855107d20fac1f88e97192e01941f1845d1d321754091825e8857110c2288e99016634a2091c77d0e761f243bb87310f9a37f42c48e9100820e6c2c28ea10ade155c2a9842b1b3a048c1d88443089a114474c8e9f1a5207e402480d50236325c21e845508ba3a5c2c78057079d048e2c48e910b0a3a842ac85570aa22f3c5e883e907d60fc474b8c9700ca0f8c022846500563d240cc8123013d10ae3be873b0f921ddc39887d71bfa1624748804107361614750856f0aae15542a88bcf17a23e1474c8443076a0ec425383e907d60fc474d8e97192e01941f183e509921154232842d085602942768d290936010c08d8143013e035412082329f0b162474885570aa63e1c7c2843e9f0f37f42c48e9100820e6c2c28ea10ade155c2a883b307d20fac1f88e97192e117403283e29f0b129c2568f828fdf1fbc25784a91f073a7c27c8e9a8fdf1fbc4168f690cb61b3474f4f81854637f27bfc68703020c4a7bec25f1bf93dee7ba8dfc9ef33a6c27c849a9eef1f5c41e87c09eeb0a641518e65016234a21ddc02500220eea7b9c02500220efa7b8c199032608ca7b7c57f007e12c41da43c18ad215541e04f6d895204b40aa4f6b8d0e06042694f6989da13e474d83a10c5a04b42474f678ef63d9640f87589ec71a6434f87149ec3012c1de4f5f82da19c40c88f5d8d2e3d6e3b1880510713d6635e850e9eaf02c40694f558d3a1a9438a4f53874e179405e843c9ea30e8c20283bc9e9f0e8c20583be9e9b02c47a5c2b1051d3d2609b813504653cee79d87809e8f150c30a84689e8b0a6c6f546ed9c160a6c6f646eb8dd61be43764f439c060a6c6f1478982ea068239fc73f0f111f4e40187d29e730e8c79c4f41907a1f5a79fc7310f993cf63e68f3b907a204a79cc40507753cde0bb82328f4b1cfc3d24f358e6e1fba799c58f079d3cc639a88148f331cdc3cc47cf8e6a1f3a797c3a307753cb61d183be8f071e0c41f87969e570e8c1e04f25806a00cc017802d1e4233747928ce89e5320fc3c14f278b0e3c961d1840707793c8e1d1858907811f7639d87dc9e4333742c38ce88ea320f43c0417f904e1d420bdc17b02fe00aa78fc17d02f200aa78ec17302e200aa78dc6bd037a143a78cc0e302150e461bc83909e2f096415d828a9e2b086411082049e2709040ba81a89d1b112c2288e8c9e2311447534cb387d60fc46594f0f80ce01ac1194f0d82ea069a785c04b07813c267848f0b005e00cc65e4f0b9e12318401c8c449e1300c401b803d188d3c1e228844d1abd) (q (ReplayFast.packedGroup 6 0x16042a448338a7e3fda416c5391fe9209e2288faa904b00d47d9473b8d761cea40ac39b1f5120161cd8f90900714e440a47ff873a3cca12fc25104bd1efe0218f888e6f00fc39b443184b63d32168c25705a10e4e1bc8392855b0dfc15643d1873e10c21bec39d07a10c161be830484d3094c134426584a60992133c25304cd098e1298262855f0dfc15742a986fe0aa2216c39f08590aae1bf82aa85af095c16b42d384ae0b4a1c7c379071d0e361bc838c87170de41c543b187360ec21dac39b076912361d0848c879f0e741e743d3873a0f4a244c3a1091112461d0849089170e8424544f78a7213da22cc53d08b11db63df876c8f7b1efc3de47af8f7e1eba3c9c7bf0f251d963df87648eab1efc3aa4215900a08523b5c8050ed51f9e40287e68f6320143ff4753900a1d4a3b1c8050ec500363d8800c8eff1ec43bf474b8f621d2a3a4c7b10e911e763d8879c8e73200c39c47f190061fc240fc82710491e3e413878e8fef20dc3fb4811908621023fdc8430ff51ea642187a88e7b211439e47e1908a1f823d3c8450f4d203e40f882c8f43207c3d047d990661f62403c83d100d1cbe41e872e8fd720f43f546f790921bda406c8470ded153e406854e9017202c2a748099012153a403c8070a9d1dd6408854e8ee7203c2a742158ee608523b8c77104291db63ba82148e7b1db410a400d8e7a003239cc73900191cce399800c8e5f1cbc0065025809a3caa196c37b065913d629c84f4896b14ec25a44b78a7612da25cc53b0971116e29e845a885f0e7c217448f8742123a806c25b20193fbe1c18fee877f0e8c1df4f598a7e3d627e4c3811f913c2e1d18f0a9fcb096c7f24fcd87063f327edc3a91fb53e361d38f8c9f33191c7cc47ef874e1fba7b7c39b1edd0eee03283ba9d370e9c74d4735873a1cd21e0c04b078108261d182089ec30e8c7b0502380963d427a7c5871e9d3c6e2958f1aa043013479c42bf870e0afa234c54308d10a2e12d828a851f096c147428d84b60a32285c53f0a150ee61d183b888830e9c220443b874e10ea21cc3a708710c461c28310862b0e1418a4317870a0c5a24ac3a909290d2e1c1834a868b0e0c1a2434387060d0a13ac25904e90a4612d82909e2f02d478b449d8752127224bc3a9092d0f961d283e489af150426b44d58a821352269c54109a50c3e1c2830e86270e1418942e584ba0b92149c25b05250f9e1d283e687c70e941f143df874a0f7a1f0c3a507c110f61d3843c887f0e9c21f449b8752126a267c541099d13462a084d087330e041cc45138a7e144a287c53f0a1d143629f850c8a2314fc2885005874a40127f4c4db1fd13f4e1d48fd29f77096c7dd4f6b8a823daa7bfc3851efd3c9e0258f26a03f01347914fa182560b547d081548ec320dc3b0501d89fa08ca3b7c76f04293ff67fe8e5aa03700fc1d947f9900a1fe23cfc8370f3d40660338232a02f404432c50158cb2404e1d990118f9220ba807c12b1409403615980b5051d402e312882ea013168c2cd86a6a00f018c0378418a00b01bc2d283e6a007097435f86b905c903de07b80f300550ece1cd83b2a0030e1433e817506253ffe7ff84a9094a36c27ffcdc509623b3a24cc3a909313ff672884b11b093fa60bb8fe89ff708e41a881af03b53b462548ed09ff312c42548ed29fef071407682329feb06d435b847f09e93fce04c8ff1848e06827f7c6bf06893f2e7e58e131ae6128c70b43bf808e0efa7f6c54109c13fae30386050ad93e9e1c28175061d20d641b88349aab110c2288d549dfb374c76f84a71df928161cd803f02a63e9c1d944998c8e12624bcca0512fe0d3c4bc4fe98a821a0c1ec84d49fcf2cdc61684a717f512660a284989fcb0e9c2f2856c9fc701247ab434787060d1a7f0c217044206827efc21f045a06827eeca21048208841014fdb8276126a7ecce2d093e38527ebc54109c93f56172802b050a070c1a44fd38a7e150424a4fd18b46167c38a42d584ae0b52510c241034128161aa835b13f1264e4c98a0506a228827e7c3a9027612627e6c6bf068d3f2e7e58d79093e35f27e5c4ad094e38ba39dc7230e753f2639283989f8f0ea424c4fc58b1e015c2d9807f1f8720643a3c8030e8d3f0612381a89f7f0e04124837107310d261c183489f7b0e0c35f8348840b06ec1024fbb8bca02f41484fb98aea16ca7dbc6130c1e15b21d7c39b075d3ed620c846307cd23ce47980c513053ec67d88ed907de3b0a7d8c3f107da3b9a7d7cfaf1f62110c6a14fb387e215d41d94fb1888e3ebe6a8844d1a7d3eb638186f90d593eae01d8fa98af60ed23e4c8030f911d6e10b822103511896401875a8c43189431087149f4f1f2c3aec7b10eb93e9639286e89f4717fc1bf80e305593e863ca87569f3f3a8c39087149f3b0e942a1854107cd1e5641e87949f3717cc2fa8a62835715f42bc8e1a834f069c10c81aa9f33051424e430386fa0c0a7cac035076201ec7c9c1230f853e4601a83b09f1b02cc21d4f878a8205ec01581b704653e0e3d9878b908a1e2a3b3c8430ecd3e061248f7982ee06a2751c6bb0d7215b206ec5dd0c2d036606c801101b93a6e059843c9d030844084483f8d7a14ac3744815836213da3f7c0b3087d1f5e0248f4900551d0e1c186c70e77181438a43bd8a7e0e0c3648714841301341de4207840e) (ReplayFast.packedGroup 6 0x11542598185089a446c5ae8b6109f22d6427286350d16201c40990d89f5300d41f7877d0f92201422884431f5108be2c783ef00ae448c389822f006644bc12f82990efa1de45c887471e6244b403e85b108d203fc30c8476a25f44d41f7912f100944d6019858f07de015c1c383810f961f0c3a48f3100fa16c407f8619059944be01984510886097c7d4c58f07de015c3bb877d0ef23cfc3a38f310ffe01fc03e85b10476039430d8fa8a25b0e0c1c391278bca02f414951258f9630c63bf825e8bfb3cc43ff837d0c6a18cc318807f0b6216cc2fe90b90e362e663fc880c81472b748918383070a0e1c05185510ade154c2aa85870b1209d402880190036018c149912d225e2e645b4829917512e661c1838505ca0e1c1498b9916820a645c34c058ebe449c2464b99980a2e642028c3097330e74317825707d20e0c1c382930b1e449479f880722621ffc22a85d5087a2e62892c777224a44ce019825ea263163c1ce8ac8a25f2b740518387070a154413a800f1e5d44b6553905f85322ab2595d05d0b612b262eb88069297003c79640a381462b7488282771591028e0518701070a1c3c1c08073220a0ee4203905f204a2cac3568bcf031624bc48c831b129544ae4a58a1994322782894c0131e55438e2ad843c94330c6418e8a18a0bf08ac10e90250345028e0518adc91af15dc82f825e8e671f3c39948d591aa0c6c46b4c05880a30125dbc12b21c5028e8918383070a0e1c79583b9001e0044009802d009a011c02582750ab615742c68293080a2bf460280a316160a5c58840a3973a0e740518bb71591449e3f8877c976f0fa45db9125880a2d725dbc05707060e141728251224a3cfc397837d025a04ac2598fc7176d44963a080c900f9448e1c28387224316940378274a23f2f3c61a86911861447601e818b21c5446e1c28387087210ec88cc55b003209d288bc09f222b006406a51138082160c888d0490769443e3bf875ea21b41ec0ed510b8c4e11ca884c5872049441e27c87eea20b10141dc4b6d89762ce603283e495bb2ce456e829916d9440e0fe8374a20310241df50ff8dc20dd287ec4f90a5926862c48f0a92230e141c3838113420c7448850fb8ea6042a56ecb3921ce2b7287cc407077143de27c852ea1eb18ec33650f3881643c62c383b8a1df0e0c1c290ed828a191c1724f4f809a3d3a516ca2d063a2742875c387070243a631382cc8def1e4c37b50e787060e1c872500b82a6402c32c50e581620a2a871c1531ece097a870c3ef0b1e015c1be50df8b120efa86ec03d02a63d9c3af50dba1a209f286cc3eb0b1e3ee286bc38707020b3286ac4bb0802434e2cc83e4a1a31624867c40d077d4336092809ea19301142c4840d1e592b761518adc881f103c86450cb8c5e1962864c587077d431e31d8fdaa07308fc81c46418c8a1902832c0eb20c943162288db0a18700cc2c090c180fe42fe215875e875f015401a807f1f260eba85ec1c70d92143a076c0ed01de00aa047c1b9036e023c042802aa1773f141c950b982da19c425b4f9b9e3e00ac16d83128faf02c412d87d6860b0c740b5867306092a367cd8a8d0bee297a0eac1d303aa333285bc18109ad42d60db81fea1673ebc22584511d9104fe0a1813f046542c623484729e0f3c1c76b50af881241fa856c1bb06d207fa855c383037608ca854c1bb0691429e03b9072a14b09147e450a384d60afa850c34f206f0a0481b509f8ba209f284ed083076141c61b69070a13706ec7e650998f161ecc1c94e81846e1d4c3b58e808ee31dc408450978086034a7c8cf9103ad425602a8268a12701dc0c850918bc60a42847c045013d42360bc830ea117060426a504f87520e9c28647e5a09e1f92844c76d0fd1421e0e08232a10b1ea43c650838b66420679887c2a0c70e0c831507f808e3cba83ec5a107c91dbe147828b0bca1dba7d4cfa908b107660a681d883bb0e440ee907b8ed61eea83cc0e5021141de82383b2a0eb06dc0dc802aa0e705ac0c847fb8c763f3a3b8c17f0ee11f8e3fd87e2a0e306ec7de506f8df61c0c374506d8e320d7482a506b8e320d4c81c50698fc2116233fc67f0e29419e20e90658c061162831c6c3068e19063208714a0c3180c156505f8b6641767988778a0b71b1c1a45059835e0d440ee502f86be40ba7d4cfa90211415e0718108865b06bc35a832c9e6f150479b5055847e032481c505382be0564015505185020cb2827c7f70971413603b810a9f4703147d1504b80963cba824c75f208f1dfc3e54fa381c60a040848fa30f161d32822c22903411ade35b841d09ed410e075845aa0831b24289503f82ea0c4a81ec0e3207140ee02480d4a0730e447e2810885c71b0c0df82e306951dbe0e385108ecf1d9c3b75037836a1adc1964d098546342281ac21b0452068a819c175062940c6147834a9d033a040ee502f8e320e42816c4c100320f92815c1bd0a2140a62d283e4a04f1e2c1565015838e1b242884ff78eca20027fac2391fab1c7c1c84fc58ea61eea7d9c81f0c3d3eae35e85108ddf1bbc1c84fa98fc21d327cac603055d3e46086876982fe1da27c4c22903513e163e487729e9b017c03082328e731ce43b94f33842a2032424c57f2029211e63084a918f9211612e8fd4908715fc3fa484187de3f1241ec39b1f2915e62bc8f84906f))) (q (q (ReplayFast.packedGroup 6 0x97c3bb877d0ef61de43a888070f92203c79887810bd2193c02a83f104d20c0c13345e9814616442f48f8b0761193e5628ad10c9e2a8e25286588f032be4584878115cd17a61f585a9173617a4348911f15462f1a2f4c0a30b2216bc2f486549737303c61a8aa380ca2f9a3c0c4a50c371a4432c4421852a43bc1c1838508422c9c56a861b094a2cd431e82e5002600848a2878115452c5e2d4826100e609f230dc0410736186c5518803a24a209230dc383070a010c30d8b350c7a0b9401087808c3743bc593862d0082097c3bd880f0cb21a4458b4421852a01041cd80a30b2243bc1298383070a097c3bb877d0ef618943e4880f0c3612c47b7882507660fa41f58b9b08422b1460080430236019404f818502a62f2c094869105ca18ac32c44218fd604b43168f6d02a6201c246848f0cb2196c11a816d08421acc28f88030d223fdc0c84b9b8fd6028c1298af9153e2bc4096862d00ca201c246848f096610841f0845d15e9186e020825f0efa1f24312839b21de0e0c1c2861b15f22c2409684a70c7a20941d9815305ca2a7c1f481850026006c866461b8082097c3be87c90c4a186c873839b21de0e0c1c28b9b175204b4253863d02aa209417281cb155a004c0108f748c370104051825f21de186c88d801300422f2c3c08ac500aa0fc412a4ac983962b2230dc77d0c4a028c2c88383070a04b425381550396186c1728ac98026008409080d48c3718ac1cd80a304a62b243bb429595da186c12f803d163a439c17382948c372bb41c383810efa1de43128f31228a2ae430d8619228d186e8778bed014616441c183850b6216bc1f4861b17f20bac31e8b1d05ca00f4010801b025a010c08c809f030a053c0e59096a28f0464166514580e616a48a1c0a304c209f2181c7791e621df43a3807d00fe16cc071823b02d60c74339810906061e7c3a7514189de10ba89fc0a5085944f689e8035005e2bb289ecab900762a7a89dcae1225a2bd2823c58f0b61018e0318bbe97ab18ec7e34bab97aa0bac5d54add8ebe411c1d840a395ba09e40515139808200d45534a0f93920c7450751378ac60a4a89ac6a30ba144c6096911b87060e1487782e50c7a30aa88cc12b025a2d048778b58a0ef3e4c1d9505d83f20352824c03507663e4c03e500f806a1f2c3e187491e6201fc18e8fb89f0b0e0c1c28387045f0a3488c828a8147028c1178f850aee15d45a64f8597ea160c5b2422f814608bc56e4c3985ee302c178429597220a545ec4c19852a2e42605c383070a2ff609c82e497cf046c5dfc045033a104c04f4bb19eb6063a5cac6190b612b060ce81f902cd2af64078658956713e424a4aaf8962403a421c68b0bfb01042fe875e904f015c03f464f95a21a445594255807a062c860422f845e448c12a8be717ea2d342c7827715720fbc019875f0ef23cc42d9861b8d222f0a2f5d05d0b5d0956117912304aa18bc5fe85eb16a2186c891913722722b042eb912d172917f63bc8f3121b117ae5fe862f0bd609dc5538a950b1e095c1cd83770bfa2d548968b3d0bae446c3b94255873608bc891825518162d945df804121de309c31684a50ebe1df43bd87c9101e0ecc40a8827106e0fb42268443160a2f8c5678c391832010c08d80b303fa035212ac39b224609545a88bb104a201048778c010c5a12943af87770efa1dec3e4880f104a205432d8abd0bda201a12ac255155d18c683b875e84ab43bc1f5858f07360e0c1c283870bd62d6431684a50c6209d42ad855d05ca008409c829316162cf401f82550bae3e141d9463187360e0c1c283870032006c03182e5154e158c41282930f822cf412a91308bd7010412883eb0b1e0e6c3af88430efa1de43e48f3107660ec486c85b10c9e17ac403422fa2460e0c1c2822f209244d455786310036018c172863d17f2303c5688b69225f00d45d6cfa90ebd18c6557863122752c8602b818b00fd18c61c18385070e09d42ae82e5027243bc891863116a23004590804104be129c83b463187060e141c382750aba0b9409c81290ab643bc5d68b591616129c5028b45031618c25d6c04104be3ea48974aafa2462eb45d88b410082097c7d48277155d44ee5fc8b4d175a0a841748bd8a26b448c89a8be707de44ea89ad12307d60fc489a504996ca31045df82e905422f8a117c22f17ea2ff65b28277159e448c60583ed00822ff460c84432092201282fc0b105252ff68968299174908be117905f17f944ee13b8ab8a0bf44dc82f8ac184ee2b0282fd12d04ee417a89cc04107362af412b8c310ee944de20d9136957b448c1c283870b1a163c13a8063157944de38483830e260e141c3912f0ab6179c13a8019051544d613b8abca25f0e0c1c38299051a09dc5564bfd845e18c613b8aa6845f448c1178be716a2186e02083f10c362ff422191250761186e891912d05322e52117c377045e2d3454a85fd0c362d522fec0350b1e0fbc02b839d04ae110c2ea83b10f821f2c3e18f3f100e1d242fe461b806a2a542c783ef00ae0e7412b8377225a2cf42eb911b10321dcc2d885b30c5618d431986310e36186c5ac880d0ff244bc1d887c10f963cfc3a4837d217201fa897c385070e11342288b6115b213e4059849b087e006c2ad8274a23744b459e85d7006a163c1f78057073a095c3e987470f921ffc1be807f100a) (ReplayFast.packedGroup 6 0xbec1c18385070204c45a482ef05e20b3c3338b59138a274c24f835116c207e44b942cf96820bbc16782f082631b2c3688b5906e61dc417681308ee3193c5a080a305f62da4179857f0c5e1954024813b1062059c3d2818506491b46252849f16d21b845b0464f9682028c17d864f030a0c7c488838507020e0c4df90e705022cf2327c68b026201245a080a305f6193c5b4862f094a12ac5ac8b5d16c204ec0fc8167033a2a9c89c805521ce2cf4368807901fe0362368c0a305f61d043a8879504c60a04169464f859e2d6424f8b6103f21b441768b490ee20cac59e864f0f03154c2b1866c8ee30e0c1c28381137e271c1af89688da31b845a490e705362cf2167c7090e02089409d863b09360b3c5b08511225a2cf436882ed0dd11b461c1838505da2d24368832b138d0b3e31d813b093607e427c8b5505da110c5a48383070a0e044b689cb06a22702098cb0b096212b45b48b6102621b84177413187060e0488182ee825f15ec5a080a305f62b641c1838507020b3c585812f030a27344e1831f13ca04c4176866716920d4c4f341319682028c17d804916d20bc4317865903ee20ac0b3879502520b52097c0a305f62b6454a8781026204bc0908377070a0e1c1c089a3139a239c071823f0ee11e065858ad90242028c17d8383070a0e1c1c0878116d218bc16a87951056196c4d188e7139a270c071823f20d51e061c183850702273448d89c305da05845a4835112dd0b3e5a080a305f62b640a4812b007e1e045ac8121059e054c3ab8f650f2a1f1c16a83b50c5611342218b6116aa13e424d883703fa0bba167c03f01460bec56c818b154e010c16780a300a201945a8859304f62d941f583b304d21cfe39f87ca859f0b3c2098b5c8fdf09942a582d48f0300fc09580a305f618d416a879b0c4a1f240aa81530766072c0c2818b07d22a9c0abc11b157102a61c1838501522b640ab8b690c7a0b94181c01300423a5a167c1850316027c5534157815243bc5ac862d02ae2b645a684a5059e302c5858383070a0b94009812900421fbc32d86cb07020c0c2bc87808fdf00fc252882f0c4a05540e580da8d9f07e406d42cf8ac6193c59e82cf22321b3a167c5630c9e2cf416786cf96160b9c14d8b48859f158c8778b59094a18b4167882f0cb61b2c36742cf8c5a0b3a367c38307021b3c3668781969215268818b6089ef0ff42e842cf894e1fc43e4848f1ede13b422187ef16a90a560c583f11409055e054857b169902a62be90ef07060e1414a82cf09ee01042a4815715f22b5409684a701522c2431e82e515ce004c00d875f0efa18943e48153076606140c583e9013e2a7a054c4f7059e0a542a4815715aa43bc57c84a7025a2a44020862d0ebe02a43be877b0c4a203c4e44157a1de1e040ab8c27163a129c0968a9d00821d7c054877d0c4a1f240a98155076606140c581cb07d22ae45674b1da1de309c253812d00820e0c1c28c410c7a0b945e9801300361d7c3be86250f92054c1d9818503160fa404f8ace958b1f2c3bf8ac180821d7a0abd0ef02ae129c60f86e788221b9a0abc04121de2b043af877d0c4a1f241d983e901b2072c7b68157179606140c58ac51637010c568c09f1593006406b4ac180822b043af877d0c4a05540e580d89573010c88b48378026008406a4781a1de2c9c020878116361d7c3bd880f15722cd4252862d106d2ae61c183850c7a274617288398042004c06b4781a1de0ba45938041166a12943af877d0f920ed406c844d03fa2cba2a4c2cf0a92048456a454981461e0407f84f700820a54877875f0efa1dec3128747101e152441c89d11572129c08c8ac49573028c02080ff0ebe1df43a385490c4a2ae2560c12922612ae6020811921de0e0c1c28ac515a204b431e815515920b924e8d0ef09620464562812d0c5a27260a98659070a0e0418e831f139920e6051804101fe1d7c3be87470a922c1413d8a9e8f03048457344f7859e0a545fa8aed163a1e0487540a98ebe18b4254812d0742028c12983770eee1df43bd87eb0c4a203c246848f1eda054c32c865b0ce205b43598521036208d438b86971ebe20e402a87b1042a1cbc05484f68f0303fc01e80a317861d7c3be87470a92046455c454980aa062c03c4303895218b42a442cf852a302c2b182e7059e2bb45ec864f18310b3e02082cf221e20c2167c04118161554315855d05d643bc1678b0515f22c2425286590ebe1a2c3be87c90f020eca167c2e7181604e417590ef059e0c0c4e489d104f62f8a4e8c62b106d272613d8c408c9f0e0c1c3905e860701241818c2b093e30d45608c3c8607012425284ab183e2b0461142cf85ce302c2aa862b0aba04e417590ef059e193c18184a50caa1b3c5ef43038146193c181805500821d7c3be874700923104615849f187a07e40b3818500f201fc07f83e90dcf189c23d464f80821d7c3be87c9076619641f48c410c9e172c2e6c12108f50b3e345804900820e141738c0b0aaa157409c82eb21de028c384870107021d7c3be87470f92450c3c083b307620b3c181805500fe061418e831f02ce27240fc85cd0dce27442f889d48f030fa42f4464f87d2028c130827d0bd3189c2e8442180aa01fa181cac5094a2b42167d0ef059e2eac2528bca852b43bc16780a304a6164414a839b008210841758c0b0c56)) (q (ReplayFast.packedGroup 6 0x1cce09f8fc68ca70ca4148456f80ba099a2a7c0a508924502285c32f1f7512263f8879a878f11f428a83c689071af428543c78a1613bc2248a50876f179421f400d8096011c026802d0022003c1d58589076e161c00683c70952120c42382a318bd120e0078011005a0f1c24484a90ade33ac2a9812d05320a846878d3b05220ca419784831a3912260078011005a0f1c2548757025a154c151829d054a37bc7068291051e0ca419782a7056237cc6ee86350b22015413387850f320b5a241c6350e7a0b5a1e3c3c713450f2627584890e4e1c521e3c3c90aa615bc2a883c70906153a2f6c2a31b01153e2a982a31aee10f422a8d7b0a9e11544098f3f138611746ba454f8ade24446ba83ef00ae270c06187d50d161d247b484ea89db14b40de8534892314b429a81bd0a251226275867b09c5120e1d085d508960a8c6c0862d094235f424187db0fba1f6479a84891aea0f9425985d5074212443b985911ad60a746b682b1051d1246005849109da1ce41528d708913163c1f788a71015120e22585d5014a0e842a7842f08aa11fc24183e31aea163c1f7805706fa229c39943c78aa617b2006c553005a004400783c7001a0f2424485ed997a097c3bb87510532330414782a7056232fc2d5c59100aa099a244c5530ade15441d082a31b0218b42f68d7507c60f944888455096635dc2ea844b0a9e28c445787db0fba203c79a8773091216ac27684ef0ca635f4365852c8bdb18b41d0858f07de22a4518844b1aee10fc21e84ed08aa270c3e887cf101e3cd440484890bda12cc3298d7b0d16138239cc52d06e614ba2a7c0a50baa27021e4cc6105463112006c5530ade15440168011001e04b4006862d0fbe153c62383c90fe61fac3ae882b0c5a3db432d857903961b2c29a8c7887930e84246848f096613b41f2843f18e631d42c780a50baa112c51888af07921ce22a7c62d025a0e8412882a3105e123424784b309da0f9421f8c5518ae163c2ea84ef0a9e316c4078f650cb63db43658f4a905f30c43f947df8ade20bc3ef49c38b1e0fbc02b83ce905f1544151862d025a270c415882f0fd618942468f6d02a612cc4e4818b07ca0fbc6fc49c38aa215bc151862d025a154c32c868b0d22270c3f9875d02a6061427580aa9393032c51849c38c5a04b4246848f096613b41f2843f09c2389470e844b07de28c23efc62d025a1f7c3af87770efa1dec3f58625101e12342478f6d02a6196c32c84b309da072c0c286cb0a421a2c29984e71abd1f7e3ef862d106219643488cd88fbf04b43ae815303163362245c6bf0dc901d62c89094801b003403a8c5e8187163c1f785b280eb04b4675911d1a5d003600682a318f9003600682a31c6d003609685530aa200b4008800f07420a8c03a844b1c5610fc21e891109da1154710858f07de015c1e788a90faa1f443ae800d1e6a030c2458151096606142714075825a0e8451888af07de38841f1845d08aa38ac05285d5085a1f7c3ae800d00ea054a4e0c44b08590f1e4d183c70eaf38f41518d68878f0f1c211ce35054635821e3c02d0022003c316812d0aa615bc2a883a113823c8462e825113921d5c4e1848d091e12cc27683e5087e352c6a9842314620f1c270868b0baa2af42a749c9825a015c6a583e5096630124e1d10f0fe51d5e128862d025a0e84397800d0eae20ac3f981530cb212340c289c293830a8c63d862d025a270424687f30fd61d744158f6d0cb615e40e586cb0a6a38e24e0c2a30c5a04b41d084b307ca387c02b89c9146222bc1e389c1091e13b421f8e29014a175439c49c18fe61fac3ae882b02a619640c289c0939304b42258e29087e13b4271848f030a1fcc4e3c75d02a5270e25989c18d16139a4d1cd7f054633424b7c451076125b638186fb12d319ac372491b8d0e42da488c5530aa211741f188e7803210f23f7c0390066314a39ec73d0ebd1e0e15082ed15d51b462c18ac082af055c36847758b0218bc3af82d50e7b1e543bb42658e7a1ddc3af85470a8a0b543c182648e7b1d443ca87ee8da3029c141caed21ce0a645c841578a92029c05480a30082160c0ab8ae515aa04ac1418ae115ce0bec3af87770ea21e5416a854b0c5618d41348af900a2015402e8a9f15e22bf41c18387080612ec1f28fc70ab60084149428385062b9c05182fb0da1153681783d18e7a1eca141c12b0b06010425384ad09622be45808afd161218ec57380a305f61d7c3bb87510f2a3d0416a82d10a9a152c13282690506014402a805d153e2bc420184bb07c2125422a84ed09f20f4457a415782ae0a643ba47bd83fa1e920eec23903b91e9609080d88eeb439c1c18381162212b42588ba1175207f487f4157a1ce160c020839b05322e1c588812b0eea2edc3af81850efa18943e48155076620940e583e902ae2ab23bad0e7170e2e945c5812b0b0601043af877d0c4a09ec0a9818b15591dc62c18ac48da30e0c1c2838713860a044d1464f826618d42474549814e1524575829921ce2e3a2a4c2a1014d0c9617d8324859f1ef441d413185ae1e743ba412f8d2a20ec3de8392814f02a45a6812f1689016612980a700b20032097cad9025e0b3c09883830702193c58584ad0a91193e1c1838103ee0dd2167c1311682028c17d8383070a0e045a490e7167a0cac4df835d138d04c63278b410146) (ReplayFast.packedGroup 6 0x14e2428c148017121c1e680030fbe202c005839b0aea00ec22781cd00a6304c60e849f0c5a0ed43e08075100e09445ab40758a82150c2c8858f16fa40145ff4053889e00ec00185750736202c2a085370a8602942a78a99185a1f7425583f1104a014c3e087cb0f863cfc3a88f410e921d2c798842f085a03342788101180640145bf859100aa01d413383af0b6616c433985ff02d61a3c27941018b1e015c22b81008a9f113c01d849f0a9e3ddc1da47dd800615d44058541185a2b1c255819d091e0ed460187c31e62104c27487db8d1643620e6c80b039a1754609410186fa16cc03f868d0d1e2e6485c405387e215d40298100839b121c1e687db0015040608090488207422422c40cd889e00ec0e6810301991f6e227849f14a5123e2a08543129d002e405800317d62fec5f785730c5a128440085d509de0e7c2a787db0fba3cd43b9800b091d20062a085430b22163c3fecb79200a2fa23efc7df17e113ce27984f11e651f7e1e68487000615d401d87df12b61f2c3bf825f16bd1fce565805707d615d42a1847501fe41223f6c5410a862e048028c068fbf12ac61b47af8a82150c5c290051821121e1e684868f3f049423c4487890e00e45b14487982e02941cf8c3f0006112c617880b184a15cc2a0853f20421db45f98acd094a0fc44028a4f14a222bc24387c0890b1bfc3868a94884f1a9c7f643cd8006121480f83cd084d121e243872f0f3e302402b8c2f0eda2b323cfc0510a82150c80283e117060ffc02a8acc884f0a8c5b143cd884e1c1c3cf87af07991f6629f851b14b90f363fb8c21007615d4224876d158e0fc41d883cd0f891ebe24f83c68f3f0a8c5a7476d8a82067420984e2879b1f641e6464f856209d2319d0d11fbe0c12242cb2516621fdc59484ef089214fc52e442785462d5a1e6c5d50a9e0a8c5ad40a18a7e150c7c64003800630ca002c9a1043e089c29f901f0fe5000e001863317ed000e00287f7185214fc00188a9093e2ccc61d80a117ca1b843ef40a185422d9a001c0a11346000a050c58316cd000e619876d00060ecc05087c0879701742c983ce814300142a087f718520e8429f854314f229dc53588bf090e12140508c0d200a100c13e40a18a7e150c1e683cb0e5e201c05084270ba6110460d4003800606142a0864e8edb000c0c2854107d2193e2718c328c67000c0c2830489eb150c202847f824211d2182c54106090d662a0853f092e3f4c00d855d1f390cb623a82cb08e50c1620284e282a3405c1da40598c5e1d742bf839b0e6e04ac32d8659046a06c431982d705aa148427a835902d61ff4400879f0f5e1db418280590659001600181850dfe1c344ac4003939a306c2ea847f17ee110c0a88c3b157a30a4277849f0006193c621862d091e0024002842f1eee2052327cabd1852054461d89cd183613bc23f8bf7093e000c3278bc1155a0bac5994003888617543f68f350fb21f1c217800310292ab623f8bf702a230ec55e8c29093e273460d8443007e04b45564abd82a230ec4e68c1b08fe2fdc22185410a7e0ea47cc8bc110162ccc01f84ad02562ab64e38814908f154c1484151939a306c23f8bf70886211c38386ff0a7e14b429781cb155a2c1c0fc81fd16661b9401f88a90fee20545288c290f96121c3ae8150955b14fc297847f17ee273460d8443054a2f940fd8b331152294a54ec7070dfe14fc296852f03fa1b9223fc47f0dfe1c346198a958d4e2a7253dc4ef0d9a29ea23fc58908fe30cc8678a951fbd2a762028fec952b1624548c04d1ea129d622283b494d3150429f8543087610e401085630939271e4e387ca94b707ec29749578a7e150c05e85e50881251e3708530924f14fc297447f924e211c38386ff0a7e14bc2968957128e250c23f8c291fa618ec4f3c3730dc9255e29f852d0a5e1c1c37f895717ee279460d844b160e07f44d086e493cb14fc2a1843b087200442a98f2a93a7150429f87ea92b7113c1da49278dfe1c3449389598d4e27924a8c313062a0b74499c2710ad9249e61d853f124e24cc48689590a422582499c5411265249e61d87070dfe150410f822713ce2f941cc820305d60d1c49389338cce274a493c53f12a224cc493835312b5279e29f837312b225464b0851912a127962a089d389ca30ca4e6c53f0a863e347a98b07053a2e9a4a2c0eb20c1211e2a0853f128a211c61d8a830a2e296a4e4c6670a61253e2018670908f25144a7884693831c1c37f81fb203e1b924a7c94f17ee270429f81610a5d253e116821f139125161168541043e253c4a28bf7139342bc7ef9021035125164e48c1b0a82251452749c98a7e150453a854314d2107452749c191522cca4d1c04116cd255e4a28443183525360fc80d8928b14fc2a18f8d08a22c1a454c4b1094e310c3fb8c28908f150c2a0894d0a7e255c4a28847083a2c1c60d829d1ea62e9a453cfb30f71211e2a18541129a14fc4ab8f8d128a107460d482f87e20fbc5f88c0710570f841ef800f0aa23cb2405c5410a7e1fc23fbc63b1fa51fce0ff852e8fe304ec24b47eb87523e623efc1fb0a611f46579900515bd19c603283e0897319c40b6871d063e0e4c3db87610fee20d40c884b907de1a5a3e7c6c9038e0d22319c6330d6a0b5a3cdc06f20511d5e1b58fcc8e7b1c9c35646af8e461aba39cd0810b61)))) (q (q (q (ReplayFast.packedGroup 6 0x2b1c7ef83a08a6f052c2538b4e875f15c455d803102923f7c5e283a19fae062c3458840829703841d785551fa616241d08a9d215e052a1d7d10101c2150429f8f0b029644a424b414b8292052c56384a915a618cc565414b82923c244f2814b16b612a45b5863316bd052e02b83ef073a15dc0a590bf104d052e2bb825100ea06140a5875f0eee1de43978f310b661a2c7eb8c15014a2bfa1d0c3a1187e12a461243a1895e128c616429580622c820e6c6ff0a821c347ef85d881c303842a08543075d03862d480e100b60734405832a839b16a4070800b0a9e176c3a580330aee094403a83a1039a1ebc316829516f614dc2ebc8070fe914de2e984f30a6e2ffa14ac5410a86401414a43c18ba617542798b7c839b0e8407085a900b6073480f83c0839b03840e685db0e9600cc401449d82423f8a14ac5a901c2016c005854f00920a641508b71052a04840fb8f56878315042a187fc839b16a4005854f00b6150429f854310160cac0e6900507822fa424f810118110f062d4800b0a9e016c405832b0a8615040e69005203e1ebc2508a9d181107362d4805b10160cac5bd81cd0f5e12943f68b7907ea014a0e6c5a900b6202c195800b0a9e012429f81cd16f2127c0808b82839b2dec2c48f2d07ea1fb2070c5410a861fb407083c1065612a425384a30f5e12748028b7907ea16240e6449d97d2001460443c18a8214fc3fb84971fa61ebc00d855d09623e745f483c10546153a070c5d7025a04ac24e832b0c8e03822ebc5db0e9644742eb42958a82150c14a45db8bb61f42329cb2b0ebd12762a0853f025204b424e832a8bb70ffc25a45378bb610c45cb448f807a1d7a213c4a90cb10f463ca8257100e0b5c2e9865281c315042a180e0878f0524319429597ba40145bb40758b1e164403a87ec820307e429740e1976640145b940758b22163c2eb854501c2274c080874b00ea05247ef832b052a0c144004295825a129c14a432b8a82150c5bf9005180501d603a80e10b520bac02d40758b22163c080874b0b520cac005854f078e00cc03a805286571bfc38685a90d4e04040a9c54102923f7c272410182a603844e9858f091e300c19581010a6e0f442a285410b52109c400868f0efa1f241d983e909c51a3e1e885450ebe0f1a346c54109c5054e07089d30b1e123c601832b020214dc1e8812d0a8a150c2d4818502a63d943e3842710020ecc1f4809708e9109e20686ff0e1a434421345378b1e164425384a9100243443d7432b833a1a32070c32b020203841e8c03d078d03861e3832b020216442c785d70a8a16342a085430ebe1df43a380e1200a123c555818b0ee503862c8858f0bae15143af87791e621dec3d0877d0e8e18943bb879506561a3c080854b0a8214dc54b8bb302560b5c16a82fd0fba1d2c0c5814f1fae138c0d7868b07d216dc193808304aa1c7c1a8823901c20f441c847dd8b22163c3e8c27716f51a3e080870d0b1e1bfc2d481851fbe123c5d9809d078e2edc7f686a70fee434460184a710010cae116870d062616442c785450a9616342d481491016002c1e3854f0d1a06140ce874b00661d7c3bb877d0f2a1d1c3b98b7b1766300c09982d706561f441f8868e8fa3150c03f808300a203fc13a82c508f10cae2c8858f0b1a16a40a483c7030a06743a580330ee62dec005854f07d201fc041805101fe09d41588b9706562f740fb80d88ee715042a183df1f3a0fa4028807e8e9715042a18abf200a2aaa346c5910b1e16a40a483c70016153c2a0868d09c601d4020803310020fd48648abe80eb0fa42a2875f0efa1f2403a868f89ea200203ac5450a7e150c1d884431f1a01d2346c5a90dfe150438685d98d4e13922ebc5410a862f248028b748a9f15042a187d089e3010431843c78a82150c1e344b781620a3a25ac5410a8619c2243c7490fa9121601980552181016e0058ad7090e000c0058ad7090a016c25b8b1e890b2c3412884f1096a2cdc2428003020215dc1cf87730f92153c58f804108860ec22a7c00b15ae12de27a8b2c896b2c340058ad70006153c25a84b70aee14fc2a1804104be1df43e483b108863e34592454f896e15dc2a9858909e62c7c592804108862b7225bc05b096e162458f44f38a7e150c059844089e317542eb8b2512ae2c4a25bc3e900b63d8458f44b59e162c7a243c0a1164912162a0853f0c5a18bc59487eb162911fe0fc892688af150c23f444f833a3f5a098c6350261002e151800b12ae0a7459f405b80b60fac591442587e220121e7c1fb0a7e251a066c3f1201d002e15282a3019a002c29f8a5b16950f360928474878f16442c783af967640145a940058a7e0014370852c839b252c1f040cd85462c3202dc5410a860fa41f883e100ca2a92005c003079a002c5988b25019a2cdc5988b1f00b62cdc5988b1f0956112429f8a5080b7040425585730076256c3e3880f0f823cfc1cf8a930a8214dc29f84ef09e22ca41d48f99162a095c31790cb0d1a1a3c40385d9084a20343fc81cd096a12dc1f5805b079d07362a0854314d904062a085430b22163c58790051645033659684490a8214fc2a180cd165213bc20281011646296452383c5146504062a08543105503362a0853f1fa6125c2aa80131ea1014e37f870d084d002e24383cd0016014c4058485186e1c1c61084a1078d) (ReplayFast.packedGroup 6 0x32c1e14ad781fa08ca56ac36d0dc92b3e2298d408fcb02d414747e39f8e144a0dac1b50fc61ada33ac5130442135a0b7c0eb02de0f1433a87e4958b14ac815469597621a52560c32f05192afe010801b01f92af60c08316890f121c03e47e58fca116a4f7c31f063227ba558c3ad0a4a350a53dcfb114f52ab61f883ef1c1d2aae2c788d6949f015c5279046953b19cc18e869695333a3469084431a492a5e0c88f5b0d2915be0c083148417164c2b741e1865e0bca0efc1df041607824b4c7050dfa25a2107c20f03b529b60578a6c952b011c04f4a9380c2135a548c1c7069520567c980828b6319cc7ae88148b5716442d58f3b0b610b3e1c782cf0d2d29ee65c8cb3195d29de03684c307c929d6007911494db079c06947358f0e1f4c39a494b8022252a535cc771c2a0fb470e4a5b8dfa1c2c33485c50d4d296619a829094a307f406c4a4f9f8601f2523c26b062927364e68e17088e38424e6c443089a389a4e4c03500fa268e7c98804931706ec1a3495f857a185a4adcd33088634c24acc9591c22112c66e495988a2110c670494f8162035a4a5c019013d251e02180d6924f117c74d47398e720ec245fc73f076122be095813091530064147484381720a3a415c2bd051920960db81468e671fdc399461b8ae6186a40ac23b214d203611f903c900700ec53a41298aea04a2357c3830d5d1ade0759066836b06d435b4801847e415a3edc5830fb517f60be85fc8ffb0d6c7fa47d98a4a1f623f7c0410fdd1fe61b790a48fe708e481747ed873620923efc7251f7d1f7629f8f1a8fb701041d844258aea10923e8c4f9087d1e7e343908a8b2f16542cb87148ee70084009811f03e603523b6c55f0aae17423a5c06d07c11a3e1108219040118ce2ce83e28c6301a411945fd84de0c522edc24301de08ca2ecc54301e208ca2a7c259074a169475145378a6e11342218eb48a6f3ab42238ea689e726ec071890089df179405e852b087d1206306856c88af18f4336444f8176140421f444981620a42220c6fd0e0a1b8a218c53f210d10a61228398878708e482c43a186360c644af41318c5e0b52094c3eb2035040610f82270a7e16a408081290fee04c457f8c21001605240028201185e07441d08c1512ae0a745cf43a189de11244c54131934204a607083c30b520404094800b074204c413b84188263115c57f4129825209dc1d041298262040407083c30b52106409481010fe6038212bc12d21b90406080825702632d3c2bb87f717de0e84070839d00ea10a4096825105460a641508aef17262f6c05882b108620a2c2e98329065e04c45d744298b52002c02d8aef02420a641508b9317b60f1e0fb8fe284af0f1c2c485a91522016a0aac32f051504060aa8257020203842ba85a90852002c2278adb225e1102214c0e107d615d4094803f025a0ecc3e5875d0efe1d7c5a5842915b5113e2d4853682ab113c08085a909e6110429b8257020203841f58575025200fc09683b30f961d743bf875f0902055229bc76d00b513ce07085750b5200d4279800b175a2b6a279c03501c20fac2ba812920ee2c82220c0e107d615d42d48aa11552002c01b8440890314fc0e5894715b607445b1444f82022d1c1518ae8888304a43184429839e055212bc1010fee2bec2d4800b006e03841f5857502520ecc3e5877f006e10a2080c0e107d615d43fb810104ae04a401f83b30f961dfc214c75f16b5095e2ba85410b52016c4058b5b00821d7c2fe8fa90d162b1c0ce84e4820303841f585750a8616a4080825700b600fc1d987cb0e921dfc3af8b47024211d42098b2115510f0605883af85620a2a12bc3eb0aea13c412b80350eda2aa212bc3eb0aea01d41d987cb0f861d2479885b30d163f5c3b68185104e2aa2080c0e10b5204a424f805b020214fc01a804115522d8c22781f91391040624f8575073a01d41d781011e7e0f04403825104ae0bac5a143c187d615d403a84810c6a0df402b82eb15622d0c421844e820314fc3bb875f02022d8a1d7c5750ba617542798b570bfa1d7c3458fa9089e2b0a1d0c0e1073a01d42d483af0016016c56f8b3b101609442bb8b7f085211041758b730c6a14dc5bc83a10ebe1ddc1e088068a6f16a41d78b8100b6002c56f880b16fe10a486d8441970a128454e8b82885316a41d7805b00162b7c2148b8510162dfc38386ff0a7e028454e8b7d17061b8c53d4429967615dc070842916f20fac1d08630885316a486d8b80875f04a4070842916f20fac1d0857507661f0c79883af170228140c287db1fad10a60a48b810c662e0437f85410e1a16a420286a709c10ebe2a0853f025a04ac5bf87eb16e50e860208b3a8297268454e4129825214dc0a580e108520e841d78bf087431fdc01e8577094e0e84610442982521fdc29b857701c2150422084a7184217f43458428888314dc01e857702962fc43af854f0d1611022a7c7791e6215dc03a85430b6616bc1f486190f3d11062a0842989ca02742704129829605242a0853f02522fec2548bef07523e6417941298a6e00f42bb814b0292038403a85410a7e150c2588fe7186e125c7e98129004218ac2b18441183a17f434584e509c210a404e8ad2885315dc128839d00ae1d7c3bb8f3f0e5e201c21489c28a6f052c29b8b4f09622daa29bc5370fee2d6a1d0cbcd0292)) (q (ReplayFast.packedGroup 6 0x41ec7ea4595931a266c4b8831b15310376487856717162cbc0d481a702e6058c8128b911786165406e445981d611623c7ca5f01961e3a494c2cb12ee0d6c2fa898c921f136c7bc476d8e0a1bf41b58c030dc915ae38286fd0eda091c04b856b0dd21b8c176846d121915ae236856a8f1f2a2c503871d0ceb06bc0ee42cf84720b3a2b5c2c30f1e2cec3b68097048e03c4090845f08c6243c2b583a90ce9247646685f5116919d6382852f0cea144c270875a921f02fc0e2852e8ad71c14297890d02b6058c33a84e10eb606a4289856b1e3919d63898f3709fa19d2486c1a1034e05dc270478f8c1a0dac487896916fa0094486476d85960b1c09783a7074a0e8c2ab8b13024a11b43b6891d17821e3c50a491d88da0e943b683a3074e0ea44558bdd14f5243e38286fd06d61f3c29786e8920b281c2fa8a00908726342fa8998825f0454097478f89d60ee453d8928825f04940974695863a1a52107c905121d04be16582c3058e04bc1a6836b06e61e3c1768bf51676083c42185f514c22634500894914a626b418f814d127d210e4f889988f1f0dcc1b5834d05960b1c5fa86fd0e0a1b8c16382cb0a2a083e385891d0f76271459b85f5131a2524529814d041d04be5a582cb05860b1c38286fd0dca04bc121883f108611b43c78bf48f5717d4530478f97f217d452e8a01149226b485082810f561e3c4a24bf9950e281c4dc8bf9210a4282421c84305d6426a097c2cb058e2fd4165812f1389301669c82a31c1504be097812105860b2c38286fd0dca25a4374852f18062cec59b85f5131a0d6c69b829d1cd504be4b982cb0e0a1bf437286e90a5e192c5a584e5138a049c1fd8c05181604bc4ef4c0b8bea2cda602c7130e22060480e891a9807198c38987050e221bf438587cf16e6096c5be85df0902006430b8b790b2e09f259bc71d14be29f44ae8b371331125e09f849692ef0d6c1a78976920b0c7c4824b4b85962d2c60049299252290a600ca4117ff17d451a4b4b85962d2c2394bf99372281c5378bf7850225125a5c2cb058e27ac5a58bf5942a2f2e2fa8a2693d70dcc4b489eb09d6118c1dc8a7a9697048416582c3058e17ec3858b4b0b5227ac1a6836b123a2cec3dc89c5103e1c7430f8bca96970b1c16182cb024217ec3858b4b07723cbc4b48011069a0dac5be891d0f72207c4e2871d17962fb62d6861e969713ac2318a7a938b29842fa8a8a927f0a046c449299476262451a8b4b127d24764b989290e3a0e421d0c3a1138a0c7c48e4be79b8e12946d94be58e3e0e4a48cc31b063e24625eecbdd09c92f8e52f83ad14f92f7e4f4831912b92f7633a852e97b704e40b34bd987da352a5e9c25904f924361b5890d17a609742404bd386d60b844864bcb94be26644ae89b9140e032c18f82811a012c9e37e870b15eb199c353499f8b22235a097c71d0d1619cc1d0812e92a32c9c4a84933964e06042b78af5126524367f78b2b1f99083e38e890d063e083a4bcc2971c6524a64b98929138a2dcc4bc8fd5151524a61c583930e3e267a486c76b12523fec4864b9b94020a044d649f194fa149452f499f86b6267a4b9c23d04722432487c9730632243a4f5c7050dfa2e6c37249c5874227aa495c92b063227124b2c965063227c25e3c3ed1a812f0e1108229017e3c725e0cfaf08a642ca5dbc05d04d11c5e38e87169767039407189b297531c4c3888ba9203209d23b4c76902092dc60a2849a80d301a426b48f182ea2ea2475c1611441239616c8b71068d0b3e339831b059d2376021809e91ab237446a831f063a239246ec8f111ba0c6447546758e0a1c2c33a492387d6411a482c9070636241248ac923063624525d8cd7b0072333238bc71714552eb6020803d1b61159e2b085670c2d2eae09d8166945b1c7451342cf8e3a0b3a49bc0ef00e1247e48f831b126d27be4f78a2c975301ac5bc4ba780ae01547294ba58bfa3e6a5d0ced7196e2e7e1f68ee49737161458e4b8b8aa22e2a00ec01d0032003c1378f1f00e12e6649f831f14852e1e38e8b86972f16447294b93926a08d44be4b919f6a167420c4b8f8ca23b7a5c5c5530c2d2e1e38c8a8e8ad715ac7e345218a52148452e4b858af62722597c55f165d2de638987050e221bf45bc4b81815e02b41194b7f8e261c4459d87e51ef901a603483e296fb177c1474b7b817208ca5bccfd104e92dde25387ec96433c74590802a96eb09040b08fdd0406024c04481b7037200ac12e82ee96e70b643ab8b7184420c4a5b3c00f0032036a5b0c3f118b12d5e02480db16ab00840b34b4b8e3a2cde18f8b36967f00641f14b3b8bbe0a3259bc35b029a1494107498b86d20b844c54b2182b606821c7c55d0ac6185a107c235071e1edc3dd87610ed6083a34ac16b0ce61a523acc7592171210e0dd8b20868b0d1442183469657070c147431796560c5a599c3fb09ad2cbe2b2861696431c141b490a9164207fa595c22106952ca60dd836905b20d1a593c25904ba0c42590c5df096d083e107818e93cf1c1437e89e6963b16542e844818c22120258ac2e1068d2c4e00b802501b52c466d88db907da319a583c26b160d2c3e0248166960f0b741884b018dfa1c2c33086a695f709741d486470ad92be60f480da95eb0b741894af385ba40fa576ce1f07da3862575d0c519992b7e00782748787) (ReplayFast.packedGroup 6 0xb9209dc9ef12c50436022813a820f041c106810c8c3f1c6c3db87b9106a207c30f869697e708841a34be187f611a258ac6c31629254e35f8fa492870b244a985f512852dee14580b516f52ef633386aa974708dc7d14b839066246a5b1c40d20fd2d366ac8e79052e38ba598c2770add04ce0998de0960716f42e2856c8f071e0c56c4acd8e06135a501c2a519b1279e1ae834f1405255e41990c705e11fd62ad85530ba1175e12d8c3c8ba7172c39e45b38cfa0c4a25ac2db061d0fde83a81fe87a302740d34283969a0a0c1518b4c873f08f411f88d882df180c0b742d781663e5a16ac59105f616cc40987510f2a09a400382d484a32d8c1cf8c1705ae09445f983af88862b721cfc957073d0b5e1288bf307d20b5c56684b518120fac13d800285af0fa42a0854307e20fb40018e531811094616b82510b12408c617425184a20e7e14c8ba284a3094416bc2a31605094661f8b31184a2f844ab8c17073e3c6c2c080b113ce09445de85d30f2a0f4416b858d07ee0ca41d78b828ba700f42c087f484a302c401e8957182e0e7c78d858104a20cbc148828b0ba6156c1588b830bae0fde2a0854300ea164c0018c0907ee0f7a4f3cc3f166200f44ab8c170b022fcc25884432221200e25288032022279a598cbe116620a8c5818f33816207dc790c12120752f861508be0984b04b40958c249e3718bc3168c25977a274c612482d8a3220b2787c3671f993c2e33d84ce9dff0e1c30987149ca716641ef41c5838a394a6f1c0431bc5068e0bb824103453b7e1fa8e748a231b042b684330a213b4e0e386c9068d3a36124839897bf2f7c5134e758b120ee2738c5850cd9394e0e0802a8b630c742d84083810615b271ec2230a25388635e85129c3f071c82046c18d821b142b64e13802a009c0b34b5580222d52708c2cb01b12db62018b6c9c1b006c0b343f987f23cba6fcc045033a027a6f9c0b301ad378e059802a827704ec0154de18c6a0b52042c0851f8110be2ea842e819b164402a87c1019a1d4484a42af81d60aba6eec3850cfa1c521dbc0bd076d35de0378d769b8f0dcc3754d7f8cf61a9a6bec0150046035a644cf0f04e931ce7388e7507de3222082c21302092bb66a08d4907d63582556cc73155a2bb26bbc5a507c531ce63d8c7107d631ca6bac337212135ae321863f0e2934ee2508e129a4b12947174d1d8c7218dc38a4d09847e34161ae83909a0705740b280f6997f08fc1a7839097a303ac7ca4bcf97a22f3c11946f58dea1a5a659c6790cee15b2642c39304261edc3b085c298fb1ca460e410b847e042a63cc5c90e79042e85d810a8b8708ec84945bb8b76170a63ac43508d1318613d86aa8b87170c7514c5f8e421b8a30fc6f50c3d020e011843e810303040ab4001810600040404c5586d242a2622c04b0b0e3cb2621c5a10e2931062cb85d0987b096415f4c3b9f760afa60dc23f07212fb638d8bec98330a0460d42af8c06419460c82ae8def14f41bf86030dee0aba61ad0bb021130ce0dd8369040530b601e875f1ece053a615c27b034130a62518ed28ab309642b08559213d309e2ae85d097bb2f747704c238c7a0b9260fc04d1e5d30761b784288b8309dc0d045b98b8216e47514c1b928a419460cc7e70f213046080800284af160c2538256981f12b42538d5892bf177c4af4a2d8e3628b2583c681160d303630190429057177c4154af38d022bca4c5c6c313152b1635e8ac48adf1a1c2b749278bba249a605c36d2135040e29e8102980734b469183eb1a412a4e0328a928c67118c3194c018546377a5fccbf905460a746f14bf99a0a0a6466e4b9197220a9414d82a119ad2e465c88cdb0532340a5c8c2a317212fd6032863297c7147c53c4add8b06010456e4bdd9dfe129c6ea495f8b3e257a5c9c57707de015c3984b91853a0a946f04971972225c24b4c9691bd20a746724b91853a0a8c6354b8b8cce13aa5b8c4ab07692d2e62a83eb18b912e611e84b8966f0dc47e44b2f9c5e35f42548e3a964f3c747f84a05825a129c5024b1385ee2f6c1784a01894a21224f8c035109127ae317865a93cf18b432d4977838e1d5a4b9c4eb09c205dc26b467586a219d24b8cc4b0532311a4b4c2991a1124a602a8928927f15f42b88e34857b0af45be49298afa1cc2487cd7b031637f2398c0330e621d7a482cdb103163a42453cf1d0351205640280351029210e01f84b1109120ce3238b708f1f15f43af476d85de1b8417941ab8af606aa212c035224a109238fcc85053231b2388c35111411656335858a8ad725cc5c9412f863e252206ec12501ba279c33382c3059615ac0978b2f08da27ac455456b86e6090c0b08fe1024207fa06ec2cb05860b1c06e866714b62c9c2d485cf02422fd437e87050dca0d341dc836b167617ec600884308b2241452f89b917c6032c2b3c2811a09116638f88a71fe9037616582c30e0a1bf42b58b2f025e091c04b847301ba1ba437182ed0342069c47881db882209f206ec2c3059615ac597812f012e04845c582c70a5e1db45fa82cb05862cbc2b3809708e6091c59d80dd080a14bc28a890f071e1c142fd892903b608840b88fc70a26106c42182390f1e3f543dd87e70bea292422c89ac83b7145404b8115048e0b2c38987110e16068411988330292058c0d68501174a165411c878f03b6))) (q (q (ReplayFast.packedGroup 6 0x21e20ecc0250aca07620d8c3790362153215ec557063206d415e8ff50be2039423788928be3155c18c82bd0be20b0c42945f18aae0c6415e81b508df0b64135905c857b06d4237867d0be22dcc15e45f181be06d40128565074a0e9c07180e5110616cc16c8650857b11bc06f82bd0be23d14165884f01d6217a328c22108d21c1481845f1916a17c446642bd836a0094444886701d616cc16c88bd044241748458705057a0d2a237c87f01c603ac429889308de422c44b80dd112217c444c4557914a120c164837a89a319f418a436586ca10a2241c8a506ce1c9429e86bf004a15941cc8217051e0d2223cc03513450a7e7fa8478836b06d445a41d986d20a3c1a141b59182076424188c1036a233c2b4855707460e9c1d4829f0cda134429685351c3e228c3288eed1d9a355425381f91b850a7e24188c1036a0a7c26883a3074e0ea443d8ec51d9a12a46d688751a7e032c1528ea706d60dcc437487b874e0ea443d8eed096236f443a907690f70e8c1d384a5094e370c43a887a89a30e8c1d383a91d923bac2528ef6853f120c4608025002e0e9c268891d05da389c75a829f1d2e3542268c48307460e9c37084d11d4e0e8c1d382a51f7e34fa268c483074e0ea426884511f7e3532268c8c109060e9c25384d108a23efc66444d18dc2120c1d3845110ea33841508d328907230426881d98a2a22c424181d889a306d41d383a909a2387c45044d1a12621f42358ff509a223040da80250aca228445583ad117622e4809852e917311ac455846f004a0e8c00b88b910f203548398ab09177230446785690aae0e8c336852d171e234a45cc1bb06da3ed2268d09309a221f6464841d117513467a2822908d60e941d484eb09a2427a43ac121209107660ec852310ea21f2458c51711911a5e0d8851f06b61a5a0dac8b50bee06d243dcd551d9a112c6a348758a2a3f0446541dd86a20e420dac1b511a507660ec85290a4a230a0ecc8b90a4e22c20dac87503b206d424185151c4206b416582c7201e22941a881dd019622d243ac1d9036a0ea43ee82cb10ea17d443d41d9836a0ea43ee8879116a06d424185151c42088c19490a5166e403c7a281d8966f06d4710821721422cdc45241d990c6031c0ec50a5919e429438e9019201d42963ef88a521430d440da84830a2a38840d6906710c5427e27390228b631c6c2d685b0a13708f45f2491d87460e9c1d48ec91dd6129c6e04567898a1a220dac8c9123a230429e8887004a0ca42b28293116a145c1d18017036a22ec237846b10c622ac1d680d70192159a849c5f5119942466a18d59094a359a447c88f00ee214a845c3a5074e4202844c72b1839231629d8539118941ee07280e320f5421e38c88d28e231c4443c5085874a0e9c239847b210303c4234507b91763fd4443507788a23532369c64b0da541ce2378863018e22d2835d10d1835419e06281dca0c3089c38a4d578546381a551cd571a8120c61518d288f3b15fc31781330f3a20c4551505d8cfa0c423cbc2fb0f2e04ca82cc751176d1e5e3cb8f29176d413e0dd83428ed33ac41f58ebc83bf077c11b8768a087410c763844b1a814126012801720b9410e22184511a9d41063bb878ea07b1d4c4004bf385b20c44187870317e5174e33e85d2a05f129427849a3934601fa814c7030df21aa25dbc593176d408e01285651f7e25a429e828e9fff3ffc76d8dd1094e3bea80ec161034d406e38186e4a0330b244525017858e2292809c28f20e138861d383a91c413fde39186e48ecf172c353453d85863fda1bdc8cd0be6234a0ecc2371176228443488c10a7a03941bd81af20261d9c0ec5013874a0ea40b5816d112a246c4635011842e0e62807c8cf0e362332241c3a70752120a805c8790a4e23027fdc2d905e13fde16284771feb18541d283a701f611a27f8c2210432080a7a2c3a5074e18242344ef99df23b5c2528f029cdb3d1473682991c113d161508f449fcf3aec14d8e7a9f8306f482748cb8a46145c4654fbf8242009400b80d69e8f03ec7a34fb58482058410145b385b216ca401c57f10053ece162828e836f06dc0ae82028c87190c24a4fb1848a0dbc10141e183c20bda7d7c24121553ea6293898c9f4b1a843964fa38e2a140c79a4f9d8cd21aaa7cdc5a10d0e2ce27ccc5a10cf62ce2216c45508592fd63048bf495af2e0456b46498df219227cac6690b153e4e70a8e2d094e35ea7c5c70b0dfa1ab2332c57d0af615c470c465f8cbe19942b64f7d9c6a1a4471b448b8e4a122a6abcd57094a358a7bbc28f05163dd62f183469edb168433d83e68cb7404c32d4f6988ae0bba7b3c5750b221ce24a1ce371c0e0bb46bd4931928624c2278c58309e13d96797800d07712af63438abc9eb709243c44497827e13e424b8c2f097e158c7ad4f5f8b4a3dfc13a4f5d8d3613827adc44f04653d462f084ff087d3d2e22e8d769e7702f42f2828e9e6b35ac24d4f1b816e118421d4e8d8aa617a273cc55d0aaa17426f0c50103ca14ba488c91108ba3cb4007801121c60f8a61fcf3f138530f631d8c2f89f2126a612c4df07a1305e33e903298131ca47464b9d863241ca5aec0b31d2d2bf62c390f892c72d744b18b9d21ce0a8c57e496385322d72367c04901661b3a33fc5410cfd207e32082e48d2f032c0ee43318c5a04b4805420d8662) (ReplayFast.packedGroup 6 0x4b4253848c81a7160c02084a50cb5005629e834d073621fc180886506e206cc1b9885910aa213411c81af002a1eb43dd86ef20a100561cd821501ce03a4180853d10fe21941b9884d036621540d7828106e2216411c8023002a034c425834d04ba093c12d876b05fa335c67f81d7007a04ac397904085fb0c0443f88650a7a0dcc2ab884c842b0c0429e887f10ca0dcc42681b310aa06bc1b8888107360a0442c823906fe097412c825b0a76214410a8e3f17120bfa10ac39b06fe096412d879105fa08523c8c25904b62dbc17d8b8c8a770c0429e887f10ca0dcc42681b310aa06bc1b8888110b208e41cd837f04ba096455e830f10c205a429d821486032214180853d06e621da2b4c28101c61e443dd8882860322140d9889f018a14f4442837103660dcc011801501a60c041cd80e3035e40f44404301910e0e6c071837f04ba096412d856910e2226c062828111022b8c67f8ced042a0c040b4830f1119221e11f823710e1221643f88d091070ab43788cbe85fb0bf41808e4091030e6c140853d069a1e443d686f3855a1bcc82842ff842a0bfc72e487f8bee22ca43ec09f04f918c6036863090f7137c63c4879818a40e243ac1090de241a43a6487384823f840ff486f81f200aa436c0cf01a21e6239ac6bd0dc9197e38586fd0d4d16de39a8bb68b6b16dc2a285b48b3b16746214017802e197a086c017021921ae00b8b0290d3005c6f14083802e020a288c0170a211b0600b86c0838b005c0e243f7802e0fda433c01720e916ee00b85ba8b73005c2dc4863802e32ca42fc0171a05217600b88a690b7005c5934857802e2f0a429c01712a1213e00b8932803b005c00e4845802e2e9241ec017164120b600b8b748903005c240408f802e023a076c01701d9205e00b90528faf005c3eb4811802e3eda404c0171fd51f4e00b88448f9b005c7cf47b5802e3e1a3d8c0171d451e8e00b8f1e8f33005c78e417b802e05ea015c017005515b600b856c8f0b0a641518cec8ecf15ec41e473399aa0a746eb4711844a4182369c23f07251ad60378f5e8c030ad4300420d8282083225ac577091d02160b9808482f305e425a465187e6244207bc017054e0e6c07b40598a720162107c389041d18062ef8b7e8be318ec39945d78a4a2f8a2d9c59f1751159607f85648ad3226c0d788708acb0a9c16645578196217229ec25b172204846be450d859622da241c25d04b24172238c2190731107e1248fc887372214161888507360b1423b43a98e3234221d3c229057d0e6e07d86150bad0b4e6fa82991cc506ce12e825b06d63fba0c6c60f057d061e38186fb06c640441a3413184d2152c16941038c5e0fb42c9857f006a0e6c02a825305f62edc3c387851e521f4c3a387c90f3220241e5882700fa0ec409882d30c02107c072818d030e06cc08143a589761e6a1a1c34706860e8e2f184b686f71a6c350871486f307e4059903a86a73e6c8194323895a129c74e42bd8cf2169a14fc239046e23ba0ecc5130a1a1af429a41b5802e08a407a80f9035204340d2401f803e32741f78eae803f0fb41f58ca8802f005c00f83a3074e04840da40258f9a37f200bc01f004a0e8c00b83a701ae06d654c88b48053302412482e70b81007e014801f06f506b61478968805300a4466801f803e0b2c431401f81fe007c1f48025002e035c45a847b003e00942b283a3058a0a3c46083ad17f100a60d680ff0c3200a41c4801f07d20a7c16641ad90c6186400f83e901ba4212014d019114a0b1c452853d035a120c1bd401f915606d4014801f10d100a626f9022803f007c0149023030a0e941d4855682db1c9c3b340298052007e00f88950632405a014c1b50b9e00a400f416782422e42014c1b50cfa157c2388a8c803f00a400f8413204500a6014853d03b20af445282c9035900a60da801f0b9e0fa40c2868b005200941d18017074a0e9c17c867d02da22943948c1d0646059c06987a30f421f243bd88170cca3c243af89590762383c70c80c318e106b64508863110e23345d185f310f21fe4469416d803e06d481185cf09b2076411e88a1118205b443188790e22157c0d7814d210e234c805906a82db231c11e8379036a0e9c1d4853b02da218c83d855f210e234c1a986b518361eec3da87b1042a204441681ad1192144c7e086f90a2a1b4c353455f8e422bd200fc53d003d155e48d84e28a9b0fc473b401f874a0ea400f891b030a138c811446f8e521c9c166401f804a07642b28293003e005c0c2809f0ad200a41d1855f074a0b9413a82bd114a11bc2ab885710b6213c140854d0b660bec72183ed1c8916ce1d183a51cc20fb472f455783b20af4452846f036a007c2af8275005215a41728017030a027c01285b3110231f403b886b01a6155a2d9c1d9057a229423781b5003e157c13a80290ad20b9401285650526005c0c2809f0b6601dc44e8c7d10e6034c14080c519fe0bec67645b3836a1ca401285650526153460e8025002e034c140886f0aaf031462482fb1899153664182fb18fd11be00f80250aca0a4c00b8185013e222c447885310fe11bc43680d305020314625446f8ff2226416485f3112d0af618c889483b3155c18c88950aae0af41d483a71c3e23240da867d16e60b6482e826b0b6608840b483a9074e387c1d2891b118a08f446981d90362)) (q (ReplayFast.packedGroup 6 0x1882116c0030d5d089e00183c8843f000c32041cd800642aa0c8c0030fad04fe001813e82a7000c831414b80063d32096c0030e7504a60018fd08203000c3e640e180063d8a069c0030e8503360018f488143000c38a4075800608ca02dc14d0d290166120868f0349014e6f882fb1bb5002e001863107c500163ab866c8007000c1f48052800701d4002805300b610540018c210016129c0508b5e8017093c1288b2d001611fc57f400380a6001402d841500060ffc6038a9b00ea01cc2a0853f08fa1fdc40589d3186e2cb45dd803f096204a4066862f0f821f2c3e388430f2a1d74407869100b222bc39b816b046a2a0c3ac8190819b01d43fb89d3186e21545dd40a189e201d603a80050a8610241e6407597e2016e002841300a700142a183cc809b164c4034005800a2b2c00280cd000a013455d805b00a6054c56e84f1088a1f645348ac2809b0134002824f04a215040a584e11fae2a84205848d1fbd016e029800500b6052417e80d2809b014c0028153049e0944026805b079e2182026c04d0d16014c00286ff0e1a2b4c353840b157601d440589d3154a0c044214075800a2b4c0298ac70fb218b4424404d8a82138c3458053000a054c7ef880b158e01343518f4f15a62aec3ec862d0f5d01363458053000a054c37f870d00061a9c03a804d11ae010455d4053800a15041f48053014204b42708fdf0d460524069c00b019b219455040a1800a2b2a029c00515960fa42a1910b00a5001600283e901a61504271824f04a208b429f88eb0a5d00160698005049e094429f852d0a5e028487989c103990286069800502a600cc06686d10efa1d1c05080e1030a209c11840e18dfe1c3408040a182a613c429f824f04a214b436580d3000a1bfc38680a1096203840c281019fae1c1c35340e18da21df43a3858300661214413832b10160d6459140cd8a7e093c128852d0d96034c00280cd02a600cc2a08bfb06fe16043af877d0ef61d1c40786550d161a442728003030a10044138be881a700140a9824f04a214fc296852f186e04040e5858101a6155c59690c3000e30b2069c6cb049e094440589c118422fc4050c62d01a500160a9824f04a214fc00280a10a5e07e43f540a182a60014425814910b20bf4001800b01c22bba002c24f04a208b410f81a1025a0014050405b843e08b40d08153082e3f5c001805b0d1601d429d412d8a820fa427181008143093c12880cd02a6087c113853f060a160c56e852d0a5e1b840e581ff014221340c5812d18590c160a980cd17e22c7c20b818b0841054e5af8aa9019a08b410f81530d1a05240c581a1060a1a2c5a7882f000610043518b5316d60fb437788428d1b054c3458aa9161a1a34438800308021a8c7a78b5316d62d3c37784a507da27c20a9c70d10ee000c2008153161a202c208897290ef08b42a0821f10e2068427248718b520524005885915b521961278251155214fc29781fd10c30a8455b4859849e11fc128482f969e15d41f88a0516b61fdc4e98b6b10aa2d0a070c58301c20fc439880ff0b06150c03a91330ef23cc45ca847682032b2c2a0854307d20404417800282030fa4080484995522aec3d7c04110911a365ad880b161908c63d78bfb0b061212080c54322150336118822d043e089c42c8149034203341f48100819b087c1168859029206841188227019a04063468bce819b087c1168859029206841188541044e14fc5e78405178a033420b8bd71fae1a2c08040cd8292000c06681cc90b32d1c55a8033046208b42a0821f044e2c645e7885909c213941f4818510ca2f144308bd7084210045e4882702461de4368442180063044210913290cb2c6412782511e9e052c0058ae890c3202c5e683e9205d216658c880b179a00cc34588590d4610047a78bd717922f1431683ed14012166019824f04a2000c005807515d2235c0a583f1178921562bf8aae8e0f1bfc2a0870d0e0e1aa2428c5bf0ad91f665698ac7094a2aea383c5cf09c50406421862b0c5a12545e640cd843e08b40d0810100ea1fdc2a0803f0aea03345638acb094e138c27283e90fb1033601f821f045a068403a854101c20fc406684e50d163ee440c87470f9201fc3f6818b094e2f32066c231045a087c1138bcf184203345bb412d825604b42218706909b2c7c2218b2490932aec4248ad29097093c00282508fd70a8c57f4421885610823ecc68b21060eca210c03308411eb617d8bb68f2341643bb4557846208b410f82270aad10062a085430802394a397c58113d51bbe316862f0dde2d6a383c5410a7e2ed43f58c128ddf274c5a1465b9ede00fc4e34557979e2b2c0c58b2c809b43442c4822d0a82087c79684e3009a068229dc03d11ad105e116821f0d463f5c7f6841703410c06315862d0c5e3f4c5dc42fd8d4610447f6424f85fa0c0412744f58632277a246c14900150bf617e853f05ff0bfc52e43018a2a1c1c37f83730dd10bfe531851914a50bf617e844705fe0c0427a8c1481c3015402b80e088e3003c564437f8c5a18bc5f789d3175d0c06226844717d50bfe229844715ed0bf629f85431f1a2794226845315dd093e29f824f1322263428b8996849f14fc3ec85d714a5085679783b9001e15441f141d78e161bf4308860d03661aa20c3c18711ca0c4c37c8470836719a4330856c81cf) (ReplayFast.packedGroup 6 0x128c4648ed4911f0c7c18d892087430e8444744f589ea2522128c101002e094256dc14100e903b629e80ec8a531c9c35344d38a4a14a4540417b82f6134a4f2c80913c916e62dc8ff695af11442218c56918f3bf44638ed10a75105e09f841695a72b0c78a467f8cfe0282565c7230dd118ee31d814695930bcc1b582e4958f02ec21d4ac3819e034401548778a7a21dc17b4abd8d7e3fda55dc7050dd12ade0ae816500552ad60b1815b0055277e43389de8c0f260459c46058c0a181c0d9865e8253028c0944ab389fe14b243bc16510ed02fe11080bf0f450cfe19f814105c91e0e3c181568def03ac37b45eb8bd6097a558c37505b240fa52eca5d14a6146c4c646758e3a19d2557c3050cd92aa601f8cbc954b1a0c2d343d98d060f624bcce7b12f2357a376c6ed05421bb414c8e6e954301b40bb83e6953701047b34a9185320a8c6864a4f8aee293a541ca8318d60a6c6374a8385320a846434a4f8066293a534cce5054234da4efc68d06e91d9e02b8766930315442ae866c92f7277c42e49758f3200ac06681a4925f178c1464357925e25ec4ba83571301296614e82a3167928be2f180a09437313c1518c6c94330a841518d1e940324e417e495b9402256a508cce9053a37b2507c28b112a0f8a500c44b1e2127fe465829d0a991cd629787350a6927ee63b82a318b127d64fa829d180127d666c82991a0127ce4188dfc93cf0a3414585531ee524b649c892d070611fc49683350015276e15188ca92e723ac4b9497b869e0d744bd494193ce27d41ab8a1a925f0d6c1b0835513f524b6146828b0ab62cfa48bc91714220d5c4f9491786ba0d3c4ff43198632250448b831b12592466182821f05e90c665078319063e276a320d12b0c82246449746418c8228624f8c0b914b1196e258865a93df008414549eb898e02824f2c5e70ad9278610e822b0341277e02481a686ff161436b837e8d870d2c36186c693b302cc23449d598b22f1c6a449d38316095a4e0c70b0dfa1aa24a1c6bd06e9231670a8943094a38b2453c3830142034c46241178e062702047c10f022e010c04780cf114d224e44983e293971f5c4a549c7a0121a9c33e82749273178c49c49c18bce22aa364c6c9152125ce1ac80da912b006444a495183ce0d6423e800f01ad24e619b828c92670cac7e3491f86e6036248ec551060124466b086911ac5243e00183e491d3090c10048df82520c02458c6d91161234e7c2821b0fca156c18048d183661a9a0d1c4db0345232e4658b4b07e22f62423c011108d233e33e855e919b1c8417e48cb9a7a35141f78c52919312b429d48c78a7612c477e48c58d8615b233fc67f0d0615b2461c8e9063623ba460c4b11ac522f62758d7f09c521864308a2e87b30f642d3488f939e223c51448bb9566179a171c2e306961b1e363856c91730b8c1a586c9092922de19588b5827e3f1a458c6df0141190632088b09167331c2218cc891630c744e548af896212bc76b48ab8d0a1a042b648a78f3201d2452cc8f053231ea451c4c120092286148889f8ac60b9244ec5e10141226e79186aa8c37203c30d4899854e0e6c197828703660bca44bce351c2a0fac70e48958042060a449c33500e922461b58fba8fef34e43fb8d30911f0c7449a488d8c1e20444c58290899b01b4266488b816a03f2444c24103fd221e01a8575149d153663988870a9a322a443c3eb07da323a442c7270366220e43186a69103032c06488de901706540cd8074803f007c4058ea490ff35845b08d4090ef0574076487190921c0c2af434381620d0c14548659ea6410a430c9d5063a24e242ccc8d0316363242ac0af15f121360ec852e90971d2400048498cce1c8437242038446086c10148438e061be4353482f83e607a403a44c5898a168c186818309be1a22116c22d077a14b2413c3ef149d207e025894e90173acc1f88c9e900f090479b47f787e23142080c86302011fae23484768e7315d439c47d98aa209d23ebc197033e01d23e6c35901ad1ebe2e587271f5a174c09482748ebb219c03a4759827200aa088c11d022201d23abc57d0ae233a23a1c2230452051a39dc7991f1d1cde0e2850e8e2b0374080413b93de247c09d470d854634aa383c581091d1bfe506831b13b1094638787010d5102de05d80b704a11abe35782990546341a283c5070e211bbe1a0829085270d0414946af99be0a746f246959bd60a74673468d838606fc015464d8a9619342d744cd899a41f232acca507da3ac22cbc049032606641ac859701aa078c0a5464186320c7c4f0424f849e2d9a318c21b208918861c2817500e9176e3e788328b3b10cc3628e3d08d1061e16c8363030d165e00a83590092205c06a455781ee0afa2a1c2b11e75019e035806700e900c602b83ef031600c403f45418ade126229fc1e300e914ee29d853f1b9612ac6d7453f893e12846db453b97ce374a24bc0b900e9047e08f8190891b243c63b42318cda123431b863904611236613866c8007000c318447f800616721bdc00306f511f60018ad68843000c7d1441780063cd2205c0031f5d10060018f5487c7000c5bd43cf8006207a1e6c003092d0f260018efe86ff000c620435980062e02195c0031ad50c160018d1c8603000c64442fd80063772128c0031ee1093e00185da8467000c2cb42318006))))) (q (q (q (q (ReplayFast.packedGroup 6 0x128c7474863825209d228fc5a50831146628f85188a53218c29449919ed20bda3a1c2bf0e86155a291c5cf0d55145e28b85231511234624188d0911b096c446424f849e11c24c3ca75130d0b8e05c8b02804f009c17141438932050a08fc581023d18463088aa485131c6468240f381e60a22245c36709150aee11182ba923f14545e0475984ba1d62286c50d002922b600a82cb11590dfe36e837e8e531ca444148d18cfa2342446c88d16f908c62c2823091730b2c48f4143828622e228cc519132130ee407854680e30ff40384c3784da0afa617ca470452428a0edc41303b530b65b780a0984f20e406c907105c9308624a853a84d709ac16643d588ee0f547a34c1d84d615ba60dc41304f9305661f87c08e1f1bec3874bef88ee2e961fe846895bf09d413e4a9795be09f251cc2790add0e661cc81a8946710245d24a31880e09f2290c5bf04e209f228fc5210a3d1da63b4847a93d7304c234476987e61faa25fc7691d5512f65f7857b1c3615cc70c4417897e12f420b416b8ce605ac54b417b96aa2eac0bd4987802a20dc434451f94c6147c54449839976129465a451b930e260c518851b1465261e4c38a390a3e26124c3c5170a4a261a4cbc32b13d5175e4cb85d697c32f8423b4c138446086c0ff486f81ea21ba608c8c7079d302664e8b931d49301e7ec8e32954b0f6c5524bc9889e2f22600ce2d094a38da0f2c1ef03ca01d24f5cfdb09f627ac600472f901e1cba222c44519d5190e35e8642839f073c6b24bf18c3e426a5f7c57b0b0215dc7704a5d94ba2fc45f74c0186563f3a5fecca71d5a0fc475f4a4f949e3be25f7cd3b1c35297671d8d251c2d293e52784ab17dd293e5278eda8baf175c52e4bfb8df62fea4cbca5d0a2e14944cb4519933a14644cb4ae395c6294a5fdc7030e1619fa5f8c4ab093e38c2222c4451c551c3e381870b0e1e19fa5f7c4a11d9d176e2ed90ec97d738246b881d119b52fa62f08e9a97cf03640b281ed0f9911f60f981e908f92f96226845318a52f765ee8ff91b9212946da46ef81721bba289c6c10a25268e01a805513451bfe37f8a428fc70a3479d828b0ac600843f145ab854e16aa5f1c8f7018a26321b0cbe314560d844be4be386ba0d6c4ce4a7f9f52298a4f1ca1f13c60c6c53f400b88ca002a5ecc0e320d92f5e3d886e4979f000c03a800b01ea00aa4dfc16110e523ce05a849691cf06541ac903a9103220447943e1863a26fa1d3c3a709a10f7e1ef83e10ab6239a210c4bd08412f362a6829915592f262308074976b1b5c1bd4b99966e14d227ac4f5142928be33c8bb493b31144658497f815a2762460c8c1199925ae8738a2f0891241e5cc8a0c841f083c4b58907063a25fa49eca3d127a0c7c5054bc78c4e09f2369c6d31f8a200205fc229017d2f1682b89129787032406588e08bbf0b1479d412f942a04bc53045a78e06169a169c5df05a52b2656482f681ab0d6406a479d85f61e72550c2f117fa0bda32ac6551d551d2e60f81a682a73f940a98fba8997132c45a472b9aee1d2a1cccaa108310926124872b073113362668468977738cc5dcc2a31abd2d6e12d8b5a93ab0a8c4ea4bb58e0619dc4904397872e24e40504baf84363e22487c599121d2ea614c854c974b40940d34ba39bce0a74671428985120afa5cac6151e8e03ec61d4417882e01d25c7c2330ad91d2e2b783df0e96168418a4b8d9e76410a5c4c2a31a812dfe30a8b7e9703110c7774b6b96d60a8414c8e6a96ff03ec15f4b3f850e2cfa5bdc0a108fe1a225bbc00f1c192dd6455831096b703840d94b0f99d60a746f745df85360a846ef45418242207a070c5df0bc6038209bc54121d904d65878b55026e04d4088903a94330e5c1ca8939045e2cec78b80a1061a224a501c8c705c9036e05880da8cbb04844a7465796b6286450145478cba151c32b4b6f856a2df25b5cde90536381a5b0c67b0e792d7e394842896b7347c1518df48497092c394839887272f941c98b53945a2a2a5a7cdb11b8a127c6e64b4b857a06ca59ec2a31c3129a659e8a68968f128c7544b438e3a42644a246538aee16443294b3f81ee06322ebc5d713212cf61528d568fa338b431a8df08107227404183d70fa1221e1108886966f07d40f58074965b071428942e3837e0b8a593c1f103ce01d256dcc5505c9045e3858116919300ac463c13d15b514ee463853b095e2322592c70f0e021a9a591c48108d122ce459844b08a236b23e8c89d0871141e3e88563185d105e28384169643227421f4b1f8e421a9a58cc0170a6122762ee889c8073010401c497785b225da586cd5f039e3732581c33b226e0b9257fc8d71db12be676c8dcf09623c12554c03b155100e601c803d198d2bde2398469076e3b4c8934a4f893e3bea340c3110d0219b2469cbb1006e3392443c21903fd19361f58886898b01ac26242358ae6193208fc0330ebd044e089811e80b708d402d487986b621e20dac21b036906c611c81b087ef14f41fb484f87de293a15dc2bb11a51836343884e8b3b18342ce4af582ea23aa19fc645067d14e627c8553087e00842aa849a89530254046809b002a00aa094c261025106c629c81b0866312a41984aef86b6419a574c52313392b8e269899093cb3b5c76d84af1b612486165801513c90836179820d05ed18ee31e863a9193) (ReplayFast.packedGroup 6 0x1ee092812100f2069c0e29109048e3de43ad807b07fa2a4203dc07b00f20e640d3407b80f602120d4c2a114d5021603c8a6880f70b2c1238079038a01ec16382c3010a069c173834d02c616a40a481a902ea3de43ad8baf08e60f1442e842f04a20b3c4ea8a6a84a316f42e289c108d23cec21b86c304a20dd2167c2cf15460a8c462442f9f9e1fc42e88435138211a21e2c25b12d101ee0e28079034e11b42e7807b07330bb4534407b80f20b1c12382c3035205d47bc875b00f60bc424c8b911e760f1203dc079034e0b1c12382c3035205d40b88f790eb62ebc16583991e7601ec1e2c1d90bae14bc5e08a4f0a3e1c3203dc7f100f60f14396439980f225a20e2c12100f2069c12381a902ea3de43ad82c3073210bc54881c4885f091c48e8208838b0e6403c81a702c6091c13e825910ba021416181a902ea2de45d78185059603fc23984691e7610d42eb852f038a0bb47f3439980f2091c16181a702c606a40ba875b08da0e64123891d1e550a4e23f83e483632b5c54040bb88be02ec0d88710817302e438885e305250296052842e8927124c0ec46df89320bca03cc09700f11a765c18f7e8bf710148254079824201e22b8c1c71f7514c636d86d50e210b3e50589d7130a0b3c51e451f93ba295418d8a128a1312b45a3438f8f120684179817118220e3c17244979c720a6473e41c39602296c24041958b12082203cc1c3082201e408a82470596125c28484dd05863cec0ca871307060a2c00c90d321610d061518b58832b065440583e301720d045b784008a130b2c3fa82c3051a0a3c1c180b91015125e0e1841100f2096c08a8247059606847f089e1121a05dc48786a321e211cc027885b017a3d1c23481e1167510e674983231b3d0f1636f8faa86771e0414741c380f20b0c79d8115048e0b2c13e8f850386137426f879b08e611a4478849716dd070e08a8079058e0b0c13e82cb048e0f147c281c307d2101423683fb09b6257c2f8833b13021cb41d68aaf032a202c2a98b2b07c50cee13e8f851e76091c0c280ff0872065440583e31126071c297833a887309f479d8247030a03fc3c48fe1045e0764297836b06772f0421c41c39f0a2434270819510160f8c449833b03861ad45b78af68873199421c881515ba116662382a518dd10e621c82a5088b0a8466e44398ece302470143c5848e3e141e2819510160f8c449833b05e10f163c481e1045d0eb613080a30f123f8418043278f123f844f08a36838b27fc0e28971006a2fe20e2c4bd12e22fe450886af104e17d440a41b18a1210fa0b7c97117f20fc450841238ade305c270407b916a0e3c499407980f201ec1768b9080f701ec26d8079022a091c4f085f11fe605c47f0878909be104423682c3024605bc4c08a3682df3f8412387890cc63ef417282ee824705cc7f084df080a076c027825904ea215c2ad898108721b847ac407b80f20b1c5c88247030a39d403d837505da0e0c0d08fe1121a3c240bb8a910d161a8c3328a1112e22104357407b85da199c4864079822a01e426f83fb082210141f4818501fe048c0b181db04b20984051880b00f6378429781c500a219944fa8a1112e22fe41938691102a1cc4222407b830a28444b88bf90d5e00d403d4123858601e423682471fe61e240b9817109b610140ed804f05e6096413a88570932156c2ae843915923054172407982de0b0c16381b1075a3d3c2d484dd05962e444b88bf9069a01e428f89b680f316a47928185059603fc72990d308ba014403c81230ef21b444ac8ade875b06c426e868b030a03fc13e879b064f28444b886af158215c451f80c2836305bc0ca82c3058e045412382cb0ab213840d882791cf215bc0b1832718722a8403a81c3107a0eb449b432789c215bc7a78bf913ea0d3437f85a9064d0eb61ee8472864f0b2c4f183ad15bd06c6270816f172212cc161818501fe0b9c13e86b5142225c43578ac1109643820b7c2f7048e243434581a102ee05cc0b489e10f120b0c1638185069a14c42d490d30b8a16f434e8f0905e6097424c871506ea0b841998401182a17ec24081b1059603fc4fa89710d5e015c03c87450f420c9c0b7899508b20f144c74531848e24340d0817702e605a44f08fe10f122a4413e82f3138e0c0424c87210aa20dd460a8531114211541dc853b0fd9305629a90bc91432b040d843ef8172231c19d88a080f715c41f78057172601ec34a8b0f0e821d2479f87cb21c212cc270840517f212ac1d94ac78e1e135a51fcfc3000128de180827c936f26dc52041b1941a28dc4d58989147e06c4522451f92e22fe41f686ae87330e6428f827c8a0314045634adf931a297c50a8c4d13591fb65fc8a1112e21abc60a87ec8ecf007c69c8eaf19523acc2288766923b247413e4ac1942225c41f786ae8ba315742aa85d115bd2a4648789e98f3609f244fc32f113e2b020d8c0eb0361212e42587d48c3f16b430f416f94de26e44f4816f1509288e1528ce894232a44508470d8e1a37fa4dbc989135631345064995944626544db8c4d8bfe1162621c39f188608ec4774c4b8452051c4374c498532343a621c39f1269310614c8e668b4f1b942d38bd6987f11342218dc0950332b42258c5294f303640f987cc8a3b2a0428e8a789607185423b4aa5815a03f2342c1610a690f2634283c89513)) (q (ReplayFast.packedGroup 6 0x1fc2491c5751245209623a8be689970864265459788ea165a089c4750225064623a81908edf10d43b747e582e22092389c27b0fc9133638584cc8d070d9c4a944d58d061352307c3ab0e250b8e07a8c748283050417140f38c1e03ca29fc1ed08ea14fa519c405146505ee709817a8843108449947e3925e1f8a1cbc381072d295629e8bd6899708a426548458e561e7a302c67d1089172e2e5860490a323cc14744a38b8e2142250cb2f094236042518e30894312842578d789487290c38e8a0c949329fc5714a138532363a3b9cfad1f16179a2f6c2f303c243b209fd10709f2158c78d849b0ee604fa06ac5ed1b6e0354228844d19a6374c0908a511b020a846d5480587f61f3622e832c81ab03546c0473f87da082c39f880481ab17b46db80d507d22b7206ac0d50546048466940d581aa11ea2f6c5ed1b02048440f82991b21035650980d50fca37546348d811b6e0fc416287cd1b223cec1d78dc29427284c2f6c5ed19a5284e3e68d910596207a3e6c2991b0103566c087cd01aa1036165847081ab103406a8dbb1426360482587cd8546334a06ac5ed19a60ffc06a87cd209636da3e6c2cb166a17b4669804314920fa446e8dd1033e065c16587cc9493360413d8dd50c32292206ad07f1b6e0b2c59a83ab142636ec032845119a6010c46e844d1ba63744196819f032e119441780d4942736046db804104f637542bb8619124630c440d498781660054021898714261e644174a49953609dc6c3440d949236dc2068dd09493026c1f48d810546334c0218add08a2110c6698df31b8528fe0218df2947b18241134a379ab212ec6af455d8aba19fa509c8dd1572017c030882e93c3401418849c782fa0c3a437c727138d1bae0fc86ea8fbb09ec5e34475824243ac4b180a304c2306c05182610092258c13e819d02322b420afc7dd144905660af816102b209ec0d3415f848205840ac81a71f5a3154856807911cd056603c84df002a27840ac81bb0706202c0af886f08e9278612083830376137c19689e10fae03d47cb90ac93c3137c03c847b178e137c196807908f6182412089e10e4e19e41168c3294170ac413e49e1858a0eb2474ca110d5e0fac5fc42258442089444948c7918e280c474830706b1232615182a119e11c1612e912d017a232218bc2e706210a164db828505b21c2c3828316915725b445548958ada2044079462d912a23ca213c62d084d16e629e86670b712776130856e833721ac4214135833604d24ebc2f705e201244a681f900f22f6a4eac22917ce1f34021903488fb11c423e80d8899f2fec26749c1843608a40d249b7804200441428556932b3dbc61d87c6817f02fc08b8314931f1ad43cd4001896a062c000442b8b0a44d2000c42b000126161fd8d7692f30fcc82548e78086253a0cdc19b11cd25ce33e8b1e92bf07dc3d248e780f2239a005c1f100162c9a49bcbe108f524762e88e9e921f14f439085bd0b8a2f5a474c02b04de0b92412c1591049237e37d901a919b1b6c36a8305171d23162218dfa9143228429b48b5987e36cc2238dac91430a844e6486d859a217615b827c90af1b8c42b885a876b1c4c1da47458b5a1d1242dc8430dc5215e35d86b910d5133611484cc909701140d2483d846e03147c84827852e39ca106cb77041920565ca82cc8fe301e423d47ed81c643ea3f2c279178d1d9e46686b90d7621ac4674745863e2fc2085c23b00ee1c7418f8c8502151cc66ba8c2c8e2b330414c8cbc8e2700e45544711942a08f44a4470d80f20b2c5ef46458c8a3c1a352ce9115ba37f2324c6fd157519162268ace8ba312b422691128b6704fc61e410f821e2e5c77344d587b613522d3cf4708d2088c10d8229159a237a2c9c2231895157630886c08ab313ac59984e48a3f13ac534447f88863282239c6fb0c9110d62f1828e840b3c5410283e283ab10d40ea8b0c886b369c69b81d11d7510be2238ec6878b175c4bc438f87f629a2167c4e912d1073644383e3110e0732128c07909d5091e5248945135908ae20284ea838b29c44a289ba821f163c2c98e58813316441344097898e168431f8688811f0e642d3407984a2025c03c808f04562882047c07902c201e41c780cf01a2043c04c853d011e216a087c097034d02661c7807903ce026408787d6813301e41c782cf0132033c06882cb10b609742ac86a305e502661c780790132091c29e81f70389091e04c8079071e0344123886d12e50ef640b81a4871f01e40b082cf048e025c1618079059630ac31881a71fc21e2443988e902e205dc20884e10d4a1a8c856837305e60e3c17290ed079e191422f8490859f025c090807902c20b3a076c1fb01da0792167c1a700f221cc12382c3059e441413e855107590b3e5e98247059e0b2c03c8fe111d211cc0d0817302e218c41de84dd078a1b8429686610cd21204548804f18ea00aa1e2cbd3059e0b2c03c8fe111d211cc12381a102e618c41de84dd0cbe210c1e283730a5a124421a804f10790f161e688b508d2157453b43bd859e091c48643998dfa1c1437242cf80f205840e2c1c509be069a0e2c07902c20712128c16100f1071616182c7022a0484236824700f20b2c1e88fe10f1221cc47481db075a16cc2a885a311621cb4557852d077a0e3a042cc011c2901ee3f28f7507c501e603d807912c5) (ReplayFast.packedGroup 6 0xe003800286f7001c1bd4401800e10021f1c00707c50f3e00383ce879b001c1e64359800e0d62195c00706550c1600383048603001c1804327800e1762141c0070861096e0038f36844f001c113421f800e087a0a5c007029504b6003812c8283001c3da40cd800e0332050c007014101d60038074823b001c45b40e1800e038419380b104b6282c13e84b70516156c244828304ea01ac08e81bb049d047625b855b16ae04740a082ee891312dc2ad80b105160e8c5b7833506d2047417e812108dd047600382750602047453a425b81c202c43c08a0b051d0386003825b0912038434f886b060a0ad425b44899ce21e040588449051e262c16180d8864f02c403c80d90482096c06b804312f60c9c0ac86a10d3619a4446896a864f01e405880d7008611c412d80d9102e09044c0897b064e1a8c738856313161122193ca0b064d0dde256837680d308a4034447584764132014c175182e400401484890ba6305c138800708ea137433e848910f6305c24882f70d461c9c03c801515e619a4404817511a2227425584ae89cf09042e044af8f36125a255c21b0b81125e234832c892319f4244900105d605b2244cc1700f209aa1c0c00704820d641c04475a0020ba433e8c1700f205b41354427847a2e7220ac6630cd615b21efc00711e625d21eec00704821d721c3c007034e024c4ba438588ba0f7a1c1c007097617c21c0c24107ed0d068908f6b20090cf66b8833d0546331219ec33d1b4617ec6d3433d8682319419e8d7105463314021894f0532362a1a0cd71068236a421282991b160d046d483f10af6110c2fa8da50a863cec2d58d8286830d046d34377895603521a0c6e7067b048466282a31ae10a0e29e867d17e63fec47282710cd219843634251867a24ba0d0c88100f22424065893a82af001c428415181120682082c0770ec61d4c08285c2829f3df46fe4071882a01c2053c007092e0a8405887311d7d028e3058b02800f028c13080a704fa2254003411f896a1dec4078691095e1b342a340e78ef6203c21340a7800e029c87840a98afa1212053c007080a258a004c089012600aa003c009000e029c0ab84751609029e003800906ed001e0038341000e0a8c5a24007800e029c03c8251013a054414190d700f20614151803b0c32028c1c1838708a23d9c4b183eb029e2d4458591190cb62da41748b4105f6039c59c855b07b9029e1418009000e028c130827d070a0e0422880a9014e0a0c003803b014611444b1857502a20bb41748b0b16820bec08f848916a20fac45f8bb689130a0c20180e709cd047e0a882e916820bb4585896301461644141868b085a0fa41f58b5109c6039e25984bb16b204cc31a848901cd02a61418009000e00ec051859104c209f422889630aea2b7412f83e90ef23cc4275868b0b5e049430c90d6814f2c9432040078146164414180a9023e029c0ab804104be11d43bb8b0915ca1d4417d8006885b15d484e437785462d921a0c15708ea2b9a128c00922850876092827c82a3152415282a31691053e1f5896316a201945df411f89221e0a004c9630012104412890ea8013053c0048283043a00ec08f84510d162da41788c390afe43bc3158b59094a054210ec0a7029f002429882a30f0602a4178411f8d46258a081c12b029d0026298828304f643ac38980ff00122b645538b45014601541c18385070e114452c8b8505160a341f483ed003200843fa896316a2227c34586a321aa2d045b4879d0681002687580ff04f614c4151913d0506028c3808377043a0e1c3c18b0915ce02a454f8ae5023e24a414c82fb02061ddc1f48ae122761dd45788f4108861754004842d125914c6060849188ea055a040cedf07f60cb4231846501023d7427084e30f3614c43508953178e08b459c819d0fae156c1c3815707bb0a3452c408187f60cb42328463100a3b7c25d84c309820f6c298884d010213ac35183dd166e0dec29e86d50a5a3e5428943dd8e122e2c2484081900a12ec1fd832d08c61304298884d07ba119476f807908f6201c384912309221b845e380791bf2020444445318a6213b2457c6d50db604a2119c2330d5922565b1896281871a44061429b85420a6c6b64855828a30f221fc563087d1ba622e8e9a8af30ecc3e18f310f8e203c32c854b1f71073e0e781d303a234e20e7c1cf1d7d15a64f288af095a3c0a1cec855022229e2026c39d0099073660981cc8a733d0c1508c40899b3cec1f1892f167613340504269819240f42b440078eea001c13445078f621ba21e9c3d319d110f629c8f2b0022004c28343d395520a543288d4b215e317402b8d61080a39d47b28f2f077235a46ad80110026154c2aa8539087a3f1c6b2845509661c1c3bb877b1e7e203c1e9854b0af1211e2a18a10852b2254221844b14fe2a446a28a11153633448578c5d006634b43c7877d0e8e0a5473a8f2f07720784423429587d20fcc14a8d4a9553334454dd0211ac12a4653f889508862a4454d82a10f7a3aba54dca7f152217ec15087bd1d792a4644a844b0886111c76e8d650bf63c0253fc895088629fc70c4a818a5620ca53fc895089633a42fd8e34912b38a444a82a31aa529c6311847a912b048406c88951d96113477a81fd1d6e0a8471448958bf63bc2302c4830c09008e0118894844b088c112495389be))) (q (q (ReplayFast.packedGroup 6 0xbba261c2fd10c609f2218c2c50c4e0b2c238843104fa0b2c31385d30e7a19e432786ab002a28fc3b943a58a5a1b1427d84e286b329ac01e8b10867f0b2c23886ab10de1f5c5e3433980963c9c2fd889a8393170441b824d00ea0d6419c89430391046e7f882ef1066135c2718029067e3ed207ec71d110101b623583fb07fe2f1c802806d015a02c470882c5068213242e08b6a80db0b2c06c846b07e60ffc5e3900507fa0fec80382cb0c4618a4162834101fa131c26485c101420e8c5b54003859601b41fd846b000629d47b68c78800701b423583fb023607b40f1800318f101b6165811b0b2e01b41d281ed03c62f1c3cd8d77098615a21d2c11b026a01b631387270596046c39e80150cf21fac0368a748237189c165880b1012046c393840d0fd61ba43198979002a2f1c2af86a70f36169416483a5010219a426188a700d22144450894114a628d419e850917f920263138727081a2024405c40d07fa0fec2358f6d0e791ba62d586e890131cf43f5c7030cf60a4a389d0df0d551c3e62382a118a1017e02f84688da726ac36988f48d8335ec2588e368bb3028436085d88dfb23146fb45978b2e22fc55c468385e60da41e7465b9296010c46e8a6d0f7e052a034c4d708ca01a22d9c30d00e9169e196859d0a5d15fe2bf8b708b4702c484b443b81c611d2193c127064d0f261e4802288170dcc0dc43d585660a2a0dcc66b037107fe31180a08373199c31e825d03721c8c40481ff07aa2a0436a82eb1826221c3fc843b20e206ec20582d909de0b142d98713014209f42d1886322421a2400780510b4e3c8c196866507d2195c32081b112b2095445945b38b6629a221dc6670c7a06e439181ff07aa0bac4438c1304ba202436a80a1058a0c2c38783cf00420a2c5c8430b90d623aa0ffc1b903fe2b2c185883920050c2e0ff81b905d63fc4837812d10a507fe31e825d0372202439186d503e602840ff830b05b60c2432d8359178e017c021802a83ff1c8c162871308e2309c43188e704f906e60ff86db037107fe0ff83d585d6081a0ffc63d04ba07fc838868301623e5c16682b1050e15b413e85bf08f507fe837863d05d63fc40ff80b1129e0a2c00982b1062a0b920ffc64920de18f43fc880b184d06e641f86fd0daa02843fc82cd03fe06e4120843b1722199c3fc82cd03fe13bc15883d50e1f1a1c315c4e514d10f5631e82e50026008400d82910ab61a241ea87f510f910ee33382eb182618f436a80a104ba41c4594828709de1c3c31587ea83ff18f436a86fd04ba20e423881ff184e0b943e9828700861d8c50541ff84ba22ac184830b01e6196c15980fb0876045a0dcc7f9059a1bf417581ff182642b485a81b90d8e428c277847b09522fbc50546fd8c7a1bf4408839b08520b32408c2cb002a2022001c0031ed90e6e153839b1021234615a8b3a91270dcc17b42018482080434782231125215e3908856919b1afc56a406180c2423a1eec17507b91bae0fb86ea8ad3119403a437793ca15a41bb8dcc90df0b14437489d948a23d44c48a0d0e3221e41088aee8a4f29144c48527147510be217889c8c9f0b2c05884711f2e193c5e348c7995e32dc2568c6690a317041ba421f843e036441c86a7108619f456d400b83ce002a1c1c4130705046e338811b002a18d41ff80430f32425c428832c8c6b0ffc03288dc89ef16142cc84f680db01b400d804903c607b431a48bf8a7e423a2bcc4130af122de08d87d788261a8e7cb8671815a02bc3eb45b38826122427545118d4613aa281c4f91e3616ca1c1c4bb0ce211941c144d58c520282240c5110902156c26a8469158e13ac281837a899f133c78587808f6b0fcc60f453f80c2017c29f457982361ed4230832c8abb15fc2bc44fb8aea157427f86c109f616942d3438589760e12458c03b0af625ba098c2fb0261169e48d85a6885f1134217489d97023b5a44ac4511bed224e4358fe0911b0eb45e348898d2217aa440c23f186912fe25f82a1112d1dce3b981b290f73d4c4b443bd848201e400a822900be03d41de486b80f20054049808907b9214603c801508ca01941ee484b82ee09041ee884b1ef1121e4e18057090d20be15c82cc8e2b1c5414e82a31ad9205e66682a31af5184e30982cc83a338bc0e88d788c27184c61b480b985e0b32119c79d1ae9001e0038232873b001c1ce44cd800e133209fc007027d201e0038a028abb001c2ae4805800e28f2316c0070c591f5e00389ca8f6b001c4c347af800e231a05bc007016d04d600381348017001c005447d800e11f23cec00711e51e0e00389d48eeb001c4a84763800e2332267c007099d1d760038a188e63001c3984205800e08120e6c00703990a4e00382928b67001c2d945a7800e169a03dc00700f503b600380ec87df001c1f74709800e283a20bc007082d1c0600389968dcf001c5cc41e5800e0792363c0071821108600384208d43001c5e4467f800e2ed232dc007105d18d60038bce8997001c265462b800e2dea305c007126517c60038b5a8bb3001c5904083800e020a2e0c007164d16ae003889c8aeb001c33f4549800e224a2a3c007155d14c60038918895f001c4ba44ab800e22c21bfc00706fd1246003880a8913001c3eb4101800e0402218c0070f5d019e0038066849f001c1274111800e0442118c0070461) (ReplayFast.packedGroup 6 0xc820e3c5cf12e5054e275802481570a7c4be4025804a325c7bd8f9713e500964f982031d4202ac62289f31d2204846fe802505423a241e38a51123a0102055c2031d422bf40128e9113e6093c74c80b304063a842e785bf0c4e02ac7dd8f3b16de0b0c1608271089a0edc06c8e9f038e14ac528872d02a509c61f486a4849f0fa412782711d21093e1018afd1d41080e58b8e470156080c12789f31ec23a4401285431d3209c622186a4849f080c05583f11d223d844f9420384063a6458b8e470a860092101c5a9040601cc6fe824f083220c440f8024849f37f41f483f3075e3a4210ac06d0831080e09089f283d310e41918a8881cb08fc0728875207107962ad8e8c83a31a3c51041b989661fea08fc1b91dbe0fd48258f65042a0ee42a88f2f001e0f9425d81e5098229dc0088553183e047c671865108ca118c71181e9089612840e88e2f131a1b3452b8ba306da0a4208fcedf07ea412c7b290f3042a0ee42a88f2f001e0f9425d84c114ee307c232846303d20a8c6ad811f146d07a625586e683cb38c41518d5c83730fd48258f6507721544797800f07ca12ec0dc81e5054634d20f2c3f520963d941dc85511e5e003c1f284bb054206e667182a51c09047e6718d5d1996047c69341b78a4a26d20bec09d0eb503be16682790319021e80284c70681020e043808281ab2c5482d84a281a320dc7ab8556819f0ccc1ba40bf89ba3f1a020c17d198604840208a51019d026e1f58f66808301040be8cc28083010404d80bf1b2e01041f48d9f089a35bc3ed87cb0efe318c06891331b4101060208d6f1b3a02fc6cb8d9f089a035408885991b3209ec56e83ed18c5035605f8d971b3e035424f8d9b008204846ce81b7008603bc6cc8635033e0e0a077c0ef1b4106de6d08d6f017e365c6cf844d084a318a077c3eb01dd035605f8d971b3e11348898d6e808302fc6cb8d6f0082367c22680d50ee215fa0c8c0b300963a5a068cc63075603441508d94813710246cb809b07d205f4661804301df35bc56e80ef129e0b4a0bec2a31add0446313842a81df114408840d181a20a646c440d181a2189c6cb83e907da36746cc859914ee03bc300823308021fd480689f100e903be31383e9024e11ea068cd970546330c06880ee8223034466140ef9ade2b746cb40d1889a1ef46cf40cf9b2a0a846b740bf8bf6367201dc03b006a0104623408f9efe0f9c2d089e0810f245418f83e0810724ac4fc404f86e616e4438401d803a199c027884306e62122027c04f0b9e0072027c373003a199c041804f0d55020e00e8667121d013e3338721117900761b9801d002a0a043fc804f01060b341358b07010e19ac36a86db03720f2419f8ab70ed9021e3fc82cd160e09ac00a88df073217f461784ef056611ec23b876908d22e942ca83d700462adc17b4083809e0a0400e808303723dfc27282ef03f229a2041c723009e0b14295801d050223347fb892f01060bc417b8957060e021a041c2c50e4623347fb892f0d72237c2fe86270a5600545e390af05ee275c2ca8165211e023c04180be810f237c2ac8b6a809f1fe4140801d009e0b34391906f002a371c0dc866b062209c4283404fa0de17f43248a47185e08641148f1503223fc200ec3730a7a0a040be801d1efe139453481e901a2033c3d18110803b0a040be83730a7a037416d81b7003a013c183808701231b5436d80a0810f0bdc43b81e4809f0a041b9853d02fa0b6c0db856f0c550076140824306e6007446f830905d60fdc048827d15fa013a00ec2cb01de17f446f8309010e007427b827c836f07a406880cf15861e8c127417d86e614f412181b71b8e41bc3318b7302fa0c5418982eb040e080c06887ae82fb14f40be8ad2867f09bc4e34297827617d432042818ff20e820d7c1af05021bca116c9b114ce2f4410fcf83075106f606288f682db39fc6b382971c75046e06e80d385962a32053c2c51119000e16580030c4e0b1421880d90fae17ec05384df02b20cfc872866701a62f3411640a7814e0b2c21885fb0fae103416286270e4e005431184c30e06135c7ca811b02670e94196411b8596000c21885fb043e04cc0a486230e4e029c06c8627058a10343eb84c30e0614c417b8f95002a080c7f8832d0236138c0de8480826704cc16580d9086217ec31187270c4e0b1420687d709861c0c10f84d707460b24053816d067a28d4024894d1be614da0b6c16d122e0a6c175904e843f04cc16587270006189c21885fb0c4603640fe821f058a1f5c053840d09860e8c069822d8bee291210fc67f10b504ce16287270c4e10c420682cb0fae188c00185fb09860e8c5e640d3979a28d2053c2cb086217ec3eb87270c4e20e406c840d058a1a2c30c83e908d6136455286230c16130c3818be90746034c0fb81fd0b82060c17c827d060e087c5298fcb014e04cc2da8a128267204c40c87950f921f6c6d781331b25029e05385b510361dfc25a40a7814e12b4614421f8cca22d44e6848f0ef23cc42da8a9081a70b2c06c87270c4e0b14261870309ae2fa416480150992034c116904f043e06cc29088a109ea0b4a26bc66702d913263938627058a130c5f4870309b20b2c41c860b0592135c29686c505961c9c00a816d099214840d944d7914225045298b9b0a7239b424f8e68899320e41e78183104a)) (q (ReplayFast.packedGroup 6 0x4442c2841d068a10340b382c700560cec5c8883908e2060c412433b8682234419d440d85da0d160be82c7002a046c31384f70b0a044420e817d023616144c8834102ce0b04163802b0c4e04440c9870906de03644b4434182fa0b0408d858506c619b42b186390c7a0d1219dc2c1058e189c23b817d023613dc05a833a82fb0b0416380150236189c27b858502fa0d9c7e48217043611dc7878fbd0c7a3cec591417d82220b041b8842082cf059c1b881670ff20b1c06c811114d1059e2c2811b04f2103208dc6270b9e11ec2de811b02fa0bb40b3411b8d321a7c088811b068105f60be85bd04f604842f882e487a30444012417d805625742f9866712c102a60908a9880e303ec5d2402b8c4e1fc4203807107a20444015827b1f021fec0be85bf0582058403c80150b0a3f8c79d851301521fec0b0842514a6175c5dc8c06884b0584176841f0a6502a64268bc080e30f4408885cf02fa16140388161084a0bb429a8e6c80e31f7c015c0a90cc60f440b1815b022209ec5d78079002a128c13c90e901e61e64038802a81530f44176858507a2173c088817d02c202a4212c5150cda43d431c850f0a3102a61e885cf084a09e413d83e9030a02a434283d08153329c72580a91c111096088817d02c216143368b1506ad0f4608883d088432dac8728a68883b43d4267441781b229a214dc29b067907a60f480408223104408880790a210446208847b082204442cd87dc881b115c34043f9a0de04b21fbca1b0c4e17341fac41100490d46498892506a2242a1f7ca7d07db17d452943eb8b8a3e72149ca5b0735066e0328292817b1aec35c819a809f013c23d40b5816a02f423443e7833e1e7400443e18232168a02cc16100b10f7e00a8197033e024c04483e30d1a222c24443dd8bc61bba1ebca6908922daa1cacbd50dbd0c7658782a318910c2e79d8b7d00bd0abe09089f4852f01e4165829683470dcc709416b863a05aa0c9c395059905ce0c98a4882bf0ef438a84ad17f1029e053809d061601e40af81fd02e5057e053809d02be437c03c830b142a1a8c51f842e82e7010c351894f16d5057e0b0889307ad029e0b0863102e609040b0890d142a2f2c0b08a15034605cc51482410f12273c3398bc708d6029c16286230c52098450e81291352047435882af0dee10740af871682e70c2c03c8173000611ea100c16104010c2e185837307af28ac2fb8a14861705844438c1306150f565f289d918b50f1e31e8806877b1a5414c82a31a150ed66ab8d3684a70ef45d7417382c230920a8c17302a1030e2b980c2800f19e4003404d84a6013219cc07906710db6158875c80430044010404786da011a01bc60f006d027e2b0809e810f228c04343af816a0f52112c2170449072611181c8875318fc26543a583e21dd21ccc3ab076907060e0849280f701ec03a439387120e4a1a3c4b113290ce610d8782862716143b142918e42216a05dc5ab017508ae20b811c8393085c1f740d785b20c3a056cb3900971e6c5e3404798160b2c2058abc80270a4400982c9008e04bc012404780260a441154013858a186428682cb0026012c2fd80d901ae11c405683dd209602741e88a310fb24092009c1c90626307c1488047058a2d8c79783b909c22f1c318800f0026154413a891b0c4618a4196842108d10c4e20281c9830a0b140e483e9013a0f440be8bc7204a11ac2a883130c4e407c14882c514c2053c81285550aa615445e3804710f60ce47e7879f04ea22a44b4433983b221342eb89fb1dca3c0c02b90c2862709047898300839342bc3a5404785960b1416480470626448408f86230c520fcc6bb879b131e11940c086871cea307c05082d905ee279c0e48968862709dc08f87b5034d011e5e3804707f10a4619c8afd05221014355901f073210241f983e90d16009418983471b9e3b9c65c8057127e09521a3caab05463522189c48d1c3a38d463b893f10810b964b889f503161c52148d0f106262d8c1898e750bf6307c08f83b91e5e154c2aa8011002628d417982e505b20a4456042e585e60b940f08ac0862743c473a86aa857b1c3c151845880430084058855684e7038c40090390e9a1bc481341d78086168c1e3853f0565070e1c88fd516a5064e2698ae915c5027e2a8855b04e62dd2031c70305ce0c4a01dc45f0bb100be01d87ef18e200bc66e402d824a00541cc809f082606746fc827b0386017c01685e1100a11ea016c27b0732027c20981251bf200540e190211f2a019403182bd033a00b40d987290a5215b4441881513160b845d58472813f318413d8277013e3eb41cc82eb0cd219841768125002a075c15e856d0326088c07a846101f60d1c14585e6832719a409280150cc2027c0eb82bd0ada0e6417684690bca2e4204fc399024a00540eb802d00ca117423283ff1f32027c356819903260f7c3b98c3708dd01860c9806087333c24307803716c600e65d8803d11a500de01c8cdd006e35ca0d7c78b0f4e06ba1a0c0a11f5a17c4354414b8032003c3df811914da052a199c667121e21c2141cf53076e119c14143239ea61794350431588a62632159c53d1fc602c40f181ed0eb200ac1a182b301990c1e7c582bc81cf039c383424980f2092423d42db980a0a84511405f80ca017a140c691155509c6348855c849f22bc4c042038cea) (ReplayFast.packedGroup 6 0x2d8c79c8e75001e11ec437827c8153069c2078712811f1b0470a40118ade12648468fc6800300041658011148200440008bfe8023044c09080a904fe00040768079058e15ac00882c300f20b2c09285ff011e28a449a8a2d0b5a2fb44118821106a1e2c0128a9d055613a44ee89ce811f0b2c1c9861f0f5500460898121015209fc0768079058e15ac06980dd0596289c4cc8a8b12ba0e4c51684b90f762a143b582c31e76023c8408a5f022a0f0c0088697140e12ec70f8a8682270484163811302420b1c03c85f5025d04964dd89a90e8a244a090c12501a6037407f82c7024d004600881212085049e03c870d0bea13d2092c0d303460092089c2cb144e01e41658a8b063e2572054c12101a602a40d18968815302a409082c7052e27d2054c0d301ba02a407fc4830ecd02a60908001065a115406980dd0022049407f80a90b2a00bc13e818d1e961e6c2a785e70c1902a603c8a39059d00060008411015204844b440a98002173c163807901520b0c097841108da03b4008802b10ca2d9c872811303c104560088121123d02a61fa8000811f26e45378a27128a3e0c1c9400188da03b4008807905960b1c09082c302d2023c13f8f53015211b47a9812500220fa406980ed00f203fc14b812f17820a540d88959000222cc2978b5512ee0a2a047c21d02d2049c08a8121058e01e4157829704de04bc0b4829708da0fa406980dd0022049407f8b9112e22fe4508808f12b206a422681b8835314042d984aa811f2e440008b930e2a1abc173808e815302a44c68949035228541238f830ff905a606981a3177905762fa894081db01e4076801d01a503b6157801102420b0c79d8a99004a034c090824300f20dcc0d181cd040a05740b280ed09ca06040b441a3835a0874333872101ba100403c85bd0b8a02f452a825d03460bca0d6c1ad0cce096406e80bd080106b646782590e420374333812500f2049c161855f017a40240d684c3060219dc10641b999ce114470b41ad86e621c20c7ca991ea627d20b4c16902920b1c03c82cb12921c44320818f0ec21edc1c98a14829f0bcc0f089ef113d0536316873081e3199c148401195fa004420280f1029a053c0088afd080a06b415181211ac106b600880f1024a10140a681b9035a32ea0dcc011080a0fcc078814d01fe2e4c77481ad8d2200920a6c01101e2101457e82cb0d562712078c0d3029a0dcc078414d8242407c0088405035a06e440b898d029a294a0dcc0d302420044202846d14d21b845dd896908a6111c7a98d4e835b01e44a48079059617d44ae40f1824200442028a68802303c416181211e5e0ee40088553035903c603c80f109c5063656086af12e2121c50840f1858603c40928afd031903c673a811f065a03c457e80791efe060448d81450c8e13ac24d865f08d2141419341a9942e26bc5258a65047a2d0a0c6c3b91e5e154454b418395460a8c042417d8f0a1cca0b3c9f5066a3eea09bc1610039046608c81d68237189c10a40efa11e02de0cc8045033a01e400a80b708c212ba041c6290e5901fe015807f0822148a03fc627049611ea03ec5e50319014e0fe81f905dd00d644a8cd8805705f420383e901de09ec08d862709ee09e408880250056020c09b8ba700fa385470e8ddb0af601fc01a848d1af61d4423c8a05176e110c716805310aa389203fcddb05d637c402987970b6e06e4716407d82fa0fa4088827b080e00940158627023609e427b80ef010604dc0198ba703061df43a3807d01fe059c874827b0222046c3138279004a13dc077817d07d2101c015808300fe04de1508c7680ff0b0c088811b0c4e09e401284f702fa0fa4203802b174e01fc6ed8e510b062b741518255088633e46c283791ca901fe08d862704f213dc0888ba7054e09ec012817d07d2101c09b80350ea2099c10585451c3a09546dc40358e821ddc0c1848d1c2a00d403f41378236189c13c84f702222e9c16182a7004a05f41f4840700560bac09b87870ea21f243bb81831c2a22c44a68ce4830700cc3c7413784c6082c17d8e86810732947558ba70af6381c1da82550242253419e402b822205f420383e901de059c13d811b0c4e13dc13c802b194a39247558eb11d762e9c226857b1392159439f402b8222009407781670056046c13c808317e60e82041c0ef02fa060c8378111004a00ac00e840707d2059c13d811b0c4e13dc13c81d3026e0bac188808306aa083a09bc02505de04dc0d441d3943e264c18f8350830704440778a69022203bc13d80e116d505f60be8111004a046c3138585163a0794077853d02ce00ac13d84f704f208c418982ef03060c6449e856f0932074c0d4cf93118e2d3c2be8ba704a9060e08d86270b0a2c74077853d03ca08c41898111004a00ac00e817d0bd216340b3827b09ee09e40c182f90352074e7938a6883530d645888a6b0f1e1ddc3a88ba10ba232bc84a8e508307083c4f181d51e4e2c4432a88c703a62e7c76b417d8222009408d86270b0a0794077853d02ce00ac13d84f704f206541758b75063206a432a40ef8236189c0be8183080e189c08880ef08ee0484432896881df046c2c282e902ce0f44015862709ee09e4236801507420c441878b750e1608a423485e501dd060e015811b02ce04bc1e8417d86fe08c20b3c17d058e005408d862709ee)))) (q (q (q (ReplayFast.packedGroup 6 0xba46b1831d032e067c0e4832f075e01d2032c185091e1ddc3a887950efa18943bd87a10ef23cc430c85910b5e1a4c032814905e6346486880688133189c01d8059008a00a4508809903920cbc1d784891ac10266313803b0eae00b4247877b0f421df431287770f2a00f40a48045069a00a40c282f321be01a468d8d450256040c17d83250ba2080c1684069891e1de4798877b0f421df431287770f2a1d440c286190b2216bc34980651a32344c0cf892304ae34541c18d1680cb00f4095810305f6099404c82d1064203a40d787b30329017e4b490d111d1016613b802902ea40cc1a9870b01ae01641d78fbb092d016613b80290076048c4b4404580762e4401482cb002a0b140228197033e0f9c3ce83e3037e0b7c7bb404594d200ee825803b008609dc31380290596005402290331f4e37cc08b858b05d2011413b80290c4e0b24016817509a2018c1a98123097d011616580d9008a052c165832d0c12165c001862906e620e434182cb128e1a8c076860712fd011601d82cb0b2e0bbc17b863d008a1c0c85489d0808b000c165859705ee0bbc01d80290596102c1208043002a26042ed8b6b032e19c42708a9300d2050201dc0430596253a016c2cb005a1a8c012402d805200b40cf8024805b0cb4304802d00520b2c00a803b0c4e024c4fa80b5215e1e6402284611532263451a81bd18050116234807513ea15c41db403b805200ec0ce8024807700b401489f5008a02b42ad8059044208a401d40598f3a3eca022c32d00520b2c00a817707b606941f3907f16da0a0c54c81c114a614bc0f4402d8052024c0168065065a00a4165801510ce119401dc489004900b6014824102c20cb4012819713ea1824016820718260c8c234402d8c1202d401680fb215a0a2a016c07502ce11a2014c017059609dc1648627129600b432d802900c60e842b7803b09d225a47d9855b1672225c1518aec80770b2c16482c5002e00b401483a10cb609dc4a58a9509d6271c0aa8968805b005c28f82cb163500a60a980178c4e001e857832d0076001c00b8197033e00a4297802d08661a82016c2cb0e4e29c400b803b000e00a429785350d7a0dec05082fd0242067419684690446162c0ec85ed145d00a601d8017033e001c393832d0596013c0ac84ed0912118407d80290d4e162c2668a2e80530cb4165803b002e001c02784ed091211942968a71002a0dec36282771695005e003803b0e4e0b2c538832d0e7a1aac33e8f99002e2704234805f02b2090436385030fca0b2c02780150a5a0b8c00440178d562d840b087fb002d001e01d82cb14e20cb400a80290e7a3e640038089016e11a407a8ab4800f00a439e8f9905961c9c538832d00762704234800300b23eb400386ab002a0b1404980891e76026c00a8737078900a6014803b00060b2c538819d032e13740cf8a53058a057c3ce828f086a1dbc2b1837b184100a601d81850e4e000c1658a71065a1a2c014819d032e13740cf802d08c21224022822b01761c0c34d84bd0dc608045e18173199e350c6b38d59007e0cc2022c32d08c211741e686a10b4e013c276402d80061a2c30c8295005a256406e858d0b22163c0568277024a114467a402980760b2c538832d002a1cf47cc8029016a01140778f4708d20a3c12981b50b4d03be7dd815900bd011600185df178100a67d68727000e1aac5b0803b00060b2c538832d008a00a4322409b813610cc0d9409b8e7a1aac31b8b61092900a639e8f9905961c9c538832d007627042348fad000e1aac014801500be056412086c70a061f947ca8885086e002202fc52f09f2005e7d68727000e1aac16580150a5e167400b8534808b00540b080450ff6026c02f8bc10bce2cb458c409b811203ba01dc003007625a400182c5059200ec2e98b8d09ea009201dc72700060cb4165802d0cca0b1413b894b14e21a2c30c803b02662efc0dc8bf902fa284404d8591024216bc421881901021f240af839883730a2c21a837b03c1026e30c8bf90d5e026c0be41338c320c2c0328bf90d5e05f404d8a1080770b2c13b894b0e4e000c1658a71002a3e5445e832d0d360dec5c584e30266184401d8bc0835b0bb438a41a9858a053e0a782f68347046413e41a1856208ba0cdc4b10e0e444c3bd85f70e5d031e0639078832b08e40ee418d86d22fca031c06301730b144d540638172290c37f890702ea018c30c88ad01c6283411f8879031a01cc04480931e3205fc3dc8391069a26240b0838109c21cea0c6c0b91486038c48386ff02ea283443c88eb131102e616588f480c7241c0c686ff032a066c16581690d0e18a431180a100c61cac05c40638c461a1c31480a1059605a460e806301731a7435e81731139018e0c281a103021a1c22e811f097611940318fe103b2213428d8bc1199e350c6078a5280c70284248806301722e420cdc18d0dfe3c343cf8f6b108a118c22e8c1f0c521c045e08a34832b1bfc165816901b1063659886fe82d315bc0c0816109cd049e0b081d0824b163c2c88e4e8243100c05084c10335045617882f3156e0dd2089c9c1109503b600a80d911ba0ce442540e7858a448206ec5770bd5034e35a90048153160407340798152173c03c40a980f2137c3558589146501e603c80a90d5606542c483bf034d02a603c8587041202a203ccafd00f2) (ReplayFast.packedGroup 6 0x52a0cec8591cc9031e11b80c6805300a417f419987fa1f320cbc1611fb901c630a8070810308b404041958d060bda082c23b0209052e0a8814a825f04bc3d24155823a0554305416d8c5207fa055cb4d02da297484884a5104d014607780510155064e439801c831b244469440638136018c81b80a8822302ec03a403b8076380a049c2ed034e044413e84df01261374174900102b201e43cd8aad03422ea2028c23f00f5013e2538e5707963b8a000c001009d005600a805082fb00043094115802a04520bbc001082d02f600a80bc82cf005420a415f8002064a0abc001118502ae00080aa82ab000455f40d18002034206ac01501a9054e000840a829f0004417414b802a0e1a051c0010145051e00a8ab6828300542e54133802a128a098c00104d504be00083a4825700044364125800224da091c001102904660008c42822f00044124113802a2dd2086c00117c5040e0008bc28203005436140f9800211c207ac0150ae903c600a810081df000414f40ed802a21a2074c001073d037600a85ba81b3005442f40d78002235205fc0150f6102ee00a87a28173000416640b780020932056c00111b502a600088ec813700044714099800223ea04bc0011201024e00088f48117000447f4089800223da040c00111f101ee00088e080d700044774069800211da032c0011205018e00088fc802b000400a402d80922c4a014c5170a39007e15e800108e2007c0148a82803f007c19e8ca50bf600b464e401f80c6007c637402d994e1134016406380961044652404b8c4e011201ec0071481007e19e803d001a097c3be87c90aee012c64e8ca505ee020400f83b10766129c651813f08fd012e4d082f6802f005c02540619c220024030800303f207cc1658063121a0074027802480c700240308bc7059620e40238723058a43940fe81f903e611ac23e8063001e0eb447883cf115e0bd2031c01d05a5018616588b901b20fe456586bf058a417c004806105a5003e0ba800911d5001e0038065001d001e00782cb058a001c522804713fa23d44d582691469001e1628007001e0e2452180630596262447a80c50da5006e7008add1d29003e1648a0c800f0b2450682cb000e02e451a88f517b22912003c6670c4e1aac39388bd0d4e000c30c88ad0cee197c4218d7f058a0cb40038bc709861e6c007801b01f201ac2348f2f017e23ac79d858b00d214a42d383bc80d3145431380f10a4d019616582c5146a23d45ec89aa809f013c2754061803a04dc7ee405f805609f202cc07b05b20f8a028c7211106215c05e8d7f065622ea01fcab306f500ee703803b0bf6336a01dc0c1023e000420290211cea00ec196847b14e23d943148e050e6a10f44f5403b818238241038beb062900360068e8a805b12b4529400d85b63af4028803b1d7e00b419e8e0b001a3abc45b803f15ba3b04040801e807700b419e8051001a3abc256803a80a30034757802d067a114422682951a723afc7058ebd027e15e475c89d3195100ee006803b1d5d0116000847a801b3af42fd840500020114797910508f600340098eb9087a0a52022cebf005a0cf469c81cf040e0c52016c2db005a1bb201fc4b10077444c705402d9c160464654803300023f8c01481ed03c601440338e4d1c1615f4745875f005a1ddc74187510f2a0bec1318131054e0ca4872402d85b6000405880490eb23f8c0f681e300ce068a014c04905650026004827721120b2c00a8005005215bc01d83a109b600b201dc0050073104c012402d82c2022c0894029800a027400484e5004a0074004827721120e840c6812f059601cc1628421069a00a4016890109e641b4547402d98861c5c1c8831f0f76244c3f688d8805317dc515400984ee1a2c00b83e90b9211ac001841307fe10243558a6900120bb401c40098c3225a4087842310ca10b406e8e14800b00a4016819d0c4e00ec0228009033e28440cb82cb002a0b141f1800503c100b6313803b0846002601f8009002e017c01d802d00520b2404482c500b2053c165801500c206643ce815713c604342a98209030500fe01d89690013017c01d8065063a00ec014819d20fe01945fc8715005a0024348803b00be00a483f80650c4e12f40c28619007e12c419880691ede0d1c3e387c3101e3cc411a865880d315744748ba3070a2562032c029033a017c1628059029d017e313800700ca017a002c939044a065c0cf83e70c02055c1f1863b06f6154c197800480bf017c01d896880bf189c022802901260224164803b005a0b2c00a801700c6017c5fa862902421b5c4ef848900c6017c5fa862908ca0c141dd866c80cb011416282ed05d200a41658015044a01940cb819f07ce055c1f181470aa601a2032c627008a0b1449c82c9005a018c02c82ed0012437c4f188971f262fd404b84d48013011401d802905960054032800905d20bb438a8817032e067c30082330f3a0dec04982c51f660f7c14585490aa6164c034c36b21e900260328059007600240d48714801300ec01482cb002a0674030819902b600243ce896880cb0a8c02c803b04ee189c0168029030a18643ab848f0ef23cc40328cfb02fa01a467c819f21a233cc491825719ea0e0c67b4069829233f42f68691015233da032c62700761d5c016803d00b201141a680290c3202642c8888900ca)) (q (ReplayFast.packedGroup 6 0x23ac007817102ae06540498096800f1864005801f009630343f48793000d012e326884f0075006e00b835d00c9005e1648001143a0b2416289a9002e1d343f0878b0592285430180eb17ee0ab45e886b7181a419413f841b00d6000419683e905922854064805d0016164431186290592189c30c89f7144a40543e78e1f0d921ef40a28757208e204c79f837d0966182a00bc2c9142a005c06480c720f208ec49a80a712f9005e164806a800f012c5e8400180020b24035862708d6001c00282c9058a020400d8001002e01bc0648a2b00ee279c146828b10fe232c2ad902d025901de16280010592189c4d480e308d6001c040801b000a005c51580c900de09fc023805120ae1d343c582a9009709845e3401780c228aa000c01b010211ac00382c5002e000402589bd133a0324071807700062a3c08580fd12c20c6c00789ec80ef000411f80810096006c06482c5137a415c3a7876104d228242358005002e267400386230c5201e4547815912c201dc21382bd12e228044f64079800208fc040804b0036032416289bd20ae1d343c580e305921c5c03c90548097000411f8017003611ac00382c500c2012c05289670192266c07190570e3a1d3482a878b00f10296000846b000e012c11f801b058a0024052801d019202d41a6838b0f761d4c0828bc4816b018428f4001802e0204235806500f6001403080a506e6000453440a580c20b1431481610482003c4df8127178e054436c886280f30d342358007058a188c0058005057a2e445348bc707e209fc79d82610552037c234811f088901d609b8192802f072c3d2801b002e032c1ad807508d600143d280070c4e0b14311862902de1fdc43f88cb127205b4260807880eb11ac31380050102019400382c50c4601d408f8ac1016a0a3c2a9910480eb25a4534836b13cd005e0e587a5010211ac0038627058a0b2400b807506c226f400280a480eb189c0e580170f4a11ac00382c5009601d438e89bb000a0d6c052c27304fe01be0b7806f158101d61ad81cb002e0b24077801b058a0e4440687bb036e3a0200dc08108d6001c16282c90016285403a898d00a2006c04489ad14c605fc062835b00961ee44068a610d260e2a03ac2c9058a11ac0038081014a01d40078bc7224202fa052c949142a0224531804b02162982040c46b000e0b1416485f7142a020408c894905121eec3a98089087626b2040c5f7002617dc03a82c9142a1b2c23580070c4e0b145e380bf0f36039c343800f15621e944c6835f021a1fda03ac46b000901be08f8968807b298c044821f048d006e04489ad021a2002005c0750c3201bc01e801b178e002c313829501023d2c06e88ca810301d4005862703220f4a03ac62700160a5400d8bc70182211a037c06f001601b406e406f88d6002c31382951ea6189c508400b8016006e00d80070826189c00487a50845006e1f480048017006c1f4832d0c12189c16482c50036004c040800b179a2ab405a80a505420a2c1b4800c801725241f48bc70026039c03785a507ca1194343818102da01d4067811700160e8c14d82d303162292067c2db1272284203ac0b70f4a01d41ee816e81030b1400d8081017f18243138013155a02940b0863108d20a6479d854c814b1e944ed40818c4e0b14164801b07d22f1c00980e700de16941f2898f02d21a1c708816d0102165405f4081819e0b6a00dc01b0026189c0408ce915ba3512040c2c9142a0b1400d8bc70026189c59e802f0c4e1994130861905460ec43e087c5053a3d0440e8ded1e7638a42ea80a5227e17e435982db0e3224e40b6866f0dee26b200dcbc7058a0b240308a1501f21e94003846b04c2004c31380030c52188c040801b142a11ac009862701e20c7c00789488103020452640f184ea19042a88fe902c209040aa89e30a8e2f72070c41914f600f206ec7a50012189c30c80dd007a038414a819114f5038630c80dd007a1e9400482c50c4e17ec14a8f3b1799037631387a5001209f416280dd052a18a423580f906062fa45ae8e9b02da218c0248563098a0c2409782ee81bb10640c88294809b2bf454c89f519b200ac69785810a8633bc32b85ef0a163444317804d15fa3482026c6d103321ddc0268d228083010464a8a1b0a821c7a052c44b014901060208a1b18da0a8400f8f330e3d01061d58041192a31b450d82a10e3e007c07082b121ca0cbc648819b0ba2326c06e8c9881c30fdc13e40dd98da0a8400f86e101c21c7a033c067028d02f62d6871b017a20a441d86f517d902f63aa876508ea084c2e1404b8cce012c00a86aa80970fa402540178192043200ac015002e011203cc12113d1005e33380bd06660dac3908061000e0504313800501fe089c6bf807904fa005c0d089fe8157041c081810c802b0ccc26f837106e60dac05b801507de173c33381c709be13641f4806108d60b14209840514a61c240c7831d005e2fe41388a10802b02ac06e833306e614bc2e7855f0cf2199c32f836b09b20fec20280690b2a03c42ce8433002a13f47a387e281570ccc1b884df06e602dc1b584d90cce172423588cf082610140558c5f0abe0b142ca8bc70cf219dc18087090a022482055c8cf00c20ccc1b88373016e199c39087030db21af4321814d0bae02aa06ec6670e421b8c06e829082fb04ac0be414b9382) (ReplayFast.packedGroup 6 0xfc00f8b6f0032061c5bc404b8446086c1148059057500a64b886af13ea28445c880291386026418e403f800220ac1d784688007000c01f801f056e015c0258001008d012e001804b003e09dc15887a503ee4074037404b807e000e025808b0782012c00182770f4a0914048829b05a6022c541818b002a18c40cb8f5b078e014a025c01f0562000c015827710ba015c000804716d5000e02582f70122007c15880030bf62daa001c04b05ee024400f82b104f201440008003026a2daa001c2f701221bac0fc816105a6228473686411086000a025c27704f2000401f801f00ae0144025826d05621e940fb81fd0b820bcc09e81950df2019c2fd82f30bce162c57d853b00d5019e0d3806e807f0dbc3d240319d2e1e940578fb08003001c04b82770a8600043d289f5014a1154014845d0d5d00a601589711422270c3ea8749006206b2000c0010bba167c22f80288003029413b8097005600041b7804a8003029413b80970a8600fc05981f70b8207c4033805100021b5c01740018056000405086dd014e0dec04140a1860a0284053869b0acd029e0a5806f802a123414c819c80cf0dbc052403f807e029413b80970a86080400a82ed05c900fe0528277012e150c0fe86e103f607ac0fa82e5002a4074318825b0c4200fc127852d06de13fc033806e814b09dc04b802b0a862a0c5c882d301663a5c3d280490536062c5b5801511d618c441682411fc2096c0ba80a500123d44033805700020dec037c06f014102965c882d305ae1e94048808b1506091414d82ef03160f1c57a8014812f025c2a1831d13ea09e4508827712e2029435780c310263cfc4e18455000d029622e800681333cf4061409781660b5c1818e970f4a249c04b8099009207c40f3836f003e014413c885d032a1be461982f321da201c287843e813302cc74b804905ed025e0598e9700921ef417b4093934a003c2d889aa81231e94045824506de10a47e486f9058243940248e9703f202cc0018e6c81170d8c3d281bb06ca1be41a4808b00921972045c7a5058206ec1b286f9069212dc5af808b0f020bda045c72506ce1afc37287a50113054c6054015929217d400a401b803617d44a440878712007a040cfad005640a203dc039008100a615c802880f32184447896480ef104c03a8409011e01aa03ac03908260fa403a840900ee1a4476d84f105462b741bb8fff1182110c09f8ef280eb00e420983e9081201d403bcaf909e23b6203acbad11ae267c3c7854b04ee1dec7fe861b1cb500d61d580350dfa11343678dfe80df0c14344406d92aa17cc031406b87da018a034c2a7003d0006000817c80cf00047d24063800229f2030c00102bd017600081c280af00040a74051800204c2025c0010255011e0008124808b0004091403d800204ea017c001151900a60008616803f000405c401b800202b200bc00113310056000895c80270004045400f800226e2005c00100890026000800f00d2118422e80450056002c00486e1002602e45ca82bf1f9a13bc13e809d012a023405b870480271b8400986db085205da009c001008a002c0ed400f80021b8410b8069089e002c230807d00023f2405c400b80021b6c36a812902ce002c0a98069086e1db46f081ef00cd002e37086db0daa04a40048305012225b47f287a517210026000845f00d1001e0008068800b02ec187400382e640ac0144001800e005c00082c5000a030403080030f4a00245e3826100160d744de88010e9a1e2c5e88a7280172ecc5c39038800b003c00a83e9000a001c00b800b0c4e18645c889690d5e0d3420984050b1e25c4332802f17f2015c82387391026206c0648f3f0efe1ffc072841b22662562007c00f00120f8400a8413081201cc13f800700020b14432804b0155003e00a8001058a18a400783a321ca12dc2a087a5060603e40b681bb0ac6046c5e384c510c604bc1848342801f09fc00b8007047e0004162800f003e0e2c1a68656801f0b14003800117662f1c1308015002610141628f3b04fe0fa400b8007047e0004005801b00960424062898d007a0074023800f0341012e3a6878b048d006e017823f0192256483681090e9a1e2c15489b3137a006c1a6835b00ea259a00dc23f019204243a687e11782256c82a80e50dc21bc42218d470502116a009c27f000a005c003823f00020b14313861901c229a41a68bb3003e0e4438e8bc700260984064801a803f2ecc3dd87b30ea61e2c08480c9048d006e13f823f021241b43a6878b055207145de89bc802b000419640058002001400a8985178d00560028001002a35dc5e34015800a00041628015178e021c069825102d900560368968800b0ffc002400780020264162809b000e01ec00b801b00ca1fcc3dd87e720ca106c31382c9002a2f441308bc7000a102420987a52086022200dc00101320b1404d86270592005c0038015128a09fc5fb80a900c20dac5c8401580f60d6c028878b0f661fcc1c880650e3a025c00a8bbc800f005c00082c5000e011c054809901360d3c60c8bf708361e3456287a900c5001e02580090036001c3dd87e7003e1ecc3c582c501362fdc1b480a88097000404c401f803600040058619003e012c02e8c0d01310176162809a800f000404c82c5013601940048007002e188c31482c90e320a241c680e902c2))) (q (q (ReplayFast.packedGroup 6 0x11418b830f0226018411483a90042019c003801f004a00544018032803701c4027801b005e242a011c5bf0b8e00ec022802700460bdc534805b03da078c024804b0221009e2df85c715fa01140998023004e0c5c1738703067e0c3c08a8221007e0d2a013c071009e01b2008c001000a09f2006c00b000a173c00c4005801a002c01c83a10016104c13b827b000a01a40bc8bf30952015c1eb400d80d209dc13d800b012a104c01c80050a46003433083eb006a1a2c04683e9004e102433280110cf605ec1ec8023028d004617587fb00aa004401482d5006d009e3308bbd0102001403482ef0012010c0a282df16d60574031804700a500365de80350c0a4174268800d17e602c4175888706ae0022001c3e900f600f40138003134500361d3800c806b0194006402180420032001c003006901c6001808e80d70a9c210406780fa0032030c39b0019008e011800c80bb000c0424059967e003202bc0f30019015600187d080a7000c7c9404f80061232026c00312b1012e06c800c808b2c1c00640438fa60032020c2b5001900fe143800c807b000c6fb4037800637c2019c0031c49009e0018dd8803f000c71b4007800638b2002c01904ee001400f836907fe0114003401f84ee104c35582e905da3e747c58bbd012a007c1ba802711320ffc18340058032025413b809d003e00e4019800505ce0bb42c58057074100160018095082600e403b82e907420be460e8179013e0014187831101ee0a1407982190df61c2c8518167089204741ba80371f26072c6f88d7b0fa23e8201dc053007900ce20480188063035c017820e804f155c3a1802707b2050a014c0031bb500960018e14802b000c6724011800638d2004ce0700070024021801100060bc44af82f2802300240188afd0fde09e401581ab0ebe1ddc3a8800b00220ff400a401180160fa4001803100560bcc1788afd0022002456e84f107aa06c420881fb21ee260a00ac009002201040018c8119261eb46554011804a017c00880330f1e1ddc3a88015000600240008043054609f4178895f009a013c0258cf9054e00ea012c02900be004400a803104f200fc153800300661e3c3bb875115ba009201fcadd003e02445c44025804a3944742803b80aa0bec13140158012000c02182f28007000c008cafd0061000e00a80310056002c02c8a6900120bdc2e7805b012216fc2e3901d002a00ec005805905ee04e40008009002200b40b2800305c22cfc0444003801601641f48015154243b42b1800303f2112452789e305a500b602d8a688023005401d800b07d2016417b800105ba00440118003005a01240f681e301b20442001c003030613c201dc03f002a017400f809114d1000e001803a80bb00c413c803f05d60054004801f012201fc0d5805d030a01ac15e8485119101760ed84ea807f005417b80090085005617382e9005201740048015007e018403384f0807f002401f40678f7a0dda030c905195d0176030803080530fa40054015802a002c1f4805900510056004805f002900a601484f0802b069c02e8905002901760048cae8063002400c402985462302004c009013a002a004d0af0012002c1f4841300520b040488031009f2e344b4403195ba0142014c00b011a09dc004801f07fe001c05180fb008a26dc2548147016e0332004d0af001602740058095011a005413d841300ea192c039807b07d209dc1ff802900e21b442788add0eee3cfc003845500120c0c018839d0f7a022c02e818100cd00268218aeb0c8a013c00490fc8053002c1ff8277002a09ec20980750c9601cc03d83e9003e01c436884f115ba1ddc79f8007014611547a38b7f00520edc575864509f2013a038ced90cca01cc5d68db11d863944038875f0ca6062430e816b0f2101c65d6810f15fd01761ca804f08862bac0768dbe80b70bdc24e8b6a807f069c00a402f805e002c02c80c5000208dc0e5808700b6007c01f834d00e201cc04a827b0a4601dc0a4883d020e08440bf81df0f72145422080d1031a01745144071803200fc02d801f001600040038b7f112201c2010c00100423c82044c13304f9021e01f86d705d21b74333802b0016000413e803900b6007c04e809507422c1c002866b0791016e1b8803f83961e94005805914d1003e160800d810e003c4d4800d136a00fc04b8099137a26ec20f848b0e36244c325808912ce016c0c389a4807f021c4d48363001b003401f87df122500fe04b89bc801b025c4de8097013226ec007809b030a269c00080a11356024c2d680bd0ade0074274896706aa0dc401f800c81430dc44d387f912ce0d5404d80c500b21e9469b4099937a199c00580590a45025e2f9800e80f30164012406f811629a2035c3e90491019e17b8c2305dd0196580829280c31044005405f8016016600081da80af027c0028b070045012e0258df080a717cc03c405197123852025c2a31a31004e03285f30025000e1528002808f150453440438002017a01fc1e507ad00ee01d82a31a6100a602180211d2d0066000827c800711146984001803200a400082b1003e0db419780d32242018423284630a920c341cb40018032001c232800108c6011c001896880530064001838f001500660018001000e11547a3801f04f209dc014803f06c600047a38019009611a200cc0011e8e) (ReplayFast.packedGroup 3 0x9ec13c81ab034e058c0ad80070016171c2df80030012003417888df2066278c02e8afb00b243b2006c00900020614002827900be09ec0d38afd005606ac00583e902c640741b5800d01b63eec02689fb00a2268c014400d8002017c002827b203a1e944b4400980020614002827900be09ec0d38afd005606ac00580030b7e171c003815b203a1d6c034808300120b9c1ba8fa7020200fc19b89e3008203d4305805c8013000402f901d0eb60014004835701aa00fc58a8132800f00142e7800a800b0004005809d003100060058079001a002c00280690002017c0088afd0b8e00ac01186cb003a006c018802d05ce)) (q (ReplayFast.packedGroup 1 0x2001c00100be003c0178001000600161b8800480070004002836f00062672002c00100de01aa001c5f3002d00060028afd00be00040c280690056) (ReplayFast.packedGroup 0 0x100be000c0078013000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27321 : (runProg 6 (evenMask 217) (s27321,get4 s27321 0) p27321).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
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
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6235 := (m.poolC false [18, 20] [46] 0 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6299 := (m.poolC false [20, 24] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6303 := (m.poolC false [20, 27] [46] 0 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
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
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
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
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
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
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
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
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  intro h22 h44 h48 h54 h82 h84 h86 h88 h90 h92 h102 h104 h106 h112 h118
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27321 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3741,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z719,(R (R (R Z5676 u48 48) u102 102) u112 112),Z719,Z719⟩,⟨Z1852,Z6578,Z1852,Z1852⟩,⟨(R u63 Z2820 63),(R (R Z7235 u82 82) u92 92),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R Z166 u20 20),Z4332,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R u22 Z1025 22),(R (R (R Z5849 u48 48) u106 106) u112 112),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2086,Z6769,Z2086,Z2086⟩,⟨(R u127 Z3057 127),(R (R Z7573 u44 44) u92 92),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z354,(R (R Z4899 u48 48) u112 112),Z354,Z354⟩,⟨Z1355,Z6086,Z1355,Z1355⟩,⟨Z2330,(R Z6934 u92 92),Z2330,Z2330⟩,⟨(R u127 Z3252 127),(R Z7843 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z557 79),Z5147,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6276 u44 44),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2550 49),(R Z7052 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3826,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u79 Z747 79),(R Z5736 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1879,(R Z6656 u44 44),Z1879,Z1879⟩,⟨(R u88 Z2892 88),(R Z7264 u82 82),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨Z194,(R (R Z4500 u48 48) u112 112),Z194,Z194⟩,⟨(R u54 (R u22 Z1094 22) 54),Z5956,(R u54 (R u22 Z1094 22) 54),(R u54 (R u22 Z1094 22) 54)⟩,⟨Z2142,Z6831,Z2142,Z2142⟩,⟨Z3109,(R (R Z7679 u44 44) u92 92),Z3109,Z3109⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z4990,(R u104 (R u88 Z395 88) 104),(R u104 (R u88 Z395 88) 104)⟩,⟨(R (R Z1415 u20 20) u26 26),Z6134,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨Z2358,(R Z6972 u92 92),Z2358,Z2358⟩,(R u127 Z3291 127)⟩,⟨⟨(R Z612 u92 92),Z5432,(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6334,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),(R Z7115 u92 92),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3585⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3874,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u79 Z785 79),(R (R Z5783 u48 48) u112 112),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1923,Z6706,Z1923,Z1923⟩,⟨(R u113 Z2953 113),(R Z7295 u92 92),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z247,(R (R (R Z4660 u48 48) u106 106) u112 112),Z247,Z247⟩,⟨(R u88 (R u84 Z1213 84) 88),Z5998,(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2223,Z6886,Z2223,Z2223⟩,⟨(R u127 Z3162 127),Z7731,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z449 65),Z5019,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1493,(R Z6182 u82 82),Z1493,Z1493⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6996 u44 44),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3351⟩,⟨⟨(R u79 Z657 79),(R Z5589 u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R (R Z1763 u102 102) u106 106),Z6440,(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨Z2684,Z7148,Z2684,Z2684⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4026,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z917,(R (R (R Z5812 u48 48) u102 102) u112 112),Z917,Z917⟩,⟨(R u104 Z2007 104),(R Z6731 u82 82),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u90 Z2995 90),Z7414,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z4764 u48 48) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u90 Z1268 90),Z6042,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2289 u106 106) u112 112),(R Z6909 u82 82),(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3222,Z7767,Z3222,Z3222⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z5053 u48 48) u112 112),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨(R u22 Z1520 22),(R Z6218 u82 82),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2533 113),(R Z7028 u44 44),(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3434⟩,⟨⟨Z697,(R Z5623 u102 102),Z697,Z697⟩,⟨Z1813,Z6520,Z1813,Z1813⟩,⟨(R u113 Z2743 113),(R Z7191 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3767,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z723,(R (R Z5704 u48 48) u112 112),Z723,Z723⟩,⟨(R u104 Z1857 104),Z6588,(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u127 Z2840 127),(R Z7244 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u84 Z175 84),Z4368,(R u84 Z175 84),(R u84 Z175 84)⟩,⟨Z1065,(R (R Z5865 u48 48) u112 112),Z1065,Z1065⟩,⟨Z2104,Z6783,Z2104,Z2104⟩,⟨Z3068,(R (R Z7638 u44 44) u92 92),Z3068,Z3068⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4911,(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1382,Z6098,Z1382,Z1382⟩,⟨Z2341,(R Z6941 u44 44),Z2341,Z2341⟩,(R u127 Z3256 127)⟩,⟨⟨Z577,(R (R Z5153 u48 48) u112 112),Z577,Z577⟩,⟨Z1606,Z6299,Z1606,Z1606⟩,⟨(R u113 Z2575 113),(R Z7070 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3832,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z751 79),(R (R Z5748 u48 48) u112 112),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1887,Z6664,Z1887,Z1887⟩,⟨(R u104 (R u88 Z2905 88) 104),(R Z7269 u82 82),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨(R u1 Z207 1),(R Z4561 u106 106),(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1150 u24 24),(R Z5964 u82 82),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2146,Z6836,Z2146,Z2146⟩,⟨(R Z3120 u92 92),Z7691,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z406,(R (R Z4998 u48 48) u112 112),Z406,Z406⟩,⟨Z1447,Z6148,Z1447,Z1447⟩,⟨Z2368,(R (R Z6977 u44 44) u92 92),Z2368,Z2368⟩,(R u127 Z3297 127)⟩,⟨⟨(R Z616 u92 92),(R (R Z5460 u48 48) u112 112),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6346,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,Z7125,Z2647,Z2647⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u79 Z790 79),(R (R (R Z5792 u48 48) u102 102) u112 112),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1933,Z6715,Z1933,Z1933⟩,⟨Z2961,(R Z7348 u44 44),Z2961,Z2961⟩⟩,⟨⟨(R u22 Z263 22),(R (R Z4696 u48 48) u112 112),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z6010 u44 44),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2230,Z6893,Z2230,Z2230⟩,⟨(R u127 Z3166 127),Z7744,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z459,(R (R (R Z5025 u48 48) u102 102) u112 112),Z459,Z459⟩,⟨Z1497,(R Z6190 u82 82),Z1497,Z1497⟩,⟨(R u49 Z2514 49),(R Z7004 u44 44),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3359⟩,⟨⟨Z669,Z5598,Z669,Z669⟩,⟨Z1774,(R Z6460 u92 92),Z1774,Z1774⟩,⟨Z2690,Z7160,Z2690,Z2690⟩,Z3639⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4108 u48 48) u112 112),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z941 u20 20),(R Z5817 u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2029,Z6747,Z2029,Z2029⟩,⟨(R u90 Z3006 90),Z7438,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4834 u48 48) u112 112),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨(R u90 Z1321 90),(R Z6056 u92 92),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2293 u112 112),(R Z6914 u82 82),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨(R Z3227 u118 118),(R Z7790 u44 44),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨Z512,Z5115,Z512,Z512⟩,⟨(R u90 Z1532 90),(R Z6230 u82 82),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2537 113),Z7035,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3455⟩,⟨⟨Z706,(R (R Z5647 u48 48) u112 112),Z706,Z706⟩,⟨Z1818,Z6536,Z1818,Z1818⟩,⟨(R u54 Z2755 54),(R (R Z7197 u44 44) u82 82),(R u54 Z2755 54),(R u54 Z2755 54)⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3774,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u15 Z732 15),Z5716,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R u104 Z1861 104),Z6600,(R u104 Z1861 104),(R u104 Z1861 104)⟩,⟨(R u127 Z2849 127),(R Z7249 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4436 u102 102),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R Z1074 u86 86),Z5879,(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2109,(R Z6806 u92 92),Z2109,Z2109⟩,⟨Z3086,(R (R Z7647 u44 44) u92 92),Z3086,Z3086⟩⟩,⟨⟨(R u88 Z382 88),Z4955,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨(R Z1389 u92 92),Z6110,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2345,(R Z6959 u92 92),Z2345,Z2345⟩,(R u127 Z3260 127)⟩,⟨⟨(R Z590 u44 44),(R (R (R Z5174 u48 48) u106 106) u112 112),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R Z1630 u24 24),Z6310,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2598 49),Z7081,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3542⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3849,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u79 Z755 79),(R (R Z5754 u102 102) u106 106),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1897,(R Z6678 u44 44),Z1897,Z1897⟩,⟨(R u49 Z2927 49),(R Z7282 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4596 u102 102) u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 Z1156 88),Z5980,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2156,Z6844,Z2156,Z2156⟩,⟨Z3124,(R Z7700 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u1 Z423 1),(R Z5005 u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1479,Z6156,Z1479,Z1479⟩,⟨(R (R Z2397 u106 106) u112 112),Z6982,(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,Z3318⟩,⟨⟨(R u15 Z622 15),(R Z5479 u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1735,Z6414,Z1735,Z1735⟩,⟨(R Z2670 u20 20),(R Z7132 u44 44),(R Z2670 u20 20),(R Z2670 u20 20)⟩,Z3613⟩⟩,⟨⟨⟨Z88,Z3998,Z88,Z88⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R Z5797 u102 102) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u54 Z1943 54),Z6720,(R u54 Z1943 54),(R u54 Z1943 54)⟩,⟨Z2977,(R Z7357 u44 44),Z2977,Z2977⟩⟩,⟨⟨Z284,(R (R Z4718 u48 48) u112 112),Z284,Z284⟩,⟨(R Z1256 u26 26),Z6026,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2237,Z6898,Z2237,Z2237⟩,⟨(R u54 Z3197 54),Z7755,(R u54 Z3197 54),(R u54 Z3197 54)⟩⟩,⟨⟨Z481,(R (R (R Z5038 u48 48) u106 106) u112 112),Z481,Z481⟩,⟨Z1503,(R Z6198 u82 82),Z1503,Z1503⟩,⟨(R u113 Z2525 113),Z7012,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3395⟩,⟨⟨Z689,Z5605,Z689,Z689⟩,⟨Z1789,(R (R Z6476 u44 44) u92 92),Z1789,Z1789⟩,⟨Z2694,(R Z7166 u44 44),Z2694,Z2694⟩,Z3647⟩⟩,⟨⟨⟨Z139,Z4146,Z139,Z139⟩,⟨(R u84 Z952 84),(R (R Z5833 u48 48) u112 112),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u104 Z2075 104),(R Z6754 u82 82),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨(R u63 Z3024 63),Z7444,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4857,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z6066,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2303,Z6921,Z2303,Z2303⟩,⟨(R u63 Z3234 63),(R Z7809 u44 44),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u79 Z539 79),(R (R Z5123 u48 48) u112 112),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1539 90),Z6236,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u54 (R u49 Z2542 49) 54),(R Z7042 u82 82),(R u54 (R u49 Z2542 49) 54),(R u54 (R u49 Z2542 49) 54)⟩,Z3464⟩,⟨⟨Z711,Z5652,Z711,Z711⟩,⟨Z1834,(R Z6552 u44 44),Z1834,Z1834⟩,⟨(R u54 Z2767 54),(R (R Z7222 u44 44) u82 82),(R u54 Z2767 54),(R u54 Z2767 54)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3799,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u79 Z743 79),(R Z5723 u102 102),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1868,Z6618,Z1868,Z1868⟩,⟨Z2859,(R Z7254 u82 82),Z2859,Z2859⟩⟩,⟨⟨Z185,Z4468,Z185,Z185⟩,⟨(R u54 (R u22 Z1083 22) 54),Z5930,(R u54 (R u22 Z1083 22) 54),(R u54 (R u22 Z1083 22) 54)⟩,⟨(R Z2133 u106 106),(R Z6825 u92 92),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3099,(R (R Z7662 u44 44) u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u88 Z391 88),(R Z4982 u102 102),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1400,(R Z6124 u92 92),Z1400,Z1400⟩,⟨Z2354,(R Z6966 u44 44),Z2354,Z2354⟩,(R u63 Z3268 63)⟩,⟨⟨Z602,(R (R Z5187 u48 48) u112 112),Z602,Z602⟩,⟨(R Z1655 u92 92),Z6318,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R u113 Z2623 113),(R Z7109 u92 92),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3863,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u15 Z761 15),(R Z5769 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1918 u102 102),Z6690,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2943 113),(R Z7287 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4620 u102 102),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 Z1162 88),Z5990,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R Z2214 u44 44),(R Z6875 u44 44),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3151 127),Z7720,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u65 Z440 65),Z5011,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1483,(R Z6170 u82 82),Z1483,Z1483⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6989,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3325⟩,⟨⟨(R u79 Z646 79),(R (R Z5503 u48 48) u112 112),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1759 u102 102) u106 106),Z6428,(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨Z2678,(R Z7140 u44 44),Z2678,Z2678⟩,Z3617⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z5802 u102 102),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2001 u40 40),(R Z6726 u44 44),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2989 u26 26),(R Z7389 u44 44),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R (R Z4747 u48 48) u112 112),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u90 Z1262 90),(R Z6034 u82 82),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2276,(R (R Z6905 u82 82) u92 92),Z2276,Z2276⟩,⟨Z3213,(R Z7760 u44 44),Z3213,Z3213⟩⟩,⟨⟨Z486,(R (R Z5047 u48 48) u112 112),Z486,Z486⟩,⟨Z1510,(R Z6210 u82 82),Z1510,Z1510⟩,⟨(R u113 Z2529 113),Z7023,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3417⟩,⟨⟨Z693,(R (R Z5613 u48 48) u112 112),Z693,Z693⟩,⟨Z1799,Z6494,Z1799,Z1799⟩,⟨(R u49 Z2712 49),(R (R Z7176 u82 82) u92 92),(R u49 Z2712 49),(R u49 Z2712 49)⟩,Z3665⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z4176 u48 48) u112 112),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z5843 u48 48) u106 106) u112 112),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨(R (R u104 Z2081 104) u112 112),(R Z6760 u82 82),(R (R u104 Z2081 104) u112 112),(R (R u104 Z2081 104) u112 112)⟩,⟨(R u127 Z3049 127),Z7475,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4874 u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1341,Z6078,Z1341,Z1341⟩,⟨Z2326,(R Z6927 u44 44),Z2326,Z2326⟩,⟨(R u127 Z3248 127),(R Z7833 u44 44),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5136,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6256,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u54 (R u49 Z2546 49) 54),(R Z7047 u82 82),(R u54 (R u49 Z2546 49) 54),(R u54 (R u49 Z2546 49) 54)⟩,Z3489⟩,⟨⟨Z715,Z5661,Z715,Z715⟩,⟨Z1848,Z6566,Z1848,Z1848⟩,⟨(R u54 Z2774 54),(R (R Z7229 u82 82) u92 92),(R u54 Z2774 54),(R u54 Z2774 54)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3756,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z720,(R Z5679 u102 102),Z720,Z720⟩,⟨Z1853,Z6580,Z1853,Z1853⟩,⟨(R u63 Z2826 63),(R Z7238 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z167 u20 20),Z4340,(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1037,(R (R Z5853 u48 48) u112 112),Z1037,Z1037⟩,⟨Z2090,Z6780,Z2090,Z2090⟩,⟨(R u127 Z3061 127),Z7585,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z364,(R (R Z4900 u48 48) u112 112),Z364,Z364⟩,⟨Z1364,Z6088,Z1364,Z1364⟩,⟨Z2338,Z6935,Z2338,Z2338⟩,⟨(R u127 Z3253 127),(R Z7845 u44 44),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z562,(R Z5148 u102 102),Z562,Z562⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6280,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2551 49),Z7057,(R u49 Z2551 49),(R u49 Z2551 49)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3828,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z748 79),(R (R Z5739 u48 48) u112 112),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1880,Z6658,Z1880,Z1880⟩,⟨(R u104 (R u88 Z2895 88) 104),(R Z7266 u82 82),(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u1 Z200 1),Z4512,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u54 (R u22 Z1095 22) 54),Z5958,(R u54 (R u22 Z1095 22) 54),(R u54 (R u22 Z1095 22) 54)⟩,⟨Z2143,Z6833,Z2143,Z2143⟩,⟨Z3111,(R (R Z7681 u44 44) u92 92),Z3111,Z3111⟩⟩,⟨⟨(R u104 Z397 104),Z4991,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R Z1416 u20 20) u26 26),Z6136,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2365,(R Z6973 u92 92),Z2365,Z2365⟩,(R u127 Z3292 127)⟩,⟨⟨Z613,(R Z5436 u106 106),Z613,Z613⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6336,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z7118,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3875,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u79 Z786 79),(R (R Z5784 u48 48) u112 112),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u54 Z1930 54),Z6708,(R u54 Z1930 54),(R u54 Z1930 54)⟩,⟨(R u113 Z2955 113),Z7297,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z256,(R Z4672 u106 106),Z256,Z256⟩,⟨(R u88 (R u84 Z1214 84) 88),Z6000,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2224,(R Z6889 u92 92),Z2224,Z2224⟩,⟨(R u127 Z3163 127),(R Z7736 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z5022 u102 102) u106 106),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1494,(R Z6184 u82 82),Z1494,Z1494⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6997,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3352⟩,⟨⟨(R u79 Z658 79),(R Z5591 u106 106),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R Z6454 u92 92),Z1765,Z1765⟩,⟨Z2687,Z7151,Z2687,Z2687⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4036 u48 48) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z938 u20 20),(R (R (R Z5813 u48 48) u102 102) u112 112),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u104 Z2009 104),(R Z6736 u92 92),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u90 Z2998 90),(R Z7423 u92 92),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4809 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1280,Z6043,Z1280,Z1280⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z6911 u82 82),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,⟨(R Z3224 u118 118),(R Z7782 u44 44),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u90 Z499 90),Z5054,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u90 Z1527 90),(R Z6220 u82 82),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2534 113),(R Z7030 u44 44),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3437⟩,⟨⟨Z702,(R (R (R Z5634 u48 48) u106 106) u112 112),Z702,Z702⟩,⟨Z1814,Z6522,Z1814,Z1814⟩,⟨(R u113 Z2744 113),(R Z7192 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3769,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u15 Z726 15),(R Z5710 u106 106),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1858,Z6590,Z1858,Z1858⟩,⟨(R u127 Z2841 127),(R Z7245 u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z176,Z4424,Z176,Z176⟩,⟨(R Z1070 u86 86),(R (R Z5869 u48 48) u112 112),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2105,Z6784,Z2105,Z2105⟩,⟨Z3071,(R Z7640 u92 92),Z3071,Z3071⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4914 u106 106),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨Z1383,(R Z6102 u82 82),Z1383,Z1383⟩,⟨Z2342,Z6942,Z2342,Z2342⟩,(R u127 Z3257 127)⟩,⟨⟨Z579,(R Z5160 u102 102),Z579,Z579⟩,⟨(R Z1627 u24 24),(R Z6302 u92 92),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2593 u82 82) u118 118),Z7071,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3536⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3842,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z752 79),(R (R Z5749 u48 48) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1892,Z6670,Z1892,Z1892⟩,⟨Z2912,(R Z7271 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u1 Z213 1),(R (R Z4576 u48 48) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1151 u24 24),Z5968,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2153,Z6839,Z2153,Z2153⟩,⟨(R Z3121 u92 92),(R Z7692 u44 44),(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R u1 Z414 1),Z5000,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1452,(R Z6150 u44 44),Z1452,Z1452⟩,⟨Z2384,(R Z6978 u92 92),Z2384,Z2384⟩,(R u127 Z3299 127)⟩,⟨⟨(R Z617 u92 92),(R (R Z5469 u48 48) u112 112),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨Z1712,(R Z6402 u92 92),Z1712,Z1712⟩,⟨Z2655,Z7127,Z2655,Z2655⟩,Z3594⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3895,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u79 Z792 79),(R Z5793 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u54 Z1934 54),Z6716,(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨Z2965,Z7349,Z2965,Z2965⟩⟩,⟨⟨(R u22 Z267 22),Z4708,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z6012 u44 44),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2231,Z6895,Z2231,Z2231⟩,⟨Z3177,Z7745,Z3177,Z3177⟩⟩,⟨⟨Z463,(R Z5027 u102 102),Z463,Z463⟩,⟨Z1499,(R Z6192 u82 82),Z1499,Z1499⟩,⟨(R u49 Z2515 49),Z7006,(R u49 Z2515 49),(R u49 Z2515 49)⟩,Z3380⟩,⟨⟨Z671,(R Z5599 u102 102),Z671,Z671⟩,⟨Z1782,(R Z6470 u92 92),Z1782,Z1782⟩,⟨(R u84 Z2691 84),Z7162,(R u84 Z2691 84),(R u84 Z2691 84)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4132,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u84 Z948 84),(R (R (R Z5819 u48 48) u106 106) u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u104 Z2062 104),(R Z6749 u82 82),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨(R u90 Z3009 90),(R Z7439 u44 44),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4836,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1324 90),Z6058,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R (R Z2294 u106 106) u112 112),(R Z6916 u82 82),(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,⟨(R Z3228 u118 118),Z7804,(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z518 15),Z5116,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u90 Z1533 90),(R Z6232 u82 82),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2538 113),(R Z7037 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3456⟩,⟨⟨Z707,(R (R Z5648 u48 48) u112 112),Z707,Z707⟩,⟨Z1821,Z6540,Z1821,Z1821⟩,⟨(R u54 Z2756 54),(R Z7198 u82 82),(R u54 Z2756 54),(R u54 Z2756 54)⟩,Z3697⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3793,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u15 Z735 15),(R (R Z5718 u102 102) u106 106),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u104 Z1862 104),Z6608,(R u104 Z1862 104),(R u104 Z1862 104)⟩,⟨(R u127 Z2850 127),(R Z7251 u82 82),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u84 Z181 84),Z4440,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1075,Z5882,Z1075,Z1075⟩,⟨Z2122,Z6808,Z2122,Z2122⟩,⟨Z3089,(R Z7648 u92 92),Z3089,Z3089⟩⟩,⟨⟨(R u104 Z383 104),(R (R Z4962 u48 48) u112 112),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R Z1390 u92 92),Z6112,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2347,Z6961,Z2347,Z2347⟩,(R u127 Z3261 127)⟩,⟨⟨Z593,(R Z5176 u106 106),Z593,Z593⟩,⟨(R Z1631 u24 24),Z6312,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2610 49),Z7097,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3543⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u79 Z757 79),(R Z5756 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1911,(R Z6680 u44 44),Z1911,Z1911⟩,⟨(R u49 Z2930 49),(R (R Z7283 u44 44) u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R Z4606 u48 48) u102 102) u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 Z1158 88),(R Z5982 u92 92),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2189,(R Z6851 u44 44),Z2189,Z2189⟩,⟨(R u63 Z3127 63),Z7702,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z426 1),Z5007,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1480,Z6160,Z1480,Z1480⟩,⟨(R (R Z2399 u102 102) u106 106),Z6984,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,Z3319⟩,⟨⟨(R u15 Z630 15),(R (R Z5484 u48 48) u112 112),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1736,Z6416,Z1736,Z1736⟩,⟨(R Z2671 u20 20),Z7133,(R Z2671 u20 20),(R Z2671 u20 20)⟩,Z3614⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4000,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R (R (R Z5798 u48 48) u102 102) u106 106) u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u54 Z1944 54),Z6721,(R u54 Z1944 54),(R u54 Z1944 54)⟩,⟨Z2986,(R Z7365 u44 44),Z2986,Z2986⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4720 u48 48) u112 112),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R Z1257 u26 26),Z6028,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2238,Z6900,Z2238,Z2238⟩,⟨Z3200,Z7756,Z3200,Z3200⟩⟩,⟨⟨(R Z483 u26 26),(R Z5039 u106 106),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1504,(R Z6200 u82 82),Z1504,Z1504⟩,⟨(R u113 Z2526 113),Z7013,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3397⟩,⟨⟨Z690,Z5606,Z690,Z690⟩,⟨Z1791,(R Z6482 u92 92),Z1791,Z1791⟩,⟨Z2700,Z7169,Z2700,Z2700⟩,Z3649⟩⟩,⟨⟨⟨Z141,Z4152,Z141,Z141⟩,⟨Z961,(R (R Z5834 u48 48) u112 112),Z961,Z961⟩,⟨(R (R u104 (R Z2077 u102 102) 104) u112 112),(R Z6755 u82 82),(R (R u104 (R Z2077 u102 102) 104) u112 112),(R (R u104 (R Z2077 u102 102) 104) u112 112)⟩,⟨(R u63 Z3025 63),Z7449,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4859 u102 102),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z6068,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2304,Z6922,Z2304,Z2304⟩,⟨(R u63 Z3238 63),(R Z7811 u44 44),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z543 79),Z5125,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1545 90),Z6244,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2543 49),(R Z7043 u82 82),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3465⟩,⟨⟨Z712,Z5653,Z712,Z712⟩,⟨(R u104 Z1845 104),Z6556,(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u54 (R u22 Z2768 22) 54),(R Z7226 u82 82),(R u54 (R u22 Z2768 22) 54),(R u54 (R u22 Z2768 22) 54)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3800,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u79 Z744 79),(R Z5724 u102 102),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1871,Z6620,Z1871,Z1871⟩,⟨(R u54 Z2860 54),(R Z7256 u82 82),(R u54 Z2860 54),(R u54 Z2860 54)⟩⟩,⟨⟨(R u84 Z186 84),Z4470,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u54 (R u22 Z1085 22) 54),(R Z5934 u44 44),(R u54 (R u22 Z1085 22) 54),(R u54 (R u22 Z1085 22) 54)⟩,⟨(R Z2134 u106 106),(R Z6828 u92 92),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3100,(R (R Z7673 u44 44) u92 92),Z3100,Z3100⟩⟩,⟨⟨(R u104 Z392 104),(R Z4984 u106 106),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1401,Z6126,Z1401,Z1401⟩,⟨Z2355,Z6968,Z2355,Z2355⟩,(R u63 Z3269 63)⟩,⟨⟨Z604,(R (R Z5188 u48 48) u112 112),Z604,Z604⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6326,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),(R Z7112 u92 92),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3864,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u15 Z763 15),(R (R (R Z5770 u48 48) u106 106) u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1919 u102 102),Z6692,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2946 113),(R Z7289 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4636 u48 48) u112 112),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1167,Z5992,Z1167,Z1167⟩,⟨Z2217,(R Z6877 u44 44),Z2217,Z2217⟩,⟨(R u127 Z3152 127),(R Z7723 u44 44),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z5012 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1490,(R Z6172 u82 82),Z1490,Z1490⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6991,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3326⟩,⟨⟨(R u79 Z647 79),(R (R Z5504 u48 48) u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z6432 u44 44),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2681,Z7144,Z2681,Z2681⟩,Z3618⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4012,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z5803 u48 48) u102 102) u112 112),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2002 u40 40),Z6727,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2990 u26 26),(R Z7391 u44 44),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4748,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u90 Z1264 90),(R Z6036 u82 82),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2277,(R Z6906 u82 82),Z2277,Z2277⟩,⟨Z3215,(R Z7762 u44 44),Z3215,Z3215⟩⟩,⟨⟨(R u90 Z488 90),Z5050,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R u22 Z1514 22),(R Z6212 u82 82),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u113 Z2530 113),Z7024,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3418⟩,⟨⟨Z694,Z5615,Z694,Z694⟩,⟨Z1808,Z6496,Z1808,Z1808⟩,⟨(R u49 Z2719 49),(R (R Z7183 u44 44) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3666⟩⟩,⟨⟨⟨Z163,Z4180,Z163,Z163⟩,⟨(R u88 (R u84 Z1015 84) 88),(R Z5846 u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R u104 (R Z2082 u102 102) 104) u112 112),(R Z6761 u82 82),(R (R u104 (R Z2082 u102 102) 104) u112 112),(R (R u104 (R Z2082 u102 102) 104) u112 112)⟩,⟨(R u127 Z3050 127),(R Z7479 u44 44),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4879 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1343,Z6080,Z1343,Z1343⟩,⟨Z2327,Z6929,Z2327,Z2327⟩,⟨(R u127 Z3249 127),(R Z7836 u44 44),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5137,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6260,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u54 (R u49 Z2547 49) 54),(R (R Z7048 u44 44) u82 82),(R u54 (R u49 Z2547 49) 54),(R u54 (R u49 Z2547 49) 54)⟩,Z3493⟩,⟨⟨Z716,Z5662,Z716,Z716⟩,⟨(R u104 Z1849 104),Z6568,(R u104 Z1849 104),(R u104 Z1849 104)⟩,⟨Z2806,(R (R Z7230 u82 82) u92 92),Z2806,Z2806⟩,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z721,(R Z5691 u106 106),Z721,Z721⟩,⟨(R u104 Z1855 104),(R Z6582 u44 44),(R u104 Z1855 104),(R u104 Z1855 104)⟩,⟨(R u127 Z2834 127),(R Z7242 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z172,(R (R Z4354 u48 48) u112 112),Z172,Z172⟩,⟨Z1063,(R (R Z5857 u48 48) u112 112),Z1063,Z1063⟩,⟨Z2095,(R Z6781 u92 92),Z2095,Z2095⟩,⟨(R u127 Z3062 127),(R Z7592 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4908,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1366,Z6090,Z1366,Z1366⟩,⟨Z2339,Z6936,Z2339,Z2339⟩,⟨(R u127 Z3254 127),(R Z7847 u44 44),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z565,(R Z5150 u106 106),Z565,Z565⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6292,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2569 113),(R Z7063 u44 44),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3829,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z749 79),(R (R Z5743 u48 48) u112 112),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1885,Z6660,Z1885,Z1885⟩,⟨(R u88 Z2903 88),(R (R Z7267 u44 44) u82 82),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z4540 u48 48) u112 112),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u54 (R u22 Z1096 22) 54),Z5960,(R u54 (R u22 Z1096 22) 54),(R u54 (R u22 Z1096 22) 54)⟩,⟨Z2144,(R Z6834 u44 44),Z2144,Z2144⟩,⟨Z3114,Z7688,Z3114,Z3114⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),(R Z4995 u106 106),(R u104 (R u88 Z398 88) 104),(R u104 (R u88 Z398 88) 104)⟩,⟨(R (R Z1418 u20 20) u26 26),Z6140,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2366,(R Z6974 u92 92),Z2366,Z2366⟩,(R u127 Z3294 127)⟩,⟨⟨(R Z614 u92 92),(R (R Z5439 u48 48) u112 112),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6338,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),Z7120,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3587⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3881,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u79 Z787 79),(R (R Z5785 u48 48) u112 112),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1931,Z6713,Z1931,Z1931⟩,⟨(R u113 Z2956 113),Z7298,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u22 Z261 22),Z4676,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R u88 (R u84 Z1215 84) 88),Z6006,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2225,Z6890,Z2225,Z2225⟩,⟨(R u127 Z3164 127),Z7742,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z5023 u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1495,(R (R Z6186 u82 82) u92 92),Z1495,Z1495⟩,⟨(R u49 Z2509 49),Z6998,(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3355⟩,⟨⟨(R u79 Z659 79),Z5596,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1770,(R Z6456 u92 92),Z1770,Z1770⟩,⟨(R u84 Z2688 84),(R Z7158 u44 44),(R u84 Z2688 84),(R u84 Z2688 84)⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4046,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z939 u20 20),(R Z5814 u102 102),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u104 Z2010 104),Z6737,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨Z3002,(R (R Z7429 u44 44) u92 92),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z309 15),Z4827,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1287,Z6050,Z1287,Z1287⟩,⟨(R (R Z2291 u106 106) u112 112),(R (R Z6912 u44 44) u82 82),(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,⟨(R Z3225 u118 118),(R Z7787 u44 44),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u90 Z502 90),Z5056,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1529,(R Z6222 u82 82),Z1529,Z1529⟩,⟨(R u113 Z2535 113),Z7031,(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3439⟩,⟨⟨Z704,(R Z5636 u106 106),Z704,Z704⟩,⟨Z1815,Z6524,Z1815,Z1815⟩,⟨(R u113 Z2745 113),(R Z7193 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3771,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u15 Z728 15),(R (R Z5713 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1859,Z6592,Z1859,Z1859⟩,⟨(R u127 Z2846 127),(R Z7247 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u84 Z177 84),Z4426,(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R Z1071 u86 86),(R (R Z5870 u48 48) u112 112),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2107,(R Z6788 u44 44),Z2107,Z2107⟩,⟨Z3073,(R Z7644 u92 92),Z3073,Z3073⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R (R Z4917 u48 48) u112 112),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨Z1387,(R Z6104 u82 82),Z1387,Z1387⟩,⟨Z2343,Z6943,Z2343,Z2343⟩,(R u127 Z3258 127)⟩,⟨⟨Z582,(R (R (R Z5161 u48 48) u102 102) u112 112),Z582,Z582⟩,⟨(R Z1628 u24 24),(R Z6303 u92 92),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2594,(R Z7077 u44 44),Z2594,Z2594⟩,Z3538⟩⟩,⟨⟨⟨Z35,Z3847,Z35,Z35⟩,⟨(R u79 Z753 79),Z5750,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1894,Z6672,Z1894,Z1894⟩,⟨(R u49 Z2920 49),(R (R Z7278 u44 44) u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4578,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1153 u24 24),Z5970,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2154,Z6840,Z2154,Z2154⟩,⟨(R Z3122 u92 92),Z7693,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R u1 Z415 1),Z5002,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1471,(R Z6152 u44 44),Z1471,Z1471⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6979 u92 92),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,(R Z3316 u112 112)⟩,⟨⟨Z618,(R (R (R Z5477 u48 48) u102 102) u112 112),Z618,Z618⟩,⟨Z1723,Z6410,Z1723,Z1723⟩,⟨Z2664,Z7129,Z2664,Z2664⟩,Z3595⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3978,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z810 u112 112),(R Z5794 u102 102),(R Z810 u112 112),(R Z810 u112 112)⟩,⟨(R u54 Z1941 54),Z6718,(R u54 Z1941 54),(R u54 Z1941 54)⟩,⟨Z2966,Z7350,Z2966,Z2966⟩⟩,⟨⟨Z269,(R (R Z4712 u48 48) u112 112),Z269,Z269⟩,⟨(R u88 (R Z1232 u86 86) 88),Z6016,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2235,(R Z6896 u44 44),Z2235,Z2235⟩,⟨(R u54 Z3194 54),Z7747,(R u54 Z3194 54),(R u54 Z3194 54)⟩⟩,⟨⟨Z472,Z5030,Z472,Z472⟩,⟨Z1500,(R Z6194 u82 82),Z1500,Z1500⟩,⟨(R u49 Z2518 49),Z7010,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3392⟩,⟨⟨Z686,(R Z5601 u106 106),Z686,Z686⟩,⟨Z1783,(R Z6472 u92 92),Z1783,Z1783⟩,⟨(R u84 Z2692 84),(R Z7163 u44 44),(R u84 Z2692 84),(R u84 Z2692 84)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4140,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u84 Z950 84),(R (R Z5824 u48 48) u112 112),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u104 Z2063 104),(R (R Z6752 u82 82) u92 92),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z3012 u106 106),Z7440,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4845 u48 48) u112 112),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1333 90),Z6062,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2295,Z6917,Z2295,Z2295⟩,⟨(R Z3229 u118 118),Z7807,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z519 15),(R Z5118 u102 102),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1536,Z6234,Z1536,Z1536⟩,⟨(R u113 Z2540 113),(R Z7038 u82 82),(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3460⟩,⟨⟨Z708,(R (R Z5649 u48 48) u112 112),Z708,Z708⟩,⟨Z1822,Z6546,Z1822,Z1822⟩,⟨(R u54 Z2761 54),(R Z7199 u82 82),(R u54 Z2761 54),(R u54 Z2761 54)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3794,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u15 Z741 15),(R (R (R Z5721 u48 48) u102 102) u112 112),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u104 Z1863 104),(R Z6612 u44 44),(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u127 Z2852 127),(R (R Z7252 u44 44) u82 82),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u84 Z183 84),(R (R Z4456 u48 48) u112 112),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u22 Z1081 22),(R Z5887 u82 82),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R Z2130 u106 106),(R Z6819 u92 92),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R Z3094 u44 44),(R Z7649 u92 92),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z4979,(R u104 (R u88 Z389 88) 104),(R u104 (R u88 Z389 88) 104)⟩,⟨(R Z1392 u92 92),Z6120,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2348,Z6962,Z2348,Z2348⟩,(R u127 Z3263 127)⟩,⟨⟨Z595,(R (R Z5179 u48 48) u112 112),Z595,Z595⟩,⟨(R u88 Z1646 88),Z6314,(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R u113 Z2621 113),(R Z7107 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3553⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3860,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u15 Z759 15),(R (R (R Z5757 u48 48) u102 102) u112 112),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1912,(R Z6686 u44 44),Z1912,Z1912⟩,⟨(R u49 Z2932 49),(R (R Z7284 u44 44) u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z232 65),(R (R (R Z4608 u48 48) u102 102) u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 Z1159 88),(R Z5984 u92 92),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R Z2210 u44 44),(R Z6869 u44 44),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u63 Z3128 63),Z7708,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5008 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1481,Z6166,Z1481,Z1481⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),Z6986,(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,Z3320⟩,⟨⟨(R u15 Z634 15),(R (R (R Z5490 u48 48) u106 106) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1737,Z6420,Z1737,Z1737⟩,⟨(R Z2672 u20 20),Z7134,(R Z2672 u20 20),(R Z2672 u20 20)⟩,Z3615⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4002,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5800 u102 102) u106 106),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1977,Z6722,Z1977,Z1977⟩,⟨(R Z2987 u26 26),(R Z7372 u44 44),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R Z295 u102 102),Z4738,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R Z1259 u26 26),Z6030,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2240,(R Z6901 u82 82),Z2240,Z2240⟩,⟨Z3209,Z7758,Z3209,Z3209⟩⟩,⟨⟨(R Z484 u26 26),(R Z5041 u106 106),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u22 Z1508 22),(R Z6202 u82 82),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2527 113),Z7015,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3399⟩,⟨⟨Z691,Z5607,Z691,Z691⟩,⟨Z1796,(R Z6490 u92 92),Z1796,Z1796⟩,⟨(R u54 (R u49 Z2706 49) 54),Z7171,(R u54 (R u49 Z2706 49) 54),(R u54 (R u49 Z2706 49) 54)⟩,Z3651⟩⟩,⟨⟨⟨Z150,(R Z4156 u102 102),Z150,Z150⟩,⟨Z969,(R Z5838 u106 106),Z969,Z969⟩,⟨(R (R u104 (R Z2078 u102 102) 104) u112 112),(R Z6756 u82 82),(R (R u104 (R Z2078 u102 102) 104) u112 112),(R (R u104 (R Z2078 u102 102) 104) u112 112)⟩,⟨(R u63 Z3037 63),Z7450,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4864 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u90 (R Z1339 u82 82) 90),Z6070,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2318,Z6923,Z2318,Z2318⟩,⟨(R u63 Z3241 63),Z7812,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z544 79),Z5127,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R Z1550 u86 86),(R Z6248 u92 92),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u49 Z2544 49),(R Z7044 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3467⟩,⟨⟨Z713,(R Z5654 u102 102),Z713,Z713⟩,⟨Z1846,Z6558,Z1846,Z1846⟩,⟨(R u54 (R u22 Z2769 22) 54),(R (R Z7227 u82 82) u92 92),(R u54 (R u22 Z2769 22) 54),(R u54 (R u22 Z2769 22) 54)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u79 Z745 79),(R (R Z5728 u48 48) u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1873,Z6628,Z1873,Z1873⟩,⟨(R u54 Z2870 54),(R (R Z7260 u44 44) u82 82),(R u54 Z2870 54),(R u54 Z2870 54)⟩⟩,⟨⟨(R u84 Z187 84),Z4476,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u54 (R u22 Z1086 22) 54),Z5943,(R u54 (R u22 Z1086 22) 54),(R u54 (R u22 Z1086 22) 54)⟩,⟨Z2135,Z6829,Z2135,Z2135⟩,⟨Z3105,(R Z7674 u92 92),Z3105,Z3105⟩⟩,⟨⟨(R u88 Z393 88),(R (R Z4987 u48 48) u112 112),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1404,Z6130,Z1404,Z1404⟩,⟨Z2356,Z6970,Z2356,Z2356⟩,(R u63 Z3271 63)⟩,⟨⟨Z606,(R (R Z5189 u48 48) u112 112),Z606,Z606⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6330 u44 44),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),(R (R Z7113 u44 44) u92 92),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3561⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3866,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u15 Z764 15),(R Z5772 u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1920 u102 102),Z6698,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2947 113),(R Z7291 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z239 65),Z4648,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1168,Z5994,Z1168,Z1168⟩,⟨Z2218,(R Z6884 u82 82),Z2218,Z2218⟩,⟨(R u127 Z3153 127),(R Z7724 u44 44),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z5014 u106 106),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1491,(R Z6174 u82 82),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6992,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3327⟩,⟨⟨(R u79 Z648 79),(R (R Z5505 u48 48) u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1761 u102 102),Z6436,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u84 Z2682 84),Z7146,(R u84 Z2682 84),(R u84 Z2682 84)⟩,Z3619⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4014 u102 102),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R (R Z5807 u48 48) u102 102) u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u104 Z2004 104),Z6728,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R Z2991 u26 26),(R Z7411 u92 92),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4749,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u90 Z1265 90),Z6038,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2278,(R Z6907 u82 82),Z2278,Z2278⟩,⟨Z3216,Z7763,Z3216,Z3216⟩⟩,⟨⟨(R u90 Z491 90),(R (R Z5051 u48 48) u112 112),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u22 Z1515 22),(R (R Z6214 u44 44) u82 82),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u113 Z2531 113),Z7026,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3420⟩,⟨⟨Z695,(R (R Z5618 u102 102) u106 106),Z695,Z695⟩,⟨Z1809,Z6500,Z1809,Z1809⟩,⟨(R u113 Z2738 113),(R Z7187 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3668⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4188,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R (R Z5847 u48 48) u106 106) u112 112),(R (R u84 (R Z1020 u82 82) 84) u92 92),(R (R u84 (R Z1020 u82 82) 84) u92 92)⟩,⟨Z2083,(R Z6763 u82 82),Z2083,Z2083⟩,⟨(R u127 Z3051 127),Z7483,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z349,(R (R Z4894 u48 48) u112 112),Z349,Z349⟩,⟨Z1344,(R Z6082 u44 44),Z1344,Z1344⟩,⟨Z2328,Z6931,Z2328,Z2328⟩,⟨(R u127 Z3250 127),Z7839,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5144 u48 48) u112 112),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6264,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u54 (R u49 Z2548 49) 54),(R Z7049 u82 82),(R u54 (R u49 Z2548 49) 54),(R u54 (R u49 Z2548 49) 54)⟩,Z3495⟩,⟨⟨Z717,(R (R Z5668 u48 48) u112 112),Z717,Z717⟩,⟨(R u104 Z1850 104),Z6570,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u63 Z2814 63),(R (R (R Z7233 u44 44) u82 82) u92 92),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3765,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z722,(R (R Z5702 u48 48) u112 112),Z722,Z722⟩,⟨(R u104 Z1856 104),(R Z6584 u44 44),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u127 Z2837 127),(R (R Z7243 u44 44) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u84 Z173 84),(R (R Z4356 u48 48) u112 112),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1064,(R (R Z5863 u48 48) u112 112),Z1064,Z1064⟩,⟨Z2096,Z6782,Z2096,Z2096⟩,⟨(R u127 Z3063 127),(R Z7600 u44 44),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z4910,(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨Z1381,Z6092,Z1381,Z1381⟩,⟨Z2340,Z6937,Z2340,Z2340⟩,(R u127 Z3255 127)⟩,⟨⟨Z573,Z5152,Z573,Z573⟩,⟨(R u127 (R u79 Z1599 79) 127),Z6298,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2570 113),Z7067,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3830,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z750 79),(R (R Z5747 u48 48) u112 112),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1886,Z6662,Z1886,Z1886⟩,⟨(R u104 (R u88 Z2904 88) 104),(R Z7268 u82 82),(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4553 u102 102),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1129,(R Z5962 u82 82),Z1129,Z1129⟩,⟨Z2145,Z6835,Z2145,Z2145⟩,⟨(R Z3119 u92 92),Z7689,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z4997,(R u104 (R u88 Z399 88) 104),(R u104 (R u88 Z399 88) 104)⟩,⟨(R (R Z1420 u20 20) u26 26),Z6146,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2367,(R Z6976 u92 92),Z2367,Z2367⟩,(R u127 Z3295 127)⟩,⟨⟨(R Z615 u92 92),(R (R Z5450 u48 48) u112 112),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6340,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R Z7123 u44 44),Z2645,Z2645⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3885,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u79 Z789 79),(R Z5791 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u54 Z1932 54),(R Z6714 u82 82),(R u54 Z1932 54),(R u54 Z1932 54)⟩,⟨(R u113 Z2958 113),(R (R Z7338 u44 44) u92 92),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z262,(R (R Z4680 u48 48) u112 112),Z262,Z262⟩,⟨(R u88 (R u84 Z1225 84) 88),Z6008,(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2229,Z6891,Z2229,Z2229⟩,⟨(R u127 Z3165 127),(R Z7743 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z455,(R Z5024 u102 102),Z455,Z455⟩,⟨Z1496,(R (R Z6188 u82 82) u92 92),Z1496,Z1496⟩,⟨(R u49 Z2511 49),Z7000,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3357⟩,⟨⟨(R u79 Z660 79),Z5597,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1773,(R Z6458 u92 92),Z1773,Z1773⟩,⟨(R u84 Z2689 84),Z7159,(R u84 Z2689 84),(R u84 Z2689 84)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4048,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z940 u20 20),(R Z5816 u102 102),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2016,(R Z6743 u44 44),Z2016,Z2016⟩,⟨(R u90 Z3004 90),Z7434,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z314 15),(R Z4831 u106 106),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨(R u90 Z1320 90),(R Z6054 u92 92),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R Z2292 u106 106),(R Z6913 u82 82),(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3226,(R Z7788 u44 44),Z3226,Z3226⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z5098 u48 48) u112 112),(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1530,(R Z6224 u82 82),Z1530,Z1530⟩,⟨(R u113 Z2536 113),Z7033,(R u113 Z2536 113),(R u113 Z2536 113)⟩,Z3452⟩,⟨⟨Z705,(R Z5637 u106 106),Z705,Z705⟩,⟨Z1817,Z6534,Z1817,Z1817⟩,⟨(R Z2750 u118 118),(R Z7196 u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3773,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u15 Z731 15),Z5715,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1860,Z6598,Z1860,Z1860⟩,⟨(R u127 Z2847 127),(R Z7248 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z178,Z4432,Z178,Z178⟩,⟨(R Z1072 u86 86),(R (R Z5871 u48 48) u112 112),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2108,Z6790,Z2108,Z2108⟩,⟨Z3082,(R Z7646 u92 92),Z3082,Z3082⟩⟩,⟨⟨Z380,Z4919,Z380,Z380⟩,⟨(R Z1388 u92 92),Z6108,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2344,Z6945,Z2344,Z2344⟩,(R u127 Z3259 127)⟩,⟨⟨(R Z588 u44 44),(R (R Z5168 u48 48) u112 112),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1629,Z6306,Z1629,Z1629⟩,⟨(R u49 Z2597 49),Z7079,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3540⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3848,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u79 Z754 79),Z5752,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1896,(R Z6676 u44 44),Z1896,Z1896⟩,⟨(R u49 Z2921 49),(R Z7279 u82 82),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z4593 u102 102) u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1154 u24 24),Z5978,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2155,(R Z6843 u44 44),Z2155,Z2155⟩,⟨(R Z3123 u92 92),Z7694,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨(R u1 Z420 1),(R Z5003 u102 102),(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1478,Z6154,Z1478,Z1478⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R Z6981 u92 92),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,Z3317⟩,⟨⟨(R u15 Z621 15),(R Z5478 u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1734,Z6412,Z1734,Z1734⟩,⟨(R Z2669 u20 20),Z7131,(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3596⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3992,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z811,(R (R Z5796 u102 102) u106 106),Z811,Z811⟩,⟨Z1942,(R Z6719 u92 92),Z1942,Z1942⟩,⟨Z2968,Z7353,Z2968,Z2968⟩⟩,⟨⟨Z275,(R (R Z4716 u48 48) u112 112),Z275,Z275⟩,⟨Z1235,Z6018,Z1235,Z1235⟩,⟨Z2236,Z6897,Z2236,Z2236⟩,⟨(R u54 Z3195 54),(R Z7754 u44 44),(R u54 Z3195 54),(R u54 Z3195 54)⟩⟩,⟨⟨(R Z480 u26 26),(R Z5036 u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u22 Z1502 22),(R Z6196 u82 82),(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u49 Z2524 49),(R Z7011 u44 44),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3394⟩,⟨⟨Z688,(R (R Z5604 u48 48) u112 112),Z688,Z688⟩,⟨Z1788,(R (R Z6474 u44 44) u92 92),Z1788,Z1788⟩,⟨(R u84 Z2693 84),(R Z7164 u44 44),(R u84 Z2693 84),(R u84 Z2693 84)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u84 Z951 84),(R (R Z5832 u48 48) u112 112),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u104 Z2066 104),(R Z6753 u82 82),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3018,Z7441,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4855 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z6064,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2300,(R Z6920 u92 92),Z2300,Z2300⟩,⟨(R u63 Z3232 63),(R Z7808 u44 44),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z5120 u106 106),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u90 Z1538 90),Z6235,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨Z2541,(R (R Z7041 u82 82) u92 92),Z2541,Z2541⟩,Z3462⟩,⟨⟨Z710,Z5650,Z710,Z710⟩,⟨Z1828,Z6548,Z1828,Z1828⟩,⟨(R u54 (R u22 Z2763 22) 54),(R Z7201 u82 82),(R u54 (R u22 Z2763 22) 54),(R u54 (R u22 Z2763 22) 54)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3797,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u79 Z742 79),(R Z5722 u102 102),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1864,Z6616,Z1864,Z1864⟩,⟨Z2855,(R Z7253 u82 82),Z2855,Z2855⟩⟩,⟨⟨(R u84 Z184 84),Z4460,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u22 Z1082 22),Z5918,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R Z2131 u106 106),(R (R Z6824 u44 44) u92 92),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3096 u44 44),(R (R Z7655 u44 44) u92 92),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨Z390,Z4981,Z390,Z390⟩,⟨Z1393,(R Z6122 u92 92),Z1393,Z1393⟩,⟨Z2353,Z6965,Z2353,Z2353⟩,(R u63 Z3265 63)⟩,⟨⟨Z600,(R (R Z5183 u48 48) u112 112),Z600,Z600⟩,⟨(R u88 Z1647 88),Z6316,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R u113 Z2622 113),(R Z7108 u92 92),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3555⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3861,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u15 Z760 15),(R (R Z5764 u48 48) u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1913,(R Z6688 u44 44),Z1913,Z1913⟩,⟨(R u113 Z2940 113),(R (R Z7286 u44 44) u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4610 u102 102),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 Z1161 88),Z5988,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R Z2212 u44 44),(R Z6874 u44 44),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u63 Z3140 63),Z7709,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u65 Z437 65),Z5009,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1482,Z6168,Z1482,Z1482⟩,⟨Z2401,(R Z6987 u44 44),Z2401,Z2401⟩,Z3324⟩,⟨⟨(R u79 Z645 79),(R (R Z5495 u48 48) u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1754,Z6426,Z1754,Z1754⟩,⟨(R Z2673 u20 20),Z7136,(R Z2673 u20 20),(R Z2673 u20 20)⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4004,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z5801 u102 102) u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1989,Z6723,Z1989,Z1989⟩,⟨(R Z2988 u26 26),(R Z7383 u44 44),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4740,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R Z1260 u26 26),Z6032,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2241,(R Z6902 u82 82),Z2241,Z2241⟩,⟨Z3210,(R Z7759 u44 44),Z3210,Z3210⟩⟩,⟨⟨(R Z485 u26 26),Z5042,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u22 Z1509 22),(R Z6204 u82 82),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2528 113),(R Z7022 u44 44),(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3412⟩,⟨⟨Z692,(R Z5610 u106 106),Z692,Z692⟩,⟨Z1797,(R Z6492 u92 92),Z1797,Z1797⟩,⟨(R u54 (R u49 Z2707 49) 54),(R Z7173 u82 82),(R u54 (R u49 Z2707 49) 54),(R u54 (R u49 Z2707 49) 54)⟩,Z3661⟩⟩,⟨⟨⟨Z159,(R (R Z4174 u48 48) u112 112),Z159,Z159⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z5839 u48 48) u106 106) u112 112),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R Z6759 u44 44) u82 82),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u127 Z3045 127),Z7458,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R (R Z4872 u48 48) u102 102) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z6072,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2319,Z6926,Z2319,Z2319⟩,⟨(R u63 Z3247 63),Z7814,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z545 79),Z5135,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1553,Z6252,Z1553,Z1553⟩,⟨(R u49 Z2545 49),(R Z7045 u82 82),(R u49 Z2545 49),(R u49 Z2545 49)⟩,Z3488⟩,⟨⟨Z714,(R (R Z5659 u48 48) u112 112),Z714,Z714⟩,⟨Z1847,Z6560,Z1847,Z1847⟩,⟨(R u54 (R u22 Z2773 22) 54),(R (R Z7228 u82 82) u92 92),(R u54 (R u22 Z2773 22) 54),(R u54 (R u22 Z2773 22) 54)⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3823,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u79 Z746 79),(R (R (R Z5734 u48 48) u106 106) u112 112),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1874,(R Z6654 u44 44),Z1874,Z1874⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7262 u82 82),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z189,(R (R Z4498 u48 48) u112 112),Z189,Z189⟩,⟨(R u22 Z1093 22),Z5954,(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨Z2141,Z6830,Z2141,Z2141⟩,⟨Z3108,(R (R Z7678 u44 44) u92 92),Z3108,Z3108⟩⟩,⟨⟨(R u104 Z394 104),Z4988,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1413,Z6132,Z1413,Z1413⟩,⟨Z2357,(R Z6971 u92 92),Z2357,Z2357⟩,(R u63 Z3273 63)⟩,⟨⟨Z609,Z5190,Z609,Z609⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6332 u44 44),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),(R Z7114 u92 92),(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3575⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3868,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u15 Z766 15),(R (R Z5779 u48 48) u112 112),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1922 u102 102),Z6700,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2952 113),Z7294,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z244,(R (R (R Z4657 u48 48) u106 106) u112 112),Z244,Z244⟩,⟨Z1181,Z5996,Z1181,Z1181⟩,⟨Z2219,Z6885,Z2219,Z2219⟩,⟨(R u127 Z3154 127),Z7727,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z5017 u48 48) u112 112),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1492,(R Z6176 u82 82),Z1492,Z1492⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6993,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3328⟩,⟨⟨(R u79 Z656 79),Z5587,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1762 u106 106),Z6438,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u84 Z2683 84),(R Z7147 u44 44),(R u84 Z2683 84),(R u84 Z2683 84)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4020,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z888 u20 20) u26 26),(R (R (R Z5811 u48 48) u102 102) u112 112),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R u104 Z2006 104),Z6730,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2992,Z7413,Z2992,Z2992⟩⟩,⟨⟨Z300,Z4758,Z300,Z300⟩,⟨(R u90 Z1267 90),Z6040,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2288,(R Z6908 u82 82),Z2288,Z2288⟩,⟨Z3219,Z7765,Z3219,Z3219⟩⟩,⟨⟨Z496,(R (R Z5052 u48 48) u112 112),Z496,Z496⟩,⟨Z1516,(R (R Z6216 u44 44) u82 82),Z1516,Z1516⟩,⟨(R u113 Z2532 113),(R Z7027 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3432⟩,⟨⟨Z696,(R (R (R Z5621 u48 48) u102 102) u112 112),Z696,Z696⟩,⟨Z1812,Z6510,Z1812,Z1812⟩,⟨(R u113 Z2739 113),(R (R Z7190 u82 82) u92 92),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3670⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4320,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1023,(R (R (R Z5848 u48 48) u106 106) u112 112),Z1023,Z1023⟩,⟨Z2084,Z6764,Z2084,Z2084⟩,⟨(R u127 Z3056 127),Z7485,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z353,(R (R Z4898 u48 48) u112 112),Z353,Z353⟩,⟨Z1349,(R Z6084 u44 44),Z1349,Z1349⟩,⟨Z2329,Z6933,Z2329,Z2329⟩,⟨(R u127 Z3251 127),Z7841,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5146,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6272,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2549 49),(R Z7050 u82 82),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3496⟩,⟨⟨Z718,Z5671,Z718,Z718⟩,⟨(R u104 Z1851 104),Z6572,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u63 Z2815 63),(R (R Z7234 u82 82) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3739⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27321 ok27321)
