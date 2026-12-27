import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def s39172 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3522833) (lf 7305793435686459179020) (lf 155653)) (node (lf 778267) (lf 783720896249823256) (lf 9002893911361545863218) (lf 778267)) (node (lf 1564859) (lf 136354475212896) (lf 1564859) (lf 1564859)) (node (lf 7047258181) (lf 990889780932476978) (lf 7047258181) (lf 7047258181))) (node (node (lf 92368641532038) (lf 3195205) (lf 7231952420594004721684) (lf 92368641532038)) (node (lf 57727649128485) (lf 94569274638376) (lf 8560235117180634153034) (lf 57727649128485)) (node (lf 6241689613) (lf 1044957718224109576) (lf 6241689613) (lf 6241689613)) (node (lf 7449927727) (lf 945866978798223434) (lf 7449927727) (lf 7449927727))) (node (node (lf 10035244966473436872716) (lf 3375473) (lf 882803388063301668) (lf 10035244966473436872716)) (node (lf 130854635823246) (lf 981879282806980652) (lf 130854635823246) (lf 130854635823246)) (node (lf 14832803989) (lf 1004406080929234964) (lf 14832803989) (lf 14832803989)) (node (lf 16712130743) (lf 828737101985267720) (lf 16712130743) (lf 16712130743))) (node (node (lf 10330428900450345598996) (lf 14362894422) (lf 828755793683021866) (lf 10330428900450345598996)) (node (lf 1107989974220161174) (lf 917556) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 8389369941) (lf 115461539381286) (lf 8389369941) (lf 8389369941)) (node (lf 17249050813) (lf 7453151215494289850380) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 1335443) (lf 3490077) (lf 8560280119092047478796) (lf 1335443)) (node (lf 1564815) (lf 12482723864) (lf 8117450199120411656248) (lf 1564815)) (node (lf 125358554259650) (lf 8265096221399022469198) (lf 125358554259650) (lf 125358554259650)) (node (lf 16040927463) (lf 990896933730746424) (lf 16040927463) (lf 16040927463))) (node (node (lf 13624500363) (lf 3260747) (lf 7748515297854340235284) (lf 13624500363)) (node (lf 32438747504683) (lf 1134999473396023336) (lf 32438747504683) (lf 32438747504683)) (node (lf 1835214) (lf 122604942131212) (lf 1835214) (lf 1835214)) (node (lf 7986913395) (lf 1044956072647655516) (lf 7986913395) (lf 7986913395))) (node (node (lf 3422773267) (lf 3473785) (lf 990895278289027108) (lf 3422773267)) (node (lf 32439284424723) (lf 136350985551916) (lf 32439284424723) (lf 32439284424723)) (node (lf 14430036119) (lf 1004423673115541524) (lf 14430036119) (lf 14430036119)) (node (lf 13872528070710259417144) (lf 891787497708060680) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14698111123) (lf 954842291477086224) (lf 8560181056392919564330) (lf 14698111123)) (node (lf 16644513974) (lf 7822257256844736544822) (lf 16644513974) (lf 16644513974)) (node (lf 1135030266232520860) (lf 882810541734133802) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2105595) (lf 1044912086343516172) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 828743699055034388) (lf 13221568645)) (node (lf 352291) (lf 756690504137375772) (lf 8117450201319434911804) (lf 352291)) (node (lf 118211393151111) (lf 105015709261880) (lf 118211393151111) (lf 118211393151111)) (node (lf 136904835899561) (lf 990896933999181884) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 95118293049483) (lf 3391829) (lf 9003056024455457079316) (lf 95118293049483)) (node (lf 8633913991695816810658) (lf 954855485617012776) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 133605361361107) (lf 909804096918732812) (lf 133605361361107) (lf 133605361361107)) (node (lf 68727597867093) (lf 7748263089678137262088) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 46732801155093) (lf 3506559) (lf 990907372917112868) (lf 46732801155093)) (node (lf 31339638579237) (lf 837765192095268910) (lf 31339638579237) (lf 31339638579237)) (node (lf 67626206978123) (lf 103360468844580) (lf 67626206978123) (lf 67626206978123)) (node (lf 17249018041) (lf 8560117987306438590472) (lf 17249018041) (lf 17249018041))) (node (node (lf 85835946946058649289785356) (lf 7822194185559232315408) (lf 891816085010481200) (lf 85835946946058649289785356)) (node (lf 138001260109995) (lf 12483166266) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 105015306240048) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2105473) (lf 9002776796880513089548) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1122313) (lf 3277107) (lf 846758097833033748) (lf 1122313)) (node (lf 88859811120685952419553314) (lf 1134992876326256668) (lf 9002902928456405270596) (lf 88859811120685952419553314)) (node (lf 7181295691) (lf 105012487651336) (lf 7181295691) (lf 7181295691)) (node (lf 16846250187) (lf 1004423676336767044) (lf 16846250187) (lf 16846250187))) (node (node (lf 9731956875) (lf 3375457) (lf 891806189405683748) (lf 9731956875)) (node (lf 103915460059277) (lf 9298140890235679752232) (lf 103915460059277) (lf 103915460059277)) (node (lf 64327672045637) (lf 81370236092436) (lf 64327672045637) (lf 64327672045637)) (node (lf 139104664461525) (lf 9002677715489687502856) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1677910023) (lf 13087653934) (lf 990895278289027110) (lf 1677910023)) (node (lf 64325524299813) (lf 8043735274921919152174) (lf 64325524299813) (lf 64325524299813)) (node (lf 1810525) (lf 127558314950692) (lf 1810525) (lf 1810525)) (node (lf 2072701) (lf 9002902895471056437256) (lf 2072701) (lf 2072701))) (node (node (lf 121508719763613) (lf 954842291477479440) (lf 1044946171204288560) (lf 121508719763613)) (node (lf 68723570810909) (lf 136353267253326) (lf 68723570810909) (lf 68723570810909)) (node (lf 1925349) (lf 120952655151152) (lf 1925349) (lf 1925349)) (node (lf 3285391) (lf 9002812825677532119052) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3293461) (lf 8560172032700990390284) (lf 1106053)) (node (lf 1319067) (lf 954857684640038936) (lf 9002956961756329164850) (lf 1319067)) (node (lf 581699) (lf 138555109113976) (lf 581699) (lf 581699)) (node (lf 6778560549) (lf 1044957721042681906) (lf 6778560549) (lf 6778560549))) (node (node (lf 5033271307) (lf 3162439) (lf 8117396136133673811988) (lf 5033271307)) (node (lf 31339370061833) (lf 9150359772062875484200) (lf 8560280157574954451026) (lf 31339370061833)) (node (lf 1695823) (lf 860268902083624972) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1044946177043005514) (lf 16040911055) (lf 16040911055))) (node (node (lf 9731956877) (lf 3482023) (lf 1044932977064558628) (lf 9731956877)) (node (lf 62125695688749) (lf 100067101294636) (lf 62125695688749) (lf 62125695688749)) (node (lf 134705007206597) (lf 891817739512496148) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781943) (lf 1098953083654029320) (lf 16577781943) (lf 16577781943))) (node (node (lf 1269787) (lf 1335408) (lf 1098971775351783466) (lf 1269787)) (node (lf 66524279136309) (lf 123151745351732) (lf 66524279136309) (lf 66524279136309)) (node (lf 105181121531399715726983196) (lf 122610311200806) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 16980353213) (lf 9002677717688710758412) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 872488965) (lf 3490079) (lf 765693303332306964) (lf 872488965)) (node (lf 2214830105) (lf 14362001432) (lf 8560181064089500958776) (lf 2214830105)) (node (lf 1026937276495052932) (lf 8265123246295321624660) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 1044936275599810616) (lf 16577781959) (lf 16577781959))) (node (node (lf 24740957888523) (lf 3490125) (lf 8117459186528457113620) (lf 24740957888523)) (node (lf 58827831894059) (lf 102265856147496) (lf 58827831894059) (lf 58827831894059)) (node (lf 15034073232) (lf 860288693293219852) (lf 15034073232) (lf 15034073232)) (node (lf 7718199347) (lf 1098999263142862940) (lf 7718199347) (lf 7718199347))) (node (node (lf 12013707411) (lf 3219847) (lf 909834881834975268) (lf 12013707411)) (node (lf 92487031301390908245950482) (lf 94565516771372) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 15101255893) (lf 1098983322371915796) (lf 15101255893) (lf 15101255893)) (node (lf 136905775554745) (lf 1098953083654111240) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 8043618171440365453450) (lf 85771570872336) (lf 846774590507466800) (lf 8043618171440365453450)) (node (lf 1531963) (lf 117659958689846) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 891806191083634730) (lf 794719) (lf 794719)) (node (lf 2105535) (lf 945832893064986636) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1105927) (lf 3309867) (lf 945837291111497748) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 8264898035527627112476) (lf 8560181066288524214332) (lf 88253503491431971867082756)) (node (lf 1035941177349128326) (lf 630578720997998600) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1117020816129425576) (lf 1044938474623066172) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 95118293049477) (lf 3424599) (lf 103358119854116) (lf 95118293049477)) (node (lf 1417261) (lf 1134999473396187176) (lf 1417261) (lf 1417261)) (node (lf 8929206034056162730178) (lf 1004418175020449804) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187077582389332) (lf 666607514057605128) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 83418980840616371454885892) (lf 1335320) (lf 1098999263142838308) (lf 83418980840616371454885892)) (node (lf 33538661834773) (lf 100067235512366) (lf 33538661834773) (lf 33538661834773)) (node (lf 104576584825608357357895706) (lf 108864469516324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615707) (lf 7453331357280361742344) (lf 8389615707) (lf 8389615707))) (node (node (lf 85837127663780156267462668) (lf 79169669464080) (lf 1098981670956531760) (lf 85837127663780156267462668)) (node (lf 9224227824150620029098) (lf 13825065032) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15101304993) (lf 103360468844592) (lf 15101304993) (lf 15101304993)) (node (lf 8658034801) (lf 882782497342357516) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 22541666230281) (lf 3424567) (lf 945837291111579668) (lf 22541666230281)) (node (lf 26940786663461) (lf 113260167282716) (lf 8117513256112264724548) (lf 26940786663461)) (node (lf 50033081278475) (lf 828737104602660872) (lf 50033081278475) (lf 50033081278475)) (node (lf 16980418733) (lf 1098986074036666436) (lf 16980418733) (lf 16980418733))) (node (node (lf 11745222795) (lf 3490145) (lf 1098971775351734308) (lf 11745222795)) (node (lf 103365704237196) (lf 783720896652492844) (lf 103365704237196) (lf 103365704237196)) (node (lf 12544308438262509879316) (lf 122605478920212) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 1117027414004498644) (lf 801715503818375176) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 12282159251) (lf 116559171977268) (lf 945863679390810150) (lf 12282159251)) (node (lf 1499191) (lf 100060390408244) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 105015306240038) (lf 53332555816989) (lf 53332555816989)) (node (lf 14020102025499227619388) (lf 8117513223126915891208) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 121508719730829) (lf 9150593946049359642640) (lf 1098993765584617520) (lf 121508719730829)) (node (lf 139100906021037) (lf 123159530176596) (lf 139100906021037) (lf 139100906021037)) (node (lf 1925351) (lf 134153237332016) (lf 1925351) (lf 1925351)) (node (lf 3482023) (lf 7453313345080875483148) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3424537) (lf 9002902897670079692812) (lf 1597573)) (node (lf 1826977) (lf 426008) (lf 7231970454783723536440) (lf 1826977)) (node (lf 1630403) (lf 981901273039798344) (lf 1630403) (lf 1630403)) (node (lf 2007269) (lf 882806688410271800) (lf 2007269) (lf 2007269))) (node (node (lf 9597722763) (lf 3342663) (lf 7305757411287486660628) (lf 9597722763)) (node (lf 128105521160329) (lf 7600842277067709333544) (lf 128105521160329) (lf 128105521160329)) (node (lf 13893198023) (lf 76972189581324) (lf 13893198023) (lf 13893198023)) (node (lf 62129856913457) (lf 1098989367538212938) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10805715085) (lf 3277173) (lf 891813885987192868) (lf 10805715085)) (node (lf 26941055115281) (lf 102266124582956) (lf 26941055115281) (lf 26941055115281)) (node (lf 9003002017000365523092) (lf 909808494965243924) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528440393833) (lf 7305676339897124077576) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 6107144219) (lf 16644595832) (lf 7231970447087142141994) (lf 6107144219)) (node (lf 31339638497305) (lf 981901273039798324) (lf 31339638497305) (lf 31339638497305)) (node (lf 121510733455517) (lf 134153237332006) (lf 121510733455517) (lf 121510733455517)) (node (lf 1056879) (lf 801717702841630732) (lf 1056879) (lf 1056879)))) (node (node (node (lf 1409392645) (lf 3227941) (lf 846758097832935444) (lf 1409392645)) (node (lf 6509830169) (lf 16643981336) (lf 8117513249515194957880) (lf 6509830169)) (node (lf 56630687948871) (lf 1117009263874408532) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642313) (lf 1004410481660166204) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 24740957921293) (lf 3457359) (lf 8117477200926966628372) (lf 24740957921293)) (node (lf 90068884532266470469812234) (lf 116559507521576) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222141603906) (lf 1004406080392364044) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16443662515) (lf 5460866824533992112136) (lf 16443662515) (lf 16443662515))) (node (node (lf 12013756563) (lf 3441021) (lf 1098986069003108388) (lf 12013756563)) (node (lf 133602945163411) (lf 8043708252224643252268) (lf 133602945163411) (lf 133602945163411)) (node (lf 136354475983060) (lf 105014769303588) (lf 136354475983060) (lf 136354475983060)) (node (lf 141303956283625) (lf 8117369107938839773192) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 33537051025421) (lf 6346436645261274316816) (lf 882806686598234160) (lf 33537051025421)) (node (lf 94905178124558541550600218) (lf 138550679928886) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843423) (lf 945860936517435434) (lf 1843423) (lf 1843423)) (node (lf 2056383) (lf 6789167508031340363788) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764852231) (lf 3408175) (lf 6567806583544469602324) (lf 4764852231)) (node (lf 88255274414894044026257412) (lf 7822194192156302082076) (lf 9002920938456868274236) (lf 88255274414894044026257412)) (node (lf 40136939708425) (lf 666607518017028104) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449960491) (lf 891820484734795844) (lf 7449960491) (lf 7449960491))) (node (node (lf 774704907479523466) (lf 3359067) (lf 120952453382180) (lf 774704907479523466)) (node (lf 33538124898341) (lf 7896161319033439420456) (lf 33538124898341) (lf 33538124898341)) (node (lf 8929206034056095482002) (lf 1004423672578670604) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 112434676543674628493180980) (lf 6567707497755597504520) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 85771907383428) (lf 1008895937198424092) (lf 103358119936038) (lf 85771907383428)) (node (lf 64324987412501) (lf 11677532206) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003407855819) (lf 122609103093796) (lf 138003407855819) (lf 138003407855819)) (node (lf 16980599019) (lf 9002857859474782650376) (lf 16980599019) (lf 16980599019))) (node (node (lf 121506572230805) (lf 102264245534736) (lf 990899676335603760) (lf 121506572230805)) (node (lf 1548349) (lf 15033172040) (lf 1548349) (lf 1548349)) (node (lf 843877) (lf 108864469516336) (lf 843877) (lf 843877)) (node (lf 17249050849) (lf 990868890009862156) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 79790579942186610048679940) (lf 3359035) (lf 6789203541226405904404) (lf 79790579942186610048679940)) (node (lf 31339370061863) (lf 10469900316) (lf 9003002007648207601732) (lf 31339370061863)) (node (lf 1053962173398212802) (lf 891787499385962504) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16913350828) (lf 945864786217418822) (lf 16913350828) (lf 16913350828))) (node (node (lf 13892968591) (lf 3260771) (lf 107756703318052) (lf 13892968591)) (node (lf 61026184060967) (lf 7822203208151649861676) (lf 61026184060967) (lf 61026184060967)) (node (lf 16443416787) (lf 105013292957716) (lf 16443416787) (lf 16443416787)) (node (lf 8121147507) (lf 891787497707962376) (lf 8121147507) (lf 8121147507))) (node (node (lf 14429905047) (lf 13087719478) (lf 945866977925742630) (lf 14429905047)) (node (lf 93696104730989123407757334) (lf 102259413696564) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 6241869853) (lf 105015977410598) (lf 6241869853) (lf 6241869853)) (node (lf 14020102025498824769596) (lf 9003001974662858768392) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 8117414157133615939724) (lf 10469212184) (lf 6936804531906789441586) (lf 8117414157133615939724)) (node (lf 138551150198956) (lf 119861129461846) (lf 138551150198956) (lf 138551150198956)) (node (lf 1990891) (lf 882810542271004722) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 9002839847275296391180) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1597575) (lf 3375389) (lf 9002920912068589207564) (lf 1597575)) (node (lf 1826971) (lf 7516618776) (lf 9002857885863061717048) (lf 1826971)) (node (lf 5704851525) (lf 1008923970718318664) (lf 5704851525) (lf 5704851525)) (node (lf 7047274567) (lf 909828286174543928) (lf 7047274567) (lf 7047274567))) (node (node (lf 11476787339) (lf 3490121) (lf 8560136008302017871892) (lf 11476787339)) (node (lf 127555698237576) (lf 92363808997416) (lf 127555698237576) (lf 127555698237576)) (node (lf 13893165199) (lf 860280996711710732) (lf 13893165199) (lf 13893165199)) (node (lf 1657395039200722992) (lf 1044950569250971730) (lf 1657395039200722992) (lf 1657395039200722992))) (node (node (lf 1812111379) (lf 3375481) (lf 1098979471933243428) (lf 1812111379)) (node (lf 11215841098488869093392) (lf 116559775957036) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14430134471) (lf 1004418175557320724) (lf 14430134471) (lf 14430134471)) (node (lf 13872528070710259515496) (lf 801715503818473480) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 10537361547) (lf 117660831318102) (lf 7305793452179133595690) (lf 10537361547)) (node (lf 94300641405253634983526424) (lf 1008926169741606964) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 139103322218653) (lf 93464864096298) (lf 139103322218653) (lf 139103322218653)) (node (lf 1007711) (lf 891789696731217932) (lf 1007711) (lf 1007711)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 945837291111481364) (lf 4630683653)) (node (lf 15100813457) (lf 1008926169741606936) (lf 9003056044246666379320) (lf 15100813457)) (node (lf 98531217785703672605851654) (lf 1135030259722092640) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820840) (lf 1004413780195098684) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 3020136461) (lf 3227987) (lf 8560235087493820203028) (lf 3020136461)) (node (lf 102815948431499) (lf 11275206696) (lf 102815948431499) (lf 102815948431499)) (node (lf 102158438020456222074355730) (lf 891817738975625228) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846315699) (lf 6789032397843495747592) (lf 16846315699) (lf 16846315699))) (node (node (lf 15944596496403) (lf 3359103) (lf 945866977925742628) (lf 15944596496403)) (node (lf 1089971177395601554) (lf 8265123224305089069100) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 16644833494) (lf 105015306240036) (lf 16644833494) (lf 16644833494)) (node (lf 136905641238713) (lf 7231952413996934955016) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 33537050976269) (lf 756683909751963664) (lf 990893079265738800) (lf 33537050976269)) (node (lf 103916399583387) (lf 12482838586) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 1044940128319766570) (lf 1843297) (lf 1843297)) (node (lf 1958111) (lf 7453250294686092181516) (lf 1958111) (lf 1958111)))) (node (node (node (lf 13355786375) (lf 3326257) (lf 8117333085738890510356) (lf 13355786375)) (node (lf 56627600613383) (lf 85766739230748) (lf 9003056046445689634876) (lf 56627600613383)) (node (lf 1477237857281687560) (lf 122604673597448) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1925323) (lf 945863686705791044) (lf 1925323) (lf 1925323))) (node (node (lf 3154255887) (lf 3539291) (lf 801734195516096548) (lf 3154255887)) (node (lf 26941055082509) (lf 9298113868637915480104) (lf 26941055082509) (lf 26941055082509)) (node (lf 51132995624981) (lf 1098983321835044876) (lf 51132995624981) (lf 51132995624981)) (node (lf 139104664576213) (lf 7305577260705321746440) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 954848892909928580) (lf 13087604776) (lf 1098976173398310950) (lf 954848892909928580)) (node (lf 31339638464533) (lf 123156980039726) (lf 31339638464533) (lf 31339638464533)) (node (lf 8191345281055680184474) (lf 120952655151140) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16846315707) (lf 8560172030501967134728) (lf 16846315707) (lf 16846315707))) (node (node (lf 88521223348365) (lf 123154966773776) (lf 1044943972181000240) (lf 88521223348365)) (node (lf 33539064438813) (lf 116562057658446) (lf 33539064438813) (lf 33539064438813)) (node (lf 942183) (lf 122609103093808) (lf 942183) (lf 942183)) (node (lf 3187075) (lf 6936777489418304241676) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92918464454789) (lf 3277117) (lf 7748434233061047418900) (lf 92918464454789)) (node (lf 57728185999399) (lf 8265096193911231774748) (lf 8560280150977884684358) (lf 57728185999399)) (node (lf 8634058124478159274122) (lf 990866690986729480) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 1044943972181205062) (lf 7584211051) (lf 7584211051))) (node (node (lf 26939175854089) (lf 3211625) (lf 127550328537124) (lf 26939175854089)) (node (lf 131403384971407) (lf 11543150636) (lf 131403384971407) (lf 131403384971407)) (node (lf 134704470319301) (lf 801722103908155412) (lf 134704470319301) (lf 134704470319301)) (node (lf 7986667575) (lf 1044909887320260616) (lf 7986667575) (lf 7986667575))) (node (node (lf 31337759285257) (lf 1335368) (lf 990907372917112870) (lf 31337759285257)) (node (lf 855785096552530070) (lf 14227767348) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 53332555767837) (lf 122608700391462) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980598973) (lf 666609713886167052) (lf 16980598973) (lf 16980598973))) (node (node (lf 270359) (lf 837761893560287256) (lf 8117414167024857743410) (lf 270359)) (node (lf 1564735) (lf 123159932829786) (lf 1564735) (lf 1564735)) (node (lf 1990819) (lf 1004413779524010034) (lf 1990819) (lf 1990819)) (node (lf 3408145) (lf 7748479264659274694668) (lf 3408145) (lf 3408145)))))) (node (node (node (node (node (lf 155655) (lf 3178773) (lf 7453367388276404027404) (lf 155655)) (node (lf 188431) (lf 94561490010136) (lf 8117459203021131530290) (lf 188431)) (node (lf 1564855) (lf 138553498501216) (lf 1564855) (lf 1564855)) (node (lf 7047258149) (lf 1004423675128807474) (lf 7047258149) (lf 7047258149))) (node (node (lf 92368641532036) (lf 3260741) (lf 7305739396888977145876) (lf 92368641532036)) (node (lf 31338833158153) (lf 774711499716657192) (lf 9002956974950468698186) (lf 31338833158153)) (node (lf 182525104832580) (lf 1098983321566609416) (lf 182525104832580) (lf 182525104832580)) (node (lf 7449731119) (lf 990902981514461258) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035244966473436872712) (lf 3408241) (lf 891810587452260388) (lf 10035244966473436872712)) (node (lf 1071961176664260750) (lf 1008900880973856812) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443416773) (lf 882810540257738772) (lf 16443416773) (lf 16443416773)) (node (lf 16577880279) (lf 846751500763185160) (lf 16577880279) (lf 16577880279))) (node (node (lf 10330428896601853558792) (lf 14631329882) (lf 846770192460939306) (lf 10330428896601853558792)) (node (lf 1515577) (lf 16643981364) (lf 1515577) (lf 1515577)) (node (lf 6241820701) (lf 122609640030246) (lf 6241820701) (lf 6241820701)) (node (lf 16980549853) (lf 7748299120674179547148) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1597587) (lf 3522845) (lf 9003001976861882023948) (lf 1597587)) (node (lf 1826959) (lf 589848) (lf 8560172056890246201400) (lf 1826959)) (node (lf 116561454579844) (lf 8265105228598277226574) (lf 116561454579844) (lf 116561454579844)) (node (lf 16577798375) (lf 990893079467360312) (lf 16577798375) (lf 16577798375))) (node (node (lf 7453250302387237781643) (lf 3342667) (lf 8117450179329202356244) (lf 7453250302387237781643)) (node (lf 32438613270539) (lf 100066832859176) (lf 32438613270539) (lf 32438613270539)) (node (lf 15034073232) (lf 860285394758287372) (lf 15034073232) (lf 15034073232)) (node (lf 8255348851) (lf 1044956066809110620) (lf 8255348851) (lf 8255348851))) (node (node (lf 5570453523) (lf 3506553) (lf 1044938474622779428) (lf 5570453523)) (node (lf 63225878470707) (lf 138550008840236) (lf 63225878470707) (lf 63225878470707)) (node (lf 16577650839) (lf 1044940126843371540) (lf 16577650839) (lf 16577650839)) (node (lf 13872528070710125199416) (lf 945830694041813000) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12550627467) (lf 1116971880478343184) (lf 8560199070791429079082) (lf 12550627467)) (node (lf 136351858475176) (lf 12214403126) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135028616763703452) (lf 882798991828877354) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 2105591) (lf 1098955282677268492) (lf 2105591) (lf 2105591)))) (node (node (node (lf 10000375941) (lf 3162411) (lf 846758097832951828) (lf 10000375941)) (node (lf 417827) (lf 7600815248872875294748) (lf 8560172059089269456956) (lf 417827)) (node (lf 127007486173319) (lf 107764958093380) (lf 127007486173319) (lf 127007486173319)) (node (lf 136355080093924) (lf 990895278490615868) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 86321394720901) (lf 3424597) (lf 3221536804) (lf 86321394720901)) (node (lf 8633859947400709554314) (lf 963862685005971496) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 120410953375891) (lf 1004413776973873164) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867061) (lf 8117197971152999383048) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 46732801187861) (lf 3539327) (lf 1044950569250865188) (lf 46732801187861)) (node (lf 31339638579221) (lf 11677368366) (lf 31339638579221) (lf 31339638579221)) (node (lf 51133398212635) (lf 107764957872164) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712016057) (lf 9002839845076273135624) (lf 16712016057) (lf 16712016057))) (node (node (lf 85837127537679366701088780) (lf 95667175669776) (lf 909830483788398640) (lf 85837127537679366701088780)) (node (lf 138001260109979) (lf 136351925076026) (lf 138001260109979) (lf 138001260109979)) (node (lf 1585337444088922144) (lf 105015708942384) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 8658067577) (lf 801717702841729036) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 40133852209159) (lf 3326259) (lf 882786895388868628) (lf 40133852209159)) (node (lf 88859811084653856798556166) (lf 100066027552796) (lf 8117477227315245695044) (lf 88859811084653856798556166)) (node (lf 7181393995) (lf 74773166424072) (lf 7181393995) (lf 7181393995)) (node (lf 16846250155) (lf 1044942878508122180) (lf 16846250155) (lf 16846250155))) (node (node (lf 9731956871) (lf 3408225) (lf 909820588183601188) (lf 9731956871)) (node (lf 12684992683) (lf 9298167911833444024360) (lf 12684992683) (lf 12684992683)) (node (lf 51132995510293) (lf 122605478903828) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298276040563618513108) (lf 74769341120520) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 3691192343) (lf 1335348) (lf 1044938474622779430) (lf 3691192343)) (node (lf 64325524299797) (lf 9298167915131978907694) (lf 64325524299797) (lf 64325524299797)) (node (lf 53332555817045) (lf 134153237332004) (lf 53332555817045) (lf 53332555817045)) (node (lf 68727732084797) (lf 7748542312855034740744) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 103914386137229) (lf 1008885487811231760) (lf 1098989367538040880) (lf 103914386137229)) (node (lf 68723570745373) (lf 138552290541646) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990885) (lf 122610311200816) (lf 1990885) (lf 1990885)) (node (lf 3293443) (lf 6936804511016068513804) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3326229) (lf 9002893890470824935436) (lf 1138821)) (node (lf 1319063) (lf 11677319192) (lf 8560280139982768406578) (lf 1319063)) (node (lf 614467) (lf 954876376337989704) (lf 614467) (lf 614467)) (node (lf 1908965) (lf 1098983324385181746) (lf 1908965) (lf 1908965))) (node (node (lf 5033287691) (lf 3211591) (lf 8560117993903508357140) (lf 5033287691)) (node (lf 57728186064937) (lf 783718697629237288) (lf 9003002015344788996178) (lf 57728186064937)) (node (lf 12322920488879339945998) (lf 666609717040283660) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 1044946171204460618) (lf 16040911023) (lf 16040911023))) (node (node (lf 9731956873) (lf 3506545) (lf 1098976173398310948) (lf 9731956873)) (node (lf 26941189333009) (lf 7822239236948668891180) (lf 26941189333009) (lf 26941189333009)) (node (lf 121510330671253) (lf 891794096455729172) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577650871) (lf 765686706665242632) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946378259) (lf 917571) (lf 9002812842170206535722) (lf 1946378259)) (node (lf 31339772715033) (lf 7516782644) (lf 31339772715033) (lf 31339772715033)) (node (lf 139103322218715) (lf 127556167467046) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445872513900345000124) (lf 76968364376076) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409359877) (lf 3522847) (lf 81367081975828) (lf 1409359877)) (node (lf 2214830097) (lf 14630469656) (lf 9002902921859335503928) (lf 2214830097)) (node (lf 1630279) (lf 9298140914424935563348) (lf 1630279) (lf 1630279)) (node (lf 1108016365787996358) (lf 1098983324787834936) (lf 1108016365787996358) (lf 1108016365787996358))) (node (node (lf 1946263563) (lf 3359055) (lf 8560181044298291658772) (lf 1946263563)) (node (lf 90067113590792198824411146) (lf 7600896320263237877800) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 1835152) (lf 828739303625916428) (lf 1835152) (lf 1835152)) (node (lf 16577896691) (lf 1099005865245966440) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161191059) (lf 3375485) (lf 945863679390810148) (lf 14161191059)) (node (lf 92487031319405306755432466) (lf 1116987273641525292) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 16711868629) (lf 1099000914557960212) (lf 16711868629) (lf 16711868629)) (node (lf 16712130793) (lf 6789203534629336137736) (lf 16712130793) (lf 16712130793))) (node (node (lf 1286173) (lf 702640711539064848) (lf 882803388063301680) (lf 1286173)) (node (lf 33539064487979) (lf 123157516910646) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 909832139498405930) (lf 778331) (lf 778331)) (node (lf 2056439) (lf 990868890009780236) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1006706695) (lf 3326251) (lf 990873288056291348) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 774704901304713244) (lf 9002902924058358759484) (lf 88255274414894044227608610)) (node (lf 1035945575395639430) (lf 1004379691844468744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136355080093864) (lf 1098983325056270396) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 6346382602072256233604) (lf 3473751) (lf 107756703236132) (lf 6346382602072256233604)) (node (lf 26941055131685) (lf 7822347321140702724136) (lf 26941055131685) (lf 26941055131685)) (node (lf 8043744303020015894674) (lf 990868890009985036) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434676557187077582389300) (lf 666607514191822856) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 83418980840616371656237060) (lf 1597464) (lf 1099005860212703268) (lf 83418980840616371656237060)) (node (lf 64325524299827) (lf 7822239238048180518958) (lf 64325524299827) (lf 64325524299827)) (node (lf 121510733439179) (lf 108858027065380) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615675) (lf 7748479262460251439112) (lf 8389615675) (lf 8389615675))) (node (node (lf 85837127663781805736230924) (lf 954842291477315600) (lf 891820483057057840) (lf 85837127663781805736230924)) (node (lf 9224227824150620029082) (lf 14227767368) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 2105569) (lf 107764957872176) (lf 2105569) (lf 2105569)) (node (lf 8658034785) (lf 891789696731316236) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 40133852274697) (lf 3506487) (lf 990873288056373268) (lf 40133852274697)) (node (lf 31338833174565) (lf 116558702215196) (lf 8560235113882099269700) (lf 31338833174565)) (node (lf 99740291233317385788735498) (lf 860290892048072712) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16913350884) (lf 1098986069003329604) (lf 16913350884) (lf 16913350884))) (node (node (lf 13892706443) (lf 3514795) (lf 97859890708516) (lf 13892706443)) (node (lf 1433647) (lf 6715398563727063498796) (lf 1433647) (lf 1433647)) (node (lf 12544308438262509764628) (lf 860280997248581652) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 1135041812513980628) (lf 828737101985251336) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 14429642899) (lf 117658683621428) (lf 990899676335603750) (lf 14429642899)) (node (lf 31339772796967) (lf 954863182198259764) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241869909) (lf 122607492284454) (lf 6241869909) (lf 6241869909)) (node (lf 114852675792889672658288700) (lf 8560235080896750436360) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6936696433977169445004) (lf 1116971880479064080) (lf 1044956066809086000) (lf 6936696433977169445004)) (node (lf 139100906021021) (lf 14227996756) (lf 139100906021021) (lf 139100906021021)) (node (lf 1990887) (lf 134148203995184) (lf 1990887) (lf 1990887)) (node (lf 3178761) (lf 7748461250260765179916) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3473689) (lf 7748542315054057996300) (lf 1138823)) (node (lf 1269911) (lf 4832264216) (lf 7305757431078695960632) (lf 1269911)) (node (lf 1663171) (lf 1008922871206674504) (lf 1663171) (lf 1663171)) (node (lf 1876165) (lf 891817741928415288) (lf 1876165) (lf 1876165))) (node (node (lf 10403029131) (lf 3375433) (lf 7453331363877431509012) (lf 10403029131)) (node (lf 12349415560) (lf 819747494782468136) (lf 12349415560) (lf 12349415560)) (node (lf 16040714443) (lf 122604942032908) (lf 16040714443) (lf 16040714443)) (node (lf 70926084153393) (lf 990907379560972370) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 10805715081) (lf 3309941) (lf 909828284765110308) (lf 10805715081)) (node (lf 62125695672361) (lf 7822257251347178405932) (lf 62125695672361) (lf 62125695672361)) (node (lf 1761367) (lf 1004413777510744084) (lf 1761367) (lf 1761367)) (node (lf 70926621122665) (lf 8117333079141820743688) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 6107127819) (lf 16913031292) (lf 7305757423382114566186) (lf 6107127819)) (node (lf 66524279119913) (lf 1008922871206674484) (lf 66524279119913) (lf 66524279119913)) (node (lf 139103053766813) (lf 134148203995174) (lf 139103053766813) (lf 139103053766813)) (node (lf 1056863) (lf 828739301008506892) (lf 1056863) (lf 1056863)))) (node (node (node (lf 2483134469) (lf 3260709) (lf 882786895388770324) (lf 2483134469)) (node (lf 6509830161) (lf 16912449560) (lf 9002956965054864048184) (lf 6509830161)) (node (lf 56630687883271) (lf 8265123247394833252438) (lf 56630687883271) (lf 56630687883271)) (node (lf 66528037642281) (lf 891816086688284732) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 1946296333) (lf 3490127) (lf 8560199058696801173524) (lf 1946296333)) (node (lf 102816082665643) (lf 117659019165736) (lf 102816082665643) (lf 102816082665643)) (node (lf 102157552558725185994768402) (lf 882810539720867852) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577880275) (lf 630578717038575624) (lf 16577880275) (lf 16577880275))) (node (node (lf 14161240211) (lf 3473789) (lf 945864778902454308) (lf 14161240211)) (node (lf 133603213598867) (lf 8043735273822407524396) (lf 133603213598867) (lf 133603213598867)) (node (lf 15034138836) (lf 93464864047140) (lf 15034138836) (lf 15034138836)) (node (lf 17249018101) (lf 8560090965708674318344) (lf 17249018101) (lf 17249018101))) (node (node (lf 18143888187405) (lf 756683905725431824) (lf 891813885987192880) (lf 18143888187405)) (node (lf 103916399648939) (lf 963870383332311094) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 945849386612178986) (lf 1827035) (lf 1827035)) (node (lf 2023663) (lf 6936741460621285212172) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3178801) (lf 6936741465019331723284) (lf 4765048839)) (node (lf 30239724216359) (lf 8264916049926136627228) (lf 8560235109484052758588) (lf 30239724216359)) (node (lf 57729259986953) (lf 1004384089891045384) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 909834889686761540) (lf 7181262891) (lf 7181262891))) (node (node (lf 774704907278172292) (lf 3391835) (lf 127550328455204) (lf 774704907278172292)) (node (lf 24741897609229) (lf 8265096200508301541416) (lf 24741897609229) (lf 24741897609229)) (node (lf 1744981) (lf 1044940126306500620) (lf 1744981) (lf 1744981)) (node (lf 112434676557187076642734132) (lf 6789068426640514777096) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 954848892909928580) (lf 11274616867) (lf 107756703318054) (lf 954848892909928580)) (node (lf 33538930286629) (lf 116559910174766) (lf 33538930286629) (lf 33538930286629)) (node (lf 120410684874907) (lf 115461539381284) (lf 120410684874907) (lf 120410684874907)) (node (lf 16980599003) (lf 7305793433487435923464) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186381) (lf 9664266256) (lf 1044942872669356080) (lf 103914386186381)) (node (lf 33539064504365) (lf 917576) (lf 33539064504365) (lf 33539064504365)) (node (lf 876645) (lf 108858027065392) (lf 876645) (lf 876645)) (node (lf 17249018081) (lf 1044912086343614476) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 79791760605864921497911300) (lf 3391803) (lf 6936777493816350752788) (lf 79791760605864921497911300)) (node (lf 26940786663433) (lf 136349911810076) (lf 9003056050843736145988) (lf 26940786663433)) (node (lf 981897982089117834) (lf 909801897895477256) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554170441900) (lf 945864779774967878) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 7600842263877932630150) (lf 3309923) (lf 108856349163556) (lf 7600842263877932630150)) (node (lf 25841409253391) (lf 8264925065921484406828) (lf 25841409253391) (lf 25841409253391)) (node (lf 14295916693) (lf 81370236190740) (lf 14295916693) (lf 14295916693)) (node (lf 8121147495) (lf 909801896485879816) (lf 8121147495) (lf 8121147495))) (node (node (lf 963870385950048390) (lf 12483584058) (lf 990902974870536230) (lf 963870385950048390)) (node (lf 101717107957911) (lf 954865381221548084) (lf 101717107957911) (lf 101717107957911)) (node (lf 68725718605853) (lf 122608163455014) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980599029) (lf 9003056017858387312648) (lf 16980599029) (lf 16980599029))) (node (node (lf 8117414155484147122316) (lf 774711497837576216) (lf 9002839868166017318962) (lf 8117414155484147122316)) (node (lf 138551150198940) (lf 123159664394326) (lf 138551150198940) (lf 138551150198940)) (node (lf 1925315) (lf 882803389875388466) (lf 1925315) (lf 1925315)) (node (lf 3244301) (lf 7231970430594467725324) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3391773) (lf 8117513225325939146764) (lf 1204363)) (node (lf 1237135) (lf 138546787024920) (lf 7305793459875714990136) (lf 1237135)) (node (lf 6778593349) (lf 1008926169741606984) (lf 6778593349) (lf 6778593349)) (node (lf 7047274535) (lf 1004413779926663224) (lf 7047274535) (lf 7047274535))) (node (node (lf 13624270987) (lf 3162443) (lf 9002857866071852417044) (lf 13624270987)) (node (lf 127555698237576) (lf 954855485616848936) (lf 127555698237576) (lf 127555698237576)) (node (lf 16040714383) (lf 765688908842614796) (lf 16040714383) (lf 16040714383)) (node (lf 13577380161132323209264) (lf 1044957723190165586) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 3422724115) (lf 3408249) (lf 882808885621522468) (lf 3422724115)) (node (lf 11216124826914795094032) (lf 117659287601196) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 16577650899) (lf 990873288056496148) (lf 16577650899) (lf 16577650899)) (node (lf 113643749955258445950943288) (lf 828737101985349640) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 12550643867) (lf 774698303697911824) (lf 7453367404769078444074) (lf 12550643867)) (node (lf 136901614297257) (lf 1135026961187029044) (lf 136901614297257) (lf 136901614297257)) (node (lf 139103053717661) (lf 860285396771553322) (lf 139103053717661) (lf 139103053717661)) (node (lf 974959) (lf 909804095509135372) (lf 974959) (lf 974959)))) (node (node (node (lf 4630814725) (lf 3211559) (lf 990873288056274964) (lf 4630814725)) (node (lf 123156108116112) (lf 136347495825432) (lf 7305793462074738245692) (lf 123156108116112)) (node (lf 98531217821732469624815622) (lf 105012756471820) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807456308923179341512744) (lf 945860937725395004) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 80999653353768227677749252) (lf 3277139) (lf 9002956945263654748180) (lf 80999653353768227677749252)) (node (lf 129205167038635) (lf 136350717116456) (lf 129205167038635) (lf 129205167038635)) (node (lf 120410953392339) (lf 891789698409218060) (lf 120410953392339) (lf 120410953392339)) (node (lf 16309182643) (lf 6936606350433440595976) (lf 16309182643) (lf 16309182643))) (node (node (lf 29139004465171) (lf 3383707) (lf 990902974870536228) (lf 29139004465171)) (node (lf 1089973376418857106) (lf 1008900882047959084) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 16644833492) (lf 105015708942372) (lf 16644833492) (lf 16644833492)) (node (lf 16712114361) (lf 7305739390291907379208) (lf 16712114361) (lf 16712114361))) (node (node (lf 51129237020685) (lf 774698304234946576) (lf 1044936275599491120) (lf 51129237020685)) (node (lf 138001394393259) (lf 116560715481146) (lf 138001394393259) (lf 138001394393259)) (node (lf 1585337444088922204) (lf 1044928579018416170) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 1958079) (lf 7748398199865981878284) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355835527) (lf 3162419) (lf 9002776801278559600660) (lf 13355835527)) (node (lf 30239724199943) (lf 954848888547082268) (lf 7748524331441874059332) (lf 30239724199943)) (node (lf 1477237857281671176) (lf 105012487569416) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1925291) (lf 945863680263340100) (lf 1925291) (lf 1925291))) (node (node (lf 5301739535) (lf 3293533) (lf 828755793682972708) (lf 5301739535)) (node (lf 33538393350157) (lf 8265123222106065813544) (lf 33538393350157) (lf 33538393350157)) (node (lf 64327135158341) (lf 1098955282677751820) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104933028069) (lf 7453151213295266594824) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 116558702747780) (lf 11544059948) (lf 882806686598234150) (lf 116558702747780)) (node (lf 64325255864357) (lf 11677859886) (lf 64325255864357) (lf 64325255864357)) (node (lf 9224371956933029675162) (lf 122610311200804) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16846250203) (lf 9002893888271801679880) (lf 16846250203) (lf 16846250203))) (node (node (lf 103914654638229) (lf 9664593936) (lf 1098987168514752560) (lf 103914654638229)) (node (lf 68723570860061) (lf 117661569302606) (lf 68723570860061) (lf 68723570860061)) (node (lf 942187) (lf 115461539381296) (lf 942187) (lf 942187)) (node (lf 3195139) (lf 7231925394598193938444) (lf 3195139) (lf 3195139)))) (node (node (node (lf 756683911430455428) (lf 3350935) (lf 8560090972305744085012) (lf 756683911430455428)) (node (lf 57727112241161) (lf 8265105201110486532124) (lf 9003002008747719229510) (lf 57727112241161)) (node (lf 6241738821) (lf 990866691188293640) (lf 6241738821) (lf 6241738821)) (node (lf 7584211047) (lf 1044957722384859206) (lf 7584211047) (lf 7584211047))) (node (node (lf 26939175837705) (lf 3309929) (lf 134148203610148) (lf 26939175837705)) (node (lf 104465350082702) (lf 94562832252972) (lf 104465350082702) (lf 104465350082702)) (node (lf 134704470319253) (lf 1004400583371014164) (lf 134704470319253) (lf 134704470319253)) (node (lf 16712130803) (lf 1098953083654012936) (lf 16712130803) (lf 16712130803))) (node (node (lf 31338296188937) (lf 1597512) (lf 1098993765584617510) (lf 31338296188937)) (node (lf 1107989974287311026) (lf 14362001460) (lf 1107989974287311026) (lf 1107989974287311026)) (node (lf 8389402717) (lf 108858027065382) (lf 8389402717) (lf 8389402717)) (node (lf 17249050869) (lf 6789068428839538032652) (lf 17249050869) (lf 17249050869))) (node (node (lf 270351) (lf 11274616856) (lf 9002857882564526833714) (lf 270351)) (node (lf 516155) (lf 14630649946) (lf 516155) (lf 516155)) (node (lf 8929278100447367282850) (lf 945860937054306354) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3440913) (lf 8117414146134136815628) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 155659) (lf 3195157) (lf 7748515293456293724172) (lf 155659)) (node (lf 778255) (lf 11543085080) (lf 9002902918560800620594) (lf 778255)) (node (lf 1564847) (lf 16643981424) (lf 1564847) (lf 1564847)) (node (lf 7852564549) (lf 1044940128856637490) (lf 7852564549) (lf 7852564549))) (node (node (lf 1138699) (lf 3293509) (lf 7453313349478921994260) (lf 1138699)) (node (lf 57728185999397) (lf 8264916056523206393896) (lf 8560280153176907939914) (lf 57728185999397)) (node (lf 182525104832524) (lf 1098953083654496264) (lf 182525104832524) (lf 182525104832524)) (node (lf 16040943823) (lf 990902975072010314) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035244966473436856328) (lf 3441009) (lf 909824986230177828) (lf 10035244966473436856328)) (node (lf 26941189365801) (lf 94565516607532) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295802005) (lf 882786897200971796) (lf 14295802005) (lf 14295802005)) (node (lf 16577880247) (lf 990866690986524680) (lf 16577880247) (lf 16577880247))) (node (node (lf 10330428900450345598984) (lf 15033983072) (lf 882798990016774186) (lf 10330428900450345598984)) (node (lf 31339772813353) (lf 16912449588) (lf 31339772813353) (lf 31339772813353)) (node (lf 68725718556701) (lf 120959097602086) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980549821) (lf 8117234002149041668108) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 9003056020057410568204) (lf 7158066364012550996100)) (node (lf 8191210140627507527822) (lf 13825064984) (lf 9002893914660080746552) (lf 8191210140627507527822)) (node (lf 125357547602052) (lf 8265123242996786741326) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257863) (lf 1004423675531460664) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 3391821) (lf 8560172037099036901396) (lf 1155085)) (node (lf 58827831877675) (lf 819747495990444072) (lf 58827831877675) (lf 58827831877675)) (node (lf 1687696) (lf 801717705861644300) (lf 1687696) (lf 1687696)) (node (lf 7852679251) (lf 1044957723861254236) (lf 7852679251) (lf 7852679251))) (node (node (lf 10134659219) (lf 3539321) (lf 1098981670956531748) (lf 10134659219)) (node (lf 92484965266054652776169490) (lf 954857684640268332) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 135804116164759) (lf 1044916484390510612) (lf 135804116164759) (lf 135804116164759)) (node (lf 136905775554793) (lf 990866690986606600) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698111115) (lf 6198808649475800924176) (lf 9002920928561263624234) (lf 14698111115)) (node (lf 136351858475176) (lf 113261912113206) (lf 136351858475176) (lf 136351858475176)) (node (lf 1135030266232471708) (lf 1004410480452206634) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2105583) (lf 76969035481100) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221601413) (lf 3195179) (lf 882786895388786708) (lf 13221601413)) (node (lf 1400995) (lf 7822176177757792567324) (lf 9002893916859104002108) (lf 1400995)) (node (lf 1035945575865442498) (lf 127556167467103) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1117020816129425576) (lf 1004423675799896124) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 95117487743109) (lf 3359063) (lf 97859890626596) (lf 95117487743109)) (node (lf 8633913990596238000266) (lf 1008898681950765096) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 133605092909203) (lf 945860934504169484) (lf 133605092909203) (lf 133605092909203)) (node (lf 66528305913909) (lf 8559919828922833928200) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980840616371656237074) (lf 10939924496) (lf 1098993765584617508) (lf 83418980840616371656237074)) (node (lf 64325255864371) (lf 95662343880750) (lf 64325255864371) (lf 64325255864371)) (node (lf 67626072694859) (lf 107758515421220) (lf 67626072694859) (lf 67626072694859)) (node (lf 9445854497302812360888) (lf 7231970428395444469768) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 85837127663781805736280084) (lf 819734300642934800) (lf 990895278289027120) (lf 85837127663781805736280084)) (node (lf 138001260044443) (lf 138550948364346) (lf 138001260044443) (lf 138001260044443)) (node (lf 1843421) (lf 101161445556272) (lf 1843421) (lf 1843421)) (node (lf 8658067569) (lf 828739301008605196) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13745036271621) (lf 3424565) (lf 891794094777827348) (lf 13745036271621)) (node (lf 88859811120682653817520134) (lf 102265050841116) (lf 8560199085085080240196) (lf 88859811120682653817520134)) (node (lf 6107521035) (lf 860285394489851912) (lf 6107521035) (lf 6107521035)) (node (lf 15772246187) (lf 1044942872669577284) (lf 15772246187) (lf 15772246187))) (node (node (lf 11745239183) (lf 3440993) (lf 990885382684229668) (lf 11745239183)) (node (lf 11611234445) (lf 1134999473396514856) (lf 11611234445) (lf 11611234445)) (node (lf 64327672045589) (lf 105013292875796) (lf 64327672045589) (lf 64327672045589)) (node (lf 1135043461982863588) (lf 765686706262540296) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838675991) (lf 1597492) (lf 891820483057057830) (lf 5838675991)) (node (lf 64324987297813) (lf 837769590141796404) (lf 64324987297813) (lf 64324987297813)) (node (lf 6510321755) (lf 134148203995172) (lf 6510321755) (lf 6510321755)) (node (lf 68727329235005) (lf 8560199052099731406856) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 121506572181645) (lf 8265096187314162008080) (lf 990907372917112880) (lf 121506572181645)) (node (lf 11658900734476825231388) (lf 117661971955796) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1876163) (lf 127556167467056) (lf 1876163) (lf 1876163)) (node (lf 3326211) (lf 7231952416195958210572) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204357) (lf 3375385) (lf 7453376395475658784780) (lf 1204357)) (node (lf 1319055) (lf 1116988373152940056) (lf 9003001997752602951730) (lf 1319055)) (node (lf 680003) (lf 963883575726948424) (lf 680003) (lf 680003)) (node (lf 16443580645) (lf 860290895269298232) (lf 16443580645) (lf 16443580645))) (node (node (lf 5033385995) (lf 3260743) (lf 9002839851673342902292) (lf 5033385995)) (node (lf 57727649128457) (lf 95668786282536) (lf 9003056058540317540434) (lf 57727649128457)) (node (lf 12322920488879339913230) (lf 1004384090159480844) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 1044957722653294666) (lf 16040714415) (lf 16040714415))) (node (node (lf 88520417976457) (lf 3539313) (lf 846777889042399268) (lf 88520417976457)) (node (lf 62125695688745) (lf 7896026213243641315372) (lf 62125695688745) (lf 62125695688745)) (node (lf 134705007206549) (lf 1004411578487455764) (lf 134705007206549) (lf 134705007206549)) (node (lf 9150697582724241866934) (lf 6936741458422261956616) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1946378251) (lf 1597552) (lf 6936804527508742930474) (lf 1946378251)) (node (lf 66524279136297) (lf 954876376337989684) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709890977949) (lf 127550328922150) (lf 123709890977949) (lf 123709890977949)) (node (lf 1056891) (lf 765688905285795852) (lf 1056891) (lf 1056891)))) (node (node (node (lf 2483101701) (lf 3178789) (lf 801722100888141844) (lf 2483101701)) (node (lf 6509830173) (lf 15033171992) (lf 8117477220718175928376) (lf 6509830173)) (node (lf 47834058006599) (lf 1008922872280514644) (lf 47834058006599) (lf 47834058006599)) (node (lf 1908841) (lf 882810542942093372) (lf 1908841) (lf 1908841))) (node (node (lf 3020005387) (lf 3408207) (lf 9002902902068126203924) (lf 3020005387)) (node (lf 90068884532267570048622626) (lf 11274879016) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 1728595) (lf 860290892316508172) (lf 1728595) (lf 1728595)) (node (lf 16846332147) (lf 1099005860212703327) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013723795) (lf 3391869) (lf 990899676335603748) (lf 12013723795)) (node (lf 102816619585683) (lf 7822347323339725979692) (lf 102816619585683) (lf 102816619585683)) (node (lf 16711950551) (lf 12818104356) (lf 16711950551) (lf 16711950551)) (node (lf 136905775456441) (lf 7231925392399170682888) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 15944730714125) (lf 7822122127965194256400) (lf 1098976173398310960) (lf 15944730714125)) (node (lf 32439015923739) (lf 12214730806) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 909820589593149482) (lf 778327) (lf 778327)) (node (lf 2056431) (lf 1044912086343532556) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 1098959680723795988) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 94568469331996) (lf 8117477222917199183932) (lf 88255274378863047984037892)) (node (lf 8486466157489704943750) (lf 666607515869544456) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136355080077480) (lf 1098981670956818492) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 702640716170477700) (lf 3490135) (lf 111055640772644) (lf 702640716170477700)) (node (lf 33538393350187) (lf 8043708250025619996712) (lf 33538393350187) (lf 33538393350187)) (node (lf 8929188018558074372242) (lf 990896930777956364) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676557187077582258228) (lf 6272559592575707807752) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 117108525670547) (lf 10940022812) (lf 909820588183601190) (lf 117108525670547)) (node (lf 29140480991253) (lf 102266258800686) (lf 29140480991253) (lf 29140480991253)) (node (lf 138003542139083) (lf 111063492804644) (lf 138003542139083) (lf 138003542139083)) (node (lf 8255135803) (lf 8117414143935113560072) (lf 8255135803) (lf 8255135803))) (node (node (lf 86322065875085) (lf 100065222246416) (lf 909834881834975280) (lf 86322065875085)) (node (lf 9224227824150619963546) (lf 14362001480) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1843361) (lf 107758515421232) (lf 1843361) (lf 1843361)) (node (lf 8657969249) (lf 909804095509233676) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 40134926016521) (lf 3522871) (lf 1044916484390125588) (lf 40134926016521)) (node (lf 22542605918217) (lf 117658213859356) (lf 9002956971651933814852) (lf 22542605918217)) (node (lf 129207314800843) (lf 882810539452432392) (lf 129207314800843) (lf 129207314800843)) (node (lf 138554170441900) (lf 909835989198389318) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 11745222791) (lf 3539297) (lf 101158828245028) (lf 11745222791)) (node (lf 26941189349415) (lf 95669054717996) (lf 26941189349415) (lf 26941189349415)) (node (lf 14832804051) (lf 765693306889125908) (lf 14832804051) (lf 14832804051)) (node (lf 1135043461982748884) (lf 846751500763168776) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 12282159239) (lf 10939662388) (lf 1044942872669356070) (lf 12282159239)) (node (lf 65424633258023) (lf 100063074762804) (lf 65424633258023) (lf 65424633258023)) (node (lf 51133398294557) (lf 105015708942374) (lf 51133398294557) (lf 51133398294557)) (node (lf 14020102025499227422780) (lf 9002956938666584981512) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 8117288054694580748428) (lf 774704900767711256) (lf 1098999263142838320) (lf 8117288054694580748428)) (node (lf 139100905906333) (lf 136353669906516) (lf 139100905906333) (lf 139100905906333)) (node (lf 1892547) (lf 860288695843356722) (lf 1892547) (lf 1892547)) (node (lf 3211529) (lf 8117396131735627300876) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204359) (lf 3490073) (lf 8117477196528920117260) (lf 1204359)) (node (lf 1269903) (lf 116553870114840) (lf 8117414170323392626744) (lf 1269903)) (node (lf 1728707) (lf 116555749425224) (lf 1728707) (lf 1728707)) (node (lf 16443547845) (lf 891813887665029176) (lf 16443547845) (lf 16443547845))) (node (node (lf 11476770955) (lf 3424585) (lf 7748479269057321205780) (lf 11476770955)) (node (lf 15570763945) (lf 837761893560385576) (lf 15570763945) (lf 15570763945)) (node (lf 13893197967) (lf 76972189597708) (lf 13893197967) (lf 13893197967)) (node (lf 1657395039200723048) (lf 990907373118521426) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 720655664502898824) (lf 3342709) (lf 990893079265738788) (lf 720655664502898824)) (node (lf 62125695672337) (lf 11543314476) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104422856248672278) (lf 945860935041040404) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 70926621122617) (lf 8560054936911655288840) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 6107389979) (lf 116559171977288) (lf 8117414162626811232298) (lf 6107389979)) (node (lf 66524279119897) (lf 116555749425204) (lf 66524279119897) (lf 66524279119897)) (node (lf 139103322218709) (lf 134155384815654) (lf 139103322218709) (lf 139103322218709)) (node (lf 1007735) (lf 846753699786424332) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 891794094777729044) (lf 4630618117)) (node (lf 10805813393) (lf 116553870278680) (lf 8560280143281303289912) (lf 10805813393)) (node (lf 98531217821735768226848834) (lf 1008923971792142422) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 62129453998121) (lf 909832140706365500) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 3020038157) (lf 3162451) (lf 9002920916466635718676) (lf 3020038157)) (node (lf 96218878664843) (lf 119858042454056) (lf 96218878664843) (lf 96218878664843)) (node (lf 102158438002440724053245970) (lf 882782499154460684) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577880243) (lf 630578717172793352) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161436819) (lf 3506557) (lf 1044943972181000228) (lf 14161436819)) (node (lf 837769598262853778) (lf 8265096202707324796972) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 136354475983060) (lf 12818186276) (lf 136354475983060) (lf 136354475983060)) (node (lf 141303956283577) (lf 9002812823478508863496) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 33537319477269) (lf 92368640737296) (lf 909828284765110320) (lf 33537319477269)) (node (lf 103916399648923) (lf 8265123229802647207990) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 990896932791222314) (lf 1827031) (lf 1827031)) (node (lf 2023647) (lf 7231889365801174908940) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9597689991) (lf 3211569) (lf 7231889370199221420052) (lf 9597689991)) (node (lf 30239321546759) (lf 95667980976156) (lf 8560280145480326545468) (lf 30239321546759)) (node (lf 57729259970569) (lf 105012487553032) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958123) (lf 909834883244310596) (lf 1958123) (lf 1958123))) (node (node (lf 774704907479523460) (lf 3473755) (lf 134148203528228) (lf 774704907479523460)) (node (lf 33538124898317) (lf 954855487496159272) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995625029) (lf 1044912086343999500) (lf 51132995625029) (lf 51132995625029)) (node (lf 139104933028083) (lf 6936642379230459625480) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 116558702747794) (lf 11275624488) (lf 111055640854566) (lf 116558702747794)) (node (lf 33538930286613) (lf 117659421818926) (lf 33538930286613) (lf 33538930286613)) (node (lf 138003407855771) (lf 115455096930340) (lf 138003407855771) (lf 138003407855771)) (node (lf 16980598971) (lf 7748515291257270468616) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230797) (lf 116557896908816) (lf 1098986069003108400) (lf 121506572230797)) (node (lf 33539064504349) (lf 16643981384) (lf 33539064504349) (lf 33539064504349)) (node (lf 942181) (lf 111063492804656) (lf 942181) (lf 942181)) (node (lf 141304157634784) (lf 1098955282677366796) (lf 141304157634784) (lf 141304157634784)))) (node (node (node (lf 79791760605869319544422404) (lf 3440955) (lf 7231925398996240449556) (lf 79791760605869319544422404)) (node (lf 57727649128487) (lf 138548935098396) (lf 8117477228414757322822) (lf 57727649128487)) (node (lf 1053955576127045770) (lf 945860934235734024) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16913301676) (lf 990900782491205702) (lf 16913301676) (lf 16913301676))) (node (node (lf 1187857) (lf 3342691) (lf 111055640854564) (lf 1187857)) (node (lf 91277957943850287122169870) (lf 819749693805723692) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 121510330785989) (lf 122605479002132) (lf 121510330785989) (lf 121510330785989)) (node (lf 8121147479) (lf 945830694041714696) (lf 8121147479) (lf 8121147479))) (node (node (lf 13745439023113) (lf 13087752250) (lf 1044946171204288550) (lf 13745439023113)) (node (lf 135802102669491) (lf 589876) (lf 135802102669491) (lf 135802102669491)) (node (lf 6510321749) (lf 107764957872166) (lf 6510321749) (lf 6510321749)) (node (lf 139105067245789) (lf 666609713080860684) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 8117414157133615890572) (lf 92362466721816) (lf 7231970451485188653106) (lf 8117414157133615890572)) (node (lf 1135011022429847708) (lf 14362214486) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 1925283) (lf 891817741525762098) (lf 1925283) (lf 1925283)) (node (lf 3293453) (lf 7305757406889440149516) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 1335435) (lf 3440925) (lf 8560235083095773691916) (lf 1335435)) (node (lf 1564823) (lf 12214255640) (lf 7453367412465659838520) (lf 1564823)) (node (lf 4899512325) (lf 1135030259721961544) (lf 4899512325) (lf 4899512325)) (node (lf 7449927719) (lf 945860937456959544) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476885643) (lf 3195211) (lf 7305793440084505690132) (lf 11476885643)) (node (lf 127555698237576) (lf 1008898681950601256) (lf 127555698237576) (lf 127555698237576)) (node (lf 8781650092016033906830) (lf 105012756086796) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200673840) (lf 1098993770618060882) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 5570207763) (lf 3424633) (lf 891816085010481188) (lf 5570207763)) (node (lf 1466419) (lf 123156845821996) (lf 1466419) (lf 1466419)) (node (lf 14430134423) (lf 990896931314827284) (lf 14430134423) (lf 14430134423)) (node (lf 13872528070710259515448) (lf 846751500763267080) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698127515) (lf 79168327057424) (lf 8117450191423830261802) (lf 14698127515)) (node (lf 12416630952) (lf 1135030259721961524) (lf 12416630952) (lf 12416630952)) (node (lf 1135030266232520916) (lf 860288695306485802) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 909407) (lf 945832893064970252) (lf 909407) (lf 909407)))) (node (node (node (lf 9463472261) (lf 3227943) (lf 1044916484390027284) (lf 9463472261)) (node (lf 303139) (lf 756690502795198492) (lf 7453367414664683094076) (lf 303139)) (node (lf 98531217821735768159698950) (lf 14965792806) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 108807751456828358694338600) (lf 945859282216828988) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 86321394720907) (lf 3293523) (lf 8560280123490093989908) (lf 86321394720907)) (node (lf 102816082649227) (lf 138549740404776) (lf 102816082649227) (lf 102816082649227)) (node (lf 133605092925651) (lf 1004411577950584844) (lf 133605092925651) (lf 133605092925651)) (node (lf 9224480056519836713138) (lf 7231754255613330292744) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 29139004497941) (lf 3408255) (lf 1044946171204288548) (lf 29139004497941)) (node (lf 8929061901273685835922) (lf 1116987273641852972) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1794139) (lf 101161445556260) (lf 1794139) (lf 1794139)) (node (lf 17249018089) (lf 7748461248061741924360) (lf 17249018089) (lf 17249018089))) (node (node (lf 51131384569877) (lf 94567664025616) (lf 1098979471933243440) (lf 51131384569877)) (node (lf 138001394393243) (lf 117660227125306) (lf 138001394393243) (lf 138001394393243)) (node (lf 1585320401457348640) (lf 1098983323848310826) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 1827007) (lf 8117333081340843999244) (lf 1827007) (lf 1827007)))) (node (node (node (lf 13355901063) (lf 3195187) (lf 801722100888240148) (lf 13355901063)) (node (lf 56628540203047) (lf 981870486713958428) (lf 8117459212916736180292) (lf 56628540203047)) (node (lf 1663051) (lf 122604673613832) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 990899682979577924) (lf 16040943819) (lf 16040943819))) (node (node (lf 3154239499) (lf 3342685) (lf 846770192460890148) (lf 3154239499)) (node (lf 33538124849165) (lf 981877085260431400) (lf 33538124849165) (lf 33538124849165)) (node (lf 46734814781461) (lf 1099000914021089292) (lf 46734814781461) (lf 46734814781461)) (node (lf 139104933028053) (lf 8117233999950018412552) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1237015) (lf 13087637548) (lf 1044936275599491110) (lf 1237015)) (node (lf 64325255864341) (lf 136351119769646) (lf 64325255864341) (lf 64325255864341)) (node (lf 9224371956933029609626) (lf 127556167467044) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16846250171) (lf 7453376393276635529224) (lf 16846250171) (lf 16846250171))) (node (node (lf 121506840682645) (lf 136349106503696) (lf 945866977925742640) (lf 121506840682645)) (node (lf 33538661785629) (lf 119860592590926) (lf 33538661785629) (lf 33538661785629)) (node (lf 106994141370981130044981282) (lf 115455096930352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 7453286323483111211020) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79174032212100) (lf 3547567) (lf 9002812830075578630164) (lf 79174032212100)) (node (lf 31339370061861) (lf 8265123215508996046876) (lf 9003056051943247773766) (lf 31339370061861)) (node (lf 5033730061) (lf 1044940126038065160) (lf 5033730061) (lf 5033730061)) (node (lf 7584211023) (lf 1098987168514957382) (lf 7584211023) (lf 7584211023))) (node (node (lf 10035172900632860393480) (lf 3342697) (lf 828760191729549348) (lf 10035172900632860393480)) (node (lf 130854635823274) (lf 954857684640104492) (lf 130854635823274) (lf 130854635823274)) (node (lf 14832804037) (lf 860288693830090772) (lf 14832804037) (lf 14832804037)) (node (lf 16712130791) (lf 765686706262556680) (lf 16712130791) (lf 16712130791))) (node (node (lf 84626873552489231146975240) (lf 13826023502) (lf 1044956066809085990) (lf 84626873552489231146975240)) (node (lf 9076653869361651925142) (lf 14630469684) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 122608834625574) (lf 6510321693) (lf 6510321693)) (node (lf 141304224719069) (lf 6936642381429482881036) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778273) (lf 92363808899096) (lf 7453367409167124955186) (lf 778273)) (node (lf 516151) (lf 136354072559706) (lf 516151) (lf 516151)) (node (lf 1876069) (lf 1004418177570586674) (lf 1876069) (lf 1876069)) (node (lf 3457297) (lf 8560136003903971360780) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3277077) (lf 8117450174931155845132) (lf 77978150488493595035746308)) (node (lf 86441664369572614215221262) (lf 94562832187416) (lf 9002920932959310135346) (lf 86441664369572614215221262)) (node (lf 565315) (lf 16912449648) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 1044932977064927282) (lf 7852564517) (lf 7852564517))) (node (node (lf 2885787659) (lf 3342661) (lf 7748461254658811691028) (lf 2885787659)) (node (lf 57727112224777) (lf 774711502401011752) (lf 9003056054142271029322) (lf 57727112224777)) (node (lf 182525104783372) (lf 1099000913752653832) (lf 182525104783372) (lf 182525104783372)) (node (lf 16040943791) (lf 1004423676739420234) (lf 16040943791) (lf 16040943791))) (node (node (lf 79724190736521) (lf 3457393) (lf 990889780730806308) (lf 79724190736521)) (node (lf 26941189365777) (lf 1135001672419278892) (lf 26941189365777) (lf 26941189365777)) (node (lf 16443416725) (lf 1004410478975811604) (lf 16443416725) (lf 16443416725)) (node (lf 16577781975) (lf 1044909887320277000) (lf 16577781975) (lf 16577781975))) (node (node (lf 10330428900450345582600) (lf 917539) (lf 1044928579018031146) (lf 10330428900450345582600)) (node (lf 31339772813337) (lf 116553870278708) (lf 31339772813337) (lf 31339772813337)) (node (lf 8389369885) (lf 120952655151142) (lf 8389369885) (lf 8389369885)) (node (lf 139104664395965) (lf 8559955859918876213260) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 1089541) (lf 3440927) (lf 81366410887188) (lf 1089541)) (node (lf 1318945) (lf 14227767320) (lf 8117459206319666413624) (lf 1318945)) (node (lf 1026937276495052932) (lf 8265105231896812109908) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 1044940129259290680) (lf 16040911047) (lf 16040911047))) (node (node (lf 1140957195) (lf 3457357) (lf 9002893894868871446548) (lf 1140957195)) (node (lf 32438747488267) (lf 7896026211044618059816) (lf 32438747488267) (lf 32438747488267)) (node (lf 15034073232) (lf 1004400582834143244) (lf 15034073232) (lf 15034073232)) (node (lf 7852679219) (lf 1098999268176199772) (lf 7852679219) (lf 7852679219))) (node (node (lf 10403094675) (lf 3187075) (lf 891820483057057828) (lf 10403094675)) (node (lf 92487031319406406334308386) (lf 1008900880974020652) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 9076798001593970114710) (lf 1044957719029415956) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712130805) (lf 1044909887320358920) (lf 16712130805) (lf 16712130805))) (node (node (lf 14698373275) (lf 702640710196887568) (lf 828760191729549360) (lf 14698373275)) (node (lf 16644513960) (lf 116560447045686) (lf 16644513960) (lf 16644513960)) (node (lf 1826911) (lf 891817740988891178) (lf 1826911) (lf 1826911)) (node (lf 2105567) (lf 909804095509151756) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 909808493555662868) (lf 13221666949)) (node (lf 1466531) (lf 8043537106642709839900) (lf 8117459208518689669180) (lf 1466531)) (node (lf 963883583311200390) (lf 860264503768612872) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 128108541542568) (lf 1044940129527726140) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 95118293082253) (lf 3408215) (lf 101158828163108) (lf 95118293082253)) (node (lf 8633913991695749628042) (lf 92366493515816) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 133605361344659) (lf 945832893937762316) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329169461) (lf 9002641686692668473352) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83418980840614172431630340) (lf 13087408144) (lf 1044956066809085988) (lf 83418980840614172431630340)) (node (lf 33538661834789) (lf 954858784151732270) (lf 33538661834789) (lf 33538661834789)) (node (lf 104576584825608357357961242) (lf 122608700391460) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 7305757404690416893960) (lf 2056315) (lf 2056315))) (node (node (lf 85837127663781805736280076) (lf 9664102416) (lf 1044938474622779440) (lf 85837127663781805736280076)) (node (lf 7010609527555859234970) (lf 8043735281518988918842) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 17248821469) (lf 105015977410608) (lf 17248821469) (lf 17248821469)) (node (lf 8658067553) (lf 846753699786522636) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 40133852209157) (lf 3359031) (lf 909808493555744788) (lf 40133852209157)) (node (lf 1384489) (lf 10469572636) (lf 9002920942854914785348) (lf 1384489)) (node (lf 58829979639883) (lf 860288693024784392) (lf 58829979639883) (lf 58829979639883)) (node (lf 16980467885) (lf 1044957722250641476) (lf 16980467885) (lf 16980467885))) (node (node (lf 13892722831) (lf 3473761) (lf 1044928579017981988) (lf 13892722831)) (node (lf 12684992653) (lf 9298275998224501112872) (lf 12684992653) (lf 12684992653)) (node (lf 64327135043605) (lf 81370236108820) (lf 64327135043605) (lf 64327135043605)) (node (lf 1135043461982863572) (lf 74770012209160) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 5838921751) (lf 113260637044788) (lf 909834881834975270) (lf 5838921751)) (node (lf 93091568025198314593222676) (lf 12214255668) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 68725987057755) (lf 14965669926) (lf 68725987057755) (lf 68725987057755)) (node (lf 14020102025499227619420) (lf 9002920909869565952008) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 121508719730837) (lf 8265105194513416765456) (lf 1044950569250865200) (lf 121508719730837)) (node (lf 103916399599773) (lf 119860995244116) (lf 103916399599773) (lf 103916399599773)) (node (lf 1876131) (lf 127550328922160) (lf 1876131) (lf 1876131)) (node (lf 3350935) (lf 7305739392490930634764) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 8560181039900245147660) (lf 1335429)) (node (lf 1564833) (lf 102258474123288) (lf 9003056040948131495986) (lf 1564833)) (node (lf 1614019) (lf 963886874261880904) (lf 1614019) (lf 1614019)) (node (lf 15638241477) (lf 882810542673657912) (lf 15638241477) (lf 15638241477))) (node (node (lf 5033517067) (lf 3293511) (lf 7231970434992514236436) (lf 5033517067)) (node (lf 57728185999369) (lf 783718698971414568) (lf 9003056064037875679324) (lf 57728185999369)) (node (lf 100949364644899552838074382) (lf 105012755988492) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1076488969238724782) (lf 1098989372571549770) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 9731940489) (lf 3178869) (lf 882806686598234148) (lf 9731940489)) (node (lf 62125695688721) (lf 8264961094718503436332) (lf 62125695688721) (lf 62125695688721)) (node (lf 134704470204565) (lf 909832138022010900) (lf 134704470204565) (lf 134704470204565)) (node (lf 2039929) (lf 7231889363602151653384) (lf 2039929) (lf 2039929))) (node (node (lf 3959660571) (lf 16644333688) (lf 7231952432688632627242) (lf 3959660571)) (node (lf 66524279136281) (lf 981897974504865844) (lf 66524279136281) (lf 66524279136281)) (node (lf 139103053766869) (lf 127558314950694) (lf 139103053766869) (lf 139103053766869)) (node (lf 1056887) (lf 76969035464716) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630585349) (lf 3195173) (lf 828743699055018004) (lf 4630585349)) (node (lf 2214797329) (lf 917528) (lf 9002920936257845018680) (lf 2214797329)) (node (lf 43435608825863) (lf 9298167936022699835476) (lf 43435608825863) (lf 43435608825863)) (node (lf 62129454243913) (lf 882808887433527356) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 24740152582149) (lf 3440975) (lf 7748542319452104507412) (lf 24740152582149)) (node (lf 90068884478223274941366282) (lf 113260972589096) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 50033618231379) (lf 846753702135431180) (lf 50033618231379) (lf 50033618231379)) (node (lf 16443662547) (lf 1099005867393450088) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161207443) (lf 3416479) (lf 1044942872669356068) (lf 14161207443)) (node (lf 133603213631667) (lf 7896134299634698403884) (lf 133603213631667) (lf 133603213631667)) (node (lf 16711950549) (lf 14965588004) (lf 16711950549) (lf 16711950549)) (node (lf 16712130745) (lf 7305712368694143107080) (lf 16712130745) (lf 16712130745))) (node (node (lf 33537051025429) (lf 9150287701274697891856) (lf 846777889042399280) (lf 33537051025429)) (node (lf 94905178124558541550665754) (lf 136351656640566) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778319) (lf 1004413778987139114) (lf 778319) (lf 778319)) (node (lf 2056415) (lf 765688905688498188) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764803079) (lf 3359023) (lf 765693303735009300) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 774704902646890524) (lf 8560199080687033729084) (lf 88255274414891845003001860)) (node (lf 57729259987013) (lf 860268901815189512) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 891820491177246788) (lf 1925227) (lf 1925227))) (node (node (lf 774698310208405636) (lf 3539287) (lf 115454224154660) (lf 774698310208405636)) (node (lf 26941055131661) (lf 9298086847040151207976) (lf 26941055131661) (lf 26941055131661)) (node (lf 8929206032956583854226) (lf 990868890211549196) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 112434528969722038816768052) (lf 666607514862911496) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 117108525670533) (lf 13087506460) (lf 101158828245030) (lf 117108525670533)) (node (lf 64324987412517) (lf 7822257252446690033710) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733373595) (lf 111057050353700) (lf 121510733373595) (lf 121510733373595)) (node (lf 16980599027) (lf 8560136001704948105224) (lf 16980599027) (lf 16980599027))) (node (node (lf 103914386186389) (lf 9150404794865009737744) (lf 945863679390810160) (lf 103914386186389)) (node (lf 9224227823600260169882) (lf 14630469704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17248821409) (lf 122608700391472) (lf 17248821409) (lf 17248821409)) (node (lf 17249050873) (lf 945832893065068556) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 40134926082057) (lf 3277113) (lf 1098959680723877908) (lf 40134926082057)) (node (lf 57727112241189) (lf 123155772080156) (lf 8560280149878373056580) (lf 57727112241189)) (node (lf 120410416439435) (lf 882780300131205128) (lf 120410416439435) (lf 120410416439435)) (node (lf 15705342124) (lf 909835982755938374) (lf 15705342124) (lf 15705342124))) (node (node (lf 13892706439) (lf 3162467) (lf 103358119936036) (lf 13892706439)) (node (lf 26941189316623) (lf 783720897994670124) (lf 26941189316623) (lf 26941189316623)) (node (lf 14295916741) (lf 1004396185324437524) (lf 14295916741) (lf 14295916741)) (node (lf 2023543) (lf 882780298319003656) (lf 2023543) (lf 2023543))) (node (node (lf 14429642887) (lf 12215148598) (lf 1098986069003108390) (lf 14429642887)) (node (lf 93696104730989123407855638) (lf 12482723892) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8389369947) (lf 122607894986790) (lf 8389369947) (lf 8389369947)) (node (lf 14020088513050675216444) (lf 8560280116893024223240) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 8117414157133615939732) (lf 85765396856856) (lf 1099005860212703280) (lf 8117414157133615939732)) (node (lf 103916332482716) (lf 138552693194836) (lf 103916332482716) (lf 103916332482716)) (node (lf 1892515) (lf 860290894866645042) (lf 1892515) (lf 1892515)) (node (lf 3293449) (lf 8560117989505461846028) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1335431) (lf 3522841) (lf 8560199054298754662412) (lf 1335431)) (node (lf 1564827) (lf 123151745187864) (lf 8560136028093227171896) (lf 1564827)) (node (lf 1613893) (lf 1117009263874179144) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 909832140437930040) (lf 1892455) (lf 1892455))) (node (node (lf 13624254603) (lf 3457353) (lf 8117414150532183326740) (lf 13624254603)) (node (lf 15570641032) (lf 11274715176) (lf 15570641032) (lf 15570641032)) (node (lf 16040714439) (lf 122604942049292) (lf 16040714439) (lf 16040714439)) (node (lf 1657386792662138928) (lf 1044950575089516626) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 1204243) (lf 3252619) (lf 1044936275599491108) (lf 1204243)) (node (lf 62125695639569) (lf 113261241024556) (lf 62125695639569) (lf 62125695639569)) (node (lf 12618104422856248573974) (lf 945837291984273428) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 66528306077753) (lf 9002776794681489833992) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537361555) (lf 1008922871206674467) (lf 8560136020396645777450) (lf 10537361555)) (node (lf 66524279021593) (lf 1135023662652096564) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709890928797) (lf 105014769352746) (lf 123709890928797) (lf 123709890928797)) (node (lf 1007727) (lf 882782497342259212) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 909808493555646484) (lf 2483200005)) (node (lf 15100813469) (lf 1008922871206674456) (lf 9003002001051137835064) (lf 15100813469)) (node (lf 98530627489893313900199942) (lf 9150593986731289870426) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500509225) (lf 909830485197799484) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1946263557) (lf 3195219) (lf 8117513229723985657876) (lf 1946263557)) (node (lf 129204361732267) (lf 123156577386536) (lf 129204361732267) (lf 129204361732267)) (node (lf 102158438020455122562727954) (lf 1004410478438940684) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16846315731) (lf 630578717843881992) (lf 16846315731) (lf 16846315731))) (node (node (lf 1220629) (lf 3539325) (lf 1098987168514752548) (lf 1220629)) (node (lf 1089973376620322978) (lf 8265105209906579554348) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 16644751572) (lf 6375735332) (lf 16644751572) (lf 16644751572)) (node (lf 16712114409) (lf 6936804508817045258248) (lf 16712114409) (lf 16712114409))) (node (node (lf 33537319477261) (lf 7822176171160722800656) (lf 945857082320945200) (lf 33537319477261)) (node (lf 138001394393267) (lf 1116992771199991862) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 990885382885965866) (lf 1827023) (lf 1827023)) (node (lf 2023615) (lf 7305676342096147333132) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10134560903) (lf 3244337) (lf 7453250299084138692628) (lf 10134560903)) (node (lf 56628540153895) (lf 10469408796) (lf 9003002003250161090620) (lf 56628540153895)) (node (lf 1477220814650114056) (lf 74773166325768) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2056427) (lf 1004413780731969604) (lf 2056427) (lf 2056427))) (node (node (lf 1171471) (lf 3490139) (lf 93461709930532) (lf 1171471)) (node (lf 33538393350181) (lf 9150539916047970631720) (lf 33538393350181) (lf 33538393350181)) (node (lf 64327672045651) (lf 1044957718492545036) (lf 64327672045651) (lf 64327672045651)) (node (lf 136905641320661) (lf 7231790284410349322248) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 116558232961156) (lf 11274838056) (lf 127550328537126) (lf 116558232961156)) (node (lf 64325524332597) (lf 119858445107246) (lf 64325524332597) (lf 64325524332597)) (node (lf 9224371956933029675210) (lf 120959097602084) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16846315739) (lf 8117450172732132589576) (lf 16846315739) (lf 16846315739))) (node (node (lf 121508719730843) (lf 117657408552976) (lf 990900775847247920) (lf 121508719730843)) (node (lf 68723570860085) (lf 16912449608) (lf 68723570860085) (lf 68723570860085)) (node (lf 876647) (lf 111057050353712) (lf 876647) (lf 876647)) (node (lf 3162371) (lf 6789203536828359393292) (lf 3162371) (lf 3162371)))) (node (node (node (lf 92918464454791) (lf 3522875) (lf 7305712375291212873748) (lf 92918464454791)) (node (lf 31338833174537) (lf 8043735265026314502172) (lf 8117513257211776352326) (lf 31338833174537)) (node (lf 1053962173196812426) (lf 945830694914506760) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 1957999) (lf 990900776048754758) (lf 1957999) (lf 1957999))) (node (node (lf 26939175854093) (lf 3178857) (lf 120952453464100) (lf 26939175854093)) (node (lf 91277957943850287122137102) (lf 837764092583641132) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 134705007206611) (lf 860285395295158292) (lf 134705007206611) (lf 134705007206611)) (node (lf 8121147447) (lf 990866690986508296) (lf 8121147447) (lf 8121147447))) (node (node (lf 31338296188949) (lf 589859) (lf 1098989367538040870) (lf 31338296188949)) (node (lf 135802102669463) (lf 13825065012) (lf 135802102669463) (lf 135802102669463)) (node (lf 68725987057749) (lf 107758515421222) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980599005) (lf 6272559594774731063308) (lf 16980599005) (lf 16980599005))) (node (node (lf 270363) (lf 819747494782369816) (lf 7453331380370105925682) (lf 270363)) (node (lf 138551150084252) (lf 136353804124246) (lf 138551150084252) (lf 138551150084252)) (node (lf 1990851) (lf 909832140035276850) (lf 1990851) (lf 1990851)) (node (lf 3375377) (lf 7453331359479384997900) (lf 3375377) (lf 3375377))))) (node (node (node (node (lf 1597579) (lf 3473693) (lf 9002956940865608237068) (lf 1597579)) (node (lf 1826967) (lf 100063074762776) (lf 7748515317645549535288) (lf 1826967)) (node (lf 97926681115941660810297348) (lf 8043735292514105196622) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 1004418177973239864) (lf 6912794663) (lf 6912794663))) (node (node (lf 13624369291) (lf 3244363) (lf 7453367392674450538516) (lf 13624369291)) (node (lf 1400875) (lf 92366493351976) (lf 1400875) (lf 1400875)) (node (lf 15101190289) (lf 76972189679628) (lf 15101190289) (lf 15101190289)) (node (lf 1990771) (lf 1098993765584724050) (lf 1990771) (lf 1990771))) (node (node (lf 5570224147) (lf 3449251) (lf 909830483788398628) (lf 5570224147)) (node (lf 32439284441139) (lf 11543642156) (lf 32439284441139) (lf 32439284441139)) (node (lf 16577650887) (lf 990873288258060308) (lf 16577650887) (lf 16577650887)) (node (lf 13872496543863466164280) (lf 882780298319101960) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 12550627475) (lf 9663873040) (lf 8560172049193664806954) (lf 12550627475)) (node (lf 136351858475176) (lf 102266795671606) (lf 136351858475176) (lf 136351858475176)) (node (lf 1008927827197329564) (lf 860290894329774122) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 115457138689183988937637950) (lf 990868890009763852) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10000343173) (lf 3309863) (lf 1098959680723779604) (lf 10000343173)) (node (lf 319523) (lf 92369446043676) (lf 7748515319844572790844) (lf 319523)) (node (lf 127008023109831) (lf 12818571312) (lf 127008023109831) (lf 127008023109831)) (node (lf 136904835915945) (lf 1004418178241675324) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 95117487743115) (lf 3342675) (lf 9003001981259928535060) (lf 95117487743115)) (node (lf 6862972516324592599178) (lf 927833887450136616) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 118211795902611) (lf 909832137485139980) (lf 118211795902611) (lf 118211795902611)) (node (lf 2007157) (lf 7305541231908302716936) (lf 2007157) (lf 2007157))) (node (node (lf 46731190542357) (lf 3441023) (lf 1098989367538040868) (lf 46731190542357)) (node (lf 33538930286643) (lf 819750793317351470) (lf 33538930286643) (lf 33538930286643)) (node (lf 51133398278219) (lf 105015977410596) (lf 51133398278219) (lf 51133398278219)) (node (lf 141303956185273) (lf 8117396129536604045320) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 51131384569869) (lf 774698305577123856) (lf 882808885621522480) (lf 51131384569869)) (node (lf 102816351084699) (lf 123157785346106) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 1098971775352168490) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9445859000902036996286) (lf 8560054939110678544396) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 891795199122014343) (lf 3227955) (lf 828743699055116308) (lf 891795199122014343)) (node (lf 88858040197222780681601030) (lf 1008892084880834588) (lf 8560181070686570725444) (lf 88858040197222780681601030)) (node (lf 6107553867) (lf 860280996443275272) (lf 6107553867) (lf 6107553867)) (node (lf 16040943787) (lf 990899676537126980) (lf 16040943787) (lf 16040943787))) (node (node (lf 5301985295) (lf 3318163) (lf 882798990016725028) (lf 5301985295)) (node (lf 11068316686594672508940) (lf 9150566937645734903848) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 64327135158293) (lf 105013292859412) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641205973) (lf 8559955857719852957704) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 1677910035) (lf 11678277678) (lf 882808885621522470) (lf 1677910035)) (node (lf 33538661720085) (lf 138550143057966) (lf 33538661720085) (lf 33538661720085)) (node (lf 9224371956382669815962) (lf 127550328922148) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16846119099) (lf 8117459179931387346952) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682637) (lf 138548129792016) (lf 990902974870536240) (lf 121506840682637)) (node (lf 68723570810925) (lf 13825343566) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892581) (lf 120959097602096) (lf 1892581) (lf 1892581)) (node (lf 3260675) (lf 7748434228663000907788) (lf 3260675) (lf 3260675)))) (node (node (node (lf 92368171745412) (lf 3178821) (lf 6936804515414115024916) (lf 92368171745412)) (node (lf 26940786647049) (lf 774711498374479912) (lf 8117513259410799607882) (lf 26940786647049)) (node (lf 6241738765) (lf 1044909887320743944) (lf 6241738765) (lf 6241738765)) (node (lf 7584210991) (lf 945866985240674378) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035244958226898321416) (lf 3285391) (lf 846774590507466788) (lf 10035244958226898321416)) (node (lf 1071961176664260750) (lf 963864884029063212) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16443482325) (lf 860290892853379092) (lf 16443482325) (lf 16443482325)) (node (lf 16712130775) (lf 74770012225544) (lf 16712130775) (lf 16712130775))) (node (node (lf 10330320810210796666888) (lf 14228676692) (lf 801734195516145706) (lf 10330320810210796666888)) (node (lf 1107989974287310998) (lf 15033172020) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 68725987057693) (lf 122609103093798) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050845) (lf 7231790286609372577804) (lf 17249050845) (lf 17249050845))) (node (node (lf 221207) (lf 954855485616750616) (lf 8117450195821876772914) (lf 221207)) (node (lf 516143) (lf 15033303136) (lf 516143) (lf 516143)) (node (lf 7852597349) (lf 990896933328093234) (lf 7852597349) (lf 7852597349)) (node (lf 3490065) (lf 9002857861673805905932) (lf 3490065) (lf 3490065)))))))
set_option maxRecDepth 524288 in
private def p39172 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x91c19e4337848e0cda19dc24706750b1e12282c6889b1044226444988221122222c4110889111e208844688eb104c23a4477882611da267c415099d157e2d9855e8ab716cc2ad45598b6615622aec5b30ab94aa620992a8a6ef10549bb5361848a4d8298ac24726294bc620192f0a7630114962450f808e143a9d7c181275b2394408c91f10214eae0958158a75300e420f53a78bd61b92466c8eb119921a648f8868a74b066c0f553a38d9e45be20f888512254126824916ea7431404041539f9012244a9cec1a502a94e6e07680e900494e669949386883f101c20f5397a0d647140dc8fd0a72b0c4418989daa7271d4c2c9878aa2d3288c5d1838b1559133620a84cca0934e4c82484e722d14e4e26f84db208949a626f9268a7230384112538f8c1619229c6c22d11da0714411c87d1045151e0ca874d095e151a9c5c75507914db69b6912b2066136489645c38b52170a213c041084d4e26472891d923e24729c3c5a9045a15e42df438d871a27ec1c78aa2871b0e5c1c68a1ca70b031c0f95383a7064e140de81bf1d614e1676e81b91d854e0e76a8ebb03763d329c0d0bf24e21374945537f880e00e40a39345083d133635d84cca6fb4df4518504ba09629ca8bdc199018207aa8b7d04d22f613748b75373a3aa41bc26e91e8899b04d42665161882619942fd504ba6e62c827d5d04b1f5606e48b043cb88020f2a425c87b10954df655d838b175d4dee09584cea6f316d42d88534a6ef16cc2da84c88653090c1945375861e2d729b9c3d917854dc620a812b09994dbe3aa83caa6db4db481c84d520754db627184dd22814dae20a84cc8fdf237c3f75369807e01fa9b3c4110c4a112217bc0d905ed0f3620083cca6cb10043aa83cca6c7066c0f853618cca0284162535f8f861b0c3b54301880a0c029aec6010c794d6e120808705554d6617e93578d161a1c2fd53558482021c158535388aa180420f52afa55e4d4c5b3838f17054d4e9578a10a6a31f143b5534f8482023c158488591be22129a6c11d006e0d9426f92e725c2051a404c8df101122ee303823d117622d447f89271066243c12783970d9d4d2e39d83a6a69318443c286e4a68f1e1c27f86e6a68b221c405c87b10154d0e7b48f7109b63d5a9a0c14303894cfe33f87e885eb19fc1ff830f01b20bd2481c92d125e240a2e0c5a90f9a170299ec0d50f9e1efa99dc72d0e7e1efa181c303013603c423a5339811e0aba42dc92710b54cde18689c2a66b17ec36a866aa66704d4268436f87fa0dba998c7ed11014cbe01292b506620df2996c5b50cea00940cb8224909f24ec427532b8b5217040e1932991c6206e497881a81ab1d443a785fa81a3034400580d4a64f025c23a532583221522991c09708ed13063ab84c10ab54c86305931f8cb219ba474c8eb11d14c7602192ab00494c6e3a68195075d4c662d984010ebe1efa212c04708494c5e36e878aa62b1aec09a833883eb1aac2fd86fd0dd107ce0f9820903e94c4e1a884e702360522988c603049d4c3e04e85ef0bda17a4163819f00494c36136930ba53a4c260399307905e1fb649487eca60b043c0665303918a24ec4065301850e4a7297fc7d910fd4bf63c48670a5f70a04165929ca5f317942ef8448a5ef06ac0a452f5847a0d8416882508197032c0e681d904494bce1dc8224a5e31c2c0b8837c849b00d412082d30c120932977c01300164bb6087807ca5d71ae43af833aa5d3137c08e8148a5cf181c1b28250a5cb1034352811d096d4b8e0a492e19066201e47f8806a5bf1c9439887bea5bb059437a81850e424b6e40a88eb12454b662838082a5af083410583010f660dfa96ac3fd02c61bdc1b8872102b7219c49d891882ab1d4c2ad408382b600340aa40818106002404052d38c864b46395873d0f7d4b3620992cca59f4aac0a852cd8cca028423a52cb8eba0f22955c127024a089217fc40505fd226e2db868d0939210612392aa8fcf1f9c420483f907e223e46f888e9113249c44d47d98fb22222964c889124e23da453c909114d143e207850e9087249c421489d911622723f0c7e1117523e630c84388fbb1f7447c48618fc22182445c7dd111521762078505084520ee41d892910b94b1e494883a8a1f185428752c5881e183c212450f8a1e109a17dc40505f54b0e41d892910894b0628292bf881e109a41cc92710714af62078424908f245c42352bb8c3618f295cc12b09e6056295bc8e70ffb24243fe467582d605bc01246718cea178433852b582da05a401252b38ea606742ad47e991ce1fa44838698a56304a419c46ed80ee01e401246e78dda178c37352afa55e0e541c48a1ca55f2ebc1c38a30a55b0f4c5dd52ab82521ac419c522d8416084c0f8521da43a488423e922ca43b11fc240921ca55306640ce8476a54f1e9c3d2841108261272952c20d042a07c2951d23706c24452950c4e109aa48ca94ec23d04994a5694c929d25294a7e7ec8f95069e3ffa94ed29d224a0d048fd5299a5320d5c19f835322154a5e94b835706a643ea94ec34506b643fa94dc98d128e0c3c4b051a9a1de0d3c8d45295a52a4a6694c834b06c243f294cd119068e47ca94bd0ed06c246f294ad10d23e20d3c90c4429808a10a2949c04302b14a469489293005200b47ba5293a5223b240198eb0a52300ac01880371d65) (ReplayFast.packedGroup 6 0x134428853538f8e4d4a428d39b06010ec6078830085eb0a8417a88510761517e37c836ea80f00540a84873a80e22ba428c87310a1208e0c7874b1046071aa2ec8111049516e026861b1051515e17e82fb0f66515aa2cc30128af086c1bf53ed84a60e148a753bd81e24ef209dc13b27d951569558156a84b1004a125453807e4cac0125451a69a4ee2a18c04108454e1e116813f28624e1aa27c19d0b1a07c2a26c12902ad512e2f085f10dd1511615c9444a893234c4715447a7ee107aa22c32d0049510e0cb81990dd951062e28f24a87f0acc9b2543d81864cb2a06c18f281950ee0cb8199004950361ed940ca873058c0c248018c6a01b434b8801020950de46988aca86b066c9b254338b8650c69d68186a85f04ac2798156a85b3f447e4847b1f9950ae38187bea853117ca13c683091550963ac83cb0d6b1ad43df54238c7a50863ee882ea827066ca0951df80b201f28e6d1df090211fc8e651dfa3a211f48ef475d8eba0f3299fc7cd267e170aa0fc7d7105a0942a0ec8e52837225422c541985ca0342a0bc7c7277150560aa931526dd504e15993e128231eb41e6540f831e50363a583b0a817196c1605409912e239a479c8f3280f232428b540580d6040aa01c76d126a23a42dd5401846601ac9ffc5c3275a06129fec04508454fee17d83010d0e0b129fcc8110ff54fde41b8886909f213c3fb53f58e9a117c2a453f3a56a0dfa9f8c0df09194fbe3af855ea7db062c0e253eb818a02fc01253e9885a4f9e37c81670a2d4f9602180cca7c703949f0c2b305fd4f163e2858703221d2422f876d278a15229efc8d1103124de0d3855c90471db44118936a7bb06543a683b0a7b71f1c2bd9352a7b3184c21053d782ca06129eac19d0ab94f4e33e848aa78b226449a48d9a78a1a623c8c1a70ebe157234ec81711b11a5e34e87910d2d4f4611693b8a79f039417f53cd837641b29e5c09701a54f263a9855ca78f19f4216848ca78b4f042e153c3885a11629e0c8e912154efe4008102a77b1a3417f53bb8c1e10829bec7e111054d664888938a6a74ee43b6934d9222238a99cc27b21f14cde488876ca66b00349b5532f909620aa995c05500ae0892414c7e3105123d610388f4a64b040434c88019002243298bc0db02054c4e3e3857f27714c4626d906291db03a417d487790ee23b2986c871075d4bee09a86bb06754bd6004801502b14b9e49888110309032e02180caa5af100c99752d58c224cd24a1c40526b122ee1ad88ba928308b4995430388260c0a49fc02d261916fe3e585be927b0e3c96a45478b56151a49dc02f26a50bde1ff82f6871b0e349be492f862e4cda496c23d269924a63299338924f16ac992491f841e4b5a47cc40911f1245e01b92e69213181c97a48eb847a4c4246fc0392625235e3e7931690fb180c97d432584860c92124c23d04910ab612082ac8563090415842af84820aba235c40b08d510d620484348877102421d437187fa0dc2132c23f04c9098611f826084c708fc131425f847e097a127c23d049d092e11e824a855709041554251847a0942195c24306550c9e1218326896b103425a4437881210da21cc409087110f6204843c8963103425844b9881a12e2259c40d096515262d58548891716bc245482790fa209a43bc87d10ed21b643e886c902f21f440b480190fa2002103c8eb040d20864758820915323ac45448b391d622ca44cc8eb11ad1ffe47587fe90f723ac44c481591d62052003c87b000d216643d8858906f21ec41b47f190f61fc2431c87b10c51f8e46f87e291b7237c46d47f591be1fd245ec8df1179241e48489069163242445848979212225a426c9091099230e48f88c290cb247c43248c9923e232244ac91f11292446497892c91a724bc46948c1925e2302452c92f114921ce497887291e324ec47847e592761f92468c93b11a1231649d88c4915724ec4554871927621c2433c93b10cd23fe47f891090f323fc43c486f91fe21ba44fc917113d215e48b88568fe7245c3f9485592522152477c92711dd1f5e49387d6916b249c45a479f92861e7a49cc93d0f3d23d64a0879e91e724fc3cf48f192721e7a2eec8f10bb923be47785dc905723d42ee482991e61772103c829040d209e4158206904b209c10347e5904a081a003c7e5000d1f8e3f180068fbf1f7c00347db8fb6001a3ebc7d7000d0ebe1fd83ae87630fec1d845158b5a145228bc5ad0a2d123e2d7848e891b16bc24644b7881a12da9dcc5a90b7d16ee2d485ba8b7b16a42de539d8b664e729c5c4012715109e207842682ab16cc0aa4429881e10a28b0c24522c14dbe200936ea6f710549bd53b7846617029a7c653269d4cce35d9332a647104c99153b580b24be2975c24725d54c6e1fd931aa64f104c9934425881e1092260c5b309814ece02292bca583183c96052cb88024b2a959c59325652176023885c85fb101417e449d8b6e127215fc245057d0b0e12282c28583091416045578b66155a211c40f08451086207842088f3104c23c4473882611ca238c41308e14ac612392b086f7100c1bd437f88060dfa1c0c4030701132620a84c8879f10041e743c988020f221e3c401078d0b1612282c4866b091c19a4339848e0ce2268c41509a1132e20a84ca8897104422545278b6a149a1bcc40306f10df6201837c867b)) (q (ReplayFast.packedGroup 6 0x10042019531067a1ac474e55af8e1e1b3aad6c08701123684ab18e52a66300bc20f933100e556ae174865b058d56a63c4952eab4f1834ad2c7370c85568e39b94feab4313c49b5532f8ca64cbc9a7559f871e2c22acec403255d566e38792aeab3317a43395597ab2e180c3008d42ab2f398c3048d5cab2b17a4335559382461f5aac8c401080604a419e558f821e51baac6c165296e562e96d8180ab130c3c5a955878a2614daac2c659264d560e30887830dc553eea7d8a92ab03100c1ce557f807655bc127557d88060e82abdc7171705538e01b81790506538a372c5f10dc955e6357812b09f64daaabbce21090232a2abac087017555ce004801502ad55c61a78df0aadf20bc3ee9514a88f511c127556d809e05e403a556b8802100c7348d811be155a604a82c6aacf043cab2c5c50955558e20084052ac3199405082c6aabf00b41a788eaaabb003495f555b8fae20b412755598bd211d2aabccb91a1206ec73a54238c06508c47555558c0e0d3c1275307a60e4a72aa9c3af269d546e08d834d2a35554641688350fae2024055814891f320b43ec88f8917b22f441a554f8fc620d2aa6c03706b205e4a8d554b8cb24c8aaa4c07d2a8f004c066450b808e142c211554589224b32aa1c619086955062a59322aa7f1464a9ec059089554ee30a8420aa73171429943f583561d841fa55338c2a54caa9bc4fd08451b2e41988ff0d9514262848420aa6b1abc37155338a1210a2a98c401080604d435d833caa5f196433555258c1e5412a90c60f0851540628094ff8b8a14ea960c047258153d620084052a41364620084052815362e0a38d2da73e1b3a62dcc5b1a5936160f183ee9b031ac419b4d6d8b8a16926b4c01b02ad1fce3f9883098b754046b48c5b068235b41a7952d1b21316ea7f8c5b1aeb100c6b8c7430741339630686e898b753fca808d6929ea099c2018d8b0c0654946ba803b11d620d4419888511fe35c422a8c5b07421c3c39d8d910d4e1b3c27384d309b633946c0803f2a1935c62008403083e2da45b884d3064654b46c884e709c233946c280830742079c3878d7129e21b2aa96c4032a571cec1d055298d5e1e0c37555278f120fcaa92d4f52a47547c14b5521812a0afaa8fc0412a3b184c95e551b828e4b84475443b88a61864027843aaa3318542135517806e051c970824eaa2b113c30c935caa2714649b855118a32543e312844aaa171aa409184b4a9ff35b420192af29fe1cdca85550d8256055aa85c29529e9542630a8503084d53fe2018d6d255e1ea43db8d910e8a542467294ff004e00ec9608d74a9ff35b46c88403255e1ea43db87452a123394a7a95011ad21a9c303870f04ce093c41988ff0d9e134ca8594ff007e35d40ab84db02563602a85c29329e9542620192af29ea1904a808d690d4e181c3878267006e093c41988ff0d9e134c27384211ae95406a7a82670802100c19b931528c61ac46c08ce51b22137c1b280370c0e093c41988ff2a021c3c1d092af1ad9541e12886cf29f323fc41954f59a5a53d420194f916cd541602092bcaa071e141f855018802100c19b869f0d621b3c6c854f988060e74a7c94fb1ad953fe3078426a9fb1abc9bd54fb952e0e2c50854f78f52100c3db839d0e8953d6a7a8d69080653daa7cd4f51ad2100c69694f786820d3c6b68d910e760e7aa7ac40108060cdca3186b119ca36441b28d2ca9e70fec3a588f0a9e32dd41eb8bb8a7ef4fdc94e54ef8bd6112426254ed848a0bf2262c4c50a4d1ad635c86b4a9d700dc12454e98c2a4eca38cc6f50e31539e32d866aa84f037ca1354e58dea059428b54e380ea5386983824ea9bf069c3af855aa69b1f1c9a654dd846201aca1954db81c2038c012418d815606340e354d9831e1d2c1d754d787d24d92a6ac70907010dc637c816706e1534e0b286f50a2921d64348874a9a3161c41154cfa942034a8ecd1d908a2474aa66c57f15b1532e14190f8a993182420f482387b6208aa61d4c3298b531488b94c784fe46eaa62c28d050e43b2a61cf1b1e820a0477554c191ca239c48e89070e421e6c34a531d812a091498e54b5871e52d2a5fc38f02c61bdc1b84ae78c622b9aa5ec1710a4d52ee3a49352a97308c40c254b78dea1c72a5ac163294952ce0cb81eaa96304cc0978224a95f12ec29c54ad808201faa55c49d094105f69d6817ca95307c49b181990589529e005801300fd52963e593ff84624ffaa51c0090026034aa50c40103360892a4fc19b079950e60359438a93b0b4c69a549ba1de3f1c1699182a8bf059ca2f549983b64aaaa4bd4632529525604a94938cb60b0aa1ac3eb286952460cd936ea91f1ac4374548d8b3208dc9b1548b832215b49a042f58e9a0bd2325c64b0bbe1932a44d2b7020150fe0cd943ea90f112c24e40f9831e0fec11580f9038203dc07d9485904a20440be40f9903a206440887e501f205f2a38d47103420cd2a41c6110dc952060268264a8ff0b8c338547d894a0ec634683b0a8f70b8ca3cd3bd094951c698a9471066d51de09e8229038951d640a886aa8e70d3c79454718d72156aa37c03f00f951b60b48378a8d70bec15e92b4a8d30cb49cd54679162239aa32c197029a07b298dc31f263521b60b3886ca8c704a419a534da7721dae9a6876a90db16b41fd86f9063e0dbc436879ea8c3) (q (ReplayFast.packedGroup 6 0x4acc6ab85112a96353429f8bc716c20a8459946a3880217c420282c71a62358c66f8c5b1a7e0d8c3518b9f85da34d2351c40516851a7641c826287f31c5c8254177863a05dc30486072ad505de34e95d702ee2e7c6208d7102ee575c34e8b9f18823224a988cc509ba047461d803b0802100c1b286a518fa093c1fc88351066202447f814702921b3c36882290d4531f662d8c4584d23272620d53118b631046968e971aea31141348de4988b0d9426e811d188a00ec12783f9106a20240a3814902f206acaa48c7c9aeb57847554d2d98b639c43878d2d25da35d413495dca5db1004201835f066a5784006801b1c960b9c0674d75aa624bb46ba803b0802100c12788351012051c0a481ab2b62552419e86b1190605e43a18e2a9a5b00eca9884010806139c1b28d2d049e20d4419880911fe1b3c34f833d022e4bdcad84d2d86ca139c01d8c5b047e09a41358d2d0592576c48b4d2d81a2376c0d586a51a5a4ba2976c4dd0e6e3a72738d5311ce2137427395e11d3939c601d9531080655f49768e7106ca093c41a880929b206ac97492af1c3956de00980cea9b3100420195b1066939c6976803b0802100c6ba94d9049e20d44048149035656c419e85eb0bc639c4aa4c03d2a9156c6006801b01995366200840306b257a2976d2ed18b5310620084031a460cdc6208cfd0e86310e2f185eb0c853106a988d150076316c200840304d6310467f8353049e20cc47f8c431a52136c35283370d9e17ac2f1870f0c85310e62d826b007633fc1a9824f106621e420084030d620cf4006801b19e20b5c39b8cff0c1a03341078217035607bc1f284ff0ec21b8a620d5310802100c6c08d151a52136c6788c5b080a0b9ca7a80d119d607a417682cb0a222bc25cfc1770076575ca988c5b18820e0c1358b9f1a2a578469495b709b61a94127883311fe53625cfcc5b188209ac0bb803b06b2093c41988ff1886579c62d803b01ea09ac1ac824f106a1fbcaef8b9e9aeb045cad84b9f9aea1ac4aec46a3871e1a8c1ed8b9eabcf139c6ba869f29b31b3c387959c9aeb100420183368d471afca98831d0802100c1c78b9f174e063c2888561038e206443883af29b21a8c3684c4398b600ec1358359049e20d441988ff101220b445a9531198a047426e81492bc2336435284b5096e1b3c36885130ae61c3c29c85c5199931060bb95d70d3a310c6204d71abc23362620c0f5007654c42018d752bce3104af584e72bda35c474b55ed86ca093c41688b5023a0fe435285ad096957aeaf084031ae23aaa620c03b18b6389c6208e1d18ce13741fc804d266238ac228860d1c261cdc3128e70abcf35d401d95310802100caf38c411c3a0fe4af4cd811c55579e01d95312bc257946228e971d560fe61b283f9049d35d66918d7519f9579614884030e860e92af1c60b0c85578620084031b01577620084031b0237a2aedcddb187e0fe2621cc5b04d2099c201839d1b8505deaeb869d2a620c7462d8c431cb2340c01b95dd2bb605dc1fc824f0e2b09a46e543f98d4a137c08e840d18b608fc1fc882d106a20cc45a880911fe12d425b92e9028e1b3c36886f502ca1d242b9819104521f0c39092dd1246013444c82070fae022c2a441778d4a137c01b811d18b61004201826b049e20b441a8833116a202447f84b725d2051c36786d10ae605dc1c7871510462e7aaefc04d02f201c2aeec3652ad5576e18e956aabaf100420194628553097415488eeabab0bb418c55d385da2bb2982c24f25db09a41358dc29ce30a4c3244c7589b6387234ec4010806518c34e4c5f8e2e1b3a34ed5d32a621004201869d1a2a322462f84db18e9317e01d840718b6186c137840318be313c0268455127621fc4438881107220dc3ee826511d64d741c4870f074233f263acd811a51317e2008403066a005401e92ec8d3b574c01d840718b6186c1379531047e575c475882d106a20cc404888511fe317c273893b083e113c982869d18ea39c48efc03d021e477a34ec8b5023a1a94974814711de12d425b86cf0da208a40b284630e9215c449387170d3a0612982c8b518b608fc6628c4719720474352805911de12d425b851308c6111c2488cbe98bf10042018c5f1b02336262fc03b18b609bc4758835110a2024aea8c5f0802100c2028095058e17c419b4c5f880e54c420084031b6236f408e84dd0d62052449d833d0356317c006801b2609575601d8c5b04de23aca988401080657546c08e9cabab316c30d84010806047426e95d5066d57660878c82abab1a7c35895d4abaf574c01d8c5b0c3654c42008403080a0d9419a8337022e006c34f85f10d620b1c66c8dbd1d3a1374aea887d1bd157562038c5b047e20b445a88ef096e194c29e954b1d1d574e18e84010806574ca31956b06ca340aae9d5311cb210346598c5b0c3609bc18e823f0802100c202833528c60cdcab581170036340c34f85f1006e137c16388eb1b4220b445a88ef096e194c29e954b1ca5574624884a4ab9f3684ae6c2ed1b9555a620084050cb655a2ae5c44f1ba1572665982d31b41571eae3802f005232caae3cc6d006a311aae2c30716b5570e64c9563197d570630c863aab7f0c3c50555bd98c20b2c62f55bb8d5e4daaadcc60d0a064afaadbc35b06ca33f2adac401080a56aaad8c11d2b6156ce2e281eeab63) (ReplayFast.packedGroup 6 0x9ac127882d1072216c19485d90d3e1aa41328cc50092014c65c8401080a1464225936b0bd2006c163425d84ba138c2738ccd19b21e1c5cf425d82ee328c1538c9902360d34304803b080e316c2008403080a2dac5b98b470646094c127882d106e0972153c11b069a0a9c1facc5b0802100c2028b6b16e62d2c5a342a782360d34304803b09ba138c2738cc5199a336435782a719520db639d9346854f316c1b5826b049e20b441c885b11120ca419285db0bb2098413282a70092014c65c8519088e1324244853d0a9611ac65f425584aa0db467b84e309ce37fca6c8e0a86db09541b683f51046138c27084d51a4634a45858d14904709541b683f5104613742738af11d4e3a847498b0b8c1a1abc39b86e895e3139c26e811b069a0db4304803b080e316c11f81e915e2093c41694d91d563a7458595e5190601343eb808f1d1e152c2e2859e9617316c20184051c560dac59f82ed1bd12bc662d826929b237a2411cc5b1a3a53645d08d29104609a4678482389b63454304803b18b6093c578882d0bae185c30f88891a121464222844b09120054265853d0a96343c047846a87eb316c137861b07ea208c68e8af129b234a2578c6090076101c62d823f0d4e0d3c26d824f1a2a20b4477864f0ca65504687482398b6186c137860900761384694952d19fa0dac1a0824f105a20e45b0826087eb316c13786090076100c1a684e309ce093c4168839075a07a4753952b18b6186c710836b25da09821d6c401178d0db61528ceb09c6139c6da94d91b790956152825519d60a946cd834d16f10aa620088351066202447f814907ea1b42152c2e129e9095612a8c5b1aa633dc7058365080a37041768b4684af33dc70583650c1200ec2038c5b04de093c41a8885083e24ec2278c6523be37d212acd530c1200ec2038c5b17422bc408d825504de546c127882d106a20cc42d8809110a23fc0a4893b035608a412b86a70da21b3c19582a38b0e1f0c411425799065764aa442559aa62bc45d083d104aa354c5d086090076101c15482cb1bd1095608d86090076101c62d823f0802101435381c7122e093c1648b0b04aa095c1298b4f05460a9441441c78d4e046c41688351066216c40488ff06520cac46f81470da21b3c1b5836d075a08a42c387c3038e1c8448e881c95e32e84304803b080e54a45788b13859633c2578cb0b18b610042028b1315e20c845a5c2a716952e861a7834d1a512d2e304803b080e08fc129825b2ab52c2e2008403080a2e845a582a1161554a616482a89aeb1e141738d749b3f048c6cf42a984a20aa441654d9880207a497bc78707e54bb61768dde9b3f1aa425b4085867e05dc0428e2d195a00ec3048def19fe0d34351882d080e55a46cf82a909ba138c2738e3b1c8234b472542a998b608fc2008403080a2dac5b98b4706460aa2351cc5b049e09a46e34085867e05dc3518cb31946322401d8609068e36c4128882d106e0212825c3ab1932046c2038403080a06f41ed8ccd0f062ec45af832304bb316c11f8401080a0972042c11b080e2d9457c808507563a5c64c4085880e316c11f8401080a2d0412d87d7010a56d274bcc5b047e100420283231686097612e825b10561f5c3278085058d36c616482d11b223262351c33f02ee1a8c6d84e7185920b44a7a8da09b6305dc6f8834718b6100420295691b420eacae68b4087330dac1cc4d758c2219643394d7198b6093c128826905920b44a7a8d9696c30bb467846a388021a8c6b88cf7068e2dcc1d58b609ae30d7c5bc46a38d4633dc2738e0b09ba37ec35784e31bfe1e0c6b1c6110dd51a8e3518b6109ba139c27195691b7a36c46da8d2d8c2254a25cfc73b0dcd2dc63a1864296c355a467546a3868e0eac200841916e10cfe0bb8d43067e2d8469f8d3b1a722e7c1a586a2973f10045b08d3f02ee34e464795691a620eac62d8405173e2d02431c32b10c620aa5b0c1771a72350c19f8b611a75337e29f8b9096c3323c2008b6119be31f60f18bc785ce0fba5b0cc8f16c234b44898d531ac61a9c1a88bc718f9354e2008b329a5b323c20088091a5a2ccc6b14d2d8802237c5e381ab07dd31f63028c418da230ee3b08670978f0b9c6474b61978e354c269840116c2355c0f483f30f0e358c2738cdf02564a4a5e3c4db0d4754b46b1433f991e10043518bc7067e30ec6a984dd19be078c1f94c3b867e2f1c2008b6107e607a46ab433f867e34e25e3cd39178e0cfe69f833f18b60dac5b24bc79a722f1c6a98c5b06d61004201840516c2355c3c381e91ac60fbc1a282e1167e2e7c6984b6189c6337c0218b60978f136c26a8d630f0e355a5b2c40316cd2d860f192b88d4734e462d836b191e1a8c3028d6316ca0d0c5b08cde96cb55a4698840116ca0eac69f8b338f0a2cca5b2c40108062d92351cd3918b60dac64784030d46337c5b08b6b1a721a8c6478cdf16c2141c6b18bc709e6354a5e3c6a718b60dac20181230652216c487959b0d9d2d8662d836b0802100c202833f1a7e078c1f782e11a6234d41768b488d471a8c64749f782f227da3dec2610bb20ca2351cd351a720d0c62d836b08061014ab48d3105da2cfa0bbc177191e54c42008403080a0cd4a318337003617c435882c71a621a8c3de8b3385ce0fc23decd531a86337c26e84010f7a101417383ef03d2)))) (q (q (ReplayFast.packedGroup 6 0x3420684ad105a36c41a6835f06b23cd47a88f43127235c46758dbd1e2e3dcc2e985d5010e12dc45f884b000e4d5462683a9066a19341cd86429b63200c2698db10291337e02093d908fe337a6f6c66b0bd2195c32a933b2bc536f694e8f2904d23c226d8c1bb19bf13f47b84c4d8c4a3c240298f608c9b191c32685eb0c420cec1db933a92730b241698f170cb6354a340c2dd19bd15160a484b7116a200a226c44b1db110c632986a50c0e08f46268c51081a09444168833108623bc21888ff055e14fc2a286cf0d021b42218c40d111222d4477846b096212242188513089a3b62340c6810f861bcc99b89389b370d8416e82509ae3196c1718d1529be0b126a9c3b3058934563c48cfc9a130d8c0dc92e899ff1d4c2ab4cfd8cb60b8c3394cf78cb619ba675c603253a09bc7844cdf86be06e497182509973196423a4c898cca11da632c5c5094131162ce819d0b4931062ce85a5178f06742af4ba18a762d9637f853296c30ecc19d4b4f8c32114c02784389697186ca404b3f8fce20aa599c61908a618f2589c49f0891217e96387da904722fc40581468e2b1c3c29b46a38e1652f227bc5e10bbe124422483f5802611d21d6c03b04a10c9e1f5948c864b00cc0168ebc86470ae40d183c6855b010c0ac82a38036034a0e3cca3038e0d0415142a584d24a720e3c507038e32b412b8ccd0c1200ec62d82a52b860ab466286af2a5a544c6548cb906d609ac30f8053049e0994963882e855b135409183f4854b33343d8821708ba1574a7e8cc509aa337a12bc40103ce4bda0e3d52d1b6200ec3048251105a210c42d81c704ae326441c8c5b19520dac13582a50652176434f86a904ca3314029951319710a961228c5b0006048c1328cc50c2e186c20a86af19a6183432d85fa84af316c1d5825706d60a8ea968ca884af0c9c19285db000a0ac212ac36b1951071e27d850d198a3334354812308f60cac1d595c2810b0cfc0bb808509a6095401d8609038e095c1518ca3191232b46d8834d023609444168835106e216c4048149037a412c666832b09ee1aa466242a3855a0a8c1a3834d19fd0a8e15686090076134c1528cff0d46046c4168835116a20240a484d309e213fc71d82a31c810a9615686090076134c62d84031ae220b441a88b510122d941b5832302360524a9582a48647316c200840516250ab6304803b19ee37bc1af8d71106a202415681bd0645095e304803b09a61c5442f83ad1bde382c6b888351066202447f8def19ee134c59988231bf64ba43528256904737bc67b8823041e085c52b84ed03dd2cce2008b6e904706f441143ad8c1200ec20384d308020eb46948e4b023635c4416883716de2d941d58e971b790eb662d8401080a0eb467f8b13aad233ac1d58b6116810eb635386090076316c201811b075a1a8c416883310b623fc19486cf06d61c3c1d08e0c875b046c353860900760eb46b8485f8e2a182401d8ca3191232b46d88cd90236094435383ad905a20d4419885b101223fc12ec32b11be095e1ed86d0838f095404284d3067e05dc12b825d075a328c64481c719b10eb612e84d30e2a0aa441988ff106a2024304803b0802100c173885f07de0fc40d587610292046c7058ded255e1c3c369425d8c1200ec2008b3304b90c8e27f8dfe855b134c0a4811d09e237ea154c60900764c1462d42a589a613c427f8e1d1c420a8e2b88d9e84bb316c6518c891952046c1a6836b04d6093c416885b06521aa42788cc484af0cfc12a860900760214269817704ae328c644811b069a071c66c82ad25c20c8a0e3c6a7069a046c1e886090076316c12e82c905c6094464c8c9d105a20d441981c704d2216c40488ff2a360cac46f86d10d9e08a4151425d98b6311412e4257867e095404284d302ee0b9c153871510be0eb41528dff04ae381423d93211bed0a9617382a7054a182401d8c5b080a0aa46de8de905960bb457442a982360b9c1528c5b0d4e0974154826904de09b41288de52bca56f242fc71505ce0a94304803b19ee33ac69486a710be2c4c128485f906623fc620484792321c82411c4ed1bfd1c565d08cf706ca382a191c4010806094412782c904ce0fc436e839e855b134c2008403029206ac1914255810a134c19f81771be232cc68182ad04a90c8e1f986dd07410ab608d834d18b60b9c1538e690d4e1c5412e42a78802540a12acdf118b6340c12a836b1c1e046c1a680371c5a0a9c6b885d30baa55a46d082d1075653ac195825310be211c15642a79c5a37c4681811b069a00dc2698403106a20cc40488ff029206f472e84ff1cd20e8430386a72b5d095662d871502360d3401b883b1cd2095471682a71ce20922153c11b09a620b441a885b10120ca40a486a9037a396427b8e5c84ab00dc1a6811b18b60c8c3de4085867e05dc62d808504aa37c46598d03054a00dc1a6811b1b420a9c41195cd0f792bc600d80ce9077181c353824f0652216c41648238e2a316a3dec7bd105a093c2ea85d1065220ec13047bd9072216c3de42a7867e0a9c65981771be2316c1b58e0f104639a439d87850dcd208e2728e5d075b07a41d64323854a573a153ccb3054e05dc6f8834d080a2d1a153c2a51b42573462d425d806e181c154824e84ab021419f817718b600ec3048255194632241a6811b054e326412e8ca906d6) (q (ReplayFast.packedGroup 6 0x16cc26984e709be399c74d8df7884600342654dbd8c2636c627e84209ae317c42684d538d620cea675c7610b4133766618e9a99930e041d04cbd808e14140ab4cb18b6216d429c4ca7a73e1b42650c92d1d19313611182110c2654149d9811498974f0434d47e3888e111400485df2579193617682628c3b335c3f186010c3a32c46258c4d191a00e4650841f110e220440588370fba19343879379194e32f466e84ff19a206f40a4835f192532f66588363049e324a653c5b50b66045c08e811b1992329c35d84d0989b335c65e8c4d0c3a16c410882190b66020c0f88cdf8f061672626ccbd1986332466b8c4b0fc618042d885b519ba313426d841f11021f7432685358e1e14d2661c5b50b6631e265eccd70c3a32c43f1860109a6140428384f319a2337466487650d4a313420f888311fe1b441b08c929943134c27384dd19ba3324643c6af26ed31e609584ca989f1054999461d8c3a312e64982811941187662687e30c02312c496887f110e220430e88b5106e1f74668864d189e1c3c6468c7919ba324c641c365049d31e62d985b70f0a4d249a386e70be21abc3588cd109a633246538d9f0a7e11c46614c598e1e14e2627c5011091313601d8c92989724b430e8cd11092134c280841f00723232496c5b30b6e226632c8470909316c42d987890b391f8e2da85b708aa113c6258cbd0d730164223464d8c0216d42db9515197a325c30d863d08aa111c02c8c4a8c3b11ec2408cc2889b1f1c3b844338ebe069c1e6432b85ce0342155d1cd285909667bc906708fa418a103c57b0e3a4e249dc41b3a7121c720d6c5cd022612a2054d4b12b4101460208047001a002c25693d90c9a02a40288ec918b231540d6893906ba3bac27e8207066a0cec0d98ef308ea124424986a30d6a1d042e58538840f3bdc25694df08ee11fc77941ad8082011c764811d0d4a134c013800b03663bcc23b853d096e22fc40581ac8367010466f41ada5d206ec62640518c9a1a949ec84d3004e08f430382ab04b20d94340832b063a01441698917105a20d44198843116a202447f84b725d21b4436781ad03761f0c3a4876d126a24ac44c88712aa61522028c0270556193430393d909a609643408365047a1a94020840d0866245c496882d106a20cc45a880911fe12dc25a92e90da21b3c2d58165036606b40dd87c30e921bd43b68931126a232444c85170a9202243f18051040e13f463c44338656009c155864d27b2134c12c836501521a9430980450082011c00582c90866113440492e919060b141d984fd27051136303891308990cae01382ab0c9a181c9ec84d304b20d9405486a50c260104005861d05920b4c195843385920d9430386a50376052433988090ec2244c368432b89a610cc64182c507520cac42d890f08991876013860709a61a041b2823d0d4a010448b892d105a20d4419883910b622d440488ff096e12d497486d10d9e16ac0b281b3035a06ec3a487c30dea10cc195832907f60e3c96e8185101a219c43888c50fca23c41b8940f0a2e0bcc30e826f0bbb014c131443389fa3cc212cc2ab0c9a181c05486a527b2134c0208047004e002c219893904b20b64767425984b20942219c00b008e010405484330556193430386a527b2134c01385dd253a096641688b5096e14f423b8edb0a7e0962155c64d0152010402380270016048c08e8ed1055620b42198607253a177676782691d950aae08e8047008219349ec80a905560d8476a800b02463b446298c4f001a12b421887890f023b7423f8edb08ee537c19d86b5092611d2218c6130cd50aae0058047008204740918ed10866181c35284d3004e094441988ff0da20aac3b282588557002c00680470082184c352811d02463b444218607004e10cc128883311fe3b542ee84d30da21d8400282ab0082011c76a84d30d4a181c0138251106623fc36887610c26002c00484ad0bd61ae467e8ecd08623b6c23b84fd1057537c2ad819d07e517762698607089b1b443b0867288670b2416e82d31daa354c76642ab859233f419d8ecd1d9e0ea415582ed1d9502a69ec8041008e1964054811d1db611fc12cc4fd1db902a69ec864d0cb217c432786a509a601040238027001a002420680a91d923b6c11e8607011210cc41685dd12720d8419d8ed507520ecc7668ecb05a64d5494e932f109209643f144338bd2193c20688b511de1f5c25a8513086611322eec25105a6196c76640a98c9a4f640548ceb0c0e0d940208d710bd2193c35284d30c26009c20688bf122a20ac25a86cf0e1e177430c84332aa2245c12782d304ce192432d8f148bbb00242f48513089619640208f5d08fe321a054c02719d6181c269868106ca01046b8864f0d4a1034405883725d2051c48b824f036606ec16980a9000e05846d885dd11fe1f8436886cf096e1d243e1839725ce1db26d8c04104b2196c77e4ceb808219646754d71847a090432d8ee499d73bcc66fc47f1899321e27e8f5e990713f47894c4d89fa3bda49cc939069e0d4476449399da20d94774464d8082337c7b38efb008e3b8408e93d909a6184c013800d001612b432c84770a7a193442188b5096e367c2ed85d50d3e3cd43408f511ae224e478b935507520cea326d3d90016010466f8f670cb211dc29e8efb047a011c770811d1906321c2698613004e) (ReplayFast.packedGroup 6 0x317401682870c0616c42da862d09a6169c22a8d790a0a11841b2824f106623fc76745a7996236543d78c5d005a180c31685a719a218741b282111ad5169e2698d011b0632c46ca86a51ace10343d78c5d005a0a1c3018c3d0f4e169c316882d106a20cc41788b51012221447f87dd127618ec31e8d790d221c44282846106ca23ca658c7af18ba0a1c3168cb11ac2118477e8c970a0e314c6b7829d19fa2a6a658cefd0f5e31741438cf52a9a32c46b74d019a023d9c6ca4d018b6a16cc20a93331ad6340468384d309ce132c9bb8e971af1341e3d78c5d050e557c41988ff069e1a9c30185b10b6a3b3a680c62d1d9a118267ec04306a60d046b98d6b03c604a40ac44298c2a10a267ac11d023633d46c186bb1ad533ee143860306b2553400194e299eb16d42d98117023a13446c14cef86ba55ea674c4df0d9d21064208d6a91e7047426f84b5028e12dc36786d102ca1c4c3a488f299c706f43b2891299a30a1c1274cb18e7632c265bd4f9049d20163f688048fd70a1412747af9cba35f23d3c6170f4e186c30c8d7c8f4f16d42db84448c3b0a1caaf422390721faa108c4610252128c3d787a70432088c30e804302a207940f1878b04220b941e68c93867632362f885e30cd5084623081290c3a128c1088c8c8c3b11846b0861d197a32da646c1290f5e1e9c10c804302a207940f183cd0f160cec285c5f10bc619ca108c4610252358410882190cb6525416082c30a160ecc0058f5c971f00eca23486383c60542251c4611ac216cc2518c932a96143c7058d511a8e11ec6ad4849812a0b0a111c7b904460c02251c461191a128c4248e0b18a638941a083531c06391409481e30a0e4a4a424c4611ac2142c66844a3991a128c30184611ac216cc42488632a962e3c6718e8d1cae00ec26a841f10fe221c41c883719de35fc71c826f068e4a746fc82c905a221046d783690cb6025467482c299df16ccaa586110f0a376443e8cfd1b5d33a61758260971f2e3c2838c531c3e0d041a98dfd1c7e04a40f1929298a71cec6294ce38a7e11842d885b30a0e30442ba8c1a99bf1fc44484c8d88c2128c6468cdf0e1e180c308850f1cc2373c140863d11fa20dc12582d7059638c46408da499bf323438784611ac2128c2d9861d2a96337c14082851c16378c2d9954b0e7611ec70d4cdf8076180c127882f0fba18f47468e0b08f6367a661c4d30a6132362308c538b6216d42838530971f13ec66148638c3a32da424c50f08c335842518c8d19c621242308603109253a4683803b10c6221c41b861125da33bc43e8cf490c716ccaa58d13083e11ec2698cdf1a4121266298e3b1a0d118669592e70b663584646954b1a26102c2518ce30c0608f46748c4d1a0e00ec23085e10bc6212420f887f110e23bc41b8d269093134c26d93771a311186671803b1a564b9c2d9954b1a26102c301823d19d216d4982841f08f6134c26d8d211a32212420a93330996340467d811706c2118443183ab260111862d985b708c611845c753058b66552c689840b0c0608f4674887f11de194c980ccef25db196c172866e9a4f194c67782e5012a0b14693824f069e0d849768cfaa5ef16cc2db809708f14bb61d98d00a5cf16d42d986a50d4e34646278cfaa5c3079c041450b8c3a142c65b504b86720f3a7b3c4f1190d3d7e1f680829a1b006c0ac493f809a24fa629cc53089e34327aec1f102a135864968d609e2f04a40a84e098066180c16c8281253935866b08e090a023b2a789cbc1061e2d32757c61b009a09ec1314ea58c064c0274dc6032539399e32d82c49c1335847048d1298a716d42db8455088e01646294e09814a084410c8e0903d6399c27e88489c133824733c47d1a0d38262d885b309fa167a6b0ce091ac133a630d8ce89c1338242828eca9c1338242408e669d1b186c6bf479f902e1e7a743c60108aa0a1c31e4e7b901a231428b4e6788fe395a730c61b1af1150e2058cd702461f7a2a0c5430a8223d2704ce871d96141423e8e609bf7011c2114d9f8c3636226b0cd2108fe344a693c28119e93376301803304a1335e29f8d9e994f1ac4650c129067532063c28cfc875b18241d644a389463b2c27f8ea5189a399c23d8ca08873014c30f8438894716c42da85b31d5e3134733892d0c0a3a3423d847d1d4a335c2518cdd0b3e16740d581e50ec2349c01c8d6112263a6c20a933326ee382434f8dfa92271a9465392e889473134733892d1d1a11ec7528eaf0c0a16c42da84d31e26349c6b084ed1d361a947678f131a4e3134733892d1d1a11ec75284a3190213b474d811d1d5e1a9401784d30c0a101c4878913122a22d444284b7083e11942288e7a9e273134733892d1d1a11ec2808ea489473134733892d1d1a16dc2d8847d19ae043c2514f09808a54da626c5b10b6e313425147df8fc21f7a77ec4d31d9716c42da85329cf73b2c73d4ee9a7121c82675c5b325d21b440d58cea9db714049bc4ed1a75e4ee2767cc590d9d3b362798cc29d9716d42db84471b1e012411f800699bb139c26d8cdd1a4d3a7627785b30b6a132c9bb8e978bc65572738c73b26f139762da85b70d7139662ef95989ac30d946b04e3b8c264eca6fdc3510b6216cc9fe8dfb0b3a167c733876103561814368939f11bd337e2d885b319bd382e3c185b10b6614342ce4dfb8b6a))) (q (ReplayFast.packedGroup 6 0x40d41a89102a9fb2f4c18a89d2a72b015c29349b993724e5418a89b4a9eb2f4c1848b50a9df30145d68bff0dee4e8a96bd2d706120c4c54654e397a60c4c55654d9834e0f3a96bd2d71571533e77182751df12c3e0748b0e9df724e477d4bb382ca058c5d953f5842a4fd417d4f619ec23dcc2278f5aa9970174290844aa97b0ed419d546b82824d0c8548453217951a6a34821b28d551a63dd87b90f660894a34838090d308c443454bbab8a276a434c6f702c61f2c43452d7860a2d6a4dcd2d7272a26e2434c5c311ca2044434891d06de06041a8871ca92b429464b90c0a91b1a34250436782821b141b3548984721282a40c7c30d861c72a27c057070150a63e590d58462170a862d10f28523baa813d0d5204e0d44862544782c64ffa961d2c304c550fe34684a4a87314a42224e71801639c2a0dd41b115d50ce77d8451226d50b60279330912710b49e18517118a224aa14c4512221504e27786a2a81f2c5c58a842d16355026a0485c2a7eb0ee404e93faa76f0ee416253a9950201bc58a53a38f963ba2587c09505f52c360b28163161a14b4587539f827a4e269d785c2a70710b428b537f95020c345764ecf8f761ee40f192ce92433b3c4905305a60a4de610d8114894f1a342535377861e2bba9a3caed061e26f2999d4b109a13ba677485c2a65f2c8457c8395140929460a08a50a627124c96653058bc2177c3dd8e61022a2dac072868ea60313fc29d52f78e7614ea976c6f70e414b9e004805d299d4b8e02c9366a5af0c4455c52b3937a0c5c540507ba712170a83bc39714093d9e3e486f71ebb1a543908f09923a241277ec0e505f53b6e4738ecf920e1a52766c7430c953b2e6028b81072a28ba752cb830c622dd274ecc051d2f0c245ae4a89950e2a243188a829d1b2c441eb8b229ce3004c03e4e618412085408a4e57825a0ce2111c02f08aa0134757822300e53916087803d019d38fe11a81ea9c73124c9934e3182ca4ffa712c0590891387e24b93b49c370394705c2350229380e08d85a69bfb0c3c31d45438486150a489c4df122502a67b380a89bf34d5c1804de3846250ca400c317100137662fb92d698bf17fc62f41c782ee071a348c4d90d2120ee1a7883a8d0300cc3404dcf8ace52ea6d7c6012afd36961ac94e29b3f08bca1c4303880a0c0a680c6211a0131360988c4c91e708b447947b584661ed2668c60319a1087e01b821e8a6b180429a4d09806234226cac0df2851363e1f394129b1306549fa45bf8b5216fa6c1c16d06fd24b6385892c9aff00b47524b4b84f62d2a192c03b0649131638184c49afb0fa4a1f4d79846e513a6b9c22d262524ee203893a925309044944917847a245a6b7c2e5292935ae27d94fc8b6716cc95942118422363a6b3d4c304fa0a2c77c4d618a9611da6adc03f02ad1fae300803b0fd5354631086230f7d0e661358341073134be2c88d2e86df1bdc1b74d47812a024417f4d2f897634ae0ce855a9a4f0d641ae8efa9a4317b42f286429a3301742234d138426082c0f64d07802a05aca774d018caa182c2fd4cfd8522020267ac627089133ae02d822499c70a2414794ca891f037c341848e99af08d4071822499630c5458a4c9789c2139c85e4c878236128a62ecc5d069e0d348564c5da0ee0d949024c5998b2483c1b2907a98b30d3c1a690c0838f071c6594c5398b609b41348c60989b086410b8c3d8d6a0cea5b5c5b701ce0892496c4f1297923ce2b493b891df23bc4798b79027a289a479c143027e2842477c9f114ae05045354883944e28a451589f110c712bc2b690b690831a142fd47b5861e0364a4493b68a9f027c2a784768f4f025416246c98f9652da2d3c6a7065114d622793a88a630b9406744a3806e4b8c1274461918a246210fc359049d08462d3862d0a6235842308c971d9a360c108821f189a35e422784a2843f365426d84d71af23c246c442118c5a14c42308d61192e34bc10f8ecd1b06180c11e85a708121e9c29a8d950d4a1b246bc844f11e64e8c20f870f10fe3b6c45a88ef1b12193c97b8d7f0422335c6b546c98a0a4ff229ac62d0a6211846b08c971a5e087c30185a718a635bc14285351af2113c47994468a6b18b429884610a0e35849fe8c96843f010c10f8d95069e0d846b58d730252218a10fc21f0f6a314c6b7837f06822102298c5a71dfa33d46268d790c02113c61e85311b2a14d49bf8d2f06b239c46b745358a62365461e8efd0b4e31346bc844f11e6180420f88810fba087c3da853526f21c3c39d95151ade0dfc1c58b6a8a6b14c46ca8c3d1dfa169c6268d79089e23cc300841f11021f749bc870f0e7654541c88d6e8a6330f477e85a7189a35e422788f30c02107c44188ff0a62360c2d885b50d4a24b43b085350d9124b66268d79187a16c42d9859d125a362261ecefd0b4e31346bc844f11e6180420f888311fe221c40585311b0630f46c484ff1b2a31641b28d2e98b31a942d88cea987b31346bc892d88f624b46bf45319dfa169c74e8d790c0223cc2278e9d1af216d42d98415266635ac2d8853109e236541a886a718b24e8a298ce9d1af216d42d98415266635ac2d88531190e4ddc3878d950d3e0d449d148f3807634ba447c88f10691ebe015956c8b4f169c697469186c6338a30ec78907ed169e7658d011b0632c46ca86a50f5e) (q (ReplayFast.packedGroup 6 0x2ac45598419085a449c16c810f2001220e1c187cd27fe378c0b28ab30a562a5c0a08ab090c70c4c03086770f9218c434a8b0d0f3e241455b889527862acc20c85291561214e54086130c16177c33b8b151c4a18d44298a050f3e2c74297852d1632503c92f4853962e2c5454080610cee2c8450286350f921a54482891d119222544088397161e1c8c0c3845b1636139c58c8529163a1e7e11895cc8307060ca1f94bb268d060e76781f70bc2177c24f868f0ce2177c71286130c1618442f1818301ca08e403b80610f761eb43dc87a50f661d141cd852f0a5a0e0c77e92cd021e1714b07878b09924fd41128173024a57fc68988ef11061e7c5e58bcd179e218c533479f8f3e2f6c5f295fd14d91e7e5ec95fd14d1060e42980610c26182c33b8183144a28c451187c90c622c3434a8419120a289c44a8529278628a20c1c18317aa1f245ea860b0f3e2e92466c8cd102a14540c384ad026e14427a9c45f20291e7e305893d179216bc07285df1c4a08e403c80610c221ecc15e8efd179a4b3408786f50b8a179c2f287bb0f5a1ee43d286770f164fd4a3482250aba2ee41f78d13179e0fec09b874d0f3e061a0c1c60b03062e925edc163085a1be428b88cb119e22c440b93c703f606125d2c3a105292c36897810f05b24022449c4190b06401a0c1cb0d0f4a03942ef8e25047201e4030860b0c221eec3d687b90f660af414a8efd07064b345d2878b03064fd43c787c90d2608945fb815d11252e962ca853683073bf414f80e50472018430885e70bca1eec3d687b90f4a19dc3c5810f07a24fd4a3482250aba0fbc0ae8d13026e060c406881310e2241c34a863117864f745fe4b0d8bbe389430586770f662f843e486310d2a241448e893d0e421bdc37a8ba5057a2f6a49ec3830529214e17585df1c4a03d42dc826700c2182c30887a50f662c545028b170632214c41c893d16421d141cd852f0a5a2c341c18af916122c6458d8141085a1be473d8182927b281458a82eb04ce018433b87b30f9218c434a8905112a11649e185dd163624f415e8b089d9f3b3c7a98309291a2d627a9c1f71d9e018430586110f4a1ecc7a9874507360e0ca4687cd06125384a238b489ea75234ae794e09d9f07dc030860b0c223b3a15ec2bd1df93b3e3d286770f662c7458a8a050f9a08c4ae6863116421d141cd8383288e2c22587c1652c0d22a60ff894083ef07dcaf789b92bea1a34309860b0bc2177c58f8bdf1572582411c930529c638e445495030a5e14b45f5844517ea28bc20c842d00de3d4a454ca2f0c6e01bc7ac8f650b8a11ec7b747ed82c60dba3edc0730fda1f6a0fbd5f52bde26e477e80e50d1a184c30586110bc617842ef87ad0f721e949d483132c1208e49828aad0ce24b3458787a725ce22a4a81852f0a5a1714558878b2c1e27ec0fb8ecf156a1324a3548a98cee22a29d4d5ef2bea1a34309860b0bbe2a049d496090a5e14b458a8b19088a503c31a925f8832497a9d4d5f52bde1a349d4960ca5cf4b9c224560dabde2c843e48a810c6657d44dc86110cee583458e560f8aba155c0d0936aac1b1a5448588e90ce21eb43d286772b9a5804113822d0ac24c1452681f70f1522a63e486310d2a2414485891d115227ec05286110f5a1e942e2878b03ee28fcaa987210dea2acc2948ab12c1710642c18486aaa70e5454b53a98cee2a0458a8b210c6a1f2434a8905112a28145408b150c6a4ea4aa95609a91a57d2a5fc9db175a52fc5175607885a1bd428b56059222246ab01c7cd0b8558063e685baa207316481e4c5d98ba440aa35d6010ad651aab00cb7516f257f452b55ff943a2e8c5d28b67174e2ea40a08419085a42727aec7c91eb957f620c8583027e428aafdc22914cd57e62c5855cabef17143c5493d8c6224f2afad5ef26fd57cea5d9347163d4dfe96b937f163d576e22a8453224d573e18495cf2bb62d62af8c13d039157be3058296abdb18c4ae655eb945e53861848a0a80e3538403855e98c32508aaf3d2ab02e53b3e0218eceabbf1eec3dc87b307020efc11255dd97ee18c45e655db846219dcae655d98dee0e3c39055cf861253d43188b5cab9b1f3476d85c2a8bb51740c055c58262089296dd2db03090af62f385e50d4605c41c0813525f60af437655c382c656f63e693fea95f52bc29d55af8c3e10f2ad0c1a7033e133aacdc4fd10ba13bc85e811d251156660168d7f08a6013c98454bf9b3e51d4a5f557f82e20dfaabdc811030d55b641b929ca5c31404970493d8f9224f2ab4c03b049d1a7634e882caabf005403e487b90f6242a95bc2330b864adc07e45dd8c3e1772aaec1312979556e1d39222aaa72c5422c845b281e10642948b18a913522408a493992723b841a68f3483ef039405e83eb27f507260e481f70395554636187c5104224d43b841f98e46248c40a8187830e07e40c1532983fe0712959c57f1ae64ca40e549b993724acc58f554d889203b417d55418a7614e42768526aa570c544ea4bb7862a27725b6c19f0dd9287e145827121a5271650f899f071e0e544e24a1f939e2e0c1c389a29433287c5c18b6d071e286250fcbb7072a0e2450f4bb7976e0e1c51d54bba9760c5418489c29d2f3b2c1848e9714160e545a155299572546e1cb8a2eaa270a241388ee2aa072aec1898c04a26f0d448145103a26e) (ReplayFast.packedGroup 6 0x585609e93f4ac2704f411487c30d86567ab08c65f05814fee00980ed27f5562e37a81652b161c8215ec38f0579583602b8172967f2cfc2ee54e38452538ab04c13d0d8607e24a0ca3d027e2a6a40ac7cd27191c762be89408b7f163c0d4436f86de21ac43388e9102a24642df818109ca1c72b03c59b11ad3b463e38ed0abff1e1437555f58caa1a3a976c6210c8d056e0ad92ecabe31e0c33955cf8bd617c4347535f8f2a24449af559f82c61bdc5285529a606534aa81c58f098153be0d182c2a8d71f1c09e946aa8bb0594a2e54e3827a562aa70c7ad0f660cbca52d4a50701497e3e1925e92431f2436189210e35497e116925ea9871714afe54bf8be61a3aa5ac18f07aa4d02768c231028215dc76854a584260f3aa3ac13d063e0604a3a836e8307060c0c0546b8afe4ca2a34c04302a15146123837aa81f02349ee53f58afa4ca292fc3e124bd4ca611493b911ca238c408881b2652060292fc57f0d86497c9dc53e98b8a4222579c6210c852a16542830d15e54f563e686c10aee2c349ea530982c218c401693091afd4f7632a866e90831a2442053d58f861b0438e53ada75a05fa9cfc171273e1a8a9e1c3e114994ebe0a180b31f11211e4238b0ea75305043628a50a73f1aec1c0538d82c608c41c3939ea70f567c5905135848e105435d85fa950f07540694189831211a222bc41908ad28262cc878a940744d4228912e908f1bd4462884693db18c431b8a8690b3091477e478f90b2280c504814313d91c8e35786e88e3f1c8c3c7871ea69b1e1c37353478dea1c82982c08d0cdd359e6b3828929850c1e5a8830713a54b9e0ce84cea5671f1c95941b38f961b142ba81b2a56715ec2dd525f91ca238c48e89110e3a1e549af5165979236545e7512781320b0a884cd89286e36520b3c55f0426149a090c0df02ce0482881c6c71705434e0b18aa29f63160436387709ecf02e4af84f598a562ac2090c42d0df20482182caad060a2d42767c5391d9e14ea424c8490586026408a4f09850209a47834efb8f8e4ffa774c4ef0a4d06ce0d985ba840f1f0c2bd8231269a1e541034ecf89761a8a70fc57b046211326cfc28d04e609fc8694c598282160420c818709d6230440745938b264f52586c7950ecd2946ac5871c949f0ecc16049c388ce061a441c13d1105170e3e585c2927b02cc527493991ca230c2744923a75e16f2465c579045e0e543e588a901f64e1a454c13d072a1f2c454938886230c4446589bd060a270a465c9b50623232c188830b15d9232e54083071519220e1f092b2889b5144226487382ce1452431c16501f1216642c8a511495216609e813f15f9214e11885c311c6206c09e93891bc607fc07d81c090534e349dc482582c61bc60b28aa68bfb43a41678fa283130a3413f8188897f31640c4d1030312452a253ccdf00e511a649c8efa88cf1b0c217c7c3101e205448889230ed21e5438e437186e23e4c1658fb086e30b6416790da86370b3c7cb42bd8c623d9a0fbc6951e121c8a0c4c35106ca44220c1c81512464bb2046c1890bbe07dc046937f0d1a38944dc81830c26182c2fe8b1f15722f4c5ef82bd063614bc2968beb17ea10b420c8b0d0502449a18dc08d291a4dfa15ecbd31572018433b95030c6e54a415e8b0d05de10645fa852917d50af65e9898b130e01845ff82310f963ba442994a50b86378ca778b0d0de21bcc5fa820302be058447080390d4622ac29d848b09762fec2338469105106260c18a2e824321cc246408d8306023451740af8f1e4e0a046c18317a6220c0fb86130c1618442ef87a50f66062415e94bb13b61a347128bdf011a30143a2839b0a5a0e0c5d68bb310c62fd2046d4bb0d1a2f7c4ed822f05d6099c03086770f6624f44298bf5011a14a418d8bea811b276c06d85af045e262c4c38bad297e0ff40b18d9f101a204c43388ab0fca1ff41b7848b091a048404680fd085e1774057885e863705c43518b8107021b140a081351ab642b4853844f21810af60c4818317a6220c13381f70c26182c2f085fd0bbe03d424f868f1c4a2f7c175831b10b223f415e870f0a5e14b45f58bf5083210b458691650c3618e215ec18303ee01843058677180a24f417782bd17e90bbe2168b0f10a6232c0fd88b109190af60fb860b0f660af45d241899106062425394ba8313060c5ff823117a607dc030860b0c221e943d98077097e1d141cd838317022eb40b18185101a23140c4868d17be387c9f48bf48313182c30887b30f4a1d141c1823103ee01840c18bad02c60614406886710220ff42d485e10bbe1eec3d6868f16b6387c5fa837128be0bbc18e831f104a2f040c483cf0586006c0b98e7b82262daa70fc231030a2044472852b17d615d42de44bf83062ffc1188bd303ee01842ef87b3180a1f2c25f868d1c4a2f7c2e194b511ca2eb446482bd161e2fd225fc18317fe30140fb80610a7614e473d84bf296a2eb225fcc051c3e05c42f085df0d1e1f2c03085e70bca1eec3d986a3097e1bb46f1838117024bec09e81a314e23a5e11a8b6a9cf73a5c441c183163d218e6cf842d0df239ea429c165161e4c0c0c24313889e42b20c1c18313724dfc34681f710a60c4c55786130c1618442ef8aad1c4a218c4fd487b8f9218c434a887b2785218e18980610f4a1ecc43195030e8a220c55b852f0a5a))))) (q (q (q (ReplayFast.packedGroup 6 0x2f0c5e9472193ae1bd40b289db0f9226a44e394e30e4128ee5aa89d693b328ec4ec4b5596aa0c3c5fa4a3b97ee2ffa506c9dd26ea30124d1ca3b141a0c3c4d14dcfa60e01d2604ca2f2b7e267a5fbc30f16b12f0e1878b50975f003c00e80cc93330e545ba49198012551a486c1f10a0207aa0b3c7ad0f66059a22dd42104950cc622795c08647113c62e42ef889e42020c2d65900ee0184a0786770caa06141918235018e17b41988cf5297e47ccb2e944305de28bc5188a2d0f96288c3188695144a242c43d88e9145216ec35185610a7613cc0f64331acb20614a078323018e58cc0308677093e124c1988ecb146228b43e58a230c621a54482890b112a23a422d85bb108f11ec24090168663061451783232cb206142f68a31046a1eec33b8a230c623d744a589490dea510c514817116d50c8e0c296592c66195403c8077281e0c8c11c83311462127cae794bf2cba1a3c5fb890d070624645178a11144618c4423491984720dccb1d82e90216205a423c7c9047219dca6a821b2c8e1a54482891d2c2d0cc648c8323830a19dc5168a312c9228bcaf68a22830b1954b2c940f066208e40c280c7093e52fc8f9965d28860bbe335859907da07c20c2c331047259644cc890d0706061424f8c050646573c030867702160bbc40b4323acb201dc03c83311332503c4868383030a127cae794bf2cba08e45fb8c050caa1a3c030867705d258eca6a82ef82e22f4c5ef82ef17e90616b2c83311332127cb2e91f3297e573c19182392c66195403c80610cee19ac5e193490f12042cb23881702e22ebc0c248178f761ee43d98381044a4e44a5e418580c205740b88373256a205c0c28847273a203425f84ad118a534caee4bc38caa503cb2c83311332127c8f9866b04725974a5f8bf70d1e573c191807900ee01843d6867705d258ec98792cd29aa57e40ae8171102e2ebe1148bc2902f205c0c2432393320cc4b2c940f14e6263cb2b8323121b127cb17432380f201dc24f8cf52b9e52fc8f9832323e61954030866b2a0a0fa45d7432384722fdc03b8cf500f201843d982e92c7659ac191890c97ef01e405f8107256a2fda5fec3d517712d5e09e8f7b037e4fa24ccc3311233127c1d0962e921b54145d748178f92203440988ab120e1a54318916516a10cc62f69659102e503c1988ecb00c23014b279663018e195403c80770f761ecc604838105d2091c1f6890d23e619aa486c23516d619ac2f294428bdb58cc5d24331921a596440b9633281e3b2c48c8bff052a0e84334964f0caa01e403b80610f662d5c087966117fa05941c08331082217b489a899886634bec030964f17fa1eccb308165066233d42938bf486634bec12386692a0a039c42086b1066205446e787890a2214ea6e7c2e92cd259925fbc7bb0f721ecc1c0965f04492d5e03c807700c21eec3d983e9021e0ba45fe8245070251141df8e7b297d246640b8ecb16ae24366028817ac660a54b2c807900ee0184a078383102e08d406383a1121a2fdc1f682e91812084c0b489192459302612282350f761ecc1c08ea5033651145b594be97ef1f2433b8bf717a22dfc601863103ef1b0c0fb4bf78f9219dc3d982312bda2ff41c0831d17ee0f441f3823127fe170c0ff8bd7177223843a5930c97ef031c11a87ad05d22fdc7524bfd82ba4ffa5fbc24503360f2c4bd9444921b503c1c18817018e08d4b2c80610f5a2e0c600898f0f9a56f4486815d1bc60fb409b82e91c7e066c752490d8f9a08c411a80612b7a05946f1813702822fb44c88c0917ee510c69781eb17fa0f446e74817acb2018433b96670f9255ec5e88b7f14de18c409e8695030e205c486557bac9257b42e18a672af62dd2b33cc012cae599aa42c6110cd54e463dd87b9025a571248cc1eb0b36055a38cc6f50d8653cc48c87189d4b1eec3dc96432cd24e425e1ca6714d20bbc53648478f923a945ba8b77108e2dea5b6c1a316d92ebe1148bd516ba2f845e183ff0b5e037c0c7948502c605945d78bf70d4614a495c94c317d959ae1d092b5070155ee09e957b11c959a604e9642accf1f346f15661ac9e5982b32d64f00c21eec3dc8113044a598e0ae9661a7fe2ffab17d62f05295026a048458acbf091c09886ecacbb17bc2fa868eacb71f240fb5659ac660a5ab2bcb83146204f453956558afa4ca2b1dd4452c76590ab0bd617097d594e3588338ac8b59145c0565197022f041ea8a70ac9f1f2c5ff564d81c6017a263c4c70d79592e1f38ca0a617013c016930aa4bf0e5492f5649845a08c44f856478f761ee49675645980e0f8453856438cbe0b1ab20ca6707c22f5ab1fcb6b094158f611a80c7022958ee00d833aa6531f3499456398c4e11129bcc20b26f158b6071816d82da017a8f9c5df2c5947c61a491f29bb3486483f835123e1360e6c18dd8ac6f28b41148a6e96af2d5c5ff56358c420a5ab19c60b15e558c638f94b72bba2fd2b17c7bb0f5a1ee43d28d5115e658b62f0868eac57050c85154bf8bda52fab14c65d08e949e63188f6f24f21144937562781ce1282b08c09301220892979c7bb0f72584489392f2ac4b016c22456238c6e2ae2543c093150d588618f945eac3f1abc2ab561d813a08925abcb81180e497c53845678ace2d5ab0dc1cd01a544d61d086a302e244d41c0561987c62e12b0bc6bf0e3d) (q (ReplayFast.packedGroup 6 0x81a390c185281e071460481f713b228340e585671d961f2c1f3872103e604dc3b3d4dd17851c860c281c5181207dc4d789d9141a159c7ae8ecb0d861f2c117856127722394471891d12222c34a4045ed8a0214ea2b3c7cb045e1eb41878f5d0b862394471891d122226bc1ca86c329024f54a5b87952b122d543b38d2f0acd07dea0781c5039606140fb83ed297e0d9e4ec8237064e16640f8966905d107160e58185141a30240e289af0e420d9c0418beb226a17b409e88648bdb232c4ec4367838a503c0e58815030a4a6c1b389af181244d409e8bf70e4228341ca8853103a1e4c43185ed178214a407c8165147517b62ca83e90bda2fec05985711ff5218e2ca87ad0f4a0f44433878b0caa2fec37086d90ae221040598bdf08e23d4a40ec9af030a302409e8bf7141a0e5494d940f1dba14a41e883e9147620745e04853935e44d409e8bf7072a4a6c4ec964f10c62fec429886787a217b4b284863845e15a40c888f311ca238c408881b030e03ec0e14721830a302450681c5039620541b389af0f920c3c89a813d0e42218c041958910cb02cc2c185c51f09218e4d78185181204f45fb8a0d072a4a6ca078edd07a20fa42948b4d147620762d688628e4304f450687c9072a27646f180fb13450d9e0c28c09038a08bc50681cb135e0e541b38f5d2c8a1f0c3619135027a219cac689d916aa14a404186e7275e2faa1b3cc09141a26bc1ca822f0f923d7489a86c307c204f4ac6886716aa276429480830dce4ebcac441c5830a276c0c2940f102a07144e389dd18120db450682c904ce26a409e891b126e27440c7872113aa0d9c40e858326810d9e362881110ca24740c08187138a0d9a390c185102a30240e289dd1352271c09e891b13ae283429495af0e41275eb2a89d8938b4c2438f4937935230244e3813d13ba0db4506940f07d2251449b89d701062754362858321361e0c84b491b935230244e3813d13ba0db4506940f07a2251449b89d70106275436289c5123656bc38f49c593aa160c46084eb082e2e9249bca0d13b20db433b94bc8bdb1eb42c78433034e19a449b84c110824b320e2c185181228344ef89dd138e276c361836d13d226a409e83e10bda55440e281ff030229449af880e90cf0e54a354815902a0614a078a0d181227344e289af13d60fa41178163071e44d409e8181101a219c3f6831f1e2527ae4e289af030a302450689eb139927160c28c09139a283440a940f138e27141f4836d02c60e3c4d4947513a127164e689c713be0e3cb0989a8902b072c0c2940f102a283460489cd074227149ba89af18120e3c9d4808311de41fc5ab9134a7534a6c3d687a50b2a1e2c33486d917ee21042525375902a06145068c09139a27144d789eb9eba0e3cb099134938b061450689cd138e0db41c786f702c627a49d487ad0f4a26a44ea813d2c26567c4ef86bf10d316543c54815a55e06144ec818518124dd440a8185139a21a44d74815830a27640c289c5102a30244e68869138d20560c28814939b27ac4e654e387aa0f5c53a4ba593aa274ca6189a88bdb161c4d441cbaa8e58cc0c2940f0f5a1e940e580c901824a6c4ec85ed0b320fb43c58ba5094a1a2424b94e3002e39ec14b54e38f66538c95a86af0db21fee29385368bdb061460481f72a8e27642f689af141a02947ae8b5b01b21b0c3e18395045e2f0c0358c5901fa2fac3fd8529123a58c22f6c185181228340fb89af072a19dc7ae86c32cb618c45e141f7830a27744ed8a0d13be271c4f486772b5e07da0e5c1851812503c50681cb2b8226bc1ca822f014a17b489a813d2bba0f441f4960917815776a0781852a8e072cae08c09226a17b4ad8946913b24a6caf695dd17d557b65d787ad0f4a16543c595490db258d4a7145eda81e0614aa38a0d039656c4a348baf181257044d78395045e276494d80a5061e44d409e85ed2bda0f441f48b4d2c13063c0e0881d1022061c0358bc2abdb04f43e483951dba5624aeed3fd29862f0a76ec22f0f5a1e942ca878b0d7e1b64ac694e31dba2d52ae0d40f05ce503c0c29547141a072c4ec89dd1812271c4d4813d0bda2ebc1b689d72b6251a460489a913aa4ff4a6189d293af27a494d87ad0f4a16543c586bf0db25634a7189d71dbb189c4964719ab122faa1b6c2291351072e0c28c092a8e28340e589af072a2764ad894691eba0db489a813d0b0e4fa21b6d5b128d230244d783951786552403587192c8a3d743619135027a161c7708ed506da3b7238cc06b0c621c620e5c1852a8e28344ec80a513ba277c4e386c3181227a44ed89a9039608a409e958d0a52275aadfc6550cd556be31889d2aa8f4dd40c28c09297e551c4d7557b87ae2f02aa3c395014a268aa71c65529a719a42fd54bf830a302411893750cee276ca5ed5ed13a551160a086c709d14dd60c28a0ca61b56c4a34499997aa26645115307826a133a95bcf4308a248924eec9c713ba0e544cf49eb93d62eb289aca71202f0c3c52a4f5d980e0c3c5af4ea580a656ba73dc03d00f9268e4d18bc293d70c3c5a449e98f92276a4e7c44100bd26be5c0830f16851c6618787c914aa2d7cb048b428b0b16b438c41cb9352271c4ea88ef13be08a42c283e12aa2072a4d1c7cb00d6500410192b6902b268c4f589af13d2273c40a8b8297ef2624187895e9787) (ReplayFast.packedGroup 6 0x100c38087bea0eb1ecc1804c8981423222787c6ff0e8917f62fe82d905963f02578c00d15e13bbe8808365069e41d2525ce3b10ba07b24ddd199233e114c78749a7949626ec05c89a6949702cc05a8a4a927b02d449e4a039dde576c50155a5936601ac4fa4ef1942601a44e44eef9df23bbc2278ef0933b01bc036899ca20340cc1a89100aa0f1ad419b51038c0e541a360c6c12205567e35b86b30f7d44ae26b912aab1b136c8a0558986ca128aabfccb9259a03a417f557b89ea4f62aa8c6ad0d561efa981c755079d1dae3e385770d8e1d2c3b585ba827f04fc0c093030a29534e37e86fb0bf544de33394d288df11bc24e4f919eea0d447c850d9a26e4362aa7c2351c7e1e240f653238ea64c8aaa3c1ed29db029404252dba9da2ae238cc71913a9455e96d9157050a09e48614ad795ae2b02a9bc4452c7254ae31487bea9fb354432154f18526192aa77d4f117ad4ade5e189d2a4574adc91549af935e271aa76ca8d061e26d2a67c3010d1a58e2946c4d509c24a32428d4ed10a1531e3188a9ea2bb09a413e915ca98b0f5c5dd5287a50e4a3c29f928c903b1f2440e54bfac0a1da27a5d23f24a611547a54cb1a9fa26fc6588b28a55b2c649568b78a97b2c64a958bea976f2c845db8c04a96f19f443d549f97020c544e354918bd65892781cf0323a247b4273906aa5b746ec96d90eca903474422a8f2495af2b5c3188ad4a8eb372ca06d5cb1bc94fc6330847090a71f24429414b8c12137408e9516828b052c0008144a7ab189432353cd8c1617a432b933b0c894f0611e826d009a4ebeaa78248a75b1884ad253a9837606fc830539fa79a3f4a9ceca3f157a0f6c55453958f9a1f1c6034ae395b62b8c2b98a488ac715e42b1498b93162ada9c3d1eb23ae113c8e851879fa60b4c8c353758eca43ea8f0d1d31fa611f48f0436d845e0db29b9c7532bf11fb61c787eca6bf1c2c9cf53418d064fc2683c7031a0d33460168cd08b271d4c2c94e398e1655fa262c65d1c7105ae0b584c4a6730faca4845418b5615026f6c60b1bd94c468dd91b1089e46ca984c0592729455e8ab826b21f14c1e24b8cf4a5b709bc8a7527d84624eb2919c00d002a01fa8f9cdaf23814766310860f0c8d45f6007801700fd458e02c8cf4a2a3182c3375135ab7a2ae2851caad17a60c345a84a0b9416428a85cc0412a6d421e2b8857d18513c868438f20a1474a3426e90c0a10f0b4416e8fb4a0f73c4c7ca4a0b89b6139c505826f2171282e26d84e720711c86505872126e53e967e9826f1f493b2e76591c69e073c0c83784e120c53c0e27284e323a93b2e877826f22a11fa63e687e92c01367e072811497c33c0c765828704da45f25aecbe1284e2d724f5cd9f13d53b6e3e68edb2771419e31384970d1d248e1188922a01f3ae422a8fe49edf46ec8d884551e353db68f993dc9d7f3afc2278ec49ea71154228927c986318dc31a8c309e43437c16a8f969e27446c23e911e9e134e7465c4f0789c213547b64f039e0a3bdc1378f6e8f731eec3dc94b126d53bfe24091ea9dd33e841368fac8ac7158c5234ee38c264f7275aceb504de3b1276ecfa104f63e2a765d14704f64342489c1b91225088e17682229b3f367c78494ce9ae718148a54d2fa27a09ec8664ce3a102423426d908698b30a0c77f4c4b97ee2e9477c8ee304f23baa5d2cba5050a09ac7834ba5974a3d025fbcce329892f7e14394c6974b09bc7804b5784de508a111c27b04452d565aa84e709ba48ca5aad22509be487a586c6a70da127ae5868f2713d63b9a586cb0d2672430a586c28704da455a505ca0b26e52946833906b08f6418a505c4df09ce473a151c00d054527ae143826f1dfd27a635286d093bb27747a78eed04de3c0a4eec9dd224609ec86449dd84da0a1c8b149d78c422716305864693470c34505498b97fe0c345ac495992b226341868960930f461c8e382d121f124de49b8f271e42113c78f4937a3b2114c22a91ca923b1aec983491b8fe60922479c22d0d9123668d891b308a23c6a465ca67162a0f645dc4877a70e2812433c53b1dd214e2432c38f2b3d218eb24963681a752c4265401d801e00740694853ac0618c4625481d8c621a6a40ad0b709b6428a3b3c7ad0f4a57da390d31120d11c7eb0093c10d2d1bce228900e8d931f3446c45c3a71653bc9b745678566066c1f383cc88cb35cc43b940c86cf47ccadf42079e8603ec7f841f98f9641ec36441f78cba124c23841cb80fa0a5a0e2c24505d106ce97d86a2830b014c132406583960614a0781c5141a30240fb81f907da0d9c1f6822f04ce1f2c2e188e511c2230c48e88d1135e0e5410385671316261c5f586c5028206cc2ba871f29ba4e246f187950de613ac27481ff02be05840328601095a18ec2d988f717f61f5c23285488acf0e543e5958902821d9a103c7ad0f4a166c3c5850703e507e60fb8185038a302494d8a0d0396081c4d7856703f23d7436187c3072a1c845f58bc300d63162390c22f0a522f0c51d806b0b0b059496d94b683f326bc506830f1eba2d342c29589028226bc7ae86c30f920e545e1806b0c6207e22c2c7c90cee14a45e18a3b0c6216122b3c237281e1eec3d687b903360f9ca4f82b9079607ac122812928a657bcadf4207830a071460481f7141a27642b38f5d135e3b2c36187212af6))) (q (ReplayFast.packedGroup 6 0x2faaae3c65b2b8d45b61719492a19745b48658275225d45b6140826922d92d6e5ad828104d245d25add13d04ea433243ac5f110e9276e13a8fa0925f24bc5ad830b13b5574607380e108e957268ae90c704ea445a8aec28122b906be357962e823306bc08c8148ab8f399c160809906012e3e3048b8eaad71e0ca42545f81ca0c02a0ec16316cd1e9e32d82e50f4d281ea0e960293e718c4b1143298d4e0d14194499b940e27cc4d8806f133527ce036806b13e5281e54189bf00d2281a98dd1ad069a41ba636cc6d226121d615b89428a9f0f5c18f931b10ea517a069d4b10a9613b4069956b0a3a17c42a7493d927a26fa2a7c54f0449571604d849508e54fc62a693f0ab8313dc24892bd0012002caac844884bf0bb412f55ad89221122accc489169d55ae2a584ceaa670d3c1b0836520e541f683e834d06be47ea83ed09b068e41f2a93d25709ce49020d9c1b325e151262f085f10dd550ae1439598a58f2af418b89dea2f716542554e6983de54cc0f54e6394ae538c5324e538a1e0922727c60b0cd531f62008c7c9c5b079ca934e0f85da3aba6c4c5f1099d084610895508b6b16d4a1548d5868a2e0a458c4d301063c0a2a4c5832969122e308866e83f7117c3a681951b12152446a81fb1162122a6f8c1710e160e026c5c6a5023a362a6cdc6071b35372e005951c9b4358cc1804545823a1a041af85d50a89041601f95c081ff03fc0fd810487fb0ff40b1882698ab316c62a82731a6913ae9dc84eb1182238a2a4d3b9289215226c2c35121f5213e026860108aa4cc217bc5df0bd61baa129c2bf01325872081c31704a6036433f82f7109e040a671c26b04da3c6a62ccc59229d2d565aa8ce2923b24743514d738cb211da6a1c63f0c8217ea0e3c1c7191d340eaf38224996717bc2f3864298db3bbc900834d214d2d06304860324452bb63008d728fe700cc12887f3017519162f485e10c89217e2fa85e70cd521162f985e50cd5175e2f485e10c85174620181692b8a098e380837c84c350ec0f5425f90be098a12dc403080a2ba418f8aea8493372c2028261049236446d09685059a2bb2124c2611b9610042028d4304be5a1432d82e5058e32cc1248361068e55aa124cd430066006c62d82690592092441688350fea175c6f8825b0ba206ac3dec01b001605422e8cd430066101420096852ac2394c04480bb01ea03ec7388c6c8643186c31d425b880a1004b4295611ca6022420583d118b608fc10784031a0645ec0dc811b0fae096c531425f9a860b241308401080a17446d095610cb60b9472982c71966102c0448cb30066006c6e58c5b04d2175c6f88347064209243de882d000620e412f45d78802100c19a43219966372c2008405068e2d0462d826900660d1c1248321278231b42eb80f51ce1175e4188857063117466a183d10802101414f82e9014a05dc6f883ab068e2d02130cdcb18b638b4b448da12d0a0984636804d04e6361416482e71966571c9618d4284c3372c71696892d0a36842028e6304c2350c1658aec84c35a24b428da118b60b241738cb31a865724ad6803304d2394c2eb892900a621144218e4f258e20b4312929d0ba2181caf182611cd255ac39c836b1c1d398e6e58e2d2d125a146d08c5b1cc609d46c282c905ce32cc6a195ad006638242eb882d1062014c42188571c9e24a4729831901ea5742ab8ce71197136167168d851b9638b4b449685080a36841678d43054e39a4ab88d0306ca2ba2ab8c4010806101457494632ae136162008cb31b0a0212b44c2e31b215726ab180a51a86572401995ad18b6372c2eb80532d0e393a2ebcda118b65a1413485d6ad0f124497153d58c164f52b42cc5b05da3682341d2ab1ab504863418120a7534ea47bc81bd1f8d0ca630d836b04f218f447b883910b6099400183288483090404387d6ad070e1c4e6568185da4b0a65bc607196e27a2226c7c70899482608e84df0d4a12da83cd20920fa136c83c520989ce1374904567f8c2654ba961c0870baf175c2e985d1055f4b0c15745d7a53a1a7441685d710860aba599c603050e35fca108b328d3b1a7494e548b833a08dc2c681eea7bf4ce40cd936303de010ca26456d8ada522c9ef854691a7234c463567d828208c40c0567b8dbe1b5c2fd5679880a1a2c3df5677846a031c0f856758c4a1112b32c58b02a906960d29664abdb00f4af6567389fe30a2b38c7570bf611b42ae566f8d5a1abc695566d834e59ae3af83caacd31894a9e56679c722ed2b17c4130c2258bab32c1a10049598e01f93aaacc3086c293565b8c4a149a9f7c1a727dd596625d858f19fd1d5e3ab875b0bf54f2e17393caacaf181c26b876506c227a238ac4d30e294df6302937cac9f1964b24c09f08ed59162d785ab0b5230942948c1eac77003c01081529a1b002c68656378c461c0c2fd56358a3213b42a58d610be21322b00d6011a8958c632b86590aad58be32c85faac2f13bc9ec56138b5e16ac047865308d558262f4866eac0b146474056019c1237329e5c043279557e61b28cd08b4f046c1b585a6a6fb136c20f937d2bdf16ac2d686a5096107960f293a0abdb025c01255438b5e16b4aa1421f850a087aaeed37d2b9716ac2d6811d096557060958024ab5f013c21b53cb83c64f2a152c6090549467e0148072a3331b5436d8840a203) (q (ReplayFast.packedGroup 6 0x17942f980a520ae0f144c98d7d1306253c2b88101878a264c6be8983003207ec4b0849f090900664bd801912fe150408081fb2536103c20c91d0803315042b489850202050c4c68019081e10442978e7b1322348493c897a8a830f144c98569130a04049268983028607ec4b0898d0cfe251c06c83ff0032104c2b5897f0a5e14a44c88d2112f6252c73d898122ce1f24318806b045e05942a08f648203050c052898d128e07ec4b0856102021ed44c24143928e0f144c98569130a050c2fb8599108917de0fd929b21650eae4ba85f70046103c209847f0902466c91e83ab067647f20a1c3c5132615a44c28d7d130607ec94d8413082a050c7e6853f1f9d050e2b48985020207ec94d8fd082030f144c98d7d130607ec94d8961128e03642b085990b2a253c4bf822b032204043fc881b0386050c4b248458166253a2b4c947046607ec4b0898d0cfe4a6c364448592fa365422f88ad114a12122a4c3090fd10f163b0884483f721144c681fb1306493420984150b1e25fc2b093ef12ea0f144a7907d130a08b42e088e3103615244b241fb931a45344be845f20fa249c3c483c5129e26142b4822d0bca17cc33e87cd0b8219bc0fd88e312ea22941598485014a0ba2493c3c5129e41f44c2914d12fa25ec22f8569045a16f447088d1081e1044209926324ea249c22787972b9a263283ec3c5129e45344be840f0822104c6be898308be15c42e2926324ea45dc4bd4d7d8b16493243dc97f296a259242ac2310b810f168ae8413108a164c4c1907d07da08d40638d9f00c20b248a6897d01ea0bac00c840f131a117c33e8d7d130a16644bd82ab270a4da4133831910aa0f1441793590ad625fc2978529132221ec4c05359881e104c931913b08364a726bed14d12fa41f4422898d0cfa1f346be507d8bca17cc3374ee9aa6641f276ecedd050e3ba2926c413082a33fa247c74b091d469617182fea3474f4ca1b8926a2ef10648b9c42d12fe14a44c051678822105437b86f512e21a8c4c04d7da29a25f420a85b31afa260c4ba856503f54576252914d8d1a104420980f1093944d6109820b03dd438e91a84551e7d433639b8ce4a167103c20982aaa0af031c337489b81e2226a823d24108fa493235bc6b7099137ee9fe8dfb03d93e061cb8a32849b093402c8f8095c70b8c0f9434986920d8483e4349869240fc1a5902c86930d241b1910a8ac7158c5715003876233d41804fad8efe1ddc3df4fa7846228ba7c0c3b119ea3d6618080e5010136ae2488cb8849b093404049f3ab3e133a4edc3e7274909366d5824d13b62aec4fd90a300c210ac3e5823113e6502272ec6290e1654f26d5c24d00c210ac6d589db1eb22aec8518aaf1cba2ae27acc49f156d39763188e5c9b572a344edcdab13b53976a0d934094ef15942be857514ed36ae1268625271d09369ea824c891f15fc116935285e314b435c424d891e0e0c12689db0d42043c02c93071cba01849bf874100fe48cca56803f05e20ba46d587bf2d3e1de433585df0bc64ed4a9e849f2d46262a178c05900fe00fca5682f11b57021423e8248891f276c2158dab0d7227ec2969467131509364ed824d085627ec6d586b9091e14b44c5448f84622ae4b018a8d155e2384455848e9b57276c4fd90a300c210ac24f898b046236ac55c960311ca225422b8f589b57127c35080590896177c2f4866b16b71f3c3a286dd0a650f161e28f9b006a44a21e2c0330076400a126c05925ae3eb4b5489db049a5aa40878f9b1f4e32fc1c1805900fe00fc7c0873b0e82406417883651f720bb4545424d93b62d6c1268383021e529c1e2874105e10f16200937f05c656aa178d4a7048a1a84085811300b24c1c72e80610f7e198c17882c3058e0f14b4e89fb044a057489a898b093e4ed433546a18c521bfca9e42f18cc60eec163424d821e01649838e5d00fe52b401f870f01ea428c9bf89fb05d20f4454682f118b6459c82390cd229a093430480870e761d0439788351066120420c91770f7e1fd447f917306ca1b4c3a380bb0b8a08a49a9898a85e30ffc387861b05e20bb46d590e3233636b482b8e090c061cec3a0872f106620bc8d287bf11fe1f7424084e706ca1b4c3a386390d9e1f143b686a126b12d6e4ed80f500b245d489e807f294e52b401f926521660a94304883510621fd442b95d523462d6c002949305c6493c340841921452d6e05d81b922da493a4edc9db2d522d6a50fd15d143e5722b54c059092211242f494a708e93eb6013807e93b7043c4ed8fad08fa432a7d6c05929593e2e8658b5b08fa276e7c5826913b53e2e7d682811f153a0e240847d1d055a9e2a88510ad4b2a349a08aaea8cf08c455c8a8d155e580ca339340ad4727ec9bf8383226a058c5519101073a37c419d83c1076e0ba2636ceef18d95a861c38aa2ad3f195432b87bead375a6c9bf569d8eaa1044a1287bf0c5244daacac5df2b294fde30493f6ad3726e4b4cd40f28bd1136363844cad2b5a545c0569793f60c5c4cf5695938e0c5c54b5357a6ae17ec32d82fe889b15dc22656938caa196c9e7557f876258a4abf46e58bc21b92b48cbad145e0e1c5c0568f8daa1b6c2fd53f780764fdc20f568d87624b32b45c31715615a161f08bc4ad071eb417e562385860afc33183caac3b5a0c604516fa2de1b42af3cb53061a) (ReplayFast.packedGroup 6 0x2ddc5b3812116f5024e049961aa3531ecc3d28744a34708f49d7481d845e01ac9df881ca3430fb40f9483f8c4e54aa2a3c61f00a60bb421e883f0bb912be2a384ae802300449ab519b80225a3a43ac01110e9041600881049a8700446a15199802259ea8c0c0112bd944de0089136a2ef0044b38475780221d5a8b9c0112c6d069600881a484c300441304851802221428b3c01128794576008943aa2af0044a69514d80224fca867c01123312db60088b6ca1970044a2150c38022597a420c011108134060088d00a1670044a6d4df9802237e2843c011263941f60089452a0af00449f549438022250a828c011267940a600892d4a01b004499641f5802207d206ac01101a93f0600892b48ceb004433a46ed80221bb2012c011004917ee00885fa9eef3ddc1b28fc09f233e447d14fcd80224b7c331967a9b0b36148754fb393d6099c8be4d83806e25ee353897a8433085c10c46498bce17bc32447e9845a1fa24b9c97312a90d261e883488423316c1084ce384d2338a152c03b05492e9630693ac92cb25945d24c558bf2360a4c8c19f1321008e01d802298a7314c62a4d9b8066366a576c60915d9087e301821e9f5f140ca9d4e1f80220bac4af939a919b05944664829845a20a23e3c7c71c3d22a611888a88cbf197c9794d838e0a360a5efc3e128d5220e114888281531abc054496585062f7a3c6c583210d09de3da90c321da09dc77342f58f8e500a0cac19505e901ee4af8945061e262200ecf3b00f61e3400e494d9f5e0b447c741cb816a4c9203dc1cb0bce17bc323807a8397091c4b185e70bde072c32187370e864a520e5c017001e072a03dc955002e003c03d89ea838b01f414c401d929a00740e289649a4300840078150838b007469081c50bce17bc0878f4f0c8534866908955003a071408782969a43217c1238245271640346904ecb8bce17bc3234d2192e6099c2f385ef1d9525ce7d9895e803b256c42f801d048e09149c58d2112e5263e4c78fcd12dd40364b983d512c53fde6f885389a430f646904fd1805a4f027e6c247073607ea765c6471d953ece18689889ecf4c0c1f74edd9be214da75acedd1d6a3aca7b2c52f074d3d3e2f385ef0c8e234e3a182928a8f234c2a3495f92be216642c947c9e7717d42f3866e9a4309146908d7d1b2b3e5416790dc9afb0b2c16c8fb29a430914a4d4c59a4ae44841a791f8975f091c12283e92715282e3a9878a93ab147c225478d818e07123b8c2370b2e07b23b7c7710f1a1dba246c42d11562314246879b2705264eb468efc93230cb41e7498d8d1a58a2230d34708c253924c2c7270e661efa065d58f021e4bbc02b80550195260e304860121f1260637e862a92ff09ec867497da35247224bdc34f220525d69d4939692e30f6c5c24965975e0712497c92f25b525862af85590ea616922a2c1b90a8925760b8870b2a8125665f5968b13a9253eb4b8a2e9297252c7a284532485252e228844f1e9d251e302841e924f1f3425c48f188a6486a191cc6d064612fa468c235121922b67f7844f1fcd21ee82490cb04ea282a432cf3b089e3d02422c45108aa48a2257c6f9095d1fe62e282aa8fd315e4a5a47cb9e1e14ca3dacce318b11d363d6878a8def11548d045f78e020dfa1b7c2310f961bdc0b1836e8be748747f645e58f561e2a2b4d26f201211fc9324549845e21922a0cff308f63fda257c4af10e512e61189388890b08d40638d9e88bf0f747b34413a05241441a7905a86e30dc420942ef85de420a20ac391072e2e0a209d18121da0b4c7e24411894212ac207c0e709390f1623e9250820701a408143aba40e3f8423e9200843308643df43998c1255a20fdc70106f506162d685ab097105663878398800f001c451846a828708f40198089283d040601992c28047182494e401f8c3e061200cca1f22ad00460808985003e253c116897b03f62584011840f002215f42de88e11156050c4c18d9512fa259400c83ab12fe167c0ac84192c550066208801901ce104c24e8677131a04044c2801f129e08b44bd81fb1322214c032895887570f144c98019082204044c2801f129e08b42be85bd11c222ac0fd89610286260c6ca897d01ce104c24e8965131a1f3433b87b3254e239c48386dd0fd21a544ac862d0e8a0e6c4a5938d12e1050e0808985003e253c116857d0b7a238c40d83c51326104c20a93ef249a163c43d8974803f04044c283c5132607ec4b084130b26260c4c6867f0aca007c2a4895c803f07ec4b083ff082200641d5897d131a19fc08089850f9a104c1e289930b26260c2b285bb11c216a4073849d003e25d43a688f122ce26443d683ed2c0e0f144c983ed0032031c0fd83ab12fa039c2088413093a007c4ba8593130604044c28565131a1f342dd88e111a21ecc0118011082a25fc2a389810a4e084c0ab8e3e803f08d4011801f0be60044a1a81430586166c063815713b50eae08084890941050e00f85f3286a0fac0cd9677058504064bd83c5132635f44c1801903f625842088413093e26344be867f01be117c6ca88ad1156229448081010286253c2b891a30f1a120c34a8419089e25fc2ca92748287050c1e289931afa260c0fd89610bca007c2f98327058e25d4337910907da0eaa080c3c5132635f44c1845f028610442098101201a15ac8b941438032)))) (q (q (ReplayFast.packedGroup 6 0x182c1648cf71af9088e6e582d705b635bc71d8ff504460b3487394ad1dc9088e6e582d705b635bc71d8ff5060e03d48918eed21ba088c8644dcb85b6043c18342db860e0b5c1648f0d1afa524c0058f132a3a372c16d8eb3295a3e5a789c2d71b960b6c1648d7d2926002ca8e8f971b22026404e8113044a196ca7a844f29423e626e5c2c905ae35f4a49800b1e25365629084469afb365416682db1f190c1e18382d7059235f46b78e3b1fea372c8c982cd21ce11547725193a24611547764dcb9ce239126bec2d705923c346be8dcb059a0b6c7c68eb329261154005951d1f2d372e16b82c91f2a3bb4167845521ba446c6e594929afb0b5c1648d7d05ae0b247ca82cf28d643727fad11b059a437a786d12305b63e826bec2cd05b651ac7c642d79fea0b2c16b8d851afa35bc71d919125ae0a4478694f508a2464c86dc7430c4a578a6bec60b05ae0b2467b8d7c9feb0b2c16b8ff51ade465c71d919121b6043ca568f0ca1b73fd416582d71ade38ec8cb9191060e113c22a91931e1a016486d4ff5a8860b5c16c8ff51ff952b622a829706093fd616b82d9059235f4a49800b2a3a3fcc04e80990cb632b4a7a844f08aa3fd475d8113044a5286a6585df0cdd510e16b82d9059235f4a49800b2a3a3fcc7fe830708aa39c475d4d85a88635bc6c25473ab9e34026c2d443059251cca49800b1b0a3c4e7ca92632a3a3c4aa39d47305264b5aa39d4431ade0b24a2194732933182c67b54738592510c6c282d92926002c7fe8295049a0c147fa844f2a3a3fcaa35ce71292544961ae9124a8874b5c14994bb2886361486e82cf021e3e52a21d2d7052652ec6c2810f1af9436e73d8d7c9b0b0b5c16682db1b0a3e34a5d92d7288634c416490db0c1618fc337865528cf195c9695443a886515630582c928a758243215443a5ae52ec16682d71b0a0b6c7c690db821e0a72067d3a9019d3616164865b25ae3614337864105293a7616486709b0b35bc164865b05b6361416b8e9d21b619baa1ece710539436e30586111f421c5c7d14d859b0a0b5c16682db21b635bc7c9518d825200926c2d10d05960b648c68d6f1fc5320e6418d84a87708d40cd81eca86f0d641ae90faa18702748615425825a05ca98dc5f706fe188c3214c8386ca4c6a4a4c607006e320a185c30b1291507e0968224a83742bc1b29138a82b1ad419c45558aaa0862a04c35f06c241baa03c1a3033e0092a01c60b2a5d43fe77490ff206100463098010a7e70ecc97d53ed8f7e16c498353eb88aa0a1c5c746498d4a19229a2c03103764ba295dc5ff257542ee1df82249c070d4470148df89ce237c9a289469c9707341124def9c960d3c6f750a1807e4b3a40ac81527d642ec27090a0a7d7135426b90a6902b205485f53d3813a08929e8c22522ba4b3a675cfd31f9211542278eb722c63f2a2d8c5b119d520fe2d8883ea4eb16c493a40cb8b62032a7e6c5b11f9926162d88984a79b16c4a8353c18b625a7a4f9c5b113e53eb62d88fac9a0716c468153bf8b625152968c5b125a1094e2d8825281a716c406953af8b6259e2341c5b10d0517462d885d0987b16c461e53ad8b6253f29d4c5b12c214e962d8959ea73716c4aa853978b6254da9c7c5b1279944062d8910099af16c466b4d518b6235426f6c5b11bd91ad62d886b4a71316c4a4c53838b625282843c5b1210d4da62d894b0a0fb16c483e53598b625092995c5b126554cee2d8933aa0a316c482852df8b624b7a969c5b125a54b3e2d892cea55716c495547bf8b621efa112c5b104494cce2d8959f26654d5e2d881cd259d4d262d88ceb08914d1e3598380a67b17ac2f186468bf31a942fc425f881608fc047825ea65b17ac3744c818c223202375c4ff0dd54c9627f859ca60730240a08718a5f30024a0352f38e6e523a977c5011ab546260168283196d45fe1c38baaa2df2ab41c88a229ae300fc0a844799ae211e282ec03322052c36303834f16192d5e01b8b568973059425c45b78be2178c33745b18b6216dc2504fc38c2619ba7d9c0092b6d362e26786af0e9e1e2a5ccc4010b621f443aa883e931f108c210800925f115362a696a690e71be4439496f852a02024a2c35d02f2362a324c11d09ba12d22fcc6090076136c8b745f58af615bc5cc4017802e258a185c395070e263a0e2c36520e1005e00b894480f737c41d0401780f6071400b800f00fa0c2c2fc8949003a091c01085e7048a003c32490fb21d60d44815815103c6079c7c790f70bea120487845f5803a179c2fa843107da19ba324c06b0c92462498d815102ae078c2698fd505a64fdc28291d48c9301ac1a7836522fe41740a8815703c6134c7e182d327ee4af48d545f980d22522185c24725dd07164a285f925e6071418545f9803a17e432481c52691192612389551f66192439c81fb260625ba0e2c017001e1cec39b81c4a63b14b42255303a7da257a979c01d0bf24d22977cee728e63c6296dd06f20ba0d3c815430b92be0c2c4aa52d5842e083caa352c38c2257fa95ac60d0dd533ae02e8ceaa54f1f349e8529b8af6170293cc1a7282949d683e81eca4cb45740f652638142199416150ffa24a0d4487f524d81de0092298d4a30229025604a8530a453181c1ad828518be53e412545ef823a12da02fc5ef0c4a017c01243bd877a0fca090cb4316ea) (q (ReplayFast.packedGroup 6 0x234466894d05ba0b5486b494d811a2532165c2c91b220b2a466c08d293521ae3bc86570ce505ce37f81728c3b07a430e42cb811a365ca4e8c9c811b023416482cb0c1621ac86442cb85920b2caf9486b811a0b24a4c46f9813a4eda32fc705070114569cd93da8597023416482cb25ae5a4c8a843078c160c1a234c09709390b3662e8c6d08d250b462e8c6d08a211a2165c08d0a2a0b2432f82cd0c161cac39e9525059617f232fc5152be2023430582230592156c395873d0bfb4f04337455b8c16578c72c87810ef24eb228ac10f011a234c16640938086024a182c60b28a50b36a2a808c829705e40a5408d8592023416683112c220c12184d4b504a50c16166808d2b92093411194a722da0c2418243bb9d4211ec744431b9cea11ec73642d9a5f251ba165c2c91b220b2a167c58714dd0b2e16c82cb059e0cfa16ccd3105b23262184d5c92a3e3e62166c2c9011a57cc14a808d1d3a53d4ae4807916b20e6c1668239093e57241648223011a14bc29684230d723e641dd8d910cbe52b2183d3c10cd90b3674e839b07060234af582cd06122622166c08d1d3a0c1c1cd83832bd6572403c8b5900c2088c164873b0612044c085951d25fa0b342998bb317fe2fd45d68fa729723bec37c88cd101a2044603886b118a23943bc96210a2a16f45e084ad0aca2db42ad8bfa859b3a7439d95c90592088c03c808d0a560b347df900721960facaa7940b1ab64efc09585fd0636138426d8e92a00f0b24111808307de401c2008b6d21553efe03c83f707e2432c0f68401277d2d66ae4810f1f7d2d2605e916686135724030808d06122d64ae18b488777198c1dd4fbf811a52ea7dbc75f29b13a7604682c92be63a7414a4f999f7e0c6c2278f989d3b088c74e87790f0a1e04ae482c9281e0234a7a83070742100c3df83770e1639741ba951f2b92088c19185390472042c85081cf04493e667cc82cb05b23edab08c10f2b91581e30886e50cd9580e0cf8225025a0f3a32fd4930cbe54ae009952aa1cf147c29c4fb595da31b218dc31b05960b647da43bb87760b027dfd0e705960b647df55ff97ae2dd43618bd4abe3083c1108114abdb16c422553a9a1fa4ea40d455d5846a07b2ae4c08d052e4b5aa50c7ab076e0e02166c2cd17d5168e27e85a2a1fb04440848224860f52845c042cd86122d4a046c08d060e0b2416689b89d7f1c143df4ebda23243f41a8902e8de73af475f84550de516862d285a109da4fbaadbc5cb0f7d43863e79100811b0b241838cf713720234a2f50df854651a2804c70b0a7140062be8a3e9d7b400480484531d790c6e18d90de9f333e6416790e0ab6756cc89684e5226156ce27184e72291567e2718814ab1320542739380aa672dfc8bfd17f145941e6636936d102a0d3483c549f8cae1d642fd4851801221422dac5b50e0e17eaa21c5f105891f2e3e5853a889b08c4226541f9742144428d8538a4b71154229925b24c2135c92e4c019756510c60050ab8a3a0892803d36d102a0b64855900720154fee2e685c50a5253f2291c5370b9a148c11253dba74a144293ed19b23514046808900b08a23b1a855c4dd09ce407a852d3a51dbf4da49b54ed984624f6a76bc83f08911c2638490a51dbe114485547098e1211542278ed88e133b5c229909c8e0b1c2438285fa8cc319843df51118a56340a861d27d21a9400e861941e8e6b1ca439a87be9eef443c88b844f22210c1e14a82972a3e0a5ca99822305925624801839b293e3a743bc87890f0a0c1c02a805927f60bec1f583b325f20c8a183d49f0762088c164807d1cf6003401f959f22c60c8c98a8335060e0ecc7bb559f880a52b2ac4c2970592503c17e82232a8e0ecc1dd830101da517ca99840500fa00fc74e87810f0a1efc1d0949f1cba0c8aab4c03d01295546636846908aa12faaa3d5c705f954de32d85faaa670b248018cb0aa57006c0b950e7a1ce0b3c7d055078282061a803c4e5200d3dde16582d91eed53f611285371a0605cc9b48510a9b7148c29c54d3a712076c0e78f4687730ee404e8e66a96b0ee411254b18ef21e043df54ad8e5e1d043df54a186122d0a16bcffd05ae3fcaa35cb7517460e1c5115443871e28b2987cf37242211449094fe79d723f942288fe6a60b4b44af15249813203ca91dce390a713c562238e250a424c3c1124f118dda42cc0514c6b849231ac22a8e46937700745b683cc8def26ec78a86f71e213c5622784511e294866339874f0bf53bb68ab8744935702e405a89aa9297252c776923aa01f403c7f743298e2e17fc19451978f161eac8c9c62b01a944763808744a1bb25842cf4851802a2142864d3dd05f9083610a820d03dd077e3d587a10e8907560ef81d504490c1e9b68306a0070394164940f06013fd602c90029f1b1eb45d2878a9e8f05cc1124f138c2257c2786c11d2b113bb692484551e8d3aee11b95b29b9748641b2907e85af115475d422385ae196c11182c91b96039498283009dcb0ccc2fd4dcba8fa088a6c2c6431afb455c8284b718b6e0ce2183c51129790b6e3bd939a85af088c16482cd28f2088a166d693260a4f3a111c2231b0a4b5c14894f505ae182c5b882cd05b635bc71d8ee51fea114418390e096e3088c3058d8525ae0a44a7a82d71dda0b6c6b78e3b1fea114488e83078c4a2dc216dc2d70446) (ReplayFast.packedGroup 6 0x3e9487591e121ea11f48aa430d97020c345a1514d8f9e1d1264bd495192e45328d3d0ed20be0d348d356e78dba5212330d5cf2735197632e8660adcb503c9e7937e90f7133443d4bdf97a22dd45eb8a2317be299ab71c13d030d5aa620196a8a99b41948ed83632381132e2a584ca9ef3533401c80351ef15b8626993f695431cec372c6e52909123e550848f147950dea1b902b06b641bab6fc36321f55b763c29484adb7503c428937e93b708d44ed56cfad9e43e2b54d6a907015b66a249484aaa72c348d34393872627ecaa98abaadaf539c17456d580a60bb4080515584de4552b69d05129620072b54c03f2d523c5a4c4c98921dd19163229150ada30e4451356cfa0da0d948f756cd8f06581ab65c4030e024f0296dcc8325b55b0690e8fe49ddb19a4776525987623192929c03b2d81490e5878e4e980b18dc8f18c04a2474264891925924a6490c48b88bd0c915b268f18ab8992f525464b84e3251d3b3e24f8eceaab31244aac8e24ad8f1f3c3c556c5a95e055275fc4031d7d43d67c790f108fa43d2b61d57f2d69454e8a98a70aa372ae4a8d8c04961f17a42f08646955f2acc5878aaeabcf579c55856c1806600dc7bf56bf8c6a2faab5ec4a119120ec4b21849cad77066c9c04b5798b63794124940d16ae34d2b5cc059260d5ade250849d2d6b3224b369560ad671ecc3d686bd10815ac68e4906109ce46fab57d36b0e41150e0438542ad5b2ac45d3838b144d5aae3098505084d5aa611a907cad4f1c9c39993c129095a8e32d94848de34ffca2386f0a847196c7274b578c3609bc5ab942300663de2b04c2cb29622332a83c60b0c8e17a48a84987930e4542964d2c92a2943ae87591d2a99b3f240189062a9931d54ad55213a426485c22792109f333e6455651e38c6a18c455d5153947e0c3452a514da4e6139493745fd8c221dec2fe50eba2a609bc87848df91be43aa894c5df2c113f56382914c9f3747548f1847d1fa93e5e7cd9129225a11fc7cb512988f611f47cf4f9b9f3644a4240913aa227444c7c9847d221d46d68da8fc508fa46c2a60c20b03d5004642c8010a3130d6c8c4494589be25121b7c38f06dd0406169810084c30074130413f845204fa9e1c2911d9925364a693c2a7bf0e54a8348df8072237a9a3c6bb268d23ce04688f290eb178443a494390b2250a16fc08d05bd0c66046831884d709aca6643b980765322152c08d05490c5617183b8800f102c00341cb862a072a0a1c40b02854e3e3e494c09e9f0fac9ef413f82ca04fa3b5cf4f1965151601b85448adb0f542b643d787ae1daa4c3c655271d088e1118986a09f40ac82782d31ef12d5e30d8b56ad3f0d7c1b0908ca0ef41dc5404ee5833e3b92b4ed06321e20d348d55697a3aa43c41b290629b0747548d590f11b06418ab47d44f1da15a2e0c79476a20f0d841a59106945b28b45bf8391156d0df61be94511f815a16511813d14cd49b626c959f24d945be8b78b74acf748cc17483c11879568635d95a125f559e6ad580e12c794536a28914cace30e545f6565fa442489c2288f3eac9349c493d84511ee13b9600e8ee5079909c6098822484d7316c13582711a695336a668c5aac6f067c87e504b8036068c825562b81c20b1a56dcadb146529be5378b7f07aa2efa683c3351a0e0cdab10cb6d27011c6e3e186c30e353b9615d8ee5079525c64b88b6ea9c7538cb425589803a0ae41e583330dd94e0604e82c6a4d34e04ac492691029586e9b489f2999b092474180848e073a0c66644bd8e0612f410e8526ac23113c91a55eb8226042c11245b58b6a1efaae4c5931671320e09b8c82aaeb0a5c1ce53c3a7862c8a247c3db091d4e469c88334a9eb106412454d9806a55d2a10d42100453c063da90ed1dd609cc8634ce394061c241af894a8f6b1ed4671827f04fa3c02a66cdc304d234eaa5dc0bd01860092a5cc3b7187952d6a8f8cb923c12c9657e832316493d9e7b383f6a0ef41dc590549b9a32526aa4ecd13029e4652a4dd4d50889515658a8a0500de2a028bac28704da45d27cccf9914454616046945505a23c2e8c284551e15515687884551dcd514ea539492a85b11f48e153db803a07c40f9803f22b94ede0d28558a5af44847a6828724a943967cf82d521c93ef616e82d11f792916a668a44a32b084c0518fc0a2cf253452b4a478aca15f452343d987b2295a1cbc57b072d0f261e6819f282a0f227fdd1951ff60b4c89041c7838e02123afc75f21ad3b462018fc1004a089409883808bf33fcc7ff8ff90bf23e525d8c1a52c912a9600d8cb893fb27f45648aa515322b1456081631da12b6e55e838b17610a9e30882a715b53d1e4f58aac95b721ac39a4a49a6563d1a20acadb0ae229221cbc58714910e4e20a8397072628c21cbc39717051c1e383862aa1af15742af84ed26d50e5e1cb8a10a19346c48da847b237142ae65c82aa9f4b3e947c750078f120aaa7e5c401044901c601680709f7f54243a2495d92ba14e2779c5030dcd34be6978ef2928b00ac4a24fa786b62e3a7ccc39717a93a7630a92bc857f0afca9582529b2b16c46ca82249d27077c78793969cdb0e9c91d4bff880605c485d92f097f7471c78e8455237d2ece8f591b90e2e47b25d6c24918c211546f24b599fa63f242278fca931341841b291c8929b0f741ef8a74919b))) (q (ReplayFast.packedGroup 6 0x197615b85c50b9602042df80d3049a02341b486df074e197429683d7155a2ac464b87c724a6180c94e882d107227e4266832310f527e6934881520921394acf801f24c121ee18689f51dfa57f45718a3c8dbf0bbc88e85368cbb0adc2e294a70b7e034c12683a70a5a197459595e72afe3e2a32ecbcb16ea21ec36f43d7a81e517c9bf42b78b7e0204069824d0a6648cc29d82b727861cdc99e82ef0672285caf3830d2146106463642ef96b64bc215bc5bf0a7614cc069824d152a1cec71c82b72bce0c34851801913f619740a082ee856f16fc29d8081152a1cec2998e3922fa034c1268efd2d320acc15b801928be1a2c93e8a9713fa3134b568ab715b619741eb89f8989b0bbc558814113f527f68b789fc842308446b14a958b7e14cc0698a952146034c18685bf2bce0204126832316b60e7498a80190ba22d525adc40302e2360c3514a958b7e14ec0408a95073a46a4a2f4b2b992e0a043e34a95880a16fc29d8ba10a660204089810b01a609340b886a32bd656849788741291a15523e3d5b3206a113c81946f196f20c8c5e546df897e0a0413a90268b7f2cac29785be8daf215c18c45d18cba27ea2dfcb2b0f8e1b749218b2b0f8e1b742e885bf01a6018436b898b061a287c9ca89fb0a56197437846d78f8e2cac36b86df01a602044b9810b1bf11f1e2e88b2b010216fc089810b01a6529c91987c7142e4dfc4c5830d0a561cac54a8b5708020fa45248a1b25292d5e9bf95ab07da454c4eb8789296209ac2be89fb0cba388254ad2430f8d285e1d884a08f8f2cac2df92330ba2034c040810b049a46a429587c72146285c1864a198f6e1ea43a24a1786464c5419c83350a22178c37d84011f5a28623e3cb2b0b7e46a47ac45d181a62cac04085bf12e6044c08584030ba21f1c36f86d7142e1cc432392ed03f637e46a88d53152a4dfa50bcb2b0f8e1b7404080d30b7e1c040858061142e262c186939509fe287c1bf89fb02ba344c861813d22a52a561db967a942f034c36b86df12e637e23e3c0d3049a02040858b2b294e12843e3873d13ae285c24e47c781a62cac2df84a10a561c040308b5b0e8a1f0450f837f076227ec54b815d13164ffc861835506ba1f1c55e448f952a123c54e45bfa466529c59587430a561cec04080d30b7e0e72507d0d921d116fe2508403049a0ec49bf90a3061a0c8c1b98b572bd6144450d83b503ae16fc5074a1bab560efc1744a0f876a075c1f949ef86460c32232ca1b13de11945074c0590821272186c30d152d2cae04083a7294e2cac24f85c517ff0e4c65c85f3a43a17ccb60847b1fd12e2660296c89657034c12683a716560e4c32584a117fe3ddc5c483b1143e27ec54b82ef06be04f490983ed22a50bbe177908a97130e9c32580d3049a0e4c0408b2b094214e45c480610762262c50f939513f6511c5514b898226042c20192f102e21a8c5c486bb2bd655741744bff8942034c1d890a297132ffc0d94b2bad36034a594ca83165618cc5944b5786e64bec62781a72bd519761c896a08c6f18449e087730cd9153670482812add0d4681b913f06a24412238c08d05024fda069d4a701a5068e1c081a31aa5096632e847081a7034c9198081022645f465e92ef04b241f464e8b8904910966069803f246635c40ab854d0a5e020412c810b00fe01640ce89d70c6d096606992331ae20204085803f00fe09642a6815700b214bc279850725de077c8d48d2b0c6f12846b9849c8a9b034c91982591ae20204089803f00fe0e4c6e18fc5265607448dc84812a3e46c212cc0d3007e48cc0ab92ef1ae20204085811300fe015c9c1917d074e0e743808741289e5aa46268ca1039e1eb42f885e311ae19aa069d51f0c6e034c39d923322fa1ccc39b854d2db21e0c3c281f312ea2d5cb2982590032290451e84192d392d5eb6c87830ee65b2c88090290d1242aa12cd6ad234e2de2069c54d0c6e0204089810b04b21c7c5bc87211e06171463285330a32034c58789d71ac21272069c71f0e1e46a45ab80d30939096612c839c8aab1554b0d42598806153404082590e423c0c2e2853302e2360c6f842598102100c2a68ecf093e14cc0b895eb04b255646b985530d45096687a82591f360d945bc4ecf98ca42aa6c1d5a12bd515362a680810c6e14ac29786df0dba042c50cc4a12b2a54bcadf953d0939153691986370102042c50c93d50c16191c2f589d7161e1cf429784d30e1e454492184a1059212746b98a170a9a163c19c92d11b0632745c4c4811bbd286650c871f00322a5a50cc39d0c6e14bc3a084a1142e43d412c8f9b06ca3e9454b4a179ae6124c2a691008c933eb415546378c6e50c431b80810a76127c65c90ea8c6f1924a848649142e13fc91996530746192c31b8393234d18de31b91d31dfe3f4a50bc64909fe020476782aa917704c40968fcb066d1926a8f864b17120e8c38f86371fa6474c7bc84d301024784a5a8d730902127ca5785390a26192238fd43721da417c1b291bc8c930e8c31b91d321f247bc83691bb23ce286435286490e3e22ec50b4637970618dc54c863317152e2632580811d9e0aac12c8f9b21ea47842e2836517061c5c31b8b889d9f55646b98ecf197118de31b94c697132a645c58a13171218cc9c79428870b0e441c28a1ca2ab43bc9fb91bea1d70e9c1c991b49f4b) (q (ReplayFast.packedGroup 6 0x181c12894f91619291e802847b2026595c80c49139d1e343c4898e7e882b291c20a4a2b97e212e45154b7d96fe15945be45e58f4617925b4c5190a712d167848898954b10fc3834a9189924dac552960e942719fc33e8a9093933d4c1b08a0282072d145098b8b13922da454c822f020537be1a48b749a7f37bc69f5213a40e11f47f043c5878a3ffa0eec52d074d07460ee81d1044947fe53583d5177547ee25c8ab29ad3002c6b451e78c463eb28f0d33b2759469e2da86d2a32b127428c8960a2e33d8c1369170a3273b741d24cc5998a136c66c517d8c361a728a2c01d0cd244ae06a878aa237446c8fa834f2489441600e866922090f0e11283c3152944163c587ad23251ade3a986b6a01706e481050059fe6402cb2b9004a1c72bb4303860324e51b2660186c9180d12be2b584ae9eab3d548719104a20f0a1c5c947f38de6280c7a986f7010e181c3f94f4da6863d541438f0695cf3d34920845524a92b965738ae49eb74a347ad5105a25644c27add26b09ae49ca7aad1492b1a44b2783d28f24de136c9444b939e0e3d5426b8f5a95a711fc240923c948b53145f74a35972615f452d49e1948a2b4a3c6ca770f1901a651a8ac100d227822bac5750b06297a87fd527212d43ae937902108fa4a1253ec56b0b0629f25cec5f5173943a60ce8558a0e748b41c081f326c6328262cd07318b1438e27084d5228903fe05980fea1b33df423e9092a17742ec19b95cf279942ee1e683c9042a573c56d50ab8db21dcc41f9136a0e7441c8a48347241941c63d587b30f6e16d245dc8bb067141b641f85faa093448481881bb1f293ace759828f1f413d860ec80ce9ea73d847a9926108a649ca81ac7570abd40ce20283111b85409e7a48455249d0e265bc8ba707122fb2626cc4d06ba0d148394c4da1360d0c8fd470da6b231343864fef8a0e33927f4d1d11e4a11448eb4fd38b6208949a480eb00493f369f38ab29f9702649e9470da6b21c32184d12706113e960948c3c9f1718a41c249458e2e17fc4a243f5888a111c2f483f49ef314b422349ab8902438a478d1b110cb3f1424091b8908b23c44228864927b26ac49e4dcb9b962a027bbd66d0b393d669c082c7002602647ac40ef82de03ba7acd1111a19145628a94609d6f3f4c22a8eb688d302442344f2381425b0a4e7cf6f155903be07789ce9e0359045ba4a7394c627c41c78a7291e3488c4788f389dff086c8ca4ecf813608926e5cdcb15793ae628085a49cdb509485d434b86960d8c8384dcb87be2a5a6c1c6d90dc217ea695c1fb070932f603589fa989f3d0c1b28ed2989b0aec2fd4c2f8012112a1c2c3850ba253ea5ffc7830ce12cf62c591b88c6b18d459e4b5b9d6e01447914b578a1a2d5c96f49ad817202d44d645258a4a3b7a56dc0d306711c961228724934b269475c4a1fa52e287c56d91c88e4b3f3439249a59fde0a1c7c947b58aaa089213bc2771e021ed4a8948058e0a0dfa314ce39088a3464314837e8ebb02e405a89a48e1b1d742fd46d38f7e20fc38646cd8da61754366438b900a05121c2c38514220e2c5b347258e621c94828939b2569142630a850896af1ab43ba92b496ab19fc3cf4b2b82620f32571cdcb22192b6e1ad90ee952b034c19d4a1fa52e46ba507c4ff0b4903ce99580f28827104c507834d06ca462a4fecbd50c662f4a0d1c1a31da127e69e08e4e93df27bc896478d8f1a29e24f7d271069e47fa4d1c373076a08920d1c01b034608920bec23102fa17021a4c34921fd21ee3e687c5185d21463bd87731d7d0b7e05c82de83c3084ca6041d783c2075c1124815827a0c3203fc081021e01fa3e3c01d03c658ea2dfc40301a651b2177c5df274d0adeb6f902a84e327ec4d18a2e81a704b413840a98bfa19c203fc0a900fe48cc65e407f81a625cc054803f0102042c08982b70c964cf4a53923300fe35c40ab80570a5e4e0c65082ef0bee1cac25083b113160c345ab924285df0e74396968e856f0204054803f056e127ca5392331ae2055c29785971eca2ffa15bc0a9007e0bbc15b80810226042c054803f01a648cc03f8d7100ae4e0c2df85f70a0e53dc8d495eb10a2073ca4b830c8b7f034c12680a9007e01fc02b80810216044c9198d7127065b6ca53839d080657ac0e7819d2d7a0ba215bc0a9007e0adc177d23302ad0ade05492331ae202040858113007e01fc02b9383074e006428384f30a7239b49848a9728c61edc94a81cf2bd502a6a8f8081056e127ca5380a9161e11d499e864b246616fc06987c7073a171439b852d26d60bba3e3c081056e127ca5380a9161e11d499e864b0b7e044c08580d3080614b476f85c527861cdc177c2ef0dbf2ac432ed269102a139493642ef85de2d5413e936c85df2de4b6885f281530adc2e28081294e127c2df80d301520e7400c8ab1155a10641778cb90ba25b02177c08d10f629fa054c65d056e17142e580812466127c2df81130216034c126840305de1c04296873b01521b7c4f78d530d6250eca6f8ab1155a09649b687c708324b0cb60835306b2423a4f7c73b03f51f1e4fa94c314791b7e040865d01a609342df82ef0e76287a177c537074e0bba32ec2b70b96020491980d3049a19741ce86df0f8e46a450c945f282a27bc55647c78cba0e7415b85c50102529c24f8bfe8dbf19741ce8a1f01a5) (ReplayFast.packedGroup 6 0x448c573865d2d7e158a0afcd19052e0ba432d805b1cc257c400e805f0cd21f3c8ab815f0472474408a830d01c20b1c3aa93ed16c61cec4e4415f8cb6346433491570f9e016c73093792be2017c1c184a101ce2dac7058227142e0c34138898b22a604f42be89230b7a07fc0af816111ca238c408881b2dc651dc0e1806f00ce0f540558a8d1572255c4a98aa90cfe1f5c3aa879f105a343c70495da8dbf0f2c3d696b68ac7158c4f0439fa7c60acca08405b873e1d0c1cf85d71c9e0e7c305805b2c66175c00b83c38ef21e04a12439f80be1b7c1cf8937052e24ba1cfcd19073e0a5c3a0872f0956565464684a50b9a532c24b8499073a47dc880840307853c2650689af0d86277a1dec225077a1efa68cc297074d1b7ea3d805a873f016c171805f0cd2199c3c287890ef21e041f684ab094a4ef41cf852f010614b47a39551099a0a5c4f586de873f005c1cf8937125e0194a12439fa0ce3afc14b839e83bb175c335405b80b61d0c0ee8baf00b53326922924b08a23d420eec05b0e86129425587d10cce016c30580170c8658cc2f586250c46077468c85c5274e1e2cad887550ea60cecaa5849d043633220eec8510741016ea3e84ab00be0a5c49789370b9a172c8ff81dd074e1cbc1ce840300b6343c24c9595191a532c78451ff8956017ca3e8297125e172c2e285cd126e2fec2528499074e14bc39d839d228a100c2f58b9923fe2a54a6a8169226a48b40648156a3ff020c45891ff1e8d50a64e4894aa56b0e84333866908061c1442892b492874ef44a153e5a99e03b40788446a3c3144438c4a21a90247aa4a1c9430bbe553202fca210e86017c5d740918802314c9ce405f80be288430587d101220fb42cc87431f1a190c312862323c24e9c68c80c7094947863a191e09a330fb400e82370b321f449c993a72a96032424e82151cfe07bc0a68d190741024651080911d99499e85a847d1f1147f623f92669fb73f6c23f91fc812328843a18a2101224786a9693d281234784048805f0fa22884305864305ce18942e2810904721e2c3d893e501a64da495585110cba0d245c353e5803a415cb1683a09987299c2b88bce812328843a191e12b620b9c1728a2104ce017c30582c90c8658cc2f5862505fa330c9e992b72b621f4425285c50f161d4caa5849d01224f947818bcb27cf14a4a3051e19442017c3e8860b27ce08e4af891d1093e045407091e10ef24db28f0c60b003a56aca39875523c14f9e510805f0fa2199c305801727ce1de43a19633284b3afc1d053e794420ba49f387390f064f4c12495631d06071a9f3ca2100be182c3a186432c6618949d3c9d324c105b60b68ed080bf288402f93819c9e1d0c2eb4cc3814a0924042833f2dc24a4a5d7c5d71c9d1c3600e870d0131067e08494aa80bf017c7668a2080bf12ac5108cc327020fa45d784010cce182c17280bf018a4d9477e8213042a067c82b805f2c9a419c6c2538199860fa451084ab05d212840739381274e58ccaf18625093a4e3e64494af29bd4e06661840114421d54305877f26d9330e2558cc307da1214063967899872884661938105ce4e9c9c753d38c161dcc3bd93aca74f1ce439f863f22894e3e25084ab0212031405f8a212c66578c312849d2a965b140d0c2130342017a9c0ca21095657c425087432c66578c3128623296202629b6c7432759330e51084ab0c161e243c187770efe4db406280bf014a099c16481090e86182caf193ad0c4a188c10e8249010a0cfc02f812b27ee149c661536dabe20ba49d684a107364cec3468b752c86002c00d833502a20d2204cc3b105d256ac04c9359ad1a558251ad6511db629ba04cc09909390e2e1c580748313062496d45758aea28d270fce1f05f54c36333801d0cd214e4838954122094bb696682e8a56b3eb4882500785ce401a94bc5c50cb94a36a42865b05d14a162739060878b0f1492252739f8e50b48df5271a7060b1a937c5c523ab07c49b19380a3a308e46cf51cfa39e475426b91d093a70ec4a2f84a491db4b344764317955a0c5c4e9526da77a322444d526b968a0aaa934c73b0a6e523c6f8526185d21f442e285cd0f161d343aa95ab2ac2026424e8115094949769de8efd0949494e24982aaa34f262c8d38270a49f2e14937524da67e2e028d3c16512453ed642891a69e8f26bc7818b78824f049c9864bbd94fa43da330c6610dd129f61b093f723a9049e0938a77824a43f2510c2971e8d1e3653b8a7d0f1923e687791c71e3a47046bf804f11f112e65de84b914412e1692e942b1ead0b367da82cc96fb0f441f98fb716fa2e1417a8b7ea47f4ef491ec0e529110c5e18b8bd292874ef44a1949105f548ce270908ea43b426c2719244a3ef0e041ce46bda26e035435e4f5da20a1ddc35e9137108226024efcf5d13bd47d62cd91a097fb299c5fe8b74a323084c1da8380a2bf026c65c4d199ad2055c7e081290701016e201844529364e5c68c84470bd6016c1e1511b86e60dd480cc3c304320892731c40112e1150e014915f232247d491e923f009a150a4b8c97129c6398a802cbd3267e2d42784c3c3070125c64b88e629d1f0f8455e4c39a0f64a7c88d847d078a0d3c8fb4b63929631ac68746c98d922d8c33f8c389cff03ac9264d0fa782419c3df4bf1803a59dc0a7915c8e9b1e943a64b8b864a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x51f495b83c30f5a1cec32482e7141255221e1c6690cce455c38782c9021a1cec1cb410d93025b4a083c68303d502fe02d83c30f6601fc2d0803d05ce00743b380bf021a041c03b819e8ecf0b9c00e805b0f76199c33495491cf6015c02a81d50e9a129439fc6891b0649a41d045a180b601fc1e187a50f66019c2d0807900ee0e843968239097a019424f95cf2cba08e43dd87b302161714768801b0e7e1e141f483ed16ea2a540a892da8e7f0ba498982aa8e5b14ec29c81710d4637c4496930d07d24bea2d0c3c309561684324d2b7094a171492945a1a87e0f0a25ec0e510b201e403b8efd07420ad476844878c061a021e1c3c30fa2019c20a8979079510563e8801d25690f2e33386690ef250921e1c0670a7614e438384ab12f2026604c84bd226d026602d84a1021e044c085849d00fe01dc03c86670cd22ec41e1809905d21d5415c83cb20061bb20d4c66925723c5c35e416d802e56c48c0406780b60164033816d0352189c98e41a982da016c033805903520e7e24f8f78835305b402d806700b206a439d852d0a5e01f4a9e800d007e17acb578bca82db016c02c930702d90e5e62d82491bca34d46f49421257505b602d807f00b6019c25084910956044c08783970736517c5ba873b0556070c0b643978956016c033824d28be0e6c13387cf05921284087811316ea124439d816d0f6209240e1878b1f2e333474183ed27ee020c2798cc4838710043c495b500360cd4977834882db1a843e780590cce19a4687805f29621d547cb93db05d24f347ac8ee88123020c666406780b60244033807f02da016c02c957d260e01e4a2f81c286cf1e24ada805e82db016c02c8e7b094a12443fc406780b6019c03f405f8f12007402f40678956016c04884a10922401c033409180b60934048816d03520bd603c945f2afa070e3e8805903861de424f8ed6838708e402c849f021e042c78a82e88353274c95b419f9da20e820b6c24d22c60ec4032415f8ef642aa048c05b049a0164333866909564c1c03387790f020e844bc8ebe80cf0164983945f021e199c00e82e92c4255f4af585210a71017e3bb877f0b6a20fca9e405b80be019c048860b00b606a4aca866b2b7e0bd4af186572675016e02d815f047202443e881a9038617143a18f8d28be067c05f80c50212182c3b587430c86188c0b642f5849231842288dd0833f57c49e9926082bf02449c08091033e1d0c0af41a9a1b602420cfc0910c16016c9bc81c30942039c0cf87430c8658cc29c8623093a149c17480a1295e35ca0cfc091038618940cf95e28123019c02d805f126e34643a08bad012208e424f852d1ef211149cb8013002a038c2d8959517321d4cb1e81a88123017c0338bad1a321d04397893700b60bd417282e7018e02fc0628111128600745fd8dab052e27ac68783672b2a4e741cf94cb01223f4a1b3c9370942125c5d68fad0ea60d9a17ac05f00ce24dc24382e31286346414b872f0e82016caf88d0f082a39849bc82f5046a58fa17ac3d113d62af43a382f5072e288217ac56105ea2ada2b1ceb71f91121e02d806700be2fec20a89370942039c2488e0b055616844b8441580b657c4033805f1a321cbc49b84a10922125c324439fa73a069c2d08367882a2882048c4012c6d019e02d806701220b9caf88ded0387016c30582e72be206863bc878126d90246033938100ce1d0c048419f8e5a1cfc39c801d0c16016c31280d5033e029417280c71dfa343c042817728d204ac35e419f8e5a1cfcaf882e92676343c34682f92911024602d801d00ce182c32186250c46024405f80c5022204240b6c16d0741057e02d81090c16031405f86430c4a58cc0cf954b034255f430586430c4658cc7d696c4812358cca2f860b0c861894af893d324c2182c32186232c6657c47d682e91cc2189425080e7093a5b1464440679a32016c07a805f0592019c17382e32be24de404881c30472127c8e881152b2a0d9cb1282970de6280c37b815f13d60c94043929d106a1fd405d81ab07e60e74a5094ac83870244033805b052e0b8c1738383247e0e7a0afca030e76438a048c05b00ce0b9caf882e31a32017c33486670f9e1e143bc83ed247e024424f852f0a5a4e5c0418a031ea61c2414b8365061902461e883830942024414b898b061a454c138813d0afa1c248d39329010614ac5fa4091852e125c4b98ebf0739019e68c805b01ea017c164815f05ca031c088810900ce565464681c3093e0a5c29684451296280c0488efd22a61cec2e2852f2bce3b7c20c8583170a3c1a033c05b02be031c1728d1901ea017c16481c30a5e0a5c0338a03090e454caf384190b0617149274487a79e1cec3b34067852e346402d815f038614bc24f87cf018e0b9402f82c91286454caf389eb0b8a10642c1873b1ef245148ce912d1eae45ac87182710092185c03382ed0d39070e0af82e500be12849de82971316016c0639153045a15f468c80a5070627ac2de88e3114a582c24395e70a5609c44c58ab9151a2acc3e6867f1c6211543cf415f80b6017c14b815f038608e424f91d1251a0454aca830d2c4a50a20e1c15f1a320a5c02d838303860e7e18689eb13164e5425080e71c16454c1388e8f2c29070e14b82e900b6398402f82c9090a0e7c4b8894b0e7655149f2852b0a2614640418d6d0ab2) (ReplayFast.packedGroup 6 0x134c0e89155177a53bc53e938321f6089c11b8765200a1b2203dc19f00b606a401082d900f60e6c39081ad0702157e25585c50a5e3d1a1c0c73f064506b695b8b7501e71cfc96d407b833e1ed403d82e30802016c16c80210e4239c41d0876707021ecc3d694e1232252941b987b9035a03cc40b438188020e0428ac4011be23edc29c85370b8a145203dc07b0f6a100402d82d9033e06a41c18e7107425524174855f00ca23b41db8df102e2286c3dc81ad26564924aef47b989362294112455faa920ba403087b90a7214dc2e28511095a157c47682e50f720eda476d6cf299a113cb4b47b988021c2c6f883c12b6e12aa1dbc53914ae17144ba407b8f6a016c16c819f04ce008416492b716ea5a5c96d807b094a0edc010840107420cbc1b983750f72126c40b88a58b9a12aa3dcc7bf0ecf172c3ea407b9e024adc3b3807a8f6b016c0cf802107e61ed4aa482e88f6b196c73882c68ecf4a148e4473f991a0ce20cfc19f0e5b0b8c92e419f80b6067c01e82e51c3e3bf4390459792ba165c6468537067637c2319c4e524650cf69239255089e49020cfd25900b60ba415983b110b210140108c8d13a60cf431984a509421eb417c800d002a044c54a93db2c8e067c9b48971069214bc2ab865d172a2e445cb8b8d278a296a390c00d2abd1c3698485368c671a3431984a5056a1bb2383d0e315da44c42ff912e8c673bf4a1f462b8a3a146c3da455f9812283451d836d2a524f5a1ddc3bb089e0c6a1ded5b525550e7e019956c867b0ec419e419f80361ecc17482f9033d0e061ba83b70f7d0bd679182e88353016cb5c802105ea06a402d42f5877a016c02c82f5073e0bd402d805900425654225852b0892532ca9f885f00fe1a843a0870f077a01e4164810f022612441c0855f21964994af5944d0c4e070c5e54627849215d67418cc48abf016caca953f2996016422484910702044c08780e710be01fca2f80bf01220ba4af593c12c410e062ce8c450aea157a17ac05b077a008417a849f2b2a389217ac05b00420ef417a85210a3e016c02c9595191a1124073811307421f542019019070115d63d895ea897b2de44d78720882b100419a43bd80b6016403e803f1cf639c401095950956274c6d5953f08961714294852d0dce197438c82aa8757069481a4367856a387a19ec8ed13190bd6aca953c83530164aca8c8d2db2112c2959482821b0d841a383aa817f0fcc20083bc80f74adc780915480cf30543198c168043016c03f810d07361cec03d80bf00421eec3d687a500ce0e0c089810b035214b429785c50ece127cb6395cf07da020c56d8323024106a6085811300f2018425081a907d20fb49c8964706462dfc5c08b672b8628420d4c68d0216044c08787bb0f5a1e943d986670cd2007417488412c4256245b59643272254ac28e8f5c821b01ec05f805b00fe01e433480210f4a1ecc03383a10e5a08e402f84bd021e042c24f85c519d6573c08686e909e249aa086d3870f761d341f483ed152a591c1918a5703761204831407b817e016c03f8077260e008202fc7b3097a0192010c66900be1cbc02d807f017e01dc010849f1ef20434124852f0e761f3c03385c5220a0fb4041808509023a842278e748043019c03d866900be1cbc02d807f021a092410b862b017e517c03c873b0f9e043c250870d0f120fb417a80210a2254c41918b7f14ae555c5c08b431422113c5aa4021835200846b842f58492087429980830a4e54c4191857516f23a9c2738d1c8133552c174407b80b601fc05f805f07361cec38780670592043c08584a1092201ec200959701321e241f6809109a614aca9e85eb066e070e1248e83083a3e5c66c897b1945026612487b1042e1d84b6395b50386006c97780852a9e00d404c84ed08fa0d9a04cc533232a167a03dc10f00fe517c1cd872f295a52c419e87552b561484a95405f8132017c3e8805b017e019c030849f082a1e141f683cb048e348403d832312ce2e0c4b594b712d9026605f805f00b60bd403f405f817e14ec29c805f0e0e026403dc24700f5017e05f957d00b614e429085190a3e14ec03f807700f2199c334805f296200740af851117e20e8478b838086cf244c71a433d821e199caf594b1003a588417440bf80ce016c03f80bf09560cf41cd873b0a5a14bc1b384a50b9a1714346849b0e9a0fa41f6808327220c8c7a343678c4e54f219ec0bf002e0cf425286670cd21cfa19ec05b017e12ac03f84a50b8a1a34249874d00ca0b9c155424b8d96092a05fc05b00fe019c00b86670cd212ac05f915707361cec296852f067a0434202824928ea106438c433d9ce201649f2953d1cf601f42f58b9906ce003401f833d26d6197438c8649a5b62de205fc4ab0fa2016c00b83cb256a1f4473880170cce19a402c8e7b06ce56d44e983c30ee602fa1e1d4c90f150d9e333866906cd02fe16d8fb480cf02fc32483c300ce1cec3d6805b00fe0e6c3e7849f0ece573c296873b0f761eb411c852f021617145ba8bcb15b61ee4b638f5f20f11d9e77e82e32bed019e05f86490a5e016c03f82670e1e019c33482c90e5e1cec086839704921ec439d870f0b8a2f2cb6383ed0106021464b84811aae153473a4649817e0e0c02d807f073601842d0cba314462f44ae18bd2878702fc02d80170f9e019c03f82670956)) (q (ReplayFast.packedGroup 6 0xf6457c45a18fa2162c5054597971e3fca2afc08d15f1153eb278ecf1ae514567cb824f106623fc275851505ba2b4a28aca470bf113ae7de8ffa895f2bdc57f8afd160212bc57a410d987204347cb44bf8e2e4aea25ec30f13a112e6890835b24ad119e5a1924d16fd119623283f387e6119c892903088cf0d5c1aa903e88cb2b8cb4f911906c640ba217c7a320e1104e951921487e70d641a9835b21350f3e5c9934287972e0c1e4cc4d1bb10f0e506839518110ef60698334876f0104697917122ea01421dac613084a47d21c0d09722420d9492b43518332028a106c1ad066d070e32b840125960f240d6c40306ea4f020d4c5650afa29720cfcd4705fe0834066418780b6061c30983970841061e0c385d71c9e016c30992bd001658cc2108e3b002e12ac4e985950fa20f2c1e14187874e548c02d417d8fa203544344121a58e301a079d1e520d6137c8f6405f80be47aa05fc57709d5017e79290f71666475a02dc05b2786008602d807f00422a8402f407b9dba0e8202fc05b00f6043c0cf81a90042017c05f82e307ce03cc1cd8121030e05f46894187880657ac42f90ca82fb05a42cb41218736100c1e8810b0226043c0308383026e079c0e786832bd605c4090817d0a72127c42f949d08ba06b40c3880d1156070c2338b5c83872d7ca138be2835b28945188a2f296e28a20bec06114462f5c4e18bd482432e0c5ba8381035a127c5bf40f380be02fc1f3802101e6323419b40f380b601ec1d0870f017e0b8c02f81ab0226043c03b807901ea099c0d4802100c20b241c180f30242258c93285c516fe05f4a0e8a1082fb4e549ff8a108243104c25f8c5d18da545447d88fd0fea20dc01194d91f2103ce02d807b0742017c05f83e70216043c03c81a900420184164838303ce073c090817d01e61ec43dd81e70e1e0ed4297950d06a2070a1dac137094212741a8852b09e620ac1da8bf3177e2fe45d5854f18050ed69ca8de3097228ac5198a1d0a9e28a21a8cd692a1a20ac6b940f380b601ec02f80bf039e0e84085811300ee03ca0bec02100b601ec5eb805f017e079c1d0810b0226043c0308383191a217c0be87b10b42127c297852d1ad22f2c5488cb90c4d05f609b807700f201841c193d10d0605742978bd10af6288c0be8bd28243042c089810f16ea04dc1d0870f00ee01841c18c8d02421ec40d68b7f093e14bc2968d69152232e40e1c627038506b69ca8de3142104861d080f3a2221a0a05fc05f00b601ec0858113021e01dc03c93db04c202fc00d92ee817f00741de86ec80bf016c03d810b0226043c03c81a9004202fc07982e307e6100402f8121035a0ed419141ad873610044b18b6d2bd60dcc20095eb02d20f3c3d087ad0a29048602f802101e60fcc200805b00f601e40878113021602fc0cf81a9074204841a8832282430fcc200810b0226258c5b6835107e60b8c1e7874716fa127c296812080bf008407983f3080201ec02d81ad00be0ed61b983b52bd5017e0798b75035a0e6c01083f308020b8c02d807b00f2043c089810b017e4b6c4bc805f16da0f3caf587a102d214520d6c02101e60fcc20082e300b601ec03c810f0226042c05f81a907060e845ba81ad06a3323456d41ad8e1e10041d4826705923edc20984bf18ba31b44bc951516da23dc47e83cf108620dc3d587a1269e008c1a88bdf093e0962079c02100b601ec03c810f0226042c05f819f03520e0c00e82e90cb6588407983b7073606b41a4842e835b0ba400e81ac885f007408782e90cb65884085811300f20184217849f191a4b342328401057257ac33a812088cb1c3c16495ab003614bc29685c526d6292432e81c2885f0a7c5bf93950dbe1194a238b66876f03cc08782e9003a01e4089810b017e0e8420195eb02e23f041b980a106920edc5c1806100be12741c0cb7b170252dc5bb40f380f2043c089810b017e0e041cd80f287030ba400e8b75069206b60d6801b2b6a034a0d6c6ed05720cd2079c3a1080657ac1b98dee817f054409292cf2c8e006c3db87a9017e56d203dc0f300f6067c02d81a900421c840d68381073610bc1f383350646157a217c4ab0a5e522c64684cf06720d2425e4381835a016c738872101e601ec00b819f035200841d08403070210bc17383e70b2e173c29d8537046e4d7c6f8955d24e9173e689851125f64d1c6f8853909a206743b8442f91da10bc0cd8ebb095510be64985971be23d1c64684ab0a22522c26843818742100c0d6805b0e4203cc03d819f03520084030838300ca26bc78489df18122834191837507020f441f3842f187a4bec9ef87d50b8e47821c0c4030e42324c0cd83810faa171c2e781ee835b016c390807b033e06a401f8157035a0e5e29784aa835b51bc02a80570e4200fc0ab8e710742100c39f84f30d4614e411b932b27064d5cad540f380f6067c02d826700420b2495b8b75035a1c3c1cd839717ae1c84079872104ce00fca3781570e7e015c02a84d322aa074453e9375177906b60cf92b716ea01ec02d80210e420e8420181ad07ce1cfc64992da8e7f51bc364c1db039e4caa0d6c3a10806067c95b805b0e422dd403d8021059206b496d837306ea1d9c649819b07021ee4252438183361efc1e084ab05d208dc9958e7a835b100c7388721256e2dd400b8267007e51bc0ab8fc100aa) (q (ReplayFast.packedGroup 6 0x1f44af1862300fe042c6d0963319665494087823900ee01e49d694b10ee61d4c3aa882b266656ac3de85108d1f330c8844091893e01fc31f86410fa602443478c650e6e246e32d82e3228a19aa347c09100fe190467b42af8066246c05d425f8c3e0aba048c07f1dfa190431f849f25c654941338c650a5e1cac0488659197254bc3478d6918b6092404284811cea36d46ef96d51aad0246087849f2a4a1f4c297852d0e561cdc6328b01021e01fc174849f2a4a18fc32087d31dfa14bc3958c6525c6099c7cb82ab012227e442f821718b6092418d8e8312ae00ec30f8053193232fc08b825e8123199c1f680910d1d2c068a886710b6e4f0455084c904920aac7418cc5160134763058d849a271894ad64cebac3a26ba672c7bf06ea4f32386c70d00f9325e17795e2992700cc94e4b8b805a373a4eacfb30c22129433891290bfa4f744ea849c871700ac1c548df8e0e24dc46f49c393861d5a4f6cf6900a23b0a4cdc21b094a19c4894874d13d918d64cd86351e4d26e64dc88cd13363c947948ee71e323c7c2708b8a98eb112463a8444990f0f3c92d8a4698eb14a497a4c6d9f9a2a8a129d379022a0394129453181c614c2603ca05131f263c58f446788ce301c5bf418382c608a43e48182989b17948394bf59fb6120423d8fdc90cf078c17390de87b30f6409e8bbe83430a5c3a18297060a0a5c626937903422fd402d95e30c4618944334c5d86922ca42af96b116f1313614b85d722a20a5c9d8805a98734f9c29b483d811a2c7236bc64d05da1b5c41e41a198720a5c30581a0987337b414b4c31811a3fa2615c7430ab5308e3cd93a2960b18c45824c178c26016a60ac97127660ba2603c23114212fe6a0792528c933c0c3244bf58472016c71d951d27b2367c174800b0cb60b1c2188bf38eaa21a24c7c92716391f8e4c785290fc50efe1b983be97e337c40b883bf877e08925f1d2970a222c023a3c57d0e8d2c462e28f0287b3023452643d387a62c441ec4b9b8cba4ab45cd4bdf8a3a3b7a5e2d4ad21cd2efe0468a048fb7102402787da855f0bb402982ae977b1cdc56b4b0f8c962c3c765860b13ae490c8ab8fac97134ce47bb49fd93fa2e245564bb1907e112a56bcc4319c928963998727278240a451286890ee62612423c40529ea579c5d64569a1d6211c2b44a0b8f06282a4b0c4c312c1019e56b8c3100cd247648e92f0973747148df847b23852df649b8aac96bb1dcc3bd86d28efb1df43ba82189047208c9724b29929a0d249c583d88d1f1a3cb6943c79ece0f1a573cc751c552b1e2ef932c95431d4cb0745438c16128499093dd09390b5e57382d70a863d2423e8f448a873d2c2a1847d204d150e92284d70a850efe04e83bf28862a52293c42f0a4d2a269f2926c929b25345444a8fa60e24da4f7cb9b13de11545504a8996ba2be24f6d4cb093918d65448b2913da18d2520ca8f14822b1c5628b7d15051bde50186f705a61bca5d5c84514060d6c7a94b1196220f545264b8b869e2e2a23cc2ff277a58e2099c13308f118de3d587a10c6d0f4e1e983d888f3027c2a98478973b48d479f8453244d1d6e8a9857d13151d1e3a38b388aaf537c9b082c50eb6155a5cdd147251e0d3c90549fd84ce27f25cbc6130cde4f74894951d0cb20024a434b938ce244a48954b8dac4e04524fecb8913f92e1682b937896fb19fc47941a38806068a5b7d05702292db62c881f288e7154c2394983930643c430191d296cf461c87c4b638b862332571c61115c52d7ea0783012be52d76b0c916696ab503caf984050f7d165e2cb8f9496672bc40ab4415882a5052595c59d188a310428c90d69603023458c4aff81a2010c7b048df91be43c48318c872355237e5c788df21f52bde9e0906c95eb138426a91e895db073c0a84ae38b6e1ba24bfc97f1de92b6e8108ec3050e3e7a46fcb8f11be40aa552cfb706ea4c62550cef71ee20d3c79845658aca2e7253ec5a90b5a16bc6114a659ad211d243ec83710f9297e8cd9157275d055e0218156835306a452f45f580363b9416345658bea15945cd4a5da64e4bb252dd21109023f8a092c1572a1a0492529d1e509b647b2523cf5b1e0d12e63338d7c8827104c25c835706a64522519ca33209206ec5234a498f065b62523c34d1fb128ce890834d23f128c668693ab02aa35ca517d2af0be5116e301845b0c7928ae77f85f6945343648474a25ad4e1b9a50ec5650af630aa50dc46519424a52505c6670efe3bb2504c08d209d248e10b892293c3525c23244bf84f212fa0b6c91902d9276e39b8fee90d31f4443449c990b237e247dc7a111f50f7e1ef8e8c93871a2455249c18a1a4d324c6c0c713b521d642c887492e7091c8c64971848a54da4b6c52f27f5148e2918ba092d756241e6496782224ea24abc0791e21254e50c8e92924708249ab4913803a44da47dc7ad29711d7e0d3875e91db1194958929489d713ac8728ffa914b1dc40df81bd1ef520ae8ae81f087a70f741e98a64902f35a40cc890c87bf0f4c1ef8bc48f73053c0a680248f6b0ce459583368ee341fc90a81bb1fc5049609285268ecf4a8491247478ae2294a39fcf551e9a441c7ad46df85ba3c84168847b1f711a0e05989c08b87196c2e1940a8c4f153ca958d728bf3196ca05912715b6170a2e7c339066e04c49b243d996de) (ReplayFast.packedGroup 6 0xb2c20d431b873a111c16b803f0216106c12483bb16290b5eaf881a0821b1d0c39d80f5073601fc7cb810d0dee3d4c3f989ef069e2fd2086cbcb0e7e2ab2065c09310ba166416880cb021a14bc3978b33245a52c4110d40f0555043606582130b32024c2e6810d03e22ccc283899a821b0c14109859905a217340f183a70e4a0a5a065c31b0a5e032c049810d0bd63284a6a83a0821b0c6c29783050a0e05340a784f30a52173404982210196166442e82d1002e1d842db84a5194239fc9e882250026073c733874d093a54f462683a304ce04347cb856917060c9416b837c8637024c18d873b15c50c6e049957328de35a411080cb10ba0b443e8831b0f5a1d447d282c50ea216643b0877922a20a5c4dc42d78e0e043416b851486fb2c1457d431baae651bc065859905a217343e8878b039e089461584a509363e9424d94ad052e464a168c4032b020e8429787432ae651bc14b422183c62ccc57f85070f6221a2065c40115fe0c9a049c221060a21743e885990636024c16881e3112e1e2c3d887551f4a032c46f92950bfa134c88692111e6e4fac90b409384420c6c894830510ba17343e8859907a2225c3c585e50f621d547d29299095e14a40a78af9011a0df404980cb2bda17f49888b748bfb0a5c1c9437d902e17cc1be92ae895f217429b88df25e228ba18dc50715c50b46110885d0b320c6c04682d086374cbc2f942d190ba0aaa110c85d0fa21664297852d2ae60b440f184af0c164544395950f27ba5b2c9e085fd0442092424e84a5020a0c6c7418451188d12be16887790f0a073c0f1852f0b9a16647a78d691cce55cc296885d0b261f443a28a190e02340c5d8821b10f617f437b8bab095d17f6a3585f285a314bc2e685991e9e35a4733885d0fa225842fe82170f6207c43c580a51666043c39b8c4b05320cfcb728dc7108e365c1688a828bfb4f048a885fc92c31c9c2f245fd8bfa1d1246fc09302ae29dc59948978f661eec2fe874c90f7356caf587208d97181c1ad86cb049d20ae4668975149917e62fc881d877e170a3fbc7a90f621e2a3c6ce610eb3432c03f4725a65651bc0f64703a23622ea36ad2db11bd1af698a94df28e119ee65883230abd05ce88081728cf31c04a2c466582c60e1cb3e45bb81b219fc187881c81b7036c98b848d0fed10b621690648917196424542d789d60b5c36f8f968b3f042449190fc8a8714bc25044c780b619c222cd51f00b50bc624f82f088374aac5768d02875751441bd86b10bf50c2e201838c849734ac1c9410580fe01e45808641257a131c087807f1602190431f882b04ce18b403084a104960414249952f26421f3c18580d505d244dc25c83ed22021a7c62d824928d65a444318407083654cc11f95cd140e19fc33c867b167d041603f8b010c8218fc08283ab2b7e519c72743ab820a092c03f882b098e042c0878b010c8218fc03c82910c5a1f3c1858a2b08b20ba41f68863075511668a885430d424f021d5c4b90cee0cceb4895cd2a650416263807f020a0c2e1858962820b0ccc41584a10f76103cb34810b0496043c10b80a300fe0b2c12484030f6e2c044ab852b020a25842cf878d0e050416580852b098e043c03f86410c7e01dc03c954f020a25cca35873708321af458c4333905612843dd840f2cd210ac1248403098e01fc58086410c7e01dc03c862d00c2217c295946b2d22106443d953f16f211641d5917f112e287447385ba849701fc41584a10762044c0878b010c8218fc03b8079048a092c3dd84012ac6103cb348cf712e2196c17182c7191a40a43d4953f0666451429583ab0b3d0cce10b88172a9d092e122807f105612841d884c70226042c0878b010c8218fc387807700f218b436a83330cee1a1442096212b7e1d84867824b19ee0b8c486810684971a7c122807f00f2099c43192cf19ee0b8c4b582c907e617d41e2907b0c0e092a2faca6f2b9a5942199c07f00f201dc580863f0c8220ac250824506661a848288d2e898f043c03f8b010c8218fc03b80790522099c6618d210762131c33285f50dab344c98983328beb1c3c2f9911319ee25c432d82e30d3e32343a786d50bea1d8466292ef08ca092c7f8922508fa48ba332c2491952558c23e8e16898f043c03f80770522099c2638c5b049232a469d8d9d1b860bb423e81011c2e014c6898e12898f131c3328b010e7a27e2332c72b1601131e690807f05222c0431f8641021e1cac3e793c12da6454424982e90f1217ca199c245081e1c94050866522c24d64644802522ae1d6419984c69a5f32344b84d2190561282662c6070c124892661c10f059233dc1b8496ba93e25aa65fcb7f2b9a2e02659ccb30bae182caf191732cb52c066598c430bae20ac03f80790522099ca9283050592043c0858113094232fc30595e32c6619ac3118625081e2c0417194b118b609246e18d9d1952384c69d805300765a0265fc07f10561284089810b021e0c1403c82911966310c2eb860b2bc658cc33586230c4a103c580959d29612c0617a82e901423f5445d482b8122175c8a8849f18ca02442eb860b0cd61f44a92810b021e01fc1488239105614dc71c8cbf1602092265fc5370bae182c33596330c562d14517482b893e31940489525021e01fc148882b0492100c580d2af2aed20ae294849f18ca02442eb860b0cd6)))) (q (q (ReplayFast.packedGroup 6 0x20e432c82690f120df48c582ed0bba481427b866a86fb4b3405083b122d90dee17289428697013c228919e86531c048a64327820a0202192c32719fa442c9078325235a456447e8837054a38249008e3b1fc10c9e082920f235a01fc8ac8077021e547c22c9201281e517c193844f240a484c89495ac864f0234577921305da498c8c54325a2b246b430d82810c060234192863b08b212944df83b126ed0c96a8f9201089e481402c8e7b1ce236ac909431ba5f20154004892303b24caa182ca3f07c22a5a181d2fb0d46341a15bc98928120ada168c65b109109b63df8985289607d20f8c5071ab507be1a591f121190656513967116f100860ca819b07da0074049802103de07c425580c7219659dc71f8a0b0bd907c603f81ef812612ac0498235018e2e320e9d303135d066e0498199046a031c0828b8c832b06549ec4199812612aa0cace3b07690496026826d1715033e21084230bbe30ba065c47911350306782845522d5024e2cc8093019e4b54065877907da1f44060860b1aa24f7496940c18b32024c06792d501961e143bc83eb07da032406085930b9a1f44092940f2962065497d93a50a364e5c2689333099219ec0849464832b032c1f680cf0f0a024c2cc8be282bf1e9c37c81ec824b033c065859901264b543bc80c90b9a1f44092883f272e4d2428f83151286343a092c5990126033c06587850ef20fac1f680c90182164c96a85cd0b6e1294092852f0a5a2a4432e815f0212043c5288a95126e320c5ba415f8b6e07b4aae86f0824b129496a85cd024a14a40af81ed032e133c32e86a307120e849888bca82bf4b540848a950c9104962e6853718721444a32810926d1033e06580c90b9a1664525951f03a6398425240cb8b32024c0f985cd03de032c0cd8197042e085406085930fa216dc44b8e3b019e17949f3855517c62e6a067c599012607cc06780cb0b9a07bc44b8197003a52ec2db81991c8a085c89a80c90fa218443b989850dd214a49cb964c819f032425240cb8b32024c0649385094903260608593012617343e88599093e005c06581f3226a07bc71d8215042e065c067866900b6199c064915d024a06540af86d91809065600b8d8b144a065424e87b30ff5065624b8441100a4e6c5ae40cf812617342cc80cb03de065c0cd8199042e08540f98e3b014a44d424f80170182164c3e887610b6e44a444b8fb313aa033c72293e7093a27cc5c9802708961974305852d152a0d244e58b95170e28545c1822f00d618c44008ef91ee632dc7b540cb893e03042c980930b320f441f683eb0f0a16dc065821503a6065c0ca8529172e4f9a0cac5b727b2133c32e94bd0555032e2db849f0b9a07b45258af10f4e4f9c19d84cf0cba52f496d93bd15fa272c5a38b91172a06545b940c1812617343e885990356196495481ed03de292caa584c5012e4c9c1f683eb1aea1de42d98dab093e12548a885b71f66391497d867b25aa08943df8bdf09a625b41bb8c4b0da9024e04980c10cb2032c24f8a648197024c32c92a9018217342cc80cb22be561423a81f10016004c1f68785277e51bc8a882d108062864165829d10ee40ca065c0930cb24aa42e687d10b32032c2f585b707da07c48a2966f2a95032e04984930922122400b86592552217406085cd0fa2166418182c907da032c334913703e2185c052954b012e010c2d987530b4204ac9b88ebf0b6a594c012851318b60924135833f0092008c41687d9107210f41328e1306d637d2181c0930922125432c885d22a2122c181840518b60924ac895f3281a37046f28de906520b446e143038126196495480c10b9a08945ef85b31ad211da0a6cbdf0449040e8e78af514a5030604985990a0e13cc2d9954b064e03041f69361039e141429785290b9a35cc182889903ee5714009849f28de040c20282d1059657cc14a8634820735cc009865929fa52c42a7837706060a64af9839306e218d2060c5cd0b32593c0f840938fa2166404983ed003a0c6c063804301821294081814d0a0e1ee473f81258e9a4514221849c8207024c1f6801d0636030433480430cce032c7ea82e5018e12949de81030b9a1f442cc81250f621e2c56b8295071a24bc6e141258086055c9558537093210bc092431b81260fb4334866710ba16649168103019600744028a2e81df03bc252410d852a01fa081c5cd0a5e16647a78103194e1b6c39b957301260fb4065801d0fa2199c3b98a5f021a0c6c9ed82988637031c73d829c821b143c12585f3018e12944978dc31449040e2e6852f0b323d3cab9852d01260fb44b080cb003a1f443a6878b0e8a217433387b10e9e543c6a18fa500fe092c1bd92950be6031c3d3969505fa236408140cb90ba016a049c5930fa2166404980cb021a0c6c1f581e3039e127c2e68f3b10ba08841d083a7064a0df407095c706a10c96201800d00f2053c0d081150a6e27cc192437d880650bc7e0822519ae57ac3dc81a10a6e0c9656396250d450c6e00e831b008602f41d084031f82167a18dc01d093e17342cc81f1254a1d64a44410d8196024c2e687d10b3214bc39d9573021a1e2c3d888df03e24f6c730410d8196127c29680930a5e55cc223859318f217342cc8f4f1ad21d0c39d885d0356078c73385b7194204341ce831b064a068437b82490aea2f2a192c03f0216) (q (ReplayFast.packedGroup 6 0x429c81f83271dc2182449f904c86270c4c193843920de0a4cb4d487781aa4b4a189c439052a0c4a424c10f01910c4e42490c10b9241bc046827b214e09341898a829093430421c85c920de023413d90a71dc20a7442444398b9241bc046827b214e34a421c807f1dc2261c860884988aa2a0a2e4d03f20de09fc1408848887341bc13d90a7207e182401d808d1a52099c94e882d0fb220e42e481a1064e4304826810f1f1211f489490b5109e42b422780530871213e2488e248b9303247c4854904f603247c4906f281e02348538d2908fa120420c86710956129485a90bf0fa216542e48491092a4c842a78b24819319c425284ab019203422a4c671094a12ac064893c84f709ec2a483272762183c21084fd109e42fa428c0b910ed213e694906f0956128473093791d2e0ec43ad81a105251306260917684f7152430792bd00164ec47c484211a5236f429790bf0c862bcc3119595296216846b9827a8a931524a8f8ee08a9341bc2a48e3b1f1115263098549109e42d22a4d0c101f60234ae090ad285640fa21cc61f087219342a4484f88fe36c485f48499dc20c9c86047b584ce01fa2a4c489259a416a193c3272a4a429a193c105064e099c148903f20de413484682a5105a20e42a490ad0bba007c175836919d5152608280592d0e39ec9334321a09a1ed41908f89024a38ec8534321a09a1ed409290a70c2654746d8800b217e41bc07d942b215a36ac13dc47f2169049613d861b009a00b474d882d1072099441787dd106a1fbc30184551d0e01cc19081250f921522423c341064920ae24895848f6b0234837454b8cb2152c6b081f70036133c4f985e30efe54ba0b3c167178e12743d59660864727b4944845324ed0afe15f9595191a19c460b8c1500b50afe25080e70efe1e0c3bb84fd0a02016c2db882b020a559c03c811300ee0ec442382bf0a720c8c28f8d0e864725741d042bf80b61cbc295839b1a1e0afc3da8323119a2be2423c7830eee13f4280882b020a559c02d91290b6e100c6c882cb2afa14aca9e8af90f6a0c8a415c1a129da57c2402c9c30b69200630596330c86479caca40579cf6552402a805703a9165e49e88cb253e165a3fdd1570a711fce73882968fd307cc4154099991202623b3c50725ee020c0498b9e8e4b1abc5ef45278cea149a386d6b30939090e12195928e0f1c1c3b392368e0f1c1c91884db24411c1e95084d7243d1c0e39b86e687bf29c480b89a8859f587413183c285531e8c3d587b304d90246052885d067e024420183a12b020b3c3a1852f052e55ccac7409198fa0b3c052885d02ee092438184010806010c4f082a9106623fca1783df255e092c50c852f05260244ab9807c87bf100420189e11c562b9c7068e1d16f2595c2808e20859f0794052885d02ee09243818707067e00ec1678de91b82377c2709555106611ec47f8dd5161a4f2c3b28dc6859f31f438182cf10ba02940bb8c590f521ec43c584050ce226bc0638e410f521ec43c58e62859f1ea438187b10f16101438683df107a300c06382ce87bf217420280a50f521c0c3d8878b0e1a02340bb857b0afa29d406383df160d1c364ec857b13bd1c1e133807f18a50f7e20083df1a7d1c0e38184030e1a0e1438195810e0e389c69d8c5b18ce370c1f08e528e1b1c0c03f47078e061cdc32547038e0e54b439287070e6e141ca96860d0f6e010c14987030e1a14ec04995348e4b04141494707aa5a0a52381c04302a61c8437bc10502191bc604995c8861f114c146830f0fb51b563908e7b0a764a4c02b8055046e392a183c60b1cb20c1c321469d89da53fa183c73d0e560c1a33dc67b1dd6445c887884f218d19ee5a093f71e7224fc8ad46359e860d3c79545fd83420a722f6ca1f152d17a600e80d30676153ca0394108a9f1ad438142bf803a0afc2a794071cda588a2f2c6591f8516ce1148a048b3317a42ef885105dd15d6a0393648aab4e643f4454faa563f2a28ac7a306ea1052264c6a519d112be6d8805a89371e0c27f8f130a16396432a958308c318444c2836f8cae486218ec3930cd2008400e8805063a1ef404195ab26de3c5c95880472a0611dc9d085f2863b0ba423096b51912558418e931524f25994ab5858f08ca2e0c54d89f5153a0dbc5494461872619a423092bd00160034ad5936f2ca611e62328a9688c317cc8da956b08ca0c320a5c28306b2052a221c0452b7105860b0826488371a9408e880711fe27a40a386cf0f8605e423043b58c0e00b41ad8283049d0e8e0158365050e32da192d1ad22b20e8c19282eb05da35bc8c54325a2b2106c79a804d064a182c88583b524020a94416883900761824134808d0bba1a74902861727aa234c321441b864a442c8ac83b524020a94416883910860e8c134808d021e00f404a918b05da177449492052d0e481a192d10b22b20ed490082a5105a20e41d18269241e0f8479a810f007a0c9404a82952316093417685dd24090f8630d82a5105e1f7441688390c1209a404684551d5e37f449f43b59c760e8e7f083b5240212041d1920d077703d4ab243b5a2163f84019915904d20234309951f1b624af479a93d9241a002c02684ef08fe481c6b994df26b25a048c543a3a2163f848ac8269054a484c2408831241a215c1d18f2323160c6617683188747442c8ac82a5105a) (ReplayFast.packedGroup 6 0x5fa161d0cb1cc1094e00882e88457016c60b82970a5e109a110c68f179d07ae118941683131d7452680b31361057e114822b133d056e0d0839c81ab232463640a182b61fb2008c0d50cb607ac11c801101420b946cf84591c9e0432050c671002307ac11c80d501ca1014050831d01ea196c3e8815f225245442db8011044201fc24f81150a62171458992cd0f4e0a8c84387550f224f9c3c584cf07664a5c5bc81890599088606a815f225203942db80110cb64544202831d0bfa0ec4632945f281e264c08782aa82bf07ac11c80d505ca057c6cf41eb942e03520f0c9fd237506ce8e28fc7090246fa06ac0d50ce2035432d8e4f0cb60c7405080d505c606cc218805b052a17147278eb9003211e20d9c0d50cb6393c0f580d50cb635bc0f0843100fe4de40d982530bee02846b780d505c606cc0f0865b08620e1400c8221060a2af2129c39304a617cc24f92cc84a74e3c2f9422194b648520f5c0d50cb635bc0f0843100fe4de4af882e30366028418e9561058e3f2c11c8e4f03d608841c685f2844303540f0865b058e35bc03f93792be23f2c11c831d01420b8c0d98e4f247607ae00c85f713c2123a0f0c1b30dee035432d8e4f053906ce06a865b01c3305c33540d59ade0c7432d80e1036619a417181e101aa0b5c02d92bd00160b1c3aa96c7074d03560d98d6f03c24de4070831d05c61fdc3a686690142196c12281eb0f421d5406a82c700361ef461e846506f2295c4ba80e3061a4abc31f829c83d71e2c3e8829304ee07ac2f6875b082507ae186846683c3057c0d9ccf703c206cc32d82c301c2027493193c9063a006c05085e30c2608841298a4f1ae20e846f881ea84a708842f181b30cb6449c6c881130bf1088637b81b283d730e429c41e18366196c16194a7020a0384931940b0eaa36446b78cf70c260a5411094ac83670c74070865b24c636446b7915119ee184c2fe937f0555038e45287711fda06e484440e18142038407193a10f12100c0d981050226196c8938403103a04320d9c65b063a0b44113823922a217f49bf82b713d62a7c54e933f1515038e07084030efe1ddc3c48d6f01420c7432d8245059219a43828ebf274219dc0719379252217146d88d0f09424c4c43181e100b62104387843504c6119434f862d065e06cc2fa8533078a41ec269910281c7041485c843881c335bc07080e32be2057e22c86f681c70384334877f0eee1e24050831d0cb6091407185010b2a13f4431805b08ca057c7d6867703d6282c3168cbe83d7091432d815f1ade2bcc21c81e1a6f2343caa0415f885e1fea071c5c501c24f6402d82450a76282c0828293161d038632d82c300361e245b885c28143196c11a80a1004203846b796bb0586502caa783eb26c614046b440e1814200846c880e101c6166c0728093046a2fc429940e381c2039405080211b22024c11a831d0cb607843bc86f907d608943d381710a724384129810500fe0e6c8d440e18142008411a831d0cb6038407181e107d60e741c293611cce057c6b4850507ae43220f0c0e501420c743a6830081c7038c3d383eb0e9a517a071c0e50042364411a865b048a367ca548759020a01e403b95d529a64efc29583a10219038607280a1004236440498235063a196c12287890b36454407085fd00f201dc8658533044a2d24806881703c1038605080210b6e1e240728d9101c21e9c06181d5150e395c9b740e180fe386a050d47f014219c40728405046a0914172963d056a01fc37692ab2965028611a865b1ade5aec07080a128fe47540f5866b191a19c460b963d2ba217142ce962b17124fbc95881291c724daa070c65b2d7635bca3f88d0814335bc11a865b014251fc93740a18e12108c0828d6f046a0c7432d853b0a66038c2e4871500360384050850b05820b8c02d91d503be46a464684a116561272285c0a108020ae49c193ef0a162f7a38ac2450e12457403f8d6f046a196c8b686ed058e0984094966a8e13196c005803f2926263416340e3846a004c071816f24e10c2632d82e32d120c222e4d47f1ade08d432d859d23a912beafd817e863b0c7408284af2a3e10e218ec31d0c22196c12285c90ee61dec67b82e52be235448cd93d28b93508c18ec61119ee3204308865b048a0b94af885c9053a006418e96a30f061dcc3bd8021084207d404187bf26261c5443d8ce30e1225044fa487b892e48f48334715a2de17ca18ec5c900320a7464082e51cc24de4308865b0cd60b94308865b0dba1b6418e864581ca27222e4cc810c22196c02d956b290a10843b988d71a3112be3088cf68873016c08644358cd212bc50543b98e861912193cfaf00b50c8671d805a86271244632427b84f6429c19390c10642113c856831300b641bc22a84391dc10c8619390c104f6429c81f803b0c1241bc04685c9253a20bc3ee8835110a20b43ec83b9064242b430c887b0e2a144c21a8489094a319408790bf09023e2238ac7152a2921ee2e4827b214e40fc01d860920de023494e882f0fba0c9c8608321215a54543878835110a0ee4269882d0fb23b84ac3843a864340fc19390c110f60c84770487b84f641bc193831300b610e614a824c864f0c9c770827b0626016c853843908a242b414993d488730c9c770831320de10e407a80fb094a3e2417293bd178510e6837808d04f6))) (q (ReplayFast.packedGroup 6 0x316c3d887a908061edc20289af139a2d54247836b095e0d3c22e8d56895f016c715448fabae11746ff44739946323c1a78cd888df0414af8445d880238b20ffc2490f7607fc0e3860d1d061e14a97433d8492117419e848125c23a8222ec33d0492100422e84811d421e241f8445d98b637946ae82691a4611bc75595e11c0a0d3422e446f98b637946ae82691a460d9422eca9700b60a5219ec2bf19a509960428091038e0cfc132835b19b1099662d861b049205dc0e3833f010a00ec4758091105a3364651883906d609920a9c72102a5071e0e382bf812202120ebc5c509fe14cc6328499092e0c4c2e284ff0a32148428f843f057e4374980833d03ae261400e87750b3a184481a433d89fe1ec43c18c40857f1df462241918a3256ea0c6c74303220afc27e818c832306441cd82bf0b2a13f4635833c857f0e6c3fb852f067a1f3c00e87f708ba2e4c309818c83230644202813b1b8d064615f87cf003a11740c88b92857f182c309818d057d1176334805b030e54140d042bf873614bc15f859b0fee0cf60ad84aa857f016c2db839b04ce134c3e781910f161fdc3aa815b066e03442cb419183222dd20c6c2bf0a5e0e6c3e7818d00b60cf49d08b1516ea023415b433d8f161fdc3a68755279a551c5ba80b712f906363e7852b0736099c387818d0b36016c89487f70e9a54f49e69547016e471c87791bf12fa47ca15fc52f003a0afc02d84ab10921d6446842bf8f9e14bc295839b00b644a42db953d0956044c250884902160afc45d83b116c61e2c19e8a4d0ea61d1a226c4f90e4510e607d89a8886b0d8c3b28a60885f337c1a544138a32104a05dc0fb0175109e72183131c6d09ce027861f04e61932209c4ed0996006cb1a425d89ce09721ffcae515910ff61fe81bd03763ff21fed00b24a90fae08e8822878b0ff449295d8876706f40dc9022832f065c2a98d8925510976302811b0d4e09721bccad3208d0cc60dc8dc6865f0cbc198818700b61ce471d92c527a6002cada4331865e066c333860b066238ec21293d9258a002cada837908ca29648bd80e286f35b9c9e94331865e0cc4172947d027646c48da8fc5095632242408b3c86630cbc174833128f204ea198c19b0662552414943319b86199c305864b0c8e2c3c3e790c926463542197c01105d238ec02d81050526275ca2f813b0022041407a82c905d238ec02d91b121da3c6c304893f229d099641d800304c90c7638786cc863717140f4831a824f049c9494071aa2e000c03840d38426082c10d80d306e64d9419a431b8f0e283a187c70f0d390c1600e85748487103412142d781220c6a168c6010661032e07880ca84af1004b014219841608620ffc25703fd07ae2bb81ea859b1ecc28a42c7821e55a2161c39b00fd03ae075846e8577027c23942b98f6223ea04ac011012908b6173861c84431edc29141c38caa070a106c5f10419086610d852483ff2d5c4e041c980224b2c9c5866c83232f4c2ca8bd10b36299c36e87cd039206441948ba3271a288a0e4c59b14ce16545e88561045a18b476d859517a21f342cd8a670ac24a9c47389070c5a07242c7867d0a562a245e441c982762d4433f869a83232f441cd8ba314464e345ba418d8eaa166c1f588d682774adc09d808d162a428c129810f031738ec02d8292816f04ec5118bd3011a2c545e887cd016e2f5c0108a6703161d4c0c68bb916ea2ff4b4285551796163c46b89992ca9063604692b7162a062c09d843305760ae4b3690a312f202dc5eb802114ce288c5e8823117a61f345ba857d27722394408818d065e0cb43768253014a22a45ea8d43052d06365ba8ba324f219942c78bca83174adc0468b15016e2f5c0108b752d0a299c5e7819117a22f4c3e6813b0e3a029412940b7a56e04ec0468b15016e031c12940b796ea288c5e88a6724be2f542bf96850ec259041188bd30f9a2d4433f929b110620a476d9353089a239405b80ab03fe062c3ca818d179504ee04692b7162a04ec1f68bd707ce2ee43a58bd30f8a2dd48518979018e0b0c1e88b510cfe288c0e495d50432127c5e485af044216045e5852f17aa57fc3b4892b0a5253cc37a8bcc84431d2c3b69109126224d45e788c31166509c22e8559095a13cca228bca8433023458a813b07da2f5c1f38bb90e960f445118ed917a1072695b8bd3011a2c5409d83ed17ae0f9c5dc874b0f8a0f445118b510ac21db449a88e91166072442a8bd08393127c2c6916482770f445118bd3011a2c54533822902762f5c1f48b7517725a140c781c928ee206440d88e30b822f4410c87870b2a162c5e58083179e15b413d8bcd0d8a14b45ea42198fa222ac533818f256e288c1148b5107fe428c24f8bc90b5e037c11094270fca1d4c22e81650aba33fc5e6851b0a5a019410c41c994ce023458a813b17ae0fa45dc818f039215f45e841c9a56e2dd4b428a2314ce08a45a883ff093e160c5e48bcb0b5e037c2978529133251745e6413b94ce161c5e987c50ec2288c533822907a22d4433f8b752d0a04ec7d8876f0eda2f2caff87950a5e2f4494d888310523b6c47280b7015607fc0c5818d902223244bb852b095e2f34187851682772dd495b8a2304522f4c5a889772146099c07a8931126a20444748821116617040c69477027607245e881ff016e127c5e493410fb6) (q (ReplayFast.packedGroup 6 0x5dc174865b0c264af40068f7d084200740e3909708fe02648498d830db21b7498982f50b320ce20e3c17702c238ec129861322f6108204cc17702c238ec1298f7d08fe424c25585a1013105de0b08e3b1efa184c21084fd212e11fc2f2909282c341840b0827f206105860b0908f20c202348188023106a1fbc0bb8f7d145203ec240834b212e0c4c8484177a0c202348188023105a1f640bb909708f6424c32c9585105645442449091169e42620bbc01f00c2418400e849b0192007ca0783d7225219c42fe877726090586847817702c1064e9de813a82ef0b948299061011a40c4011882d1072210c0bb909104e6410a0bbc2e520a64184046882b212624a4176904282c34184046908f2062008c41a87ef1efa0ba451480fb06964b34248909082bf007c84793f71452134c26d854b2129040615982fa81433e5c27586df06f21502048cd01235102164d686831499007e04880a1010a100ca8f82970526007c39c83a081bb057c1b689f081230244a8f8084803f101400f95f3014202140c381608143101400f892f00fe02460428e3b2be1007e62d8d35003e09bc0e38de4803f007c6f480852a120284048870f020234646e140918e1e007c6f480852b72110c00580910f0a3bca048c2cb193a007c6f48177010a10041078217080a39a4ad58090814305dc6788d350202370c00f8de92bc237041a680a10e722e0a050c1011b86007c6f480852a121cec14b8aba803f34d40bb8cf1006e021462d860706ca007c6f2826f11d620cc47f80a11bb654c46e086a701ba1b3c272957b1bbd037638780850142376c277801f0202370c20183a528620a5a050cc5b1a6a007c6f2826f02ee33c41b2803711d620d4404882d116a021435284df196e17bc97487610a7a15cc0d585a31bbd007e69a817719e20d9430380370202370c62d862d038e57944a48c61105a20cc41c88b511fe03746e095311bb61a9408e84df196e132425a95170f86106c050801e81bb34d40bb8cf1038e252441988ff106a202441688b510b620e462d81011b865794630804d0c5a0d943038037187e046c3538e0303fe376c26f8cb7048617bca8592e90992545c3e18193083608a41e280dd0bb907fe62d81011b865794630804d1a6a05dc67881c7129220b4042860f06ca181c01b8401080a13bca9092bf193a0b2c00481432a2237546e89561081209046cb41c7810a5494629417790ba0212080d59d020237940bb8de9010a0e0c9608cf103fe1c3c62d8d3504d6181c4a4882d1066216c47f84c91bb654c42d38dc082ef04046f2873702023794042838306160586a9282928203100420181011b8236040808dc12bae33c4a988ddb1bd217fc38b835d0992245441b821f1a69040604281010a1e18b41c18de914321c5c46a410198b60dac3168383010a1ea43db8cf102c23efc0808cef1bd105866788c5b04f218b41c181c682035424042cc5b010a04040b08dc304f205dc13241c788060a6c4fb8c6082ef092401a80a5010a316c08081611b8609e43168d3505963a6c41787dd021a04040b08dc304920214300862d18b62eb463084bf009a3694092416180b60e0c0808c5b010a186c12486010c5a100c0b08d35007609bc12a82cb1d3620bc3ee817707421c3c31e94750e7637a41788af9161228141b28163131d05de0808249010a18b40b08255193a016c23e91291baa1524427947482030954198810100220584080821d08021eec10784050612571c73895aa82c3021431682972b010406042862d08060404aba8101010a316c13a808d0c5a100c0b0833f1a620bb40bb88f7108620e4494935b0bba35346a4884f2ab2124412685eb0036128419c8d39074208ac12d417798b6058469882ed00c2040419e808504ea023430d82490c021ec43d484030f6e10141d0870f2a2a18e46a4869300b62d545008aeb05e2511c41e41618202316c0468403080a0e840b081771932071c176847300b62ba20b0cc5b010a186c12482a5105e1f744188857105a20e40308101067a09d430087b10f521edc387854d0c721a4c02d8b5501ea2efc15f82f1107a56f4a238160857f316c18c8da682030cf40428c5b04ea18b414a82bf1b3a32a469d824d05da040219ec3830661040608080531c250cc6042862d021a0afe042862d080a0a6caf8892e810b09242008405010a0afc198825519a611f4744956105d10cc612a83310492327423784812aca377a198c33d04aa11bc1988085049210041078217080a04ec20c8719135e24341ef80b307aa274219ec25508de0cc42028177191e328c1a389ae866309540428e47049211bc65684812aca390215fc33108ba123c19e82bf08dd123e15f8c9c88bb0924052847d08de0cf49908dd4867b1014af9433188021eec62d95c7080a37946dc808d2ba5095605282be812329341988cf0810b0954048833d080a0214052846f2be60214052846f049211f462d8403080a182c02d845d139a0dacabb95a91c2d117604280a508de0924240845d2aca333222ec60b08ba56a46ff445d8cb21eec3d48403082a006c6b986bd0f12393a12ac091067a095404241ff86ca34d2048c33d012207fc64e82558492120423e8ddf1baa1e24a0141ff83fe024423795d704921ec43d484030f6e10144e68b550902016c62d8255194507fe0ff809108de) (ReplayFast.packedGroup 6 0x3a7cae585451172393444f8d1505bd0fde2f483f70bba3ab422f8e912a3e39ac6b2803b058e36fcb098deb10fa228a2f4ccdb08be3a44a8f847d1cd5177631281052cd212ac29695e288bf0fdc21bcdab0922026c04f848f09410fde6b28e7d2a3e39ac1eec5af0b5a364c029861f087a224441b82a51bd50d9e73e82591bd50b7eb098dbe84d316bc2d6804f08a210da12dc4ef1d3d0966046803b0b5e16b413f804f08a24a744478436849316bc2d682690a8d0906035825b27f205fa114c0a92299087ea199130831704140c5420f820a182c32c952f094a12ac24987d11ce215d46b98753066107feaf3895905d60402057c165015d041e11a90cb021e041a0cac6752a71060e14d875304b104561b3803f00860452080c95f16a6083c1208a6b010623bc10f8b1917d62fb40ca8bcb020218c456b953b00b6422a080ca270452087c58c8beb17da1f240ca8bcb0c62562c0c18be5174e37c40808ab1074e01fc0ff410181ca04041d88e3906063fd40d04241841e087c58c8bed032a03945f58b792c7a04145e58241004218c43738bef0d8648e210fcbed032a2fac513808d043e2fa411882491795087e10f82c90b9d087e04682c9032a03945bc8a2714d6020c47783dd00ae0fdc1f7821f085a2f9c2b8845f103e213416f829f141208b4835442d8472162c0d3853729be1474112421f944e29ac5f58bed0f924fd45f4420f96f2083c58c821f14d6020c47783dd00ae0fdc1f78755085a2fac5f487cd0eaa289c2ee90e1271a2e9a2eecbeb0cee23ca216c7cf011a127c2968bd917962f9419e842c843f083c10f8be90b9f024c338421f8b72128400893bc841f03945f58b79144e083c5f487cd179643544718911043e29ac063963d046a363c030807f00ee01e43ac8bbb00420d9c932822517de29142b0815d0e963bec9a8835d2185087e5138beb0f9a43544728811271a2e9c2e78ab10736087a2e7c06f07225b8a2e4c3d52d15083e2e2823927b20044b49805b279e1a2c81491a9020a393c1078d9e894f2d3c02784a6891f17342474015888e111400a8d5329a9056e38b86ca81e703cc0ad906909ae09ea2e1d40f05fe57ca20acebf0829170636885ff0c0e451c7d0903d268a450a1a6d141037640e20e2cebd038a09ec1a68324838b0d3c0e2424f9e3643b48de802d0c0e32dc12791b710664c5447f955282b703cc26c84e523d1007e00f815a81a7007c06945bf803e17a22dac01f0e490aa600f82a88a97007c2a545b1803e20122d3c01f1d2d168e00f86d48b3f007c2fe4307803e0c1a2cec01f10ed166600f93d28b2f007c400457f803e1b22136c01f04d9126e00f849a8afb007c2cf4461803e11820d0c01f034115d600f8d1c8adb007c672455d803e2ec21dfc01f077d153e00f854e8ab7007c4d14559803e19822aac01f161d150600f8bc4877b007c1de4525803e2bda25cc01f0971148e00f86268a43007c3154107803e041a28bc01f2175074600f81d08a2b007c687450b803e3e920eac01f03a9086600f82188a0b007c4fc44f9803e2a52275c01f0c6d137e00f8ede899f007cb694259803e0962054c01f0151132e00f94b0897f007caf544af803e16d2247c01f1b29123600f896688e7007c87e446f803e156a22ec01f1dad116e00f873485b7007c16d4443803e4fb220dc01f2141101600f93328807007c9a44401803e16c21fac01f107d0f5e00f89848797007c9e643c5803e4f021bcc01f1f590d9e00f93be8697007c9d6433f803e4e6a19ec01f272d0ce600f8b6a8663007c6a84319803e4e22185c01f20f90c2600f932a85eb007c99d42f1803e4142165c01f25bd0afe00f92d2856b007c967429b803e1efa112c01f04490a0600f90a484f3182c3128278829b007c0a64279803e190c3ab92d084eb1b1413d426f86b609ea135c9371531099656e863115bd02be33e93c7091a22bc48088c9015e1a6212dc22f280909562e7938a849b007c9684127803e049a124c8530c62308a10bc00b042d090e301917c8483039422c963c843f247c10f422b803e52b2080c0e50201087e072885928ae16fc15a86ed0525087673d82e8842f006c1b3420f8d0e466c173874c83ff01bc76941f789220fd20e3c26700fe27aa0cfc011283105de1d893e50a5a12a20b0c4512615026632c849f2ba25614a44405781323b54a8f908f00ae425c240847b1efa424c087954b02da522c2554057803e05843b080991daa547c84787830eee1dfc13d805700b619a483f81771aa24eb4587903112261c3c133803b0d3e1b2a0bbc0991daa547c0b0805700b641fc3c1827b21321c5c830828b211e02340bb96b921221864227846508b640c20bbc01f003a026476a951f02c2015c02d8a0b0f0641fc13d90990e2e0f2c33386690efe1ddc84790611d7e16d435a86d32122113c4e9813a82bf07dc249858b0941015e04c8ed50b6e44a402b90991092057c818405781323b54a8f932100ae28a20b0c0991daa547c847906102c2425c240847b1efa424c01e80950cb220ac262810f033e393c8489099089e04ea0b0d03101323b54a8f816100ae500c5144057803e026476a810500ad058604c8ed521325654646956702bf418414080991daa547c847808d003a28a4427962f212209ec227815e8133058471d817705d2184ca7381611c76))))) (q (q (q (ReplayFast.packedGroup 6 0x914708829f1c5e0d5c1768e5f063b17145bf42ed8b5616a43b281bf07ee23742c4429f8c160b2413c8d451cbe0b9423f882d1066395445a88ff2a5e57bc3b083e91cb62c3497d8df2848b02940ad860b00a6016c1648013090211f412282791c463a146ac952f06b60b943b087790f0220cc1a588ff063909e630587890b2e19ac395873d078909162d585ad0b5209142cb85c50e561cf42828be90a56163c6194245803a11f4240860b1c463a14a97820f0e9a167463d8625075a39da07ec657049a175a029c007014a056c14f824500a61894af182ed0c4a578c2d585ad0b5209e42958c3301fa29f213cc5af0b5616a46148c2101fb125c13c4053800e056c14f8cb500b632ec07e805305db16b4297852d17c9014e30582c90b5e16b4325864304ce185c64a8053087a0bb444840fd997618b4655879d03fa08143c985ad0b52101c1f28c3518321a54228890b18921ffc08280fd13cd0f962d585a90a560f9451c8c37071e599a203c62d0f3a07f410287930b52304c61684510d2a312448581050ffe03f44f243e5897614ac3518c00853f001c02d8cab196a02941648cd505160a7c32c865b1982326cb0988a305db20dc0118c90853f004c00382c902b632d402d8cab19aa0294145829f19221c5c1ad87eb106623fc33587610d990a7e38b827d1976177c6488fa7245211543528c492a7e331a122c24512be0bb464d427d889e4b24aa1415b80b602940098007053e0f9465a84d31c22056c129956482b7158416487990f260f4417187891a8a368c019827d05ca20b444496131caa120c32c854b114e393c72d89331cca1a943b6815a87cb001c00980a5053e32d41648e5f09ae396c2c0858308fe39540fb8e5100b638446a2835b05ca20cc43c83e51c5e0b8c6d18249849235da1fbc2c9106e3514172c60704fa324a14fc4e1053e333c27084db1d2a0b94269847d1d0a07dc73b812b00b6388c1d68d5b18f50eb614480fb085e09a20fbc51903ed0a7e26d84d305920a7c66385c50a9633041b38c9b2c26228c425892905db0bb464a4367802212aa14fc4db09a60a7c23e83671b66152c6d643678022559214fc4db09ce134c14f83670f1211f41ee854b075a345a1eec7891a220eb60f38d6c86cf38f42a5847d1c6d0a7e14f83d105d10b7e2278947055b4bfcaa140a5814a001c00982c90b5e16ac2d48c9f1a6e55946f0847f0902375c6e686592a3e570430993d9084a318c6e984d319e6245c0dd882d106a1f6446d8b4f0b12379c3b08e4e814b001c05280128193032462b828f1abd0326142828318fd02961648c9f04a634dc0528dd70cb2032402d8dcd1b8a0d6c2408de10f1254bc72780191bce1c5c6d784f71ba5032632c95d101ea547c30995c12cfe318c7308dd30f021e243bc942b1bce4b1419893bb0016003ca4484c11ae5029623e847f1b9a36f46f040078026029c00382e7014a366469b8dc90192043c631802d121220b43ec88892c26375c4158dd31c7609a46e640c9800e029469b801305ce37241b080a71b320b2471d82df095637346f383ad0c1620b444496131bae552c2d0952e814b001c05385ad014a38ec02d84a5277a24bc51d8295052612acaa4819b0a5a2eba052c0a70b52043c064859f014a12849de898a814b001c08780c90b3e031c17380a7014a16bc2d581fd0f26127c71d805b1ace2b3452184330b422aaca688ace8193001c05385af0b5616a40648bdd0b52029c00380c905ce12842d0818b248503269de849f0316262a003c0a70b520324003958526420d9c9de82ac86cf001c9909585019238ec2d4882b021e127c2cf8c63126e379c69b828715890ab6046810f093e167c5428b3a800f03243388e3b000e3734046836707ee0ab43c78d04800f03240848111002619c42d785a9000e375c04683f707ba2cb424f8b3487ef16bc2d683f7093e14a459743f78b5616b42d48b372cb22ce2003c0c9021e004c05386711c7616a400383f7107a134c6cc961311421f84af7847b1bba13b46f043f7a25216bc2d6849f0b2a14a42978b2f181a578c046847b1441001e0848111021e19c489485af0b560f741fb94a3055a001c24f8b13183e302c596858b08f630c2003c5af0b5616a4609899714f228dc59a841d011a318c6cc8cf300c6023c3298139000d0fde2d585a90126164c61443dd8b6e19c408a84e709b60b946798d170efe503c29084de86cf16ac2d486f085cb13842738d1e85bf38ec1738d371b9a372401d8909105a1f6444496131bae20ac6e9825b889e550a0cfc08d0b522c72056c08d05ca16a458e82e50b9e067a009c01319b6029c6df8d650026336c6f5808d1c7639ac1fb8c850c1209fc12c80231cfa20b441588892c263a42053c01105ca0322009c0131ac9021e25093f10b8e1172009c2df1d2219641fb8c85047a004c6df80112a8a322473e80871cd6096c05380ad28563ab49908e4f09560b8c2d0408785be3a440098dbf2a8a0f7473e4013810e0b4c11e82df1d220fdc642825b1cd612043048ea908123a7c203836707ee32146d584911b26004c9b381251d59101e20383f7190a00a426e845f009a364a204c4ed0a95096e16f8e9107ee3214014885d27b2570413d84d31cfa1024027825b08bf572c08e87de85bf16ac23e8e6b10ba184c9ec827b09a6359423f8ea92af6) (q (ReplayFast.packedGroup 6 0x20cc6488c9f014a32d41528c9483af19642cc8e4e814b026c28180068137001c04d8bbd19a9026e0528ccf013632ec04f8cb509c6056a04fcfaf000d026e0528ccf000e026c26c84e3198e32d43578519266a3a7204dc09b189202946678007013e3ebc65a409f88aa075a04dc0a5199e001ca8c8cb509c6001ca8c8cb50b5e16a423d8cc12ab2124404d809f091e30820ebc5af181611ec2488cc0814b001c05285091969029605284dd198e34b400340a5800e029465a813319761e0c3818cd502b7113c156853482ab195c165413383ae001a052c509000d014e2d785ad2b5d00d60098d10806702346e640318b5e16b475240138a3212442238a7d026617342004007814a004c0298033000e32d40188d0502aa17142d585a925fa00d42558e2f1672004416a8da282ab11fc72f40eb9cca114c6374013806611f40094035806a4bf433893932741004e019803100a6001c0098c8b02b613846678155000e004c02980330062322c0ad84e1199e171426d8cc7025616a466a92ef189211540758b2682b716a423d8ccf0b8a140459a80eb811a327a01ac77f0ce100ce01880a50066014c00380131982395468880eb1cde120474280350b8a319497e85010932007401c8e8b02b61154639805928de044c08a415b8b5a16a49be9605183103ae0198053000e33040528e55006234442408e850b52171428083dd003a38dc01c8e8b089e2c9c05a82d513c600446d640398c1619c489493dd0b3900c6052803300a6001c00980eb007200c40ad8e5509ce0b7c737824504bb120474242458ac204dc2e292fd084e06e4122808d1bad09162d585a916722cd45b68a4c82b7004c00380530066029401c847d02b6139472f92fd002602940038053006600e423e8e2f06c6056c2728e5f0b8a16a41228dcc82b703ac01c847d02b60806419960082b700e4075847d011204dc2d785ab0b5223fc3f092091cb611fc72f815b1146584c2358da30bb6080471793f31dde37342e28245811a2c0a100c5ff06c60c3c367415b906e11f4b00403981d632d466080391066327c0468917192100e62d587e12412331c430880711fe139c01c82df197616dc23d8ccf25fa32bc1b1825d194a04d4276851926d503ae075819f19a903ae0ad80eb1d16067e305915122524f7432b82be82b7139c2728e651cbe05563058597060e1cac89493dd099d03ae23e80891cca182c2d785ab0ce245449ee87610c9e195c2eb846b0e1e0bd44508e1111fe0d7436640a58026001c02980a5006603ac77181551abe03f48a8415586ca05544a4891704ce0234a838de682ab20cc47f882d11124f6426986131f8619c467b87610d9a1c3c2eb8e8b2c2636ea075c0eb10ba322a075c6130b5e16ac2128d251a2233848a895070112181c67b864f04ce33b423582d3073e228a052c6130066001c42e80a51a22322c23f8db11a3d0296009800700664f64309950500a636f4052815501d6353c23f8d5882ab31cc23f8c7a81d716acafc882d116a482410085ab105a22d4904847f09de3a52052ccc119223124afc882d1112584c67b8c9a80671964029800700264544052931f0c2613dc64f8de71a6e37346e98033089e0b7c9be84d309c237742a58de0814b014c04685af0b5616a40528b3116723224ae2849f0b85029602986590cde13dca07808d0b5a19c43a980a50b96171414d8155092a2c6c24f940f01d61d4c2e5829b0b8a146c2ab85c282ab16bc2d68b2f0a362d12052c19f00a7001c02986132a0a056ca8e93d9001635cc27e84ef014a39840aa952e814b0294029815b0c2654749ec84ef001635cc65c85ad095614a4a9796650b420c549de8a3a82b7014c0098007059221749ec84d302b6322c6488917105a22d4af784ef198d056e029801327b2134c42e82c902b634446a78917105a22d4af7820189de3a020adc053002602949ec951d0c26541423f815b00a231dc27a8c7a82b711fc309885d27b2134c0ad84ef1b623a520adc089059216bc2d595ef117e22e44058837113e584c23585d302b6338413f8c9282b70b2468489171a820b8c699405380b6004c02982ed040211f418e815b1c320a7c71b415b863a0bb4029801302b6080423e8481006a091402d828b04fa392416f84271c650a2e71482df05c909f618e801302b6014c1768605048a0d5c13e84091d3257bc35288bf116a202c4878d090d9e3494387950084fb0c74009815b05da0294145871704fa0c4c1d484091ce50ea6af786a5116a243c62f431d85da014c0528013040211f4240824500b6001c7518e231d0a0a2c38b827d1cee5514174420185da0914029805b02b60294240847d0402388c69e8e191c5211c422782e586263852100c2ed00a6029423e8481048a056c164801304023a8c7458d5f05ca20b445a95ef08123a62100c2ed00a6029423e848105c60f440ad82c900260a2c38b827d0402353c6ac83131a950806145871704fa11f424080350f3208043c9835b05ca48a44bd882d1066176c352884311fe1b343b6892b10e20ebc9aa8db71b6636b42098da885db0914029805b02b6029416480131cca384438b82ed05c635146d1803305ca48a44bd882d0bb61a946f9884326aa396c1d492fa85db004c052815b00a6016c7088e2f05da397c14fc3570b520c72122c05300b6056c05280130b52) (ReplayFast.packedGroup 6 0xae0008013000e13c4087816d032e1314aa586592b0a154414f849507ae088414d40018046027c0008e5b089e026c74c4023813e000400980231cb637740158e81015a026c6d98e992c26227412d402b8026008c0008d55013e396c6ee860904b231dc0878e71002e00f421580070b5a184432c85271799008e04f8023005631bc02988910fce027c0098dcd015a368c1398d768057008c04f8013021e39c401e800709e21abc066802b0b9a39ec39092e7061100ae0158013007a043c73880cd002e001c27885ab0b5a16a46098c1d1832128460d85810a3a130c72f8e7f03a900ae009803d021e39c40cc80cc8047001c2788013005600f40878e711c8a0334164802303361c0a011c07300561ed46af8023105a1f640188d8c805701cc015800709e21abc00986e90e761cdc71480a518fe22443f880c90f5e3494021950c80e700ac00384f10d5e18b4300861904b61f6447b80730dd21c3c39d863d019234f47438c6880e7096c3ec88f70c3200ac00384f10d5e10ac009803d021e1ed400b935d0e1e12ac25295350126210423480cc805718440034001802600040228e9d000d0006000800700563414283815a805700ac00081672b9500ae0008013000e134c0ad8073023a136472f831b1c5e075cab381b918de2244446802b106e1f840c285d51a8a0944003801306360074164849a83af0d7c6a241b98b8a004c00385ad2ace31bc21d8e650e6e4c020adc00102b6048c0b3c8b7111600c46bb415b826e37cc094814c82af2d2c673414d8026055c039c013000e10a468240018002135426e84d300e6048c45b888b02b501ce3ce81fd040a1e4c0a6802f08a209a402788910fb21fc441b88f702ce06e467082871afe0b440e580728373004c02181e5289a38020b3c01302ce07940038ea31c0218349794167800e3494ad18d1e829b06e4009814d0026043c39081668373004c62881e518f50536ab38d1e8003000443f87d9116a572c0ad4001800e16ac2d6814d2b9612cc2588001022e175434f841f089e11440dc8c5113b631fa0dcc167013634920b3c1f1000d053645b888b029a056e12d80310026001c0ad8d8d0e6e041467385070b45056e134809b18fe113c052414d82b622dc44580311b1a026e1008006802706e42e2809b029a120400981d702ce053468f81f704ba39dc0ad8ea3020a005c107425d8372172c0eb80070922016498386b9276a3de422e833f0a5259143a986e283ef31ec6ac825d02ce347c00981d7029a20b43ec88b504d2572c73b81f71d2909760a68de1054a361a009c14d04da138c26e8e95002639dc12e8ea3089e550c4488837013635647048de084bb053413684e309ba3a5412e800684db059c0a6809b0902347a009c01303ad097635784d32199075e0eb825c84031cdc2cc8c9683af17140dcc14d0b5616a40dc8c1b083216ac2d481b9185216ac2d481b91836053404d848103ae16ac2d485af03723094248814d000e13fc2d585a90b5a30cc003892d176a39dc22784511d4631ec29593c3186e28e41c78e2283af06e4100825c837306e413680070f06283a0dcc26d000e16b42d484a1037229ec4a8825d08da124c0eb8611053e16c20dcc4a10372053404d800709020974721846d2db906e60b3809b037206fc68f426d82ce09b400381f30f0a217c255878d2ba909b60038783264a001c2c88a488403053400385ab0b52306c20c967282cf09f4250826d04fa080412e8007029a1e0c62285a505760a2c0f3801d0c2234b481a843f02cd0aee10080070576143412e42bb8b5616a413e8c29029a106460d425d829a026c23e825c84fb08040a6809b08fa12042e28e84848b024c0414201800e141c0038659053e1844122827d0d5e4dc46b582010aa2154c00e84af092658a49ee95bf00160084518427d800e196413e829f8c221dec335427d829a001c12282bb09260a7c14586590c2209f43c28773003a12ba145c5ad0b520a2c60c42bb8cb218445a2866a853f19640038611093e521400b87d10ee607d414d4245800e1434122428b8b5a16a420c8c2684db141c003420189f61abc961414d800e3ebc0a641d78c1a19640eb952f0e6240a43b98330829b001c1008e650c1a053404d829f0516397a100c29f013609b415d82008177023401480ba8577397c3f080070a0e13c468282ad1cb509b60038611053e397c04d96d90f0a1dec3b9801d08fe395432c848b04da124c52e42ad89b2572a14fc0070c221e0c64686ea810f124402c808683db16340ce823703d90a2e23f8e54835f0b741af8cdc829b1964a97956b0ee61e143bd801d066206bcb178b4509260b6a052d54300a631fa04dc0070136322c052850f1969048e354812303090296003809b1916141cb6c80a5000e184404d8c8b0a0e1e0c3b987850ef6333c00e847b09aa33046638659035e55e4257868927ba11d40108d0c814b001c308809b1916141c2d785a9014a55e4357851b05161e0c3b987850ef6333c14d801d08f62104660915f18420aec2e6814c8517026c64580072af2146465d85070b521c0ca9a8cd50a5a113c60940a5800e184404d8c8b0a0e0294660824504fa1dcc3c2877b168a0074249826c84fb001c308952e848b292400340a5800e026c645850708f62924667409b8136134c00380a50fc2572c2788cc6814b))) (q (ReplayFast.packedGroup 6 0x89c24b870f007619dc316833318aa009c12982791f2e1b2cb249011090247f2069c6850c1619ac0828e6101860044a6b80e70926028c346803b055609e4ad540cd810608d408a403b974a041401d91d88193030c31080c903162712064c239093e18840828d9f2be9030e3d287b3078a454205ec4930941015602a849c815b023482a909d04be411201bc037129220d4404882d116a0d9465b92090ae64ba2052d1e501f6406a04fc03f28de15fc0a8409b86b209ba04bca97147e0f54554407d848e01f42ef860d0db61b841d083a71a320dd41b9807700f2025c0d1823925ed025e03c824701ce42cc712832d060614da03ec07d041608243c287830ef61dcc00883cd194e026c2b6407d8f0a1ac412386450ef61dcc008807d0a2e034c1ba81ad0a4a0a6c04b83cd194e00443c1809b88e6094ca0787e8812f00441238215026213e404b8e612c5a415c3374097937601fa03ec2471082039c2a74075989619ea039c5cd0475018658d8b1d03f22c82029c39303c1000600088f48093000407c403580021f92019c001104d007e00f819880630e142fb8392804b1d54285401f8066134c0128109021e031c11a80930ec200442db943509f200c425093bd003e00d401dc1a1052500d6b7292db08cd007e05e80c3021e031c0f1857d003a3f0400f88ed052609dc2af8385049d00c601280330062024c3c286dd0dc24ecc00e80c701524024245810f07424abc00890c900720a74b7240338062009408480c3021e031c11a8093022a3d3c9fe85b709f200cc0548b6515c500ce008802f0c925b9401c859e805f179c123802f257e4b6c7818968806300940f4859b0186007405e8109032a0752012c23501262e34012803103ce00742cd807f0216041a018c0311c16024cb134031804a08d4049810500fe01dc08593db07da073c112815d0062043409b8383180d00c603f8077046a4f6c1f68f3b004a08d403f807727b6073c08583190616089404984a100221e043bc8351092658240b994da804b0094aea91a11cc23cec3ac402f811a256a012c23501262e3403f807900ee1e2413040138e560bc2003c6332439000e0e38aac8003026c0008013000e000c01294e91ca1009600080031a9639e401d801308aa0094685804303ca39dca17802e804b009400080031a9639e401d8007015a39cc27880311cee138c9f5835f173e1e147194031800e13c435780250e76560a012c001000639e401d8013000e009473b84ff03ca03aa012c0010006385473c803b08aa352c0128d0b09c633ea012c0010006001c01884f100760184009957900e6005c23d8e6f012e0092018c001000639e401d84551a9600be73984d50061000e01a8053006600ec03080070b5e04cc02480031d4638a474c80c902961354692850708f63a2c24882991595000e0248133006a014c019803b00c216bc22a8287013e000c6f083e11b0d000e1438455005e16bc2d585ad00fa135449d93eb10fe221c4408889116a1fc43ee84b30962001400185db0bb201d4235935d072a386204fc49105322afa03ec47b1d010126099803500a600ec00980070b5e16ac2d68d5f1aaa356422a80ad09aa33840218507181626546078c11088212449db403580a600cc01d80610b5a00d46af8d3d0a3211541478048806b00ec030803312ca00d402985ad0266146403e8ea2806b014c019803b00c216b401a8e290a3201f622a804985322b0a01ac007006a13c40c8403580a600ec095813500fa0e6401a883308aa21bc6928e07009205e40ac8d8c80fb0d641a08cf8806b2e3c271847b0069014e019803b00c2001c2d6809f026639946a28e111cbe0a1c0298e5b09e214640c884cd053235dca368df306d62a9a029c09f1cca00ec6a282870c0600cc70880531a0a01f40948df30682048c45e8cd080fb001c04f8d050a0e0532029c35902f2047426c9516806700ec00380530e76027c7328d4502661d9c72f8d050092396c15688bf106e00ca029c13300a63a8c009847b10563a2a029c0070ece04cc39d803b009201f40568d1f09aa014a03ec03b08aa345c6aa8e9509c611c46ee40498092001a01dc0ef019a055408b80a50075012627885190a6d00ee0ab8013007a00040038d4b1ce6043c39d87b5007613c4040807d0a7614dc6bd804900aa17342e58dd30a42023403282eb0485055e0008013000e02946a595670ece35ec73b8d0b1ba60ab445e82a482ab03bc0868117800231c40998c7b002611ec4158c72819b0004066801281df0004009800701de54248ef8e5081df004c00394e918dd03ae68580ad1a5a39ca066ce7923be31fa056c4dd2bba24ea052d1df002500ce0198d7e80e704ac02193ab0f8e07340ec94bb216605bc1124053800e16ac2d6893b10fe20e445a84b30246045c67c965306d2055a018c601005e107c44087dd110e20dc43f88b50f3a16ac0fe82050f2616b414384711afe377425984b10006176499881cb0c750096095804301de0092015c02b0f0a00c400e8d008057217caca802a806316643b982ca8057340430695e302aa17ea011c60d27ba44a427582cb2bc5000604d8023013e004c02982c7000237346d182491a890006003800109e2008c696802b089e3a2c23d8ea280570004011802b0062014e029844f08a231fa029c09f01d500c600384f11615) (q (ReplayFast.packedGroup 6 0x45e37386c104f503f61ab835504f503ee5138b79070e2e9a067ca4d0376021a05dc8ef010d0296052820701f63f5c1a78f92814b18d4775408f849a0d2a045c9d30eb500ee4ce95a48057183c95e800f0076340401580fd086100ae30792bd001e00ec68084210056002c9d8808b226e188c4e984cb04a656ac5f984aa8117183c95e800f007100ee3078421257a003c01d4089ab7e03f201dc5eb18861bec64682f100760e5a01bcfed1fd63fc401b8f9280e30e4c1948384809b156c27c404b8e3228344d7930304e9000671d8dbd0c264af4004800100961e043bc855d0a3e4c1c265404b8c264af4004804b2b2a19ac225851f0789012e30992bd00124f64aca844b0a5214ac3ea40338cb60b8c3374005852e5a6a000c0710c264af4005885d2a3e4a449ec84d3019e022c7d78001000a00cc025860706c2595c3b28691122a32dc41b8d9b1d620a1c7c3404b84f60ecc08e835f0292201c419804b009a15140d7853d1ae64a1a026cec7050e4092025c35f29d623ac16e902480673ebc42e80cf2a3e01c40458001000a4f6402b80331ffe11fcae092508067134c06789dd006d001601980051f2a11fcae0911e80673e8c23f95c1227d001694880051eea11fcae09036800b1a442ff8fa108fe570489e4001881a184c95e800b25224f6426989ed00023e7c890903b2292451c684811d0d4a17fc40188b5241214f46b9913b21a202242318128800300041c0835f06c209ea000d2910856000402b92d724ae495408e8949196e1a94303882d1066545c45a88ff241212d4264874929ca1c4c99b88c68003000413d928f204604742434001a52210ac3038001023a00cc3408807204220cc66840018d4a4a447c290bd05ba0a1c82e8cb70e261c443b0800129ce07cc7c282dd05d22932000ccb70ec61d847c28d9b105a22d442182dd1a3606dc0d883db0096001408f94e720b20ac49ad865100020bcc7d5404b9f0a181c35284b70a7a35cc8588fab009a050a019c6a5081a04749748d090232051c1fe81b519962b6c0ba8cd1074620b41f188b52206482425a853d29ca35cc4679015009600ca038c08b011e406c42e90b71f5e4a2c8a0836527b2134ca8f8613257a27b406792892bf220d43fa82870bfe570493f80a523ca102c0448071011a02ec09c8fd122f1023e0458faf022e407c7ce951f1d82033c80e885d1f0657e441a8809050e0d942ff8613257a00349ec84d32b82048c24b808f035607cc87484a3028a046c0bc801f1fbe3fac15c82cd0aca172c14d408f8246122408b808b2b82404c7d7901f1f3a547c76080cf203a21747c195f9106623fc41a8809105a222441c83650c264af4007800d27b2134c09581310ae2161c2e08b0d0bb61a7c7ef846b011e2d847dd41319f9e023452682e31f76383c7d4412ba03e3e74760901d1f0657e441988ff106a20244168889050e0d942ff84d31ff21d940de85c1161a128c2ed869f1fbe0014235853d037a06a421a833b173205f208bc85d019e022c23f812b2b8242bc0dd93d909a6547c42e808b1f5e57047b19139215e4a0ca0d91dd022e180c04680fb09460014157412bab824a0208bc28712fd033e08b93ba8117146427780ce8097012c04591a2825308fca2d41238fc6128208bc60f0c4a4b1432180090a56543a08ac35b108d041eb168169170903e61738e608193007c33840a78c160a72043c0a7010e36f48404087a0be40bc30480f91ef6021c769808d01f6032423e8161210a10dc84140f9a05e021c76980f92116417c1f0904081f3029c2b080f927d212ac0c5855481f3029c116801d0071036e1e082c4814f029c7bd908901b640bc0538f7b20be041c8458e09105a1f64844951d001611fc07c9084820f417c0538f7b2112021c30581072a3a4f64005800f08fe421432c8cb90bca59fc23b8493092a47d42ba87530bd60cc44e482930fa21d6a083c0a71ef6036c844402b80561b6464640f9810e3b4cae08cb92b32420a06dc4812101029e71d90812112021c769905f08f642144159585210611440538192810f036c043905f052a5a6a077c77b0535021ea8f908101b6422c16480ef00fe043c82f82671ef6120423e9089210a021c841844f205e15349fb870f09a64fa429d40ef81b625ba075c2172afd036ea8f9081020a005c25593e9041e11ec84240d3811a2c8a064c27f051240ba061c0c30136313a061ceeb1a4e3b22058cf81157902760b2822f00d6036a00dc01b003e1ef4a49401ba932006c32d80111ade02740e380b10622030c78984788187007c4ba8a3e81635264a49809d038e002c00d801f002235bc3c283110e3e28f44d98a7f2a3a39c454c80b10ac50276a49949900360044a1e401b99ee006c008860b0185006ea2994930016004432d91270036027400f815105821d54a8e801f06220e741d3934b00e6032438087cf0e86110c96d81c704d503261ce8073077d030e3f99492816f142c650873d188502b60488621138a062c06140918c42578c06480910941028e056909f01123dfa048c743020a4de4730803b019219dc316868509261a3424b83390b4e089c3058011018619aca6b80d3016e02442f9856104f228d4987409181a603243a1868d016e2e94082876b01221a7c342860b0cd61d8407384931cc200440518621138a099c06193790672) (ReplayFast.packedGroup 6 0xaac87a835b06a63e6c93987850a1a5b62006c047000a00fc0218027001e003400581371b56196465c8d730912124c05d8f8f21e23b9c87990f90902129c1dd90f68177260c1ad8341253a0d4c41688f90fb202ec7948f190c220a7c9758414817702ec8e58b4f23a502ee9fb84d3017647bc3c2829f067e358a05dcb4f024a476c3c2829f042102de6258f1b21da46ec74d882d236a1f646d58cb92b3246ca004c7d322390016004800500c3011c02d4009807e011c00980090c960e4c0308043016e211418b813b23a248ea05bc6291c724f9429c849f125d002600480830a5e0d9c00980b709524ef449740b780c200fc02193790bed018603083a1016d018605b8743007e0a5c03040b7807e0a4c030c061062e5a544978047000a016c01f8277016e250c17e89d70ba2211205bc061125e011c002805b2d2a002415982e325b22782030c0610123039400882fa80c30e741c2803f0276010c00282530012011c05b88450c960244305872b00c2132ca9740b7801636ac030c0830086011c28085f28013001401f80470086003c00580090f72007c03080bb04a64de473080cd090a169c0f3813b00b60a4c1c281ff2486211422396250a32044a030c061003e003c00580090f72001401f8047008602dc12993791cc212142d383e702760c3402d8629017e2eac305931a817f003c00694491aa6047c6b140b7800a011c02d800f001600243dc81ff003e0484b4a86c7129e0c5c002803f008e010c00680b7017e1b9c17b870f2b4e359c4228a030de60d4c1a089b5129601ac1f38d531e5a3ccc2a68f2e817f00fc0238bab2456087c99e8353022a592c66440b7801e002c00487b903fe007c09096950d8e0c5c4a7892f000a00fc023800d026e18a44a193e501e21a34159817125e207446a9850b016e328435d8a470e0e0f3c3e085cb08aa28b40bd80be8177007c007800b00121ee4002803f008e01841ce8317070a24bc090969503fe1b1c069894302520acc1d889e119ea1b9c05d8d62825301844978047007e003c00580090f720e7418b838503fe007c09096950d8e034c9f2851903ce073c0ed83b10806044e17b870681a721145de922a80c30014023805b002700fc1494005801e5a6ca07800500c2190431f8c3b0026034a030d69b000a04bc0898bbf2be618b4046814f149a16cc01f8137265e2edc094829300c2562c0954113ad36001401f804326f2044c149412b8a5204aa089c1a10e72044c1d082ef00fa5352002c03f000904be041801f1876034a083c1070bed03a60468b1e80c303a4b4c969b00c22edc5df839b01b6058c41e8383011a2c7c3e69401196103a6b4c808d13790186b4c883d07060234094855f00c2034c00f8a4d19622efc09e94dd1379036e0468b0880c31c3c3b087d52d320e0c0309699281e0e845af8df10e1603a417e829b0cc6036a030c70f107a023436189bd04660182095c08d163504a63e48b1e823f178c32f411b8f8a1b0c08f89210d2a1e5408d411f8d861e6c3cb94bf0e35046e481876882330f1407041138c1a190a02ac05900a9043e14e873729e1042e30a844c81df0d6c38b95e881771ab41eb40b589a63c0c9bd810281671dcc077408f816602d45264079aaca01c6026877f0eee1e0c03b80710eee1dfc14a80778c1602b4047404d8f121e0c026877f00ee17143e5850108ca2dd203bc77f0eee0cc43058643009a1e24126832f27b901363bf8777009a01dc305834a80ef01e4334804d0f1200746328db10b8a12ac03b80110f66057c24b88410a725504422816b0426559c4ab807e80f31714250804d0f121e0c2db8077092e503c346895d11da119a03bc3790956013429d853929b6163c27e851f108a1044b2784be809b1e2400e807714161714026407780f2182c9ee80770336028e04180ba80f31ddc12640778b2a1ddc12680ad095501363bf8783235245341948f0f1742163c27e804d000a3dba026c6a1095610440898522805f01fc094802f00fe01e4338801f0236028c11c951f002216dc1d0807707de1e143c487791322042c08c804d1be230e2051c23902160ad203bc5b70ce2046c03b80112a3e028c087812a80ef01fc03b801100f21f4411c810b0b7d043e2d087d10472165429488970a22042c20240a3803a00bc1d080111dfa19c400f91292a3e16dc03f8267020a5b34571962f1b0601f4054864f1cba043c3f4813b0abe0f642b48f9700ae028c1a3844f17ea480a017c011023619c400f951f0b6e0b0c297802f01060fbc19b811f0257007c62e411b8ce2007ca8f80110b6e01fc08d86f70216044c20d812b05861b7429588bb025e2ca40c6412f87de1e243bc82571f6e5182095c6710216044c37b951f0b6e007c20d8011074204ac1f787850f121de4026941f294904ae03f807700f20c1427c8ff68253041414a411b80fe041408d8294824719c438080a90651046e29d80110b6e547c338801f058600bc19b811b023f1ca4054411b87de3bf404183491652157c57c91832d622d4c1508b72805f19c400f8083002216dc03f807700f209543aa904b0f0a1e2401794070dda0f1c09684be823319c400f810b023214a4571842d07de168208cc671003e01fc03b8079023206940d383ef00390466338810b0472004411293732cca04bcb06848b0b420fbc7b3855b0ded)))) (q (q (ReplayFast.packedGroup 6 0x8e02c866f0cb219c404987d127ba33dc01e80d1094a02ec10683d3277a57cc7e3893d134e25f4252802317fe022402a946f0249016601e832104a60c9c0c3403d807a016ca8f800f00560a5a01ec03d001e016402fc02f03410166338866f0cb21e240498cf7065612949de95f300b24f6415540598cde19643388789007a024c1f7879119ee1f4443585b71e7614bc1f783c50cb2003c23783a1035a1c2c4c88f6709a2085438680590ab900ce01981870b6e008423787790b2a024c3e8800f0c2612941d083ef0a52264414b809f27ce1d7c2498aa48067003c01081870b6e024c237859507de00cc309837d052e1e44390809f27cd008643487550b2a1d340c380930fa20344095861301ca551caf981b2801f003c010934b030d00861d380210a5e008402f8093001e020c9ec80d12d360204296873b0b8a02140458b111795022e89495072d36032a042d3d92a0e15240c48085134e1cfc266955080bf19c408b80218956003e08d800f00b60c8460b82c900fe00441c193d9257a04b43878ecd000236f47d784ef0e5e14ac3a08119004204bc265923f017a043c55c8067156e017c3e6808b23f609c2097c32104a504b6007805b27b2046c1d285390002504a08dc00f022f016c7b293d8821f2f8475a847f076d0406275845a81cb0f4c3aa894c81ab01fc49b400f81aa541c03f80112d36071c54080e5155a27f40078ee31f86195c11540d581920ee408080d5038e2a02080c3b9294638ec338807f00225a6c11688670f021e143bc8f031dfa071c080849f156229042888a8f126e08ac5b44101ad3611745be40d5877238ec008822300fe5a6c0e380d501122ab206ad1851559032e296852f27b2158ca9e8b58812b1d8408b406f8ea21d3c6a181de80db173c255406980d20254037806d134102564db806b13fd022678e91c717f6114c00091c080b3016414b403d8f0a19cc32a8785054e581a01cc1430c16041400b8039007a024c72795bf01aa175a01ec10500fe025c0a18201052200f430580172a4a02543d2862115e656fc297852d00f204bc252820f0196022438f83df02763024afe8718812b025406ac07f0286041400b87d30c7e1cac0668504812b041403f809704020a4401e80172a4a175c2cb80df1c9e132c4e9820f08ca02264d782aa807b00f4305814301260224727403d807a0254082891901a20cac10e400f81ca158c00782d31e150306a84810e813f1c8404f408b84e220548a94063a7b214bc325801900fe019c71d91d10a5e192c27e80010726040202ecab900fe00444a1842b13f62a344aa867f02362adc3e690d50f3e23844fe88ab2d4a039c03185f703f6082c02e812c80c700444a1842b02362adc3e689fb21aa238445596a500fe2a34118933f01ce58f424b808b11ca232444a867f0f3e27f4317895501ea31b421f80cd01aa2ac49ec85a508ae106406080630dae467208dc9fb093e046c3148aa2825b04b45b7411ba7aa127c50982bd157614b43e9844512a60cf43b9959481ab19fc215811b157a27ec5518ab7057a4acc55d88e50a56035208dc49f287103fe151848c80ef1eac3d180770a3e0cf424f853881bf188caf140778f561e8c07f80770f66517c14a801f00fe040413b80de82032e7409d91b881ff1eac3d18077052a0e4a07cceb3050a0a0c76240b18ffa03fa030c04d0f15011e0e2804706b60182057c1390791019e06f801f00ce160455e406795622af42bd8ab7157a019c29780af0a522aec4fd8ab3136a08bc3e18a970d8616140358aac815f14bc1c94067957a019c2bd8ab680cf03e405880af07fe160403340b181622aec057cabd093e14b407c8581020202bc56a40b181f202c42c08ab0816303e42b080df15b202c42b58ae1033a2b2438782350832192c6fd955a81f32af406f852f0ac215bc4fe8ab50a5e067407c8ab915760e4c08d8a9681f30f44b3b8dca81bf28fc06f85871579037e8008ab7147e15c42c185610292052c03f80df15ba2b5404c80f881bf127c0a6852f0a5a0404057cac103fe2b2c4ff8ad101be02ba0a6c07f093e05340ff8099156a03e667f93c909e203e42d0414d955a2aec3188697120a23245588529155e27ea0a5c149147e15c42c18ab10a5e192c8948561155a5a6c03f82390a620264589893727b238ec42e84ef0a5e4e7c67f8264829328fc2c18ab113f614bc5568529156626d40358ab901ba2aec4fe87c907264b720a3c94b14060d4c4224145809e0e2a0a1c105095503860708670827303f40f740c9818e032205bc4f1016d04d635982188267011419141318e9a465a097c91b19ed04ae00e8b92825304dc519412585d21fa208fc04113d904563d98540822700acacd40e5811a2d9a069c3830495033633484b8817f148414040bb8cb6070a05bc21b0b69025e03f8097052a0b6400f946f0ce215fc16b860b2dad025eb55946f25f2007c2634061868a0d74816404784f60c941a181c4807700ec7788a988087114c67d401387e2007c1f7400d80c2001401f80470086003400989d70c961cac126827713ae1554921801f09961d5404b81b2804f18a41c6400d8016010c023803f000a00342b189371b56473428085c518ca126406684aa801f43c4773845521f1003600580270086011c01f8005059202dc625829d153200140238043001a) (q (ReplayFast.packedGroup 6 0x2e8401380430ce2003c1144043809e0044299800f003238e4007805f00660e14556803d80ba2112013c53b0023017c007804300aa14b401e806100b2009c24f80330ce23db404987d100e2004403186f300ca1c2c02d406580ca19c2031c6710a5201c404991290c52147c28c8c75071202a432e405580be0154021803d00c2003c02c8027093e00cc33891291eda024c3e88071088a018c03b80658152060c14d84cb1ea615a43aa83f91295018e013803300c2010c02f849f007a44a422286f3001e19c4038809300b23db42db8f3b0a5e11840ef8a91190e29ac05c8b1880b721445394055807a127c02a9129088901562e280610066003c021805b00aa2e7202dc1c70087067c01ec00f00660a4c0218385007a192c019849f001e016c7658106807b003c031804300c2009c24f803300ca546c8f1809900790196021800f006601941c2870128a2041a032c49f001e3e2a021c00f004e127c031804280c3016409d805f004e00cc04c87f880bf3ebc0004059804e08e40198d9e804f003c028849f006638ec064805900c20064556802700be3de402e94a280c3016471d849f2b0a0144019933d2a0e192c921855504020b9c296852f04ee2a8450f80b5153501660648e3b00a2018432589c5248608043e9852d0a5e0cc435b805880c30144b4d801900c20dec02e813a80c30144b4d82e71c7600cc048813b028e0c3202fce3b126d016e296967480b307fc0939296804f24dc0138f6e80a300cc0078292809f003c019829c80971cac2824047936a32f4556404398ca004201ecc650ad100de308866b2b7e195c1eb403380fe0414016c00f052900360a0800d0786003c043400d805a277c00f83df125e003439d80c12bfa04ea006c4d3001a000432e402d89a61d840a086c704f60bdca248095002e40a2006c03313b200b40064033895a074c4d78719181200cc01b89de801b133451d84ad135e1c64604800d003e00f41ef86ef026a04fc1c182ce801b57cc00681d3135e1c6449789df0d8e025413d82010e7656ec390829c807b1c64497801f0d6e1f441ef829b00ca160c01b89d9003e0374af9800d095a074c4d78719181214b451d84cd02ca00f40c0838319d6098c10580b7008d00f600f83df125e57cc406880f118a206c46088730b9213a44e6802b0d7e0e6c1f480ae806f007c06e83df0e3215e42de8719003e0f7c2bc95f3001a12b40e989af181224bc47288e31022230c40d866509d217244e686bf0056012c3aa83e907361f3c02b80fd00c100ce2bb86c7127207aa016d5f3001a074c4d7852d0786012c043810b00b50036006950c80572d3425e8bc08053002c0269402801717cc32c80290022005c015800b22a2393c0cd84a5092612442ba8fe72cbe188c24084cb1e724c3c0df843911e1002e0158029001626ac807402b805600a42f9865911e2029c33780eb027500ae008831711e1004647885f30cb2574400880292912026491f8e0b0912124c248813b1fce2114b2f860b1c9e12043ad876b0b3a486c8c782670c7e456c29c85130a8d00a637b85f32ae217cc2488039005200ac45684812c22489a015c5f300521254249802b10ca32c48d2813a805717cc32c8e7108ee12ac6bc809701c6299a014d2211fca12ac738802900da46c404b808d019d00a632c84771fca46c404b808703da06ec07583de801717cc7f2800b1fca3ce401485f30cb203d4ae894891e72488c244849124362114253828d2361002e79c9223094a124400588451122152441b82c91afe443a005c48909222d3c90d40019b7a0004a8f8e3b001e00ac9ec951d09de047c005803300a23dac77a82851e79002e015805880034f64015802d2a3e21740008e3b001e134c27784fd2a3a002c01b911517ee015201bd291001e010c01b9149007a452a021c00f207a40ec01ec28f00a900de0bc835d006e3e748a19133069a0a3c2298144806f0d740bc894507d6451c29e853f1ae644f2016c02b001e2fdcb0b93d92a3e003c016806700560a72016c4fd005a003c01e8043006e00ac947404380564a2201ec02b246900de352860709fa134c016885d013646241da8761106623fc367870f006e42f408981792a2d00de30981dc805b00b4a8f885d000238ec007862d050e180c02f961727b2134c27e80432a3a013c01e86a5006e026c1da94f918bd00de043803701563c3202fc2870c5a547c02cc00f00ab0a740334043a46e49ec021827a807b013c01e80872152114c077403d847a252401e882c809f04cc91880ef24ed00f6206811d128a1f5c0279226806703e44d2402f96f25b44558402394ae27c41c38a62804304f4043401583ea02ca007c00f002a12aa007c00f064e003c30880150942039c24584eb01524f7408a849c801f003c0d08459005d00761e880e50f15005600a85e101c2024c60b801d0c22008c3e885c50f160394010808311de015a011c015182e17840708093003a0344309878900462fe42524023802a182c0118297001d008e00a85e101c2132c00e86110e5e1c8401982cd00f5007600a8611182e015200ac02300be016433887d10f061d9c7d7803d00fa07249ee8101040219bc32c849f28be0074894836f0536024c67b83d30ab20e8429484f106ee0054b1880ff005e015c4a58b75014204a4526405f80b2008c02ac05f001d) (ReplayFast.packedGroup 6 0x140468787004200961aa83590f0a43ba002c2c9000a003c0468087004a40ac1a9878500ad0096007808d0e3d001600f92d9000a020a010c05f001e23c2009cf291e3e1384a2040118c1a0d2a002c053003e018c0098005001e016489485290a5e578c544809f006200a43de829d002245b41c983708027003c029803d0fa2165401240058ea600144348052800b007c009800f00a614bc2798031011a2efc526932f000a0082009c58f29be004a018c00f0e3d0066173807f003200bc0284027804e00bc025402b98960a7402780671441004683b94550021005e01986708023004402f8f388023004402180088023002420b800b00a6024c00b8f431e7e1384008802700ca00ba00bc02b09a6184405a80090086010479f801709aa1abc79e402b840200467758f411e360a74625847100225b22011c02309120162011c02b00c22dd4011800880572ddc5c08b8316ea018450885bb07622d0a011c00f0056007c020803100a6008c9dd85c5006a22c45134023805e1e243e780410e8a1bf48d483290062007c0178065014e0004005808f01f6224c0114035805e2efc3968076805700ac00f80410f9e014c296852f00e6171401a8a6d013a05945348a6b010623bc01f80d701b2295434680bf01e500d6029852f005601ac00f8085006e080c4778034806f00dc029852f0a5a00ac00f8b7b11de059401f403780a614b4015806b027a00dc1c18387007600fc0ae81650bee2ea201dc01f010a080c01ac03502fd00de015806b2dc600d6058881280570234035802b15f2004404f940f008e036c074808d005e1f3c1c380130eaa02a437f9075163603c45ed8b16805700ec01b806b003e021401783d107d2011403e802b00ea04f41fd818f0a5a01ec0b2817f101a203c01a881b01ee0702022c72d005d00ee046801f005e293439680ae806f16e4029402f801e00bc02087cf00de01143c5402f8022010400f80530a5e16842968083005e0adc2118df7007600da017c0530a5e0044020805500fe007c458800f005e01a478d40418e4e016404580b2801b01f40068076806f010401b404b8e7a012a023c39b0cf1005e00b8058808b003c03c4043801e013201fc22f048100de0228b5a805b00fc05d400980125654af1802d191a0024372805900861a3407880370ce2003c17f93e105c6286c54b40438012014c32580371576003c04485c50dca019c5d940378012003c133807f0c96312a004c0530fa600dc025800f00120004086829704ee00441c289ce807b003c94a40318a5e014a012c4650e9a00943c54007800e43fa014c00f012e1c7a00cc00f04ed00460088088800b001495c4011801e006400880290e4e1ccc1eb93af0d0e028404896d8803301fc00880292d361eb435688750602086c05b898100b600c430a88450079004601491a92d360bf418082b3043617dc1c280952d362784170804328c6025403f80190021010e03f80950032029402e4029ad3621d402180290f661884056860d075602441c280a28053026c02180952d360bf418082b3043617dc0188047155228fc02e90d3005102b602183b1015a150c04140ad80fe025413b80118022030a021d69b0086025404d80ad0722174401880d3123e0302056c09b003e02b405e8237123e011c55c87c515462adc0089446817b5a6c02180bd03f617dc060c21b267a13e205ec01f015a5a6c0218095076202f417e82fb0cee18840768449008e2ae455480c10f8a1d2c5518335066e21b40b58ab2818301fc0608094817b01fc39e969b0086025405e804701832aa4551831f00223caa05ec3bd05f20f2a028c393074e01fc4fe864b00223d02023c07f04ed005e00b805080230044023402b802200aa006c011001900ee008803a802b005c00a406f802e01ba04bc011012d02ee0088152817300444d34073802201ca034c01100d102de0088176816b005c15440af80220f7a056c011024102ae00b8130815300445aa40a7802e0332050c01724f9027e00895f2813700444a74099802e44da04ac0112d29024600b91988117005c8674089802224ba042c01106d90206008871880fb00444d7407b802228ea03bc011181101d600889d880e3005c420406d802256c2032c0110655018e00880d080c300444e3405d802226d202dc0170bf5016600884a4802f004400b405580225592029c011095501463089483108202ca027cf99001245a2024d2af001500f6008803d062d010e15996830acd00f60078293007a0a44016403d80720a52019c04d001500a609e83d50091009e00794f080230144014800f0066192c76593d5004e00440838384804f541c014401180524f54765805f0066003c32580ad004e0044a2f803d0a56080491588d9020e262c186827104ee431455c882506ca249a01ec033001e09dc5564029801e00cc14e8019007a00a4556403d807a010c06282e70066003c14e8019018e042408882b500be45bc02e8ce3152d010e007803326f2013c018804f005200f4164802709a6003c02f803301ea01d2014c03d038e00a201ec00f00660a74007969b007a014c0918384807b00cc007969b038e017c4e74029801e017c019803c804f009c0088ba100861cf42828027002214cc0218bbd00661dac056824d001e017c0378753094238e49ea840f070a552c01440438022))) (q (ReplayFast.packedGroup 4 0x46002800700b2005404c843f005e0062006c0030ee6001c33480050fa202aa001c007000a005404c800127b2003c006802f0fa21e2c00883f5000500560008005000e4f64006802f0fa217ac3a78c43228a1aac28a800f0005004e002800700b219a43a985a10026124cb0f8070802700142d08007000219a4333801480070a5404480d5000500361d88058800f001401780010fa2024c007806327b22b8c00f801d0016001c1f98b78800b00043c28005003e1cb4007800d0e3e008a002c01300360084002940f002d008607880588027001492e809e800b0014007809300024f643c2802102062c44b31801305265152010c001163100360068080803f000412240198a6e000600c800100b20ec404f4001800201042ca809300c600149978020802f0c0404f40018126006403180010a5e003c002932f002d0066007805f0a5e006414a963301be132c01c80268033165400c8393074e002a002c2c90ce2014c2e2800f0592023402f801f00c6005c029800505564c8421b80250a5e266405c8b58804b0b24046805f003e018c1559321004a003c00b8053000a00ac0168b1116f1009600f82c900c6023402f878309160aaa002c08d000a04dc018808d000a0094014800f21d900a60468005005200941af800f235d00a600f82c900c6) (q (ReplayFast.packedGroup 1 0x10dc007802f000224749574003800e19a40028059002a01c4009800127b2003c01787d10126000c3d58011093a003410d837f0a6e32cc6c5806d0091) (ReplayFast.packedGroup 0 0x14c00485c50002004c00280032a964f64007802f001614dc0098003000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39172 : (runProg 6 (evenMask 217) (s39172,get4 s39172 0) p39172).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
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
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z927 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [31, 35] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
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
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6085 := (m.poolC false [5, 45] [30] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6153 := (m.poolC false [9, 45] [30] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6315 := (m.poolC false [20, 34] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6355 := (m.poolC false [23, 27] [46] 0 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6499 := (m.poolC false [29, 34] [46] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [18, 40, 45] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [24, 29, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h32 h38 h76 h82 h83 h88 h90 h96 h100 h102 h104 h108 h118 h120
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39172 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3399,Z6992,(R u1 Z5 1)⟩,⟨(R u15 Z734 15),(R Z4937 u76 76),Z7596,(R u15 Z734 15)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5748 u32 32) u96 96),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2544 49),Z6435,(R u49 Z2544 49),(R u49 Z2544 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3633,Z7108,(R (R Z192 u76 76) u100 100)⟩,⟨Z983,(R (R Z5197 u32 32) u96 96),Z7805,Z983⟩,⟨(R u38 Z1942 38),Z6020,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u63 Z2824 63),Z6607,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R Z377 u40 40),Z3826,(R Z7217 u82 82),(R Z377 u40 40)⟩,⟨(R (R Z1180 u83 83) u88 88),(R Z5335 u90 90),(R (R Z1180 u83 83) u88 88),(R (R Z1180 u83 83) u88 88)⟩,⟨(R u108 Z2175 108),Z6128,(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u127 Z3051 127),(R Z6767 u83 83),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4532 u32 32) u96 96),(R Z7399 u88 88),(R Z588 u44 44)⟩,⟨(R Z1393 u83 83),(R (R (R (R Z5539 u32 32) u90 90) u96 96) u120 120),(R Z1393 u83 83),(R Z1393 u83 83)⟩,⟨(R u38 Z2365 38),(R Z6270 u83 83),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u118 Z3218 118),Z6893,(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,Z7031,(R u65 Z31 65)⟩,⟨(R u79 Z754 79),(R (R (R Z4991 u32 32) u76 76) u96 96),Z7648,(R u79 Z754 79)⟩,⟨(R (R Z1759 u100 100) u102 102),Z5819,(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2621 113),Z6478,(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3666,Z7131,(R u65 Z239 65)⟩,⟨Z1025,(R Z5234 u90 90),Z1025,Z1025⟩,⟨(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),(R Z6048 u88 88),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2077 u100 100) u102 102) 104) u120 120)⟩,⟨(R u49 Z2914 49),Z6690,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u1 Z423 1),Z3862,(R Z7244 u82 82),(R u1 Z423 1)⟩,⟨Z1247,(R (R Z5371 u32 32) u96 96),Z1247,Z1247⟩,⟨(R u108 Z2224 108),Z6156,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R Z3096 u44 44),(R Z6797 u88 88),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4744 u76 76),Z7458,(R u79 Z657 79)⟩,⟨(R (R (R Z1443 u76 76) u90 90) u96 96),Z5591,(R (R (R Z1443 u76 76) u90 90) u96 96),(R (R (R Z1443 u76 76) u90 90) u96 96)⟩,⟨(R Z2398 u102 102),Z6310,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3248 127),(R Z6914 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R Z7056 u83 83),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z5063 u100 100),Z7693,(R u49 (R u1 Z830 1) 49)⟩,⟨Z1809,Z5907,Z1809,Z1809⟩,⟨Z2688,Z6518,Z2688,Z2688⟩⟩,⟨⟨Z281,Z3708,Z7171,Z281⟩,⟨Z1071,(R Z5270 u100 100),Z1071,Z1071⟩,⟨Z2115,Z6071,Z2115,Z2115⟩,⟨Z2977,Z6725,Z2977,Z2977⟩⟩,⟨⟨Z475,Z3885,(R Z7279 u82 82),Z475⟩,⟨Z1290,(R Z5419 u90 90),Z1290,Z1290⟩,⟨Z2303,(R Z6191 u82 82),Z2303,Z2303⟩,⟨(R u108 Z3116 108),Z6826,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨Z692,Z4792,(R Z7513 u88 88),Z692⟩,⟨Z1491,(R (R (R Z5660 u32 32) u96 96) u120 120),Z1491,Z1491⟩,⟨(R Z2478 u40 40),(R Z6350 u88 88),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3264,Z6945,Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z141,Z3559,(R Z7084 u88 88),Z141⟩,⟨Z939,(R Z5114 u90 90),Z7740,Z939⟩,⟨(R u38 Z1874 38),(R Z5974 u88 88),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2743 113),Z6556,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u79 Z328 79),Z3758,(R Z7193 u82 82),(R u79 Z328 79)⟩,⟨Z1110,Z5306,Z1110,Z1110⟩,⟨Z2153,(R Z6103 u82 82),Z2153,Z2153⟩,⟨Z3008,Z6747,Z3008,Z3008⟩⟩,⟨⟨(R u15 Z517 15),(R (R Z4328 u32 32) u96 96),(R Z7349 u83 83),(R u15 Z517 15)⟩,⟨Z1306,Z5489,Z1306,Z1306⟩,⟨Z2348,(R Z6224 u82 82),Z2348,Z2348⟩,⟨Z3177,Z6855,Z3177,Z3177⟩⟩,⟨⟨Z713,(R Z4861 u100 100),(R Z7543 u88 88),Z713⟩,⟨Z1519,(R (R Z5730 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u113 Z2526 113),(R Z6387 u88 88),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3324,Z6970,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3418,Z6998,(R u65 Z19 65)⟩,⟨(R u79 Z742 79),(R Z4945 u76 76),Z7622,(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5752 u32 32) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2551 49),Z6440,(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3642,Z7114,(R u1 Z201 1)⟩,⟨Z987,Z5206,Z7837,Z987⟩,⟨Z1977,Z6030,Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6618,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u104 Z383 104),Z3830,(R Z7224 u82 82),(R u104 Z383 104)⟩,⟨Z1186,(R (R Z5341 u32 32) u96 96),Z1186,Z1186⟩,⟨Z2179,Z6134,Z2179,Z2179⟩,⟨(R u127 Z3062 127),(R Z6778 u83 83),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z618,(R (R (R Z4542 u32 32) u96 96) u120 120),(R Z7410 u88 88),Z618⟩,⟨Z1398,(R (R Z5547 u90 90) u100 100),Z1398,Z1398⟩,⟨Z2371,(R Z6280 u83 83),Z2371,Z2371⟩,⟨(R u118 Z3223 118),Z6900,(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3465,(R Z7038 u82 82),(R u1 Z36 1)⟩,⟨(R u15 Z759 15),(R (R (R Z5006 u32 32) u76 76) u96 96),Z7657,(R u15 Z759 15)⟩,⟨(R Z1763 u102 102),Z5843,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2634 113),Z6483,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z255,Z3677,Z7141,Z255⟩,⟨Z1038,(R (R Z5247 u32 32) u96 96),Z1038,Z1038⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u120 120),Z6054,(R (R u104 (R Z2081 u100 100) 104) u120 120),(R (R u104 (R Z2081 u100 100) 104) u120 120)⟩,⟨(R u49 Z2932 49),Z6699,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3868,(R Z7249 u82 82),(R u65 Z440 65)⟩,⟨Z1259,(R (R Z5379 u100 100) u120 120),Z1259,Z1259⟩,⟨(R u108 Z2269 108),Z6166,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨Z3101,(R Z6805 u88 88),Z3101,Z3101⟩⟩,⟨⟨Z669,(R (R Z4757 u32 32) u96 96),(R Z7490 u88 88),Z669⟩,⟨Z1447,(R (R Z5602 u32 32) u96 96),Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6315,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3252 127),(R Z6926 u83 83),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z88,Z3524,(R Z7062 u83 83),Z88⟩,⟨Z885,Z5069,Z7702,Z885⟩,⟨(R Z1814 u100 100),Z5955,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R Z2697 u100 100),Z6523,(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨Z290,Z3719,(R (R Z7177 u82 82) u83 83),Z290⟩,⟨Z1076,(R Z5276 u100 100),Z1076,Z1076⟩,⟨Z2130,Z6080,Z2130,Z2130⟩,⟨Z2986,(R Z6731 u82 82),Z2986,Z2986⟩⟩,⟨⟨Z484,(R (R (R Z4078 u32 32) u76 76) u96 96),(R Z7289 u82 82),Z484⟩,⟨Z1294,(R (R Z5432 u32 32) u96 96),Z1294,Z1294⟩,⟨Z2319,(R Z6198 u82 82),Z2319,Z2319⟩,⟨(R u63 Z3127 63),Z6831,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z696,(R (R Z4816 u90 90) u100 100),(R Z7521 u88 88),Z696⟩,⟨Z1495,(R (R (R Z5709 u32 32) u96 96) u100 100),Z1495,Z1495⟩,⟨(R u104 Z2495 104),(R Z6359 u88 88),(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨(R u63 Z3269 63),(R Z6949 u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z158,Z3575,(R Z7089 u88 88),Z158⟩,⟨Z971,(R (R Z5140 u32 32) u96 96),Z7755,Z971⟩,⟨Z1886,Z5983,Z1886,Z1886⟩,⟨(R u118 Z2797 118),Z6566,(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u79 Z340 79),Z3762,(R Z7201 u82 82),(R u79 Z340 79)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z5313 u90 90),(R (R Z1123 u82 82) u88 88),(R (R Z1123 u82 82) u88 88)⟩,⟨(R Z2159 u44 44),(R Z6108 u83 83),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R Z3015 u90 90),(R Z6751 u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4394 u90 90),(R Z7356 u83 83),(R u79 Z550 79)⟩,⟨Z1341,(R (R Z5511 u90 90) u100 100),Z1341,Z1341⟩,⟨Z2352,(R Z6242 u83 83),Z2352,Z2352⟩,⟨(R Z3199 u54 54),Z6870,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩,⟨⟨Z717,Z4899,(R Z7556 u88 88),Z717⟩,⟨Z1535,(R (R Z5734 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u113 Z2530 113),(R Z6398 u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3335,Z6974,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3434,Z7008,(R u65 Z23 65)⟩,⟨(R u79 Z746 79),(R (R (R (R Z4968 u32 32) u76 76) u90 90) u96 96),Z7633,(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5769 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u118 (R u113 Z2572 113) 118),Z6455,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨(R u65 Z221 65),Z3651,Z7119,(R u65 Z221 65)⟩,⟨Z1016,Z5214,Z1016,Z1016⟩,⟨(R u104 Z2004 104),(R Z6035 u82 82),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2866,Z6627,Z2866,Z2866⟩⟩,⟨⟨(R u104 Z394 104),Z3847,(R Z7229 u82 82),(R u104 Z394 104)⟩,⟨Z1194,(R (R Z5352 u32 32) u96 96),Z1194,Z1194⟩,⟨Z2187,Z6139,Z2187,Z2187⟩,⟨Z3073,Z6784,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z4548 u32 32) u96 96),Z7434,(R u15 Z622 15)⟩,⟨Z1408,(R Z5567 u90 90),Z1408,Z1408⟩,⟨Z2381,(R Z6290 u83 83),Z2381,Z2381⟩,⟨(R u63 Z3234 63),(R Z6904 u82 82),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3491,(R Z7042 u82 82),(R u1 Z40 1)⟩,⟨(R u15 Z765 15),(R (R (R Z5010 u32 32) u76 76) u96 96),Z7674,(R u15 Z765 15)⟩,⟨Z1782,(R Z5850 u120 120),Z1782,Z1782⟩,⟨Z2664,Z6496,Z2664,Z2664⟩⟩,⟨⟨Z261,Z3684,Z7148,Z261⟩,⟨Z1048,(R (R Z5261 u32 32) u96 96),Z1048,Z1048⟩,⟨Z2104,Z6060,Z2104,Z2104⟩,⟨(R u113 Z2947 113),Z6713,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3876,(R Z7256 u82 82),(R u65 Z449 65)⟩,⟨Z1277,Z5392,Z1277,Z1277⟩,⟨(R u108 (R Z2289 u100 100) 108),(R Z6174 u82 82),(R u108 (R Z2289 u100 100) 108),(R u108 (R Z2289 u100 100) 108)⟩,⟨Z3108,Z6814,Z3108,Z3108⟩⟩,⟨⟨Z679,Z4768,(R Z7502 u88 88),Z679⟩,⟨Z1471,(R (R Z5607 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6326,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3256 127),Z6934,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3538,Z7069,(R u1 Z101 1)⟩,⟨Z889,Z5081,Z7711,Z889⟩,⟨Z1822,Z5959,Z1822,Z1822⟩,⟨(R u49 Z2713 49),Z6535,(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R Z297 u102 102),Z3733,(R (R Z7184 u82 82) u83 83),(R Z297 u102 102)⟩,⟨Z1081,Z5292,Z1081,Z1081⟩,⟨Z2135,Z6088,Z2135,Z2135⟩,⟨Z2990,Z6735,Z2990,Z2990⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4174,(R (R Z7309 u83 83) u88 88),(R (R Z506 u76 76) u90 90)⟩,⟨Z1298,(R (R (R Z5454 u32 32) u96 96) u100 100),Z1298,Z1298⟩,⟨Z2338,(R Z6204 u82 82),Z2338,Z2338⟩,⟨(R u127 Z3152 127),Z6838,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z704,(R (R Z4838 u32 32) u96 96),(R Z7527 u88 88),Z704⟩,⟨Z1500,(R (R (R Z5713 u32 32) u96 96) u100 100),Z1500,Z1500⟩,⟨(R u49 Z2509 49),(R Z6366 u88 88),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3293 127),(R Z6955 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z162,Z3589,Z7095,Z162⟩,⟨Z975,(R (R (R Z5145 u32 32) u96 96) u120 120),Z7765,Z975⟩,⟨(R Z1918 u102 102),Z5995,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R (R u118 (R Z2803 u102 102) 118) u120 120),Z6578,(R (R u118 (R Z2803 u102 102) 118) u120 120),(R (R u118 (R Z2803 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z346 79),Z3771,(R (R Z7205 u82 82) u88 88),(R u79 Z346 79)⟩,⟨Z1136,Z5320,Z1136,Z1136⟩,⟨(R u108 Z2165 108),(R Z6114 u88 88),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨(R u63 Z3019 63),(R Z6755 u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4428 u32 32) u96 96),(R Z7371 u83 83),(R u79 Z557 79)⟩,⟨Z1366,(R (R Z5522 u90 90) u100 100),Z1366,Z1366⟩,⟨(R u38 Z2357 38),(R Z6250 u83 83),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R Z3203 u54 54),Z6880,(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩,⟨⟨Z721,(R (R (R Z4910 u32 32) u76 76) u96 96),Z7567,Z721⟩,⟨(R (R Z1548 u90 90) u96 96),(R (R Z5738 u32 32) u96 96),(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u113 Z2534 113),Z6410,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,Z6981,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3451,Z7015,(R u65 Z27 65)⟩,⟨(R u79 Z750 79),(R (R (R Z4976 u76 76) u90 90) u120 120),Z7642,(R u79 Z750 79)⟩,⟨(R u38 Z1723 38),(R Z5775 u100 100),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2597 49),Z6463,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3658,Z7125,(R u65 Z232 65)⟩,⟨(R (R Z1020 u82 82) u83 83),(R (R Z5225 u90 90) u100 100),(R (R Z1020 u82 82) u83 83),(R (R Z1020 u82 82) u83 83)⟩,⟨(R u104 Z2010 104),Z6042,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R (R Z2883 u40 40) u54 54),Z6663,(R (R Z2883 u40 40) u54 54),(R (R Z2883 u40 40) u54 54)⟩⟩,⟨⟨(R u1 Z411 1),Z3858,(R Z7237 u82 82),(R u1 Z411 1)⟩,⟨(R Z1203 u32 32),(R (R Z5366 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u108 Z2217 108),Z6148,(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R Z3092 u44 44),(R Z6793 u88 88),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4684 u120 120),Z7444,(R u79 Z646 79)⟩,⟨Z1418,(R Z5577 u90 90),Z1418,Z1418⟩,⟨Z2390,(R Z6295 u88 88),Z2390,Z2390⟩,⟨(R u63 Z3239 63),(R Z6908 u82 82),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R Z7047 u82 82),(R u1 Z44 1)⟩,⟨(R u79 Z793 79),(R Z5047 u76 76),Z7686,(R u79 Z793 79)⟩,⟨Z1788,(R Z5870 u120 120),Z1788,Z1788⟩,⟨Z2669,Z6504,Z2669,Z2669⟩⟩,⟨⟨(R u38 Z267 38),Z3701,Z7160,(R u38 Z267 38)⟩,⟨Z1057,(R (R (R Z5265 u32 32) u96 96) u120 120),Z1057,Z1057⟩,⟨Z2109,Z6066,Z2109,Z2109⟩,⟨(R u113 Z2956 113),Z6719,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z460,Z3880,(R Z7266 u82 82),Z460⟩,⟨(R Z1285 u90 90),Z5408,(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u108 (R (R Z2293 u76 76) u100 100) 108),(R Z6182 u82 82),(R u108 (R (R Z2293 u76 76) u100 100) 108),(R u108 (R (R Z2293 u76 76) u100 100) 108)⟩,⟨Z3112,Z6819,Z3112,Z3112⟩⟩,⟨⟨Z688,(R Z4781 u120 120),(R Z7508 u88 88),Z688⟩,⟨Z1481,(R (R (R Z5653 u32 32) u96 96) u100 100),Z1481,Z1481⟩,⟨Z2454,Z6338,Z2454,Z2454⟩,⟨(R u127 Z3260 127),Z6938,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3551,Z7078,(R u65 Z118 65)⟩,⟨Z927,(R (R Z5105 u90 90) u100 100),Z7731,Z927⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5964 u82 82),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u118 (R u113 Z2732 113) 118),Z6546,(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨(R u15 Z308 15),Z3741,(R Z7189 u82 82),(R u15 Z308 15)⟩,⟨Z1088,Z5297,Z1088,Z1088⟩,⟨Z2143,Z6098,Z2143,Z2143⟩,⟨Z2997,Z6739,Z2997,Z2997⟩⟩,⟨⟨(R Z510 u90 90),(R (R Z4212 u32 32) u96 96),(R Z7331 u83 83),(R Z510 u90 90)⟩,⟨Z1302,(R (R Z5460 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2343,(R Z6219 u82 82),Z2343,Z2343⟩,⟨(R u127 Z3163 127),Z6845,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z708,(R (R Z4855 u32 32) u96 96),(R Z7536 u88 88),Z708⟩,⟨Z1508,(R (R Z5725 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u49 Z2515 49),(R Z6372 u88 88),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3318,Z6960,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z179,Z3602,Z7101,Z179⟩,⟨Z979,Z5174,Z7791,Z979⟩,⟨Z1923,Z6013,Z1923,Z1923⟩,⟨(R u63 Z2808 63),Z6591,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨Z359,Z3794,(R (R Z7212 u82 82) u88 88),Z359⟩,⟨Z1171,(R (R (R Z5329 u32 32) u90 90) u96 96),Z1171,Z1171⟩,⟨Z2170,Z6119,Z2170,Z2170⟩,⟨(R u63 Z3037 63),(R Z6761 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z579,(R (R (R Z4514 u32 32) u96 96) u100 100),(R Z7384 u83 83),Z579⟩,⟨(R Z1388 u83 83),(R (R (R Z5535 u32 32) u90 90) u96 96),(R Z1388 u83 83),(R Z1388 u83 83)⟩,⟨Z2361,(R Z6256 u83 83),Z2361,Z2361⟩,⟨(R u118 Z3212 118),(R Z6887 u88 88),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4925 u76 76),Z7584,(R u15 Z727 15)⟩,⟨Z1553,(R (R Z5743 u32 32) u96 96),Z1553,Z1553⟩,⟨(R u113 Z2538 113),Z6420,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3393,Z6986,Z3393,Z3393⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3412,Z6993,(R u1 Z9 1)⟩,⟨(R u15 Z735 15),(R (R Z4938 u76 76) u90 90),Z7601,(R u15 Z735 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5749 u32 32) u96 96),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2545 49),Z6436,(R u49 Z2545 49),(R u49 Z2545 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3637,Z7109,(R (R Z193 u76 76) u100 100)⟩,⟨Z984,(R Z5198 u100 100),Z7807,Z984⟩,⟨(R (R (R u38 Z1945 38) u40 40) u54 54),Z6026,(R (R (R u38 Z1945 38) u40 40) u54 54),(R (R (R u38 Z1945 38) u40 40) u54 54)⟩,⟨(R u63 Z2826 63),Z6614,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z378 u40 40),Z3827,(R Z7218 u82 82),(R Z378 u40 40)⟩,⟨(R Z1181 u83 83),(R Z5336 u90 90),(R Z1181 u83 83),(R Z1181 u83 83)⟩,⟨(R u108 Z2176 108),Z6130,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u127 Z3056 127),(R Z6768 u83 83),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4536 u32 32) u96 96),(R Z7400 u88 88),(R Z589 u44 44)⟩,⟨Z1394,(R (R (R Z5540 u32 32) u90 90) u96 96),Z1394,Z1394⟩,⟨(R u38 Z2366 38),(R Z6272 u83 83),(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u118 Z3220 118),Z6895,(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,Z7033,(R u65 Z32 65)⟩,⟨(R u79 Z755 79),(R (R (R (R Z5002 u32 32) u76 76) u96 96) u100 100),Z7649,(R u79 Z755 79)⟩,⟨(R (R Z1760 u100 100) u102 102),Z5824,(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2622 113),Z6479,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨Z244,Z3670,Z7133,Z244⟩,⟨Z1031,(R (R Z5236 u32 32) u96 96),Z1031,Z1031⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),Z6050,(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R u49 Z2917 49),Z6691,(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u1 Z426 1),Z3863,(R Z7245 u82 82),(R u1 Z426 1)⟩,⟨Z1248,(R (R Z5372 u32 32) u96 96),Z1248,Z1248⟩,⟨(R u108 Z2225 108),Z6158,(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R Z3097 u44 44),(R Z6800 u88 88),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4749 u76 76),Z7465,(R u79 Z658 79)⟩,⟨(R (R Z1444 u76 76) u90 90),(R (R (R Z5598 u32 32) u96 96) u100 100),(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨(R Z2399 u102 102),Z6311,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u127 Z3249 127),(R Z6916 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3517,(R Z7057 u83 83),(R u65 Z66 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z5065,Z7694,(R u49 (R u1 Z831 1) 49)⟩,⟨Z1810,Z5915,Z1810,Z1810⟩,⟨(R (R Z2694 u100 100) u120 120),Z6519,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩⟩,⟨⟨Z284,Z3710,(R (R (R Z7174 u82 82) u83 83) u88 88),Z284⟩,⟨Z1072,(R Z5271 u100 100),Z1072,Z1072⟩,⟨Z2122,Z6072,Z2122,Z2122⟩,⟨Z2978,Z6727,Z2978,Z2978⟩⟩,⟨⟨Z478,Z3886,(R Z7280 u82 82),Z478⟩,⟨Z1291,(R (R (R Z5420 u32 32) u90 90) u96 96),Z1291,Z1291⟩,⟨Z2304,(R Z6194 u82 82),Z2304,Z2304⟩,⟨(R u108 Z3117 108),Z6828,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨Z693,(R (R Z4802 u32 32) u96 96),(R Z7514 u88 88),Z693⟩,⟨Z1492,(R (R Z5661 u32 32) u96 96),Z1492,Z1492⟩,⟨(R (R Z2479 u40 40) u44 44),(R Z6354 u88 88),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u63 Z3265 63),(R Z6946 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z150,Z3561,(R Z7085 u88 88),Z150⟩,⟨Z940,(R (R Z5116 u32 32) u96 96),Z7744,Z940⟩,⟨(R u38 Z1879 38),(R Z5975 u88 88),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2744 113),Z6558,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u79 Z331 79),Z3759,(R Z7194 u82 82),(R u79 Z331 79)⟩,⟨(R u118 Z1111 118),Z5309,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2154,(R Z6104 u82 82),Z2154,Z2154⟩,⟨Z3012,(R (R Z6748 u82 82) u83 83),Z3012,Z3012⟩⟩,⟨⟨(R u15 Z518 15),(R (R (R Z4378 u32 32) u90 90) u96 96),(R Z7350 u83 83),(R u15 Z518 15)⟩,⟨Z1307,Z5505,Z1307,Z1307⟩,⟨Z2349,(R Z6230 u82 82),Z2349,Z2349⟩,⟨Z3184,Z6857,Z3184,Z3184⟩⟩,⟨⟨Z714,(R Z4864 u100 100),(R Z7545 u88 88),Z714⟩,⟨Z1520,(R (R Z5731 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u113 Z2527 113),(R Z6388 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3325,Z6971,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3420,Z7000,(R u65 Z20 65)⟩,⟨(R u79 Z743 79),(R (R (R Z4955 u32 32) u76 76) u96 96),Z7627,(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5761 u100 100),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u118 (R u113 Z2568 113) 118),Z6446,(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨(R u1 Z207 1),Z3644,Z7115,(R u1 Z207 1)⟩,⟨Z988,(R Z5208 u90 90),Z7839,Z988⟩,⟨(R Z2001 u40 40),Z6031,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),Z6619,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u104 Z386 104),Z3831,(R Z7226 u82 82),(R u104 Z386 104)⟩,⟨Z1188,Z5345,Z1188,Z1188⟩,⟨Z2180,Z6135,Z2180,Z2180⟩,⟨(R u127 Z3063 127),(R Z6779 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z4543 u32 32) u96 96) u120 120),Z7422,(R u15 Z619 15)⟩,⟨Z1402,(R (R (R Z5548 u90 90) u100 100) u120 120),Z1402,Z1402⟩,⟨Z2377,(R Z6282 u83 83),Z2377,Z2377⟩,⟨Z3226,(R (R Z6901 u82 82) u83 83),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3467,(R (R Z7039 u82 82) u88 88),(R u1 Z37 1)⟩,⟨(R u15 Z760 15),(R (R (R Z5007 u32 32) u76 76) u96 96),Z7659,(R u15 Z760 15)⟩,⟨Z1765,Z5846,Z1765,Z1765⟩,⟨(R Z2645 u83 83),Z6490,(R Z2645 u83 83),(R Z2645 u83 83)⟩⟩,⟨⟨(R u38 Z256 38),Z3680,Z7142,(R u38 Z256 38)⟩,⟨Z1044,Z5250,Z1044,Z1044⟩,⟨(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),Z6055,(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2082 u100 100) u102 102) 104) u120 120)⟩,⟨(R u113 Z2940 113),Z6706,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3873,(R Z7251 u82 82),(R u65 Z441 65)⟩,⟨Z1260,(R Z5380 u100 100),Z1260,Z1260⟩,⟨(R u108 Z2271 108),Z6168,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u108 Z3105 108),Z6806,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z671,(R Z4758 u100 100),(R Z7491 u88 88),Z671⟩,⟨Z1452,(R (R Z5604 u32 32) u96 96),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6318,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3253 127),(R Z6928 u83 83),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3525,(R Z7064 u83 83),(R u1 Z89 1)⟩,⟨Z886,(R Z5074 u90 90),Z7704,Z886⟩,⟨(R Z1815 u100 100),Z5956,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R (R Z2698 u100 100) u120 120),Z6530,(R (R Z2698 u100 100) u120 120),(R (R Z2698 u100 100) u120 120)⟩⟩,⟨⟨Z294,Z3721,(R (R Z7178 u82 82) u83 83),Z294⟩,⟨Z1077,Z5285,Z1077,Z1077⟩,⟨Z2131,Z6085,Z2131,Z2131⟩,⟨Z2987,(R Z6732 u83 83),Z2987,Z2987⟩⟩,⟨⟨Z485,(R (R (R Z4080 u32 32) u76 76) u96 96),(R Z7291 u82 82),Z485⟩,⟨Z1295,Z5436,Z1295,Z1295⟩,⟨Z2326,(R Z6199 u82 82),Z2326,Z2326⟩,⟨(R u63 Z3128 63),Z6833,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z697,(R Z4819 u90 90),(R Z7522 u88 88),Z697⟩,⟨Z1496,(R (R (R Z5710 u32 32) u96 96) u100 100),Z1496,Z1496⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z6362 u88 88),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨(R u63 Z3270 63),(R Z6950 u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z159,Z3578,(R Z7091 u88 88),Z159⟩,⟨Z972,(R (R Z5141 u32 32) u96 96),Z7756,Z972⟩,⟨Z1897,Z5986,Z1897,Z1897⟩,⟨(R (R u118 (R Z2800 u102 102) 118) u120 120),Z6567,(R (R u118 (R Z2800 u102 102) 118) u120 120),(R (R u118 (R Z2800 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z341 79),Z3763,(R (R Z7202 u82 82) u88 88),(R u79 Z341 79)⟩,⟨Z1129,Z5314,Z1129,Z1129⟩,⟨(R Z2162 u44 44),Z6110,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R Z3016 u90 90),(R Z6752 u82 82),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4398 u90 90),(R Z7358 u83 83),(R u79 Z551 79)⟩,⟨Z1343,(R Z5514 u90 90),Z1343,Z1343⟩,⟨(R u38 Z2353 38),(R Z6244 u83 83),(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨Z3200,Z6871,Z3200,Z3200⟩⟩,⟨⟨Z718,(R Z4901 u120 120),(R Z7561 u88 88),Z718⟩,⟨Z1536,(R (R (R Z5735 u32 32) u96 96) u120 120),Z1536,Z1536⟩,⟨(R u113 Z2531 113),(R Z6399 u88 88),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3351,Z6976,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3436,Z7010,(R u65 Z24 65)⟩,⟨(R u79 Z747 79),(R (R (R Z4969 u76 76) u90 90) u100 100),Z7634,(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5770 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u118 (R u113 Z2573 113) 118),Z6458,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨(R u65 Z225 65),Z3652,Z7120,(R u65 Z225 65)⟩,⟨(R (R (R Z1017 u82 82) u83 83) u88 88),(R Z5222 u90 90),(R (R (R Z1017 u82 82) u83 83) u88 88),(R (R (R Z1017 u82 82) u83 83) u88 88)⟩,⟨(R u104 Z2006 104),(R Z6036 u82 82),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2877,Z6658,Z2877,Z2877⟩⟩,⟨⟨(R u104 Z397 104),Z3848,(R Z7230 u82 82),(R u104 Z397 104)⟩,⟨Z1195,Z5356,Z1195,Z1195⟩,⟨Z2189,Z6140,Z2189,Z2189⟩,⟨Z3082,Z6789,Z3082,Z3082⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z4552 u32 32) u96 96),Z7435,(R u15 Z633 15)⟩,⟨Z1409,(R Z5568 u90 90),Z1409,Z1409⟩,⟨Z2384,(R Z6291 u83 83),Z2384,Z2384⟩,⟨(R u63 Z3235 63),(R Z6905 u82 82),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3493,(R Z7043 u82 82),(R u1 Z41 1)⟩,⟨(R u15 Z767 15),(R (R (R Z5011 u32 32) u76 76) u96 96),Z7677,(R u15 Z767 15)⟩,⟨Z1785,Z5853,Z1785,Z1785⟩,⟨Z2665,Z6499,Z2665,Z2665⟩⟩,⟨⟨(R u38 Z262 38),Z3686,Z7149,(R u38 Z262 38)⟩,⟨Z1051,(R (R Z5262 u32 32) u96 96),Z1051,Z1051⟩,⟨Z2105,Z6062,Z2105,Z2105⟩,⟨(R u113 Z2952 113),(R Z6714 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3877,(R Z7259 u82 82),(R u65 Z450 65)⟩,⟨Z1280,Z5398,Z1280,Z1280⟩,⟨(R u108 (R (R Z2290 u76 76) u100 100) 108),(R Z6175 u82 82),(R u108 (R (R Z2290 u76 76) u100 100) 108),(R u108 (R (R Z2290 u76 76) u100 100) 108)⟩,⟨(R u108 Z3109 108),Z6815,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z682,(R Z4770 u90 90),(R Z7503 u88 88),Z682⟩,⟨Z1478,(R Z5640 u120 120),Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6327,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3257 127),Z6935,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3545,Z7071,(R u1 Z104 1)⟩,⟨Z922,Z5084,Z7720,Z922⟩,⟨Z1828,Z5960,Z1828,Z1828⟩,⟨(R u49 Z2719 49),Z6538,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R Z298 u102 102),Z3735,(R (R Z7185 u82 82) u83 83),(R Z298 u102 102)⟩,⟨Z1082,Z5294,Z1082,Z1082⟩,⟨Z2136,Z6090,Z2136,Z2136⟩,⟨Z2991,Z6736,Z2991,Z2991⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4209 u32 32) u96 96),(R (R Z7310 u83 83) u88 88),(R Z507 u76 76)⟩,⟨Z1299,(R (R Z5457 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2339,(R Z6210 u82 82),Z2339,Z2339⟩,⟨(R u127 Z3153 127),Z6839,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z705,(R (R (R Z4849 u32 32) u96 96) u100 100),(R Z7528 u88 88),Z705⟩,⟨Z1505,(R (R (R (R Z5714 u32 32) u96 96) u100 100) u120 120),Z1505,Z1505⟩,⟨(R u49 Z2510 49),(R Z6367 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3296 127),(R Z6956 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z164,Z3591,Z7096,Z164⟩,⟨Z976,(R (R Z5146 u32 32) u96 96),Z7767,Z976⟩,⟨(R Z1919 u102 102),Z5999,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u118 (R Z2804 u102 102) 118),Z6579,(R u118 (R Z2804 u102 102) 118),(R u118 (R Z2804 u102 102) 118)⟩⟩,⟨⟨Z349,Z3773,(R (R Z7206 u82 82) u88 88),Z349⟩,⟨Z1141,Z5323,Z1141,Z1141⟩,⟨(R u108 Z2166 108),(R Z6115 u88 88),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u63 Z3023 63),(R Z6756 u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4470 u32 32) u96 96),(R Z7373 u83 83),(R Z562 u76 76)⟩,⟨Z1370,(R Z5525 u90 90),Z1370,Z1370⟩,⟨Z2358,(R Z6252 u83 83),Z2358,Z2358⟩,⟨(R u118 Z3208 118),Z6882,(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩,⟨⟨Z722,(R Z4921 u76 76),Z7577,Z722⟩,⟨(R (R Z1549 u90 90) u96 96),(R (R Z5739 u32 32) u96 96),(R (R Z1549 u90 90) u96 96),(R (R Z1549 u90 90) u96 96)⟩,⟨(R u113 Z2535 113),Z6411,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3375,Z6982,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3452,Z7023,(R u65 Z28 65)⟩,⟨(R u79 Z751 79),(R (R Z4978 u76 76) u90 90),Z7643,(R u79 Z751 79)⟩,⟨(R u38 Z1724 38),(R Z5779 u100 100),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨(R u49 Z2598 49),Z6464,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3661,Z7127,(R u65 Z233 65)⟩,⟨(R (R Z1021 u83 83) u88 88),(R Z5228 u90 90),(R (R Z1021 u83 83) u88 88),(R (R Z1021 u83 83) u88 88)⟩,⟨(R u104 Z2013 104),Z6043,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R Z2884 u40 40),Z6664,(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3859,(R Z7238 u82 82),(R u1 Z414 1)⟩,⟨(R Z1207 u32 32),(R (R Z5367 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u108 Z2218 108),Z6153,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3093,(R Z6794 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u79 Z647 79),(R Z4735 u76 76),Z7445,(R u79 Z647 79)⟩,⟨Z1429,(R Z5580 u90 90),Z1429,Z1429⟩,⟨Z2393,Z6298,Z2393,Z2393⟩,⟨(R u63 Z3241 63),(R Z6909 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3500,(R Z7049 u82 82),(R u1 Z45 1)⟩,⟨(R (R Z810 u76 76) u96 96),(R (R Z5054 u76 76) u120 120),Z7688,(R (R Z810 u76 76) u96 96)⟩,⟨Z1789,Z5879,Z1789,Z1789⟩,⟨Z2670,Z6510,Z2670,Z2670⟩⟩,⟨⟨Z268,Z3703,Z7162,Z268⟩,⟨Z1058,(R (R Z5266 u32 32) u96 96),Z1058,Z1058⟩,⟨Z2110,Z6067,Z2110,Z2110⟩,⟨(R u113 Z2958 113),Z6720,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z465,Z3881,(R Z7268 u82 82),Z465⟩,⟨(R Z1286 u90 90),(R Z5412 u120 120),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u108 (R (R Z2294 u76 76) u100 100) 108),(R Z6186 u82 82),(R u108 (R (R Z2294 u76 76) u100 100) 108),(R u108 (R (R Z2294 u76 76) u100 100) 108)⟩,⟨(R u108 Z3113 108),Z6820,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨Z689,(R Z4785 u90 90),(R Z7509 u88 88),Z689⟩,⟨Z1482,(R (R Z5656 u32 32) u96 96),Z1482,Z1482⟩,⟨(R (R Z2475 u40 40) u44 44),Z6339,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3261 127),Z6940,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3553,Z7081,(R u65 Z127 65)⟩,⟨Z934,(R Z5108 u90 90),Z7735,Z934⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5966 u83 83),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u118 (R u113 Z2733 113) 118),Z6547,(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u15 Z309 15),Z3747,(R Z7190 u82 82),(R u15 Z309 15)⟩,⟨Z1090,Z5303,Z1090,Z1090⟩,⟨Z2144,Z6099,Z2144,Z2144⟩,⟨Z3002,Z6740,Z3002,Z3002⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R (R Z4270 u32 32) u96 96),(R Z7333 u83 83),(R (R Z511 u76 76) u90 90)⟩,⟨Z1303,(R (R (R Z5461 u32 32) u96 96) u120 120),Z1303,Z1303⟩,⟨Z2344,(R Z6220 u82 82),Z2344,Z2344⟩,⟨(R u127 Z3164 127),Z6847,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z709,(R (R (R Z4856 u32 32) u96 96) u120 120),(R Z7538 u88 88),Z709⟩,⟨Z1510,(R (R Z5726 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u49 Z2518 49),(R Z6378 u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3319,Z6961,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3613,Z7104,(R Z188 u76 76)⟩,⟨Z980,Z5179,Z7793,Z980⟩,⟨(R u38 Z1929 38),Z6015,(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2811 63),Z6592,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z365,Z3799,(R (R Z7214 u82 82) u88 88),Z365⟩,⟨(R (R Z1176 u83 83) u88 88),(R (R Z5330 u90 90) u100 100),(R (R Z1176 u83 83) u88 88),(R (R Z1176 u83 83) u88 88)⟩,⟨Z2172,Z6120,Z2172,Z2172⟩,⟨(R u127 Z3045 127),(R Z6763 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z582,(R (R (R Z4516 u32 32) u96 96) u100 100),(R Z7387 u83 83),Z582⟩,⟨(R Z1389 u83 83),(R (R (R Z5536 u32 32) u90 90) u96 96),(R Z1389 u83 83),(R Z1389 u83 83)⟩,⟨(R u38 Z2362 38),(R Z6259 u83 83),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u118 Z3214 118),Z6889,(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩,⟨⟨(R u15 Z728 15),(R (R (R Z4926 u32 32) u76 76) u96 96),Z7587,(R u15 Z728 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R (R Z5744 u32 32) u96 96) u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2540 113),Z6426,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3394,Z6988,Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3413,Z6995,(R u1 Z12 1)⟩,⟨(R u15 Z739 15),(R (R (R Z4941 u32 32) u76 76) u96 96),Z7604,(R u15 Z739 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5750 u32 32) u96 96) u120 120),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2549 49),Z6438,(R u49 Z2549 49),(R u49 Z2549 49)⟩⟩,⟨⟨Z194,Z3639,Z7110,Z194⟩,⟨Z985,Z5204,Z7812,Z985⟩,⟨(R (R (R u38 Z1948 38) u40 40) u54 54),Z6027,(R (R (R u38 Z1948 38) u40 40) u54 54),(R (R (R u38 Z1948 38) u40 40) u54 54)⟩,⟨(R u127 Z2846 127),Z6615,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z379 u40 40),Z3828,(R Z7219 u82 82),(R Z379 u40 40)⟩,⟨Z1183,(R (R Z5337 u90 90) u120 120),Z1183,Z1183⟩,⟨(R u108 Z2177 108),Z6131,(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨(R u127 Z3057 127),(R Z6775 u83 83),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4540 u32 32) u96 96),(R Z7401 u88 88),(R Z590 u44 44)⟩,⟨Z1396,(R (R (R Z5541 u32 32) u90 90) u96 96),Z1396,Z1396⟩,⟨Z2367,(R Z6278 u83 83),Z2367,Z2367⟩,⟨(R u118 Z3221 118),Z6897,(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,Z7035,(R u65 Z34 65)⟩,⟨(R u79 Z757 79),(R (R (R Z5004 u32 32) u76 76) u96 96),Z7651,(R u79 Z757 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5828,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2623 113),Z6480,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨Z247,Z3672,Z7134,Z247⟩,⟨Z1032,(R Z5237 u100 100),Z1032,Z1032⟩,⟨(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),Z6051,(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120),(R (R u104 (R (R Z2079 u100 100) u102 102) 104) u120 120)⟩,⟨(R u49 Z2920 49),Z6692,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3864,(R Z7247 u82 82),(R u65 Z434 65)⟩,⟨Z1256,(R Z5375 u100 100),Z1256,Z1256⟩,⟨Z2231,Z6159,Z2231,Z2231⟩,⟨Z3099,(R Z6802 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z659 79),Z4751,Z7467,(R u79 Z659 79)⟩,⟨(R (R Z1445 u76 76) u96 96),(R (R Z5600 u32 32) u96 96),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R Z2400 u102 102),Z6312,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3250 127),(R (R Z6918 u83 83) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3519,(R Z7058 u83 83),(R u65 Z68 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z5066,Z7696,(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1812 u100 100),Z5943,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R Z2695 u120 120),Z6520,(R Z2695 u120 120),(R Z2695 u120 120)⟩⟩,⟨⟨Z285,Z3716,(R (R Z7175 u82 82) u83 83),Z285⟩,⟨Z1074,(R Z5273 u100 100),Z1074,Z1074⟩,⟨Z2125,Z6078,Z2125,Z2125⟩,⟨Z2981,Z6728,Z2981,Z2981⟩⟩,⟨⟨Z482,(R (R Z4006 u32 32) u96 96),(R Z7282 u82 82),Z482⟩,⟨Z1292,(R (R Z5421 u90 90) u100 100),Z1292,Z1292⟩,⟨Z2312,(R Z6195 u82 82),Z2312,Z2312⟩,⟨Z3119,Z6829,Z3119,Z3119⟩⟩,⟨⟨Z694,(R Z4813 u90 90),(R Z7518 u88 88),Z694⟩,⟨Z1493,(R (R Z5662 u32 32) u96 96),Z1493,Z1493⟩,⟨(R u108 (R u104 Z2491 104) 108),(R Z6355 u88 88),(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R u63 Z3266 63),(R Z6947 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z152,Z3566,(R Z7086 u88 88),Z152⟩,⟨Z941,(R (R Z5127 u32 32) u96 96),Z7745,Z941⟩,⟨(R u38 Z1880 38),Z5978,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨(R u113 Z2745 113),Z6559,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u79 Z334 79),Z3760,(R Z7198 u82 82),(R u79 Z334 79)⟩,⟨(R u118 Z1112 118),(R Z5311 u120 120),(R u118 Z1112 118),(R u118 Z1112 118)⟩,⟨Z2155,(R Z6106 u83 83),Z2155,Z2155⟩,⟨(R Z3013 u90 90),(R Z6749 u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4380 u32 32) u90 90) u96 96),(R Z7353 u83 83),(R u15 Z519 15)⟩,⟨Z1308,(R Z5509 u90 90),Z1308,Z1308⟩,⟨(R u38 Z2350 38),(R Z6231 u82 82),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨Z3196,Z6860,Z3196,Z3196⟩⟩,⟨⟨Z715,Z4885,(R Z7553 u88 88),Z715⟩,⟨(R Z1526 u32 32),(R (R Z5732 u32 32) u96 96),(R Z1526 u32 32),(R Z1526 u32 32)⟩,⟨(R u113 Z2528 113),(R Z6390 u88 88),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3327,Z6972,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3432,Z7001,(R u65 Z21 65)⟩,⟨(R u79 Z744 79),(R Z4964 u76 76),Z7629,(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5762 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2569 113),Z6450,(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3647,Z7117,(R u1 Z212 1)⟩,⟨Z989,(R (R Z5211 u32 32) u96 96),Z7841,Z989⟩,⟨(R Z2002 u40 40),Z6032,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),Z6620,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z390,Z3832,(R Z7227 u82 82),Z390⟩,⟨Z1189,Z5346,Z1189,Z1189⟩,⟨Z2181,Z6136,Z2181,Z2181⟩,⟨Z3068,Z6782,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z620 15),(R (R (R Z4544 u32 32) u96 96) u120 120),Z7423,(R u15 Z620 15)⟩,⟨Z1403,(R Z5559 u90 90),Z1403,Z1403⟩,⟨Z2378,(R Z6283 u83 83),Z2378,Z2378⟩,⟨(R u63 Z3232 63),(R Z6902 u82 82),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3488,(R Z7040 u82 82),(R u1 Z38 1)⟩,⟨(R u15 Z762 15),(R (R (R Z5008 u32 32) u76 76) u96 96),Z7663,(R u15 Z762 15)⟩,⟨Z1770,(R Z5847 u120 120),Z1770,Z1770⟩,⟨Z2647,Z6494,Z2647,Z2647⟩⟩,⟨⟨(R u38 Z257 38),Z3682,Z7144,(R u38 Z257 38)⟩,⟨Z1045,(R (R (R Z5258 u32 32) u96 96) u100 100),Z1045,Z1045⟩,⟨Z2083,Z6058,Z2083,Z2083⟩,⟨(R u113 Z2943 113),Z6707,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R Z7253 u82 82),(R u65 Z446 65)⟩,⟨Z1273,Z5390,Z1273,Z1273⟩,⟨(R u108 Z2274 108),(R (R Z6170 u82 82) u83 83),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3106,Z6808,Z3106,Z3106⟩⟩,⟨⟨Z676,Z4761,(R Z7500 u88 88),Z676⟩,⟨Z1464,(R (R (R Z5605 u32 32) u96 96) u120 120),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6319,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3254 127),(R Z6929 u83 83),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R Z7067 u83 83),(R u1 Z91 1)⟩,⟨Z887,(R (R Z5077 u32 32) u96 96),Z7708,Z887⟩,⟨Z1817,Z5957,Z1817,Z1817⟩,⟨(R (R Z2699 u100 100) u120 120),Z6531,(R (R Z2699 u100 100) u120 120),(R (R Z2699 u100 100) u120 120)⟩⟩,⟨⟨(R Z295 u102 102),Z3722,(R (R Z7180 u82 82) u83 83),(R Z295 u102 102)⟩,⟨Z1078,Z5287,Z1078,Z1078⟩,⟨Z2133,Z6086,Z2133,Z2133⟩,⟨Z2988,Z6733,Z2988,Z2988⟩⟩,⟨⟨Z492,(R (R Z4146 u32 32) u96 96),(R Z7299 u83 83),Z492⟩,⟨Z1296,(R (R Z5443 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2329,(R Z6202 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3140 63),Z6835,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z702,(R (R Z4827 u32 32) u96 96),(R Z7523 u88 88),Z702⟩,⟨Z1497,(R (R (R Z5711 u32 32) u96 96) u100 100),Z1497,Z1497⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z6363 u88 88),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u63 Z3272 63),(R Z6951 u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z160,Z3579,(R Z7092 u88 88),Z160⟩,⟨Z973,(R (R Z5142 u32 32) u96 96),Z7758,Z973⟩,⟨Z1911,Z5990,Z1911,Z1911⟩,⟨(R (R u118 Z2801 118) u120 120),Z6570,(R (R u118 Z2801 118) u120 120),(R (R u118 Z2801 118) u120 120)⟩⟩,⟨⟨(R u79 Z343 79),Z3764,(R (R Z7203 u82 82) u88 88),(R u79 Z343 79)⟩,⟨Z1130,(R (R Z5316 u32 32) u96 96),Z1130,Z1130⟩,⟨(R u108 Z2163 108),Z6111,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R Z3017 u90 90),(R Z6753 u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4410 u90 90) u120 120),(R Z7359 u83 83),(R u79 Z555 79)⟩,⟨Z1356,(R (R Z5518 u90 90) u120 120),Z1356,Z1356⟩,⟨Z2355,(R Z6246 u83 83),Z2355,Z2355⟩,⟨(R Z3201 u54 54),Z6873,(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩,⟨⟨Z719,(R Z4905 u76 76),(R Z7563 u88 88),Z719⟩,⟨Z1546,(R (R Z5736 u32 32) u96 96),Z1546,Z1546⟩,⟨(R u113 Z2532 113),Z6402,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3352,Z6978,Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3437,Z7012,(R u65 Z25 65)⟩,⟨(R u79 Z748 79),(R (R Z4972 u76 76) u90 90),Z7639,(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5771 u100 100) u120 120),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2575 113),Z6459,(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3654,Z7122,(R u65 Z226 65)⟩,⟨(R (R (R Z1018 u82 82) u83 83) u88 88),(R Z5223 u90 90),(R (R (R Z1018 u82 82) u83 83) u88 88),(R (R (R Z1018 u82 82) u83 83) u88 88)⟩,⟨(R u104 Z2007 104),(R Z6039 u83 83),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R (R Z2880 u40 40) u54 54),Z6659,(R (R Z2880 u40 40) u54 54),(R (R Z2880 u40 40) u54 54)⟩⟩,⟨⟨(R Z400 u88 88),Z3849,(R Z7234 u82 82),(R Z400 u88 88)⟩,⟨Z1198,(R (R (R Z5363 u32 32) u96 96) u100 100),Z1198,Z1198⟩,⟨(R Z2212 u44 44),Z6146,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3084,Z6790,Z3084,Z3084⟩⟩,⟨⟨(R u15 Z634 15),(R Z4562 u100 100),Z7440,(R u15 Z634 15)⟩,⟨Z1410,(R (R Z5569 u90 90) u120 120),Z1410,Z1410⟩,⟨Z2386,(R Z6292 u83 83),Z2386,Z2386⟩,⟨(R u63 Z3237 63),(R Z6906 u82 82),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R Z7044 u82 82),(R u1 Z42 1)⟩,⟨(R u79 Z786 79),(R (R Z5014 u76 76) u100 100),Z7682,(R u79 Z786 79)⟩,⟨Z1786,(R Z5857 u120 120),Z1786,Z1786⟩,⟨Z2666,Z6502,Z2666,Z2666⟩⟩,⟨⟨(R u38 Z263 38),Z3697,Z7151,(R u38 Z263 38)⟩,⟨Z1052,(R (R Z5263 u32 32) u96 96),Z1052,Z1052⟩,⟨Z2107,Z6063,Z2107,Z2107⟩,⟨(R u113 Z2953 113),(R Z6715 u83 83),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z452 65),Z3878,(R Z7262 u82 82),(R u65 Z452 65)⟩,⟨(R Z1282 u90 90),Z5399,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R u108 (R Z2291 u76 76) 108),(R (R Z6178 u82 82) u88 88),(R u108 (R Z2291 u76 76) 108),(R u108 (R Z2291 u76 76) 108)⟩,⟨Z3110,Z6817,Z3110,Z3110⟩⟩,⟨⟨Z683,(R (R Z4773 u32 32) u96 96),(R Z7504 u88 88),Z683⟩,⟨Z1479,Z5643,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6334,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3258 127),Z6936,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3546,Z7072,(R u65 Z115 65)⟩,⟨Z925,(R (R Z5091 u32 32) u96 96),Z7727,Z925⟩,⟨Z1834,(R Z5962 u82 82),Z1834,Z1834⟩,⟨(R u118 (R u113 Z2727 113) 118),Z6539,(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨(R Z299 u102 102),Z3738,(R (R Z7187 u82 82) u83 83),(R Z299 u102 102)⟩,⟨Z1084,(R Z5295 u120 120),Z1084,Z1084⟩,⟨Z2141,Z6091,Z2141,Z2141⟩,⟨Z2992,Z6737,Z2992,Z2992⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R (R Z4210 u32 32) u96 96),(R (R Z7312 u83 83) u88 88),(R (R Z508 u76 76) u90 90)⟩,⟨Z1300,(R (R Z5458 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2340,(R Z6211 u82 82),Z2340,Z2340⟩,⟨(R u127 Z3154 127),Z6842,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z706,(R (R Z4852 u32 32) u96 96),(R Z7530 u88 88),Z706⟩,⟨Z1506,(R (R (R Z5715 u32 32) u96 96) u100 100),Z1506,Z1506⟩,⟨(R u49 Z2511 49),(R Z6370 u88 88),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R Z3316 u96 96) u120 120),(R Z6958 u88 88),(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z165,Z3593,Z7097,Z165⟩,⟨Z977,(R (R Z5147 u32 32) u96 96),Z7772,Z977⟩,⟨(R Z1920 u102 102),Z6006,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R (R u118 (R Z2805 u102 102) 118) u120 120),Z6586,(R (R u118 (R Z2805 u102 102) 118) u120 120),(R (R u118 (R Z2805 u102 102) 118) u120 120)⟩⟩,⟨⟨Z353,Z3774,(R (R Z7207 u82 82) u88 88),Z353⟩,⟨Z1153,(R Z5327 u90 90),Z1153,Z1153⟩,⟨Z2167,(R Z6116 u88 88),Z2167,Z2167⟩,⟨(R u63 Z3024 63),(R Z6758 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z567,(R (R Z4472 u32 32) u96 96),(R Z7374 u83 83),Z567⟩,⟨Z1371,(R (R (R (R Z5532 u32 32) u90 90) u96 96) u100 100),Z1371,Z1371⟩,⟨(R u38 Z2359 38),(R Z6254 u83 83),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨Z3209,(R Z6884 u82 82),Z3209,Z3209⟩⟩,⟨⟨Z723,(R (R Z4923 u76 76) u90 90),Z7578,Z723⟩,⟨(R Z1550 u96 96),(R (R (R Z5740 u32 32) u96 96) u120 120),(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u113 Z2536 113),Z6414,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3378,Z6983,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3454,Z7024,(R u65 Z29 65)⟩,⟨(R u79 Z752 79),(R (R (R Z4980 u32 32) u76 76) u96 96),Z7644,(R u79 Z752 79)⟩,⟨(R u38 Z1725 38),(R Z5785 u100 100),(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨(R u49 Z2607 49),Z6470,(R u49 Z2607 49),(R u49 Z2607 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3663,Z7128,(R u65 Z237 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z5231 u90 90),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2029,(R Z6046 u88 88),Z2029,Z2029⟩,⟨(R (R Z2885 u40 40) u54 54),Z6670,(R (R Z2885 u40 40) u54 54),(R (R Z2885 u40 40) u54 54)⟩⟩,⟨⟨(R u1 Z415 1),Z3860,(R Z7239 u82 82),(R u1 Z415 1)⟩,⟨Z1235,(R (R Z5369 u32 32) u96 96),Z1235,Z1235⟩,⟨(R u108 Z2219 108),Z6154,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R Z3094 u44 44),(R Z6795 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4737 u76 76) u90 90),Z7449,(R u79 Z648 79)⟩,⟨(R (R (R Z1441 u76 76) u90 90) u96 96),(R Z5583 u90 90),(R (R (R Z1441 u76 76) u90 90) u96 96),(R (R (R Z1441 u76 76) u90 90) u96 96)⟩,⟨(R Z2395 u102 102),Z6302,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3244 63),(R Z6911 u82 82),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3501,(R Z7050 u82 82),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z821 1) 49),(R Z5059 u90 90),Z7689,(R u49 (R u1 Z821 1) 49)⟩,⟨Z1791,(R Z5890 u83 83),Z1791,Z1791⟩,⟨Z2671,Z6511,Z2671,Z2671⟩⟩,⟨⟨Z275,Z3704,Z7167,Z275⟩,⟨Z1063,(R (R Z5267 u32 32) u96 96),Z1063,Z1063⟩,⟨Z2112,Z6068,Z2112,Z2112⟩,⟨Z2961,Z6721,Z2961,Z2961⟩⟩,⟨⟨Z471,Z3882,(R Z7269 u82 82),Z471⟩,⟨Z1287,(R Z5415 u120 120),Z1287,Z1287⟩,⟨Z2295,(R Z6187 u82 82),Z2295,Z2295⟩,⟨(R u108 Z3114 108),Z6823,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z690,(R (R Z4788 u32 32) u96 96),(R Z7511 u88 88),Z690⟩,⟨Z1483,(R (R Z5657 u32 32) u96 96),Z1483,Z1483⟩,⟨(R (R Z2476 u40 40) u44 44),Z6346,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨(R u127 Z3262 127),Z6942,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3555,(R Z7082 u88 88),(R u65 Z129 65)⟩,⟨Z935,(R Z5110 u90 90),Z7737,Z935⟩,⟨Z1871,(R Z5968 u83 83),Z1871,Z1871⟩,⟨(R u113 Z2738 113),Z6554,(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u15 Z314 15),Z3749,(R Z7191 u82 82),(R u15 Z314 15)⟩,⟨Z1093,(R Z5304 u120 120),Z1093,Z1093⟩,⟨Z2145,Z6100,Z2145,Z2145⟩,⟨Z3003,Z6744,Z3003,Z3003⟩⟩,⟨⟨Z512,(R (R Z4272 u32 32) u96 96),(R Z7340 u83 83),Z512⟩,⟨Z1304,(R (R Z5462 u32 32) u96 96),Z1304,Z1304⟩,⟨Z2345,(R Z6222 u82 82),Z2345,Z2345⟩,⟨(R u127 Z3165 127),Z6848,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z710,(R (R Z4857 u32 32) u96 96),(R Z7540 u88 88),Z710⟩,⟨Z1517,(R (R Z5727 u32 32) u96 96),Z1517,Z1517⟩,⟨(R u49 Z2524 49),(R Z6379 u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,Z6963,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3620,Z7106,(R (R Z189 u76 76) u100 100)⟩,⟨Z981,Z5183,Z7795,Z981⟩,⟨(R u38 Z1931 38),Z6018,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u63 Z2814 63),Z6599,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z375 u40 40),Z3800,(R Z7215 u82 82),(R Z375 u40 40)⟩,⟨(R (R Z1177 u83 83) u88 88),(R Z5333 u90 90),(R (R Z1177 u83 83) u88 88),(R (R Z1177 u83 83) u88 88)⟩,⟨(R u108 Z2173 108),Z6122,(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u127 Z3049 127),(R Z6764 u83 83),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z586,(R (R Z4524 u32 32) u96 96),(R Z7392 u83 83),Z586⟩,⟨Z1390,(R (R (R Z5537 u32 32) u90 90) u96 96),Z1390,Z1390⟩,⟨(R u38 Z2363 38),(R Z6260 u83 83),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3215,Z6890,Z3215,Z3215⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4927 u76 76) u100 100),Z7589,(R u15 Z730 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5745 u32 32) u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2541,Z6428,Z2541,Z2541⟩,⟨Z3395,Z6989,Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3417,Z6997,(R u1 Z18 1)⟩,⟨(R u15 Z741 15),(R (R Z4942 u76 76) u100 100),Z7611,(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R (R Z5751 u32 32) u96 96) u120 120),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2550 49),Z6439,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,Z7112,(R u1 Z200 1)⟩,⟨Z986,(R Z5205 u120 120),Z7816,Z986⟩,⟨(R (R (R u38 Z1950 38) u40 40) u54 54),Z6028,(R (R (R u38 Z1950 38) u40 40) u54 54),(R (R (R u38 Z1950 38) u40 40) u54 54)⟩,⟨(R u127 Z2847 127),Z6616,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z380,Z3829,(R Z7223 u82 82),Z380⟩,⟨Z1185,(R Z5339 u90 90),Z1185,Z1185⟩,⟨(R u108 Z2178 108),Z6132,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u127 Z3061 127),(R Z6776 u83 83),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z591 u44 44),(R (R (R Z4541 u32 32) u96 96) u120 120),(R Z7408 u88 88),(R Z591 u44 44)⟩,⟨Z1397,(R (R Z5544 u90 90) u100 100),Z1397,Z1397⟩,⟨(R u38 Z2368 38),(R Z6279 u83 83),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3222,Z6898,Z3222,Z3222⟩⟩⟩,⟨⟨⟨Z35,Z3463,(R (R Z7037 u82 82) u83 83),Z35⟩,⟨Z758,(R (R (R Z5005 u32 32) u76 76) u96 96),Z7656,Z758⟩,⟨(R Z1762 u100 100),Z5839,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2632 113),Z6482,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u38 Z251 38),Z3675,Z7136,(R u38 Z251 38)⟩,⟨Z1037,Z5241,Z1037,Z1037⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u120 120),Z6052,(R (R u104 (R Z2080 u102 102) 104) u120 120),(R (R u104 (R Z2080 u102 102) 104) u120 120)⟩,⟨(R u49 Z2921 49),Z6698,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3866,(R Z7248 u82 82),(R u65 Z437 65)⟩,⟨Z1257,(R Z5378 u100 100),Z1257,Z1257⟩,⟨Z2241,Z6160,Z2241,Z2241⟩,⟨(R u108 Z3100 108),(R Z6803 u88 88),(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4754 u90 90),(R Z7489 u88 88),(R u79 Z660 79)⟩,⟨(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R Z5601 u32 32) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96),(R (R (R Z1446 u76 76) u90 90) u96 96)⟩,⟨Z2401,Z6314,Z2401,Z2401⟩,⟨(R u127 Z3251 127),(R Z6924 u83 83),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R Z7060 u83 83),(R u65 Z70 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5068,Z7701,(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1813 u100 100),Z5954,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2696 u100 100) u120 120),Z6522,(R (R Z2696 u100 100) u120 120),(R (R Z2696 u100 100) u120 120)⟩⟩,⟨⟨Z287,Z3718,(R (R Z7176 u82 82) u83 83),Z287⟩,⟨Z1075,(R (R Z5274 u100 100) u120 120),Z1075,Z1075⟩,⟨Z2128,Z6079,Z2128,Z2128⟩,⟨Z2984,Z6730,Z2984,Z2984⟩⟩,⟨⟨Z483,(R (R Z4008 u32 32) u96 96),(R Z7287 u82 82),Z483⟩,⟨Z1293,(R Z5424 u90 90),Z1293,Z1293⟩,⟨Z2318,(R Z6196 u82 82),Z2318,Z2318⟩,⟨Z3124,Z6830,Z3124,Z3124⟩⟩,⟨⟨Z695,(R (R (R Z4815 u32 32) u90 90) u96 96),(R Z7519 u88 88),Z695⟩,⟨Z1494,Z5688,Z1494,Z1494⟩,⟨(R u104 Z2494 104),(R Z6358 u88 88),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨(R u63 Z3267 63),(R Z6948 u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z156,Z3572,(R Z7087 u88 88),Z156⟩,⟨Z970,(R (R (R Z5138 u32 32) u96 96) u100 100),Z7747,Z970⟩,⟨Z1885,Z5982,Z1885,Z1885⟩,⟨(R u118 Z2788 118),Z6560,(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R u79 Z335 79),Z3761,(R Z7199 u82 82),(R u79 Z335 79)⟩,⟨(R u118 Z1122 118),Z5312,(R u118 Z1122 118),(R u118 Z1122 118)⟩,⟨Z2156,(R Z6107 u83 83),Z2156,Z2156⟩,⟨(R Z3014 u90 90),(R (R Z6750 u82 82) u88 88),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4390 u90 90),(R Z7354 u83 83),(R u15 Z531 15)⟩,⟨Z1314,(R (R (R Z5510 u32 32) u90 90) u96 96),Z1314,Z1314⟩,⟨Z2351,(R (R Z6240 u83 83) u88 88),Z2351,Z2351⟩,⟨(R Z3198 u54 54),Z6862,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩,⟨⟨Z716,Z4890,(R Z7554 u88 88),Z716⟩,⟨Z1534,(R (R Z5733 u32 32) u96 96),Z1534,Z1534⟩,⟨(R u113 Z2529 113),(R Z6391 u88 88),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3328,Z6973,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,Z7006,(R u65 Z22 65)⟩,⟨(R u79 Z745 79),(R (R Z4967 u76 76) u90 90),Z7631,(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5768 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2570 113),Z6454,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3649,Z7118,(R u1 Z213 1)⟩,⟨Z990,(R Z5212 u100 100),Z7850,Z990⟩,⟨Z2003,(R Z6034 u82 82),Z2003,Z2003⟩,⟨(R Z2855 u120 120),Z6626,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨(R u104 Z392 104),Z3842,(R Z7228 u82 82),(R u104 Z392 104)⟩,⟨Z1192,Z5348,Z1192,Z1192⟩,⟨Z2182,Z6138,Z2182,Z2182⟩,⟨Z3071,Z6783,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z4546 u32 32) u96 96),Z7424,(R u15 Z621 15)⟩,⟨Z1404,(R Z5561 u90 90),Z1404,Z1404⟩,⟨Z2380,(R Z6284 u83 83),Z2380,Z2380⟩,⟨(R u63 Z3233 63),(R (R Z6903 u82 82) u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3489,(R Z7041 u82 82),(R u1 Z39 1)⟩,⟨(R u15 Z763 15),(R (R (R (R Z5009 u32 32) u76 76) u96 96) u120 120),Z7666,(R u15 Z763 15)⟩,⟨Z1772,Z5849,Z1772,Z1772⟩,⟨Z2653,Z6495,Z2653,Z2653⟩⟩,⟨⟨Z259,Z3683,Z7146,Z259⟩,⟨Z1046,(R (R Z5260 u32 32) u96 96),Z1046,Z1046⟩,⟨Z2084,Z6059,Z2084,Z2084⟩,⟨(R u113 Z2946 113),Z6708,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3875,(R Z7254 u82 82),(R u65 Z447 65)⟩,⟨Z1274,Z5391,Z1274,Z1274⟩,⟨(R u108 Z2280 108),(R (R Z6172 u82 82) u83 83),(R u108 Z2280 108),(R u108 Z2280 108)⟩,⟨(R u108 Z3107 108),Z6809,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨Z677,Z4766,(R Z7501 u88 88),Z677⟩,⟨Z1470,(R (R Z5606 u32 32) u96 96),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6320,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3255 127),(R Z6932 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3536,(R Z7068 u88 88),(R u1 Z92 1)⟩,⟨Z888,(R Z5078 u100 100),Z7709,Z888⟩,⟨Z1821,Z5958,Z1821,Z1821⟩,⟨Z2700,Z6534,Z2700,Z2700⟩⟩,⟨⟨(R Z296 u102 102),Z3724,(R (R Z7182 u82 82) u83 83),(R Z296 u102 102)⟩,⟨Z1079,Z5291,Z1079,Z1079⟩,⟨Z2134,Z6087,Z2134,Z2134⟩,⟨Z2989,(R Z6734 u88 88),Z2989,Z2989⟩⟩,⟨⟨Z503,(R (R Z4148 u32 32) u96 96),(R (R Z7308 u83 83) u88 88),Z503⟩,⟨Z1297,Z5447,Z1297,Z1297⟩,⟨Z2330,(R Z6203 u82 82),Z2330,Z2330⟩,⟨(R u127 Z3151 127),Z6836,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z703,Z4836,(R Z7525 u88 88),Z703⟩,⟨Z1499,(R (R (R Z5712 u32 32) u96 96) u100 100),Z1499,Z1499⟩,⟨(R u104 Z2500 104),(R Z6364 u88 88),(R u104 Z2500 104),(R u104 Z2500 104)⟩,⟨(R u127 Z3291 127),(R Z6953 u88 88),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z161,Z3585,(R Z7094 u88 88),Z161⟩,⟨Z974,(R (R Z5144 u32 32) u96 96),Z7763,Z974⟩,⟨Z1912,Z5991,Z1912,Z1912⟩,⟨(R (R u118 (R Z2802 u102 102) 118) u120 120),Z6571,(R (R u118 (R Z2802 u102 102) 118) u120 120),(R (R u118 (R Z2802 u102 102) 118) u120 120)⟩⟩,⟨⟨(R u79 Z344 79),Z3765,(R (R Z7204 u82 82) u88 88),(R u79 Z344 79)⟩,⟨Z1135,(R Z5317 u100 100),Z1135,Z1135⟩,⟨(R u108 Z2164 108),Z6112,(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨Z3018,(R Z6754 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4426 u32 32) u96 96),(R Z7361 u83 83),(R u79 Z556 79)⟩,⟨Z1364,(R (R (R Z5521 u32 32) u90 90) u96 96),Z1364,Z1364⟩,⟨(R u38 Z2356 38),(R Z6248 u83 83),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R Z3202 u54 54),Z6878,(R Z3202 u54 54),(R Z3202 u54 54)⟩⟩,⟨⟨Z720,(R (R Z4907 u76 76) u90 90),(R Z7565 u88 88),Z720⟩,⟨(R (R Z1547 u90 90) u96 96),(R (R Z5737 u32 32) u96 96),(R (R Z1547 u90 90) u96 96),(R (R Z1547 u90 90) u96 96)⟩,⟨(R u113 Z2533 113),Z6406,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3357,Z6979,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3439,Z7013,(R u65 Z26 65)⟩,⟨(R u79 Z749 79),(R (R Z4975 u76 76) u90 90),Z7640,(R u79 Z749 79)⟩,⟨Z1712,(R Z5772 u100 100),Z1712,Z1712⟩,⟨Z2594,Z6462,Z2594,Z2594⟩⟩,⟨⟨(R u65 Z227 65),Z3656,Z7124,(R u65 Z227 65)⟩,⟨(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z5224 u32 32) u90 90) u96 96),(R (R (R Z1019 u82 82) u83 83) u88 88),(R (R (R Z1019 u82 82) u83 83) u88 88)⟩,⟨(R u104 Z2009 104),(R Z6040 u83 83),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R (R Z2882 u40 40) u54 54),Z6662,(R (R Z2882 u40 40) u54 54),(R (R Z2882 u40 40) u54 54)⟩⟩,⟨⟨Z406,Z3854,(R Z7235 u82 82),Z406⟩,⟨Z1201,(R (R Z5365 u32 32) u96 96),Z1201,Z1201⟩,⟨(R Z2214 u44 44),Z6147,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3086,Z6792,Z3086,Z3086⟩⟩,⟨⟨(R u79 Z645 79),Z4657,Z7441,(R u79 Z645 79)⟩,⟨Z1414,(R Z5571 u90 90),Z1414,Z1414⟩,⟨Z2387,(R Z6294 u88 88),Z2387,Z2387⟩,⟨(R u63 Z3238 63),(R Z6907 u82 82),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R Z7045 u82 82),(R u1 Z43 1)⟩,⟨(R u79 Z788 79),(R Z5038 u76 76),Z7684,(R u79 Z788 79)⟩,⟨Z1787,Z5864,Z1787,Z1787⟩,⟨Z2667,Z6503,Z2667,Z2667⟩⟩,⟨⟨(R u38 Z265 38),Z3699,Z7159,(R u38 Z265 38)⟩,⟨Z1053,(R (R Z5264 u32 32) u96 96),Z1053,Z1053⟩,⟨Z2108,Z6064,Z2108,Z2108⟩,⟨(R u113 Z2955 113),(R Z6717 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z459,Z3879,(R Z7264 u82 82),Z459⟩,⟨(R Z1283 u90 90),Z5404,(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R u108 (R (R Z2292 u76 76) u100 100) 108),(R (R Z6179 u82 82) u88 88),(R u108 (R (R Z2292 u76 76) u100 100) 108),(R u108 (R (R Z2292 u76 76) u100 100) 108)⟩,⟨(R u108 Z3111 108),Z6818,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z685,Z4777,(R Z7506 u88 88),Z685⟩,⟨Z1480,(R Z5650 u120 120),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6335,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3259 127),Z6937,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3547,Z7074,(R u65 Z116 65)⟩,⟨Z926,(R (R (R Z5104 u32 32) u90 90) u96 96),Z7729,Z926⟩,⟨(R (R Z1840 u40 40) u44 44),(R Z5963 u82 82),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u118 (R u113 Z2731 113) 118),Z6540,(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨Z300,Z3739,(R (R Z7188 u82 82) u88 88),Z300⟩,⟨Z1087,Z5296,Z1087,Z1087⟩,⟨Z2142,Z6092,Z2142,Z2142⟩,⟨Z2994,Z6738,Z2994,Z2994⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (R Z4211 u32 32) u96 96),(R (R Z7317 u83 83) u88 88),(R (R Z509 u76 76) u90 90)⟩,⟨Z1301,(R (R Z5459 u32 32) u96 96),Z1301,Z1301⟩,⟨Z2342,(R Z6218 u82 82),Z2342,Z2342⟩,⟨(R u127 Z3162 127),Z6844,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z707,(R (R Z4853 u32 32) u96 96),(R Z7535 u88 88),Z707⟩,⟨Z1507,(R (R (R Z5716 u32 32) u96 96) u100 100),Z1507,Z1507⟩,⟨(R u49 Z2514 49),(R Z6371 u88 88),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3317,Z6959,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z173,Z3596,Z7098,Z173⟩,⟨Z978,Z5173,Z7783,Z978⟩,⟨(R Z1922 u102 102),Z6007,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2806,Z6587,Z2806,Z2806⟩⟩,⟨⟨Z356,Z3793,(R (R Z7211 u82 82) u88 88),Z356⟩,⟨Z1154,(R Z5328 u90 90),Z1154,Z1154⟩,⟨Z2168,Z6118,Z2168,Z2168⟩,⟨(R u63 Z3025 63),(R Z6760 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z577,(R (R (R Z4513 u32 32) u96 96) u100 100),(R Z7376 u83 83),Z577⟩,⟨Z1377,(R (R (R Z5534 u32 32) u90 90) u96 96),Z1377,Z1377⟩,⟨Z2360,(R Z6255 u83 83),Z2360,Z2360⟩,⟨(R u118 Z3211 118),Z6886,(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4924 u76 76),Z7580,(R u15 Z726 15)⟩,⟨(R (R Z1552 u90 90) u96 96),(R (R Z5741 u32 32) u96 96),(R (R Z1552 u90 90) u96 96),(R (R Z1552 u90 90) u96 96)⟩,⟨(R u113 Z2537 113),Z6418,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3392,Z6984,Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3455,Z7026,(R u65 Z30 65)⟩,⟨(R u79 Z753 79),(R (R Z4988 u76 76) u120 120),Z7646,(R u79 Z753 79)⟩,⟨Z1736,Z5818,Z1736,Z1736⟩,⟨(R u49 Z2610 49),Z6472,(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R u65 Z238 65),Z3665,Z7129,(R u65 Z238 65)⟩,⟨Z1023,(R (R Z5232 u90 90) u120 120),Z1023,Z1023⟩,⟨(R u104 Z2065 104),(R Z6047 u88 88),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2912,Z6671,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z421 1),Z3861,(R Z7240 u82 82),(R u1 Z421 1)⟩,⟨Z1236,(R (R (R Z5370 u32 32) u96 96) u120 120),Z1236,Z1236⟩,⟨(R u108 Z2223 108),Z6155,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R Z3095 u44 44),(R Z6796 u88 88),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z4740 u32 32) u76 76) u96 96),Z7450,(R u79 Z656 79)⟩,⟨(R (R Z1442 u90 90) u96 96),(R (R Z5587 u32 32) u96 96),(R (R Z1442 u90 90) u96 96),(R (R Z1442 u90 90) u96 96)⟩,⟨(R Z2396 u102 102),Z6306,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3247 63),(R Z6913 u82 82),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3505,(R Z7052 u82 82),(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5062 u32 32) u96 96),Z7691,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1808,(R Z5899 u88 88),Z1808,Z1808⟩,⟨Z2682,Z6512,Z2682,Z2682⟩⟩,⟨⟨Z276,Z3706,Z7169,Z276⟩,⟨Z1070,(R Z5269 u100 100),Z1070,Z1070⟩,⟨Z2113,Z6070,Z2113,Z2113⟩,⟨Z2965,Z6722,Z2965,Z2965⟩⟩,⟨⟨Z472,Z3883,(R Z7271 u82 82),Z472⟩,⟨Z1289,(R Z5418 u90 90),Z1289,Z1289⟩,⟨Z2300,(R Z6190 u82 82),Z2300,Z2300⟩,⟨Z3115,Z6825,Z3115,Z3115⟩⟩,⟨⟨Z691,(R Z4789 u100 100),(R Z7512 u88 88),Z691⟩,⟨Z1490,(R (R Z5659 u32 32) u96 96),Z1490,Z1490⟩,⟨(R Z2477 u44 44),Z6347,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3263 127),Z6943,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R Z139 u83 83),Z3557,(R Z7083 u88 88),(R Z139 u83 83)⟩,⟨Z938,(R Z5111 u90 90),Z7738,Z938⟩,⟨(R u38 Z1873 38),Z5970,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2739 113),Z6555,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u15 Z320 15),Z3756,(R Z7192 u82 82),(R u15 Z320 15)⟩,⟨(R Z1100 u54 54),Z5305,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨Z2146,(R Z6102 u82 82),Z2146,Z2146⟩,⟨Z3005,Z6745,Z3005,Z3005⟩⟩,⟨⟨(R u15 Z513 15),(R (R Z4326 u32 32) u96 96),(R Z7343 u83 83),(R u15 Z513 15)⟩,⟨Z1305,(R (R Z5463 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2347,(R Z6223 u82 82),Z2347,Z2347⟩,⟨(R u127 Z3166 127),Z6852,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z712,(R (R Z4858 u32 32) u96 96),(R Z7542 u88 88),Z712⟩,⟨Z1518,(R (R (R Z5729 u32 32) u96 96) u120 120),Z1518,Z1518⟩,⟨(R u113 Z2525 113),(R Z6386 u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3323,Z6965,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z3632,Z7107,(R (R Z191 u76 76) u100 100)⟩,⟨Z982,(R Z5194 u90 90),Z7804,Z982⟩,⟨(R u38 Z1933 38),Z6019,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u63 Z2815 63),Z6606,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z376 u40 40),Z3823,(R Z7216 u82 82),(R Z376 u40 40)⟩,⟨(R Z1179 u88 88),(R Z5334 u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2174 108),Z6126,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u127 Z3050 127),(R (R Z6765 u83 83) u88 88),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R Z587 u44 44),(R (R Z4528 u32 32) u96 96),(R Z7398 u88 88),(R Z587 u44 44)⟩,⟨(R Z1392 u83 83),(R (R (R Z5538 u32 32) u90 90) u96 96),(R Z1392 u83 83),(R Z1392 u83 83)⟩,⟨Z2364,(R Z6264 u83 83),Z2364,Z2364⟩,⟨(R u118 Z3217 118),Z6891,(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4930 u76 76),Z7593,(R u15 Z731 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R (R Z5747 u32 32) u96 96) u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2543 49),Z6434,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3397,Z6991,Z3397,Z3397⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39172 ok39172)
