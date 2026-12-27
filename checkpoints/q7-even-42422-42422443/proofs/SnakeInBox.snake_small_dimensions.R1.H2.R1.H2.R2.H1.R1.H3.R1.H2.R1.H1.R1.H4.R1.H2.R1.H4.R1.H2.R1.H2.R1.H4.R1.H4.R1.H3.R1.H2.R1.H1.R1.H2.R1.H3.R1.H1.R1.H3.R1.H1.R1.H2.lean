import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s26327 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3219847) (lf 8707755018878469062716) (lf 57349)) (node (lf 127005875364007) (lf 6715371531134182948888) (lf 127005875364007) (lf 127005875364007)) (node (lf 100949364644900102929432590) (lf 117661971955788) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584194665) (lf 1044950575089516626) (lf 7584194665) (lf 7584194665))) (node (node (lf 11476885643) (lf 963877533110681628) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971431) (lf 9298140881439586730008) (lf 131403384971431) (lf 131403384971431)) (node (lf 5839151127) (lf 127558314950664) (lf 5839151127) (lf 5839151127)) (node (lf 8121131113) (lf 9002749775282748817420) (lf 8121131113) (lf 8121131113))) (node (node (lf 86321931657349) (lf 14227701795) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737953558569) (lf 131952670539816) (lf 35737953558569) (lf 35737953558569)) (node (lf 8657838173) (lf 1004410480049553444) (lf 8657838173) (lf 8657838173)) (node (lf 8658034801) (lf 6936741465019331723284) (lf 8658034801) (lf 8658034801))) (node (node (lf 8117414157133615939724) (lf 6862972500923845558288) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 565315) (lf 8265006138411358617658) (lf 565315) (lf 565315)) (node (lf 13282196226605860044900) (lf 122608163455032) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440961) (lf 7231970444888118886438) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1335435) (lf 783715955024183312) (lf 8117477227315245695044) (lf 1335435)) (node (lf 2751766537) (lf 6863008534118911098904) (lf 2751766537) (lf 2751766537)) (node (lf 53331750395921) (lf 1135043453861691468) (lf 53331750395921) (lf 53331750395921)) (node (lf 7718199347) (lf 1099008066416705644) (lf 7718199347) (lf 7718199347))) (node (node (lf 85771370446980) (lf 1008901984982138926) (lf 85771370446980) (lf 85771370446980)) (node (lf 925761) (lf 783712102170083356) (lf 925761) (lf 925761)) (node (lf 67626206978123) (lf 882810539720867852) (lf 67626206978123) (lf 67626206978123)) (node (lf 16980599019) (lf 7305712370893166362636) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429642899) (lf 138552693776508) (lf 14429642899) (lf 14429642899)) (node (lf 103916399648939) (lf 8264961095818015064110) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925349) (lf 860285396503117862) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 6936741473815424745508) (lf 3227913) (lf 3227913))) (node (node (lf 1826967) (lf 8264979093723850162192) (lf 1826967) (lf 1826967)) (node (lf 125357547602052) (lf 131954281152576) (lf 125357547602052) (lf 125357547602052)) (node (lf 1117020816129425576) (lf 882810542942093372) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3260747) (lf 8560136020396645777450) (lf 3260747) (lf 3260747)))) (node (node (node (lf 10000375941) (lf 1080943082922598416) (lf 10000375941) (lf 10000375941)) (node (lf 3959808043) (lf 8855301930079440338968) (lf 3959808043) (lf 3959808043)) (node (lf 12470512451469747699730) (lf 9150666042126304673878) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 1675407239156768868) (lf 765703198936973320) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 5435957261) (lf 981891933633462330) (lf 5435957261) (lf 5435957261)) (node (lf 133603213631667) (lf 131951865233436) (lf 133603213631667) (lf 133603213631667)) (node (lf 68725718605901) (lf 860278798225293332) (lf 68725718605901) (lf 68725718605901)) (node (lf 68726792364093) (lf 8117414146134136815628) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 3959660571) (lf 5756068777307456864272) (lf 3959660571) (lf 3959660571)) (node (lf 68723570860061) (lf 123156980039726) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258181) (lf 1004400584847409194) (lf 7047258181) (lf 7047258181)) (node (lf 3359007) (lf 1044925280483213348) (lf 3359007) (lf 3359007))) (node (node (lf 12953329821) (lf 123154966773776) (lf 12953329821) (lf 12953329821)) (node (lf 1053962173398212802) (lf 9150666030031676768320) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 9224444023324234301610) (lf 1004417079266902084) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3440987) (lf 7305793456577180106802) (lf 3440987) (lf 3440987)))) (node (node (node (lf 891803995751956615) (lf 116561320017944) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 7315218469) (lf 1116976278525280280) (lf 7315218469) (lf 7315218469)) (node (lf 134704470319301) (lf 105014500835336) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298276040563618513108) (lf 6051198665889813790732) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10403094675) (lf 1116999922857476160) (lf 10403094675) (lf 10403094675)) (node (lf 134152365310100) (lf 9150404808059149271080) (lf 134152365310100) (lf 134152365310100)) (node (lf 139103053717661) (lf 1004418175557320724) (lf 139103053717661) (lf 139103053717661)) (node (lf 1007727) (lf 8117504218126684389388) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280084) (lf 85771570872336) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 532543) (lf 837769591349788726) (lf 532543) (lf 532543)) (node (lf 16443547813) (lf 105015306289202) (lf 16443547813) (lf 16443547813)) (node (lf 3195187) (lf 7748524313849688014884) (lf 3195187) (lf 3195187))) (node (node (lf 1351717) (lf 9150593946049359642640) (lf 1351717) (lf 1351717)) (node (lf 59928820162629) (lf 16644735096) (lf 59928820162629) (lf 59928820162629)) (node (lf 7584211023) (lf 1062972120894373958) (lf 7584211023) (lf 7584211023)) (node (lf 3211625) (lf 1062957271447273528) (lf 3211625) (lf 3211625))))) (node (node (node (node (lf 155655) (lf 3506557) (lf 8560199080687033729084) (lf 155655)) (node (lf 8486322021408760414342) (lf 8264898033328603856920) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 8781650092566125297862) (lf 138552693194828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 132507192107241) (lf 1098993770618060882) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 42333143932939) (lf 1116982328255512604) (lf 42333143932939) (lf 42333143932939)) (node (lf 1071961176664260750) (lf 9150666008041444212760) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1108007568553951430) (lf 1004384090159480844) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 136905775554793) (lf 765688906225369100) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14295441557) (lf 123158389325900) (lf 14295441557) (lf 14295441557)) (node (lf 66524279136297) (lf 1134999473396219944) (lf 66524279136297) (lf 66524279136297)) (node (lf 123709958095008) (lf 1004413778584485924) (lf 123709958095008) (lf 123709958095008)) (node (lf 8657838145) (lf 8707628896098669903892) (lf 8657838145) (lf 8657838145))) (node (node (lf 86441664369572614215221262) (lf 7600842263873569800208) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 136351925076026) (lf 1614019) (lf 1614019)) (node (lf 13282196226605860044840) (lf 122608834625592) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3178821) (lf 8707908129171172032550) (lf 3178821) (lf 3178821)))) (node (node (node (lf 7158066364012550996100) (lf 878304191582781456) (lf 8707854102468317904964) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 8264961083723387158552) (lf 57727112224777) (lf 57727112224777)) (node (lf 123709085573265) (lf 9150593980134220103758) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662515) (lf 76969572139016) (lf 16443662515) (lf 16443662515))) (node (node (lf 5301723143) (lf 878307492667850806) (lf 5301723143) (lf 5301723143)) (node (lf 1466419) (lf 8855220867485170778140) (lf 1466419) (lf 1466419)) (node (lf 104576584825608357357895706) (lf 909832137485139980) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315707) (lf 891789696731381772) (lf 16846315707) (lf 16846315707))) (node (node (lf 7896026202252887867526) (lf 1117010363385823267) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 102816351084699) (lf 105564793733166) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925351) (lf 860290894061338662) (lf 1925351) (lf 1925351)) (node (lf 3326221) (lf 7674611236765148987428) (lf 3326221) (lf 3326221))) (node (node (lf 1318945) (lf 7600923328666862616592) (lf 1318945) (lf 1318945)) (node (lf 12027736550504384708614) (lf 1080969471202000960) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7449960523) (lf 1004411581171810364) (lf 7449960523) (lf 7449960523)) (node (lf 3408207) (lf 8707755008982864412714) (lf 3408207) (lf 3408207)))) (node (node (node (lf 13221666949) (lf 1116999919636250640) (lf 13221666949) (lf 13221666949)) (node (lf 129205167022219) (lf 14228324376) (lf 129205167022219) (lf 129205167022219)) (node (lf 118211795902611) (lf 9298239996915272777818) (lf 118211795902611) (lf 118211795902611)) (node (lf 139104664576213) (lf 882798990016725000) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 87970662170764) (lf 1116999922454822970) (lf 87970662170764) (lf 87970662170764)) (node (lf 12685041813) (lf 981870486714155036) (lf 12685041813) (lf 12685041813)) (node (lf 53332555702301) (lf 1004400583371014164) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792886373586534460) (lf 7305793435686459179020) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10537361547) (lf 6862873421732043227152) (lf 10537361547) (lf 10537361547)) (node (lf 8389107741) (lf 1008901980485681198) (lf 8389107741) (lf 8389107741)) (node (lf 7315693605) (lf 882810541734133802) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 7453331372673524531236) (lf 3522847) (lf 3522847))) (node (node (lf 15100813465) (lf 1080943082922934288) (lf 15100813465) (lf 15100813465)) (node (lf 8634058124478159274122) (lf 14630469708) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584194637) (lf 1044957722250641476) (lf 7584194637) (lf 7584194637)) (node (lf 3318163) (lf 9002902918560800620594) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061028098481635332) (lf 1008913529116033048) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 303117) (lf 9150512885654113337368) (lf 303117) (lf 303117)) (node (lf 121510330671253) (lf 12818251784) (lf 121510330671253) (lf 121510330671253)) (node (lf 16712130803) (lf 6125057699778824273932) (lf 16712130803) (lf 16712130803))) (node (node (lf 14161207443) (lf 1736899) (lf 14161207443) (lf 14161207443)) (node (lf 31339772796967) (lf 8855274917277769089064) (lf 31339772796967) (lf 31339772796967)) (node (lf 1135030266232520860) (lf 1062972117538930708) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 8707908114877520871436) (lf 2056415) (lf 2056415))) (node (node (lf 103914386186381) (lf 6420223621556246741008) (lf 103914386186381) (lf 103914386186381)) (node (lf 1581247) (lf 8043645207327418089526) (lf 1581247) (lf 1581247)) (node (lf 7047274567) (lf 891817741525762098) (lf 7047274567) (lf 7047274567)) (node (lf 3424567) (lf 8117477209723059650596) (lf 3424567) (lf 3424567))) (node (node (lf 15369281669) (lf 9298275985030361579536) (lf 15369281669) (lf 15369281669)) (node (lf 59928820162573) (lf 136353804124246) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194347) (lf 1004418179181199434) (lf 16175194347) (lf 16175194347)) (node (lf 3244397) (lf 1062963868517138488) (lf 3244397) (lf 3244397))))) (node (node (node (node (lf 1138821) (lf 3408255) (lf 8560280145480326545468) (lf 1138821)) (node (lf 31338833174565) (lf 7084333434206809341976) (lf 31338833174565) (lf 31338833174565)) (node (lf 1712209) (lf 1008926169741606988) (lf 1712209) (lf 1712209)) (node (lf 1085498367919587536) (lf 1099000919389798492) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5167620109) (lf 864786796906020910) (lf 5167620109) (lf 5167620109)) (node (lf 385041) (lf 92369446043676) (lf 385041) (lf 385041)) (node (lf 9076798001593970114710) (lf 1004393985764278284) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16712122600) (lf 7453250294686092181516) (lf 16712122600) (lf 16712122600))) (node (node (lf 1237015) (lf 138551552344140) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 9150548923247225389096) (lf 66524816023577) (lf 66524816023577)) (node (lf 876645) (lf 1004423674189283364) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 1062930883168108564) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 9150368766067990708240) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 8855446063959214129210) (lf 1613893) (lf 1613893)) (node (lf 136904835915945) (lf 122609640030264) (lf 136904835915945) (lf 136904835915945)) (node (lf 3293509) (lf 909820588183715882) (lf 3293509) (lf 3293509)))) (node (node (node (lf 2483101701) (lf 13087408144) (lf 8707809069770579001418) (lf 2483101701)) (node (lf 57728185999369) (lf 7084387477402337886232) (lf 57728185999369) (lf 57728185999369)) (node (lf 123159329751184) (lf 1008926177526284378) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315699) (lf 765693303332175880) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745239183) (lf 1116999922186387510) (lf 11745239183) (lf 11745239183)) (node (lf 11289920813158002606098) (lf 9297996768450533867548) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9224371956933029675210) (lf 1004423672578670604) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9298289549712696230074) (lf 1044912086343680012) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 3825410069) (lf 1117012567442522202) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150619963546) (lf 8043645202929371578414) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925315) (lf 1004418176765280294) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 7231925407792333471780) (lf 3277077) (lf 3277077))) (node (node (lf 6509830173) (lf 8265006115321614434320) (lf 6509830173) (lf 6509830173)) (node (lf 1035945575395639430) (lf 1008922877649223744) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16846266603) (lf 1044940129527726140) (lf 16846266603) (lf 16846266603)) (node (lf 3211601) (lf 846774590507515954) (lf 3211601) (lf 3211601)))) (node (node (node (lf 2617319431) (lf 878301993096364056) (lf 2617319431) (lf 2617319431)) (node (lf 1053944578863022218) (lf 136349643374616) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 8929206034056162730178) (lf 9298276029010826690656) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104933028053) (lf 107756703383560) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 114359947894924) (lf 927847087293972544) (lf 114359947894924) (lf 114359947894924)) (node (lf 16443138197) (lf 8855446047466539712540) (lf 16443138197) (lf 16443138197)) (node (lf 139103322218715) (lf 1004406080929234964) (lf 139103322218715) (lf 139103322218715)) (node (lf 139104664527069) (lf 8117450174931155845132) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14698111123) (lf 7600743184681767469072) (lf 14698111123) (lf 14698111123)) (node (lf 12685107357) (lf 1080980470479323182) (lf 12685107357) (lf 12685107357)) (node (lf 15906709733) (lf 1004413778987139114) (lf 15906709733) (lf 15906709733)) (node (lf 3309861) (lf 9002857874867945439268) (lf 3309861) (lf 3309861))) (node (node (lf 303139) (lf 9150512881256066826256) (lf 303139) (lf 303139)) (node (lf 44535388921869) (lf 16912449612) (lf 44535388921869) (lf 44535388921869)) (node (lf 139104396091621) (lf 1099000917779185732) (lf 139104396091621) (lf 139104396091621)) (node (lf 3490145) (lf 936852081955274808) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2885787659) (lf 783715955829489692) (lf 2885787659) (lf 2885787659)) (node (lf 892941) (lf 1008922874964869144) (lf 892941) (lf 892941)) (node (lf 990909030104334484) (lf 122608700391432) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 16577880279) (lf 6936714439023520940044) (lf 16577880279) (lf 16577880279))) (node (node (lf 1220629) (lf 15033983072) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 7600923341861002149928) (lf 100617327796375) (lf 100617327796375)) (node (lf 778331) (lf 860280998322323492) (lf 778331) (lf 778331)) (node (lf 2023615) (lf 738671706507608084) (lf 2023615) (lf 2023615))) (node (node (lf 103914654638221) (lf 92368640737296) (lf 103914654638221) (lf 103914654638221)) (node (lf 1581121) (lf 131953610063926) (lf 1581121) (lf 1581121)) (node (lf 16577798375) (lf 1004423675128807474) (lf 16577798375) (lf 16577798375)) (node (lf 3309881) (lf 8707854084876131860516) (lf 3309881) (lf 3309881))) (node (node (lf 88859811120682653817520134) (lf 85772107743256) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 59929625468941) (lf 131956428636256) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040943823) (lf 1062972121162809418) (lf 16040943823) (lf 16040943823)) (node (lf 3178869) (lf 7453367414664683094076) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1138823) (lf 3539327) (lf 7453376426261984362564) (lf 1138823)) (node (lf 7046766631) (lf 8264925054926368129048) (lf 7046766631) (lf 7046766631)) (node (lf 62128917192783) (lf 1080987063388209228) (lf 62128917192783) (lf 62128917192783)) (node (lf 132506990739664) (lf 1062977070374420584) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 702640716170477700) (lf 107214061273134) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 532521) (lf 9297915703657241051164) (lf 532521) (lf 532521)) (node (lf 8120967193) (lf 1004400582834143244) (lf 8120967193) (lf 8120967193)) (node (lf 8389615675) (lf 8560054939110678544396) (lf 8389615675) (lf 8389615675))) (node (node (lf 10268893319) (lf 1135020368882270286) (lf 10268893319) (lf 10268893319)) (node (lf 1531963) (lf 9150666016837537234984) (lf 1531963) (lf 1531963)) (node (lf 942187) (lf 1062972118612672548) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 8707709960891962720276) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 8264961079325340647440) (lf 1564827) (lf 1564827)) (node (lf 1459221259480481796) (lf 113262583201856) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 136905372803241) (lf 129755190755384) (lf 136905372803241) (lf 136905372803241)) (node (lf 3293511) (lf 7231970447087142141994) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 963877532305375248) (lf 4630618117) (lf 4630618117)) (node (lf 127554691580068) (lf 105563317338136) (lf 127554691580068) (lf 127554691580068)) (node (lf 131956429430928) (lf 1117015867118256224) (lf 131956429430928) (lf 131956429430928)) (node (lf 13724936103172250681444) (lf 846766893925957640) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13892968591) (lf 102265520750650) (lf 13892968591) (lf 13892968591)) (node (lf 16308953267) (lf 9150449837458353291292) (lf 16308953267) (lf 16308953267)) (node (lf 1810525) (lf 1098983321835044876) (lf 1810525) (lf 1810525)) (node (lf 70926889558077) (lf 7305757406889440149516) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 87971199107220) (lf 1117015865977405536) (lf 87971199107220) (lf 87971199107220)) (node (lf 35738222026781) (lf 11677564974) (lf 35738222026781) (lf 35738222026781)) (node (lf 8929278100447367282850) (lf 1062972118746890278) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 8707664933691781955620) (lf 3391773) (lf 3391773))) (node (node (lf 6509830161) (lf 9664299024) (lf 6509830161) (lf 6509830161)) (node (lf 50033081278475) (lf 8855419045659984740416) (lf 50033081278475) (lf 50033081278475)) (node (lf 16040943787) (lf 1099000917242314812) (lf 16040943787) (lf 16040943787)) (node (lf 3342675) (lf 945853783786061874) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355835527) (lf 13087473688) (lf 13355835527) (lf 13355835527)) (node (lf 352269) (lf 963853888912982040) (lf 352269) (lf 352269)) (node (lf 8929206034056095482002) (lf 105012755791880) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114389) (lf 891816085010481160) (lf 16712114389) (lf 16712114389))) (node (node (lf 5570256915) (lf 1008913531800387648) (lf 5570256915) (lf 5570256915)) (node (lf 16443023509) (lf 8855220874082240544808) (lf 16443023509) (lf 16443023509)) (node (lf 139103053766813) (lf 1004411578487455764) (lf 139103053766813) (lf 139103053766813)) (node (lf 1139548161054703836) (lf 7674755338759085572108) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1286173) (lf 9150269686876188377104) (lf 1286173) (lf 1286173)) (node (lf 16980123837) (lf 8855446057362144362542) (lf 16980123837) (lf 16980123837)) (node (lf 16443613413) (lf 1062954526829281322) (lf 16443613413) (lf 16443613413)) (node (lf 3309863) (lf 8117450188125295378468) (lf 3309863) (lf 3309863))) (node (node (lf 1351843) (lf 9150548910053085855760) (lf 1351843) (lf 1351843)) (node (lf 59929625469003) (lf 14363033686) (lf 59929625469003) (lf 59929625469003)) (node (lf 138554573168874) (lf 1004423676470984774) (lf 138554573168874) (lf 138554573168874)) (node (lf 3195235) (lf 1062952873400696888) (lf 3195235) (lf 3195235)))) (node (node (node (lf 10403029131) (lf 864780749122306076) (lf 10403029131) (lf 10403029131)) (node (lf 7315365901) (lf 8855401009271242670104) (lf 7315365901) (lf 7315365901)) (node (lf 1098999269653250196) (lf 115461539381256) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 9150697582724241866934) (lf 7674584201973245181964) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1243008891927830532) (lf 16644595832) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1107989974220161190) (lf 9150449844055423057960) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1827035) (lf 105014366765092) (lf 1827035) (lf 1827035)) (node (lf 8658067577) (lf 8707601874500905631764) (lf 8658067577) (lf 8658067577))) (node (node (lf 121508719730829) (lf 8855193839290336739344) (lf 121508719730829) (lf 121508719730829)) (node (lf 106115624304800) (lf 8855446061760190873654) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040911015) (lf 1062972119552196658) (lf 16040911015) (lf 16040911015)) (node (lf 3522875) (lf 6936741474914936373286) (lf 3522875) (lf 3522875))) (node (node (lf 100616656707719) (lf 8043483061248158040088) (lf 100616656707719) (lf 100616656707719)) (node (lf 61028197556295) (lf 116562057609292) (lf 61028197556295) (lf 61028197556295)) (node (lf 16040714415) (lf 1004423677142073424) (lf 16040714415) (lf 16040714415)) (node (lf 3342709) (lf 8707746011679214305340) (lf 3342709) (lf 3342709)))))) (node (node (node (node (node (lf 90117) (lf 3375485) (lf 9002902924058358759484) (lf 90117)) (node (lf 6715398561535624495238) (lf 7084306412609045069848) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 114912858300615) (lf 119860995244108) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194641) (lf 1044957723190165586) (lf 7584194641) (lf 7584194641))) (node (node (lf 13624369291) (lf 981891931620196380) (lf 13624369291) (lf 13624369291)) (node (lf 131403384971407) (lf 8855446045267516456984) (lf 131403384971407) (lf 131403384971407)) (node (lf 7986667591) (lf 129755190755336) (lf 7986667591) (lf 7986667591)) (node (lf 66528306077753) (lf 6272640659568023879692) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10537345173) (lf 14228676684) (lf 10537345173) (lf 10537345173)) (node (lf 35737953558553) (lf 136350717116456) (lf 35737953558553) (lf 35737953558553)) (node (lf 6510321697) (lf 891817740586237988) (lf 6510321697) (lf 6510321697)) (node (lf 8658034785) (lf 7231889370199221420052) (lf 8658034785) (lf 8658034785))) (node (node (lf 8117414155484147122316) (lf 7084333429808762830864) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 581699) (lf 8855301948771138011194) (lf 581699) (lf 581699)) (node (lf 108807751488355205487820840) (lf 107764957872184) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3506497) (lf 7674692302657953431590) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1597579) (lf 878297594512916496) (lf 8707773037675025088580) (lf 1597579)) (node (lf 7046766629) (lf 7084369463003828371480) (lf 7046766629) (lf 7046766629)) (node (lf 62128917192721) (lf 8265105228598277226574) (lf 62128917192721) (lf 62128917192721)) (node (lf 16577896691) (lf 666609712007053320) (lf 16577896691) (lf 16577896691))) (node (node (lf 85771571798148) (lf 1008913530592428078) (lf 85771571798148) (lf 85771571798148)) (node (lf 925713) (lf 7600842270470639566876) (lf 925713) (lf 925713)) (node (lf 51133398212635) (lf 1004410478438940684) (lf 51133398212635) (lf 51133398212635)) (node (lf 16980599003) (lf 9002812825677532119052) (lf 16980599003) (lf 16980599003))) (node (node (lf 12282159239) (lf 981902379597906006) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393267) (lf 8855256906177794457646) (lf 138001394393267) (lf 138001394393267)) (node (lf 1990885) (lf 1004400584578973734) (lf 1990885) (lf 1990885)) (node (lf 3260681) (lf 7231889378995314442276) (lf 3260681) (lf 3260681))) (node (node (lf 1564815) (lf 9150422809263519252496) (lf 1564815) (lf 1564815)) (node (lf 1026937276495052932) (lf 136352327729216) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1925227) (lf 1004410481660166204) (lf 1925227) (lf 1925227)) (node (lf 3293515) (lf 8707709972986590625834) (lf 3293515) (lf 3293515)))) (node (node (node (lf 11074117765) (lf 1080953530431176720) (lf 11074117765) (lf 11074117765)) (node (lf 102816082649227) (lf 9150449835259330035736) (lf 102816082649227) (lf 102816082649227)) (node (lf 12470512453668770955282) (lf 8855446081551400173658) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 139104933028083) (lf 1062940778772611080) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5435957257) (lf 1008908582051905594) (lf 5435957257) (lf 5435957257)) (node (lf 133603213598867) (lf 136349911810076) (lf 133603213598867) (lf 133603213598867)) (node (lf 51133398229021) (lf 1004393986301149204) (lf 51133398229021) (lf 51133398229021)) (node (lf 114852675792889672658419804) (lf 8560136003903971360780) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 6107144219) (lf 6198790635077291409424) (lf 6107144219) (lf 6107144219)) (node (lf 4362575901) (lf 131953073193006) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 105014769418282) (lf 7047258149) (lf 7047258149)) (node (lf 3408159) (lf 1062939679261130788) (lf 3408159) (lf 3408159))) (node (node (lf 15100813469) (lf 131951059927056) (lf 15100813469) (lf 15100813469)) (node (lf 981897982089117834) (lf 9298239982621621616704) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1941613) (lf 1004418178778546244) (lf 1941613) (lf 1941613)) (node (lf 3473755) (lf 7748515314347014651954) (lf 3473755) (lf 3473755)))) (node (node (node (lf 79790579942186610048679940) (lf 963859940656201752) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 4093992973) (lf 1134990677303197720) (lf 4093992973) (lf 4093992973)) (node (lf 117112149942421) (lf 122606686879752) (lf 117112149942421) (lf 117112149942421)) (node (lf 2023543) (lf 666609714423037964) (lf 2023543) (lf 2023543))) (node (node (lf 12013707411) (lf 1135012670153392192) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675118133396) (lf 7084387486198430908456) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1135030266232520916) (lf 1004423673115541524) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 115457138689183988937637950) (lf 8707800028486463782924) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85837127663781805736280076) (lf 8264843985735028801552) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516155) (lf 9150422830154240180278) (lf 516155) (lf 516155)) (node (lf 15369543845) (lf 1004406082942500914) (lf 15369543845) (lf 15369543845)) (node (lf 3277107) (lf 8707755005684329529380) (lf 3277107) (lf 3277107))) (node (node (lf 10773348921001831055364) (lf 9298167898639304491024) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 44535388872717) (lf 119861129461846) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584210991) (lf 1098987173548294214) (lf 7584210991) (lf 7584210991)) (node (lf 3260777) (lf 1062958370958917688) (lf 3260777) (lf 3260777))))) (node (node (node (node (lf 155659) (lf 3539325) (lf 8707773033276978577468) (lf 155659)) (node (lf 8486322024707295297670) (lf 8855193843688383250456) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092566125297806) (lf 981902372551442508) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507192107217) (lf 1099000918718709842) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1946296333) (lf 1116999920441557020) (lf 1946296333) (lf 1946296333)) (node (lf 1071961176664227982) (lf 9298275989428408090648) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 999917328870719638) (lf 860277698176778252) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 136905708437736) (lf 6936741460621285212172) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 10537312389) (lf 131954482479180) (lf 10537312389) (lf 10537312389)) (node (lf 66524279136281) (lf 8855364989270316662824) (lf 66524279136281) (lf 66524279136281)) (node (lf 1013431976714698912) (lf 945860936114782244) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3162371) (lf 801722101290909716) (lf 3162371) (lf 3162371))) (node (node (lf 1319067) (lf 8043564121643404345360) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 1116994970222952506) (lf 1630403) (lf 1630403)) (node (lf 13282196226605860028456) (lf 111063492804664) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3195205) (lf 6936777505910978658346) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1089541) (lf 864780748316999696) (lf 8707908145663846449220) (lf 1089541)) (node (lf 3825541129) (lf 8855256894083166552088) (lf 3825541129) (lf 3825541129)) (node (lf 132505178595473) (lf 9150666037728258162766) (lf 132505178595473) (lf 132505178595473)) (node (lf 16577880275) (lf 846753699786227720) (lf 16577880275) (lf 16577880275))) (node (node (lf 5301985295) (lf 13087719478) (lf 5301985295) (lf 5301985295)) (node (lf 63225878470707) (lf 9150404801462079504412) (lf 63225878470707) (lf 63225878470707)) (node (lf 104576584825607806998102042) (lf 1004413776973873164) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 16846250203) (lf 909804095509299212) (lf 16846250203) (lf 16846250203))) (node (node (lf 1253401) (lf 1117010368419266646) (lf 1253401) (lf 1253401)) (node (lf 7010609527555859234970) (lf 864786791067549742) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990887) (lf 882810541465698342) (lf 1990887) (lf 1990887)) (node (lf 3391763) (lf 8560054952304818077732) (lf 3391763) (lf 3391763))) (node (node (lf 2214830105) (lf 954868683783012368) (lf 2214830105) (lf 2214830105)) (node (lf 1035945575865442498) (lf 1135012667535753280) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 8255266891) (lf 1004413780195098684) (lf 8255266891) (lf 8255266891)) (node (lf 3457359) (lf 8707773023381373927466) (lf 3457359) (lf 3457359)))) (node (node (node (lf 13221798021) (lf 734172511369134104) (lf 13221798021) (lf 13221798021)) (node (lf 837765199679471754) (lf 117657945423896) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 133605361361107) (lf 9298276025712291807322) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549875) (lf 909820588183601160) (lf 16980549875) (lf 16980549875))) (node (node (lf 114358941237388) (lf 12886237248) (lf 114358941237388) (lf 114358941237388)) (node (lf 16443220147) (lf 1116978477548535836) (lf 16443220147) (lf 16443220147)) (node (lf 68725987057693) (lf 105013293023252) (lf 68725987057693) (lf 68725987057693)) (node (lf 139105067245805) (lf 7453367388276404027404) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 12550643867) (lf 7084234350616960499728) (lf 12550643867) (lf 12550643867)) (node (lf 12953559227) (lf 1080959575597350958) (lf 12953559227) (lf 12953559227)) (node (lf 7852564549) (lf 1004410480452206634) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 7674692301558441803812) (lf 3178789) (lf 3178789))) (node (node (lf 12953329809) (lf 1116971880478769168) (lf 12953329809) (lf 12953329809)) (node (lf 44535388921925) (lf 15033172044) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501005) (lf 1062957277017636932) (lf 8389501005) (lf 8389501005)) (node (lf 3375457) (lf 9002920932959310135346) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9740061028098951421958) (lf 1080971123154092056) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 892965) (lf 9298086838244058185752) (lf 892965) (lf 892965)) (node (lf 134705007206549) (lf 14965735432) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130791) (lf 6272631652368769122316) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161240211) (lf 14362894422) (lf 14161240211) (lf 14161240211)) (node (lf 93696104730989123407855638) (lf 9297996775047603634216) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232471708) (lf 1099000914557960212) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 2056383) (lf 9003074034455920082956) (lf 2056383) (lf 2056383))) (node (node (lf 121506572230797) (lf 6715371526736136437776) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564859) (lf 8265006136212335362102) (lf 1564859) (lf 1564859)) (node (lf 7047274535) (lf 1004411580500721714) (lf 7047274535) (lf 7047274535)) (node (lf 3506487) (lf 8707773020082839044132) (lf 3506487) (lf 3506487))) (node (node (lf 1026913085091496068) (lf 6420169582758764707864) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59929625468997) (lf 123159932829786) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194343) (lf 1004423676739420234) (lf 16175194343) (lf 16175194343)) (node (lf 3285391) (lf 1062977062656868408) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204357) (lf 3441023) (lf 8707854098070271393852) (lf 1204357)) (node (lf 57727112241189) (lf 95667712540696) (lf 57727112241189) (lf 57727112241189)) (node (lf 53331750412365) (lf 1080983764853276748) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507124990184) (lf 1062977062656868415) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 81000833945388945089052676) (lf 878307492130979886) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 925743) (lf 756690504405811228) (lf 925743) (lf 925743)) (node (lf 8120967255) (lf 860280996711710732) (lf 8120967255) (lf 8120967255)) (node (lf 16712106216) (lf 7674611223571009454092) (lf 16712106216) (lf 16712106216))) (node (node (lf 3691192343) (lf 963883583041880142) (lf 3691192343) (lf 3691192343)) (node (lf 66524279021593) (lf 8855446054063609479208) (lf 66524279021593) (lf 66524279021593)) (node (lf 942181) (lf 1044940127917113380) (lf 942181) (lf 942181)) (node (lf 3260675) (lf 7231970434992514236436) (lf 3260675) (lf 3260675))) (node (node (lf 1826977) (lf 7084369458605781860368) (lf 1826977) (lf 1826977)) (node (lf 1459221259950268482) (lf 9298167921729048674362) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 136905372803301) (lf 122610311200824) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342661) (lf 936842186350592042) (lf 3342661) (lf 3342661)))) (node (node (node (lf 4630585349) (lf 107212048007184) (lf 8707854105766852788298) (lf 4630585349)) (node (lf 128104447402149) (lf 102264782405656) (lf 128104447402149) (lf 128104447402149)) (node (lf 131955422773392) (lf 1117012568583372890) (lf 131955422773392) (lf 131955422773392)) (node (lf 16309182643) (lf 1062930883167813640) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892722831) (lf 864793393975787578) (lf 13892722831) (lf 13892722831)) (node (lf 11289920815357025861650) (lf 105563585773596) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675162) (lf 1044940126306500620) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2072701) (lf 1062926485121597452) (lf 2072701) (lf 2072701))) (node (node (lf 3825410057) (lf 1135026965952036954) (lf 3825410057) (lf 3825410057)) (node (lf 9224227823600260169882) (lf 8265006131814288850990) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1925283) (lf 1004423674323501094) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 7305712384087305895972) (lf 3293461) (lf 3293461))) (node (node (lf 2214797329) (lf 8855301925681393827856) (lf 2214797329) (lf 2214797329)) (node (lf 8486466157489704943750) (lf 1080980471687282752) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906726091) (lf 1044957721713770556) (lf 15906726091) (lf 15906726091)) (node (lf 3162451) (lf 882803388063350834) (lf 3162451) (lf 3162451)))) (node (node (node (lf 4764803079) (lf 878304192119652376) (lf 4764803079) (lf 4764803079)) (node (lf 8633913991695749628042) (lf 138548666662936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8043744303020015894674) (lf 9298276037806919712880) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980582645) (lf 127550328602632) (lf 16980582645) (lf 16980582645))) (node (node (lf 1204243) (lf 116561118781504) (lf 1204243) (lf 1204243)) (node (lf 12684927125) (lf 9150593952646429409308) (lf 12684927125) (lf 12684927125)) (node (lf 123709890977949) (lf 882810540257738772) (lf 123709890977949) (lf 123709890977949)) (node (lf 139104664527037) (lf 8707745985290935238668) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 12550627467) (lf 7895891089861657165840) (lf 12550627467) (lf 12550627467)) (node (lf 16980091067) (lf 8043744282121173909550) (lf 16980091067) (lf 16980091067)) (node (lf 16443580645) (lf 1004418177033715754) (lf 16443580645) (lf 16443580645)) (node (lf 3326245) (lf 7305793448880598712356) (lf 3326245) (lf 3326245))) (node (node (lf 319523) (lf 1008922874427998224) (lf 319523) (lf 319523)) (node (lf 51132458688581) (lf 117661569302606) (lf 51132458688581) (lf 51132458688581)) (node (lf 1135039063399416036) (lf 909835989198389318) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3514795) (lf 945859281344233528) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033271307) (lf 878297595318222876) (lf 5033271307) (lf 5033271307)) (node (lf 4093943821) (lf 1080980469002928152) (lf 4093943821) (lf 4093943821)) (node (lf 1098999269653364884) (lf 108864469516296) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16577880247) (lf 7231862344203410636812) (lf 16577880247) (lf 16577880247))) (node (node (lf 10182728842672787832836) (lf 16107462768) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 135801968418983) (lf 8043645199630836695080) (lf 135801968418983) (lf 135801968418983)) (node (lf 778327) (lf 1004396186398179364) (lf 778327) (lf 778327)) (node (lf 1958111) (lf 6936714443421567451156) (lf 1958111) (lf 1958111))) (node (node (lf 103914386137229) (lf 756683907336044560) (lf 103914386137229) (lf 103914386137229)) (node (lf 4362575929) (lf 136351656640566) (lf 4362575929) (lf 4362575929)) (node (lf 15638257863) (lf 1044940128856637490) (lf 15638257863) (lf 15638257863)) (node (lf 3359035) (lf 8707908128071660404772) (lf 3359035) (lf 3359035))) (node (node (lf 100617059377319) (lf 702645109854011416) (lf 100617059377319) (lf 100617059377319)) (node (lf 100344827939109294114947084) (lf 136354475212896) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943791) (lf 1098989372571549770) (lf 16040943791) (lf 16040943791)) (node (lf 3195253) (lf 7748515319844572790844) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1204359) (lf 878285499884830736) (lf 8707755023276515573828) (lf 1204359)) (node (lf 57728185999399) (lf 8855220865286147522584) (lf 57728185999399) (lf 57728185999399)) (node (lf 53331750412305) (lf 1117015860944044108) (lf 53331750412305) (lf 53331750412305)) (node (lf 1990771) (lf 1099005865245966440) (lf 1990771) (lf 1990771))) (node (node (lf 702640716170477700) (lf 927848737299611694) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 335889) (lf 6862972507520915324956) (lf 335889) (lf 335889)) (node (lf 189124053745688) (lf 105012756152332) (lf 189124053745688) (lf 189124053745688)) (node (lf 8255332443) (lf 8707628891700623392780) (lf 8255332443) (lf 8255332443))) (node (node (lf 12282175639) (lf 117661972848726) (lf 12282175639) (lf 12282175639)) (node (lf 33539064487979) (lf 9298239969427482083368) (lf 33539064487979) (lf 33539064487979)) (node (lf 876579) (lf 1098983323445657636) (lf 876579) (lf 876579)) (node (lf 3326211) (lf 6936723459416915230756) (lf 3326211) (lf 3326211))) (node (node (lf 1826971) (lf 8855256889685120040976) (lf 1826971) (lf 1826971)) (node (lf 11953940561512599404548) (lf 14228652096) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1117024664621465828) (lf 129757338239032) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3342663) (lf 7305757423382114566186) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 981891930814890000) (lf 2483200005) (lf 2483200005)) (node (lf 15570641062) (lf 7600923333064909127704) (lf 15570641062) (lf 15570641062)) (node (lf 1728595) (lf 8265123247394833252438) (lf 1728595) (lf 1728595)) (node (lf 13724936103172250681444) (lf 990882084149297160) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1187857) (lf 927843788759089210) (lf 1187857) (lf 1187857)) (node (lf 12550824083) (lf 10469605404) (lf 12550824083) (lf 12550824083)) (node (lf 53332555817037) (lf 1099000914021089292) (lf 53332555817037) (lf 53332555817037)) (node (lf 68727329366109) (lf 7453331359479384997900) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 10268885140) (lf 1135030264486920288) (lf 10268885140) (lf 10268885140)) (node (lf 68723839311931) (lf 113261375242286) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876069) (lf 1098983323579875366) (lf 1876069) (lf 1876069)) (node (lf 3473693) (lf 9002812838871671652388) (lf 3473693) (lf 3473693))) (node (node (lf 6510092321) (lf 113259361976336) (lf 6510092321) (lf 6510092321)) (node (lf 99739700883462732043010058) (lf 8855446067257749012544) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16846250187) (lf 891820491177246788) (lf 16846250187) (lf 16846250187)) (node (lf 3211609) (lf 1098976173398360114) (lf 3211609) (lf 3211609)))) (node (node (node (lf 11208417415) (lf 89620398833688) (lf 11208417415) (lf 11208417415)) (node (lf 892971) (lf 981868287690899480) (lf 892971) (lf 892971)) (node (lf 121510330785989) (lf 105013292728328) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104664461525) (lf 1044938474622779400) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 5570453523) (lf 1080969474624847936) (lf 5570453523) (lf 5570453523)) (node (lf 103366039732372) (lf 7084369471799921393704) (lf 103366039732372) (lf 103366039732372)) (node (lf 139103322218709) (lf 1004413777510744084) (lf 139103322218709) (lf 139103322218709)) (node (lf 1139548161054703804) (lf 7748542315054057996300) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 33537051025421) (lf 9297843639466133225488) (lf 33537051025421) (lf 33537051025421)) (node (lf 139101174472861) (lf 9298167915131978907694) (lf 139101174472861) (lf 139101174472861)) (node (lf 15906676933) (lf 1062972119015325738) (lf 15906676933) (lf 15906676933)) (node (lf 3244337) (lf 8560172045895129923620) (lf 3244337) (lf 3244337))) (node (node (lf 1368227) (lf 8265123208911926280208) (lf 1368227) (lf 1368227)) (node (lf 51132458688525) (lf 14631469146) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554371817700) (lf 1044943978019749958) (lf 138554371817700) (lf 138554371817700)) (node (lf 3228003) (lf 891820483057057848) (lf 3228003) (lf 3228003)))) (node (node (node (lf 11476770955) (lf 13087506460) (lf 11476770955) (lf 11476770955)) (node (lf 1433647) (lf 9150548914451132366872) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 120959097602056) (lf 1761367) (lf 1761367)) (node (lf 2039929) (lf 7748371178268217606156) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657363) (lf 16912769148) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107989974220161174) (lf 9298023796645367906344) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827031) (lf 860290893927120932) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 6272640663966070390804) (lf 8658067569) (lf 8658067569))) (node (node (lf 6936696433977169445004) (lf 9150341744470226436112) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 106115624304800) (lf 9150666024534118629430) (lf 106115624304800) (lf 106115624304800)) (node (lf 16577781927) (lf 1098983324385181746) (lf 16577781927) (lf 16577781927)) (node (lf 3350935) (lf 9002812839971183280166) (lf 3350935) (lf 3350935))) (node (node (lf 127005875314855) (lf 8264843990133075312664) (lf 127005875314855) (lf 127005875314855)) (node (lf 43435743043599) (lf 963883575726948428) (lf 43435743043599) (lf 43435743043599)) (node (lf 8855513644349823500462) (lf 1044957723055947856) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3252619) (lf 9002893916859104002108) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 155653) (lf 3391869) (lf 7748542341442337062972) (lf 155653)) (node (lf 8486322024707362447522) (lf 92369177608216) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 131405666967755) (lf 123159530176588) (lf 131405666967755) (lf 131405666967755)) (node (lf 7584161873) (lf 1062972121699680338) (lf 7584161873) (lf 7584161873))) (node (node (lf 13624500363) (lf 1008895937198424092) (lf 13624500363) (lf 13624500363)) (node (lf 855780147877691534) (lf 9150593950447406153752) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 5839052823) (lf 134153237331976) (lf 5839052823) (lf 5839052823)) (node (lf 8121131065) (lf 6936723446222775697420) (lf 8121131065) (lf 8121131065))) (node (node (lf 117108525703317) (lf 117660831105100) (lf 117108525703317) (lf 117108525703317)) (node (lf 66524816023607) (lf 1008898681950797864) (lf 66524816023607) (lf 66524816023607)) (node (lf 106390194929471084095471648) (lf 1004411579561197604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8658034753) (lf 7453250299084138692628) (lf 8658034753) (lf 8658034753))) (node (node (lf 8117414157133615890572) (lf 95667175669776) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 614467) (lf 9150449853951027707962) (lf 614467) (lf 614467)) (node (lf 13282160193960349040680) (lf 122608700391480) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3522881) (lf 8560136018197622521894) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1335443) (lf 878301992559493136) (lf 8707800059272789360708) (lf 1335443)) (node (lf 31338833158153) (lf 100065759117336) (lf 31338833158153) (lf 31338833158153)) (node (lf 12396716473473078755344) (lf 9150548944137946316878) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 16846332147) (lf 738667307118723080) (lf 16846332147) (lf 16846332147))) (node (node (lf 5301739535) (lf 1116999921649516590) (lf 5301739535) (lf 5301739535)) (node (lf 7583834129) (lf 8043564128240474112028) (lf 7583834129) (lf 7583834129)) (node (lf 104575551798932480008470554) (lf 891817738975625228) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16980598971) (lf 846753699786588172) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429642887) (lf 1008923977362178134) (lf 14429642887) (lf 14429642887)) (node (lf 103916399583387) (lf 8264979110216524578862) (lf 103916399583387) (lf 103916399583387)) (node (lf 1876163) (lf 105014500982822) (lf 1876163) (lf 1876163)) (node (lf 3293449) (lf 7305676355290286866468) (lf 3293449) (lf 3293449))) (node (node (lf 1826959) (lf 105562780467216) (lf 1826959) (lf 1826959)) (node (lf 47834057990151) (lf 138551351017536) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315742795) (lf 891816085010505788) (lf 7315742795) (lf 7315742795)) (node (lf 3457357) (lf 9002857878166480322602) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221601413) (lf 1080943082922860560) (lf 13221601413) (lf 13221601413)) (node (lf 129205167055019) (lf 9298023787849274884120) (lf 129205167055019) (lf 129205167055019)) (node (lf 120410953392339) (lf 9150593986731289870426) (lf 120410953392339) (lf 120410953392339)) (node (lf 136905641320661) (lf 93462246801416) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 114908697059469) (lf 1008913531397734458) (lf 114908697059469) (lf 114908697059469)) (node (lf 8929061901273685835922) (lf 138548935098396) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605853) (lf 860280997248581652) (lf 68725718605853) (lf 68725718605853)) (node (lf 114852675792889672658288700) (lf 8707709956493916209164) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 6107389979) (lf 6420151563962208682000) (lf 6107389979) (lf 6107389979)) (node (lf 8389140541) (lf 136351119769646) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 860290894329774122) (lf 7852630117) (lf 7852630117)) (node (lf 3440927) (lf 7231970443788607258660) (lf 3440927) (lf 3440927))) (node (node (lf 10805780625) (lf 136349106503696) (lf 10805780625) (lf 10805780625)) (node (lf 1053955576127045770) (lf 9298276011418640646208) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 68727060930637) (lf 1004423676336767044) (lf 68727060930637) (lf 68727060930637)) (node (lf 3490139) (lf 9002893911361545863218) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9739988966106397196292) (lf 963877532842246168) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 7315218445) (lf 8265069170114444247064) (lf 7315218445) (lf 7315218445)) (node (lf 134704470319253) (lf 105014769303560) (lf 134704470319253) (lf 134704470319253)) (node (lf 8121147507) (lf 6936642381429482881036) (lf 8121147507) (lf 8121147507))) (node (node (lf 14161191059) (lf 1597516) (lf 14161191059) (lf 14161191059)) (node (lf 134153036398740) (lf 837761894768394280) (lf 134153036398740) (lf 134153036398740)) (node (lf 1008927827197329564) (lf 1044940126843371540) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 2056439) (lf 8707809035685718540300) (lf 2056439) (lf 2056439))) (node (node (lf 85837127663781805736230924) (lf 8855139796094808195088) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516151) (lf 105565330604086) (lf 516151) (lf 516151)) (node (lf 9003074085041038983332) (lf 882810542271004722) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3309875) (lf 9002902910864219226148) (lf 3309875) (lf 3309875))) (node (node (lf 11342749829) (lf 9150666003643397701648) (lf 11342749829) (lf 11342749829)) (node (lf 59929625501773) (lf 123159664394326) (lf 59929625501773) (lf 59929625501773)) (node (lf 7449960495) (lf 1099000917913403462) (lf 7449960495) (lf 7449960495)) (node (lf 3309929) (lf 1062960569982206008) (lf 3309929) (lf 3309929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359103) (lf 8707809062073997606972) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 9150341748868272947224) (lf 1384489) (lf 1384489)) (node (lf 8781650092566125265038) (lf 1008923970718318668) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507192074449) (lf 1044957723861254236) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 42333143965709) (lf 1135014318951071772) (lf 42333143965709) (lf 42333143965709)) (node (lf 385065) (lf 6862945485923151052828) (lf 385065) (lf 385065)) (node (lf 1108007568553951382) (lf 1004392886252634124) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905708437736) (lf 7231889365801174908940) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 14295474325) (lf 136352529055820) (lf 14295474325) (lf 14295474325)) (node (lf 35737953443865) (lf 1080980470076669992) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709957996704) (lf 1004418176631062564) (lf 123709957996704) (lf 123709957996704)) (node (lf 3187075) (lf 7231925398996240449556) (lf 3187075) (lf 3187075))) (node (node (lf 1319063) (lf 8264925050528321617936) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 1135009369000869946) (lf 1663171) (lf 1663171)) (node (lf 136905372803303) (lf 122609103093816) (lf 136905372803303) (lf 136905372803303)) (node (lf 3227973) (lf 846770192461004842) (lf 3227973) (lf 3227973)))) (node (node (node (lf 872488965) (lf 878307490117713936) (lf 8707773038774536716358) (lf 872488965)) (node (lf 7046897705) (lf 9150404799263056248856) (lf 7046897705) (lf 7046897705)) (node (lf 132506252353681) (lf 1008923978503028822) (lf 132506252353681) (lf 132506252353681)) (node (lf 16577880243) (lf 1062926485121237000) (lf 16577880243) (lf 16577880243))) (node (node (lf 9731956875) (lf 963877534855512118) (lf 9731956875) (lf 9731956875)) (node (lf 63225610002451) (lf 102265050841116) (lf 63225610002451) (lf 63225610002451)) (node (lf 121510733439179) (lf 1004417075508805644) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250171) (lf 936825693676175372) (lf 16846250171) (lf 16846250171))) (node (node (lf 31337759285257) (lf 1135024766928781398) (lf 31337759285257) (lf 31337759285257)) (node (lf 9224227824150620029098) (lf 7600923345159537033262) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1892547) (lf 1004410480183771174) (lf 1892547) (lf 1892547)) (node (lf 3178773) (lf 8707628904894762926116) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 7896071233846752313360) (lf 2214830097) (lf 2214830097)) (node (lf 963883583311200390) (lf 8265069192104676802624) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7181262891) (lf 1004418178241675324) (lf 7181262891) (lf 7181262891)) (node (lf 3490127) (lf 8707908131370195288106) (lf 3490127) (lf 3490127)))) (node (node (node (lf 882795696851353733) (lf 878287699444989976) (lf 882795696851353733) (lf 882795696851353733)) (node (lf 1053944579064422562) (lf 123155503644696) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 133604958691475) (lf 9150666047623862812768) (lf 133604958691475) (lf 133604958691475)) (node (lf 16443662549) (lf 990885382684229640) (lf 16443662549) (lf 16443662549))) (node (node (lf 936836693155233932) (lf 13087801408) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 12013838485) (lf 1134992876326453276) (lf 12013838485) (lf 12013838485)) (node (lf 68725718491165) (lf 122605479067668) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067180253) (lf 7674728317161321299980) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14698127515) (lf 83572547584016) (lf 14698127515) (lf 14698127515)) (node (lf 106115557187741) (lf 8265069182209072152622) (lf 106115557187741) (lf 106115557187741)) (node (lf 7852564517) (lf 891817740988891178) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 8560136017098110894116) (lf 3195173) (lf 3195173))) (node (node (lf 15100813457) (lf 8265069165716397735952) (lf 15100813457) (lf 15100813457)) (node (lf 51132727140427) (lf 16107044940) (lf 51132727140427) (lf 51132727140427)) (node (lf 110016824881924623630630988) (lf 1062972120760156228) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3408225) (lf 882808885621522488) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9740061028098951421956) (lf 1116999920173121560) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 499725) (lf 963886878691082264) (lf 499725) (lf 499725)) (node (lf 134704470204565) (lf 105015977410568) (lf 134704470204565) (lf 134704470204565)) (node (lf 16712130775) (lf 6567779557548658819084) (lf 16712130775) (lf 16712130775))) (node (node (lf 14161436819) (lf 14631329882) (lf 14161436819) (lf 14161436819)) (node (lf 93696104730989123407757334) (lf 105564391079976) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1826911) (lf 860278799299035172) (lf 1826911) (lf 1826911)) (node (lf 2023663) (lf 6272631656766815633428) (lf 2023663) (lf 2023663))) (node (node (lf 88521223348365) (lf 6862945479326081286160) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 8855301946572114755638) (lf 1564855) (lf 1564855)) (node (lf 6912794663) (lf 1004413779524010034) (lf 6912794663) (lf 6912794663)) (node (lf 3522871) (lf 8707800041680603316260) (lf 3522871) (lf 3522871))) (node (node (lf 1368103) (lf 6715317487938654404632) (lf 1368103) (lf 1368103)) (node (lf 51132458639373) (lf 136354072559706) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194319) (lf 1044946177043005514) (lf 16175194319) (lf 16175194319)) (node (lf 3457393) (lf 1099008059235991608) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1335429) (lf 3473791) (lf 8707908141265799938108) (lf 1335429)) (node (lf 3825541159) (lf 783709903146827800) (lf 3825541159) (lf 3825541159)) (node (lf 62127843434573) (lf 1117012562409111628) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507124990160) (lf 1062977068226936936) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 86321394720907) (lf 11678277678) (lf 86321394720907) (lf 86321394720907)) (node (lf 4362461201) (lf 8264898035527627112476) (lf 4362461201) (lf 4362461201)) (node (lf 6510272537) (lf 1004396184787566604) (lf 6510272537) (lf 6510272537)) (node (lf 2056315) (lf 7748398199865981878284) (lf 2056315) (lf 2056315))) (node (node (lf 3691175955) (lf 1008919579315667022) (lf 3691175955) (lf 3691175955)) (node (lf 11511056563710617518104) (lf 9150593959243499175976) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 876647) (lf 1044957720103157796) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 7305757411287486660628) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 100065222246416) (lf 1269911) (lf 1269911)) (node (lf 1459208065340948484) (lf 9298276008120105762874) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 132506789388457) (lf 127556167467064) (lf 132506789388457) (lf 132506789388457)) (node (lf 3162439) (lf 990885382684344362) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1409392645) (lf 927848735286345744) (lf 9003074085033454960744) (lf 1409392645)) (node (lf 11342758052) (lf 8043618169236979400728) (lf 11342758052) (lf 11342758052)) (node (lf 1080987069898670224) (lf 1135026967092887642) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 9224480056519836713138) (lf 765702099425329160) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 11745222795) (lf 12483584058) (lf 11745222795) (lf 11745222795)) (node (lf 12550856883) (lf 8265006121918684200988) (lf 12550856883) (lf 12550856883)) (node (lf 9224371956933029609626) (lf 1044957718492545036) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 68727732084829) (lf 1098955282677432332) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 87971199107220) (lf 1080987066810892384) (lf 87971199107220) (lf 87971199107220)) (node (lf 1548349) (lf 8855301942174068244526) (lf 1548349) (lf 1548349)) (node (lf 1990851) (lf 1044940128051331110) (lf 1990851) (lf 1990851)) (node (lf 3326229) (lf 7453286336677250744356) (lf 3326229) (lf 3326229))) (node (node (lf 4362346521) (lf 9150449830861283524624) (lf 4362346521) (lf 4362346521)) (node (lf 50033081294923) (lf 8855401031261475225664) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726059) (lf 1062954528037240892) (lf 15906726059) (lf 15906726059)) (node (lf 3227987) (lf 891810587452309554) (lf 3227987) (lf 3227987)))) (node (node (node (lf 4765048839) (lf 864780748853870616) (lf 4765048839) (lf 4765048839)) (node (lf 352293) (lf 927825091357147160) (lf 352293) (lf 352293)) (node (lf 8929188018558074372242) (lf 122605479125012) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641205973) (lf 129749620293640) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 3422724115) (lf 981890282822516800) (lf 3422724115) (lf 3422724115)) (node (lf 16443220133) (lf 7084333443002902364200) (lf 16443220133) (lf 16443220133)) (node (lf 139103053766869) (lf 1004410478975811604) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664395965) (lf 7453376395475658784780) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 14698111115) (lf 8264825971336519286800) (lf 14698111115) (lf 14698111115)) (node (lf 139100906021021) (lf 8265123225404600696878) (lf 139100906021021) (lf 139100906021021)) (node (lf 15638241477) (lf 1004423674591936554) (lf 15638241477) (lf 15638241477)) (node (lf 3162407) (lf 7453367401470543560740) (lf 3162407) (lf 3162407))) (node (node (lf 352291) (lf 1080980468466057232) (lf 352291) (lf 352291)) (node (lf 59928551710789) (lf 123159127523406) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399416036) (lf 1004413780866187334) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3539297) (lf 990895278289027128) (lf 3539297) (lf 3539297)))) (node (node (node (lf 5033517067) (lf 878301993364799516) (lf 5033517067) (lf 5033517067)) (node (lf 7315365925) (lf 1117009266021957656) (lf 7315365925) (lf 7315365925)) (node (lf 1098995421161226388) (lf 122608834625544) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16577781943) (lf 7305649320498383061004) (lf 16577781943) (lf 16577781943))) (node (node (lf 1243006692703223812) (lf 16107724912) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 135801968320663) (lf 8265006128515753967656) (lf 135801968320663) (lf 135801968320663)) (node (lf 778319) (lf 860285396368900132) (lf 778319) (lf 778319)) (node (lf 1958079) (lf 7305649324896429572116) (lf 1958079) (lf 1958079))) (node (node (lf 121506572181645) (lf 7600815242275805528080) (lf 121506572181645) (lf 121506572181645)) (node (lf 96718788228421268288241696) (lf 1080963973643862070) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15638257831) (lf 1044957721042681906) (lf 15638257831) (lf 15638257831)) (node (lf 3391803) (lf 9003074047650059616292) (lf 3391803) (lf 3391803))) (node (node (lf 96218610196615) (lf 954848893110288408) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 138553498501216) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1099000918181838922) (lf 16040911055) (lf 16040911055)) (node (lf 3277173) (lf 8117450201319434911804) (lf 3277173) (lf 3277173))))) (node (node (node (node (lf 1597575) (lf 878287698908119056) (lf 7674755369545411149892) (lf 1597575)) (node (lf 57727112241161) (lf 9150368770466037219352) (lf 57727112241161) (lf 57727112241161)) (node (lf 62127843434513) (lf 1117024657037197388) (lf 62127843434513) (lf 62127843434513)) (node (lf 7852679251) (lf 1099005867393450088) (lf 7852679251) (lf 7852679251))) (node (node (lf 79174300680324) (lf 963877534318641198) (lf 79174300680324) (lf 79174300680324)) (node (lf 925737) (lf 7084333436405832597532) (lf 925737) (lf 925737)) (node (lf 1794139) (lf 122604942196748) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 801717703244398604) (lf 8255135803) (lf 8255135803))) (node (node (lf 14429659287) (lf 123159530987616) (lf 14429659287) (lf 14429659287)) (node (lf 94905178124558541550665754) (lf 9298275998224501112872) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106994141370981130044981282) (lf 1099000915631702052) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 8707610890496253411364) (lf 3178761) (lf 3178761))) (node (node (lf 1237135) (lf 9150404794865009737744) (lf 1237135) (lf 1237135)) (node (lf 125358554259650) (lf 119859653066816) (lf 125358554259650) (lf 125358554259650)) (node (lf 9150666052579048063144) (lf 134153237332024) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3162443) (lf 7453331375972059414570) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630683653) (lf 1008895936393117712) (lf 4630683653) (lf 4630683653)) (node (lf 15570641060) (lf 8043645190834743672856) (lf 15570641060) (lf 15570641060)) (node (lf 63228026216531) (lf 9150566962934502342742) (lf 63228026216531) (lf 63228026216531)) (node (lf 1675405039932162148) (lf 1044925280483049480) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1140957193) (lf 116561320296506) (lf 1140957193) (lf 1140957193)) (node (lf 16308986035) (lf 119857237147676) (lf 16308986035) (lf 16308986035)) (node (lf 68725987057755) (lf 860277698713649172) (lf 68725987057755) (lf 68725987057755)) (node (lf 68727329366077) (lf 7674692288364302270476) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 10738671766) (lf 1117024662070427760) (lf 10738671766) (lf 10738671766)) (node (lf 4094124061) (lf 14228504622) (lf 4094124061) (lf 4094124061)) (node (lf 7315726437) (lf 1099000915765919782) (lf 7315726437) (lf 7315726437)) (node (lf 3490077) (lf 846766893926121508) (lf 3490077) (lf 3490077))) (node (node (lf 10805813401) (lf 14228258832) (lf 10805813401) (lf 10805813401)) (node (lf 99740291179273090748661770) (lf 9150593972437638709312) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250155) (lf 1004411581708681284) (lf 16846250155) (lf 16846250155)) (node (lf 3359067) (lf 7231970451485188653106) (lf 3359067) (lf 3359067)))) (node (node (node (lf 13355901063) (lf 107212584878104) (lf 13355901063) (lf 13355901063)) (node (lf 4093992997) (lf 1008889885857775640) (lf 4093992997) (lf 4093992997)) (node (lf 134705007206611) (lf 122605478772744) (lf 134705007206611) (lf 134705007206611)) (node (lf 16980549861) (lf 1062952873400696840) (lf 16980549861) (lf 16980549861))) (node (node (lf 82814444134824463330082835) (lf 1080971125838446656) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 134153036513444) (lf 100066832859176) (lf 134153036513444) (lf 134153036513444)) (node (lf 123709890928797) (lf 1004417076045676564) (lf 123709890928797) (lf 123709890928797)) (node (lf 1139548161054572732) (lf 8117477196528920117260) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 33537050976269) (lf 6198808649475800924176) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091037) (lf 9150666020136072118318) (lf 16980091037) (lf 16980091037)) (node (lf 15906676901) (lf 1098983323848310826) (lf 15906676901) (lf 15906676901)) (node (lf 3326257) (lf 8707745998485074772004) (lf 3326257) (lf 3326257))) (node (node (lf 1400995) (lf 8855419019271705673744) (lf 1400995) (lf 1400995)) (node (lf 59928551710733) (lf 15034122336) (lf 59928551710733) (lf 59928551710733)) (node (lf 138554573168868) (lf 1044957722384859206) (lf 138554573168868) (lf 138554573168868)) (node (lf 3309923) (lf 909834881834975288) (lf 3309923) (lf 3309923)))) (node (node (node (lf 13624254603) (lf 107212853313564) (lf 13624254603) (lf 13624254603)) (node (lf 3154468903) (lf 8265123213309972791320) (lf 3154468903) (lf 3154468903)) (node (lf 5839151175) (lf 122610311200776) (lf 5839151175) (lf 5839151175)) (node (lf 66528440393785) (lf 8560027917512914272268) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10268876947) (lf 16913031292) (lf 10268876947) (lf 10268876947)) (node (lf 1107989974220062870) (lf 11274911784) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1827023) (lf 1004406082002976804) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 6567806583544469602324) (lf 8658067553) (lf 8658067553))) (node (node (lf 8117288054694580748428) (lf 9297915697060171284496) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12953567392) (lf 105565599039546) (lf 12953567392) (lf 12953567392)) (node (lf 15503777959) (lf 1099000916571226162) (lf 15503777959) (lf 15503777959)) (node (lf 3375425) (lf 846767993437749286) (lf 3375425) (lf 3375425))) (node (node (lf 127004935774343) (lf 9150287705672744402968) (lf 127004935774343) (lf 127004935774343)) (node (lf 100949364644900102929465414) (lf 981897974504865868) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1974385) (lf 1062972121565462608) (lf 1974385) (lf 1974385)) (node (lf 3449251) (lf 7453376421863937851452) (lf 3449251) (lf 3449251)))))) (node (node (node (node (node (lf 286725) (lf 3416479) (lf 8117477222917199183932) (lf 286725)) (node (lf 8486285992611741450374) (lf 7895963151853741735960) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 131405666967751) (lf 136353669906508) (lf 131405666967751) (lf 131405666967751)) (node (lf 111225898279995991999184976) (lf 1098993765584617535) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1155085) (lf 1008913529384468508) (lf 1155085) (lf 1155085)) (node (lf 1071961176664260774) (lf 9298167903037351002136) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 135804116164807) (lf 860268902083624972) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121032761) (lf 8707610877302113878028) (lf 8121032761) (lf 8121032761))) (node (node (lf 10268876933) (lf 119859854393420) (lf 10268876933) (lf 10268876933)) (node (lf 31339772715033) (lf 1080956277062467624) (lf 31339772715033) (lf 31339772715033)) (node (lf 123709958095056) (lf 909832139095752740) (lf 123709958095056) (lf 123709958095056)) (node (lf 8657969249) (lf 8117333085738890510356) (lf 8657969249) (lf 8657969249))) (node (node (lf 270363) (lf 783705505100316688) (lf 270363) (lf 270363)) (node (lf 680003) (lf 12482871354) (lf 680003) (lf 680003)) (node (lf 13282196222757368004648) (lf 108864469516344) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3547567) (lf 8707709970787567370278) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 837759150552727568) (lf 8707809066472044118084) (lf 1597587)) (node (lf 57728185999397) (lf 8043600154838469885976) (lf 57728185999397) (lf 57728185999397)) (node (lf 132506252353743) (lf 8855446074954330406990) (lf 132506252353743) (lf 132506252353743)) (node (lf 16443662547) (lf 765688905285599240) (lf 16443662547) (lf 16443662547))) (node (node (lf 5301723147) (lf 1135014320159031342) (lf 5301723147) (lf 5301723147)) (node (lf 11216124835161132302352) (lf 8264925057125391384604) (lf 11216124835161132302352) (lf 11216124835161132302352)) (node (lf 104576584825608357357961242) (lf 1004411577950584844) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16846315739) (lf 882782497342423052) (lf 16846315739) (lf 16846315739))) (node (node (lf 14429905047) (lf 1080981571400237142) (lf 14429905047) (lf 14429905047)) (node (lf 138001394393259) (lf 8855274920576303972398) (lf 138001394393259) (lf 138001394393259)) (node (lf 1876131) (lf 122606687027238) (lf 1876131) (lf 1876131)) (node (lf 3326217) (lf 7453250307880231714852) (lf 3326217) (lf 3326217))) (node (node (lf 8191210140627507527822) (lf 864770298393133072) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 12027736546106338197510) (lf 1008911876090331200) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315742763) (lf 891817742196850748) (lf 7315742763) (lf 7315742763)) (node (lf 3359055) (lf 8707746001783609655338) (lf 3359055) (lf 3359055)))) (node (node (node (lf 11074183301) (lf 1080971122617221136) (lf 11074183301) (lf 11074183301)) (node (lf 129204361715851) (lf 10201169944) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605092925651) (lf 9298167939321234718810) (lf 133605092925651) (lf 133605092925651)) (node (lf 16712114419) (lf 846770192460890120) (lf 16712114419) (lf 16712114419))) (node (node (lf 114909770817677) (lf 1080966176089964602) (lf 114909770817677) (lf 114909770817677)) (node (lf 12685041829) (lf 116558702149660) (lf 12685041829) (lf 12685041829)) (node (lf 68725987057741) (lf 1004396185324437524) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672121417788) (lf 9002857861673805905932) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10537361555) (lf 6715299469142098378768) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311901) (lf 138550143057966) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315693637) (lf 1004406082405629994) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 7305757420083579682852) (lf 3490079) (lf 3490079))) (node (node (lf 12953329817) (lf 927820693310636048) (lf 12953329817) (lf 12953329817)) (node (lf 1053962173196812426) (lf 14362001484) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 8389533805) (lf 1044942878508122180) (lf 8389533805) (lf 8389533805)) (node (lf 3539291) (lf 7453376416366379712562) (lf 3539291) (lf 3539291)))) (node (node (node (lf 9740061023700435124228) (lf 981891931351760920) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 499749) (lf 8855364980474223640600) (lf 499749) (lf 499749)) (node (lf 134705007206597) (lf 105015306240008) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147447) (lf 8707529812508821061644) (lf 8121147447) (lf 8121147447))) (node (node (lf 12013723795) (lf 13826023502) (lf 12013723795) (lf 12013723795)) (node (lf 1499191) (lf 8264979106917989695528) (lf 1499191) (lf 1499191)) (node (lf 9298167940976811344028) (lf 1044957719029415956) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 2056431) (lf 8707854071681992327180) (lf 2056431) (lf 2056431))) (node (node (lf 86322065875085) (lf 9150287701274697891856) (lf 86322065875085) (lf 86322065875085)) (node (lf 516143) (lf 7600923349557583544374) (lf 516143) (lf 516143)) (node (lf 1892455) (lf 1004410480989077554) (lf 1892455) (lf 1892455)) (node (lf 3359031) (lf 7748542328248197529636) (lf 3359031) (lf 3359031))) (node (node (lf 15369314469) (lf 9298239956233342550032) (lf 15369314469) (lf 15369314469)) (node (lf 51132727140365) (lf 131955757547606) (lf 51132727140365) (lf 51132727140365)) (node (lf 7449731119) (lf 1004417079669555274) (lf 7449731119) (lf 7449731119)) (node (lf 3342697) (lf 1044949469739221048) (lf 3342697) (lf 3342697))))) (node (node (node (node (lf 1106053) (lf 3383707) (lf 9002956967253887303740) (lf 1106053)) (node (lf 2751782949) (lf 6862972505321892069400) (lf 2751782949) (lf 2751782949)) (node (lf 8781650092016033906830) (lf 1117010363385823308) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057856721) (lf 1062972122370768988) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 5167521805) (lf 864783498371137576) (lf 5167521805) (lf 5167521805)) (node (lf 532527) (lf 7084306414808068325404) (lf 532527) (lf 532527)) (node (lf 1108007568553853078) (lf 860278797688422412) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16712122612) (lf 7305676342096147333132) (lf 16712122612) (lf 16712122612))) (node (node (lf 7822122132367603810436) (lf 138546787221539) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 66524816023593) (lf 8265105207707556298792) (lf 66524816023593) (lf 66524816023593)) (node (lf 843877) (lf 990896932388569124) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 7305712375291212873748) (lf 3195139) (lf 3195139))) (node (node (lf 1319055) (lf 8855220860888101011472) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 9298140900131284402234) (lf 1728707) (lf 1728707)) (node (lf 132506789404841) (lf 122609505796152) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260741) (lf 882798990016839722) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1409359877) (lf 10939924496) (lf 8707800062571324244042) (lf 1409359877)) (node (lf 7046766601) (lf 9297978751853001097240) (lf 7046766601) (lf 7046766601)) (node (lf 131956429430990) (lf 1117010369560117334) (lf 131956429430990) (lf 131956429430990)) (node (lf 16846315731) (lf 738671705165299720) (lf 16846315731) (lf 16846315731))) (node (node (lf 9731956871) (lf 1008913531129298998) (lf 9731956871) (lf 9731956871)) (node (lf 63225878437907) (lf 9150422815860589019164) (lf 63225878437907) (lf 63225878437907)) (node (lf 138003542139083) (lf 1004418175020449804) (lf 138003542139083) (lf 138003542139083)) (node (lf 16846119099) (lf 990868890009927692) (lf 16846119099) (lf 16846119099))) (node (node (lf 1677893641) (lf 1008926176385433690) (lf 1677893641) (lf 1677893641)) (node (lf 9224227824150620029082) (lf 954868685796278318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990891) (lf 1004413778718703654) (lf 1990891) (lf 1990891)) (node (lf 3195157) (lf 801730897383931940) (lf 3195157) (lf 3195157))) (node (node (lf 4362346525) (lf 8043645186436697161744) (lf 4362346525) (lf 4362346525)) (node (lf 1035941177349128326) (lf 9150512907644345892928) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16040960235) (lf 1004423675799896124) (lf 16040960235) (lf 16040960235)) (node (lf 3539279) (lf 9003074050948594499626) (lf 3539279) (lf 3539279)))) (node (node (node (lf 1105927) (lf 878297595049787416) (lf 1105927) (lf 1105927)) (node (lf 1053937981793255562) (lf 131951596797976) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 133605361344659) (lf 9298240000213807661152) (lf 133605361344659) (lf 133605361344659)) (node (lf 139104933028069) (lf 1062942977795899400) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 114359947894926) (lf 105564055633984) (lf 114359947894926) (lf 114359947894926)) (node (lf 16443138213) (lf 9150512887853136592924) (lf 16443138213) (lf 16443138213)) (node (lf 123709890978005) (lf 860290892853379092) (lf 123709890978005) (lf 123709890978005)) (node (lf 139105067180221) (lf 7748515293456293724172) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 12550627475) (lf 684626313297985552) (lf 12550627475) (lf 12550627475)) (node (lf 139101174472891) (lf 1008922876441264174) (lf 139101174472891) (lf 139101174472891)) (node (lf 6778560549) (lf 909832139498405930) (lf 6778560549) (lf 6778560549)) (node (lf 3260709) (lf 8707709969688055742500) (lf 3260709) (lf 3260709))) (node (node (lf 15101075617) (lf 8855364976076177129488) (lf 15101075617) (lf 15101075617)) (node (lf 59928820162635) (lf 16643981388) (lf 59928820162635) (lf 59928820162635)) (node (lf 139104396091627) (lf 1098986074036666436) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440993) (lf 909830483788398648) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138699) (lf 1135014318682636312) (lf 1138699) (lf 1138699)) (node (lf 892989) (lf 981901277200597016) (lf 892989) (lf 892989)) (node (lf 1098999269653364932) (lf 107764957872136) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 16712130743) (lf 738667308461096972) (lf 16712130743) (lf 16712130743))) (node (node (lf 7748434236364146507923) (lf 15033720928) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 93696104730988573316399126) (lf 864783492532666408) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 794719) (lf 1004393987374891044) (lf 794719) (lf 794719)) (node (lf 2023647) (lf 6567779561946705330196) (lf 2023647) (lf 2023647))) (node (node (lf 121506840682645) (lf 7084306408210998558736) (lf 121506840682645) (lf 121506840682645)) (node (lf 1564847) (lf 9150449851752004452406) (lf 1564847) (lf 1564847)) (node (lf 16040927463) (lf 945860937054306354) (lf 16040927463) (lf 16040927463)) (node (lf 3277113) (lf 8707809048879858073636) (lf 3277113) (lf 3277113))) (node (node (lf 88859811084653856798556166) (lf 7084252369413516525592) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 59928551661581) (lf 138553095848026) (lf 59928551661581) (lf 59928551661581)) (node (lf 16175194287) (lf 1044957722653294666) (lf 16175194287) (lf 16175194287)) (node (lf 3482023) (lf 7305793462074738245692) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1597573) (lf 3506559) (lf 9003074060844199149628) (lf 1597573)) (node (lf 2751782921) (lf 7600842268271616311320) (lf 2751782921) (lf 2751782921)) (node (lf 44535523155985) (lf 1135026961187029068) (lf 44535523155985) (lf 44535523155985)) (node (lf 132507124957392) (lf 1062977062656868447) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 86321394720901) (lf 13087653934) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583686673) (lf 8855193845887406506012) (lf 7583686673) (lf 7583686673)) (node (lf 8120885273) (lf 860285394758287372) (lf 8120885273) (lf 8120885273)) (node (lf 8389615707) (lf 8117333081340843999244) (lf 8389615707) (lf 8389615707))) (node (node (lf 10268893331) (lf 1117005970372755534) (lf 10268893331) (lf 10268893331)) (node (lf 11511308769138242289688) (lf 9298167911833444024360) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 942183) (lf 1062954526426628132) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 7748479269057321205780) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 819734302119346192) (lf 1269903) (lf 1269903)) (node (lf 11953940561512599404548) (lf 12885524544) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 136904835899561) (lf 127558314950712) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211591) (lf 1062942977796014122) (lf 3211591) (lf 3211591)))) (node (node (node (lf 2483134469) (lf 116561319952400) (lf 2483134469) (lf 2483134469)) (node (lf 127554691580068) (lf 9150422813661565763608) (lf 127554691580068) (lf 127554691580068)) (node (lf 1080987069898670224) (lf 1080987070099226720) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2007157) (lf 90163711868936) (lf 2007157) (lf 2007157))) (node (node (lf 11745222791) (lf 13087752250) (lf 11745222791) (lf 11745222791)) (node (lf 12282388627) (lf 8855301932278463594524) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956382669815962) (lf 1062972117002059788) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084797) (lf 7231970430594467725324) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 87971199107220) (lf 1080987068958376032) (lf 87971199107220) (lf 87971199107220)) (node (lf 4362575931) (lf 9150449847353957941294) (lf 4362575931) (lf 4362575931)) (node (lf 1990819) (lf 1062954526560845862) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 7748434241857140441124) (lf 3375389) (lf 3375389))) (node (node (lf 6509830169) (lf 9298023783451228373008) (lf 6509830169) (lf 6509830169)) (node (lf 58829979639883) (lf 8265123235300205346880) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040943819) (lf 1062972120223285308) (lf 16040943819) (lf 16040943819)) (node (lf 3277139) (lf 909824986230226994) (lf 3277139) (lf 3277139)))) (node (node (node (lf 11208351879) (lf 878307490654584856) (lf 11208351879) (lf 11208351879)) (node (lf 499755) (lf 116558433714200) (lf 499755) (lf 499755)) (node (lf 8929206032956583854226) (lf 122608700391487) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 16712114405) (lf 882808885621522440) (lf 16712114405) (lf 16712114405))) (node (node (lf 5570207763) (lf 1008911880586788928) (lf 5570207763) (lf 5570207763)) (node (lf 16443220117) (lf 95668786282536) (lf 16443220117) (lf 16443220117)) (node (lf 121510733455517) (lf 891817739512496148) (lf 121510733455517) (lf 121510733455517)) (node (lf 139104127525053) (lf 8707754992490189996044) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698373275) (lf 8855121781696298680336) (lf 14698373275) (lf 14698373275)) (node (lf 12953559197) (lf 8855419035764380090414) (lf 12953559197) (lf 12953559197)) (node (lf 15638241445) (lf 1044940128319766570) (lf 15638241445) (lf 15638241445)) (node (lf 3211559) (lf 7748515306650433257508) (lf 3211559) (lf 3211559))) (node (node (lf 417827) (lf 8265105194513416765456) (lf 417827) (lf 417827)) (node (lf 42336231399437) (lf 136353267253326) (lf 42336231399437) (lf 42336231399437)) (node (lf 131957302051044) (lf 1004418178912763974) (lf 131957302051044) (lf 131957302051044)) (node (lf 3162467) (lf 1044938474622779448) (lf 3162467) (lf 3162467)))) (node (node (node (lf 9597722763) (lf 837759151358033948) (lf 9597722763) (lf 9597722763)) (node (lf 7315169293) (lf 1135023664531472408) (lf 7315169293) (lf 7315169293)) (node (lf 9003002017000365523092) (lf 122609103093768) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577650871) (lf 7453223273088327909388) (lf 16577650871) (lf 16577650871))) (node (node (lf 1243008891726479364) (lf 16643981347) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 855784546461073558) (lf 8855301938875533361192) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1843423) (lf 1004400584444756004) (lf 1843423) (lf 1843423)) (node (lf 1126035162746568894) (lf 7748371182666264117268) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 121508719730837) (lf 8264898028930557345808) (lf 121508719730837) (lf 121508719730837)) (node (lf 12953567420) (lf 9150566945342316298294) (lf 12953567420) (lf 12953567420)) (node (lf 16040911047) (lf 1062954527366152242) (lf 16040911047) (lf 16040911047)) (node (lf 3506491) (lf 765703199876530214) (lf 3506491) (lf 3506491))) (node (node (lf 127005338443943) (lf 7895909108658213191704) (lf 127005338443943) (lf 127005338443943)) (node (lf 44535523139655) (lf 136355548954736) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040911023) (lf 1004418179583852624) (lf 16040911023) (lf 16040911023)) (node (lf 3309941) (lf 8560172059089269456956) (lf 3309941) (lf 3309941))))) (node (node (node (node (lf 1204363) (lf 756694357259911184) (lf 7748542345840383574084) (lf 1204363)) (node (lf 3825541157) (lf 9297942723055982067736) (lf 3825541157) (lf 3825541157)) (node (lf 62128917192781) (lf 1135039055815114828) (lf 62128917192781) (lf 62128917192781)) (node (lf 7852679219) (lf 1099008064269221996) (lf 7852679219) (lf 7852679219))) (node (node (lf 85771571798154) (lf 981891932828155950) (lf 85771571798154) (lf 85771571798154)) (node (lf 532497) (lf 95667980976156) (lf 532497) (lf 532497)) (node (lf 51133398278219) (lf 1004406080392364044) (lf 51133398278219) (lf 51133398278219)) (node (lf 16980599027) (lf 7231925394598193938444) (lf 16980599027) (lf 16980599027))) (node (node (lf 12282159251) (lf 136353670520952) (lf 12282159251) (lf 12282159251)) (node (lf 94905178124558541550600218) (lf 7084369475098456277038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892581) (lf 860280998456541222) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 765702100364902436) (lf 3211529) (lf 3211529))) (node (node (lf 1564823) (lf 7084387473004291375120) (lf 1564823) (lf 1564823)) (node (lf 116561454579844) (lf 123158187999296) (lf 116561454579844) (lf 116561454579844)) (node (lf 1080992019110461608) (lf 134155384815672) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3244363) (lf 7674692304856976687146) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4630814725) (lf 1008913528579162128) (lf 4630814725) (lf 4630814725)) (node (lf 1400875) (lf 8265006119719660945432) (lf 1400875) (lf 1400875)) (node (lf 50033618214931) (lf 8855446079352376918102) (lf 50033618214931) (lf 50033618214931)) (node (lf 1675407238955417700) (lf 1062939679260966920) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 44531361882121) (lf 963877535123947578) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619585683) (lf 123155772080156) (lf 102816619585683) (lf 102816619585683)) (node (lf 53332555816989) (lf 1004392886789505044) (lf 53332555816989) (lf 53332555816989)) (node (lf 68727329235005) (lf 7748479264659274694668) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10738671764) (lf 1135043458626453624) (lf 10738671764) (lf 10738671764)) (node (lf 8389107771) (lf 119858445107246) (lf 8389107771) (lf 8389107771)) (node (lf 7852597349) (lf 860285396771553322) (lf 7852597349) (lf 7852597349)) (node (lf 3522845) (lf 936838887815708708) (lf 3522845) (lf 3522845))) (node (node (lf 10805813393) (lf 117657408552976) (lf 10805813393) (lf 10805813393)) (node (lf 99740291233316286277107722) (lf 9298167925027583557696) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 15772246187) (lf 1004413780731969604) (lf 15772246187) (lf 15772246187)) (node (lf 3391835) (lf 8707709977384637136946) (lf 3391835) (lf 3391835)))) (node (node (node (lf 13356032135) (lf 927848735823216664) (lf 13356032135) (lf 13356032135)) (node (lf 2885984269) (lf 1080947480969445400) (lf 2885984269) (lf 2885984269)) (node (lf 121510330785941) (lf 105014366601224) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549845) (lf 1062977062656868360) (lf 16980549845) (lf 16980549845))) (node (node (lf 10134659219) (lf 1116998271643877440) (lf 10134659219) (lf 10134659219)) (node (lf 134153036513428) (lf 8855256902879259574312) (lf 134153036513428) (lf 134153036513428)) (node (lf 139103322218653) (lf 945860935041040404) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548160517701820) (lf 8707773006888699510796) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 51129237020685) (lf 7084252365015470014480) (lf 51129237020685) (lf 51129237020685)) (node (lf 1135012671898730652) (lf 9298239972726016966702) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16443547845) (lf 1099000916034355242) (lf 16443547845) (lf 16443547845)) (node (lf 3162419) (lf 7453376408669798318116) (lf 3162419) (lf 3162419))) (node (node (lf 1466531) (lf 8855446040869469945872) (lf 1466531) (lf 1466531)) (node (lf 51132727140421) (lf 16107864176) (lf 51132727140421) (lf 51132727140421)) (node (lf 1957999) (lf 1062958376529264710) (lf 1957999) (lf 1957999)) (node (lf 3178857) (lf 1044942872669356088) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11476787339) (lf 116561320050716) (lf 11476787339) (lf 11476787339)) (node (lf 96218744414351) (lf 9150566928849641881624) (lf 96218744414351) (lf 96218744414351)) (node (lf 7986667603) (lf 127556167467016) (lf 7986667603) (lf 7986667603)) (node (lf 70926621122665) (lf 8707601870102859120652) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10537312403) (lf 113262784528460) (lf 10537312403) (lf 10537312403)) (node (lf 9076653868811560468630) (lf 123156577386536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1843297) (lf 882810541331480612) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 765693304271880212) (lf 8658067521) (lf 8658067521))) (node (node (lf 8117414157133615939732) (lf 6715398548333900709904) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1597507) (lf 864793388137316410) (lf 1597507) (lf 1597507)) (node (lf 1908841) (lf 105015977410616) (lf 1908841) (lf 1908841)) (node (lf 3408193) (lf 1062940778772758566) (lf 3408193) (lf 3408193))) (node (node (lf 100617059360903) (lf 9297861658262689251352) (lf 100617059360903) (lf 100617059360903)) (node (lf 100949364644900102929465358) (lf 1080977167783411788) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 62129722695761) (lf 1004423677276291154) (lf 62129722695761) (lf 62129722695761)) (node (lf 3187075) (lf 7748524327043827548220) (lf 3187075) (lf 3187075)))))))
set_option maxRecDepth 524288 in
private def p26327 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe2c1d8449189f61242247c4fb091d123627d848c85ef0db417b42fb86da0bea829c36b20a50b160ef82c484a7077412943af87160eba1d5c38b07550eb61c583ac878b0e341e243c7871a0f1a22bc38f08ad122627d8488891713ec245437786d20dda284c4f70a1112de27c84b6896713e425944b589f212d27f2c38d1fc9141e27b85068a1713dc28543b387160eca894c55d217d11461c78450a1db077487650d38382434a842c4fb210942361b6908ca24f011482e51258092417a891c5ef0c2d44863f8863c8513080c104857905111d0e3a181888ffb00f41cc47698ffa1da23fbc7f70c79447e2f78612a23b0714067511b8c7a0e643fbc7910fed44660e3837aa22f1ccc3fb51158ab60e8a83ac5cf0ba214e20aac15520e90ece02f857d0765444e0ef86a50d3e0b1256ec0b7016a00a21ccc3810731289626d8508861b0a6c14e89b2860f0c1c1868a0506062b72186c30d1449444635184d90db90c1e51c8b65060e2bb222ac38f08a9443e1b780b120ed443628f80a2a21707642ba90c5001e0822884c5510b41441e0d887d502c21cfe3c3873ea20b071409a4adb8d4a0cb2511c5750b4128062f585e90a710c3e1878a2314060c145004a2386220c2c56d430f86260c241878a22a20715d42ce4ae1870200f407a90d9073111563198454945b2b8451650f9871e0e2423a4aafa1f22ae419b8aae88ab03b422a4a4394860cdc51b510191c20ce44644b6f871a16fc29c432f86d60cba0e4c1c90a112b865b7830d06062b825b7caf9060e2dba516ca2d141a0c0452150ff8e6206f40ca817ea1fb039422b445189f213ec22850fb8af615e437b42b183ae0ac287cc33d06862e1287bc6a5065d43d61c78454944b28941808a38a1e715a4029858700d243c63f287258f921c92877c1db0aea08121bcc369038e0d641bc433186d60cc2876c5bf010a0942145c36f051541461b490509d373a6c745825b1d893a6e13782571d35411e1369046a1d715042c350e98bee17cc29c449b88fa126a872c497092a2fca76ec133025e398a768cedd21ca3b441ea8ee6a1cb3b7487283d31da5439e2a08398a1cb0f6476ecedf1dba0fac7654e458182030c7144c1f9c8a04bc77f4c139826307c25e8c189cbf390c10c8e5ea1c70dac3128629066540a61ed83d72051438601c8396a1bf062c86ec195026d1e463e48790a1b7062c0ca813c8e671f2439950d98f261cd63bd8734a1af15442ba86a0a1ab073c1bd50d386b60dea868c6ff06e9433e0e5837a872f151c1cb50cd8d421bda3afc38b09fa13ec1d941eb839a07aa286c12f01e903463ff875e819703440c780ca827f13dc0e7850c827704ec0c6813ea19703b422c42eb86ca0baa864c033072e019603290c78e3e1e2a862c5570145430e0198396a183155c85fc043014542f603e83c2a17705340a483c2a17313ec0908029028e069a812c7cd0e73201c39c46a18d421a7c29c501d839607ae05880ce814707640f5409f813e0044051420783b6081a76cc07d07893b3676c90251d9a407276cced907ae0f547714ed9a05e0fbc76c437d86d20df285bc14309513b361ee83d51d99102e27e80b9081542d603e83c6a1671a9c22584b2a1631e0c3e8c7d30fa142be02080df005142b608d81c7027942ae34e8145063942a627b84dd0a11429e27c836b0d5e1bda1d0c049074142960e7837c830b02c40e580c88307060c0c58184a147035407b41e38a86078a850c56d00aa0ea284fc1c502794276033909b8e9a1c7e400871ea13317bc30a5097887611ba84ac6a50ded424e0bc80a0a12307440f14731837a04e238ac78f0e2a1cc407b508f8132059c0b681a68fd31fec3f4508d8cee049c17d479d8f3a1ffc3c4508b804600441d050898c121bda843c0d701ed421633b81270919420e07b90818e9e41fe3f587308d131a2437b507d808a0e8283dc18f031a0a2c37682fca0f316d429c802304a141de2f7828aa0eb1a8c2594e2da0ea09ac1348e2ca0eb38941388e3ea0e701ec04c47a589ee1432070c38d0b7e02141e240df81c2037c0d347558f4a1d52838c3890ab60e82205c5f9081541be1b78288a0db13f42fc840ea0d7046c09a506589fa102a3ccc7c90f311e563ff879c8e1b1c343ca4007800e001483247a58ffe1f7a39dc73b0fde1e9282fc38920bd41a608e81a68f6f1c543db47e18ad20e9a388c7110fc1419e2c385170c71419618d861f05651d8e38a87628f2f1c443cb50638712158c1d050618d02161a3abc8010ead417e2af846d074541761c4855507410a161b782848f470e241d047198e321e8a82dc7ff0ea917762b585868243048409280288bb3177429085d88247048c08f8028a0b3046408b802886f70da41bd50578d46053425950558c2a154430b5053869a41460e0837aa09f1dcc4078802a09b09ac13482551d35412e0ed827f049541267ba82711d01411e13882591f45411630286031fd529865308c1b092a303a7f2c149029a0f1a7eed0451fca0fbc7ee504587ba0f5c7f050438a7e1a0c31c504183b60074296820aa07f076c29582c104152f5681f8bd51796108c4dc503f979a2fc421089c297ab107c20a8bd4a07b015c02d81a6a07701141d1439587020e5281cd039207600b40188e60a07740e471780371c4540e601780350076389281bc1bb06e9) (q (ReplayFast.packedGroup 6 0x16d42e9516d815645b23e8c11d026d061e3e8877b09de061c25451cf806208942a6909b80d2426c84851cd8ca21a3a8e5c0ad015e00a218ec1410d320c728e4c6fd097a13ba8aec349048245728e3cf4f044239728e2c4cb228f0d048a34f41897a3052729ce53045e08847a04e539ca6088c71b50af80f6077485751c38a42166a8e0ce55025e3c428dfc30b0226199c17651bd84e209ac73e51bb84e209ac73751b99d6609a47a151b79ee609a477450e5a1ca3fac3429034a1cb1a043438fec985b125c6164be5949a43945f251858d2e46120a8d0ed03ba12dc040815104a214c401451b5824e12424ffc4bd13fd46ce34b908ea36346bc5f48499149546be249849514a14086768880720420fbc81940eb89322982074c0eb01d2069a8d6c699228146ae086817aa353072c1be51a786b2433a8d2c00f003202824e8d1a513c2104c4e851a58842105c61451a386d6052c0d344d389a6142a615c14b06612a2e54584bd14fd108e2118c4d13ca106c6154423a346108c20e8c28a347278420c89d0a34317e405c840ca33f01ec8cec5b5049d466e127807f00f6033260ed19b183a104c615519b883e2f3a8ccc05103e1463e2fc918ea32f16f412851958d2e1b1a8c9d18702c12b4e8c98ad3099a306a8c9c4cb098e2b2a406c127091d1db6175876d1019423e37e908ea3232b74145518f81720a2a8c6c14b02fd102e20590ed2149462e3a087aea3131cfc0b151878e7a1dda8a3c1410d32451c0b151858286129a8c1c7110e911c6638c83bea14b02e485251818e221e2a8bfc045222945ae1b5916aa2fb065c067517b8f7e1f328a9d153073145e604b90b8863f050418f5177828e0524014431f86820c7a8bac7bf0f5145ce0828138a2e319c437b516f876a45b62f383fea2d71aa4197862d8c5a1bda8b4c7110e991c6638c8744a2cf06f409e51658d46134436f516382820ce40b1516189961bf4277515f8dce0cc28aec141063f1a6418f515b8b6a0932749c2691d2541a627d9068a2b3040407d8028a2af1eb43ed5155850a0a2c2f98250a2a71d4c3c951518d3a0ed4254514f8d5e12da8a6c4b7096a1114275514b838a03228a4c11b05f544d6020809a85871aa40a782c306651bee2e286fb099a050c34b83b50d8e44d425451478d8e1cfe39f880aa28b0afc17b5143831e067409b51418dfa131c2e5908fa11e13ba89fc575040d44f62ad839ca277070c26f850aa273053425a51378afa0ec289ac77b101144ce0de810502f944c6058906ea25f02c485b50b1a16213ba896c14102c5439e03e80a0a1c3058c81284eea1af1cf40b150d1839a1422864c1cd0f49430e0e18508a16f17bc83750a58bf241ba851c7b70f1d423e36387f50f9941ee1b490a4a0f307041be50678aa2167281bc1c706f940a60c487da945b152c88d4a258d2e1f8240cd073013202d414247d58bde0a1a3bcc7790fa91b263fa86c8902f010484748158a7e419a144c1db0511204e1c090c89023077483c480f89ee2892186c2990619201e1ee9028900b0fbc87048018066439a3ffc30f14591fee0ed90d686c30d84868439787020e5a3f7c38121851f8627890b68fa7064483d47c987061f820f1c1d103c5141601e90a289df13bc28243a987060ea2176c36505d907c60e981f083df074c0f743bd870a0ef2177c36505dd0ace0eb82b28f8b0d8481b437586c20dd23c3c03d07290e4e1c0839287370e041cd4441870e11021d3c383074d129627884a4895313c425443ff89ea0ffa3a0c7870e811e163c387848ef31e1c3bc476d8f0e1db20c4c7d303111cf63e9873c8f5b1f4c3d6477b8fa61f12006c77b00191d763bd875c8ea71dec3a947298ef61ca2393c77b0e4d1c5e3e487168fdb1fbc3f647ab8fde1eaa06ec80701b91fd640388048f7f201c3df4775900e1dd23ebc80f0fad1c6e407871a8f7b203c3de47a7901e1e9a3b9c80f0ee51d9e40787668fd71fac3fa476f8fd61dba3cfc7fb0f3d1d6e3fd875a8f7720043dd47b190021ec23a3c7ff0e8d1c2e3ff870a8f671ffc3d946e3902a1b8a406c8190dc51f7640886e28fb7205c37147d990261b8a3ebc80d0dc514763ed851c8e931f6428e47478fae14723a2c7dd0a3906263a381888e831d240c4472b8e8a062238dc7410311037639580dc801b1c6c00647178e2e0032389c71300191c3e387800c8e171c2c006512b809211a41d1431d86c60c7218fc363063d12ae27884aa894f13c425343fd89ea0ff2200c4f508010eee1c283ba877f0e141df4443870e110a88ac3892229055627c8154a21708cc8854adb86d62b6a0e4c4f7039140ee1c4903a96df07745b750f786d643da87ec38f21f942ee1c690baa17b0e3485e50cb8c66432a85ac38d216942a60e190a8a1570d8c8554ed9871a3b62850c38321410e861c483a0a0fb0e2483e50b389f242ca83bc36f20ed415e26c9056850f0dbc143440f89fa103a125c1dd0495093e0ee824e849b077412644b189f212c21cfc389073d0e8e1c483a2873b0e241ce43c9871a0f221e1c38d07850f061c683c0881313f4204440d89fa103217cc36d05f10bf61b682fc85ff0db417f433386d60cca196c36b06590cae1b5832a8413076c104420583b60812105c1db041509460ee8250a09701fc8254459871e1162229c38f08a5080e0ed82028763) (ReplayFast.packedGroup 6 0x374c1ea839f07350aae69a8a5904c2353207bc2ab19fe345c07b8b891a0d03de019856900a60f541cd87890f261e2c386872701ed2e26019856900a60e0c0eb8a5919e2169c5c487e50e8a161c30d86211a16115c1cd87890f261c3439383a9092e01a222bc36d06de0fac1f78d0f19161174256807d08ae0f1c00d852904152e260198b84855715a402980310556078a5b9c031073d27de2b489f694b30dac1b785bf010a094a4fbc74d11ef1c4424dc6010b09123e1b5836f1b9e346c70f803f04c235741cf87ef07de0f5465c8df300fa47ba1cfcd9d0f250aae3a587510e9a1c3439280f78e220ea403484970b0d022613180890a76158c2aa855f0ab60dbc1b6851f040a082c1b585210032148c00d82c5009e003c1cf836b06de094c1068d3501ee32146418c7318fe317c6328c670b4e0e0c2b4868103a2187c8c1858681ef34d4378819f091e0dac1b78253041a126c07b82ab0d02346c12a8d5c8557344c70a82611aad03de378868b06d60db45f488f717122dcc23e80f71a2638046b9803108c633940978d3681ef0e0c1b5836f04a615a42c387df01ee35ec70f8d5d05561cbe2d3874681ef15a42c387e30fd61cbc07b8cf48e5f15a42c387e70ea6325a24dcddb1a0635a46f180310c3e1a0431e91e303c502261318d35033e1bc404489f7091e349452c83a120fa31cc62d8c590e5e126a52cc6f11a6a067c247836d06de0e8c0078013041631cc29590f518f211f460040eb9ade30340758a589a4b098c1b6836f1a4940ee6b78a5919bf126460649f78112098c66f89f69b3b1d4c0f14cdf9a6a0dac1b6836f07421e8c1ce800f002600ac0258203041608342958575058a337c6ed8cd71a0635a438bc12f0e2d337e0c8819f026e11f45238495025e2f2c66f845b0a1135be23d8a610926125c52e4ac9893e2b226a7c3f7138d27de131836d06de27dc692c5750416332e00787a293ef332c0cf8191026e01244fb83a29997022437882631a6a067c2478a59025e04cc37886911996303c8928d248113098c1ce80890f4534ee24c8c3a81ef14fc07b4c978062078a63dc495188927de0cf819123bd275e24b849913ad27664ec8959092a27823ddc53f0d0243ca397c13118d1126e63f8191033e04dc01a80870de2126c0af8c7b08ce116c642868b18f21a0423e8a7a893731fc0c8819f026e0664378849b18f2116c230817d190a1a2c64b449b8322066423e80d713ee03cc0be872f08ce1eec64286810935062627a80ab031134de06a8ca980d21c8c83f80f4992f1a044fe4947928e0c144a54c93849634fa643c12f00d11c5e06a9080811334d41b5836d06de003c00880130056012402580450406082c10685290a56159c2ba8253058a1c5c0448d4d04be340a286c7510e661432044c36b06de094c0448cbd04be3312044c36b06de094c0448c5f04be319207bc61f16c502261c1836b06da0b141b7825300a602241e38c8707b601cc07b81d100a60e0c1b5836d058a324c386870b0752035c06a847b08b235ba07bc19f03221bc46898d0f08ce1a2c68d813701ed02260cf81910de234dc09b868b192e022468980f71a35325e378868b1ae635ec07bc12f0d022942044c1d101aa02240f190910a9a386a044c74b0ea21c2c399808901ed1c5e1b5836f04a632cc6528c5919161c5c02983c503c60fd43a5870d0f91324e38e808f00cd321e6a7825f1a0d1c5e6598c87194a325c6548c591916324c1c181d701aa014c03a81e30e2e1d4269bc6eb0332118423384b29a6b0db41b78d298afa017c1054d259a4a1a1c3428e1a9a4b36543408d9c9a4314a400c820a9a3f16cc85a4ced845e4242660c2232121318620180e0970b1e441cc4b6d826203d25b1c6810c792c7e2af8b6294870db41b78369163e0c2c508426384c633b4521826319da15148fa91e0946f011451b4b6388ce40ea076c36b06da03b431982c49487095468f4a378aa21e8a50ecbc106162db213cc42b019d098e13185451a3e09e469b8cc105a6095c6944279943a318469283731a520b1c16982d51a42330469d802f04f1287613185451a3e34941b5836d0de20da469a8a1d19820b6416682d31a761a346908d290d062abc18d8b6302062e141818a42943b349469b8a1d05aa0dcc6944a1d81e234d413185451a3e34940cf836b03221bc41b78d3b0d1a1a0c6308135025a28741208a36a3db26d41488b36991f0dac1b78369191d34de07882630a8a347c692819f06d606441b7836918c204d40968c8f94620904508454586d60dbc8f642638a8a098c1698cc1191e34940cf81a303220da463080c9026a04b405e894a8a8b323c13182d3198200d416a8d3b058e348469291f10a8a34dc8fa82591a3d41760258d2b8ac60e8a13cd1f105aa34ec2a58d2b00964172131cd29191e09e41318d371a3e47d61b5836f22b547c630f80d523e20ac43b280d10e661fc407a83110c7947c6182830323e147ce88b80f4a3e303d488b863ca3df16fc12951ed80f6092a840c0f52102078a8f5c56900a60ea28f4c03b01ea420484851e78ad243aa8f2c62101b611028f1c7eb0e9d478669b8277191d477e084813886c70d8c34c87d6a3bb1d9c3be51db8b32184a316c6310c59476634c86c6a3af02340d68162a3ab0734216850a8cb7192432d90e8a3a7073421687a4a3a3))) (q (ReplayFast.packedGroup 6 0x43bc1068233055633fc2a68c6f006242443a887250032013c00784570266018c05d809c88af1534637803121221d44392804f194202f4099806285570db41b7857504160064027800f21de0834119854b055600cc1cc82250f2602ec3a9809d21220e7e05e8c8a8557152c1308c5e84eb16cc2a882538c1e175a112c0330732431c0334205827a043a071c36d06de43bc1198cf904aa19846a140078112098c00380e2840708c401987930f161c9c3888069061643aa003c45704a634d43308203041a08146dd8c6f044a1f7c3f280d10e4a35246c1848f005e334c16c8dcf059a0b4c6b280071b41089669a8dbb0ad2360c10682530b0e1614341860104490816101820d0cc234d41b5836d06de28c41cf803304ea1bc46c38d43040a15a402980670176027404f8019003e01f41058d8b0a3e14a429582c51ac20aac6cc85db06ba095c6bf46f19a6a28c4101839f04ea00cc1c0820d0cc20dac1b6836f091e35340ea86f100d201b402780bb017a082c652852b0ace0274510801f00fa378c1628dd30d0635a42d690eb0c3e460a378c12d19ae0b4c395448f8de2014c4fb8067025a123c34682d9198a0b5412b8cce891f04ac1b78369053e0a445218b3684eb079410142059b0e326c029827484070db41b78203001e08121cfc66118ca0e7c16a825718d90e7e1b6836f190a123c1cf800f03ca080a1cfca59073e081410690eb170a1f9252cc66118ca0e7c015803d18b6081410690eb0fbe034416682d318ce001c636420586da0dbc886820494631c9c3f38b61006600f41cf8c5b18d20b64247822d21d5288616a872b84ae369a22bc2531b8e31641b6836f08ae147c0f3820488af288470a86611aae34d46ed8c7f00a600cc1b6836f0e5608346ca806700d228c405d80bd025a32cc672809d059a006403e8d730416115c6f64a218cc2355c63f80330aba1cac62c820d0aba36545188a211a6a376c63f80530dd60db41b7806700d202ec096809f013a339452c801902e60b6410586dd18e714a42ed4c5998fe00cc5b0c7270f260e6252ccc7f033e06440ba817919ca04d46d8812d06e6323a518c04314430964659472b86da0dbc101800f014519861b5836d06de0c061268d210495094e1298dc70a8e385418091f51aad0c061298dc70a96386c69a8ddb18fe00cc2898d9518fe067c1b5819106da0da416782d505b235cc6d88ce5026a0c6c09680d51462288415983010eca1c944fb42538a7a150429f82259b96373c8fa8d4905aa095c6d040e38112038c11285430a8233fa112cdc70a9e344a071c08904c6038c5b08253044a371a156c7690e5508966ca82ad044a31fa156cd95007e34d46ed86f121221d443928c7f00a601a4156812b19ca198434682d71b6247d412e8d568cc336541b68369047a1ffa129c26301122d8407186f104a619ec34686531906324c641836d06de19842b38a588f9314a42e94661807e42443a6825f8e2243aa129c26301122d84071866119720e0401f825321221d443c8880101c62d841298d3518e61a043e4425386da0dbc10682290406081400780190a3e14a41b5836f04a6319412e8c6d04be176c62c835d014132e604491f504aa3522330c26301122d84071836d06de198465c803f07321e4c3a99091041a08a4102851f0a52321432f85da997302246e7865f192608a46374c9384c634d40448dbb0ad2324c3a687110b0a17f42ec4c93a12200c4637466184c602245b080e3190619843f38753212200fc01d8dcf19a647d416b8d4904ba3682641c227045231a2330c263011234d46418dbb0ad21614131808916c2038c6e785590bfa19843698da10bae16d412e8d488cc31564330852f0ba5320e131808904c22d825c4c5290bad2d8667f8d1316c22dcc69a8d030ad22e2467c87930e4e317c029823123ce16144fb806702560c4414b8a4298f316cc76c4b8987322dce0198c5e96c3344c3f287910702200462f4a59847a08123e4c03f0f9242424fbc05300d1123e642868318d10ab601d812d044a426a13ac0bd00cd038e0718cff04d6372a071c0e3055a09d468b848f19051f263a6871123cd123e01f822916e60e6213ac2ad04d618dc37a86f10c2633e434686010d062fda07bc20d01ed098601f80f7a2a64242071cd3506d60db41b780f7091e0984071801b058a14ac31482051b9e378c6428d1b1c3e083401987c881c7098413a836d06de080c1068d3513ee038c47b8d0293ef345c47bc03f22a6078a071c36b06da0dbc105852b058a038c2b38203041a27dc65e803d073223dc3c549f7807e1f264fb81e284c334d41b6836f1aca35a467a8d77007e0984101820d03c608344fb42618f9214a41b5836f0032094c1308d3e8f930dac1b6836f041600641308c9284eb373c67f8dcb1aca09d41658da0891f344c70d8e151ae60b2c13a8db081ef03dc156445786d60dbc29485670556355c03d8252855b344c1358e1481ef03dc156826b19050e7e69a856918e50abe3a8879107350ab662f80f783ae34d41b5836d06de03dc10682290406081467f8d031a36345c02780190a5214ac2b383810066094c67885a70556341c1e283f50f921c343cb87890e921fbc31084571a150aae2d3838103ae0dac1b683d500ea0e6c3c487470e160abc1568b6081ef34d424780f71b76340c6ef803f0556) (q (ReplayFast.packedGroup 6 0x31b62a68c831c06187427b84f90f1e1fac31f82730d6631b46d94c6f9906380c30e89fb1bde27cc27b84f9008e44546e483d70072152c1cd878f0fd618fc359810309cd30c627b84f918621bbc345849318652a2e5358a87821227ca53ec4f70326066c27c84e518ca05ea537c9f314d629bc53e8e03150304246414a7d897210ec23789fb14ee37ba537c9fb1bde0f6c5e984631c06127c5374a778dd22dfa537c4f70dde13e43458c1109f2124c60a446388c6320a535c9f30342064c09c49fb93f6380c534c4fb09f213f41e183c1003e14bc22c4a3194621e4a533c2d30dbd296e23484e494ab1bbc3484a4589f213f404285bf079128d636a84e693f72f4c23e8a351bb927ce52a86b313e62f4c27b84f909c613a40ac89fb148a119c235845d1b92339c701803d0f0e035c64c49fb89f227cc27b8a550d66138c5e98a5b18ce37bc4fd8659145313dc27c8a63076a28a2531c4f709fa29a24fdcbd309ee1bbc27e89fa94b729542e58e1894af012c8314a5589ee13f452d8e1914aa37ec52b8a5d1b9210bc649843094af295c52d8bd30dd213dc5318a670db619446b74a6793e6298c5e986d51489295e52d89f314ae13dc27c84e309ca38643748a5d1b9229946f783dd196a05e458f86da94cb13e427e83c30782004429083a294bb323c1ea8dee94ab1bcc27b84110c2229545328a5d082a2a0a532c4130832297a52ac4f709fa299452a841f14cd296e27c84fd18ce37bc52d8a8114d60ed45314a5b98ce37bc4f986d117a613dc37784fd14b627ee34589fb076a29a6532849314d127ee27b84f914fa2f4c377868b13f5296e5e98a4589ee1bbc3458d6e947f13ec27c8c7e946b13ec27c84fd07560eb42948019079128be1f6839a945329f44fdc49314fd27e688b863e93e738345148a2f0dd21b741ae89fb09f227cc4fc84c914b527ce25f84bb13e527ee27b84f913f629f42618a5c945f383427b8a2f146a2a1c2608a5c946b12f425d8a62945f383427b84f914fa2a042638a5a9453383427b84f9145228bc4ffc9ff146a29f42658a80946b12fc2628a86945f13dc27c865f14de29c425f89f49453365c70686e90342064c0cd86ef09f228bc6d9837b030205fc08682d119060bec1978e0314521b7c68f8def093e29ba514c4f9145228f451a833b150128be0d086ef09f20d74165835705f628a45138a3d060a29fc32c8a6e945313dc27c8a2f147e28a41828a710cb22a12517c4bd148a28bc53b83050cb22a2a61dc35d0db9308e6478dee981b13ec27c84f7187613f46118c0d217a31ba659c6e9225605dc892855b0db5326686c80f297a72f4c27d8bc697c732943094bd397c62f4a649cca519312f4e27e84fb17a52f8e6498def09f613e41da8be2994b06940c9855b20fa032264cc6f30c25324e27c84fd07820f0c647852100221e8c6e44c8f89f213f485e8c67196a0fbc70c4c6f876a37ba2eeccb5191e324c64c8c6f196a15042ee87e50f2232941cc4c6f996a0b646374ca5807e0b646464c99992632d42a08cbb0d02328488d803f19323232650c4fb09f2186c30e8caf1937039422c4c998a820b3464e8c99045a187c2ee863d0fc71fac3f14c93996a322401e854107321e2c3888c8f0bba08b464e4c8f8d0e3272645c6d109c5320e27d84f91905189e3138450990b05ec2724c8381ca114a63fc38f219531be1118c8c98db05dc2734c69994e0ecc6484c6789f213f42d983c098cb13dc27c86d709c517762a084fb09fa479c65383b30bba324262fc05f226d316e1a990f693ff27e44ff89fa93b346042c2449b845e126a4ebc9d713b1316629f8b628edb01540f745e583de07c42f286670ed9081603983db04092e4e2b983ae971f110400483a896ff10ec25c8b7e970b1b5c5b94b7f8962127c1ed8c0296e716d42ed4b658b6a175a558c5b30789296631c85c50b01290e2b48053074d1436286909094631cd407a4a218cba1b6a041c083010a0cc23b2c67723691cce00f80a08e57428c1cd46f18eae1d32375c4ad21f9198606d8621088518a65c78b93097e2ac21cfcb850ec90abe3468683155d0aae00f8013013909d636b85da84c71a0c31e4205893e0efa07bc06721e21612076c291053e2cd2071c5690b09022630b80cd0c0a03044e74063855e4242003c26306da0dbc044800721de08cc071806301da0aac07b803f16e503de1b6836f21de08cc07b8d1b05ae33ec1b9839f06da0dbc87782330aea082c00782d719f60b4467a801906d60da404e820516fe0c6c3308cf0840b06441b6836f21de068c0678553046615d4105801b001e067c13a862908d60812314c36d06de41040ed86eb0332343c1f583d31a2e341c68f85b30966189c29c427582ea343c1f583d31a2e09d4683439f86e6317c0d1819106d203241cf89a481ef153c1b6836f01ee43ba247c1730141115e5b2830b17450aae1b6836f21de08cc15540ed80c6038c1b6836f21de08cc07682ab99fe09543308d4881db0db41b790ef0aea082c00d804f041a34d4155854f007e03b462d8cd721221d44392813313ed03b601f854f21221d443998725026203d406a80d701da01a463340ed86d60db407682c50c523822155c36d06de43bc10682331a6a340c62f8cbd006604b44fb872320fe03d406a80d719ea03b4685406381c60db41b785750416) (ReplayFast.packedGroup 6 0x1a0460341d183a2075c68882cd1ae11c5627d84fd0ad615a421ecd3307663762038c00300e21e8489289f30e2a10f46e24901809e13ec27e83ac900b1e541c28805077910f61eb8039000615043138dff00e60e1427d84f909fa30046018bf912020e6c21e843f076e1e24402c70b0e8e013c1d288048f6f032421a471593e61ba44fc854116fe0f6c31380870e2a1edc70249f98c4e1ba45bf8dc293e7021c6f58dbf07da27ec6f887b789ee064c0cd84f91806301425e84bf18122b1c36981808f43336c671862714ee3382038c0710f41078e11381e28f431e841368cd08f430b541348cbe8cc3127c330471587e200e41cd87890f2a27e2038c00308da119438a87b700e207543d08dff1bd637141c385ad0a8200e41eb839b0f121e4c3d982d11ae2036c3108441001a1d1c23e804f100b159c3af8dd88f43000c23684650e2a1edc03881d50f4237a46df854100720fb41cd87890f261ecc402851913e60b446b649f388ca37a41c384fb09fa036c220800d08fa013c1d68dd4900b1ecc1c3807103aa0b446b680db0c421104006874708fa013c2b3875f1ba91e862d688051b86127c3d048058b5a0f6c2a0803907361e243ca820505b2095468647b79a9635446a98d550a8200e424f8c7f0f121ecc33082d11a811c56232846d0e2a27cc4028dc31b7e371424f85a50f4308143d087b70cc20b446b34805900a09dc518c2d91a2120161c088050f121e544fc89fb84ee0b6468449f98b4a081413b82d91a1927ce0018df11c1e38146e683d7093e150401c839b0f121ecc33082d11af11c56232846d00061c5416c8d011a2234346848541007228bc3ffc49f0f121ecc33082d119ed1c56001846d08ca00dc2a182730e2a368c6d78dad1b56127c51787890f6619841688d628e2b156407cc6d316e503ce38a8394801713e427e90bc800703cc005800301f2383423589f28f6b13dc27c879f8da213a207cc79f1b921ed407c87930ea627ec4fc8d15007e1ffa4fdc9f300051ffe3cf8dc90a9e03cc0058003025606840c986ef05ae0b4432c90911b2e0dec17d820d0ffd27e616c800a81f31e7c6e4800b072a1e1c07c47b58f3e37241e98c228f3f03cc005800308da27ca282c4991859114e58f84f70326066c27c91251909114636a84e281f300fc67382d91a2903ce00184f709f62f6424a8bdc801713dc27d84f91c3a03cc0058dc9191e152c52e8def1c320f4c1eb8e0d196a03e427284e302b205d43598ce7007a114c701838f219611446ba861b0a09114e30e89f9210d03e60018c8101f2002c6e48c81006603cc6478def07ae32d41e98e0d1c3a152c00184f709f2117c0ba8e0309d2187435983990f1e1fac31c849709323032005c0f309f213f43da8cb5217a37bc0058e1907b238343cf8c30801713f407984f90f6a32d485e8def22fe320400584531c191ed600187b51bde0f741ed8e191c1a324c4f9cce7025e32023daca6518ce38641f88e0d0f3f114c640479d88622f8c21747138f6e1c4a005c003001604bc24f8ce708c6380a229c00308d203e21cbc4fb09f2116c2298451003614ac3af40f9825e339a079c0f9000613dc27d80f281f3000c09584f709f61bbc3458a6081e7125c66f400b800613dc27d86ef09f21a2c0058c7b1879002e27b84fb09f2125c69d400393f637bc07c85a514d637241ea80f31c1a27cc701849f00061e7c70e861d0886002c00283bf0f3a0e5a3cfc9f31c0603cc70689fb1bde127c5358dc901f2000c3308d7514620b44673400387aa16943da87b70f3e1e3c1df8003072d28c65358dc913e6380c4fd8def01f20f5401e80d7146127ce07c89fb1bde29ac6e483d509f613e41c790cb1aea27cc673803d01aa28c6518839693e72a044f940f393e606840c98137150e03e44fd8def14d637241ea85c317a61ba427b84f909c613940ac8bdb196a05d40bc8ce70db600f431383971806380c3c9843f0e6a03ca5edc27101f129ae27b84f9188e2f6c27184e5196629aa618c6e909ee13e427184e502f21b6a5edcc471862380c5ed8e1d01f2170c4fd8def0dd213e470686d9093e1aec61a4c479862380c5ed8e1d01f2170c4fd8def17a61ba427b86ef09f21a2c53584691c1a1b6424f86bb1896124c6234c3193e606840c98463026d2f6e4f981a10326449409b40f993e606840c98137150e03e2564c51f18e529be2ad907c81f313ec27c80f91c06320c22984510c4e339c00980d30a4638741d18dc90a962b82282c4f709f245fc27184e51b921acc0ac854b0c7e445c28240f994de32d470c84f709f22b2470e861d17b638348bf84e309ca3724359815902ea152c673803d13f203e25edcac913f637bc5e9849f18612b2670c89fb1bde13e45648e0d093e2f6a564c4f709f2322a537ce1913f637bc27c8a6f18de38341ed8ac90c4e380c24f8c0295932b246e4803913f637bc6378e0d07b613ec27c8cb91c060e3c86584651aea339c06a815f18da03ca65cc9f318de2b24084843b08e12b264f981a103262b242368136959331bc2ac89fb1bde38341ed808709f6064c0cd84f9074644940098ce702fa114c0af8ac91c0531be5458a6a98db41fc3c7839495171b4427b84f908d6138a537ce191c3a29bc7068a6b1516324c6e489fb1bde31bc68a854d006e31b463f4c938ab644aa63fc3d70735)))) (q (q (ReplayFast.packedGroup 6 0x356c37484f70326066c27c82d91c421b6416982cd066236dc0c08d7906361afc31444a189f613f42b58569094118fe1c387470c4218746bc82d11c410126134804888a7187431f4071885e3702024c04900e2114c01c86d519261a6a36ac039005609c43c68d1888a701240388397000609c422986d51c0a346430e80470e521e366e684691a551ca6340853f22351c661698db68dab114c31b804900e20e5c27b84f90daa09b467e81770dae13a236ac6e903361bbc02382d30aba028c166832f0c6a1b5413682591a8d1b5637981a50b6a093440881f705151a6e68082d304da368a33fc42f1bcd114e024807104da199422982d919f9199668e85e585a636e22f1c56b00a208740f745cd85a61b6a276c4fb09fa014c02884a19bc20ecc69c445382ee13dc27c846b146911462a185410a7e340416c8dd0883b382c3418d90880316d4128439788be320a101c5ad0e8d024e2b58569011333bc1d98d0480e3012466d8071012633741fb8cdd010e000c37981a5032613f404440938406335401c80030a820f5c1cd878d0fd21e4c3948073010e13dc27c84fd072e13942718a7d02b21acc67480930b4a20142e643978406335400183d709f60e5c3408ceb08ba338423e8bc6872f335401c80030a820e6c3c587110fee43ac10dc29d0b01080e10d820284ef13dc27c846708a2114a10dc6f309ee13f43ce420399ba0f441fb84fb09fa2fec23e8ce108b62fe2038ccd900e233541018ce90ab613ec27e8ccb0759080e13b8a57197d01c60018cd919b60f5c01c8541009213f427d83b319861fdc1cd878b0e2201c4359820319d21b4410c906119d5080e3c687e907ae15042d281158c021732038c049010e13dc0c9819b09f201c40bd84e880e3336c1eb8039000615041cd878b0e221e4c39487890f2a1e4466c804900e213f427d83b31986074c03983850fee315427b84ed09f204543a283bd0d36080c27485870b0a056438085e1012610743c587110f12416c2c386650fb61eb420080a9015607ba101c21b1999045666c85a50b5a331c67484fb09fa2e1428f83aa80e3336403984b9010e000c27b8193033613e427e84a102b205ec19a839719aa150401c83d700e213841cd8c1117fa305c3c487930f2a1ca41df80930b4a16ac20d81b9211d01c666c81930336021c250817b072e33540018c5d07ae00e42a084fd09f633641d98cc303a601cc1c287f718aa13b410e805100e20e6c67587890f16189c82d87950e161c4467081f1077e045406d85870b0a080c2d587010bc90e5e27e84fb0766330c0e98073070a000c3fb84f709f20e5c67085e309c6319436a8ce919d614f42d283dd0c3a1c622f1c003034213dc27d81930dde13e42338ceb0d1604dc2f144a18006068427b84fb03261bbc27c84a119aa04dc272846719d61a2c2f1c681188a30f424a8a7e8943000c03984f709f2150401c83d707361e243ca83bf0b4a33a4250879f19d5128600186ef09f218dc340868b17d901c629f8051043a00b4039839b0f121e4c3c5905b0f2a1c9c38881f103de0efc1dd80670b0e161433380ab0bc616ac05f867f22ae1002024c0870326066c038804919c6336c0be84a08fef13ec27e856b0ad2330c1d98cd889430f6c675800309ee1bbc34586810a02081656584bf183501260388049094208141ed86ef0d16140e60384f709f614045308c1b020a12fc565450189f23052102c04900e2081425083db08c6000c34084f709f2382c24f8c1109f613e42498c0a89471a044f944a1800637d425186810941128e377868a894313dc27d84f917da2fcc5f48be1235e12fc0828ac2890713ec27e856b0ad234bc1d98dd487ff462c1ff43f98a3214545c743b789f613f42b5856905ff34b41d98dbc840b012403880030dde1a2c1028dbf1ba21a041fc8d2d076e34b40d084fb0dde13e4619893108de432c6b382ff16ee0ba46c243b78ad6074c340853f070a127c6e18c830f420edc30d848287f337443408c5709f613f41d983f91b79120e3a3912087f313dc27d84ed09f213f45eb8bf317da2fa41fd83f90a06140425184a1090a120c81442058dde01c43458049000627e434087f7040927e600189f90ad615a421f49f980061bbc345820513e71a1c6cf47f78a82145c2b58569087e00e43fb8a2e887f13ec27e8d3d07663792102c3ed007215041c084fb09f210fc6fa8a2f0f121e5410289f3071e432c6418d7d03ae1d1c60a83b789ee13ec27e83b71852309425f8495159e041453149f389f211bc705849f18651e8627d84f91935081627d84f90a32186c1028c9b1c1510fe01c854109ee13e4517878f0fd610fc2378c33187212f4320443f8a8213ec27c80e508b2186c31e404980e2000c27d84f91bd63844039853f0f4210fc6e280491bfe0e3c8658d710c3e1a0488d40499bd601c403980490f4210fc84b4805817617f421a443f8006384429f86ef08c637fc34586810e2a0e1427b84fb09f213f4402847d1bb20ecc6998c7d03a6014410e85870fbe1f943858725087e31ec034480589f613e427e8c3d184a0ed460747a1805a31f2024c049005600e401b8dc51a563442024ce11190637fc30e80030a7e37ac03987a103a201246e283d709f613e427e8c0118062fe41cd843f076e20143c44049809244523d0ce0f07ba384400186ef0d16) (q (ReplayFast.packedGroup 6 0x467a158d05b0e39024e27d84fd012507c60c081150092000c27c825f03e234346468d1f224a2a2c6848d011a2215041e987ff07250abe03d824e840b1c9c3cd41f194aa0abc18d82050302000c892854304be0edc6e18d2d1b0a0b446b3862101b60ba415887610ec61d5c3a781f10002424218dc18104be0abc18d91251b850c6e27e84fb07660abc0c08049083a44946c291251b7a13e468f8dbf00062a2c6e2849f09f613e4343847d18790abe102800304cb150c130425f88ca320a102c223000506060018115197e150c0c08cd5007e08141cc4181809232240c08a6f19d108163c987531981060608a826b197d04561018003022a060412f826519d22c7c66a8541040a33843fb84f909fa42f466d85a507aa0e1c1678cc903ae18843a287910fde3172132cb1f19aa15041028ce1070e15843fb91290da20b3c10685d90bb633242fe85a303ae18848c1858484bf000c1018181022a1bbc3468ceb199a1a0c02184f909fa42f466d825f19d2418c66a83d5179d097e6758ccd0d0614fc3fb804322520834132817905be28fc670861d04be17642fe863d0fc6160a12fc53f0fee1acc270863b22fe1fcc12f8cd484cb1ba427b8193033613e427480a10dae01ec668837b06622aba101c181008604540f0800309ee064c0cd86ef09f20e5c0ba820318ce324c16987b5059a13a405084510d1a316c1bd86b3003201ec2518aaf0cca36b46a38dab0c3a19041c381d50b5a1fc43a385670ad21d7c6d44203822a06040ba86e909ee13e427284e908d617320e8c6f309ee13f4309842e8303045402480030dde32240e88cb70a7a060465382d91976328434586810c02080a0c0c1d1196e000c13284fd09f60ecc64882af0a7a0e5c6578387194206043f8831b0d0218e218dc4f709f21acc35e84e702ee327a157c56b0a7a0e5c657838708d211ac6518cbb0d0232840c087890fbe1fc452c8392830315ac0e9853d0e8e06042d28c95148a32aa101c569072e32bc1c384fb08fa160449487df0e1a1ecc1fc874683a317746498ca28303075429e872e822b1ba40c0811514ce04540c0820303a1099616c8cba84070b641018e211c221b042f2420384061aec35f87188407383c35e82d31b5d074608a81810de6184c00186ef05b21a340c9837d03a218047108d9b0d060a845e241d1840613dc27c8c4903a2313a101ce0f1c22364c300868318a5074625d8c12822b060402480030dd213ec27c84fd19121fdc6748ce30a7a074467586d90d7642f466d83850b4a0f644878911182e127c67090cb1992187c28e87e9022907460c080491912338c67484fd09f242f466d83d90dd2064c0cd82d502fe334436f837b0d822eac1a18acc830301240c9819b0302322402181d105aa05fc66880a100f6095c66341d18092060427c8c891a3e336c1c29129041a010c67180030fee15743778ceb0a7e07441638cc9199a1a340eb861f0d06080c1ae85d90846176a101c6830a7e0e143fb84f701422b4c03d9043198e080c3f841d1809206046758c890086338c3748193033605fc66880a100f6331c19882af04ca33220c0c6e905a606040e882d90dba0c6c16980030dde319c6d58df50d7e1a346c68683184110768928ca286371bbc34682d30dd21b740e881810aba078400185db0a5e16d43d0831b0cca095c6af431b89f2140c341841d1b02127c35f8c1683a3060416980030dd2066c3778daf05b20b3436e8e11065e1a346c9868317160cfc610418185a6157400186e906360e140c08cb10e2a074489482d9059a083436e8e111ae2364c2ec85db0a7e187c34184238bfa168c8c1858283030b6416986e90dba0c6c1e980030dde13e434681811946327c65d8c9d08c61afc3418caf093e312a0c0c55d0bb616d40c0917f194a043404f431b98ce0b4c00186e909ee1bbc27c8deb1b560b6436e8df50d1a363435f868318a212ec62542af99d6000c374819303361bbc163817f19a20cc4666837b055d099637484f70326066c27c83350d7e0c6c0bf86dd0c510606169819b0dd20cc400186ef1a9637146d182d9059a374434686dd1ace361435f831b0d062e52024c04918ce0602102c45d0c4d06060c08205009229141328cc6840b06041348049148a08141328cf2840b000c0c0853d0092291427c84fd040a108c1cb84a10a02352c1db8dc303aa169c1c387490f2e0f0c1e080190a521d7c6de847d0752014c6384501800601240c084230942140452282d91abe14f401c83ef07361e3c3f58a4509ee13e434086390d7a1acc6a3817709d11406132818089430e5c250861d0c420b641668d7c894329141328d52884708140018a45094209946a580391aaa0fc429e839b0f1e1fac211850105b2357a280c6bb0c71108e30d87a11aa60b6430e84228943000c3408a4505b2108e1328d5e840b021c00186ef09422994234868b084638441f884a31c2213dc27d819b0a02298489982048847128453280870006128c37784a10d161ba423486d900061bcc30981a509ee064c27e87b7034a13dc0c984fd019a108c6fc86bb0c02314a250c46d14c906061348049010e000c6748d19094215040c08dcc8943000c0248ce904d234645348e05148a356c250808709f213f41e085a30302373401c863f0f120e6231fc1d50c7d060627c84fd07821484522912b1c1e) (ReplayFast.packedGroup 6 0x1adc33e8aef0dc6105418746078aa615847b9457f81620a1222ac2571e5a1b5403d86f50dce1bcc15082a3053a1b04828814b15de03844b78afb15e20cbc7b58097037e1afc1da81a71ee22bcc09084b709ae1152187c7ed0c0d086680a85571e9d07a6290857f03d21804137825b0432158436a8f3d1e4201ec116824f050208dc041421983d2096c13786010afe148437386ed0db61a3410c86d51ea23cf4790807b0d0608b41278b19050208da10cc1e70afe1bb4346825b04de18041bb8219045a2bdc58c830506221a0c56f8a0b1f4a046c10382fc8433096c13786011f1a081c7be82190e3107a61bb857f0a4207a42af85611eba3d3c36a8f4304ae08b41b98f2d00f6093c13d82811e3a08dc57b82a3080a38fa0f4c3770afe1bb434681e91e9e3d0c7ba8257045a0dcc3418f2d15f22f0411b82810f1907a60f3879704ae1b9c36d837703d21c541168761040e3e5a0f4c5630afe1bb434686e70db60ddc29286f50de60a841518293053a1c5c360896f15aa2be40a58c2b037e02c4140832f0486069c0f482b520b20c3c7bf8fe1080a39523cbc57f0dda1a341bb90171fb21a0c11681e70ec51e361508293166d1d8e58c82a115f11d8610c822d1efd1d7e75d83d51d6d1d5e058874f837e033a3a4c7491eaa0f74739474987de0f5473b474787ae3b123a2c07b01391cbe0c581970191020e29086e70e322c1c36d86d504de096c2af8f451e420f541f083b31e92020c7a54405806601442f182b100cd020e373840501060f12394c1bf02f51c6658385cb16351c5e15086c120a22bec19f8ae28e2b2c6c1a28af68dbf27641cd46d58daa09bc1368e7e8dab39c41388f4e840f148428f82068d830a8415186c106f6072c4be834912b91b0657d8349151d1af60df80c88d770a5c2c242078502081c00c824e8d370a0412642638a7e098a332c03d18fd126e29e849a8c8312f48d9463fa37a46da28ec2910a39097e25f825e8c7700ec8484633807231fa314c5410ff9189e1b5909483130d9c0c4462189322f82308c0ab22dd17fe0a29150863b0d0418e44d38386134a2f2c1b122c117761c088008b9b1c243e2420381e2080a2d6c4f920ad169e13382551f41168e13382551f3d160e06080c31c491606147828d111d1476146881e8a2f005400b8a008a1b15043f745039ca6087c1168e3c8a03152c1cc44ed8cee2032259c56f0ae21bda251c66705d5128611a85570475127e03d807720dd120e0a684b288db1bb43738635140111a62bb83ae88cf01640d34465837e02bc0d3446389fa02cc0d3445d83b60e2c2be86a088a3218c4328538887f19ec5f244238cf640ea1fcc3f907d60f5480343f99fea0f647f843b7836606dc4f041cf839e14221d9c07b04a10e1e37386d885ff0cbc0ca82f684bf050c0f8c1b102c507460d7916283030f3c1fb8bfe826f15fc09b818104be07c40e842298f6611020e8c0890dde15fc348857f03a21bcc27b84fb09fa15fc30882290d0e2fa45f98c1d08fa37da114c6f30afe184427d8d911b36363c23e85ff17cd04de09b8131025e31aa09bc0f10326068409b84f709f6292c5248a4d0cb246ba049c03b21064242044c093011208a42a082ff009614ec1d182290a7e10fc2a082ff0afe024c044811501e20fe40d084fb032613f42338137087a04bc23380f1084508a61c38389045210fc1db857f0126022408a845d07f200bc09784508453024c044838704520fe42bf811501e2068427d819309fa119c09b812f08c60ecc6ec842389ee064c0cd84f90845118e1fc857f0126022408a8229070e04bc0788193034204dc23384f7033613e4699842385aa197c0bf89fe870f0bfc1fc857f0126022408a845d025e2b82114c57f0126022408a80f107f206840c98137025e2922044c4fb09fa0222049c3f90062150c6768093087e0fe41148543006a1d3438890608127024c211838707f200c41148543006a15fc231818103e2119423682ff10021e4c3c587270e22161424d82a309da019a232c57f0de6118c1fc822903e2184c0f084fb09fa11941d98de10c022f7a232c57f0de6184c11c8d390c022c32231c3f90452117401885430a19024e1fc8031045213ec27c857f071e432c0498463087e097c38b818088c70fe411484fb09f20e3c8658093192e1d3c3f5861f0a862d8a17fc4fb09fa0bfa22ec0d701aa117421186330125117627d84f901a6035c22c8422883b05cc89a43b789f613e430e861f0846432c049439781ae2db21c9d169212109de837820a812713ec27e82768093478c84840358ad615a422e8423072e15fc01a81150126089c0c0804907260104287851709ee13e447b83b70016120c82f843f083a1fc43fc87b30ea642440028443093e1c540ba8a5a88bb15fc01a8115012606042b58569072e1a1c287851704be118c21f83b7007e446a01ac56b0ad20e5c34386ef0afe1a440d084fb032613e427e80f1026204e4436803501ae035421190cb04ef35ac1d98d22806b06840c980f1027215a42b5839702621bbc2bf86910d0e13dc54284fb14f613e453f850f0a2e13f457083b71ade28a425d84830e2a42f413b8393087e00d4228d1f316c5108e27d84fd1a620ecc6eb441d8a1e145c13143f989f613f463a83b318c50e5e27d84fd1b120ecc693439389f613f4634431b8516))) (q (q (ReplayFast.packedGroup 6 0x1bb43ce852710ca46a415082930106095413581e1040e25ac35f82370bf60a040f984571f2d1afe8d4896b0aaa1afa4b5c499174517ee8d482a1052617ea487c42921911afe8d480bb041a078429d823503da17ec2fc81f5050225e4234896b1f52243c84845fb8a42147c2fd86bf16651b26364877e92f73f747598ea707aa3aaa487c05321390e4e1c980e290cb020c4bd852113b217e482680ed121e21924ecc08312f609ac13489d908663b8a4eccbd520f62012093c12705f9197601f90908acb19742b2497b8e2a20124bcce4f0502390a4b5c031007e39223b6c56d0ed9243e1a5824c903f06bc1a383608fdb03243f680ca840f292c1034799828646248ca46e38dce2882103c0830f321b8c107826b209a09a41038e868dc711542fc830d06ee41ec1be81a903820cd4186834b06b2207c371826b04d20a8c4b6897712fa1c1c8e2486584ce09ac1348ec482cb132c2f2902502c9207e585897916362ba454b8b1304d6106c3d0c6990996423a3ccc30d12520c3438cd051013d1b8e14e82a312b91a6e6268a89092a310231fcba305422fda2b0ca47172e0c445e7455f8ada01543cc81ee89430c84170446397422dc41818a4e886b0a8415189aa86270a8415189b483d3096c78f41cb8b06439434082711d61020e04185210a3e1bb40e5846306fa06340f484a114e6155c44782810d36093c190801905f6082a17fcb5d052227920f4c46306fa071c8d481e90aae38b4432822b05fe04cc50542ff84560a8c099894283d3118c8d4845504f614ec0f48e2d111e18fc432822b040e207c2f1856b20b61f7c17f83130d0641242af858505461804514431392f60a8c58c42ff8dda29a20f4d1a908aa17e41be81c7031a41ec37685630ac21a3418986e3040e10d437691a906fa06340e3868d062629ac22a827b06b20bfc4f381e90b96272217fc29b0e320bfa189c90f06260a6c5058b1906161e8456f431392f227941898956921f0a8c14e897b12860c2c4b587a1858e0bea231c463094229cc2ab888f05022912371c6e31d6609647cb45839d6a09c47f644638b060c3423181cd0f4121968dd8f428f431ff43ff46e384e2096c744458381960c3407684a10502079c44741cb8396101e1be91a90dc5072e4ff820d094229cc0e58a450a3e101c2ab85550a760a044878a5b13b2014c40280bb0449072e2ab85550a42147c43285830f4217ec07680b303951e8610685210a76147c2fc81f505020ebc4878a5b13b2014c14183e107961e82539c1e7047903b607682a105460a4c4c14a6ba08a3fa43008fe694d3195c34649f980b608220f4cfeb1caa3f840f484051efd223e44789f894b7296c7ae49d99e4a096c7b1480593b22012533c9e5053e2f02530ca611eb929967ae8e7f07ae3daa531c49717cd29861388e72903f3c741388e6888ab207c1518293053a25a2186c455061a0a84151896e94bb3db41388e788397033c0e58a4494b7096c7914a45948a29661508293165129562e385c917a11ffe3ff82a105260a7456a4a4ba35227fa51ad01d13ff27fc51a4a4596860a3c5d046078c0e3dac7ae83d31ee11ffe3ff8af7051e2b6251acb0105322e82517d0c700d928a62028f5c93ff0a741508aec93f72fdc24c8bf08b07030c2c18281121d27e679682591cfd27ce14e82a312e1276615182a11349263e04e8761816a1d82494c357013d1d562b585e30eaa16122c1c58301860abc487ce3f11ef096c71a488f84e2096c73548659eda21941388281055e39e23cfc705036a1e7a432cf6d04b63ca235bc6e70d6d218e5398499186d1e5e0cb87970509207e40f8979051a263a40fc29105362b62408c9570522286a406cb010536270a402c9c3053e2e82310c621149120065dd828f16b103b607689b3051e263a3ffc299051a2cd222ac455061a25e23fec5f9085d1fe62fc8433027d1afe21486be8fef06fc21780ce8fdb073421747e98236427a3f1c667022640a23e2c09f02f2073a3dbc3d50fdd101e203805f075d1ed603c816901411e8676c8f6a8f3f46fc8ee83748f3b195c2cb868c8d7f0734290851f03d61afa3cdc0c304491e663ac879921411e5e192808122a91d8e19282508ec301ec142471782f211e238ac37d0dc7070404f446388c61b060ce80c88d7f033c05985fa8d7343c403346b789b61b62187c05305050bfe72a80bd1d6508661da9032842b1bb434541e9845e397a041c5210dce07a410c826f04b60bfc36a8f4d1e7a3c842a9807b0db6093c140830f094209bc12d8f210a421b5403d824f05023c6c10a808285ff096c137827106ee148437386ed0ac2155c36d868d1fae3b0c7d083b300f6093c1408f85042a0c3c35b81e70ec60c1456f82b505fd1ade0f38af6861f128418744638a42147c37a872f0192118c05885fa8c0f181c7ac83d91ea9181e1ea83eb1ed10a0e019828288ab0a7c14d8af6861f0a8415185c7053a25f48678afa8507019c86387ee843307a429082190c0e0c3c14182570daa3cb403d824f05021282141c1e90432181c1878f4306e63dd41bb86e70db6149429082570daa3cb403d83b3040e093c78e85f90506085422a8af68cfb08ac71f430f8aae079c7f583730dda1a3481a8e131c2e0ddc37386db0a42177c13682571dd23eb403d8207049e3e242fc821515e22bec57c8af70d72) (ReplayFast.packedGroup 6 0x23645d690e916321f6432d8649178e0e1c55a8335097213540d58bb7174e050c1da85c9082a02440b1873b07e51f6615081c10f422ec2326c5c705460a840e087a10bde020c46e8c1d1362193435acbc5171518d60418bc48b8f0a840e087a1010618d435a85c7215226a22e3c57f0bde2fcc2f985f90dce23645d68bbf21d2171c5d88ba7082a120c5db83b5078210bc81746b58c6a0a8c15081c10f4226c4854864d838210d231ac2a1053a07043d080830d6a15fc4d487d905422e942bf80830bde2fcc15085f90dce1bb446690e91566171c1a488a906be193415e863508962e645cb86fb173922a65cc8b97099a1bec80984cf17391f662fc86e70dda2ef455a88d915ea2eb45df8701069243a427a85c70c9a0ae45b5830b02261f6434c8697170222a45db47d98cce0d9437385df0dda1f5c3ec88030ed21b1c25184c505522dfc5db49a983821fe61508b9a8d6b020c2f78bf305460a840e087a10bf21bb4189830d11ba30744d489b1136e257c38090e909ea171c1a484350c9a0ae44c9830b02261fe435a835f057a2e1424b89ac8d6b405c35a90128ff3133c4d786fb134d1ad633383650dce177c37684c50d6a26bc3ec844b0ed228a431a41c1a35207043d085ef0ff241ec54147f983821e8415187d3a0f625520e0c5ef0f4207043e9907b18991f4e8d482a303821e8483d89e0838341e48d481c10bde1fe20e0c1c10f4246a45a185ef0bf2177c5578ad1184e313c4ef87d3035613d437c80a516f20ddc1b2866702260d2c5b68b908ffb09ac1348e6686c7136c0e741c1a3520a8c3d081c113f641ec41e41c18ffa1f4c38082a30f4217e42ef907b06fa0ddc4e689990316070419a8359069613d4333896313c626841b185c70d32200c36384b9098a274c85989da93f70a8c3d0808321d225ae83d883e8ffb0a743d0907b152d1e863fe85ef149e1e843fe81e08f4346a43fe85ef0f422a2415189588f4317bc3fe87a1149d1ff62f784ff13f60a844b58a7b0ffa407253dc49914f51ff627f85ef0ff930b60219072985730ac13782571f2d30ae7c6825b1fb130a612d8f20984b411c74d4c23a37646e24a8c26b04aa3c2226bc2c70479120e26b84829153112c15e86348f430a8c15085f90932252c4a8837d06ee10640d481c112820cd41a583591292256c2e387a090af215c18588a8904b2094185881a983b3074421829f11b5307615082a31055237660e88dd053e211a60ec2a1054620b260dc56f0b3d305e08d9149026a0b3411e4c158da2176a609c0fd0269303e0ed81d9046930363058506865b0d4c1964bdb89ea17fc34e8bda865b17a437382bd065912ae2448a00828b0ed40a2869d215612ac21d82a908d9302e85f80ca97f7052c1a88bfa865b2fec1968153049d301e0ce80ce980306740664bff85522e12246c44709192ff61a58bfb03160dea5fdc5e90dce0cbc19881df057a093c0118a0097f3194c34746498dce138432486d897e716bc2ea4be982960d4415a832e8d6f197c35b4be783b6077c17c4be38b720aba5e3c6e7178d2f6e3df87dc97af0c741a0814123252f4e2b7859a978f1b6c5e2c5af0bad2eae15e832e8e8f402c3a38ff8972b005c01180a08907112c2414b8f86a20cba5c5c65b0d6d0ae60f982b8970b1b9c37684470c9a18d25bfc44b0c692dee084813a85730ae417c4b778dda191c3464489888e04962468489024a0eba5b8c38f071612225b6c699028240a23e9c37d03e61f4a5b1c18d06f92d0e1ac8376963f05ac0504b1b85720bea160c2c1065d15fe0ee81db0afd2c662f785f31627020c2eb4b11888e4212281c5030456394a539cb0d051e2c2a4b7cad505222cca041c08312de020c2f78a7315bd2c36585829113492c2e594829f13092c1e5a3828f17492bee2ff91750c212be634b81430d8a1cfe39f81608d931be41a281b50d920d82146ca13051a281257bc1bf01412bce2098b9886c30d14188836095df12645814ae9851e28e2571c28f12d52b7e56f8299051a2ca256fcad7051e2bb2539d1a914e51f8e0a087e295b30954727488fa09a223a56ac9b1051e2632569c945051e252a26cc4d9227127464e889ca9597414482990d3066a283c8d68a1e94e7020c565896f8b2a29ca4b4cad312d20a64146898292d32b4c4b4828f12dd2b4e14d829f05222b52565c0830bde2b2c5664acf856a4232566c985051a25c2565c0830bde0a44563c29b15ad2abe5578b128bf71d848aa40838bf62a2c0414ac3a20e13ba557c29b13bd2a5e1518976951f1254588420580a647ac102806695170ddc1ac85d8950f2a1c73782551d112a1e13482591e3d2a164ef829116b12a0614982a3132125fe14982a312fd29fe1518293131929f615189c094f70a8c4e24a7792ae0a7c5204a6b86220c0c5bd4a6983e608da52dc2b518b5291e08984a294530aa42514a2183620cf489645fb8bf627fa2e6c709216217324bcc49917751e761da8b9c8bf7020c2ae8551047911a626f8c3a840f293c0f0c2a11471020e2fd85270106095413582070f3a17e40f0823d046a154c0f681f505023ebc4bc84691f2e473c0298fa893b3014c432c6b901c517ee29388650bf6020c12a826b040e1e740f091a9047a08d42cb828103e63e5c5b88ba1060a2fda3cec52710ca46a452246bf81be04a22fdc527040e)) (q (ReplayFast.packedGroup 6 0x133450080910b96451c5c082190896055c25b80e11db20cc419982c7111d08665d38bad09d22edc1e0821886c30784196c145051e12645d841458366051409f832d15522d7483c8b51093242a4400432d827e06cc0a28b5d070e0cb45af836107e60d8c28b43f3893220040e6880e86c3051409f81b316a10cb60d5813f036605145ae83870df20cb40e68b4b0b9613340489147164e2d441b08b35069643521b0c3490df206ac1b0877f0fea465428484cf16ad0cb609f81b3028a0fcc5ae41b589ba47520a2c4ab070e05140aad1d30a2d05160d98b45082a0e1c0d9808302aa134c24c8145066e06d42368bfb164906d62dc8482828b171c18881b50e0a020c1ba87830efa1dec3b984d108da22844518a010a6e14d42f68b4d065a2c941ae864b222205145aa44d18b8e17b40418aa3154e120c8ea84b909a22a942ff85b88b8f2a842368b488b730cb454d44d382aa2a7424c8b3308db137c8ea4155810606ac2dc870506220d0c1ba87830e7a126426981d11142228c0aa8a0083a3136c8ea41558bd217b43738b49012205540e8832d164905565a484b909862d54225815508d916e624c91d31665120e4388873140110560d98415168911a60c68c00882b06cc5a385e90106176c20a85ed070e06cc37c849908d206d41a283610efe1fd42dc91d30dce2d2455388a11146172c500848316aa13048ca45b9870e06cc269d1d3169d11a65968b3316562a740e6842d23aa172c269919b07822cc41da8fab04ae096480581791dbd10561c381b30932474c0d58083166622845ad88a30e0a0d8450087830ef62d3c5a485cb012213348a386c9164a18dc15e8414870f06cc1c383b7168611a41c3829103660edc4ad907912821f4c1c38469052225641498957010606cc1db894f09961be42e585c917fa2522234c1b3070e0edc234907b143111a64a283b701060a8c50d8b43037217b450b841b143e11a44f58acb142911a62f68a170836022c26585e50f9a1ce45108bfd141d0ede5698291053e28421c3c1b308d241ec0418387036611a42dc85c7052204fc17f83b713d117261a4915d209e47621dbc9e10dfa0edc2f689cb13a2131c2e584ef0f9a1fd42e4896720a641444d1833523b117264e585cb13c2131c37e83b70122451c5fe89a28b8f06cc23485b9095706cc5a24469810603b42e38b0b052212aa1c3c1b301062d0c07685c7070e172414f8469093225ba234c891112628042f68b2d0dce192c5958417011e177c2348a9c8bbf22444498a0102b2027c5978b2b09b61adc305850b1dc2062c26190b3166117261c381b31686171c07680831306172424c8ad48b930c4438281b51042208c50085ed13121b9c325832d1302261c19b83750f061df43bd8773028a262c2688c0d0db10e1e0d98b430b8e03b404186e705220a3c415882d140212644d8864b065a267c1c382410b9211a44af45c9810620ac4168a01134e056404f80911356136c35b8e970c16130c28589af031642ca2e3c5c713220a7c59b45c785220a3c4da45b9a0f6145a255c5eb0bda1bb424b8831105e26f425589be888f2b1c4c2443f8bd617b4376843f024a23c45ee88ef088e280228bcb4303c307840d984990a2e46a42f6829106ce020c2ef86ed13c620fc41e89cd0df2280427a907917fa258c1be89a1031a457434c8b1b0eea266433387dc8a2f126409f81b323522a120f0cb4303c110ee21d8eec88db0f14258443b84b63be20f0d1a903c11056500846d170a10ec2258497230a2d4a0f0c13f03660784185837d031a020c1f9841509322c8220ac6ed17ce2c6c50084991145078609f81b303c2126483c8aa683c3078404185df03560fcc2f68bfd093226345ad8b4d16422c9437c869909ea02941b287e283c3145c0f090790829145e0ac83f3082b020c3768bfd070e0df41bb8be7031a0bec58d82c70a2e28040118099150d0fce24c8b5883c341e4554413f827e06cc52c41c184b63a6209fc13f0366469c0e0413f8366070409f91a90f1904fe0d9829305422ca40f081b303820a4c86a8335039e04fc5a38b3d09ba133c2148a9f167e2ce437d8b3a870f16e412641e183660a4c15081e109322cca0f0d1a9038317f40768a81093241ec53f41b3836607042f78a4e838306cc0e081e0836717bc04183f30366171c2bf8387178a105447a8b8a870f171c0d983f303821e842f78083177617bc62683110e0a06d42bf85ef126e43a42e4865b178e0cd41ba87830e7a2f1460c8649070e2b4425c84d50122058c0a18c428b9317bc43145c78bde0fcc0e081b30f4212242f78c1d11ba020c35a85ef0b8e0a7c4ea45c78bde2eca244cbbb053e277a0d9c3f30bde2fdc04183f3036615fc20a85ef0bee17e437688f521d2122453144158bde0fcc5ef41b3882a020c2f78bf307e6070453381b3053e279c0da83610f061cf41a289d52152027c4b289c9099a02440b185cb02863b9c26789dc836717bc0e083f314ce020c60e88dd21d210542e389b303662f0c37c90a9156e2ea426680910b96451c5c18497057a2e145da45c78bde0fcc0e08bb2882b0fcc0e087a10bde020c6268937126a313c5dd86f921d20d1418881b506ea1e043b48863092e30fc5888b790cce044c5ff82ea87e7171c32683f3039a203c4d443f38c9a15fc2e382a103821e842f785f90106) (ReplayFast.packedGroup 6 0x268a1cfc4531c2226744cf89a3007615342008319073e0aca229c9a119c609a424740498a9a0124229448f996201ec020848e934709ac70749a184ce36ba4cec0d701aa26724cfc61f0c3a26766b88a3f1bfd266601f803d1ddd195683d84308c8b19543228538932715cc1d54991859e0cba4c6c5530b351aae3558311060a289a355ca3d06162da2353c5590bb5055e0ab914e881b1a9c3558538821f02cc2064025802a0094087436380220d8a338c5710ce214e2375c0430131117e22f86ea844f089c31d45a58b4a0efa4c5c02d00cd17360dd85cc86db0db433786f685db198c37682ed03da0a2a4c4c42d03d5261e21580b120ee25e602f8978930b164c2c685389307020c82a4981a07a082a4bcc57d075d25be1c7844915b9259e193919692bf17bc83b895f050d259629485210b410c7e0a0831f230e475a4b1c019016a082483b462f81c2258c1e2462b8c5e18ac37b44918ce21bdc317849092c702d4837495f816a0942286c3ed0a19256e5c9857300b2017c83b494f8aea0822312c6250c461bda085c0ff02162b724a4c5510b35250633586690a711d3e83a86690c861a322d6c43908150d6e1ad90ce8aef10ac059874e8747113c2d6406d88c20e8a035c06d000201aa1e4c5b307910526259859a8203317c14585f90aed03ee08080fb06de2b740d3814922b110d64a0829f086925064a089aa928f0a7c4f249418542275221ac435176524d61898bc08f93147c3e448ef8b1e16543504137826e000a470c5990c2d219602986010a7a08bc43248df86fa063c83b48dd81ae03547e14855805e0e62319c5410c6520be305885482eb153c41740e582ea03923bcc6a50ef11236338848c857319cc15c48b18616291a280c0330a01136635184d8824f19dc09343ff89ea0ffa2b7c6090add0f3e76688b107c20fa41e78eca8a0b141461c48d997ba2f842498bd8916322c41e883e3204522c676983cb1dbd22a658a8b0f092e2822450c5510bad018e2a7803f00c5224e2ae80a29123182c065445b88b64172439c873141a124c503487389322a3a406c053101921c62dc909e90c711e431048579e8a0f5c7a448558ab62f1241ed059220920be2a385411ee515262a185490a9e40aa416c03314591cce30e8a2c880b087420240e58082117c07246e380261cca2b7c56f0aa2167a325c6e70db61b8c3258a0090432c0c57f84991409203e329868a861f151c187480d8062427484848078fde00cc517480194ba09ac771826914b915960f385648fc700bc10247dd8fba2acc19e8b7c8fbb0d0c19b8aac8fb307640f280288ef30d4c19846b58ef20c4435a47d3802a008405045c9949217245f0469b8cbe188232dc69b0cb5199e4578915110e2424462892f0cce130c5ed469b8d360c4442b47a191f2126447847998dda2fe408c478d91be126442a4505985e125453a41458a0a0514538473f8d320504363c73f0d8d1de6555830313f91dde2f28779063d196e32d886c8e1f1c4438741b983721dda3c0ced12042201c1f883ed20451dde04684c921c11dd632582e28e77126440d46c181e20b8235bc6b7128e0c4418589928d6f26d44ac8303133918863108bdc825704ac4eb46b593de0c144f6469b90ae0c14428465b91c20c0c45843758e0a0dd2072c0e5021d193634d865b0c9a2a0a32dc499092e30fa326c49314f119261e5828280c302bc030460d94560c1452045df94d628720c0c6030301172624b8bd88b8f13b42db45778aee0eaa2dcc18d0d8116de8d88be48b4706346034579974612645cf453791f2145e478849311d505960d881648a1713342628c1089a3151c14144ab8dea1b9c37984aa865b16dc1e2413f80f201dc0d34119865a046409f84d10bde40dc18644d393e62032268c32d023204fc81b896880b301641d74447888e0a44566444b80f22c7a1b0cad91c7d0cb608c8a4b023246a42f78ade826b02040d34119827e0d8481b880506c204fc08c82a116f62f7a08cc08306c204fc5e990370dce04642f985d7047a04d409d82d305b21b6c5d18a5521c904d681b8ba082331bb4041813f038a0d845e98c17089608ec11e820b03ca006408c80af026a452c196911c895743ec1054483a0b2304c014444b8ade15e411d4361827e0d842f7843fa06e29ca1b0c361027d0e1e08190fe86c31fa40e285eb0bde06cc306823d047607941058019023204d419680af22950cb637a86f3018a069c10cc167014106ce88e819d213d05162498a6c827f06cc09f814502ab2ba45094145a3520e1a09fc387043205540a2828f027e46a45e0832d215225e210cc155028a0a3c09f838723522f0410c83608853062c8be4361851e25e210cc28f23522adc0d580830dce07341b08bc517521adc0488bc30df20d2426685cb0f3208645dc8b83099e055c2858ee7096a10a42db8ed886c30a3c196d1a9176505560a2828f070e46a40aa8ae323a62ef20e8c5e90bb505561c38155065a07440418360882b2e7c5798b9687e701040508363803e043a0f0c5a31e96095c79441b58f4611e20aac083070e051414781e1065a055455981b506c3126421f415582aa0e1a196c38702aa0e1c8e9832c83c30e1c8e981e0843345740a085c90eee09c486b41e1835605642f485ed028a0a3c04186e703c2176c1b08499177e235c46c8ba70df2))))) (q (q (q (ReplayFast.packedGroup 6 0x3a7c7868fb3006e23741cb81310e5a1ecc2208513043e47a21f0c70713320f8478587871ddd0f861c680d70e563cbc7368f35072e43641f0472b8a9e2b8409882691d3919961c4838b071a3f1c7e08f331e1e3a847da89990a9e199486c83968e0f0e241c78fc30cc33cdc3c38fb88cbb00fc2a783d30e56198232ac54f0cb917b608484748bcb052c19544f5807e0122262c37b0cb5126e08484708633022c12742f9856a0be417b86e50631109e2a387b688371b94347441989762bea204c38b071a17b4213840884bf13144e7888c8117022c8d488cc81172334045907910f5022e46686550832022a0f8c38b071e13cc27a885f0676244a045d07b03e2273447888e7035a23f41a4808b0972106c2f287cd0e72126c12f8453871a0e3c45b815711d910665a188cc83e325ac0f88847004614c4229890a83e341e440e81b1139a20d425c8707083213bc3e687390e7620a40f8833506ed07c61c7838d02ae20ec0a184b903e11cee25c873b144107c60f8873b812220ca32ac8cd0caa1cec4e888368e7721240e7883f092620e4320873a8cab233483c865493af275c49c87071279275e3808703126d27561c4838f13a704342384655919a008c00b809b0ca9273e4e7893a93a30e241c7865908dd273e25f89329217094485b8781831e0df232ac9cd07120e3415186550a4a14c45a185da8cab1e0448585ef0caa1852441c92f118a0d0457c44c591061314265892e9107221c25e8882939b17e41c5838d0172103a4e5c195031a05fa4dfc66d16e119061c5838f0677047424541bb83760cec32049b7893212544db891f0cda246a4dbc49516e2246a4dac1bd020605fa4d9c3d7120526be3378b6305f514ae28f852b0b1a00ea0a3c14701fe05fa4d6c971053e2bb24d5c1bd23451d263a48a648d9b1b3437b49a98ab224d24d1d0d5087106e638181b8934310ac30c499f933e39dc01c8f54933f00dc01f8eca933b16bc2d886f6928f251c3ff485d90ba0dea4a3c30d02321d0a49ad0e90a7216d4837464f8cde473229ec5af0b6a44c2266c49915710c7e266831e865b463c196853c8a93091c2f991308a7b038414341758a9205d47ae853d1eb5190e321864f0a7122a60c7906e81f706f407d8138862724d4189894690e721cc454471785aa1c5a1e3c3c7065d0e6e1f180390735264e16a8692895b13ac27484ad08e9262e1a890729203020c5f9479b8b6a1e6a42ec18f0515216e24f809c84cb088c13248458232185a420c49f01411e6e200824d00fe0a2a3c3c21f04c3153c130474b843e018a3a1c0b105151afe05985ed0856419235dc1b1097e13ba2ddc5b50765046e08d89f8895f0cd413386d4878f16ec25783c68ba7100c4bc459d8b2625022b6c47d1f81037606e874287eb0fd452142ad83e60a2a089c113055a22c224dc1410682058a247c4fb22e1114e1a5837687d318b416243e187ae0e521dcc35d073f06fc0bf43818bbe2a22158c053042e15b403382b123310c6e1b281130e810c660ca832e856f12ec1da82b389de45ec254421d8d522eaa0dcc421037104d6125807f026907be008824a83a7217442d8028834b1afc0d341818a66149c2ed4137868a0cdc5c640f98a8e15042a59034819b15442e985290a42167205fc5310a4a174a037c5292385019633782fa80ab0adc17b403b9402184a005cc7d007634440058115005e03e44ce8003006a015420886f3034a064c27c84fd0c2e033c302822f0186273c420884500ce277438e87270e161f9c1dc849b056637aa005c00b1b8a019402a83e3063232c2032cc7d0016371402a80f900de338c061806480df002c6e2806f0a96384401d8a3080cb00cc3c3812f00c901be0058dc501f201bc7078055007634443f787930e4e033465880bf1316204c106812f19c6011c86240cd81f2002c6e2805500763444894820d0f3501be0058dc50076344402a854700de32c402190c5041a31f407c879a80df01540058dc507c2021c2e1805508221bcc0d281930199002e02a84110de606940c9806f0016319c6588e0f07d2033606686150182180c4e4406f9bd601bc707839f1bb2015420886f309fa18540c0406f94de0e7c6ec805507ee064c0d280550822033465884fd018226ea02acdf908a6371401d8d11091e045401e80030a820e640e987890f1e1fac02a81370e9501562298dc50de6069427c84fd03da015403783c31bd60f5c1ea80751962383c18d8d5483a707bc63e405588a6371401d8d11091e045401e899d0702074c385890100aa37620f7c0f91bf2114c6e2848f0006150401d8d11022a00f41cd878b0e221e2482d8035132604dc10e81ef0d760a0a4c9ce11133e1e3c3f5848f18b2000a3a5ce111b26267c131448f9b261d2c671899d091e31f407c822b025a32a23a5c03b1a221ba416c82d30dba36bc3a5826f1c1d1d2e30785d8891f114c6e2803318f9114e01d8a571a2110f605e8864873f13ec27e8992863313e427e83cb217a37aa159cc671c1d03e627d84fd00a2014c21e40d188fa47aa01dc9a301a200ec2ac826701f236ba01dc03b01a309546aa403b807609a4658403b9c22114c4ce89a1133e01ec1cf89a91ae200ec06882b30632123a01dc03b0a9a1d2c848822304d6000c51b8e0e935301ec4d4439f80f626846e2839f1ae226a6190848f8802) (q (ReplayFast.packedGroup 6 0x8a4177815a861324e448e82ef821a0bae32c90f88567125c2498869123a09ce08281bd21ba05ea12ec0ab0452056c27088e882b7221c249849510fe222c06b884c82af218488c80f5868a233206ec38b071a0e3c818847d2059035e1c4838f0cb217b2055c00501ea23a426d81570156037400282ef056600e406c83950f261cd407a84970972009c00e8023002e136c26781d31222241c37c81430212035a07ac0ab0312145a06cc2eb05de0f5c15940d78d2e43e406c86370d8a202407a877b01ae129a06ec18911d502ae0c48005071a02ac06e891b09b6133c482892d1246056c0b08913076a1bec75d8927011a474c41c4161939a243c204889d10720a5c493415b868e0c2206ec0ab000a037486a83431199055e184834711f90376055800505d60bbc15983d701ba243432c815681b30e2c1c780d882af133c26d8389071e11d40788309120e050c4888697097206bc37f82710d8d037615989b305d5036678a847d1e2d02ae0c48005015623ac06c82eb05de26cc15940d982b20e341c7891d136e218488c88cd067222f40ab84e48157062425c838d071e02ac06c8925124606c40ab84d5117e24b434c831d0dfa0d045eb877301e2200c87c86370d890366055800506ce036417780230a620e3c06e847d1cf60d0c12e808b049e3a5206ec0230a620e2c73a825d06860c6474740d981b20374139815a82bb407c23e901882b70e2c1c6838f1ebe11f47b340dd82ba0e2c06e847d02b611ac1398ef482b711f41c4838b02b609cc7a9415b80e60e2c01c83d7072a1e243ca83bf0a3228b41398f6481bb0e2c1c7816108d603741398f6081bb05740ad81b1090a0d241c4838f01ba09cc7ab40dd80e613cc1bf838f00720f5c1ca87890f1e1e543f583bf0776144428c851b074a0fec31c870b1c0e03720b0c15d071e09cc77b40d9836212e41c5838f05d601cc159803907ae0e543c4878f0f2a1ecc3f583bf0b4a0eec28885190b5216ac06c8fff07ee423c31c900f121a194448840d9836213cc25c847d08fe110c6d280d701b2058478a873708d61f5c80186fd0c710ace1c4838b071e0aca1b3c38907160e341c7892f02ae1354462890912760d0417582ef07ae0ace7f9847d1fdd02ae4788005031202ac159828f11ce273444b42ef87160e3c75c847d1d7d0ace46688eb092a446442c40ab828612740ac8189000a12e427482b3124a2424177808b119a228c88c88690356469c0558417107d0bbe1da834305d70e2c1c6838f1ffa11f480242b382860e241c781b105d60acc177836712190bbe18d8413076a06c40a1870909de1f2c3de83750f4e0bba1bac389071e24ac1b3c6510bd90c6e88c88cc85df12a425286e108fa0ff2159c535004e007429280230a6214b400b845103a60ed420980ab109e022c38484ef05661f2c37087a70f7a0ff423e84a481570ed41b386110bce02ac3d483ff0f7e120425242eb8362050c2788389071e125449589050ca2104c23a80f105d6022c44e86110156193c3d7831b11590bae20981b102861c241a18ac2831306244df88f8836f06dc4db84e1121a24fc20991c8831300141c5838f0c82122c0c6819503120bac24c8861022646ac42641138972056408942eb800a06241c5838f091606340ca84b9123a46ac089418985960624114c8e909ba21ea0c4cb7107160e3c245818d0cc61d944df8641098a04440bb82eb0ece1df43b58195071a1b9425b819d0dda08a41c5838d081e009c00e8023002e074c48388ff0356050c108818911310b2e26d88e884532dc41c5838f091606343d284110cc61d944df8641098a04440bb82eb0ece1df43b587ad0ef606741c686ed081e065437284b709720b2c433886f0452217a165c38b071a103c1c784b70356084416582ef103e0c2686a88cc85df246430889328597229c44d889f04530ed4512417787160e3c3b288aa822705dc1c5838f091606741c68b710dda103c0ca86e5096e1d9424c8887115e24bc48a81ab02860d94458830b09e2044c3b380ab0efa228c108c08b06860dd20bbc38b071e122c0ce838d16e21bb420781950dca12dc08886630c8226fc3b2847b004e0074011801710ce2144436885f109a21a40e984130362050c38183b509de0adc3e787cb0dc21da43d384a305de18441fe83090abd00de4058785103d001619a85350a4a14c41c4852d071a00dc16580f102ee23a41cb82c90212084422888810882144c0028f3b1f963a8c7e283d70e95001601b82cb02ee0e5c108833501e223a4298852d0212149429a8451110211041648389000a3cc41348e9e800b152c1f0861d0c7a28b43f880050451144e1c4838f1f763ecc74e8fb900721cca220c1ab09720e241c68499124a133c26d8905124624b40a186970df21b1c57c85c30d0a25ea108c2cb006e05dc47484b902120b24078838907160e341c78765137e0844445884d10ea0c2c7d98e9d1f6e0f5c43e4211937e0e2c1c787650a26084474e82691e5d084600e852d0cb60dc41a583590116082c22086851e763dec10882608a2726fc1c5838f0eca0e247d98fc50cb61a141a58359088321b449f88c903562f5a1cbc2c9072e0e2c1f0847d1e663ed47e4803f0d0a1cca1f0c38f0cc10e5e1c4838b071e15b47e142cb806e43e4474403785ae0b2c1c4838f0e0e199423e83e11e62) (ReplayFast.packedGroup 6 0x1400b801d124a430c0028017003a24940e788cd0a6214b4292853508a20e241c6838f1102008c237847113a224ac32f82d905ae0b44188892d068e3f347e78fb11faa3cf432e8fd28047246c00ec005003a2744474401d90b2125c47c4017800a00dc47589d1002d001600e88eb000a02340114005803a001429b802781ae23a2011c00511e1005e249849510d90016002802723a6008c00b809b09ba23a2013c8e5003a23ac0028023002e23a426d84cf09ba026c48788e711da02fc47a83b5014a037200ec01d02b208a432089bf0f42216200ecb95000b001400e84ff0a6e23a400e80d7004e023624a8858804f23ac002cb710dca0e341c7838b0916065425b89bf003a023424c89310dda067420788e70c82009c3b2818d098a23a427f8005071246ac44588e5076a13a432f8475059a0dec7e7832f220102361c58b710dda0e341c7848b033a103c4df8641004e06343728195096e23a400e84ff10da219c42f87032356213447281b10226050c20982a9056e0cbc34e8852811726dc430403789fe055c48d4027803a001416a82d321f226dc4308641004e246a00ec8e911e2023404580ab011a133c26d84dd0a6a1494298852d071a00dc86a88cd11fa00744df868f08a22204482892302c219bc1a38913115a0ed41818fce803b136c046838f071202ac86a88fd119a1374292853107160e3400e876511ca196c2ed897a806f136c00286370cb20b3c47e80ab21aa233404684cf09ba12e41c4838b071a0e3c37f801d0eca2dc4245865b0dca065419788e512f6170c05480370451007629a85250a6214b42288881003a24aa055c00507120e3c053c2d505a611d2013c5250a62240c13a8026811719044754005800a022c4784005800a239401385c3011611ec1c4838f092a14dc42c88e905de029c36885ec814f21ec0d884b911fa13a437e80a7093a114c39f80f105d502a636186990d2e2302053c335068e0c6a013c38907160e3c053802701560f7406c8ece814f0e2c1c780a901ba0f5c772847d1dad022e04588e4814b171447e408b91d2001405280a709b6133c05f8831121e23b447e88f50116239a06cc47d1d9102ae1c4838b071a0e3c0ae402787de0f5401340a987120e2c1c7902708fa406a053d1d31061029605288e7139a102444b829711e9029605284cf11d1029600288ed076a023c013408d814a23a447284cf23a61024476822911ce20c41da808d004d029647484db099e02fc47288ed11fa23d42e280dd076a239c4e6890f112e0a5c418408b876a171406e402787160e341c78ed508fa3b6a002c00511c900364db891c800b0e2c4758b710dda0e341c7848b033a103c0ca86e5096e05dc1b281110c8226fc3b2800509720dfc1c480a50116275c01380d902b206ac27480a7127224c448b893d083e1aec1da87cb133e1ef400640a782b20e341c784b70552126448a89370bc2316c333408b84520b2c475800505520294053838b071e122c0c687a5022205dc4df84b90152036c0d5841106ca0dfc1c4838d076a267c00687c30f8e1eac3c2916d01160c2c1088896811724fc452893d0df60d1c04540a787162dc4376838d071e122c0ce840f032a1b9425b817706ca198c32089bf097221b4433885f10d61c042f08bdb10a60cbc19a86fb10de136c43040a5871623ac5b886ed071a0e3c245819d081e065437284b702ee0d940c681110c8226fc3b28005097202ac05387a523a61044082886710be206c0d680a4820b23ac1c5838f0916063405387a50822474c00280ab02ee0d940888641137e1d9425c81ab0152029406dc38b071e122c0ca838d16e21b9425b88ec814b0e241c683b5133e0292054c38b16e21bb41c6838f0916067420788e6814b050c278837f001a1f0c3e387ab0f0a1d048b680a5104621244128210814f001447580ab07162dc4376838d071e122c0ce840f032a1b9425b817706ca044432089bf09720dfc1c480d90356029c49c8931122e104c1da899f001a1f0c3de87ab0f9645b427788a50e12022a053c11107120e3424c892f122a0ed44cf80a70822105c234883e814f050c27881ab06ca0dfc00687c10f861f1c3b487ab0e8246fc8b680a503da228c887883e801b050c0eb87e1094a1b8406d91e507fe1ee405380a9001903660eb837f07120e34434886d10ce217c0f887030362050c20983b50d76267c3e587bd0e36129405380a901b61c4c8f240ab8452009e1c58b710dda0e341c7848b033a103c0ca86e5096e05dc1b281110cc619044df84b9004e21a4426886110da219c42f81f10e06138420983b510de1a5c0c3876b0fb6179c427808b060a0bb2013c38b071e122c15484b9004e1264443891d09c224ec0c68195235604341ab90f9119a18dc2e586c8804f0e2c5b886ed071a0e3c245819d081e065437284b7137e12e449c888b1262245c0db87cb0f7a17fc5c788c8803b0d1c0d78705097212641888925103e133c3c1877f120a248c39e877b0fea050c0b18a2507ba4652002c18911d602ac11480d912060074002888701ae124c4454005800a02ac11480d91206007408282b321f21964486401d804e00740118017121212540e94157923a125443040d984ba0014055822901b2056c1598309092a09cc0ab892084e70014055822902b60acc1848495063209cc43643198156))) (q (q (ReplayFast.packedGroup 6 0x10bc1958de714de0f9c65540358ab6175a001c6f3022a184c08a86f30c2e03dc27e84f900760f0427b8003067236fa001c0f709fa13e401d83c1022a000c01a85fd09ee150421880bb18ee00cc11785850fca1c94033805100a6022208ac0f709fa13e401d83c1022a449c19b8dbf1be20f7c3078de6822b0c74655860f07ce379a07bc4fd09f200ec1e083cd07b60f641e980f7022a183c18e91271b990456379833f0c2903de1e983db079a00ec25c86f30c26000c27b84fd0682328c6e0843118e203dc680811504061574021822f01760e140cd85db16860bb46a5877903aa01d41dc802f09f613f48d283ad1b7a014c03387dd0e3a368c38582c701aa359a176c5bb00f60bb405040f798e208bc05d80350bfa150c01882551a96467c4c38dbd00a603da1a0c4f709fa29bc19c8cac867f370419eca6f195900ee01d85290a5e14cc0e9833d09f2131c25d8bee867b00ec29485330a5e074c27b84f917d613045fa4339994a10c201dc31b063a00ec19b8df107a6373219bc3eb07b236fa195c32b07ca0f646f3432b9be20f346fe403b8a4214cc297912700750c7618e8cb707b637c218ec3f107b232aa18dc52109f213f485e83c321160c6c6e683f119450c6e1f583ed196d0c6637685f50be20c2617b868e857329a40f982b903ca079c02a81d7052d0bfe16a899085ef195c32381aa85df23842cc8b77039d05c60b89072849f1e3c3c587eb0e2220520b0cc0f02c105160a2850480bb01742334085810a16fc12742ed82960d541cf42eb86e22b7c14f80b112e10b464f784cd1569086603c8218859f15d40ed85530d121894165c5bd03550ade2c5850f0b1103ee0178c86800b001407d42b3800a24d2156c00513510aa60028642854b00142954297800a464214ac0050b390a16002864484f300142064275800a19c201dc005007509ce002917884bf00148bb425d800a23ba120c0050e9d08a60028940821700140854227800a192a109c0050fb10846002848283e300148e541df800a45620eec005215d075e00290e883a7001483a41cf800a28020e4c0050ff506de00290cc8363001485c41af800a1a82091c005024506b60029058824300140904029800a00a20d5c0050a71062654082fe830f061c12a8e92830f3ca412c8e7882c7058c824417784d209ac769416384d209ac775415d8a8e204a0a1c5ef0559047e2a1822680ab047c02a411380f6259a088c00504f6056c56e40f586e21ad2010c3030f3d00560ad811101ea005408980210a660a4414790d31056062446b8577119e0f1446884d9002e235207ac0f503ba056c088824103b23c8429385330bae06aa088c1df03ba044c56d81ac81eb00540ef81dd02262b6c07a8111082244ec0a1833702ba15dc0bb414382c603d400a81130222104489d814311ae233c2bb841311a105de46188bb082622e20b1d0cf01e904460b180f503be07740898adb02ee433c088417781ea00540ef81dd02262b6c010853308da15dc1ad83c509b222d40ad8337119e235c468841911a9057646388b9083e230a0a1c8db119e107c46b40f5830e05dc0ae818911ae03d40a1878c8313005485488d2830f05740c383371055061e0ef81dd02262b6c413815d02ee22ca0aec11321a600520a1c11303be076432982dc81eb00540ef81d902060b6a00ac15d03be07740898adb01ea00540a1887881eb044c3e9801503be077456d81891166050c07a4177852a056a00ad0d5002905763e980f4802b005412b825502ed00962c0815a802b077c0ee811315b606b40ee81d9002a0cf479087d301b5005600a815b219e0a3c43c40158226008400a8099030e062443c888506f200940ae4189867a03d20c3c28f02b5044e0ad81870482044c0ee818103123e8a0c3c187035b0ddc0ad828f116506260ee81d90226056c120826b1e41061e0c48186835709ac7d1418983be0774195814b0fa5061e07a811391f60ddc0ef81dd068a0d2408985e510f105de0ad81d903b60774790827d1e35058e149815a82c314740ad4025a0f2077c0ec911905b60b7432c802482bb212c24c888882b722540ad81db03ba15fc3ea82851086063c1be82a11055056e44a815b119607740ed87810509056e44a82a511e6076c0ee87d482af0d744da4143866e0d0c43b411391c60cfc459411191b60cdc463410598523d3a07ac1d903ba036c06ece7104b23c8206dc25504d23a2a06ccb6305ed035e0e184dd02f902fe002883c81670cbc19585bd055d02ae05982788153182c31240a597ea142c55f409b8ad6150c1098586811b00f464c83988117001435486ad130900de32984e2804f0ddc16389ae804719bc17e401d87f2402c7fc83d32025005e2098418801b0d448c6400587120e2c1c6838f000a005c3b28b71091626fc32086e5031a1424258800d011611bc238801d0cbe0b5c12f8023098a3f541bd80f48047003400b8641137e21bc24c893e803b0e3c0028389001a005c32089d3011500361c5838f002e122c0c680050a1219041c48869001a11bc00e865f12750076002838f0712005c320838b091606345b8850910d226fc49c800d08de11c416880f10c6e0e3437284b1032a1acc37c89d504be221c16b81ab065e220a00bc01d000a005c0e488f0803b23ac00b800507120e3c249801d0936247a00ec027002f) (ReplayFast.packedGroup 6 0x548ce85b50aa20064040824d035640fc354832e857f3aec75c83f71d7902ce157807b0a5202cc125410f821e017c790825b1e9e38e4057823d046e433c522860f0b4616641b3909f02662ba4120cb2914260c445a2410f815e017c10f801504aa09ac06d8d451f46059c2a88a6f1f32153c11b90cf046a391c2ba8a450c12183c0f0810f12f2317c69486bf211a16cc0d381aa846f0ddc539410f8176043c7cd8c7900a619247ce4167847a02ba02fc167219e08dc02f8a450b3208f202fc23702ce433c12b826700be33c41368e6b04de3cb41b38373002a046412082bf14de3c8c18a82dd834e0c6c16e43158c1e3ca42c7855103562e5c2d983cb1e4d0afe2a88b890b35090611e823786da059a0efc1570415059e1bb836706e62c3202fc01500be47d42da824d057e059c0ef86a50ba208a409c813d0bd609020efc5db0aa209220b3c1df057e433c02f85b5049a4674040826704da467c8fa836706e6005408c8adf037a08dc0b385db03261a940ab81d282cf059c5d142bf83be433c02f85b5049a467400c87ff057e176435285d70a3e165c041823704ee082a15fc1df219e017c8cf85b504da0d9c1b98267057e059c2eb42bf966e0a4c5e041df80be16d4126919d010247d400a837106fe0afc08c81df037a1a942e8823703260b060ab81aa857f00542cc82498d221a4c2ac8228839f00543738083039e0b0425541df86e20dfc1bb805f0b6a09348ce8081233e09b41b3837304ce04648f681bd1cfa1a0c3538e80837b00542c78551032606aa0b3c5510ab239f43418e8080bf017c057c36d06e1017e257807b04960abc2948be306ce099c137867d010a0dcc1bc81670176433c11a8e3f00be003c020820b1df20b9c09683150ee21c94035405f84de099c7b584af06e602cc05781f900be016c2078f63037a068405041bd818e07147b683f7175e2d9c1858a3a81670054014820b029e0afc0594167871212bc03d824b055e14a413782671a2e0d9c00a82351c7e06f40ef83b7025a3be489a804102ce02cc036824905d9077e1c08099035a052c398806d03bd0e06007804120d6082a0dec4af00f6092c157852904de099c68b818b031a063c059817d1df204b41db81bd20e6003c1c04389895e01ec12582af0a5241441bd90730316003c11a80b307030ad41054379a3b60de41bfc37701d90de68ed8375a19e29121b8c37712d10d9e1b3826704ae09bc1368f1f1e86467c737436da19e2b7a10fc367043e08ac71c43679e7a095413582691f1a3f648cf8ea486cb1aac5f64305932a271418289a484930afc124802885a31b3c0ee40e781ce04a207ac0f505a10bf62ef860d0701008e01182fd0ae2166a142c54d0c750496336812481ef0a1407b435b8f320d7a1aac4951409022e1b5808b02710d1e26584bd15790b36096822b100d098e3418263045a1fcc118c711056d060e8d387790fb9057e10191a4823b079c2ed410d837e02c408680c8800b0474002415381fa041c088411f838a02c408a40f18486054c8af906e81a3156c15940879fb20b6480b8683059a3efc30f8a57105a3fe2036c05b00ae0452034cf191cba4004034871d0e4e1c7c38687930e9a047c7a7806d2026021c7fc80d108b64032043ce5d0a822152036ce5d00d21c9c3c980871d8a01b43148ff880db01a438f874d023e3d3c021871d0e1a08c4017812d0ac603443dd900d00da405a043c4b91cba01a439387930e3a1c34118802f025a03c4043815f0a1a060c7fc813b01a21eec4fa900d08c2405a034c053046204b40178068843715042b4821b23cd0d06337868c867f031c0cd42cb86d226bc13b81a705950b3e1678133025e3bc2167ce37026238ba001c003059d02a600180a8867b000c4ce433980061b32002c0030009069600181a4826b000c09a433780060fa2195c003092105260018148827f000c09f431d800618aa18dc0030c490bb6001898084ef000c1b64203800611920eec003096506de0018626834f000c31641a18006468a0cdc00303b903a600180e88327000c8b5417d8006205a0abc00321f5051600181b6827b000c84440df8006037a09cc0030ded045600181a6821b000c04b8095035a06f41b780b1034e26ac12f81f50bf503ee2cc8653101e1b9433582410db503de114868e80bb000c02e83ae81ab0c8415a8276806f1c44071400b84420982001c6ef0016000c34780d4801706840c9813c800703dc001800b034213dc27d819309f204f401b814481ef064c0d08003001611ac09c84f709f619642db40f38e4e03ea075c21d0355035627b84fb0b6d00f606a803c811325544a9849312b100f601e80f280e3278c14d8b16800701c400184f7179501c607b807102ae022400184b90326066c27c80eb022a043432c817d0dde11e4893868a82af000c03884fb09ee108a038c0030972066c27c807101ed04567a08c2080e304540ab8070822b06840c9917281ef03dc0018aba81ef000c27c84bf179103ae00184f709f201c46024089800612e437484f709f60d7436e865301d501c660484bd180500ee29785230bad000e044800309ee13f401d83cd07a601c407b80890076000c27b84fd085e0f6c1e6833c81ef022400184f709fa10bc195408989f213f4633831b078100ee00184f709fa00ec6df83df0cfd00ee00184f709fa)) (q (ReplayFast.packedGroup 6 0x17c8c7807300c617bc83b885d017b08e41074073a31e3d2c89183b4807f15442da82f0805b00c406e86d50b6a036c2a88253006238e436a80dd0b6a036c2a880150aea06ac02f828106de00b44bc8c5f081609d4354813d074900b60188f4b1ce200b405e80dd00be3d1c8d0805302da019c38e870d0f2a00fc28a80e11e920de403983d1077900fe7a3803f074d05b6018822b1e79036e01880dd00be0a0413f8e710daa16d41b780151e9a38e411780bd005a05b47a2855b01b608c42eb85fd03c63d4429f89d91e8e15f422e8c5f091e03420b6ce39017a3d34117817d02da3d1a0bec541072200b4029806705061c7442b870d07ea03820b6c27b02da3d2c2a08391017a08bc0f685b518c23d2442b8633100e1e4c3c5875d0e2225cc0f9899702fa17f42eb85d90ab21acc1278f5082fb0a9c01082b682db150405e822f0c0a0f8c1cd88070f161c443d882b70932109206dc55b2246175a04dc0e110ad00fe0708378806300fc1358267006209a4762830f238e098201fc26b04ce00c402f827b202a00fc7c380db01620a2c08c867b02da416c3ef809a82db178c72e4093821e0a8c202403f81b609ac133825500623e8c02f827f202a150c11182691d8a01ec1b78015007e3fe4022816d018e02840ac907d0a420ecc0a5806d067e00a478c80d3012505b60228af7019d038e020833f043201b206dc26b04ce00c41348ec504aa3e8c1c78ff9007f099480a403580f605f40b6805b033500c602f801501b616d401a85ef007e16ec018855101c641dc110c197072d083e0de82eb15d906f614c829b1349038e30785510b7617bc2da80150aea06ac0c984290296027a018c0db007e00d42da826700be09ec1dd8a6f0062443c83b809f0e8a065c0c7804102fe06f40718f811fee395c7fd8f130bc61bc414241bd8ab23052018c01500be0dbc06d85b5006a0f6401f81e304ce0eec0718ff71ff6395c01885430bfa06f405d898713b23fba0dec745008206f478941e38ab20b042ed41bd850a1d343888681056d038e13383bb04c101265cd829f137900fe02f80350bde036c2da826904ce005401f910f12be41dc8c78e850486065c0c7820f06f601242a8860f037a064c0d585710ae6429c1e482bf12ea0a7c578404984ce09a401f8e85041e017c01a827b1d86150c2fe87551c5500fe02f80350bde036c2da826904ce0dbc00a803f0aa215d40d5831b063a3b1c75f85db0d6638ac0188221009100fe01a85fd01b616d4134826700be0dbc00a8ec30446078c1ec89871d7200fc2e882c11d8e150c07187e70ea60a1473283a1062900fe2a182230bfa08c475b803f07250f6601a83bfa246017a0f1c26704d23b0c111805f006a17bc06d85b506de00540f186b30ba2448c1608ec7077e07dc0e981af063a1b7475f83d909ea3ada1ecd12b207201221e6c48f03a50efe1338269002a017c1b780db0b6a00d42e882230bde25c457e829f15da41ec828911915fe2a4450284c91d820ce41148aee8583174405486cb0581078e13382691d8600d4133826901b616d41188eb71d4a00fc11185fd0bb61564763868303c645a415b42318ab6176a01dc5010d0208c43c5403581b616d402f8015006a02c41e0803b0aa20bc615685d4807700ec53780db0b76017c01a80b1017616d4133836f079a176406385d70776147c2ac82f103ea0cfc1df8e571ff63c4c14287510e4a04bc03543298ff22f7a178c329032a27e417890f6879b017c01a83b9847a28d201dc0db0b6a228401d42ad86de0a042ba83b88077017c01a80b101b616d41e0826704d23b0c111805f006a02c400a83cd03ee38ac2ec86b3007603441568eb7049e3b1a1e6c035219e27fa1e0cb1305150efe1068260865301ec02f836f03420454050832900820b8a1ddc2230442396a1dcc59b0452051201ac0350e3220121d7c56f10ba0c3201ac26704d2017c01a918f076a3af4031c3af086d00d606d85b504d2099c02f836f002a0a0401a8ec30aa215d42cd822900061a3a01ac0db0b6a09a4133803504d2099c40290d500c610e475e43a58baa117424781aa80c7088c30289c317e21084031424f8d02093c2804035806a3ada06dc25504ce017c85280db18f23e741d2912f216e1f540c7897906f63e6c1dc85a70c1e07841fb89bb053e2e621dcc5fd14de3e6401f854f04460e4a1d2c05f074a017c852843303c20ed65ea83afa1aa20121d6c53d0bad0e9629e8b1322610e5e0c981ab0ae206dc2ed43958aa22d9406e438f808a1d121c6c20b05da052c8d2438b84ae09bc796438993b23d1a1bccf4907ee3d1a1a4c3491749059e2a086de814b059c05240dd81ba095c1368e6a868f3d1412b8f2286233d341368e7c821f01442b5822f00661504087430fa24e3fe210fc97105222b5a0b3c347160d043e3aa858505221ae202fc05f043e043c042823701760c447a48e3906f2467c7a78167015e08d48938f4507aa0e0435f8979061e3d1a1c0c375046d0de608783110daa4674008805f1ce208dc867808520e2215c1b8cb97051e2ce2188c237219e02ec087808500be087c1358311233e39740b38adf046a449c7fc854f148a1afc4bc880d20010c46134826b046e433c087805f1d8a032c0b383110c1e08d43ff436d847a2b7a1b3c60903790cbe2a88b64862b195475b43118aea) (ReplayFast.packedGroup 6 0x38fc2ba806b03e607d42ca91db05b6069c0d585bd048a04e43ee80050cf101ae0de89ac800b3d0c002804586e604b451c403d807605b4039403b805601cc02f803b018e0dec887823513fd00ee004805f06de00ac03980b1020a00ec046809b085603844c380bb006200f471c8f4f1e8e3d24017805310ca3d348938f4507aa04bc0ae403d8012017c1b7802b00e602c4082803b011a026c21580e1130e433c2fe8281018e02ec03d803104f600541378e3f1ec600bc02980450aea449c035803d012e08b43ee81b7048a1a9414a86db0aa6288a01ecf5d06de02840ac80e70036016c0ff806d034205ac19b8607007a3ce2073c20904be048c08a406b841a019c7a1872106e61d6c15340459ee608bc4ec853b20fa05d201dc02b00e6031c02f80b101760024082803106de00ec89390cf13fe08340fa819b0136011479e8e391e9e3d14096802f0a8e2d84035404580120414015805f06de01cc06380b1219e27fc0fa819b013600c41378e3f008a014c7a18f6306e604b462f87d1147101160158073001200c41378e3f0076449c7ae80330aea031c02f80b1017604141b789ff041a07d4033819b1e861c8c04d8373025a1dbc18b82e50cf6263201dc02b00e6031c02f80b101760024082807b00620dbc00a803b1c723d3c7a6822f0c022c040fa819b013600bc4328f470ba6317c7a4827301422f3402283d51e8900ee8d4802b00e6031c02f80b1001204141b7801513fe07dc0fa819b007602f40228097045a1f74122856503560af43ba40bd86de02c40fa819b03e60a0403d80150142043412f8273022a05fc62f80e7081e0f1c876403b805601cc004803104de38fc082805f06de031c05889ff03ea066c04d802f1ee608bc05d89791ec6014c10280670e3a1c9c3868793148610bc05e80e1008a025c7b581751eba08b401d87ef22ca0a843ce40bd80120414015805f06de01cc06380b100f600c400a802901d211f47b740738386002402f80bd02ce4264039805e838700240188f4b04de3db20b3c05f017a00ac00a80b1085217ec14586e701062eac0eb40bd8012041402f82810c2a02f4071c377100902f6004810500be09fc80e911d0eae059c00481050062017c00a89ff03e602f47a78f4b1e7a180c23140bd93fe07cc137803b045a1f747a182a1048a28e4156859708ad0026015805f00121d840a580e30e3203cc30780bd20ed052e88780d081c7017c004802b002a088c2a880e30bde1f5483b85b5044216ea071c2230aa2002402f832f01b72f14143400980be005406d80090aa2183c01f8bc5214a44c421940098056036c537803100be038c2f7849f029638e47a28f4d0066150411781c3013a027c020815900123bca0e1c5fd0176261c1c4414b8056036c02f803101c6052c04f81590bde127c04e80410e32095c53781bd03860d1c71a8f2b1dda150400441c38056036c02f85ef002a0dbc2da81e3093e027402082e4829717bc24f836f002a02c489790cf0a7a031c04685bb03c6070c04b814b034201b409081ad0246039c17141c38bde0dbc00a822d0ba206dc2bd82b3034e1dd2071c02b01b6017c31a849f01c603ce2ec84390866027404f81c309be429405c8041139606842dd40e3a19e083a06dc05f0056088c2a885750462036c5378031013e038c05c827f00b231e40f080f3068d08c6111805f002a00fc31a90a503c244c41da4223877e088a116c22d06922aca116c34506862b12111c02b0bb2059c04f90d31009059e1dc805e820b00c41c5810481e700c407982571e4e38d479283cb0186353a079ce391e920de406183cb138d038e2f78015216e0acc2dd814b0325036e00a80b101b60aca06ec09d0eae028206dc5ef225e10a40c985ba81a302c429e83c0811b031c0714009825e21540468793001203ca04dc0311df209bc779403993920a844d3403580f600d489a402d8dda020c08c85af17e60aa4346402b8062034436a80db0c1e0c4400a805f06de03742da802d221e078c0158e810a7e261c73a85691ce217f405d827b007208342c28e6f0fce0dcc3ae82a6807300c401680d101b600ac36a860f062239c48678e6f045a0dcc576402b8062034436a80db0c1e0c4400a805f06de03742da802d221e078c4c385fd017609b47a38f510a7e00e4838802b1c7208bc4ec40398062034436a80db0c1e0c4402f802d130e09b47a385690856433c2fe80dd1e8a026c01c8b970532059a06dc05f005a02c401886d501ba005406d803f030a083e11e89fe81b718d414540d1819600b201dcac106862e82016c0310daa00b42a880dd0b6a017c1b7803b0bde036c00a857505ba06aa039d18f076900ee01886d5072a00b602f80310daa0374016826d00e616d401d8e730ab620bc83882310bae004420080d1047205f6145885d041d03462da855b002a06dc11486a5073a0e841b7827f0582055c36e80d109b6064c24790df0b6d00ee02f8031005a09b473e80731c4a00ec8c78e6900c617f4087403b806200b41368e7d002a017c36a80dd00e6389411785b506de05b42fe81e300763a020b6c9a3100901ce018802d04da39f473c860500be38940619123138500b60398031005a017c8c786d502da183c031416d80e6017c016918f00621b5406e85b51e960ed42f780dba0ee257c0cb885d06ce083a039c031005a)))) (q (q (ReplayFast.packedGroup 6 0x7f419b82df03c602a419e80010cb2016e5cd828f1679000633c847b0002395c7fb8fef0fc63c4a000c00120123f5c80883d30ac1000600085410ad2089472c401b805a433c0158a450c16031c062800503ca005403a80fb04762b2400d805f0032016a03ac02d018e433c0158a450156182c21685fd018a29bc022800503ca005411d81ed003625e4003811500da016c10985290ace15ec0fd8157159202540f1833902ea1a8c8898075021241a446c4075841a04a423d807500023f347de81ff1ff501d67eb90110ac20d9426180f4800315042c287df0fca1c343c885dd0732396400083a880e70a3c13e84151f3d011611d802b046e01140f68007000a09bc12b802b03ce083405d90cf005a291483e80c7085617f40e78979045a025403982af049614a41c685bd17d101ce7278fa71f5a3ea4031c0330a822762022c02b008a08da02dc1ed000e079c02d833d0272176c34f81aa80b707b4003821304160bd409f4045800a433c015919f14de07b4003825703ca0054522802d0c160314063842b0136006c01d82130142016c0fc81fd00da459c0d0821902d60cdc16f80a903a601cc031815d008a059a039c137172d00ee03c80950073060c116401b83da001c00a801f00361b8c12f814700be15ec19c8ac8805b0014867802b148a079c00a82ef108900ae00281e7002a00c40168613000a295c002802b007600540f380310e860ddc145828700fe463c016843300720cb41e7403b802a079c018874303ca0aac14b402b805a005400281e70062184c0028a5701c600b401d800500ea309413f81f703ea00ac87681f3017646a48a5807280eb0014016801503ce00c43098015000a079c018802d0076309413f81f703ea00ac876826f04da01d40b69065076a3b8a03ad1a9019206fc3ee403b800a00b400a81e70062184c002801503ce00c424f81e5007644c404e403b800a00540f38031093e079404e800503ca07d400a81e70062127c109884101fe41e40fa801504be09fc0df839f017a1fdc26e8328806b19e409c402d805a005400281e700620a2c14381970f36079414b82bb0b6a0882016c02d000a00ec0f281e7002a07dc0f981f506ee08040b790b7214a065c0c780b50222042c02c80090422034c3ee9071041e03ac1bb801504c619ec0f085b3006a02441028e8b1d723b0c75b8ebb03aa014c10d803300ea1c3a131c6b7053e087622b8a3882df00140fb801503ce16d40b781e185ee08a4346416f802a00140f381f704fe0acc30d81f503c200ac87685b5005a08041bb81f30bfa00ec018836f02de211405485db035e1b742478c5f081e10c401a821d09be0246048808f12c108767528ec304c63b1a0b7c081003e16d400a884501520cdc16f821d0206176c0d786dd091e05bc0d2421d86ee1f72100c1f7007600540f3803106de02c429e80cb0b72452c4c482b3130e176c19580fb0b6d00b60028015005a08745a1837b040222a210ec015005a0874133d1311009087600281e716c900ee0f280150076127c10e814b0139087624f81f703ea078410991310555028e00a80b10516020c0eb80a300224554397821c84cb03fc0f842619f9a3f3c1e58fd084a705740988062849f3e447c783cb1f25093672e825b1c8d08e67cc825b1ff1002619886ad001108c67208f77025a3bea117c28b052e067403f914504a1043e02188188127024c149810e807300e414f82a31751089e7bc825b1f0d088e7bc82591d09088662d85da842b0a2c14b8197050e08043cd82bb18b500b62fb802c841f391c12c8e2a840b0e0c1c28ffc82f708548ed410b802a065c0c7810b02f508062ae91d0836f17bc0f68007002a173c89181e305be069c0d5857b040206dc19b41cf802a089c30940f1a33a16d412680190102176c0e785cf233a093400c8081036e296c2bd820a805703c4015821283ff187c13141e1829e084a086c10d04de09b475940eb81d6095c1368e88829f1004015c14f0055070e12d8f9907aa3e720decc2b000a0b64043825b1f421a0c7d240879cba021c80a419383260a8453b419392960a8c520417f85fa0a8c35b417583da001c00a820b0a522b240ab81e322260b7a0b3ce4b1c9a0f4c724415d9e063c1c1e98f0482b307b400381a705e60cf40d5410d9d4a09c47ec41058e8e09c43af40eb9d4a09647c6409b80fa0f1405085292176017a034c069202901ce002807304e23b0c75b8ea51d7618041ea8a5f17520c0c5ba40739cba40547ec8ff91d8a402c04383d70a820b3478c40639f2a3e3c1e98f9080bf07b4003811502460bb201ec6530db500ee041803182322ddc0eb402b848a002600a81e701d5001602f8005231e00ac0398009020a00ec1c7803104f6018c83b818f06f606f4035823912b600f41378f1b1e8a38e47a3876d0eb21e4421380e11e9100f601d807300be00148c7806320ee063c1bd806b00560024082823912b617bc8ed81bd071e00c413d8f1d1eba38fc01980511ec6157c3b687590e4a27dc033829f092e2e8a002c02b00761c64018800500be00ac004810500760a0404d803d0aea3d3c1c78f4500d6165404f803507aa3d242df90ed1fca064c5b7409b807a002402f81050502184a01ac9b9053e2e5a002c02b00761c6413780090062005402f802b020a09fc01d828106de00d404d803d223e) (q (ReplayFast.packedGroup 6 0x2ce0578271238102be76e8e2881533a9c7588e291d5203e401b409b847a079c13d815b000208ec0fb827f03ea0b54018836f01360c740d58247042603a40e686930c41026e11e808903ce09ec0ad8001047607dc0d78031013609fc0fa835d06a607940a880930192073427240a39cc609c4788409b811208f40f3827b02b6000411d81f7035e0b5403a86d8812707944204089800208f413d815b03ce00c411d81f703ea09fc044880503ce0b1c169827b02b6024c39780c90b721af40e6835f048a090c0d5821301de113422784e68127079424f9092811308f40f381e500020b5416981b50651005e24c8016810f06ac109831d01dd01d6545807480ef01dc60f812f04b238a2040cea704b23e3a03fcf9504b23aba03bce6304b23bfa03ac23d0aba09ec0ad803104ce08f42ae8b6480e719d433981aa80d31934151806782560222031c94d0546293a030c43717aa2002029ce3b04aa393201bc0530bba08943c582a3006d01764a8843a80a3094429782c4808b0b5c022401789120a8400b404782ee2982022c7fd1cc209c477c4039840e126401c403d9d5a09a479f403b8f360a1a01ccb9f05422fc200ecbd5086e061a00bc2a3136100564e282a317ed003609c8333034e19e2002c32501021002000c005000202ba002c017000a00041b7801d0aae42fc612800d0bde0054051817c802b43140238557002a288c8858575000619bc13b803d05be022c2de82790c621ac2019cafd05322e5a00ec00d002e447a00dc04310b5005e00280010aba44a4449800f0022005c00d919d227e00743078c0b0072083c019822280730004002855d002e00743078c0b1126003c00d913f00224674894825704da389c7418033842e087a00ec3810037005c00280010aba006c3078c0b06ee01aa00dc017000200142ae859f0aea03441d74017800202bc00280010aba00344498047002644a41bb806b014614f40db85da801b0004004ca4b09a500061bb800914e601140068c25000a0004086800900d2166408c83770466079400a9077052e063c03f80b700aa0844131400d80120ddc539807300130004034800506ee0114119910f001230940428a5700c6001403480010012079403a872f008a0ddc00a822d0fba097417f86da801300140008233008a005c03b8227049a014400e8c2b00d2443c05d85990232163c1bb820d0072449c063842b047200cc033871d20b600340ca800900ba006c158876d05ce0ba413e802b1f16045c19b400d80d200140008233221e0ddc0228077185600e41b880c7018a449c00b801d0b32079409f800d0142018404d403980d200042cc8119008a185200bc045000a000403b8c2b06e6095c1378d5900d208cc88783770b32079400a803b165200e406280c7085610b45cc8b9f01420dc400b8123035a00aa00bc1a1022a2df40a68017173900e612b804504de01dc6ac8005000230ac0348233221e0ddc2cc85a3085200e4101809a80ef01a400280010466443c2cc81190b1e01140f280150a8a01ec157824b0a5e16f417c8615018a031c09c80a10cf204840d0406980d2038a01ec015035e00f2039c005000208cc0f2898e80d3433c0348a44803b351412d8db4801b04fc08a80a10896003400e401b80363e6a034c005000208cc00a87430dda04642fb85f306110116002800104660114034860906ee163c53981e5002a1f5483b829700fe053a034c04506fe0014000823303ca079c00a8bc5042901160228005000208cc0f380cb219e183c5e287431489011600280010466021c0348a6f000a000411980150296467c02285990c1e163c2d184290122057c04986bf000a000404884290b46057c867823303ca0dc4130809b014201dc09f911d039a09041478073082a3e0a04dd0cf000a0004119809522ce084c02a802a812707940f3807d0b66347c873821303560e8c2ed40918322068c0674069800a00041198069010f021c304858f046e079400a87610faa053c14b4087800a000411981e5010e1c5407640878ec203cc06e4069800a000411981e5219e01142cc860f0852168c0a5919f04ae29bc00a803906e206fc8b380cf015607c463c80550056093a022c005000208cc0a5837480570904147821c80030004015823680030004015800503ca433c03a8045184a02140028a45039e08b452b8063820a0dc2022c001019600140f2907100ea433c05d802b041a291403485fd0856011410780910136024c031822312f2021a04dceb704b23e62048cec304b23e82043ceb904b23e6a022c1e7008901d639780150d7a099439440698002433c0158a450e5e00140f3822d03060116078823a805b1bd4309401b84b64002000c0010056006a006c4032175000686780bb00020114015800503ca079c1068015148a18640e789a1082241f406280c7085a00b403c82190896028400690bb04be0534125801d009e2f241268239172e2e1c5e58bd109a206ea016c00503ce000483e80450056079400a823b03da25e404d800700da02cc1268239185600b4034825b0a8e070c1668f00805b00140f3800120fa011416c81bd010e05ec0e18bce800300ac000801b8e2a29ca000c02d018e433c05d802b14de011400281e5041a005452285fd0156182c63c801b033201e410c844b0142051c1c3800d04be013c11d897903f2) (ReplayFast.packedGroup 6 0x17c058912f221e261c0a180e1046607d43108c230026011c3c387490ac1004e3d183a10022004c028896705c204e43118461091619e202fc0cb085a10ac00a860f0822015c2dc805f1c5a0554042c1331845017e00a83710b1e1664000823314ae017c5c983ab0032049c16a802b05a6029202fc05f010a026c4bd405f8002046419a809b12f6017c2db84b90656122c22f8077149a173451c40a58c4225ec23a84450785026e2e3802a8103467400291f5015a045203fcb450522271202cc15b0526016202fc08100fe0fac1f68eb280b3056c14788da809f013c7cb82551e85013e13581e8805f41cc03d834d049500b609f80a0802b00bc00a802d02c2013c1528613010617a40f0404f805e030c00ac04f005a0054223404f805e013c01680150002135c11d823d20f60d6408e837d013616bc2d9818f0862103c694908d18bd013e016801514e500b6017804f037e0054000907906a20164016805f0b7204d456f8001111e0b54063802e80bf013c0009079002a05cc0528a570e2e016a02cc04f00020d740179079037e02ac00a805f019616e4397889100ae1af42168ac900b20294169855d0e62176c2d88adf04760bb413b85c680bf0004027835d037e00bc00a8095012e05a456481810152224c11d805f018a026a054c04f20f2029600a836c8137185c4c181d080af06440d180c8809f46a4027801515bd014e0348ac900ea0cca027c001002a00bc054823b03da076c027800700d20d643cc86130dae1b4c36785d10b9e055c09c81ab00e60c74105800f20e211dc02d404f800200bc05d80bf019616e4397842b085a033c00083530476135c00a8ac9009e082c11e809b023a16d4199404f80020d4c564823b0696076c26b820d002a003c027801920e24674558833306e21ab43578075023a13a4052853b00ae014c1128f58817f000400a802f017e033e11e82d5018f05ec061c1190c2502fe1a984d7233e08f4021811d0f6a16c41994069a3520d7a017c02f017e0054000907b2352115411e84d7004e40dc8468068818325fc067402f818602fc00a800106b20d2c2ec80c108aa083411e80a904760b546948301018e295c017868713260622068c81105460a4c4a240cf93360a4459140c7818e070477440c784b209c47d640c38002030449480be818346a405fc015148902f608c81388147307c12d91c080e30d8413588f680cf031c0628114803f21cc14d8066802b007c852801500e217bc897806b20f6028a038c01509a646a4038409b8dca0c8c17d404d809a0a6c14e8956803f026c05e8185003e005488f84d2817b026c38a91a9013701c400f911e811f0ec48364071802a27fa026c9430546282a018c5ef04f6056c1b782290271007e00080050b6a00541b7804d06a61b3c1ac8401003200c41868b650f32007c28f809b0f3500c613d815b06de17bc2e8803112bd007e000835308020044449801f003243b400286cf0dae12d41ae86d30b6a09ec0ad836f0f321e6c09c815704120bcc33b80730ce60b842ad845908de0d8a026c5b5047e00541b78001066a17642ed8ac90bde15742ac804d23520d2c1ab907b0c2e10044af841112c60d04281837d035201c40478977152a2c1418f8ae6811f02f405f9141011e1a5434c8139151a0bcc3608164817f2a4c3bb8ae4817b25743bb896c80e3000419a8a9915d625f40388b09163a05040dc404d809a0054035404d959217640008005002a0dbc887804d0137046c08f404d8b6a176c2ae85030bb226242da804d04f6056c124404d802a2082018c13902ae01cc1044015802a00c485b818f06fa013202bc25504d23a4474b83d31d19013600a911f002a00c43ea81f7216e015c05a819d032e44bc2f7827b02b60dbc00084d701361b5c36981d306ba027c18e80a901de0444109804d08e644f2054c2d30479026e00080150062026c897835f015242a402440a98062429400a912f0bde028e2188616813b03040618e2504aa389a04dc015223e005401887d503ee42dc02b80b5032e09ec0ad8001047a157416380bd042501d62d886a90355014606a80508063000400a823d006201d404cc0a7000101d688f855d0b6a09ec0ad85ef06de1b3c09c82290da61b5c16983530476412c0fb82b3063a123c23985c880630054018911e806f262c2dd402f814602a42c1802f04e2152c01b4031847a079c5b9401784f6056c1b78243064e00a409c80ef0892113433c4015847a005403a827b02b6000416981e703ca41e401882d5226241bc0cb80b522861a4c00b8435013a035a03ac01500ea08f413d815b00020b4c0f381e500620b5415c913120de063c05a809906fa41bc8a19131013502f616183330d5a06aa01bcfe31fc2395401b8fea802b0054000823d014f0b4c09d4093826604c471940899dba04c471140158112000411e82d50d2641ec8d48014805f39447ed8fe11fbe3a9c017843c802b0054031849914fa2fc2044c001011209ec0ad823d057207941698075012604ec000835d20e60b54169809b8d2605fc05e40178326005c1894093800208f411d827f04f6056c0f3803103ca0b4c049914b093e02fa049c001047a08ec13f808906a643b413d815b03ce00c404d80a703ce09ec0ad81f7035e0d741b780930fda41b462f84870271029e0f381e50f46029a05ec1cb14a2))) (q (q (ReplayFast.packedGroup 6 0x24a4009c0130036001c5bd843480a3127c20e813a8027006c0094041805e0054119804102321e04145404f86ae043a020c01500020b4c017811904660a2c8a1801b000e064c0068007002a0004169811904660a2c05a828712ce02dc0ce879706de0584021810f00b60b1c1a8805501de0ecc05e831d0a5219e44b78434805f001c00d80ed206e03440178051005e006c00380ed206e00d4068402f8036001c076802f206e034400a859720f216440008041046a014c20e82c9003226bc1054041800e058400082d50dd630b403e868f08361bb42e08228805f001c00d80ed002a00bc0208235038e0da485690db00bd010604c802f805e001c00d80d100a2006c00380d1005e00d600082d3001900be003801b0312001c00d80ed06d20054000802f01a2071c09d90ad21b60b4c020402f800e0054000802f0466014c20e807b00e204cc027402f800e006c0768001046a00d4021802e806b001c00d80ed000208d416982c70146036418580c08037006c01a907b002a1664003800100ba019c0348235184607cc182829f16f62e6a034c23305a6450c83b406780ba005401a801b20f616640038067046a308c0f9826280cf006c00082d300ba41ec0068046803700d400d9099082240dc00a85950b1e16641be907911be06340c78233216e01747168c230c4208fc0038161000216dc099848d13e229340d5824514660d643bb8a5280bb101c00dc01b16f6001c024401b80360004023800d05a601460428e2c803700d400a85990232001c000849f083a04ec00a8599006a006c00080070232127c20e8053008f001c51c829f1299006e00380150b32046400d8035800e10fc02c8035008e001c00082d320f200341db4035806a016201fc00700a200fc24c807e807f001c01f4059808e38b40428050806b295c01a400d801a02ca01ac00105aa005416980330b3241ec4318001002a1654169803304660b1c06c82d506b20df40c5907b06d2166408c858f000e058427484ad09d609e48a6805700690146003894d0522284a023c407006500fe4e08291168100ce0038a72804b001c04f400b8aa2440c4a38369007d001e0128051030a002c00389fe8017009400a800b0c1e032a005c051016200948a580510016001c00a91a90b2617bc887857f01620dbc01280010d7a0164337910b060e308a005c02500a200548878575000e16842ab8555008e25948d485ef019638b4215862f0066002c3a44051800e46a456f403f819a0b448334025a3520144058836f000e009400a8001007e01740df809502d2025c034828b221e019a034c57500da039a01fc0b10aa214f42b7828b2262288c0898031007d01760288007002a000402e89fe80cf020c60d405d86de44bc88785ef022601ec2ba91a50412426409c827705ea25943b1806680b31634045814506bd01460038ade8073005486080388083017c11a400d811209c40494007a3520034438805d00b200340e2800100d201040b982d3046a07b4003805103ea02c40cd80df226200a437680830232075c1ad807921c61a3a028c00d0002005403482d3046a15d402840698276003202fc57505d901760068871001a06cc062805d06de44bc887808d027501760008015001a029c2c7805080af0c6c18e847480a31fa40e2909f21b608d40cf82ec805715444a487c90d9e0522006c02b002a154400683ad00a100ae0158015001a014402b8e2d184604cc1034057816208cc8c787ec805700ac02880b1001a015c0e690d1121e081c000801502f21b8c8d2805b0b220dbc11a805303e6010410c81a501ca049202bc01500a202c41b7800d00ba10bc852918f011a08cc02b405d802a00ac2cb859100a2003402c87570dc6469402d82070eae014c02083f301ba152407b405b84661d84109405780a6081a015c05102321d0c89880b106de00ac046801503ee08cc006800100de166c1d98553094100ae015805080a70b3c1358093238101460068a44807301c4027812d00b900ae0f5800d002700e431f400d802a014430785a30026449c0158599023200046078235001a06fc04a817902e61d5c0558081156205541b882cf04aa094a006c60f085202442d1815f0b2a163c2cc8057001a16ec03491310392173c0ef80730279003603a835316e6014c15a800c80af16542c7805700d207241e6405780ea015c09e4051a3a60054009802b0b1e16640008c0f046a07b40038051037e025c04a8169015601b45c985b7037e07b400384ed036202c41054051a3a600542cc85b7002a004c8d2800100a201a42cc81190c2a0314607825d005608d40f6800702721b8c8e9858f091e19dc162820b225e0cfc34d82e080af09d433b820b048a44ba028c013005600048e980150b3204642ca858f046a16dc1a891a50fa60dac567820b225e09140898275027100b603a848e8057004c0008043005610b48ea81cd0122168c0bc802c8057017c00a860f0026449c2cc811904661d0c0aa800105a6010c16a820d00ae014423d81270056016c0bc80a100f6307c12d85791efe3f8c147855e80bf00542cc811904661d0c000859500260b1c21482d503b2449c30a919f00b605e436b805280b70004169847900b5015e893842b1726469438b862080a300542cc85b6802700542cc81190b2a163c00080cb0b72015c307842b085a) (ReplayFast.packedGroup 5 0x253c0ac8064800b003c0198005228642da007c00700d600cc0038015001a00243078599000a1f5411981f3030e2a1c04e86b6800b000400a800702c20024019800f000a163c2a885b503560dbc304831b034e0b82002c60906de15442c785b50356069c00285990466012c82e803b20ee08bc0ce80b7002d004604480ae801f001c007806a80070dbc30485510b6a00644b38327002200ec00d90c50aea288c001815905c100661b7855100620774884400f8066003400480150c1e001c2cc800f00321f540c381f3013a0c145434019802a001c0b080090066163c2a885b503560dbc30480570091004e1b786090c1e15444ad80b9081600b4080400f802a163c019836f001218242a8800702c20004119803b0f2e41dc3ea824504860c840ce80b7010d0036203800700d6002400a8609000e00040068051006500360008015000e0024019800d0c12127c20e8599046a07cc0078263008e307c12a82ce801f000400a800700121824019800d093e10741b7858f0aa205842da840103560c8418d82e0801b08cc02180370fa900260049037008900260068009008a0064009836f001e00340038161002a000483d85ef0b26163400f888f1c5a0b2c4b189670272308c3368133045628241aa8a06803f0df4013818f221641da00dc25112be15d44b14019801e006400680451c5a41ec611822b1041006600a800d00020114163907b0026003c0038035009a0df40c7907722164234003801e80270034146800f002600d44474013802a001c006896900020164862834b03dd003e027800d000e000400a802f0026006c1be800f009a063c1b7801900f61d8401c8289059226ba027c00d000e000400a802f0026006c1be800f009a4304027400f831e05842c9858d0bde42dc83b82cb02e2003c4a7401b8026005400690c1000e0004186801b0bde127c027c41d00a50116003800d00d500be08c8015001a430400380010026127c20e80530e2a006e00d829f0536280a00dc00712960a644a14013801a001c38a8968801b006c0038045001a013c44780150026165c2c8802f06de006c003805520f60df4030818f0bf2463c0fa80030d1e19a43368b6f011d015600d8040809f101c003801b0326000400a8013000e00bc00685970b220584029841d02e6127c1b185f301ed0036003801b009e0004169800d00c5013e0178001002a08cc00d8007009e0102009c01b000e004c022d0371009004e009907b00aa006c0038193006a308c0038193062600043428131008a058a02ac001000e004c00d87c50083001c40240138082015400080130036001c017834b0b5a018202ac001000e)) (q (ReplayFast.packedGroup 4 0xb2418c85d5135e16cc694840e8027000c003801c8023000c00380d1059e095460f8131026638c2007c003008100360028009002a08cc001855101b6001400480150466000c2a8800701a203b41be9079031a008c060802500020b4c008807704b208c417482c702623bf2002c009002a0cbc001c005206e000a002c00d000e0014001837d031e42dc223400d800a0054001837d031e42dc83d8599007d001600680090b6a000c1b480150c121544003816106fa06340c790770aea06ac0d3800500e60bea002c003001a0df40e380150002001c0b08009031e41dc2ba818d0aa216d40d5800f000a006a007c01520ee15d4001907b06d20024304800702c21664009832b0b6d00360048001000600542a8915b000b0d3c5b94003800e01ac004800100060b4c019800d002a183c0038599000a42dc3ea818703e62a1c04e81530d6d00160048015000a001c0b080330b1e15442da81ab00260dbc304831d06760004001859905a608d40fa80010012005400180330c1e001c0b08109020603f4083802904860d7c36b850711b1001600a80330002166400182d3046a07b40f980090002000c169800d002a183c0038335008e098c01e8e45134a27140108994800700cc00480150c12154400381610002001400190b70faa067405b85751446) (ReplayFast.packedGroup 2 0x2800d000e000c00080150012002c186845506fa063c83786ed12021b4c347400d801a40dc007400d800600240008005001e0df40c7800d20de0d64480400d802a000c004800d001e00041b4802b046a0df40c7907b20f200140128013002a000c0048551000e0584000801106b2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26327 : (runProg 6 (evenMask 217) (s26327,get4 s26327 0) p26327).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2466 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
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
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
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
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4685 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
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
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6701 := (m.poolC false [51, 53] [30] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h24 h36 h42 h44 h68 h86 h88 h90 h92 h100 h102 h108 h128
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s26327 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3868,Z7703,(R u1 Z3 1)⟩,⟨Z961,Z4924,Z961,Z961⟩,⟨Z2002,(R (R Z5796 u42 42) u102 102),Z2002,Z2002⟩,⟨(R u24 Z2872 24),Z6662,(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u65 Z237 65),Z4168,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1168,Z5050,Z1168,Z1168⟩,⟨(R u44 Z2193 44),(R Z6020 u68 68),(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R u44 Z3085 44),Z6916,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨Z496,(R (R Z4593 u42 42) u102 102),Z496,Z496⟩,⟨Z1399,(R (R Z5274 u36 36) u100 100),Z1399,Z1399⟩,⟨(R u44 Z2466 44),Z6196,(R u44 Z2466 44),(R u44 Z2466 44)⟩,⟨(R u63 Z3269 63),Z7071,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z721,Z4801,Z721,Z721⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5659,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2668 u36 36),(R Z6452 u92 92),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3616,Z7343,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3990,Z7744,(R u65 Z29 65)⟩,⟨(R u24 Z982 24),Z4979,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2045,(R Z5816 u102 102),Z2045,Z2045⟩,⟨(R u49 Z2932 49),Z6712,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4354,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1197 22) 24),(R Z5093 u102 102),(R u24 (R u22 Z1197 22) 24),(R u24 (R u22 Z1197 22) 24)⟩,⟨Z2303,Z6062,Z2303,Z2303⟩,⟨(R u127 Z3152 127),Z6962,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4672 u42 42),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1478,Z5439,Z1478,Z1478⟩,⟨(R u113 Z2526 113),Z6242,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,Z7191,Z3353,Z3353⟩⟩,⟨⟨(R u79 Z753 79),Z4845,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R (R Z5714 u36 36) u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R Z2697 u100 100),Z6494,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3666,Z7441,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4037,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1025 22),Z5009,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R Z2107 u42 42),Z5860,(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6764 u68 68),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u24 Z369 24),Z4496,(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1274,(R (R Z5154 u36 36) u100 100),Z1274,Z1274⟩,⟨Z2356,Z6106,Z2356,Z2356⟩,⟨Z3197,Z6988,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z621 15),Z4733,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1510,(R (R Z5469 u36 36) u100 100),Z1510,Z1510⟩,⟨(R u49 Z2544 49),Z6300,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3460,(R Z7235 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z787 79),(R (R Z4864 u36 36) u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1918 u102 102),Z5750,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨Z2750,Z6544,Z2750,Z2750⟩,⟨Z3737,Z7588,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),(R Z4096 u42 42),(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u22 Z1083 22),(R Z5027 u102 102),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨Z2170,(R Z5966 u68 68),Z2170,Z2170⟩,⟨Z3012,Z6884,Z3012,Z3012⟩⟩,⟨⟨(R u65 Z437 65),Z4548,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R u90 Z1338 90) u92 92),Z5245,(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2393,Z6148,Z2393,Z2393⟩,⟨(R u63 Z3238 63),Z7018,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z694,(R (R Z4758 u36 36) u100 100),Z694,Z694⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5589 u102 102),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2576 113),(R Z6402 u92 92),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3555,Z7259,Z3555,Z3555⟩⟩,⟨⟨Z864,Z4899,Z864,Z864⟩,⟨Z1936,(R (R (R Z5772 u36 36) u42 42) u100 100),Z1936,Z1936⟩,⟨(R u63 Z2814 63),Z6596,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3794,(R Z7650 u92 92),Z3794,Z3794⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3878,Z7709,(R u1 Z9 1)⟩,⟨Z967,Z4933,Z967,Z967⟩,⟨Z2024,(R (R Z5801 u42 42) u102 102),Z2024,Z2024⟩,⟨Z2886,Z6670,Z2886,Z2886⟩⟩,⟨⟨Z256,Z4182,Z256,Z256⟩,⟨(R Z1179 u88 88),Z5054,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2236 u108 108),Z6032,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3099,(R Z6934 u92 92),Z3099,Z3099⟩⟩,⟨⟨(R u90 Z501 90),(R Z4608 u102 102),(R u90 Z501 90),(R u90 Z501 90)⟩,⟨Z1403,(R Z5284 u102 102),Z1403,Z1403⟩,⟨(R (R Z2503 u108 108) u128 128),Z6204,(R (R Z2503 u108 108) u128 128),(R (R Z2503 u108 108) u128 128)⟩,⟨(R u63 Z3274 63),Z7080,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4805,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5670 u36 36) u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2672 u36 36),(R Z6460 u92 92),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3632,Z7395,Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4004,Z7764,(R u65 Z34 65)⟩,⟨Z986,Z4987,Z986,Z986⟩,⟨Z2065,Z5833,Z2065,Z2065⟩,⟨(R u113 Z2947 113),(R (R Z6719 u68 68) u92 92),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u15 Z318 15),Z4428,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨Z1235,Z5099,Z1235,Z1235⟩,⟨Z2319,Z6070,Z2319,Z2319⟩,⟨(R u127 Z3163 127),(R Z6973 u92 92),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z562,Z4685,Z562,Z562⟩,⟨Z1490,(R (R Z5454 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u113 Z2530 113),Z6250,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3380,Z7195,Z3380,Z3380⟩⟩,⟨⟨Z758,Z4851,Z758,Z758⟩,⟨(R Z1789 u36 36),(R Z5722 u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2712 49),Z6500,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3682,Z7459,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4044,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1069,(R (R (R Z5014 u36 36) u42 42) u100 100),Z1069,Z1069⟩,⟨Z2113,Z5867,Z2113,Z2113⟩,⟨Z2997,(R Z6783 u68 68),Z2997,Z2997⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),Z4508,(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1320 90),(R Z5160 u102 102),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2363,Z6120,Z2363,Z2363⟩,⟨Z3203,Z6992,Z3203,Z3203⟩⟩,⟨⟨(R u79 Z646 79),Z4739,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u22 Z1520 22),(R Z5477 u102 102),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u49 Z2548 49),Z6310,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,Z7240,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z791 79),(R Z4873 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1923,(R (R (R Z5756 u36 36) u100 100) u102 102),Z1923,Z1923⟩,⟨(R u22 Z2769 22),Z6560,(R u22 Z2769 22),(R u22 Z2769 22)⟩,⟨Z3756,Z7604,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z4108,(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R u24 (R u22 Z1088 22) 24),Z5034,(R u24 (R u22 Z1088 22) 24),(R u24 (R u22 Z1088 22) 24)⟩,⟨Z2180,(R (R Z5982 u68 68) u92 92),Z2180,Z2180⟩,⟨(R u127 Z3045 127),Z6901,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R Z4564 u36 36) u42 42) u100 100),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1343,Z5255,Z1343,Z1343⟩,⟨(R Z2398 u102 102),Z6164,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3255 127),Z7034,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z705,Z4769,Z705,Z705⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5603,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2597 49),Z6414,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3575,Z7268,Z3575,Z3575⟩⟩,⟨⟨(R u90 Z910 90),Z4903,(R u90 Z910 90),(R u90 Z910 90)⟩,⟨Z1940,(R (R Z5777 u36 36) u100 100),Z1940,Z1940⟩,⟨(R u127 Z2834 127),Z6608,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3813,(R Z7671 u92 92),Z3813,Z3813⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3882,Z7727,(R u65 Z20 65)⟩,⟨Z972,Z4955,Z972,Z972⟩,⟨Z2030,(R Z5807 u102 102),Z2030,Z2030⟩,⟨(R Z2906 u128 128),Z6700,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u22 Z267 22),Z4326,(R u22 Z267 22),(R u22 Z267 22)⟩,⟨(R u24 (R u22 Z1185 22) 24),(R (R Z5063 u36 36) u100 100),(R u24 (R u22 Z1185 22) 24),(R u24 (R u22 Z1185 22) 24)⟩,⟨Z2241,Z6040,Z2241,Z2241⟩,⟨(R (R (R Z3122 u92 92) u108 108) u128 128),Z6938,(R (R (R Z3122 u92 92) u108 108) u128 128),(R (R (R Z3122 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z512,(R Z4620 u102 102),Z512,Z512⟩,⟨Z1413,Z5301,Z1413,Z1413⟩,⟨(R u49 Z2510 49),Z6220,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R Z7116 u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),Z4811,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,Z5702,Z1712,Z1712⟩,⟨Z2682,(R Z6472 u92 92),Z2682,Z2682⟩,⟨Z3639,(R Z7426 u92 92),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4012 u36 36) u100 100),Z7806,(R u1 Z38 1)⟩,⟨Z990,Z4991,Z990,Z990⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5843 u42 42),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2956 113),(R Z6733 u68 68),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z334 79),Z4464,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1259 u26 26),Z5137,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2342,Z6088,Z2342,Z2342⟩,⟨Z3175,(R Z6979 u92 92),Z3175,Z3175⟩⟩,⟨⟨(R u44 Z581 44),Z4704,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1497,Z5459,Z1497,Z1497⟩,⟨(R u113 Z2535 113),Z6272,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,Z7217,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z762 15),Z4855,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1815 u100 100),(R Z5734 u42 42),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2731 113),Z6522,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3690,(R Z7567 u92 92),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4072,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1074 u86 86),(R (R Z5019 u36 36) u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2130,Z5871,Z2130,Z2130⟩,⟨Z3003,(R (R Z6819 u68 68) u92 92),Z3003,Z3003⟩⟩,⟨⟨(R (R Z405 u68 68) u88 88),Z4522,(R (R Z405 u68 68) u88 88),(R (R Z405 u68 68) u88 88)⟩,⟨(R u90 Z1324 90),Z5187,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2377,Z6128,Z2377,Z2377⟩,⟨Z3220,Z6997,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z657 79),Z4743,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u90 Z1532 90),(R Z5491 u42 42),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2568 113),Z6320,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3495,Z7247,Z3495,Z3495⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4881,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1928,(R (R (R Z5760 u36 36) u100 100) u102 102),Z1928,Z1928⟩,⟨Z2790,Z6568,Z2790,Z2790⟩,⟨Z3762,(R Z7636 u92 92),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4130,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 (R u22 Z1092 22) 24),(R Z5038 u42 42),(R u24 (R u22 Z1092 22) 24),(R u24 (R u22 Z1092 22) 24)⟩,⟨(R Z2184 u108 108),(R Z5992 u68 68),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u127 Z3056 127),Z6906,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z459,(R (R Z4576 u36 36) u100 100),Z459,Z459⟩,⟨Z1381,Z5260,Z1381,Z1381⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6174,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7041 u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z711,(R (R Z4774 u36 36) u100 100),Z711,Z711⟩,⟨Z1606,(R (R Z5614 u36 36) u100 100),Z1606,Z1606⟩,⟨(R u113 Z2622 113),Z6436,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3586,Z7288,Z3586,Z3586⟩⟩,⟨⟨Z941,(R (R Z4911 u36 36) u100 100),Z941,Z941⟩,⟨Z1944,(R (R Z5783 u36 36) u100 100),Z1944,Z1944⟩,⟨(R u127 Z2846 127),Z6624,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3842,Z7689,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3886,Z7733,(R u65 Z24 65)⟩,⟨(R u24 Z977 24),Z4962,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2038,(R Z5811 u102 102),Z2038,Z2038⟩,⟨(R (R Z2911 u88 88) u128 128),Z6704,(R (R Z2911 u88 88) u128 128),(R (R Z2911 u88 88) u128 128)⟩⟩,⟨⟨(R Z294 u86 86),(R Z4336 u102 102),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u24 (R u22 Z1193 22) 24),Z5072,(R u24 (R u22 Z1193 22) 24),(R u24 (R u22 Z1193 22) 24)⟩,⟨(R u44 Z2261 44),Z6052,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u63 Z3128 63),Z6943,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z543 79),Z4648,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z1447,Z5310,Z1447,Z1447⟩,⟨(R u49 Z2518 49),Z6228,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,Z7126,Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),Z4834,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R Z5709 u36 36) u100 100),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨Z2691,(R Z6486 u92 92),Z2691,Z2691⟩,⟨Z3649,Z7434,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4028,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1019 u68 68) u88 88),(R (R Z5002 u36 36) u100 100),(R (R Z1019 u68 68) u88 88),(R (R Z1019 u68 68) u88 88)⟩,⟨(R (R Z2082 u100 100) u102 102),(R Z5848 u42 42),(R (R Z2082 u100 100) u102 102),(R (R Z2082 u100 100) u102 102)⟩,⟨(R Z2986 u42 42),(R Z6753 u68 68),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4478 u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u90 Z1265 90),Z5146,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2348,Z6098,Z2348,Z2348⟩,⟨Z3190,Z6983,Z3190,Z3190⟩⟩,⟨⟨(R (R Z614 u92 92) u108 108),Z4716,(R (R Z614 u92 92) u108 108),(R (R Z614 u92 92) u108 108)⟩,⟨Z1503,(R (R (R Z5464 u36 36) u100 100) u102 102),Z1503,Z1503⟩,⟨(R u113 Z2540 113),Z6288,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,Z7225,Z3452,Z3452⟩⟩,⟨⟨(R u15 Z767 15),(R (R (R Z4859 u36 36) u100 100) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1886,Z5744,Z1886,Z1886⟩,⟨(R u113 Z2739 113),Z6532,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3706,(R Z7572 u92 92),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4084 u36 36) u100 100),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u24 (R u22 Z1079 22) 24),(R Z5023 u102 102),(R u24 (R u22 Z1079 22) 24),(R u24 (R u22 Z1079 22) 24)⟩,⟨Z2135,(R Z5954 u68 68),Z2135,Z2135⟩,⟨(R u90 Z3007 90),(R Z6830 u68 68),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u1 Z424 1),Z4540,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1334 90),Z5219,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨Z2384,Z6136,Z2384,Z2384⟩,⟨(R Z3224 u128 128),Z7009,(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z671,Z4749,Z671,Z671⟩,⟨(R u90 Z1539 90),Z5503,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2572 113),Z6342,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3505,Z7253,Z3505,Z3505⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4892,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1932,(R (R (R Z5768 u36 36) u42 42) u100 100),Z1932,Z1932⟩,⟨(R (R Z2803 u86 86) u102 102),Z6588,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3767,(R Z7641 u92 92),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4146,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u22 Z1096 22),Z5044,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R Z2188 u108 108),(R Z6006 u68 68),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3068,Z6910,Z3068,Z3068⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R Z4584 u36 36) u100 100),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R Z1389 u92 92),Z5266,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6186 u92 92),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3265 63),Z7051,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z717,Z4781,Z717,Z717⟩,⟨(R (R Z1655 u92 92) u128 128),Z5647,(R (R Z1655 u92 92) u128 128),(R (R Z1655 u92 92) u128 128)⟩,⟨(R u113 Z2633 113),Z6444,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3596,Z7296,Z3596,Z3596⟩⟩,⟨⟨Z951,Z4916,Z951,Z951⟩,⟨Z1989,(R (R Z5789 u42 42) u102 102),Z1989,Z1989⟩,⟨(R u127 Z2852 127),Z6640,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3849,Z7695,Z3849,Z3849⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3873,Z7704,(R u1 Z4 1)⟩,⟨Z964,Z4926,Z964,Z964⟩,⟨Z2004,(R (R Z5797 u42 42) u102 102),Z2004,Z2004⟩,⟨(R u24 Z2875 24),Z6664,(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u65 Z238 65),Z4172,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1171,Z5051,Z1171,Z1171⟩,⟨(R u44 Z2197 44),(R Z6022 u68 68),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨Z3086,Z6917,Z3086,Z3086⟩⟩,⟨⟨(R u90 Z497 90),(R (R Z4596 u42 42) u102 102),(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1400,(R (R Z5275 u36 36) u100 100),Z1400,Z1400⟩,⟨(R u44 Z2467 44),Z6198,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨(R u63 Z3270 63),Z7072,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z722,Z4802,Z722,Z722⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5660,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2669,(R Z6454 u92 92),Z2669,Z2669⟩,⟨Z3618,Z7346,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3992,Z7746,(R u65 Z30 65)⟩,⟨(R u24 Z983 24),Z4980,(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2050,Z5824,Z2050,Z2050⟩,⟨(R u113 Z2940 113),(R Z6713 u68 68),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4356,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1198 22) 24),Z5094,(R u24 (R u22 Z1198 22) 24),(R u24 (R u22 Z1198 22) 24)⟩,⟨Z2304,Z6064,Z2304,Z2304⟩,⟨(R u127 Z3153 127),Z6970,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4676,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1480,Z5440,Z1480,Z1480⟩,⟨(R u113 Z2527 113),Z6244,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3355,Z7192,Z3355,Z3355⟩⟩,⟨⟨(R u79 Z754 79),Z4847,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R Z1763 u102 102),(R (R Z5715 u36 36) u100 100),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨Z2700,Z6496,Z2700,Z2700⟩,⟨Z3668,Z7442,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4038,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1063,Z5010,Z1063,Z1063⟩,⟨(R Z2108 u42 42),Z5863,(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨Z2992,(R Z6777 u68 68),Z2992,Z2992⟩⟩,⟨⟨(R u24 Z372 24),Z4498,(R u24 Z372 24),(R u24 Z372 24)⟩,⟨Z1280,(R (R Z5155 u36 36) u100 100),Z1280,Z1280⟩,⟨Z2357,Z6108,Z2357,Z2357⟩,⟨Z3198,Z6989,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z622 15),Z4734,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u22 Z1514 22),(R (R Z5470 u36 36) u100 100),(R u22 Z1514 22),(R u22 Z1514 22)⟩,⟨(R u49 Z2545 49),(R Z6302 u92 92),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3462,(R Z7236 u92 92),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z788 79),(R (R Z4865 u36 36) u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1919 u102 102),Z5751,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2753,Z6548,Z2753,Z2753⟩,⟨Z3738,Z7591,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z162,Z4098,Z162,Z162⟩,⟨(R u22 Z1084 22),(R Z5028 u102 102),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨Z2171,(R Z5968 u68 68),Z2171,Z2171⟩,⟨Z3018,(R Z6889 u92 92),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z440 65),Z4550,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1339 90),Z5247,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R Z2395 u102 102),Z6156,(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3247 63),Z7020,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z695,Z4764,Z695,Z695⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5596,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2577 113),Z6408,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3559,Z7263,Z3559,Z3559⟩⟩,⟨⟨(R Z888 u26 26),Z4900,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1937,(R (R Z5774 u36 36) u100 100),Z1937,Z1937⟩,⟨(R u63 Z2815 63),Z6598,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3797,(R Z7658 u92 92),Z3797,Z3797⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3879,Z7710,(R u1 Z12 1)⟩,⟨Z969,Z4934,Z969,Z969⟩,⟨Z2027,(R Z5802 u102 102),Z2027,Z2027⟩,⟨Z2888,Z6672,Z2888,Z2888⟩⟩,⟨⟨(R u22 Z261 22),Z4184,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨(R Z1180 u88 88),Z5056,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2237 u108 108),Z6034,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3118 u108 108) u128 128),Z6935,(R (R Z3118 u108 108) u128 128),(R (R Z3118 u108 108) u128 128)⟩⟩,⟨⟨(R u90 Z502 90),(R Z4612 u102 102),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1404,Z5289,Z1404,Z1404⟩,⟨(R Z2504 u128 128),Z6210,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3317,(R Z7095 u92 92),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z742 79),Z4808,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5678 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R Z2673 u36 36),(R Z6462 u92 92),(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3633,Z7412,Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z35,Z4006,Z7766,Z35⟩,⟨(R u24 Z987 24),Z4988,(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2066,Z5835,Z2066,Z2066⟩,⟨(R u113 Z2952 113),(R Z6720 u68 68),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4432 u36 36) u100 100),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1248,Z5125,Z1248,Z1248⟩,⟨Z2321,Z6072,Z2321,Z2321⟩,⟨(R u127 Z3164 127),(R Z6974 u92 92),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z565,Z4688,Z565,Z565⟩,⟨Z1494,(R Z5455 u102 102),Z1494,Z1494⟩,⟨(R u113 Z2531 113),Z6254,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3403,Z7199,Z3403,Z3403⟩⟩,⟨⟨(R u15 Z759 15),(R Z4852 u42 42),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1812 u100 100),(R Z5724 u102 102),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u49 Z2717 49),Z6504,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3684,Z7466,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4050,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1070 u86 86),(R (R Z5015 u36 36) u100 100),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2115,Z5868,Z2115,Z2115⟩,⟨(R u90 Z2998 90),(R Z6785 u68 68),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R (R Z402 u68 68) u88 88),(R (R Z4514 u36 36) u100 100),(R (R Z402 u68 68) u88 88),(R (R Z402 u68 68) u88 88)⟩,⟨(R u90 Z1321 90),(R Z5163 u102 102),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2364,(R Z6122 u92 92),Z2364,Z2364⟩,⟨Z3208,Z6993,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z647 79),Z4740,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1527 90),(R Z5478 u102 102),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2549 49),Z6312,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,Z7241,Z3488,Z3488⟩⟩,⟨⟨(R u79 Z792 79),(R Z4874 u102 102),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1925,(R (R (R Z5757 u36 36) u100 100) u102 102),Z1925,Z1925⟩,⟨(R u22 Z2773 22),Z6562,(R u22 Z2773 22),(R u22 Z2773 22)⟩,⟨Z3758,Z7611,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4112,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 (R u22 Z1089 22) 24),Z5035,(R u24 (R u22 Z1089 22) 24),(R u24 (R u22 Z1089 22) 24)⟩,⟨Z2181,(R (R Z5984 u68 68) u92 92),Z2181,Z2181⟩,⟨(R u127 Z3049 127),Z6902,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z4568 u36 36) u100 100),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1364,Z5257,Z1364,Z1364⟩,⟨(R Z2400 u102 102),Z6168,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u127 Z3256 127),Z7036,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z706,Z4771,Z706,Z706⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5604,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2598 49),Z6416,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3578,Z7270,Z3578,Z3578⟩⟩,⟨⟨(R Z913 u86 86),Z4906,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z1941,(R (R Z5779 u36 36) u100 100),Z1941,Z1941⟩,⟨(R u127 Z2837 127),Z6616,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3823,(R Z7685 u92 92),Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3883,Z7728,(R u65 Z21 65)⟩,⟨Z974,(R (R Z4956 u36 36) u100 100),Z974,Z974⟩,⟨Z2032,(R Z5808 u102 102),Z2032,Z2032⟩,⟨(R (R Z2907 u88 88) u128 128),Z6701,(R (R Z2907 u88 88) u128 128),(R (R Z2907 u88 88) u128 128)⟩⟩,⟨⟨Z269,Z4328,Z269,Z269⟩,⟨(R u24 (R u22 Z1186 22) 24),(R Z5064 u102 102),(R u24 (R u22 Z1186 22) 24),(R u24 (R u22 Z1186 22) 24)⟩,⟨(R u44 Z2248 44),Z6042,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R (R (R Z3123 u92 92) u108 108) u128 128),Z6939,(R (R (R Z3123 u92 92) u108 108) u128 128),(R (R (R Z3123 u92 92) u108 108) u128 128)⟩⟩,⟨⟨(R u15 Z518 15),Z4628,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1414,Z5307,Z1414,Z1414⟩,⟨(R u49 Z2511 49),Z6222,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3323,Z7118,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z746 79),Z4827,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5704,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨Z2684,(R Z6480 u92 92),Z2684,Z2684⟩,⟨Z3641,(R Z7427 u92 92),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4016 u102 102),Z7813,(R u1 Z39 1)⟩,⟨Z1000,(R (R Z4992 u36 36) u100 100),Z1000,Z1000⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5845 u42 42),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u113 Z2958 113),(R Z6746 u68 68),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z335 79),Z4470,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R Z1260 u26 26),(R (R Z5138 u36 36) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2344,Z6090,Z2344,Z2344⟩,⟨Z3177,(R Z6980 u92 92),Z3177,Z3177⟩⟩,⟨⟨(R u44 Z585 44),Z4708,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1499,Z5460,Z1499,Z1499⟩,⟨(R u113 Z2536 113),Z6280,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,Z7218,Z3418,Z3418⟩⟩,⟨⟨(R u15 Z763 15),Z4856,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1817,(R Z5735 u42 42),Z1817,Z1817⟩,⟨(R u113 Z2732 113),Z6524,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3697,(R Z7568 u92 92),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4076,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1075,(R (R Z5020 u36 36) u100 100),Z1075,Z1075⟩,⟨Z2131,Z5872,Z2131,Z2131⟩,⟨(R u90 Z3004 90),(R (R Z6826 u68 68) u92 92),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z406,(R Z4526 u42 42),Z406,Z406⟩,⟨(R u90 Z1331 90),Z5188,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2378,Z6130,Z2378,Z2378⟩,⟨Z3221,Z6999,Z3221,Z3221⟩⟩,⟨⟨(R u79 Z658 79),Z4745,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u90 Z1533 90),Z5494,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2569 113),Z6328,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3496,Z7248,Z3496,Z3496⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4885 u42 42),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1929,(R (R Z5762 u36 36) u100 100),Z1929,Z1929⟩,⟨(R Z2800 u102 102),Z6570,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3763,(R Z7637 u92 92),Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4132,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u22 Z1093 22),(R Z5039 u42 42),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R Z2185 u108 108),(R Z5994 u68 68),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3057 127),Z6907,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z481 u42 42),(R (R Z4578 u36 36) u100 100),(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1382,Z5263,Z1382,Z1382⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6176,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3260 127),Z7042,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z714,(R Z4775 u102 102),Z714,Z714⟩,⟨(R u24 Z1617 24),(R (R Z5615 u36 36) u100 100),(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R u113 Z2623 113),Z6438,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3589,Z7290,Z3589,Z3589⟩⟩,⟨⟨Z948,(R Z4912 u102 102),Z948,Z948⟩,⟨Z1948,(R (R Z5784 u36 36) u100 100),Z1948,Z1948⟩,⟨(R u127 Z2847 127),Z6626,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3843,Z7691,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3976,Z7739,(R u65 Z25 65)⟩,⟨Z979,Z4963,Z979,Z979⟩,⟨Z2039,(R Z5812 u102 102),Z2039,Z2039⟩,⟨Z2912,Z6706,Z2912,Z2912⟩⟩,⟨⟨(R Z295 u102 102),Z4340,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u24 (R u22 Z1194 22) 24),Z5090,(R u24 (R u22 Z1194 22) 24),(R u24 (R u22 Z1194 22) 24)⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),(R Z6054 u92 92),(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨(R u63 Z3136 63),Z6944,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z544 79),(R Z4652 u42 42),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z1452,Z5311,Z1452,Z1452⟩,⟨(R u49 Z2520 49),Z6230,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3327,Z7177,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z750 79),Z4835,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1737 u42 42),(R (R (R Z5710 u36 36) u42 42) u100 100),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R Z2694 u100 100),(R Z6488 u92 92),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3651,Z7435,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4032,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u92 92),Z5004,(R (R (R Z1021 u68 68) u88 88) u92 92),(R (R (R Z1021 u68 68) u88 88) u92 92)⟩,⟨Z2083,Z5853,Z2083,Z2083⟩,⟨(R Z2987 u26 26),(R Z6760 u68 68),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z353,Z4482,Z353,Z353⟩,⟨(R u90 Z1267 90),(R (R (R Z5148 u36 36) u100 100) u102 102),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2350,Z6100,Z2350,Z2350⟩,⟨Z3194,Z6984,Z3194,Z3194⟩⟩,⟨⟨(R (R (R Z615 u68 68) u92 92) u108 108),Z4720,(R (R (R Z615 u68 68) u92 92) u108 108),(R (R (R Z615 u68 68) u92 92) u108 108)⟩,⟨Z1504,(R (R Z5465 u36 36) u100 100),Z1504,Z1504⟩,⟨Z2541,Z6290,Z2541,Z2541⟩,⟨Z3455,Z7226,Z3455,Z3455⟩⟩,⟨⟨(R u15 Z768 15),(R (R Z4860 u36 36) u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1893,Z5747,Z1893,Z1893⟩,⟨(R u113 Z2743 113),Z6534,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3726,(R Z7577 u92 92),Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4086 u102 102),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u24 (R u22 Z1080 22) 24),(R Z5024 u102 102),(R u24 (R u22 Z1080 22) 24),(R u24 (R u22 Z1080 22) 24)⟩,⟨Z2167,(R Z5958 u68 68),Z2167,Z2167⟩,⟨Z3008,(R Z6836 u68 68),Z3008,Z3008⟩⟩,⟨⟨(R u1 Z426 1),Z4542,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R u90 Z1335 90) u92 92),Z5236,(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2386,Z6140,Z2386,Z2386⟩,⟨(R Z3225 u128 128),Z7010,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨Z679,Z4750,Z679,Z679⟩,⟨Z1542,Z5505,Z1542,Z1542⟩,⟨(R u113 Z2573 113),Z6344,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3547,Z7254,Z3547,Z3547⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4894,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1933,(R (R (R Z5769 u36 36) u42 42) u100 100),Z1933,Z1933⟩,⟨(R (R Z2804 u86 86) u102 102),Z6590,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3769,(R Z7643 u92 92),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4152 u36 36) u100 100),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1129,Z5045,Z1129,Z1129⟩,⟨Z2189,(R Z6014 u68 68),Z2189,Z2189⟩,⟨Z3071,Z6911,Z3071,Z3071⟩⟩,⟨⟨Z486,(R (R Z4586 u36 36) u100 100),Z486,Z486⟩,⟨(R Z1390 u92 92),Z5267,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6190,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),Z7053,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z718,Z4782,Z718,Z718⟩,⟨(R (R Z1656 u88 88) u128 128),Z5650,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2635 113),Z6446,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3613,Z7331,Z3613,Z3613⟩⟩,⟨⟨Z952,Z4917,Z952,Z952⟩,⟨Z1990,(R Z5790 u102 102),Z1990,Z1990⟩,⟨Z2855,Z6644,Z2855,Z2855⟩,⟨Z3854,Z7696,Z3854,Z3854⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3874,Z7706,(R u1 Z5 1)⟩,⟨Z965,(R (R Z4927 u36 36) u100 100),Z965,Z965⟩,⟨Z2006,(R (R Z5798 u42 42) u102 102),Z2006,Z2006⟩,⟨(R u24 Z2878 24),Z6668,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u65 Z239 65),Z4174,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1176 u88 88),Z5052,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2198 44),(R Z6026 u68 68),(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨(R u44 Z3087 44),Z6921,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z498,(R Z4600 u102 102),Z498,Z498⟩,⟨Z1401,(R Z5281 u102 102),Z1401,Z1401⟩,⟨Z2478,Z6200,Z2478,Z2478⟩,⟨(R u63 Z3271 63),Z7074,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z723,(R (R Z4803 u36 36) u100 100),Z723,Z723⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5661,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R Z2670 u36 36),(R Z6456 u92 92),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3619,Z7350,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4000,Z7752,(R u65 Z31 65)⟩,⟨Z984,(R (R Z4981 u36 36) u100 100),Z984,Z984⟩,⟨(R Z2056 u36 36),Z5826,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u113 Z2943 113),(R Z6714 u68 68),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4364,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u24 Z1202 24),Z5097,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2317,Z6066,Z2317,Z2317⟩,⟨(R u127 Z3154 127),(R Z6971 u92 92),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z556 79),Z4680,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1481,Z5450,Z1481,Z1481⟩,⟨(R u113 Z2528 113),(R Z6246 u92 92),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3357,Z7193,Z3357,Z3357⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z4849 u36 36) u100 100),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1783,(R (R Z5716 u36 36) u100 100),Z1783,Z1783⟩,⟨(R u49 Z2706 49),Z6497,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3675,Z7443,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4039,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1064,Z5011,Z1064,Z1064⟩,⟨Z2110,Z5864,Z2110,Z2110⟩,⟨Z2994,(R (R Z6781 u68 68) u92 92),Z2994,Z2994⟩⟩,⟨⟨Z383,Z4500,Z383,Z383⟩,⟨Z1287,(R (R Z5156 u36 36) u100 100),Z1287,Z1287⟩,⟨Z2358,Z6110,Z2358,Z2358⟩,⟨Z3200,Z6990,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z634 15),Z4736,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u22 Z1515 22),(R (R Z5471 u36 36) u100 100),(R u22 Z1515 22),(R u22 Z1515 22)⟩,⟨(R u49 Z2546 49),Z6306,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3463,Z7238,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z4866 u36 36) u100 100),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R Z1920 u102 102),Z5752,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2767,Z6556,Z2767,Z2767⟩,⟨Z3739,Z7596,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4100,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u22 Z1086 22),Z5032,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨Z2172,(R Z5970 u68 68),Z2172,Z2172⟩,⟨(R u63 Z3019 63),Z6890,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u65 Z441 65),(R (R (R Z4556 u36 36) u100 100) u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R (R u90 Z1340 90) u92 92),(R Z5249 u102 102),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨(R Z2396 u102 102),Z6158,(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u127 Z3253 127),Z7025,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z697,Z4765,Z697,Z697⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5598 u36 36) u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2593,Z6410,Z2593,Z2593⟩,⟨Z3560,Z7264,Z3560,Z3560⟩⟩,⟨⟨(R u90 Z904 90),Z4901,(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1938,(R (R Z5775 u36 36) u100 100),Z1938,Z1938⟩,⟨(R u63 Z2821 63),Z6600,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3799,(R Z7665 u92 92),Z3799,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3880,Z7721,(R u1 Z18 1)⟩,⟨Z970,Z4935,Z970,Z970⟩,⟨Z2028,(R Z5803 u102 102),Z2028,Z2028⟩,⟨Z2891,Z6692,Z2891,Z2891⟩⟩,⟨⟨Z262,Z4188,Z262,Z262⟩,⟨(R u24 (R u22 Z1183 22) 24),Z5061,(R u24 (R u22 Z1183 22) 24),(R u24 (R u22 Z1183 22) 24)⟩,⟨(R Z2238 u108 108),Z6036,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R (R Z3119 u92 92) u128 128),Z6936,(R (R Z3119 u92 92) u128 128),(R (R Z3119 u92 92) u128 128)⟩⟩,⟨⟨(R u90 Z504 90),(R Z4616 u102 102),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1411,(R Z5295 u42 42),Z1411,Z1411⟩,⟨(R (R Z2505 u108 108) u128 128),Z6212,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3318,Z7097,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z743 79),Z4809,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5679 u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2678,(R Z6464 u92 92),Z2678,Z2678⟩,⟨Z3635,(R Z7423 u92 92),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4008,Z7774,(R u1 Z36 1)⟩,⟨(R u24 Z988 24),Z4989,(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2076,(R Z5839 u42 42),Z2076,Z2076⟩,⟨(R u113 Z2953 113),(R Z6729 u68 68),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z328 79),Z4448,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1251,(R (R Z5128 u36 36) u100 100),Z1251,Z1251⟩,⟨Z2326,Z6076,Z2326,Z2326⟩,⟨(R u127 Z3165 127),(R Z6975 u92 92),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z579,Z4692,Z579,Z579⟩,⟨Z1495,Z5456,Z1495,Z1495⟩,⟨(R u113 Z2532 113),Z6256,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3412,Z7200,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),Z4853,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1813 u100 100),Z5728,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2719 49),Z6512,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3686,Z7486,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z4052,(R Z87 u68 68),(R Z87 u68 68)⟩,⟨(R Z1071 u86 86),(R (R Z5017 u36 36) u100 100),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2119,Z5869,Z2119,Z2119⟩,⟨(R u90 Z3001 90),(R Z6789 u68 68),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z4516 u36 36) u100 100),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u90 Z1322 90),(R Z5164 u102 102),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2368,(R Z6124 u92 92),Z2368,Z2368⟩,⟨Z3211,Z6994,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z648 79),(R (R Z4741 u36 36) u100 100),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1529,Z5484,Z1529,Z1529⟩,⟨(R u49 Z2550 49),Z6314,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,Z7245,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z793 79),Z4879,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1926,(R (R (R Z5758 u36 36) u100 100) u102 102),Z1926,Z1926⟩,⟨Z2774,Z6564,Z2774,Z2774⟩,⟨Z3759,(R Z7633 u92 92),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4116,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 (R u22 Z1090 22) 24),(R Z5036 u42 42),(R u24 (R u22 Z1090 22) 24),(R u24 (R u22 Z1090 22) 24)⟩,⟨Z2182,(R Z5986 u68 68),Z2182,Z2182⟩,⟨(R u127 Z3050 127),Z6904,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z452 65),(R (R Z4572 u36 36) u100 100),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1366,(R (R Z5258 u36 36) u100 100),Z1366,Z1366⟩,⟨Z2401,Z6170,Z2401,Z2401⟩,⟨(R u127 Z3257 127),Z7038,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z708,Z4772,Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5605,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2610 49),Z6420,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3579,Z7276,Z3579,Z3579⟩⟩,⟨⟨Z917,Z4908,Z917,Z917⟩,⟨Z1942,(R (R Z5781 u36 36) u100 100),Z1942,Z1942⟩,⟨(R u127 Z2840 127),Z6618,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3829,(R Z7687 u92 92),Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3884,Z7730,(R u65 Z22 65)⟩,⟨(R u24 Z975 24),(R Z4957 u102 102),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨Z2033,(R Z5809 u102 102),Z2033,Z2033⟩,⟨(R (R Z2909 u88 88) u128 128),Z6702,(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z275,(R (R Z4330 u36 36) u100 100),Z275,Z275⟩,⟨(R u24 Z1190 24),Z5069,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u44 Z2249 44),Z6044,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨Z3124,Z6940,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z524 15),Z4636,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1415 u26 26),Z5308,(R Z1415 u26 26),(R Z1415 u26 26)⟩,⟨(R u49 Z2514 49),Z6224,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,Z7119,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4828 u36 36) u100 100),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1734 u36 36) u42 42),Z5707,(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨Z2686,(R Z6482 u92 92),Z2686,Z2686⟩,⟨Z3642,(R Z7430 u92 92),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4020,Z7852,(R u1 Z40 1)⟩,⟨(R (R (R Z1017 u68 68) u88 88) u92 92),Z4997,(R (R (R Z1017 u68 68) u88 88) u92 92),(R (R (R Z1017 u68 68) u88 88) u92 92)⟩,⟨(R Z2080 u102 102),(R Z5846 u42 42),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z2961,(R Z6749 u68 68),Z2961,Z2961⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4474 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u90 Z1262 90),Z5144,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2345,Z6092,Z2345,Z2345⟩,⟨Z3183,(R Z6981 u92 92),Z3183,Z3183⟩⟩,⟨⟨(R (R Z612 u68 68) u92 92),Z4710,(R (R Z612 u68 68) u92 92),(R (R Z612 u68 68) u92 92)⟩,⟨Z1500,Z5461,Z1500,Z1500⟩,⟨(R u113 Z2537 113),Z6282,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3420,Z7219,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z764 15),Z4857,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1873,Z5740,Z1873,Z1873⟩,⟨(R u113 Z2733 113),Z6526,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3701,(R Z7569 u92 92),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4078,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 (R u22 Z1077 22) 24),(R Z5021 u102 102),(R u24 (R u22 Z1077 22) 24),(R u24 (R u22 Z1077 22) 24)⟩,⟨Z2133,Z5882,Z2133,Z2133⟩,⟨Z3005,(R (R Z6827 u68 68) u92 92),Z3005,Z3005⟩⟩,⟨⟨(R u1 Z414 1),Z4534,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 Z1332 90),Z5211,(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2380,Z6132,Z2380,Z2380⟩,⟨Z3222,Z7001,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z659 79),Z4747,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1536,Z5499,Z1536,Z1536⟩,⟨(R u113 Z2570 113),Z6336,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3498,Z7249,Z3498,Z3498⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4886 u42 42),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1930,(R (R Z5764 u36 36) u100 100),Z1930,Z1930⟩,⟨(R Z2801 u86 86),Z6572,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3764,(R Z7639 u92 92),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4140,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u22 Z1094 22),(R Z5040 u42 42),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R Z2186 u108 108),(R Z5996 u68 68),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3062 127),Z6908,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4580 u36 36) u100 100),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1387,Z5264,Z1387,Z1387⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6182,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3261 127),Z7044,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z715,Z4776,Z715,Z715⟩,⟨Z1629,(R Z5622 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2624 113),Z6440,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3591,Z7292,Z3591,Z3591⟩⟩,⟨⟨Z949,(R Z4914 u42 42),Z949,Z949⟩,⟨Z1977,(R (R Z5785 u36 36) u100 100),Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6628,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3847,Z7693,Z3847,Z3847⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3980,Z7741,(R u65 Z27 65)⟩,⟨Z980,Z4964,Z980,Z980⟩,⟨Z2040,(R Z5814 u102 102),Z2040,Z2040⟩,⟨(R u49 Z2920 49),Z6708,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4348,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1195 22) 24),Z5091,(R u24 (R u22 Z1195 22) 24),(R u24 (R u22 Z1195 22) 24)⟩,⟨Z2295,(R Z6056 u92 92),Z2295,Z2295⟩,⟨(R u63 Z3140 63),(R Z6959 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z545 79),(R Z4660 u42 42),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1470,Z5312,Z1470,Z1470⟩,⟨(R u49 Z2524 49),Z6232,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,Z7186,Z3351,Z3351⟩⟩,⟨⟨(R u79 Z751 79),Z4836,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R (R Z5712 u36 36) u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨Z2695,(R Z6490 u92 92),Z2695,Z2695⟩,⟨Z3661,Z7436,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4034,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u92 92),Z5007,(R (R (R Z1022 u68 68) u88 88) u92 92),(R (R (R Z1022 u68 68) u88 88) u92 92)⟩,⟨Z2095,Z5855,Z2095,Z2095⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6761 u68 68),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4488 u42 42),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1268 90),(R (R Z5152 u36 36) u100 100),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2351,Z6102,Z2351,Z2351⟩,⟨Z3195,Z6985,Z3195,Z3195⟩⟩,⟨⟨(R (R (R Z616 u68 68) u92 92) u108 108),Z4724,(R (R (R Z616 u68 68) u92 92) u108 108),(R (R (R Z616 u68 68) u92 92) u108 108)⟩,⟨(R u22 Z1508 22),(R (R (R Z5466 u36 36) u42 42) u100 100),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u49 Z2542 49),Z6292,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3456,(R Z7227 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z785 79),(R (R (R Z4861 u36 36) u42 42) u100 100),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1894,Z5748,Z1894,Z1894⟩,⟨(R u113 Z2744 113),Z6536,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3733,Z7578,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4088 u102 102),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u22 Z1081 22),(R Z5025 u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨Z2168,(R Z5960 u68 68),Z2168,Z2168⟩,⟨(R u90 Z3009 90),(R Z6837 u68 68),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨Z429,Z4544,Z429,Z429⟩,⟨(R (R u90 Z1336 90) u92 92),(R (R Z5237 u36 36) u100 100),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨Z2387,Z6144,Z2387,Z2387⟩,⟨(R Z3226 u128 128),Z7012,(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨Z688,Z4751,Z688,Z688⟩,⟨(R u90 Z1545 90),Z5506,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2574 113),Z6346,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3551,Z7255,Z3551,Z3551⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4895,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1934,(R (R (R Z5770 u36 36) u42 42) u100 100),Z1934,Z1934⟩,⟨(R (R Z2805 u86 86) u102 102),Z6592,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3773,(R Z7644 u92 92),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4156 u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1130 24),Z5047,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u44 Z2191 44),(R Z6016 u68 68),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3075,Z6914,Z3075,Z3075⟩⟩,⟨⟨(R u90 Z488 90),(R (R Z4588 u36 36) u100 100),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1392 u92 92),(R (R (R Z5268 u36 36) u100 100) u102 102),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6192,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),Z7069,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z719,Z4783,Z719,Z719⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R Z5653 u36 36) u100 100),(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2636 113),Z6448,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3614,(R Z7332 u92 92),Z3614,Z3614⟩⟩,⟨⟨Z953,Z4919,Z953,Z953⟩,⟨Z1998,(R Z5791 u102 102),Z1998,Z1998⟩,⟨Z2859,Z6648,Z2859,Z2859⟩,⟨Z3861,Z7697,Z3861,Z3861⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3875,Z7708,(R u1 Z6 1)⟩,⟨Z966,Z4931,Z966,Z966⟩,⟨Z2009,(R (R Z5800 u42 42) u102 102),Z2009,Z2009⟩,⟨Z2880,Z6669,Z2880,Z2880⟩⟩,⟨⟨Z247,Z4176,Z247,Z247⟩,⟨(R Z1177 u88 88),Z5053,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2229,Z6030,Z2229,Z2229⟩,⟨(R u44 Z3091 44),Z6930,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u90 Z499 90),(R Z4604 u102 102),(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1402,(R Z5282 u102 102),Z1402,Z1402⟩,⟨(R (R Z2501 u108 108) u128 128),Z6202,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨(R u63 Z3272 63),Z7078,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4804 u102 102),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R (R Z5663 u36 36) u100 100) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2671 u36 36),(R Z6458 u92 92),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3620,Z7351,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4002,Z7757,(R u65 Z32 65)⟩,⟨Z985,Z4986,Z985,Z985⟩,⟨Z2064,Z5832,Z2064,Z2064⟩,⟨(R u113 Z2946 113),(R Z6716 u68 68),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u15 Z315 15),Z4368,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u24 Z1207 24),Z5098,(R u24 Z1207 24),(R u24 Z1207 24)⟩,⟨Z2318,Z6068,Z2318,Z2318⟩,⟨(R u127 Z3162 127),(R Z6972 u92 92),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4684,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1482,Z5451,Z1482,Z1482⟩,⟨(R u113 Z2529 113),(R Z6248 u92 92),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3359,Z7194,Z3359,Z3359⟩⟩,⟨⟨(R u79 Z757 79),(R Z4850 u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R Z1788 u36 36),(R Z5721 u102 102),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2707 49),Z6498,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3680,Z7451,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4040,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1065,(R (R (R Z5012 u36 36) u100 100) u102 102),Z1065,Z1065⟩,⟨Z2112,Z5865,Z2112,Z2112⟩,⟨(R u90 Z2995 90),(R Z6782 u68 68),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z394,Z4502,Z394,Z394⟩,⟨(R u90 Z1319 90),(R (R Z5158 u42 42) u102 102),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2362,Z6112,Z2362,Z2362⟩,⟨Z3201,Z6991,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z645 79),Z4738,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1516,(R (R Z5472 u36 36) u100 100),Z1516,Z1516⟩,⟨(R u49 Z2547 49),Z6308,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,Z7239,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z790 79),(R Z4868 u102 102),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R Z1922 u102 102),(R (R (R Z5755 u36 36) u100 100) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u22 Z2768 22),Z6558,(R u22 Z2768 22),(R u22 Z2768 22)⟩,⟨Z3741,Z7597,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4104,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u24 (R u22 Z1087 22) 24),Z5033,(R u24 (R u22 Z1087 22) 24),(R u24 (R u22 Z1087 22) 24)⟩,⟨Z2179,(R Z5978 u68 68),Z2179,Z2179⟩,⟨(R u63 Z3025 63),Z6899,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4560 u36 36) u100 100),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1341,Z5254,Z1341,Z1341⟩,⟨Z2397,Z6160,Z2397,Z2397⟩,⟨(R u127 Z3254 127),Z7032,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z702,Z4766,Z702,Z702⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5600,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2594,Z6412,Z2594,Z2594⟩,⟨Z3572,Z7266,Z3572,Z3572⟩⟩,⟨⟨(R u90 Z905 90),Z4902,(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1939,(R (R Z5776 u36 36) u100 100),Z1939,Z1939⟩,⟨(R u63 Z2826 63),Z6604,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3800,(R Z7670 u92 92),Z3800,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3881,Z7722,(R u65 Z19 65)⟩,⟨(R u24 Z971 24),Z4954,(R u24 Z971 24),(R u24 Z971 24)⟩,⟨Z2029,(R Z5805 u102 102),Z2029,Z2029⟩,⟨Z2897,Z6696,Z2897,Z2897⟩⟩,⟨⟨(R u22 Z263 22),Z4210,(R u22 Z263 22),(R u22 Z263 22)⟩,⟨(R u24 (R u22 Z1184 22) 24),Z5062,(R u24 (R u22 Z1184 22) 24),(R u24 (R u22 Z1184 22) 24)⟩,⟨(R Z2240 u108 108),Z6038,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R (R (R Z3120 u92 92) u108 108) u128 128),Z6937,(R (R (R Z3120 u92 92) u108 108) u128 128),(R (R (R Z3120 u92 92) u108 108) u128 128)⟩⟩,⟨⟨Z507,(R Z4617 u102 102),Z507,Z507⟩,⟨Z1412,Z5299,Z1412,Z1412⟩,⟨(R u49 Z2509 49),Z6218,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z7098,Z3319,Z3319⟩⟩,⟨⟨(R u79 Z744 79),Z4810,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5701,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2680,(R Z6468 u92 92),Z2680,Z2680⟩,⟨Z3637,(R Z7424 u92 92),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4010 u36 36) u100 100),Z7801,(R u1 Z37 1)⟩,⟨(R u24 Z989 24),Z4990,(R u24 Z989 24),(R u24 Z989 24)⟩,⟨(R (R Z2077 u100 100) u102 102),(R Z5841 u42 42),(R (R Z2077 u100 100) u102 102),(R (R Z2077 u100 100) u102 102)⟩,⟨(R u113 Z2955 113),(R Z6731 u68 68),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z331 79),Z4456,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1254,Z5136,Z1254,Z1254⟩,⟨Z2329,Z6080,Z2329,Z2329⟩,⟨(R u127 Z3166 127),(R Z6978 u92 92),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4696,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1496,(R Z5457 u42 42),Z1496,Z1496⟩,⟨(R u113 Z2534 113),Z6264,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3413,(R Z7215 u92 92),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z761 15),Z4854,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1814 u100 100),Z5730,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2727 113),Z6520,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3688,Z7488,Z3688,Z3688⟩⟩⟩,⟨⟨⟨Z88,Z4064,Z88,Z88⟩,⟨(R Z1072 u86 86),(R (R Z5018 u36 36) u100 100),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2128,Z5870,Z2128,Z2128⟩,⟨Z3002,(R Z6791 u68 68),Z3002,Z3002⟩⟩,⟨⟨(R (R Z404 u68 68) u88 88),(R Z4518 u102 102),(R (R Z404 u68 68) u88 88),(R (R Z404 u68 68) u88 88)⟩,⟨(R u90 Z1323 90),Z5170,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2375,Z6126,Z2375,Z2375⟩,⟨Z3212,Z6995,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z656 79),(R Z4742 u102 102),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1530,(R Z5490 u42 42),Z1530,Z1530⟩,⟨(R u49 Z2551 49),Z6318,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3493,Z7246,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z794 79),Z4880,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1927,(R (R (R Z5759 u36 36) u100 100) u102 102),Z1927,Z1927⟩,⟨Z2781,Z6566,Z2781,Z2781⟩,⟨Z3760,(R Z7635 u92 92),Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z194,Z4120,Z194,Z194⟩,⟨(R u24 (R u22 Z1091 22) 24),(R Z5037 u42 42),(R u24 (R u22 Z1091 22) 24),(R u24 (R u22 Z1091 22) 24)⟩,⟨(R Z2183 u108 108),(R Z5990 u68 68),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u127 Z3051 127),(R Z6905 u92 92),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z455,(R (R Z4574 u36 36) u100 100),Z455,Z455⟩,⟨Z1367,(R Z5259 u102 102),Z1367,Z1367⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6172,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3258 127),Z7040,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z710,Z4773,Z710,Z710⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5606,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2621 113),Z6426,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3585,Z7281,Z3585,Z3585⟩⟩,⟨⟨Z940,Z4910,Z940,Z940⟩,⟨Z1943,(R (R Z5782 u36 36) u100 100),Z1943,Z1943⟩,⟨(R u127 Z2841 127),Z6620,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3830,Z7688,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3885,Z7732,(R u65 Z23 65)⟩,⟨(R u24 Z976 24),Z4958,(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2034,(R Z5810 u102 102),Z2034,Z2034⟩,⟨(R (R Z2910 u88 88) u128 128),Z6703,(R (R Z2910 u88 88) u128 128),(R (R Z2910 u88 88) u128 128)⟩⟩,⟨⟨Z284,(R (R Z4332 u36 36) u100 100),Z284,Z284⟩,⟨(R u24 Z1192 24),Z5070,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u44 Z2252 44),Z6050,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u63 Z3127 63),Z6942,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z539 79),Z4644,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R Z1420 u26 26),Z5309,(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u49 Z2515 49),Z6226,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,Z7122,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),(R Z4829 u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1735 u36 36),(R (R (R Z5708 u36 36) u100 100) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2688,(R Z6484 u92 92),Z2688,Z2688⟩,⟨Z3644,(R Z7432 u92 92),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4024 u42 42),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1018 u88 88) u92 92),Z5000,(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨(R Z2081 u100 100),(R Z5847 u42 42),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨Z2965,(R (R Z6752 u68 68) u92 92),Z2965,Z2965⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4476 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u90 Z1264 90),Z5145,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2347,Z6096,Z2347,Z2347⟩,⟨Z3184,Z6982,Z3184,Z3184⟩⟩,⟨⟨(R (R Z613 u68 68) u108 108),Z4712,(R (R Z613 u68 68) u108 108),(R (R Z613 u68 68) u108 108)⟩,⟨(R u22 Z1502 22),Z5462,(R u22 Z1502 22),(R u22 Z1502 22)⟩,⟨(R u113 Z2538 113),Z6286,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,Z7221,Z3451,Z3451⟩⟩,⟨⟨(R u15 Z765 15),Z4858,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1885,Z5743,Z1885,Z1885⟩,⟨(R u113 Z2738 113),Z6528,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3703,(R Z7570 u92 92),Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4080,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 (R u22 Z1078 22) 24),(R (R Z5022 u42 42) u102 102),(R u24 (R u22 Z1078 22) 24),(R u24 (R u22 Z1078 22) 24)⟩,⟨Z2134,Z5914,Z2134,Z2134⟩,⟨(R u90 Z3006 90),(R Z6829 u68 68),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u1 Z415 1),Z4538,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1333 90),(R (R Z5212 u36 36) u100 100),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2381,Z6134,Z2381,Z2381⟩,⟨Z3223,Z7007,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z660 79),Z4748,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1538 90),Z5500,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2571 113),Z6338,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3500,Z7251,Z3500,Z3500⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4890,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1931,(R (R Z5766 u36 36) u100 100),Z1931,Z1931⟩,⟨(R (R Z2802 u86 86) u102 102),Z6580,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3765,(R Z7640 u92 92),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4142,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u22 Z1095 22),(R Z5041 u42 42),(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨Z2187,(R Z6000 u68 68),Z2187,Z2187⟩,⟨(R u127 Z3063 127),Z6909,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R (R Z4581 u36 36) u100 100),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R Z1388 u92 92),Z5265,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6184,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R (R u127 Z3263 127) u128 128),Z7047,(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z716,Z4780,Z716,Z716⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),Z5645,(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2632 113),Z6442,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3595,(R Z7295 u92 92),Z3595,Z3595⟩⟩,⟨⟨Z950,Z4915,Z950,Z950⟩,⟨Z1978,(R (R Z5786 u36 36) u100 100),Z1978,Z1978⟩,⟨(R u127 Z2850 127),Z6632,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3848,Z7694,Z3848,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3982,Z7742,(R u65 Z28 65)⟩,⟨(R u24 Z981 24),Z4965,(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2044,(R Z5815 u102 102),Z2044,Z2044⟩,⟨(R u49 Z2921 49),Z6710,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),Z4352,(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 (R u22 Z1196 22) 24),(R (R Z5092 u36 36) u100 100),(R u24 (R u22 Z1196 22) 24),(R u24 (R u22 Z1196 22) 24)⟩,⟨Z2300,Z6060,Z2300,Z2300⟩,⟨(R u127 Z3151 127),Z6961,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4668 u42 42),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1471,Z5432,Z1471,Z1471⟩,⟨(R u113 Z2525 113),Z6234,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z7190 u92 92),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z752 79),Z4838,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5713 u36 36) u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R Z2696 u100 100),(R Z6492 u92 92),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3665,Z7437,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4036,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1023,Z5008,Z1023,Z1023⟩,⟨Z2096,Z5857,Z2096,Z2096⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6762 u68 68),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨Z366,Z4492,Z366,Z366⟩,⟨Z1273,(R (R Z5153 u36 36) u100 100),Z1273,Z1273⟩,⟨Z2352,Z6104,Z2352,Z2352⟩,⟨Z3196,Z6986,Z3196,Z3196⟩⟩,⟨⟨(R (R (R Z617 u68 68) u92 92) u108 108),Z4732,(R (R (R Z617 u68 68) u92 92) u108 108),(R (R (R Z617 u68 68) u92 92) u108 108)⟩,⟨(R u22 Z1509 22),(R (R Z5468 u36 36) u100 100),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u49 Z2543 49),Z6298,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3458,(R Z7231 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4862 u36 36) u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1896,Z5749,Z1896,Z1896⟩,⟨(R u113 Z2745 113),Z6540,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3735,Z7586,Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4092,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1082 22),(R Z5026 u102 102),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨Z2169,(R Z5962 u68 68),Z2169,Z2169⟩,⟨(R u90 Z3010 90),(R Z6881 u68 68),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4546,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R u90 Z1337 90) u92 92),Z5244,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2390,Z6146,Z2390,Z2390⟩,⟨(R Z3227 u128 128),Z7014,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨Z689,Z4757,Z689,Z689⟩,⟨(R Z1550 u86 86),Z5507,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2575 113),Z6348,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3553,Z7257,Z3553,Z3553⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4898,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1935,(R (R (R Z5771 u36 36) u42 42) u100 100),Z1935,Z1935⟩,⟨Z2806,Z6594,Z2806,Z2806⟩,⟨Z3793,(R Z7649 u92 92),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4164 u42 42),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1167,Z5049,Z1167,Z1167⟩,⟨(R u44 Z2192 44),(R Z6018 u68 68),(R u44 Z2192 44),(R u44 Z2192 44)⟩,⟨Z3082,Z6915,Z3082,Z3082⟩⟩,⟨⟨(R u90 Z491 90),(R Z4592 u102 102),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1393,(R (R Z5273 u36 36) u100 100),Z1393,Z1393⟩,⟨Z2454,Z6194,Z2454,Z2454⟩,⟨(R u63 Z3268 63),(R Z7070 u92 92),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z720,Z4800,Z720,Z720⟩,⟨Z1659,(R Z5654 u102 102),Z1659,Z1659⟩,⟨Z2647,(R Z6450 u92 92),Z2647,Z2647⟩,⟨Z3615,(R Z7341 u92 92),Z3615,Z3615⟩⟩,⟨⟨Z960,Z4920,Z960,Z960⟩,⟨Z2001,(R Z5793 u102 102),Z2001,Z2001⟩,⟨Z2871,Z6660,Z2871,Z2871⟩,⟨Z3866,Z7699,Z3866,Z3866⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26327 ok26327)
