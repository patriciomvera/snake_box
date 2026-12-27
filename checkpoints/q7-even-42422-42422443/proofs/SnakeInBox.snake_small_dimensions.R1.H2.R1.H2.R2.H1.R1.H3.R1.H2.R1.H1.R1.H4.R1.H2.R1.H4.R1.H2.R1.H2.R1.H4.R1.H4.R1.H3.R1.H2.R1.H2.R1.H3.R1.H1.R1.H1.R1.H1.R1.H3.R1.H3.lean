import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s10645 : Store4 := (node (node (node (node (node (lf 57349) (lf 48933972254741) (lf 9664413712) (lf 57349)) (node (lf 5570224147) (lf 15906726059) (lf 14362001472) (lf 5570224147)) (node (lf 57727112241189) (lf 3318163) (lf 13153894412) (lf 57727112241189)) (node (lf 68723570745373) (lf 3318163) (lf 15570108496) (lf 68723570745373))) (node (node (lf 13221666949) (lf 12765570287405265141786) (lf 12482723868) (lf 13221666949)) (node (lf 1237127) (lf 7852679251) (lf 983130) (lf 1237127)) (node (lf 8633859947400709554314) (lf 3490077) (lf 13153894436) (lf 8633859947400709554314)) (node (lf 1613893) (lf 3424633) (lf 1613893) (lf 1613893))) (node (node (lf 1188972292462395396) (lf 7047258181) (lf 7516880924) (lf 1188972292462395396)) (node (lf 33537050976269) (lf 2007268) (lf 113257751412814) (lf 33537050976269)) (node (lf 96218744414351) (lf 3326265) (lf 127554489745446) (lf 96218744414351)) (node (lf 15570878600) (lf 10939924496) (lf 15570878600) (lf 15570878600))) (node (node (lf 9887652997285959254020) (lf 7986798663) (lf 94566322176044) (lf 9887652997285959254020)) (node (lf 417827) (lf 8255266907) (lf 778320) (lf 417827)) (node (lf 66524816023593) (lf 3162439) (lf 134152767569976) (lf 66524816023593)) (node (lf 13893189774) (lf 1015843) (lf 13893189774) (lf 13893189774)))) (node (node (node (lf 1106053) (lf 48934106587207) (lf 963849490866536464) (lf 1106053)) (node (lf 12013707411) (lf 13429788191944845590572) (lf 1015872) (lf 12013707411)) (node (lf 57728185999397) (lf 3326217) (lf 16375513100) (lf 57728185999397)) (node (lf 516155) (lf 3342691) (lf 15570108504) (lf 516155))) (node (node (lf 4764803079) (lf 778327) (lf 14362001436) (lf 4764803079)) (node (lf 14429642887) (lf 16443662515) (lf 100063880314934) (lf 14429642887)) (node (lf 24741897609229) (lf 3178789) (lf 14093533220) (lf 24741897609229)) (node (lf 11953940565910645915652) (lf 3219847) (lf 11953940565910645915652) (lf 11953940565910645915652))) (node (node (lf 1122437) (lf 7852564549) (lf 774711502937882664) (lf 1122437)) (node (lf 221207) (lf 7986667575) (lf 113258019897422) (lf 221207)) (node (lf 11745411214) (lf 3408193) (lf 107763548586026) (lf 11745411214)) (node (lf 12175328519691862294538) (lf 89619862077456) (lf 12175328519691862294538) (lf 12175328519691862294538))) (node (node (lf 13892706443) (lf 15503777959) (lf 963865983540953134) (lf 13892706443)) (node (lf 10773096719422698307588) (lf 1711436586065756220) (lf 9127100424) (lf 10773096719422698307588)) (node (lf 1531963) (lf 3162443) (lf 127555966140476) (lf 1531963)) (node (lf 50033618231379) (lf 113260637093966) (lf 50033618231379) (lf 50033618231379)))) (node (node (node (lf 1409359877) (lf 103367511432038939215052822) (lf 79173159387152) (lf 1409359877)) (node (lf 1243008891726479364) (lf 7449731119) (lf 14362001492) (lf 1243008891726479364)) (node (lf 101716168335497) (lf 3293453) (lf 9932767252) (lf 101716168335497)) (node (lf 1441187619047669792) (lf 3244397) (lf 134156257230956) (lf 1441187619047669792))) (node (node (lf 10134560903) (lf 1990885) (lf 1015836) (lf 10134560903)) (node (lf 10067542152) (lf 68727597867093) (lf 7516880960) (lf 10067542152)) (node (lf 33538124849165) (lf 3309861) (lf 16375513124) (lf 33538124849165)) (node (lf 14430101703) (lf 3441021) (lf 14430101703) (lf 14430101703))) (node (node (lf 5033271307) (lf 16443580645) (lf 92366493614120) (lf 5033271307)) (node (lf 1269911) (lf 66527500640313) (lf 8322236500) (lf 1269911)) (node (lf 1089971177395601554) (lf 3522881) (lf 134151828045866) (lf 1089971177395601554)) (node (lf 1941707) (lf 10939269148) (lf 1941707) (lf 1941707))) (node (node (lf 44531361898509) (lf 13282196222757368004648) (lf 12214337590) (lf 44531361898509)) (node (lf 10773348923200854310916) (lf 974959) (lf 9127460872) (lf 10773348923200854310916)) (node (lf 103366643826858) (lf 3490127) (lf 127556503011396) (lf 103366643826858)) (node (lf 1089988771729391762) (lf 7516880931) (lf 1089988771729391762) (lf 1089988771729391762)))) (node (node (node (lf 2483134469) (lf 14430027926) (lf 11543085084) (lf 2483134469)) (node (lf 5838659591) (lf 1657386792662171728) (lf 1015892) (lf 5838659591)) (node (lf 127555698237576) (lf 3277077) (lf 11140382756) (lf 127555698237576)) (node (lf 680003) (lf 3539313) (lf 680003) (lf 680003))) (node (node (lf 11208417415) (lf 1990891) (lf 113255335444508) (lf 11208417415)) (node (lf 3959660571) (lf 16443654372) (lf 8322482240) (lf 3959660571)) (node (lf 15839109290) (lf 3309867) (lf 107763280150566) (lf 15839109290)) (node (lf 15637995657) (lf 3383707) (lf 15637995657) (lf 15637995657))) (node (node (lf 909820593553129611) (lf 16443547845) (lf 92367030714408) (lf 909820593553129611)) (node (lf 4362346525) (lf 13872496543862660726840) (lf 117655261102166) (lf 4362346525)) (node (lf 101167352037526) (lf 3227973) (lf 107764488110136) (lf 101167352037526)) (node (lf 44535523139655) (lf 1335360) (lf 44535523139655) (lf 44535523139655))) (node (node (lf 1204243) (lf 7315742795) (lf 12482773050) (lf 1204243)) (node (lf 8486322024707295297670) (lf 3187075) (lf 294924) (lf 8486322024707295297670)) (node (lf 68723570860061) (lf 3277145) (lf 13556645962) (lf 68723570860061)) (node (lf 48933972369429) (lf 756683910288834576) (lf 48933972369429) (lf 48933972369429))))) (node (node (node (node (lf 90119) (lf 64327403610133) (lf 9664692240) (lf 90119)) (node (lf 5570453523) (lf 1941613) (lf 737344) (lf 5570453523)) (node (lf 57728185999399) (lf 3350935) (lf 655372) (lf 57728185999399)) (node (lf 1548474) (lf 3514795) (lf 15838576720) (lf 1548474))) (node (node (lf 1006706695) (lf 12765696389844703002650) (lf 524316) (lf 1006706695)) (node (lf 1499287) (lf 7852679219) (lf 1015898) (lf 1499287)) (node (lf 8633913990596238000266) (lf 3522845) (lf 13288128548) (lf 8633913990596238000266)) (node (lf 1459221260487139394) (lf 3449251) (lf 1459221260487139394) (lf 1459221260487139394))) (node (node (lf 1188972292932182022) (lf 7047258149) (lf 8053751836) (lf 1188972292932182022)) (node (lf 10478020867438799962132) (lf 8121147495) (lf 113258019848270) (lf 10478020867438799962132)) (node (lf 96218677297294) (lf 3506491) (lf 129753513033766) (lf 96218677297294)) (node (lf 15570862216) (lf 89619861864464) (lf 15570862216) (lf 15570862216))) (node (node (lf 3154255887) (lf 6912794663) (lf 94566322470956) (lf 3154255887)) (node (lf 1368227) (lf 8255135803) (lf 15838576735) (lf 1368227)) (node (lf 1405189058732695606) (lf 3211591) (lf 107764756545596) (lf 1405189058732695606)) (node (lf 13893157006) (lf 1335420) (lf 13893157006) (lf 13893157006)))) (node (node (node (lf 1204359) (lf 48934106587159) (lf 79170877685776) (lf 1204359)) (node (lf 14161191059) (lf 130307833233580) (lf 13825114190) (lf 14161191059)) (node (lf 57727112224777) (lf 3178765) (lf 9932406804) (lf 57727112224777)) (node (lf 516143) (lf 3211625) (lf 16375513176) (lf 516143))) (node (node (lf 2617434119) (lf 778319) (lf 737308) (lf 2617434119)) (node (lf 14429905047) (lf 16309182643) (lf 102262903570490) (lf 14429905047)) (node (lf 59926403964965) (lf 3195173) (lf 720932) (lf 59926403964965)) (node (lf 1630279) (lf 3375485) (lf 1630279) (lf 1630279))) (node (node (lf 1187977) (lf 7852564517) (lf 11274977320) (lf 1187977)) (node (lf 221199) (lf 66528306077785) (lf 117653784674388) (lf 221199)) (node (lf 11289668611578869858322) (lf 3440961) (lf 11409162282) (lf 11289668611578869858322)) (node (lf 13893197963) (lf 89619862323216) (lf 13893197963) (lf 13893197963))) (node (node (lf 13892706439) (lf 1908841) (lf 95665028497454) (lf 13892706439)) (node (lf 10773348923201055662114) (lf 1711436586065690684) (lf 91268592222216) (lf 10773348923201055662114)) (node (lf 94905178124558541550600218) (lf 3195211) (lf 134153036005436) (lf 94905178124558541550600218)) (node (lf 102158438002440724053245970) (lf 113260637143118) (lf 102158438002440724053245970) (lf 102158438002440724053245970)))) (node (node (node (lf 2483101701) (lf 14430126278) (lf 11274616860) (lf 2483101701)) (node (lf 1243039678052057092) (lf 62129856946281) (lf 737364) (lf 1243039678052057092)) (node (lf 128105521160359) (lf 3326221) (lf 9932832788) (lf 128105521160359)) (node (lf 565315) (lf 3285391) (lf 134148203937872) (lf 565315))) (node (node (lf 11208302727) (lf 1876163) (lf 100061195714588) (lf 11208302727)) (node (lf 12349259924) (lf 66528306045013) (lf 8053751872) (lf 12349259924)) (node (lf 59926403915789) (lf 3326245) (lf 93469628776486) (lf 59926403915789)) (node (lf 8486466157489704943750) (lf 3506557) (lf 8486466157489704943750) (lf 8486466157489704943750))) (node (node (lf 5033517067) (lf 15638241477) (lf 92367298920488) (lf 5033517067)) (node (lf 1237135) (lf 13872496543863466164312) (lf 8053981268) (lf 1237135)) (node (lf 1089973376418857106) (lf 3547567) (lf 11946033202) (lf 1089973376418857106)) (node (lf 1941701) (lf 113260637044764) (lf 1941701) (lf 1941701))) (node (node (lf 44531361882121) (lf 15638241449) (lf 12214501430) (lf 44531361882121)) (node (lf 100617059377319) (lf 974943) (lf 9127526408) (lf 100617059377319)) (node (lf 1548349) (lf 3162451) (lf 134153572876356) (lf 1548349)) (node (lf 133055068520594) (lf 8053751843) (lf 133055068520594) (lf 133055068520594)))) (node (node (node (lf 2483200005) (lf 118211594469526) (lf 94566053412892) (lf 2483200005)) (node (lf 5838921751) (lf 1657386792662138960) (lf 14362034262) (lf 5838921751)) (node (lf 90068884478223274941366282) (lf 3293461) (lf 11408850980) (lf 90068884478223274941366282)) (node (lf 1614019) (lf 3277173) (lf 1614019) (lf 1614019))) (node (node (lf 13355901063) (lf 8929278100447367282850) (lf 113255738097692) (lf 13355901063)) (node (lf 6107144219) (lf 2007282) (lf 963883575726997582) (lf 6107144219)) (node (lf 1433647) (lf 3326251) (lf 11140726822) (lf 1433647)) (node (lf 15637979273) (lf 3506559) (lf 15637979273) (lf 15637979273))) (node (node (lf 15944059559941) (lf 1892455) (lf 92367299215400) (lf 15944059559941)) (node (lf 4362346513) (lf 13872496542763149099064) (lf 117655797973078) (lf 4362346513)) (node (lf 100617260679318) (lf 3260741) (lf 12348686392) (lf 100617260679318)) (node (lf 61028331806795) (lf 13825761358) (lf 61028331806795) (lf 61028331806795))) (node (node (lf 1543675923) (lf 7315742763) (lf 12483264570) (lf 1543675923)) (node (lf 1384489) (lf 3219847) (lf 11140382732) (lf 1384489)) (node (lf 35738221912093) (lf 3359067) (lf 127556905664586) (lf 35738221912093)) (node (lf 46734814781461) (lf 783705505637187600) (lf 46734814781461) (lf 46734814781461))))) (node (node (node (node (lf 155655) (lf 64327135043605) (lf 79170474868752) (lf 155655)) (node (lf 10134659219) (lf 68727060930605) (lf 917568) (lf 10134659219)) (node (lf 57727112241161) (lf 3211529) (lf 15570108428) (lf 57727112241161)) (node (lf 1548460) (lf 3162467) (lf 16375513168) (lf 1548460))) (node (node (lf 1543577607) (lf 12765696389844702937114) (lf 13825064988) (lf 1543577607)) (node (lf 1761431) (lf 7718199347) (lf 1015920) (lf 1761431)) (node (lf 1417261) (lf 3359007) (lf 13556596772) (lf 1417261)) (node (lf 1459212463387459588) (lf 3539321) (lf 1459212463387459588) (lf 1459212463387459588))) (node (node (lf 1188972292932182020) (lf 7852630117) (lf 8322187292) (lf 1188972292932182020)) (node (lf 10478020867438799962124) (lf 8121147479) (lf 963883575995449422) (lf 10478020867438799962124)) (node (lf 11745444006) (lf 3350935) (lf 134151559610406) (lf 11745444006)) (node (lf 1663051) (lf 89619862028304) (lf 1663051) (lf 1663051))) (node (node (lf 5301739535) (lf 15638257863) (lf 95663149285422) (lf 5301739535)) (node (lf 1400995) (lf 68727732084845) (lf 16375513183) (lf 1400995)) (node (lf 12416639145) (lf 3293511) (lf 115461338054716) (lf 12416639145)) (node (lf 62127843434513) (lf 113260637044800) (lf 62127843434513) (lf 62127843434513)))) (node (node (node (lf 1204363) (lf 103367511432038939215151174) (lf 79172354080784) (lf 1204363)) (node (lf 14161436819) (lf 7584211023) (lf 13825163342) (lf 14161436819)) (node (lf 10920724715757726105608) (lf 3244301) (lf 91269397528596) (lf 10920724715757726105608)) (node (lf 11806208975238779568160) (lf 3309929) (lf 129757942218856) (lf 11806208975238779568160))) (node (node (lf 4765048839) (lf 106994141370981130044981282) (lf 917532) (lf 4765048839)) (node (lf 12416376969) (lf 2007157) (lf 113255335444544) (lf 12416376969)) (node (lf 33538124898317) (lf 3227941) (lf 15570108452) (lf 33538124898317)) (node (lf 12027736546106338197510) (lf 3391869) (lf 12027736546106338197510) (lf 12027736546106338197510))) (node (node (lf 1384585) (lf 6778560549) (lf 11275206696) (lf 1384585)) (node (lf 778267) (lf 66528306077753) (lf 117655797940308) (lf 778267)) (node (lf 11289920813158002606098) (lf 3473729) (lf 127554758180906) (lf 11289920813158002606098)) (node (lf 1663173) (lf 89619862355984) (lf 1663173) (lf 1663173))) (node (node (lf 13892968591) (lf 66528037642343) (lf 95665565368366) (lf 13892968591)) (node (lf 88255274378863047984037892) (lf 1007727) (lf 103363220307976) (lf 88255274378863047984037892)) (node (lf 103916399648939) (lf 3244363) (lf 13153992772) (lf 103916399648939)) (node (lf 133055269986498) (lf 113260637388878) (lf 133055269986498) (lf 133055269986498)))) (node (node (node (lf 4630585349) (lf 118211594469526) (lf 92364614205468) (lf 4630585349)) (node (lf 10000416900) (lf 62129856946257) (lf 917588) (lf 10000416900)) (node (lf 128104447402121) (lf 3490065) (lf 127553281785876) (lf 128104447402121)) (node (lf 581699) (lf 3457393) (lf 1098993765584666706) (lf 581699))) (node (node (lf 13355786375) (lf 1925351) (lf 5637668892) (lf 13355786375)) (node (lf 12349259912) (lf 13724918087124272316500) (lf 8322187328) (lf 12349259912)) (node (lf 130304812884139) (lf 3424553) (lf 101166210285606) (lf 130304812884139)) (node (lf 15637995717) (lf 3539325) (lf 15637995717) (lf 15637995717))) (node (node (lf 11476787339) (lf 16443613413) (lf 963862685274521640) (lf 11476787339)) (node (lf 10335993998) (lf 13872496543863466164280) (lf 8322416724) (lf 10335993998)) (node (lf 1499191) (lf 3178821) (lf 127555295051826) (lf 1499191)) (node (lf 15839346884) (lf 11544059948) (lf 15839346884) (lf 15839346884))) (node (node (lf 10035389081661512728584) (lf 128108541542568) (lf 12214730806) (lf 10035389081661512728584)) (node (lf 8486285992611741450374) (lf 14093861976347205419070) (lf 127552476479496) (lf 8486285992611741450374)) (node (lf 35738222026781) (lf 3277139) (lf 13288210502) (lf 35738222026781)) (node (lf 48933972369477) (lf 9663905808) (lf 48933972369477) (lf 48933972369477)))) (node (node (node (lf 4630683653) (lf 66526426882133) (lf 95663149137948) (lf 4630683653)) (node (lf 10256777044238822162438) (lf 1990771) (lf 14362312790) (lf 10256777044238822162438)) (node (lf 90068884532266470469812234) (lf 3326229) (lf 12348489764) (lf 90068884532266470469812234)) (node (lf 1630403) (lf 3309941) (lf 1630403) (lf 1630403))) (node (node (lf 13356032135) (lf 7315726437) (lf 117653516222492) (lf 13356032135)) (node (lf 6107389979) (lf 16443654372) (lf 113255738146894) (lf 6107389979)) (node (lf 11142328850567594852366) (lf 3359023) (lf 115459861659686) (lf 11142328850567594852366)) (node (lf 15570878660) (lf 3539327) (lf 15570878660) (lf 15570878660))) (node (node (lf 24740957921293) (lf 7047274567) (lf 94566053576748) (lf 24740957921293)) (node (lf 303139) (lf 8389615707) (lf 117656066408534) (lf 303139)) (node (lf 1515577) (lf 3293509) (lf 12348751928) (lf 1515577)) (node (lf 100949364644900102929432590) (lf 1335386) (lf 100949364644900102929432590) (lf 100949364644900102929432590))) (node (node (lf 3422724115) (lf 7181262891) (lf 13825065024) (lf 3422724115)) (node (lf 31338833174565) (lf 3227907) (lf 11408850956) (lf 31338833174565)) (node (lf 68723839311917) (lf 3391835) (lf 14093533264) (lf 68723839311917)) (node (lf 64327135158293) (lf 9664200720) (lf 64327135158293) (lf 64327135158293))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1761367) (lf 927820693713305616) (lf 77978150488493595035746308)) (node (lf 10403094675) (lf 13429734148749317144620) (lf 983104) (lf 10403094675)) (node (lf 31338833158153) (lf 3293449) (lf 15838576652) (lf 31338833158153)) (node (lf 532543) (lf 3309923) (lf 127557442535506) (lf 532543))) (node (node (lf 2617319431) (lf 778331) (lf 688156) (lf 2617319431)) (node (lf 14429642899) (lf 16443662547) (lf 1015928) (lf 14429642899)) (node (lf 33538124898341) (lf 3490079) (lf 655396) (lf 33538124898341)) (node (lf 1459221259480481796) (lf 3187075) (lf 1459221259480481796) (lf 1459221259480481796))) (node (node (lf 1122439) (lf 7315693605) (lf 8322482204) (lf 1122439)) (node (lf 778273) (lf 8121147447) (lf 113257751461966) (lf 778273)) (node (lf 11745443982) (lf 3375425) (lf 103365502009386) (lf 11745443982)) (node (lf 12175328513094792527882) (lf 79170474893328) (lf 12175328513094792527882) (lf 12175328513094792527882))) (node (node (lf 5301985295) (lf 15638257831) (lf 927837186387722286) (lf 5301985295)) (node (lf 1466531) (lf 1711436586065756268) (lf 134148203937855) (lf 1466531)) (node (lf 12416630952) (lf 3342663) (lf 12617187388) (lf 12416630952)) (node (lf 1728595) (lf 113255335444515) (lf 1728595) (lf 1728595)))) (node (node (node (lf 7158066364012550996100) (lf 103367511432038939215151126) (lf 79172890951696) (lf 7158066364012550996100)) (node (lf 1220629) (lf 7584210991) (lf 13825441870) (lf 1220629)) (node (lf 10920940896786378424328) (lf 3260685) (lf 107762072190996) (lf 10920940896786378424328)) (node (lf 1441187619047702560) (lf 3178861) (lf 134155988795496) (lf 1441187619047702560))) (node (node (lf 9597689991) (lf 1892581) (lf 983068) (lf 9597689991)) (node (lf 12416360585) (lf 66528306159701) (lf 113255738097728) (lf 12416360585)) (node (lf 59926403964941) (lf 3260709) (lf 15838576676) (lf 59926403964941)) (node (lf 12027736550504384708614) (lf 3416479) (lf 12027736550504384708614) (lf 12027736550504384708614))) (node (node (lf 2885787659) (lf 15906709733) (lf 11275305000) (lf 2885787659)) (node (lf 86441664369572614215221262) (lf 66528305946681) (lf 117656066375764) (lf 86441664369572614215221262)) (node (lf 11289920815357025861650) (lf 3506497) (lf 129753781469226) (lf 11289920815357025861650)) (node (lf 15906463941) (lf 1335324) (lf 15906463941) (lf 15906463941))) (node (node (lf 7600842263877932630150) (lf 66528037642281) (lf 95665833803822) (lf 7600842263877932630150)) (node (lf 10773348921001831055364) (lf 1007711) (lf 107761266884616) (lf 10773348921001831055364)) (node (lf 102816351084699) (lf 3293515) (lf 13154058308) (lf 102816351084699)) (node (lf 117661905731730) (lf 113260637421646) (lf 117661905731730) (lf 117661905731730)))) (node (node (node (lf 1409392645) (lf 14430126230) (lf 92367030124572) (lf 1409392645)) (node (lf 1237015) (lf 62129722695761) (lf 983124) (lf 1237015)) (node (lf 127554691580040) (lf 3178773) (lf 134150351650836) (lf 127554691580040)) (node (lf 614467) (lf 3482023) (lf 1099008059235991640) (lf 614467))) (node (node (lf 13355835527) (lf 1892547) (lf 8053587996) (lf 13355835527)) (node (lf 12349243528) (lf 16443654372) (lf 117653784674368) (lf 12349243528)) (node (lf 12617883818) (lf 3162411) (lf 103365233573926) (lf 12617883818)) (node (lf 13356277897) (lf 3359103) (lf 13356277897) (lf 13356277897))) (node (node (lf 11476885643) (lf 15906676933) (lf 92367030534184) (lf 11476885643)) (node (lf 2214830097) (lf 13872496543863466033208) (lf 8322482260) (lf 2214830097)) (node (lf 101717107957927) (lf 3195205) (lf 103366441533496) (lf 101717107957927)) (node (lf 1695823) (lf 11678277678) (lf 1695823) (lf 1695823))) (node (node (lf 1187976) (lf 1925227) (lf 12214829110) (lf 1187976)) (node (lf 8486322021408760414342) (lf 3162371) (lf 134149546344456) (lf 8486322021408760414342)) (node (lf 68723839311931) (lf 3424599) (lf 127556637229126) (lf 68723839311931)) (node (lf 64327403610195) (lf 79170474573840) (lf 64327403610195) (lf 64327403610195)))) (node (node (node (lf 4630814725) (lf 189124053770324) (lf 12214255644) (lf 4630814725)) (node (lf 1237139) (lf 7986913395) (lf 917594) (lf 1237139)) (node (lf 102816082665643) (lf 3227927) (lf 12616957988) (lf 102816082665643)) (node (lf 1728707) (lf 3252619) (lf 1728707) (lf 1728707))) (node (node (lf 1122313) (lf 7852597349) (lf 6040485916) (lf 1122313)) (node (lf 12550627475) (lf 16443654372) (lf 113257214541902) (lf 12550627475)) (node (lf 11142328850567594819598) (lf 3162419) (lf 11140792358) (lf 11142328850567594819598)) (node (lf 13289160840) (lf 89619861569552) (lf 13289160840) (lf 13289160840))) (node (node (lf 9887652990688889487364) (lf 7047274535) (lf 94565516869676) (lf 9887652990688889487364)) (node (lf 352291) (lf 8255332411) (lf 655423) (lf 352291)) (node (lf 66524816023607) (lf 3342661) (lf 127555697705016) (lf 66524816023607)) (node (lf 13893189830) (lf 1335408) (lf 13893189830) (lf 13893189830))) (node (node (lf 5570207763) (lf 15906726091) (lf 688192) (lf 5570207763)) (node (lf 22542605918217) (lf 3285391) (lf 12616957964) (lf 22542605918217)) (node (lf 68723839311901) (lf 3490139) (lf 720976) (lf 68723839311901)) (node (lf 64327403610181) (lf 9664364560) (lf 64327403610181) (lf 64327403610181))))))
set_option maxRecDepth 524288 in
private def p10645 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x702131c1d904c50ae6121838e82470a0409142a985520ae22ebc2810515098e01682630359001e003836d038d175607f81a48943019c2504455809a11521cdc28d01b607940f7c19107360d32045c08b03dd174e16e83ba82b305940ac431184ce1742187c05104f20c42043c087061d0cae19580ec80bf014402f41c780a209e40e345d182ae03da2dec15702a116b60d980350385053e041814f09e603c22cdc01f0b7913ce19f832887530ef417b8346874b03642cd4391849a007c279438d84aa0afa1a8c3510749068e2d6838d06ba068a143c27b050d0c1601380ff06090dd609980ec86c30e4414343398672071a074c3a901d1069e0d380ec85fb0d8417e403184fa00c41ba411d866e04722e6c3070b99173e10285ba8b9b00a402045cb809e017a2e4c0130295170e13e81c6854708fc15144978486125c0a5432d80fa170a151c2a30b910c461948331065a0d04188836b038e017c0f282868b8f093400f85c689ef13dc061406180a20182279c4f301e1172616582030569171e0d380f080c30cc418880608b730c3402f447b812616e415a417582ea11ea186c30d0659108607781a786620d740d342bf854e0afa0bbc423084205dc21845c585960eb22e1c0930632052a2e0c01b01260c640774385859e0eb205ac04d016907ae152808303d50cbe15a8385065d16fe153819e85eb0d4417a4323803e068c19180ec828b0394071814481d3006c074430580820ea407741a5804e0054020830503490c5618a81908b7b09340d445b38a0a04cc29645b1858a0b5a2d7c2dd05d1151e03681e289ff147c27f81290a8d045e0db81b5022d04660db81b502310bee17d81a6894f0a0409040bd85c602f2243c2a905790ae612a82b8885f0b741754357844a03120a3c06d028d0c4e02f831306bd0bee13882fb06ad0eb6253842f090e03641de8349070e0d3c190834502fe0eb22d1c2390579166e0c780c509ef0c841a744f3864606a205fc0bf01a91286148813c892f09c4195c2fb06550ef60bf818e8777063c17583b9870e0d221dac24d003e068c077832386660d7a164c06703b90846164809b0421047e08f8146844b0c8c1da40bd817a08921dbc0d301610ebe01980f4875b128424b80bb05ba088c06181fd05d10e9e05d83a385ba0892144c39105110e7e06c818e862b0c541a7404b809601da1cdc38905350e661a88398872f15740ff8558872b07a4111439389e613bc0ff84f685ff0bfc1ad433b85ba088a18fc0d301690416082852c80630cec18f402f805e00c406a4383849e09d21c0c2490b790dfe0d8821882a7148412485308017023415581528013002400580948603014c1804365831616ba1a9c0dd06c9064e0c985a2829703742cd40e181c2052a074c0dd01d106460c38190827b062c09e411d81be047208dc0df023504fe0c5813e838f065c0e340ef81ba03ba075c0dd01d503c606e80f0829f03840a7418d830e06320d3c193034d068e0c981a283d706640f541ad832a06b2110c22704410896113822486a30d4c1a840cf8706033a190c38306410dc61c18370868b0e0c1bf431587060c52199c34506650c4e1a2831286130d14184431187020c421c4c39707290dde1d18376870f0ebc1d6437d875e0df2192c3b906490bde1dc82f686f70ee41bd438587260e6a1bcc39306f10db61cf836c861b0e7c186422d874e08b20c4c3a703110dce1d3837285eb0ef417a432787760bd2192c3b705e908b61c2822c863f0e2411642fd870e08b2067c327019d0bde19280ce813b0c7c04e400785fa001a0c4c2f7000d05ae0c4816a8447089c111420d84520832107c229041d0846114821083bb08ac0ee41c9832e07222d4c0e30b61067e0cf85b28b4309a42d0437584fa16a2160c24706e906be0ca81ae8243039409040e781ce0b020f6c19f03d903de07180f681f3038c07c412381ca048a0a8c0e702a107be0cf81ee82a7039c0a941b3833a06ca0f9c19f03e516de0ce85b6866b0e8c19a45bd856a06a41ae839c8b7701f418e45b986360e722dbc03d04d206ca0d4c19303510c8e1a9832287430e8c1d045b584ce09d218ec193003a024c18e81a886770d1419d45b3811607ca2d8c03301ed0536070814c83e3067c0f8430787020c1a2d7c063027d16b61208270834b064c0d245ab814a085a180c19704fa0c042d4c0df00a604721aec38106b9169e06880b486cb01fc00d81fd06ca0c64049431b87020c6a18ec35f068a0c722ccc2690b311696147818b00c604f219fc3a7067d0c1618283568b4700540d34037833a00dc03681b28b43055c2cc433d87720cf22cfc5270a7603fc27840f581c603d22ccc0e30b31167603681e08b37090c07741af84c600b40d743a986560c161d4830487230dac196438f821603b21c5c22d071e0e9c1c2437581ba006409980f086df09e4143436b873e0e421b4c369074e0ca21b2c24b01e10d8e055821686330cbc043c39306310216043808501a90d861c0836486830e9c1b442f985f20d8219bc3a7066d0ce619c836a86070c0c1a042ff85fe0dd217dc2fb07150ce617d83628603071c19c830106dd02a60458094814f029c054800e8143028404f800e8b3300f407b418f830e063a160c08902a10aee16082310575153e27e81330a9d04be27c852f025e146a076c0dd01d9) (ReplayFast.packedGroup 6 0x13fc0938131025a146a140c24709e904862538281024205120e5c1cb03c101be006806e85fb0b1c1a8409184860242164c28104750afe12c82be853f16c42c14245849617720a1c2790285024e2e58093061504a628185270252152a043c279032e0914150838b06dd017e00b808700bd0a460b6800a819b023415585bc802b0054066424d849a16ea02bc05701a903ae12380ea84c30b3c1c0422b803216e2104c2090921063e009830482b70c240ad40338066063a013c013004e03fc020418f82260c420adc209035d033603980cc828f006c24b40c987660d141d883770191051602b858881cb0944243403187c60f040a38031024a05140eb80e502e60f7c1ec80db031e0d3c1a38345067a16940728183079e05a418083a707b9028e051815a835b036c05d831280630f7c01881ad079a0f141e582b1077e0f0c0728173077a0d241c385af079106b60f283e507de03940b9831906920e1c1e983ed07d20fac15883b880630f041ed8145052208ac1e780d707c603940b9818b030a060c1ec812502d20ef41ee834f068e0d2416e85d3068a0dc419e8325070e0ba412283a705921284130829f006101ae035800e831b0bf40d640118022010202cc18d00b102860c680a0814f0634053400f831a003a11dc18d0475010e1378042877305fc2d74147830a039209bc0db032104be06384e081bf0574097403181be00c207ac14701e9049e27e812709f103961dc80e5026d0ee61f1813702fa06041e84137826e0f521d4c2c5064907be0b0826f03dd05160a283d681cb039427f411584ce04542d4427184be090c0808270874b0934120852c867705e424442db893205fc2134225830e02ec1d440c983d2083c064833a833b058416d419b82fe08920c6c19b033a06f40df804d03190c561a38190862713dc18c40c381b202ec061411d80a20064126812904fa06a408e835485e7041c1da42ef80ba0e920bac2ef02e90856052821485df05fc0bb417582ea05da05fc141017e048a0c4c59d03110b061008390849309242e742b78b0a15fc0ff856c84eb079c2d54039814600e20c4c1890b6d09562e68330816b028c0b280b4846f087416c42338252171a114c2a100fe11ea021c34b069a0e841c4804305b1089605d83a4843708bc1c14193848e064a041c08309e614d20c9c01902660b020c6c237046609d20c4c3630b31034e02680b68127037c0278188810f021c04940cd8626064a063c0d304360ab4177822b044e03340638229098a12bc264843b02fe08940c6808f02ba029405940d381a6086c15b821b04a2096412a83b9044e08a41bf84b702c211540e14255877208a4113837f09b212dc179821b062a0954271431581a60adc10d42f384360ab417980c7052e0c521dcc37f044e08a426d40d381a612f20c6c2e90772063225ec229044e126a069c21b054e06c406941e38772063a069c0d303c50d460af85e4862b0644187c35105a9086e11382290436137411482270436139426d82b10995086e272822b044e086c0d8848c8437086418a822b044e131c25e40d381a6086a160c30f0581131e1158227098e0ac42644535854a053228bc2b107590b9606d82e50321141e06b818100ba031203ac0db00e90dfe0d8837f062b034c0f14075862a01d2022c1b10a8d010e178829a8003011400080428207141c29a81090206146218cc0db031d024600d80ef06320242275c2550b460a2a11ac2a703d9081628b820509d508be11782350515141e2af85070a3905660ac81908393035c0c0805d03910ffe24a847f07fe0e6c24542c985220b221bac24706e900f6134803c8a6b150407e852c8a0f040429a412f859a0b3c168858e825704bc095854f0252141a2a1c1010a85145e27581ff0402145a2c4c0ad01a914fe2958589020214fa210c24d084113ee282810109f50e661cc85688a27149c2c081010a750e6628f81010a6d04ae097812b0a9d0a660c783990531143e02985c283f701fc0fd831c89eb092c2c844978202125a0a9c153049609342b942058b16081428944eb8ae615bc101850e820b041427a84eb09d104162f681050a3117b608580ff0a8113ae085810109d50b6e13782da851304cc14441f3855607ca2d8c5270266140a2c6c52d0a9a04ac2c642db85b606422aec56f034e14aa166c55d0b120b342c5430d82520c32106c2c50419034616e80bb0445016606880d300b2028216dc35105b504de072813685cb0d442d841f3811a07ca169c32505ca0b4a0d3c24d034d17ae201817f07e917a615884268bcf0dc41a745e581b205fc0c6835105af0ac416b45e383a6070a07cc16501f1178615882e88bbf095c0e1412180aa04821bec2dd017608961748225018502ae055815a84bb097424b436985ca0c920d3c01f034d0d5e1be8348861b00642e5830d01d9072605d8357085d050e1b481c881ef08141c840f58b6e00dc0a14039807203da01ec03d01e905661a882d881e703cc0ac42fb84820bea0a7c2a5029d00c60cb803086470934191432d80360cb22d9c5b30b190dd600c83748bbb006c07742b980260ae20acc0a302b10ef606c83bc8bb7021404a41dd80ca079414681dc83d708240f54089811202522ecc01b0125172608585c886cf03ac0098331060e0102184c30906cd108600f84208b5b16b40de438f809a)) (q (ReplayFast.packedGroup 6 0x1e02d802b000e12d426a81e50986167403684d1038a02ec177846100be0d3c1a280bd023e12aa02fc0730969001e04e805b0056124c1a48387069e0d1419083470096031c05d82dd0746034428381c50b3a05dc00383f1096212fc0c3817f0772076c21783250586021a003c1e701ae07941f384ad02fe030c0cd85d300e2005c03f85ab044a001c04c84ba80b7012c1fb8411081a102c20281bf00b6012c20883f70096059a02dc2dd017603641a7834906420d141c380c3018a0e8c11182eb00fe0a1402f402b8096016c1fb8411081a0f1c1fd8171051e019c20281bf01b20ef4205834f068e08940cd85d306420cf414280c3027a04fc00b807b0056024a02dc0c70102016c2218441086a1074222843f03ca036c14782dd087203bc1bf8433087a02d41628415064a058418a405b8102031c02d84b509aa11bc26b84d103ca018c039c239073d018e261837f099e0b1405d82ef051e018c06b834f068e0d14067833d064a026c2d282e309520c0405a822108a6082c137812680b7124c06b808101760b7402d83f108d612c4031817f03360ef42e982ef044e0894039834b069e0d240478097066a0d141c380b101660e8c11183b9009a05740c9808708a2043412f810e8103061c0c5846480b7079416e80d7018e016c236846708ca0dfc0bf83bd0ba611a41a382950751016e11c80630176035c04084c107e612cc1bf839f0336174c1138225099a0d3c02d807b01320d1400383a2810302ec06b8081068e02761de847e81030a3c03182dd067a0dec17b83250b4a0d941d18223058a0b1c287802b01020db404e41718096101c208840b05ba05c41bf840882e3012c20683fb051e062c208840f07ee031c1628325068e059e1de8404800f065c028800682cb0874196415f842608a2002c01b048a17040028330815300840544159849e177a083c10706cd01be2ab85650ace158c29b856903ea097c0374149875a11dc0af8488824f05840ac40ef830e057c16382f5026d03b61258013020e03ba037c2d100dd029e15e82a7014d032e0ef81e1036e0eda030c01900c203b2038c0cb00e20312090c0bb072904260f582ff0b3503b600c80ec81eb03d425c8181086d03de123828906e903d60d9817d02f6111a073c2810a5e08f429640bf873a0c6c2ec40ad85260da2007c049001d027e2b681090afd01ae1d28521048615c2023c047009a00542758015030a011c0e1827301f600540b282310bae027c0b8812700d502ae2b683b50a4d01a623b82110939011e023804f802a13aa023c265002a086c1178069008e059c07381f30155011e0578205008e1744027838b075901a61328015043606f411780af0092011c01885ad00d202b40a48121030a081410d823901ed02b605683af017e03d2084c2010a2103e62c085270212156a00ac2bb03a6049400a80f906220e141844005860e001402041778982103c0f284d282e706540c640bf801a02fa0b4c527084215b207bc12701ed054e298856b026214220a8c4330886057c21a411d8b0a13c4293853b0496063a07fc5110b0a149c2c083710a7503de1cc835080df09040d14069801e01a40e5401585760054057820505060e5a027c5710a2a163c1248554802b01dc15d81c3024a03fc09a815101f60744027820502a603dc037801502ed013e0b9811301f6023c0c18169023a08cc28b84a3086212240d68402802b013c00a40ff8386054408980fb024a069407f81a702ee0e0c0df41a581f604942ae80ff034e0e4c1b080730a1207fc28040ff8a3e13b407f8362823b054c0378177023a09f428c8521034a13a2035c06b06c5005613e80150a4109f6191827d0619005600a84e880df1524191851a801300242ed806f0129052601b8148870701cc277832309d10d8e2b1856b06a207fc2b3427d80e613ba07cc5310b8e15ca07ac22901ea03e20bbc4f90646140208ec5270ada140c2a5811d0af105d62938581021613c2035c17504fa05da034c06900d5028e051816684cb05440e141bf880a10440bf83f682a30e0c13281be81cf0d8c0b3409f81ce054404f80b0872f11fc21384990926036416d85d28717112c137849484f704542cc81bc80af0eb423f815f08e5015602a805681e309ec07843618bd60ff2078c24706c203c210cc247031d02960528218834f149c0d3856c86570cac2934381807606fa129c2530b69072614281c884270d8c2cc821284730b6c23f4231847208c21b8c2cb0259088605d82208313062401e436f81be0eb20f8c20703e10d4628f83230ac50cae2b682b7072109c61388243065503de2b685270b0a03dc288433b85da0eea188c5590a3a0c441c843398a8614ba18cc29f06310c461cb8560846308c414542cd862215c206fc0df059a157c1658560846714c42a88509046615ca18cc5270b8e15b2189c5050a5a04c42b443118a7204042904229807a09a407a422581b20892113c0d706250896113822483fb07f411442ef82f60bba185c1b308b90c2629585c70add0c1629185250a32149c029851a828b01540a2427d867611e2053c0a7042d08de162823684c7142c080850c83b305841d641b3883605fc23140ff81fe14da0a3c4fb09f103f6293853b01fa156a01dc03b014a06ca029c27d00a6076419c8262814302840078085016504b612f8146824f) (ReplayFast.packedGroup 6 0x15f200ec5270016154c0db85750012144403e857f0bb20c5c1b981eb0afa00142c282bf0015006e29380150b0200242888175065900662a980090a2200542c0801b0202052c19883070032009c27840198012144400a8581025a006c080814b06520be4005857f036e15d40b281ae802f002c002858504b2121a006c52701f600542c080050b0a002c12c80090a2215fc2438553065a07e40064015801600540dd84f0802b002428880150ab600fc01c401580160054129800b037613c400a81b50aea00a400485110a4e14ec2cf8219006a160c092821a802b15fc0048511001606ec27880050b0a149c07d81130a7608642c181170aea00b4010400b8a4e002c00285850012027c2b68511049a03942a9400b8012027c2b685110a4e002c12685528017002402085270ada027c288801d0b02014c1af8333002a005c005814a802f04440ab827a802b070c00484f1013e15b400285850a4e175429d801505e6156a00ac251022616d2002c0090a22149c12580050ada005400b80190b3e09240fd8553019a15f200cc015000a0024288803f0032160401d81bc80330054002856d0a4e092c00485110afe080c2cd824903f60c741aa85530afa01e417c8033055614ec0dc857503e206ba00bc005001214442bf82030155005600280090a2215fc10180ab001214442ad85270afe080c16780050ada0bcc278804101fa04540aa859b06be0c0c0ec8162800b149c12580090a22006c2bf8203055a001400a81bb0b020b2c0fe80ff0afa03342a9807d017e0a8a00ac005055a06ec1b74005801202dc27882ad023a15fc00485110a4e00142c0811304a500161018004801300240e98017002a15fc2c085c50b09005629380150032140a00ac009055a160c00b80310a4e1604121808f00e60734281829f0aa615e400f805104f2018400a80f70b7e035c2be837d02f2053a004c0090ada149c00b83b5006305d405780f8801315fc004856d056e07d42df857c80430e342be401f8af2160c281837500a2050a004c01f002e16042bf80090ab60b4407c852703a601cc2c18503053e154c00c807104ba09c40aa85750a7604642cc4009801202bc27840098afe00242c281f7003f02a42be40098012003615f857c8013005c01f81c1004209642c08527048603740cc81d300e607342c1850300ee154c2bc804500620a9413c8329068208b404a81c704b6003404281d70012029c01b40178afe005c2be801f03ee0aec2c2401f802e15f4293857f008e156c00f85850542092c167804f056a13c41ce81bb06ba012200fc527008e156c00b857d0afe01342a9801f0ada04242ba82f3037213c200fc0470ab6149c0e981b50376160c14f857509e2091c00f404d8a4e01cc154804d0ad9011e00b857d0afe011c0da8575042a0822023c5270ada0e440258046809f092c167832f01d9007e0148106802f16fc027804b002e1614293855b0062074c2b6801f056e093c2bf83b504c20cac07e829d0252099c164404f81520c62026c29f072101262cd856c808f011c14f404181f205a201dc4f10ada00ec08885a10492154a01dc56d003a09ac29d800b04be0bec165857e8073057404780b6806b006c0748040805b00b40ad8010802b08ac1ba400f801e012c00b400f80fe013c0258015046200ec12b8159037a07440078031009a012402c80b301be067c0c48038801f012c00a803b02b201fc12b81bd006a08bc0278031009a012406f800f0073002c20b845908ae0fe422481c908b5003e01c803d0282003a01dc07f0bc6012c00a828b04fe175c118803100fe00ec0e981bd009a012402c80b3033e057a01dc1d300fe013c00a80df0102002c118803b03da0614037403b802a01fc0de822f036200ec00a8231042e067c059408181ea0c2a03fc04b03a6011c00a821b00fe013418f407f849e0054145827f03c2074c023821b00fe01342d3407f802a08bc06a804d0701018e05c8063068605aa002c23f0216001203dc1ab007e0702039c021011101c604180ea80db04bc077406b825e02b2033c12f05a5018e09780ce80bf04bc1934055825e0c92029c2410351011609982b8805f04dc2f381dc802f074c02340138b92004c12a400f80aa0282005c00b001e005c296858d008a14fc01782c1059900be0078105036e15dc005854d0a82144c02981cd0af5005e005800f0a9a150408280170ae206dc2bb851300a6073c2bd40178206012c0d08046801f017c02581030a7e01140058147005e0b340358047002e06a41ac836b06b60de4007812b06720a1c137821e80bf074c0058139067204ac0178513052e117a017c045028e005c005800f020a14fc10082cd036e074c0e6851302560ce414b80f10609003e29981010a35002e07d800b0146040a005c1470576011408281030a7e019c1cc800b00c6017a005c04b028a00c4046800b02de00bc00740638182005c00a841902620c4c0a9823f00c5019e0828103028a0a440b6805f026a048a02fc045028e005c15d853f01ce018c02f858f0b0e16cc1a9405f8202151402f853c80c714b4298852900bf0b2c0fe4045820a040c05782630a2900ae20f847102fe11da003c05b0056001c2218441086a079406d8439008a10f421f82c500be06440b0815101e6105202fc44505ba10d40c380c7068e0c9414a82390775))) (q (q (ReplayFast.packedGroup 4 0x1c005c01d00b6145c00f80010016000c00c40078002061c01181e50576001c00780250946126c2158517058a08741de859706960d1c1d0801a804b036c01283e10862127416281e9043a009c0c882e506960d3c15782b306ee0e841a2820f041a0b64090809904da0b840b9402783b2052405a844e804b036c28b800502fe10a40f4821d05ca16540ce815d0116034c209402383ca0dfc2478001084a12341de8349070e05fc16e85e10915006e14b829500cd002616e82e907620eac1d0805505260b52000c4850002008c00d400188fe11f4000848506fe12041d682c5090608740f482bb0912002416e851701920d1417384e7052a017a011c1e50001002e025800a8043012c1ff401f80960d8200ec04b0805006e02583fc8033012c2004017856216ba00ac2ed0535004e0b0826f03de0644178830e80230ef41ab83a6801b0cec14c400b81b2036c1fa4009890612240688422800b036c001c1e30b5d000600b8527001a00542c080050b0a002c12c80090a2215fc26f855300fa006429d80e3003a13c40ba801b0b9202440fc801306520cc42be8575066e0cfc18382a704d200f42cc80110002140c11d813b02aa000c012802301ae01740608277023603840a682df00c500760048511000a1614005857f036e029400e81f9046a) (ReplayFast.packedGroup 3 0x109421580b5051a0b74002806d005500361de8349070e0d3c1a2817f001a005c06882750921003600583bd069a0e241a4838702fe001c15d84930936145c2f0837f0b26005400c848c80130b1400484a5092a10b410e82fd0bca11d40ec80b508990026162800b01b6061c003801b026e0d2c1a7834707420c8400e801f084e0b6c007800d0926002400880c300d6071404780210196075200fc2c5043a0b5a00ec00b003604dc1a583a106ee001c1038499043a08dc021826b089e02d403481ab071d006e00e801b004d00760ec844b016a015a00dc0070576145c10e85928033019413582d100ea01ec0174007875a)) (q (ReplayFast.packedGroup 1 0x5fc001849e800b002400580db000e001424e802706fe123c146839b005e07bc13581ab071e113a002c0070012002c06d800d0bd210a4009837f0826) (ReplayFast.packedGroup 0 0x20eb400580db000a129424a842d0a2e))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10645 : (runProg 5 (evenMask 217) (s10645,get4 s10645 0) p10645).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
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
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4621 := (m.poolC true [38, 41] [16] 0 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4665 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h70 h76 h82 h88 h90 h100 h102 h104 h106 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u76 Z791 76) 79) 112)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have u110 := (R u112 (R (R (R (R Z2502 u80 80) u104 104) u108 108) u111 111) 112)
  have u128 := (R u112 (R (R (R (R Z2505 u80 80) u104 104) u108 108) u111 111) 112)
  have u125 := (R u128 (R u127 Z3248 127) 128)
  have u123 := (R u128 (R u127 Z3249 127) 128)
  have u119 := (R u128 (R u127 Z3250 127) 128)
  have u95 := (R u128 (R u127 Z3252 127) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R u127 (R u112 Z3293 112) 127) 128)
  have u124 := (R u128 (R u127 (R u112 Z3296 112) 127) 128)
  have u120 := (R u128 (R u127 (R u112 Z3298 112) 127) 128)
  have u96 := (R u128 (R u127 (R u112 Z3300 112) 127) 128)
  have u46 := (R u110 Z2348 110)
  have u109 := (R u112 (R u110 (R u102 Z2376 102) 110) 112)
  have u78 := (R u112 (R u110 (R u102 Z2389 102) 110) 112)
  have good : Claims4 f s10645 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z2151,(R (R (R Z4821 u26 26) u90 90) u109 109),(R u1 Z3 1)⟩,⟨(R u1 Z421 1),(R u113 Z2733 113),(R (R (R Z5536 u26 26) u90 90) u96 96),(R u1 Z421 1)⟩,⟨Z974,Z3326,(R (R (R Z6949 u24 24) u70 70) u88 88),Z974⟩,⟨Z1520,Z3756,(R (R (R Z7549 u24 24) u88 88) u104 104),Z1520⟩⟩,⟨⟨(R u65 Z70 65),(R Z2317 u46 46),(R (R (R Z5103 u26 26) u78 78) u90 90),(R u65 Z70 65)⟩,⟨(R u79 (R u76 Z543 76) 79),(R u49 Z2920 49),(R (R (R (R Z5579 u26 26) u90 90) u109 109) u124 124),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1072,Z3456,(R (R (R Z7205 u24 24) u82 82) u88 88),Z1072⟩,⟨Z1712,Z3860,Z1712,Z1712⟩⟩,⟨⟨(R (R Z165 u12 12) u36 36),(R u49 Z2544 49),(R (R (R Z5175 u78 78) u106 106) u120 120),(R (R Z165 u12 12) u36 36)⟩,⟨Z688,(R (R (R (R Z3017 u90 90) u106 106) u124 124) u126 126),(R (R Z5821 u106 106) u124 124),Z688⟩,⟨Z1167,Z3587,(R (R Z7317 u24 24) u88 88),Z1167⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R Z3994 u26 26) u90 90),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩⟩,⟨⟨(R Z272 u38 38),(R u49 Z2608 49),(R (R Z5402 u106 106) u126 126),(R Z272 u38 38)⟩,⟨(R u49 (R u1 Z831 1) 49),(R u63 Z3138 63),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1412,Z3642,(R (R Z7511 u24 24) u88 88),Z1412⟩,⟨(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z4417 u26 26) u90 90) u126 126),(R (R (R Z2027 u104 104) u111 111) u119 119),(R (R (R Z2027 u104 104) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z2191,(R Z4883 u106 106),(R u65 Z19 65)⟩,⟨(R u65 Z440 65),(R Z2778 u38 38),(R (R (R (R Z5541 u26 26) u90 90) u96 96) u126 126),(R u65 Z440 65)⟩,⟨Z985,Z3359,(R (R (R Z6958 u24 24) u70 70) u88 88),Z985⟩,⟨(R u63 (R u15 Z1569 15) 63),Z3774,(R (R (R Z7558 u24 24) u88 88) u108 108),(R u63 (R u15 Z1569 15) 63)⟩⟩,⟨⟨(R u1 Z92 1),(R u63 (R u15 Z2420 15) 63),(R (R (R Z5109 u26 26) u78 78) u90 90),(R u1 Z92 1)⟩,⟨(R u79 Z556 79),(R u113 Z2947 113),(R (R Z5637 u106 106) u126 126),(R u79 Z556 79)⟩,⟨Z1082,Z3488,(R (R (R Z7209 u24 24) u82 82) u88 88),Z1082⟩,⟨(R Z1736 u36 36),Z3868,(R Z1736 u36 36),(R Z1736 u36 36)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),(R u49 Z2549 49),(R Z5206 u124 124),(R u100 (R u76 Z182 76) 100)⟩,⟨(R u15 Z731 15),(R u63 Z3037 63),(R (R Z5831 u109 109) u126 126),(R u15 Z731 15)⟩,⟨(R (R (R Z1180 u88 88) u95 95) u119 119),Z3615,(R (R Z7401 u24 24) u88 88),(R (R (R Z1180 u88 88) u95 95) u119 119)⟩,⟨(R Z1896 u38 38),(R Z4030 u109 109),(R Z1896 u38 38),(R Z1896 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),(R u113 Z2636 113),(R Z5488 u106 106),(R u79 Z341 79)⟩,⟨(R Z885 u26 26),(R (R Z3200 u46 46) u64 64),(R (R (R Z6750 u24 24) u82 82) u88 88),(R Z885 u26 26)⟩,⟨Z1447,Z3661,(R (R Z7519 u24 24) u88 88),Z1447⟩,⟨Z2084,(R Z4622 u106 106),Z2084,Z2084⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2214,(R (R Z4888 u106 106) u126 126),(R u1 Z37 1)⟩,⟨(R (R Z480 u12 12) u26 26),(R u63 Z2826 63),(R (R (R Z5566 u26 26) u90 90) u106 106),(R (R Z480 u12 12) u26 26)⟩,⟨Z1004,Z3378,(R (R (R Z7088 u24 24) u88 88) u104 104),Z1004⟩,⟨(R (R Z1631 u24 24) u64 64),Z3813,(R (R Z7566 u24 24) u88 88),(R (R Z1631 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z116 65),(R u113 Z2527 113),(R (R (R (R Z5114 u26 26) u78 78) u90 90) u126 126),(R u65 Z116 65)⟩,⟨(R (R (R u76 Z613 76) u80 80) u108 108),Z2977,(R (R (R Z5735 u96 96) u106 106) u120 120),(R (R (R u76 Z613 76) u80 80) u108 108)⟩,⟨Z1093,Z3495,(R (R (R Z7214 u24 24) u82 82) u88 88),Z1093⟩,⟨(R u100 Z1796 100),Z3876,(R u100 Z1796 100),(R u100 Z1796 100)⟩⟩,⟨⟨(R u1 Z201 1),(R u113 Z2569 113),(R (R Z5295 u106 106) u120 120),(R u1 Z201 1)⟩,⟨(R u79 Z747 79),Z3091,(R (R (R Z5846 u106 106) u109 109) u126 126),(R u79 Z747 79)⟩,⟨(R Z1285 u90 90),Z3619,(R (R Z7410 u24 24) u88 88),(R Z1285 u90 90)⟩,⟨(R u110 (R u102 Z1958 102) 110),(R (R Z4146 u78 78) u96 96),(R u110 (R u102 Z1958 102) 110),(R u110 (R u102 Z1958 102) 110)⟩⟩,⟨⟨Z357,(R Z2671 u36 36),(R (R (R Z5510 u26 26) u90 90) u96 96),Z357⟩,⟨(R Z889 u26 26),(R u63 Z3241 63),(R (R (R Z6799 u24 24) u88 88) u104 104),(R Z889 u26 26)⟩,⟨(R (R Z1495 u95 95) u125 125),Z3686,(R (R Z7528 u24 24) u88 88),(R (R Z1495 u95 95) u125 125)⟩,⟨(R Z2133 u106 106),(R (R Z4661 u106 106) u120 120),(R Z2133 u106 106),(R Z2133 u106 106)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z2240 u108 108) u111 111) u123 123),(R (R (R Z5074 u26 26) u78 78) u90 90),(R u1 Z41 1)⟩,⟨(R u15 Z530 15),(R (R Z2883 u24 24) u64 64),(R (R (R (R Z5571 u26 26) u90 90) u106 106) u126 126),(R u15 Z530 15)⟩,⟨(R (R Z1022 u82 82) u88 88),Z3417,(R (R (R Z7174 u24 24) u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z3832,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩⟩,⟨⟨(R u65 Z128 65),(R u113 Z2534 113),(R (R Z5165 u78 78) u106 106),(R u65 Z128 65)⟩,⟨(R u15 Z621 15),(R (R (R Z3013 u90 90) u124 124) u126 126),(R (R (R Z5752 u96 96) u124 124) u126 126),(R u15 Z621 15)⟩,⟨(R (R (R Z1125 u70 70) u82 82) u88 88),Z3524,(R (R Z7310 u24 24) u88 88),(R (R (R Z1125 u70 70) u82 82) u88 88)⟩,⟨(R u100 Z1854 100),Z3881,(R u100 Z1854 100),(R u100 Z1854 100)⟩⟩,⟨⟨(R Z244 u70 70),(R u113 Z2575 113),(R (R Z5310 u120 120) u124 124),(R Z244 u70 70)⟩,⟨(R u15 Z761 15),(R Z3096 u64 64),(R (R Z5854 u109 109) u120 120),(R u15 Z761 15)⟩,⟨(R (R Z1392 u95 95) u123 123),Z3635,(R (R Z7502 u24 24) u88 88),(R (R Z1392 u95 95) u123 123)⟩,⟨Z1978,(R (R (R Z4378 u26 26) u90 90) u96 96),Z1978,Z1978⟩⟩,⟨⟨Z406,(R u49 Z2706 49),(R (R (R Z5521 u26 26) u90 90) u96 96),Z406⟩,⟨Z969,Z3318,(R (R (R (R Z6903 u24 24) u70 70) u82 82) u88 88),Z969⟩,⟨Z1510,Z3729,(R (R (R Z7539 u24 24) u88 88) u104 104),Z1510⟩,⟨Z2140,(R Z4782 u124 124),Z2140,Z2140⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2152,(R (R (R Z4825 u26 26) u90 90) u126 126),(R u1 Z8 1)⟩,⟨(R u1 Z426 1),Z2753,(R (R (R (R Z5537 u26 26) u90 90) u96 96) u109 109),(R u1 Z426 1)⟩,⟨Z979,Z3328,(R (R (R (R Z6952 u24 24) u70 70) u88 88) u104 104),Z979⟩,⟨(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126),Z3763,(R (R (R Z7550 u24 24) u88 88) u104 104),(R (R (R (R Z1549 u78 78) u90 90) u96 96) u126 126)⟩⟩,⟨⟨(R u1 Z89 1),(R Z2318 u46 46),(R (R (R (R Z5104 u26 26) u78 78) u90 90) u96 96),(R u1 Z89 1)⟩,⟨(R u79 (R u76 Z544 76) 79),(R u49 Z2921 49),(R (R (R (R Z5580 u26 26) u90 90) u109 109) u126 126),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1074,Z3458,(R (R (R Z7206 u24 24) u82 82) u88 88),Z1074⟩,⟨(R (R Z1733 u36 36) u38 38),Z3861,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩⟩,⟨⟨(R (R Z166 u12 12) u36 36),(R u49 Z2545 49),(R (R (R Z5176 u78 78) u106 106) u124 124),(R (R Z166 u12 12) u36 36)⟩,⟨(R Z694 u46 46),(R u63 Z3023 63),(R (R Z5822 u106 106) u126 126),(R Z694 u46 46)⟩,⟨(R (R Z1176 u88 88) u95 95),Z3595,(R (R Z7318 u24 24) u88 88),(R (R Z1176 u88 88) u95 95)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z4006 u96 96),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩⟩,⟨⟨(R u15 Z308 15),(R u49 Z2610 49),(R (R Z5417 u124 124) u126 126),(R u15 Z308 15)⟩,⟨(R u113 (R u65 Z853 65) 113),(R u63 Z3140 63),(R (R Z6395 u24 24) u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1417 u12 12) u26 26),Z3644,(R (R Z7512 u24 24) u88 88),(R (R Z1417 u12 12) u26 26)⟩,⟨(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z4418 u26 26) u90 90) u126 126),(R (R (R Z2028 u104 104) u111 111) u119 119),(R (R (R Z2028 u104 104) u111 111) u119 119)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z2193,(R (R Z4884 u106 106) u109 109),(R u65 Z25 65)⟩,⟨(R u65 Z441 65),(R (R Z2801 u120 120) u126 126),(R (R (R Z5559 u26 26) u90 90) u106 106),(R u65 Z441 65)⟩,⟨Z986,Z3372,(R (R (R Z7039 u24 24) u82 82) u88 88),Z986⟩,⟨(R u63 (R u15 Z1573 15) 63),Z3794,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u63 (R u15 Z1573 15) 63)⟩⟩,⟨⟨(R u1 Z102 1),(R u63 (R u15 Z2421 15) 63),(R (R (R (R Z5110 u26 26) u78 78) u90 90) u109 109),(R u1 Z102 1)⟩,⟨(R u79 Z557 79),(R u113 Z2958 113),(R (R Z5692 u106 106) u126 126),(R u79 Z557 79)⟩,⟨Z1083,Z3489,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),Z1083⟩,⟨Z1765,Z3873,Z1765,Z1765⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),(R u49 Z2550 49),(R (R (R Z5228 u26 26) u90 90) u106 106),(R u100 (R u76 Z185 76) 100)⟩,⟨(R u15 Z732 15),Z3085,(R (R Z5838 u106 106) u109 109),(R u15 Z732 15)⟩,⟨(R Z1256 u26 26),Z3616,(R (R (R Z7404 u24 24) u88 88) u104 104),(R Z1256 u26 26)⟩,⟨(R u102 Z1901 102),(R Z4042 u124 124),(R u102 Z1901 102),(R u102 Z1901 102)⟩⟩,⟨⟨(R u79 Z344 79),Z2647,(R (R Z5491 u106 106) u120 120),(R u79 Z344 79)⟩,⟨(R Z886 u26 26),(R (R Z3201 u46 46) u64 64),(R (R Z6765 u24 24) u88 88),(R Z886 u26 26)⟩,⟨Z1471,Z3663,(R (R Z7521 u24 24) u88 88),Z1471⟩,⟨Z2107,(R Z4630 u109 109),Z2107,Z2107⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z2236 u108 108) u111 111) u123 123),(R (R (R Z5059 u26 26) u78 78) u90 90),(R u1 Z38 1)⟩,⟨(R (R Z483 u12 12) u26 26),Z2860,(R (R (R (R Z5567 u26 26) u90 90) u106 106) u109 109),(R (R Z483 u12 12) u26 26)⟩,⟨Z1005,Z3380,(R (R (R Z7090 u24 24) u88 88) u108 108),Z1005⟩,⟨(R u49 (R u1 Z1669 1) 49),Z3823,(R (R Z7826 u104 104) u108 108),(R u49 (R u1 Z1669 1) 49)⟩⟩,⟨⟨(R u65 Z117 65),(R u113 Z2528 113),(R (R Z5120 u78 78) u106 106),(R u65 Z117 65)⟩,⟨(R (R (R u76 Z614 76) u80 80) u108 108),Z2979,(R (R (R Z5736 u96 96) u106 106) u124 124),(R (R (R u76 Z614 76) u80 80) u108 108)⟩,⟨Z1095,Z3496,(R (R Z7293 u24 24) u88 88),Z1095⟩,⟨Z1817,Z3878,Z1817,Z1817⟩⟩,⟨⟨(R u1 Z213 1),(R u113 Z2570 113),(R (R Z5297 u106 106) u126 126),(R u1 Z213 1)⟩,⟨(R u79 Z751 79),(R Z3092 u64 64),(R (R (R Z5850 u106 106) u120 120) u124 124),(R u79 Z751 79)⟩,⟨(R Z1286 u90 90),Z3620,(R (R (R Z7494 u24 24) u88 88) u104 104),(R Z1286 u90 90)⟩,⟨(R u110 (R u102 Z1967 102) 110),(R Z4158 u78 78),(R u110 (R u102 Z1967 102) 110),(R u110 (R u102 Z1967 102) 110)⟩⟩,⟨⟨Z366,(R u100 Z2689 100),(R (R (R Z5514 u26 26) u90 90) u106 106),Z366⟩,⟨Z948,(R u63 Z3242 63),(R (R (R Z6801 u24 24) u88 88) u108 108),Z948⟩,⟨Z1500,Z3697,(R (R Z7530 u24 24) u88 88),Z1500⟩,⟨(R (R Z2134 u106 106) u109 109),(R (R Z4665 u106 106) u124 124),(R (R Z2134 u106 106) u109 109),(R (R Z2134 u106 106) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z2241 u111 111) u123 123),(R (R Z5086 u78 78) u124 124),(R u1 Z43 1)⟩,⟨(R u15 Z531 15),(R (R Z2884 u24 24) u64 64),(R (R (R Z5572 u26 26) u90 90) u109 109),(R u15 Z531 15)⟩,⟨Z1046,Z3418,(R (R (R Z7188 u24 24) u82 82) u88 88),Z1046⟩,⟨(R u113 (R u65 Z1695 65) 113),Z3847,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩⟩,⟨⟨(R u65 Z129 65),(R u113 Z2540 113),(R (R Z5167 u78 78) u109 109),(R u65 Z129 65)⟩,⟨(R u15 Z622 15),(R (R (R (R Z3014 u90 90) u106 106) u124 124) u126 126),(R Z5817 u106 106),(R u15 Z622 15)⟩,⟨Z1129,Z3525,(R (R (R Z7313 u24 24) u88 88) u104 104),Z1129⟩,⟨(R u100 Z1860 100),Z3885,(R u100 Z1860 100),(R u100 Z1860 100)⟩⟩,⟨⟨Z258,Z2594,(R (R Z5312 u124 124) u126 126),Z258⟩,⟨(R u15 Z766 15),(R Z3097 u64 64),(R (R Z5855 u109 109) u124 124),(R u15 Z766 15)⟩,⟨(R (R Z1393 u95 95) u123 123),Z3637,(R (R (R Z7505 u24 24) u88 88) u104 104),(R (R Z1393 u95 95) u123 123)⟩,⟨Z1980,(R (R Z4390 u26 26) u90 90),Z1980,Z1980⟩⟩,⟨⟨(R u1 Z408 1),(R u49 Z2707 49),(R (R (R Z5531 u26 26) u90 90) u126 126),(R u1 Z408 1)⟩,⟨Z970,Z3320,(R (R (R Z6918 u24 24) u70 70) u88 88),Z970⟩,⟨Z1514,Z3733,(R (R Z7543 u24 24) u88 88),Z1514⟩,⟨Z2145,(R Z4806 u106 106),Z2145,Z2145⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2156,(R (R Z4852 u96 96) u106 106),(R u1 Z9 1)⟩,⟨(R u65 Z434 65),Z2768,(R (R (R (R Z5539 u26 26) u90 90) u96 96) u120 120),(R u65 Z434 65)⟩,⟨Z980,Z3352,(R (R (R Z6956 u24 24) u70 70) u88 88),Z980⟩,⟨(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126),Z3765,(R (R (R Z7551 u24 24) u88 88) u104 104),(R (R (R (R Z1552 u78 78) u90 90) u96 96) u126 126)⟩⟩,⟨⟨(R u1 Z90 1),(R Z2319 u46 46),(R (R (R Z5107 u26 26) u78 78) u90 90),(R u1 Z90 1)⟩,⟨(R u79 (R u76 Z545 76) 79),(R u49 Z2932 49),(R (R (R (R Z5585 u26 26) u90 90) u120 120) u126 126),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1076,Z3460,(R (R (R Z7207 u24 24) u82 82) u88 88),Z1076⟩,⟨(R (R Z1734 u36 36) u38 38),Z3864,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩⟩,⟨⟨(R (R Z167 u12 12) u36 36),(R u49 Z2546 49),(R (R (R Z5177 u78 78) u106 106) u126 126),(R (R Z167 u12 12) u36 36)⟩,⟨(R Z695 u46 46),(R u63 Z3024 63),(R Z5823 u109 109),(R Z695 u46 46)⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z3613,(R (R Z7319 u24 24) u88 88),(R (R (R Z1177 u88 88) u95 95) u119 119)⟩,⟨Z1871,(R Z4022 u106 106),Z1871,Z1871⟩⟩,⟨⟨(R u15 Z309 15),(R u113 Z2623 113),(R (R Z5457 u96 96) u106 106),(R u15 Z309 15)⟩,⟨(R u113 (R u65 Z856 65) 113),Z3182,(R (R Z6399 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u76 Z1428 76),Z3649,(R (R Z7516 u24 24) u88 88),(R u76 Z1428 76)⟩,⟨Z2040,(R Z4522 u96 96),Z2040,Z2040⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2210,(R (R Z4886 u106 106) u120 120),(R u65 Z28 65)⟩,⟨(R u65 Z452 65),(R u63 Z2814 63),(R (R (R Z5561 u26 26) u90 90) u109 109),(R u65 Z452 65)⟩,⟨(R Z991 u24 24),Z3375,(R (R Z7054 u24 24) u88 88),(R Z991 u24 24)⟩,⟨(R Z1629 u64 64),Z3799,(R (R Z7564 u24 24) u88 88),(R Z1629 u64 64)⟩⟩,⟨⟨(R u1 Z104 1),(R u49 Z2524 49),(R (R (R (R Z5112 u26 26) u78 78) u90 90) u120 120),(R u1 Z104 1)⟩,⟨(R u76 Z599 76),Z2965,(R (R Z5725 u96 96) u106 106),(R u76 Z599 76)⟩,⟨Z1084,Z3491,(R (R (R Z7212 u24 24) u82 82) u88 88),Z1084⟩,⟨(R Z1788 u36 36),Z3874,(R Z1788 u36 36),(R Z1788 u36 36)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),(R u49 Z2551 49),(R (R (R Z5232 u26 26) u90 90) u120 120),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u15 Z734 15),Z3086,(R (R Z5841 u106 106) u124 124),(R u15 Z734 15)⟩,⟨(R Z1259 u26 26),Z3617,(R (R Z7408 u24 24) u88 88),(R Z1259 u26 26)⟩,⟨(R u110 (R u102 Z1955 102) 110),(R Z4046 u126 126),(R u110 (R u102 Z1955 102) 110),(R u110 (R u102 Z1955 102) 110)⟩⟩,⟨⟨(R u79 Z346 79),Z2652,(R (R Z5492 u106 106) u124 124),(R u79 Z346 79)⟩,⟨Z887,(R u63 Z3238 63),(R (R Z6795 u24 24) u88 88),Z887⟩,⟨Z1478,Z3665,(R (R (R Z7524 u24 24) u88 88) u104 104),Z1478⟩,⟨(R (R Z2130 u106 106) u109 109),(R Z4642 u124 124),(R (R Z2130 u106 106) u109 109),(R (R Z2130 u106 106) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z2237 u108 108) u111 111),(R (R Z5066 u78 78) u106 106),(R u1 Z39 1)⟩,⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z2862,(R (R (R (R Z5569 u26 26) u90 90) u106 106) u120 120),(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨Z1006,Z3397,(R (R Z7092 u24 24) u88 88),Z1006⟩,⟨(R u49 (R u1 Z1675 1) 49),Z3829,(R Z7836 u108 108),(R u49 (R u1 Z1675 1) 49)⟩⟩,⟨⟨(R u65 Z118 65),(R u113 Z2530 113),(R (R (R Z5141 u78 78) u96 96) u106 106),(R u65 Z118 65)⟩,⟨(R (R (R u76 Z616 76) u80 80) u108 108),(R Z2989 u26 26),(R (R (R Z5737 u96 96) u106 106) u126 126),(R (R (R u76 Z616 76) u80 80) u108 108)⟩,⟨Z1111,Z3510,(R (R Z7308 u24 24) u88 88),Z1111⟩,⟨(R u100 Z1847 100),Z3879,(R u100 Z1847 100),(R u100 Z1847 100)⟩⟩,⟨⟨(R u65 Z232 65),(R u113 Z2572 113),(R Z5298 u109 109),(R u65 Z232 65)⟩,⟨(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111),(R Z3093 u64 64),(R (R (R Z5851 u106 106) u120 120) u126 126),(R (R (R (R u79 Z757 79) u80 80) u95 95) u111 111)⟩,⟨Z1341,Z3632,(R (R Z7498 u24 24) u88 88),Z1341⟩,⟨(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R Z4258 u26 26) u90 90),(R (R u102 (R Z1973 u70 70) 102) u104 104),(R (R u102 (R Z1973 u70 70) 102) u104 104)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z2695 u120 120) u124 124),(R (R (R Z5518 u26 26) u90 90) u120 120),(R Z378 u24 24)⟩,⟨Z966,(R (R u63 Z3247 63) u64 64),(R (R Z6803 u24 24) u88 88),Z966⟩,⟨Z1503,Z3703,(R (R (R Z7532 u24 24) u88 88) u104 104),Z1503⟩,⟨Z2138,(R (R (R Z4754 u26 26) u78 78) u90 90),Z2138,Z2138⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2245,(R (R Z5095 u78 78) u106 106),(R u1 Z44 1)⟩,⟨(R Z536 u12 12),Z2912,(R (R (R Z5576 u26 26) u90 90) u126 126),(R Z536 u12 12)⟩,⟨Z1048,Z3420,(R (R (R Z7203 u24 24) u82 82) u88 88),Z1048⟩,⟨(R u113 (R u65 Z1701 65) 113),Z3848,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩⟩,⟨⟨(R u65 Z130 65),(R u49 Z2542 49),(R (R Z5172 u78 78) u106 106),(R u65 Z130 65)⟩,⟨(R u15 Z634 15),(R (R (R Z3015 u90 90) u106 106) u124 124),(R (R Z5818 u106 106) u109 109),(R u15 Z634 15)⟩,⟨(R Z1153 u24 24),Z3536,(R (R Z7314 u24 24) u88 88),(R Z1153 u24 24)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z3886,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩⟩,⟨⟨Z261,(R u49 Z2597 49),(R (R Z5371 u96 96) u124 124),Z261⟩,⟨(R u49 (R u1 Z821 1) 49),(R u63 Z3127 63),(R (R Z5856 u109 109) u126 126),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1394,Z3639,(R (R (R Z7507 u24 24) u88 88) u108 108),Z1394⟩,⟨Z2002,(R (R (R Z4402 u26 26) u90 90) u109 109),Z2002,Z2002⟩⟩,⟨⟨(R u1 Z414 1),(R u49 Z2719 49),(R (R (R Z5534 u26 26) u90 90) u96 96),(R u1 Z414 1)⟩,⟨Z972,Z3321,(R (R (R Z6932 u24 24) u70 70) u88 88),Z972⟩,⟨Z1515,Z3735,(R (R (R Z7546 u24 24) u88 88) u104 104),Z1515⟩,⟨Z2146,(R (R (R Z4815 u26 26) u90 90) u96 96),Z2146,Z2146⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2189,(R Z4876 u106 106),(R u1 Z18 1)⟩,⟨(R u65 Z437 65),(R Z2776 u38 38),(R (R (R (R Z5540 u26 26) u90 90) u96 96) u124 124),(R u65 Z437 65)⟩,⟨Z984,Z3357,(R (R (R Z6957 u24 24) u70 70) u88 88),Z984⟩,⟨(R u63 (R u15 Z1563 15) 63),Z3773,(R (R Z7554 u24 24) u88 88),(R u63 (R u15 Z1563 15) 63)⟩⟩,⟨⟨(R u1 Z91 1),(R u63 (R u15 Z2417 15) 63),(R (R (R (R Z5108 u26 26) u78 78) u90 90) u106 106),(R u1 Z91 1)⟩,⟨(R u79 Z551 79),(R u113 Z2946 113),(R (R (R (R Z5586 u26 26) u90 90) u124 124) u126 126),(R u79 Z551 79)⟩,⟨Z1081,Z3465,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),Z1081⟩,⟨(R (R Z1735 u36 36) u38 38),Z3866,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩⟩,⟨⟨(R u100 (R u76 Z176 76) 100),(R u49 Z2548 49),(R (R (R Z5192 u78 78) u124 124) u126 126),(R u100 (R u76 Z176 76) 100)⟩,⟨(R u15 Z730 15),(R u63 Z3025 63),(R (R Z5830 u109 109) u124 124),(R u15 Z730 15)⟩,⟨(R (R (R Z1179 u88 88) u95 95) u119 119),Z3614,(R (R Z7400 u24 24) u88 88),(R (R (R Z1179 u88 88) u95 95) u119 119)⟩,⟨(R Z1894 u38 38),(R Z4023 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩⟩,⟨⟨(R u15 Z320 15),(R u113 Z2624 113),(R Z5481 u106 106),(R u15 Z320 15)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z3198 u46 46) u64 64),(R Z6685 u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z1442 u90 90) u96 96) u124 124),Z3651,(R (R (R Z7517 u24 24) u88 88) u108 108),(R (R (R Z1442 u90 90) u96 96) u124 124)⟩,⟨Z2083,(R Z4621 u106 106),Z2083,Z2083⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2212,(R (R Z4887 u106 106) u124 124),(R u65 Z34 65)⟩,⟨Z459,(R u63 Z2815 63),(R (R (R Z5565 u26 26) u90 90) u126 126),Z459⟩,⟨(R Z996 u24 24),Z3376,(R (R Z7085 u24 24) u88 88),(R Z996 u24 24)⟩,⟨(R (R Z1630 u24 24) u64 64),Z3810,(R (R Z7565 u24 24) u88 88),(R (R Z1630 u24 24) u64 64)⟩⟩,⟨⟨(R u65 Z115 65),(R u113 Z2525 113),(R (R (R (R Z5113 u26 26) u78 78) u90 90) u124 124),(R u65 Z115 65)⟩,⟨(R u76 Z605 76),Z2968,(R (R Z5727 u96 96) u109 109),(R u76 Z605 76)⟩,⟨Z1086,Z3493,(R (R (R Z7213 u24 24) u82 82) u88 88),Z1086⟩,⟨(R Z1789 u36 36),Z3875,(R Z1789 u36 36),(R Z1789 u36 36)⟩⟩,⟨⟨(R u1 Z200 1),(R u113 Z2568 113),(R (R (R Z5234 u26 26) u90 90) u126 126),(R u1 Z200 1)⟩,⟨(R u15 Z741 15),Z3087,(R (R Z5842 u106 106) u126 126),(R u15 Z741 15)⟩,⟨(R Z1260 u26 26),Z3618,(R (R Z7409 u24 24) u88 88),(R Z1260 u26 26)⟩,⟨(R u102 Z1956 102),(R (R (R Z4134 u26 26) u78 78) u90 90),(R u102 Z1956 102),(R u102 Z1956 102)⟩⟩,⟨⟨Z349,Z2665,(R (R Z5493 u106 106) u126 126),Z349⟩,⟨(R Z888 u26 26),(R u63 Z3239 63),(R (R Z6796 u24 24) u88 88),(R Z888 u26 26)⟩,⟨Z1490,Z3668,(R (R (R Z7526 u24 24) u88 88) u108 108),Z1490⟩,⟨(R (R Z2131 u106 106) u109 109),(R Z4646 u126 126),(R (R Z2131 u106 106) u109 109),(R (R Z2131 u106 106) u109 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R Z2238 u108 108) u111 111) u123 123),(R (R Z5071 u78 78) u124 124),(R u1 Z40 1)⟩,⟨Z512,Z2871,(R (R (R (R Z5570 u26 26) u90 90) u106 106) u124 124),Z512⟩,⟨(R (R Z1019 u82 82) u88 88),Z3412,(R (R Z7094 u24 24) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z3830,(R Z7848 u108 108),(R u49 (R u1 Z1678 1) 49)⟩⟩,⟨⟨(R u65 Z127 65),(R u113 Z2532 113),(R (R (R Z5146 u78 78) u96 96) u124 124),(R u65 Z127 65)⟩,⟨(R (R (R u76 Z617 76) u80 80) u108 108),(R (R (R Z3012 u106 106) u124 124) u126 126),(R (R Z5738 u96 96) u109 109),(R (R (R u76 Z617 76) u80 80) u108 108)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z3517,(R (R Z7309 u24 24) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨(R u100 Z1848 100),Z3880,(R u100 Z1848 100),(R u100 Z1848 100)⟩⟩,⟨⟨(R u65 Z237 65),(R u113 Z2573 113),(R (R Z5305 u109 109) u124 124),(R u65 Z237 65)⟩,⟨(R u15 Z760 15),(R Z3094 u64 64),(R (R (R Z5852 u106 106) u124 124) u126 126),(R u15 Z760 15)⟩,⟨Z1369,Z3633,(R (R Z7501 u24 24) u88 88),Z1369⟩,⟨Z1977,(R (R Z4314 u26 26) u90 90),Z1977,Z1977⟩⟩,⟨⟨(R (R (R (R Z405 u70 70) u80 80) u88 88) u104 104),Z2700,(R (R (R Z5520 u26 26) u90 90) u126 126),(R (R (R (R Z405 u70 70) u80 80) u88 88) u104 104)⟩,⟨Z967,Z3317,(R (R Z6805 u24 24) u88 88),Z967⟩,⟨Z1504,Z3719,(R (R Z7536 u24 24) u88 88),Z1504⟩,⟨Z2139,(R (R Z4761 u78 78) u106 106),Z2139,Z2139⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z2268 u12 12) u36 36) u48 48),(R (R (R Z5102 u26 26) u78 78) u90 90),(R u1 Z45 1)⟩,⟨(R u79 (R u76 Z539 76) 79),(R u49 Z2914 49),(R (R (R (R Z5578 u26 26) u90 90) u109 109) u120 120),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1051,Z3425,(R (R (R Z7204 u24 24) u82 82) u88 88),Z1051⟩,⟨(R u113 (R u65 Z1705 65) 113),Z3854,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩⟩,⟨⟨Z141,(R u49 Z2543 49),(R (R (R Z5173 u78 78) u106 106) u109 109),Z141⟩,⟨(R u79 Z656 79),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R Z5820 u106 106) u120 120),(R u79 Z656 79)⟩,⟨(R Z1154 u24 24),Z3553,(R (R (R Z7315 u24 24) u88 88) u108 108),(R Z1154 u24 24)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),(R Z3978 u78 78),(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩⟩,⟨⟨(R Z270 u38 38),(R u49 Z2598 49),(R (R Z5400 u106 106) u120 120),(R Z270 u38 38)⟩,⟨(R u49 (R u1 Z830 1) 49),(R u63 Z3137 63),(R (R (R Z6373 u24 24) u88 88) u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1401,Z3641,(R (R Z7509 u24 24) u88 88),Z1401⟩,⟨(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z4410 u26 26) u90 90) u120 120),(R (R (R Z2024 u104 104) u111 111) u119 119),(R (R (R Z2024 u104 104) u111 111) u119 119)⟩⟩,⟨⟨(R u1 Z415 1),(R u113 Z2732 113),(R (R (R (R Z5535 u26 26) u90 90) u96 96) u106 106),(R u1 Z415 1)⟩,⟨Z973,Z3324,(R (R (R Z6948 u24 24) u70 70) u88 88),Z973⟩,⟨Z1516,Z3739,(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),Z1516⟩,⟨Z2150,(R (R (R Z4819 u26 26) u90 90) u106 106),Z2150,Z2150⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10645 ok10645)
