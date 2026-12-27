import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s34045 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3506557) (lf 1044946171204337738) (lf 90117)) (node (lf 160535408844804) (lf 127556167467103) (lf 160535408844804) (lf 160535408844804)) (node (lf 12396644407632502259728) (lf 118760812568650) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8389566517) (lf 8117450179329202356244) (lf 8389566517) (lf 8389566517))) (node (node (lf 2885902347) (lf 6863008536317934354460) (lf 2885902347) (lf 2885902347)) (node (lf 102816619602099) (lf 122605478903828) (lf 102816619602099) (lf 102816619602099)) (node (lf 9224371956933029609626) (lf 7748263089678137262088) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141304224653533) (lf 990899676335603748) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 12013756563) (lf 1753174) (lf 12013756563) (lf 12013756563)) (node (lf 3825655861) (lf 14967046180) (lf 3825655861) (lf 3825655861)) (node (lf 7852597349) (lf 9002920909869565952008) (lf 7852597349) (lf 7852597349)) (node (lf 3375377) (lf 909820588586516522) (lf 3375377) (lf 3375377))) (node (node (lf 51131384569877) (lf 9298239977124063477814) (lf 51131384569877) (lf 51131384569877)) (node (lf 125357748953220) (lf 1062954527366152242) (lf 125357748953220) (lf 125357748953220)) (node (lf 1941613) (lf 1044912086343876620) (lf 1941613) (lf 1941613)) (node (lf 3539273) (lf 8117513249515194957880) (lf 3539273) (lf 3539273)))) (node (node (node (lf 2483101701) (lf 105562780467216) (lf 1062977062656868432) (lf 2483101701)) (node (lf 126456052375686) (lf 909832137216704520) (lf 126456052375686) (lf 126456052375686)) (node (lf 7852499027) (lf 127556167467088) (lf 7852499027) (lf 7852499027)) (node (lf 7986896951) (lf 8560235087493820203028) (lf 7986896951) (lf 7986896951))) (node (node (lf 1206980094371930122) (lf 123155772080156) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 64325255864371) (lf 909832138022010900) (lf 64325255864371) (lf 64325255864371)) (node (lf 139103053766813) (lf 74770817515528) (lf 139103053766813) (lf 139103053766813)) (node (lf 2105583) (lf 1044950569250865188) (lf 2105583) (lf 2105583))) (node (node (lf 810733704834072708) (lf 98967723868206) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 67624059232299) (lf 909832139229970470) (lf 67624059232299) (lf 67624059232299)) (node (lf 1892455) (lf 9003001974662858768392) (lf 1892455) (lf 1892455)) (node (lf 3359007) (lf 97861904072754) (lf 3359007) (lf 3359007))) (node (node (lf 990879889489084564) (lf 123158187999296) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 126458200178822) (lf 107758515421244) (lf 126458200178822) (lf 126458200178822)) (node (lf 7584211023) (lf 828743699055018004) (lf 7584211023) (lf 7584211023)) (node (lf 3391829) (lf 990899676335603772) (lf 3391829) (lf 3391829)))) (node (node (node (lf 1006706695) (lf 8043681215233716191248) (lf 9003056064037875679324) (lf 1006706695)) (node (lf 1941645) (lf 1062924286098661384) (lf 1941645) (lf 1941645)) (node (lf 119311441748119) (lf 1098993765584724050) (lf 119311441748119) (lf 119311441748119)) (node (lf 1693423836420964408) (lf 882798990016725028) (lf 1693423836420964408) (lf 1693423836420964408))) (node (node (lf 9731956871) (lf 105565196386356) (lf 9731956871) (lf 9731956871)) (node (lf 64324987297813) (lf 1062930883168165908) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827023) (lf 6789203534629336137736) (lf 1827023) (lf 1827023)) (node (lf 8658067553) (lf 972878685722312742) (lf 8658067553) (lf 8658067553))) (node (node (lf 3825393685) (lf 9297996781644673400884) (lf 3825393685) (lf 3825393685)) (node (lf 68723839311925) (lf 882798991828877354) (lf 68723839311925) (lf 68723839311925)) (node (lf 7584161893) (lf 828739301008506892) (lf 7584161893) (lf 7584161893)) (node (lf 3195179) (lf 1098997068280528946) (lf 3195179) (lf 3195179))) (node (node (lf 1319055) (lf 8855419050058031251528) (lf 1319055) (lf 1319055)) (node (lf 128107668906121) (lf 127550328922172) (lf 128107668906121) (lf 128107668906121)) (node (lf 62129722695761) (lf 9002758786880050085908) (lf 62129722695761) (lf 62129722695761)) (node (lf 3162467) (lf 120960775323708) (lf 3162467) (lf 3162467)))) (node (node (node (lf 4899086345) (lf 109961632350236) (lf 4899086345) (lf 4899086345)) (node (lf 131403384938639) (lf 909832137485139980) (lf 131403384938639) (lf 131403384938639)) (node (lf 67626072694859) (lf 1062970465587028060) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727732019261) (lf 945857082320945188) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 9731940489) (lf 109963645616186) (lf 9731940489) (lf 9731940489)) (node (lf 65424633258023) (lf 6375833636) (lf 65424633258023) (lf 65424633258023)) (node (lf 843877) (lf 882780298319200264) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 9002956955159259398182) (lf 3187075) (lf 3187075))) (node (node (lf 10537361547) (lf 9298122882434240004148) (lf 10537361547) (lf 10537361547)) (node (lf 1564847) (lf 105015306321970) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 972878683977482252) (lf 7315742763) (lf 7315742763)) (node (lf 3178813) (lf 8560172056890246201400) (lf 3178813) (lf 3178813))) (node (node (lf 4362346525) (lf 138554572243056) (lf 4362346525) (lf 4362346525)) (node (lf 12322920488879407095822) (lf 990899682979577924) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 8255332403) (lf 7453313349478921994260) (lf 8255332403) (lf 8255332403)) (node (lf 3441009) (lf 972892981386952772) (lf 3441009) (lf 3441009))))) (node (node (node (node (lf 155659) (lf 3441023) (lf 118761349333072) (lf 155659)) (node (lf 30239724199943) (lf 860268901815189512) (lf 30239724199943) (lf 30239724199943)) (node (lf 12396716473473078722576) (lf 1044946177043005514) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 139104664461493) (lf 972888580119150612) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 11476770955) (lf 7084387479601361141788) (lf 11476770955) (lf 11476770955)) (node (lf 133603213615283) (lf 1004396185324437524) (lf 133603213615283) (lf 133603213615283)) (node (lf 68725987057755) (lf 6789068426640514777096) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153060609606975708) (lf 111056043720740) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1220629) (lf 2064508) (lf 1220629) (lf 1220629)) (node (lf 4362543157) (lf 127556167467044) (lf 4362543157) (lf 4362543157)) (node (lf 7315693637) (lf 1044909887320621064) (lf 7315693637) (lf 7315693637)) (node (lf 3490065) (lf 945849385739747370) (lf 3490065) (lf 3490065))) (node (node (lf 85837127663781805736280076) (lf 109963645616186) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 13893181575) (lf 122607895019576) (lf 13893181575) (lf 13893181575)) (node (lf 1639378441600868458) (lf 8560235083095773691916) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3293515) (lf 990910677626093624) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4630618117) (lf 123154966773776) (lf 1044953874899468370) (lf 4630618117)) (node (lf 1342130966965370923) (lf 74773166686216) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 7852417045) (lf 134153237332048) (lf 7852417045) (lf 7852417045)) (node (lf 16577781975) (lf 1062968269248233492) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731940491) (lf 8043744272225569259548) (lf 9731940491) (lf 9731940491)) (node (lf 29140480991253) (lf 81370236452884) (lf 29140480991253) (lf 29140480991253)) (node (lf 1135030266232520860) (lf 118756382900232) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056431) (lf 129756868476964) (lf 2056431) (lf 2056431))) (node (node (lf 188423) (lf 9297996778346138517550) (lf 188423) (lf 188423)) (node (lf 138001260044443) (lf 1004418176765280294) (lf 138001260044443) (lf 138001260044443)) (node (lf 16577798375) (lf 666609713080860684) (lf 16577798375) (lf 16577798375)) (node (lf 3522847) (lf 1098976173398392882) (lf 3522847) (lf 3522847))) (node (node (lf 270363) (lf 8043744292016778559552) (lf 270363) (lf 270363)) (node (lf 57729259970569) (lf 12818448444) (lf 57729259970569) (lf 57729259970569)) (node (lf 16175194343) (lf 81369229459476) (lf 16175194343) (lf 16175194343)) (node (lf 3539287) (lf 111056043720764) (lf 3539287) (lf 3539287)))) (node (node (node (lf 10134560903) (lf 117657408552976) (lf 10134560903) (lf 10134560903)) (node (lf 61026049810471) (lf 666609717040283660) (lf 61026049810471) (lf 61026049810471)) (node (lf 14430134423) (lf 122610312216668) (lf 14430134423) (lf 14430134423)) (node (lf 8389615675) (lf 118758664650788) (lf 8389615675) (lf 8389615675))) (node (node (lf 13892706443) (lf 117659824472116) (lf 13892706443) (lf 13892706443)) (node (lf 134702322573461) (lf 1098983322371915796) (lf 134702322573461) (lf 134702322573461)) (node (lf 12987084341976450695200) (lf 8560090965708674318344) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056833) (lf 91264834306086) (lf 1056833) (lf 1056833))) (node (node (lf 1261038684136980500) (lf 9298023803242437673012) (lf 1261038684136980500) (lf 1261038684136980500)) (node (lf 11658900736126696767540) (lf 93464864358442) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 132506789404873) (lf 945832893064970252) (lf 132506789404873) (lf 132506789404873)) (node (lf 3359023) (lf 101160438956088) (lf 3359023) (lf 3359023))) (node (node (lf 1269903) (lf 123159127523406) (lf 1269903) (lf 1269903)) (node (lf 1486246156383641610) (lf 909834889686761540) (lf 1486246156383641610) (lf 1486246156383641610)) (node (lf 13577380161132323209296) (lf 765693305882492948) (lf 13577380161132323209296) (lf 13577380161132323209296)) (node (lf 3178857) (lf 1098999263142838332) (lf 3178857) (lf 3178857)))) (node (node (node (lf 79174032212100) (lf 123155772080156) (lf 79174032212100) (lf 79174032212100)) (node (lf 1974447) (lf 945832893937762316) (lf 1974447) (lf 1974447)) (node (lf 138003542139091) (lf 1062977068226936936) (lf 138003542139091) (lf 138003542139091)) (node (lf 68727329366077) (lf 1098979471933243428) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 1204243) (lf 138550948364346) (lf 1204243) (lf 1204243)) (node (lf 135802102669491) (lf 122608700391460) (lf 135802102669491) (lf 135802102669491)) (node (lf 942183) (lf 118756383096840) (lf 942183) (lf 942183)) (node (lf 3293443) (lf 7453313361573549899818) (lf 3293443) (lf 3293443))) (node (node (lf 14698111123) (lf 9298167918430513791028) (lf 14698111123) (lf 14698111123)) (node (lf 96718788228421268288241696) (lf 1004410480989077554) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8255266859) (lf 76971183144972) (lf 8255266859) (lf 8255266859)) (node (lf 3375425) (lf 7748542339243313807416) (lf 3375425) (lf 3375425))) (node (node (lf 794657) (lf 8265123247394833252438) (lf 794657) (lf 794657)) (node (lf 1071978770998050958) (lf 1044942872669577284) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662547) (lf 8560117993903508357140) (lf 16443662547) (lf 16443662547)) (node (lf 3539313) (lf 990910678431400004) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1204357) (lf 6715317483540607893520) (lf 1098993765584617552) (lf 1204357)) (node (lf 1324114369164140550) (lf 74773166325768) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 12470512453668972421138) (lf 1098989372571549770) (lf 12470512453668972421138) (lf 12470512453668972421138)) (node (lf 134706416615604) (lf 945837291111841812) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 11476885643) (lf 9297996768450533867548) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376620331187) (lf 860288693830090772) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 68725718605853) (lf 666607517010395144) (lf 68725718605853) (lf 68725718605853)) (node (lf 1056887) (lf 115454224498724) (lf 1056887) (lf 1056887))) (node (node (lf 434197) (lf 138552827412566) (lf 434197) (lf 434197)) (node (lf 105565532897460) (lf 134153237332004) (lf 105565532897460) (lf 105565532897460)) (node (lf 6778560549) (lf 8560235080896750436360) (lf 6778560549) (lf 6778560549)) (node (lf 3490073) (lf 990910676686569514) (lf 3490073) (lf 3490073))) (node (node (lf 121506572230805) (lf 138550948364346) (lf 121506572230805) (lf 121506572230805)) (node (lf 15503909071) (lf 101161445752888) (lf 15503909071) (lf 15503909071)) (node (lf 16175177963) (lf 1044953870201847820) (lf 16175177963) (lf 16175177963)) (node (lf 3211601) (lf 8560280143281303289912) (lf 3211601) (lf 3211601)))) (node (node (node (lf 9463472261) (lf 7379508356586416799760) (lf 9003002015344788996178) (lf 9463472261)) (node (lf 11745452171) (lf 1004418174752014344) (lf 11745452171) (lf 11745452171)) (node (lf 7852302357) (lf 122610043732050) (lf 7852302357) (lf 7852302357)) (node (lf 7986913385) (lf 8707908119275567382548) (lf 7986913385) (lf 7986913385))) (node (node (lf 10537279629) (lf 102266258800686) (lf 10537279629) (lf 10537279629)) (node (lf 33538930286613) (lf 1004418175557320724) (lf 33538930286613) (lf 33538930286613)) (node (lf 1826911) (lf 972868788104249352) (lf 1826911) (lf 1826911)) (node (lf 2023647) (lf 1099005860212703268) (lf 2023647) (lf 2023647))) (node (node (lf 5838921751) (lf 123156980039726) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998013082) (lf 1044926379995160614) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16040911015) (lf 7453151215494289850380) (lf 16040911015) (lf 16040911015)) (node (lf 3260709) (lf 8117450195821876772914) (lf 3260709) (lf 3260709))) (node (node (lf 516123) (lf 117661166649416) (lf 516123) (lf 516123)) (node (lf 15638012101) (lf 14497079356) (lf 15638012101) (lf 15638012101)) (node (lf 16040943791) (lf 1062930883167944724) (lf 16040943791) (lf 16040943791)) (node (lf 3318163) (lf 14496170044) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1171591) (lf 138548129792016) (lf 1171591) (lf 1171591)) (node (lf 11745452199) (lf 122604942032908) (lf 11745452199) (lf 11745452199)) (node (lf 123159866687688) (lf 129756869156972) (lf 123159866687688) (lf 123159866687688)) (node (lf 16980598971) (lf 882803388063301668) (lf 16980598971) (lf 16980598971))) (node (node (lf 7600842263877932630150) (lf 102266795671606) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134152566751380) (lf 122606686879780) (lf 134152566751380) (lf 134152566751380)) (node (lf 123709890961569) (lf 7453313342881852227592) (lf 123709890961569) (lf 123709890961569)) (node (lf 17249050865) (lf 7748515307749944885286) (lf 17249050865) (lf 17249050865))) (node (node (lf 1269787) (lf 9298059832039456702516) (lf 1269787) (lf 1269787)) (node (lf 1564735) (lf 990896932791222314) (lf 1564735) (lf 1564735)) (node (lf 1080992019110461640) (lf 1098955282677268492) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3277107) (lf 1044936275599523896) (lf 3277107) (lf 3277107))) (node (node (lf 1564823) (lf 123159664394326) (lf 1564823) (lf 1564823)) (node (lf 120410416439435) (lf 107764957970500) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175177961) (lf 801722101559345172) (lf 16175177961) (lf 16175177961)) (node (lf 3178861) (lf 7748542345840383574084) (lf 3178861) (lf 3178861)))) (node (node (node (lf 109960827576454) (lf 6715425576528734748700) (lf 109960827576454) (lf 109960827576454)) (node (lf 131954281660560) (lf 990896930777956364) (lf 131954281660560) (lf 131954281660560)) (node (lf 138003542139035) (lf 1099005860212703327) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658419772) (lf 120952453562404) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 5570256915) (lf 131954281152576) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 12818448420) (lf 100617327796375) (lf 100617327796375)) (node (lf 1925349) (lf 1098953083654209544) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 8707691958588081111082) (lf 3227913) (lf 3227913))) (node (node (lf 8043618171440365453450) (lf 105565330604086) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 17248559289) (lf 945860937054306354) (lf 17248559289) (lf 17248559289)) (node (lf 15906726091) (lf 7748515293456293724172) (lf 15906726091) (lf 15906726091)) (node (lf 3506497) (lf 8707773031077955321912) (lf 3506497) (lf 3506497))) (node (node (lf 10805813393) (lf 105012756471820) (lf 10805813393) (lf 10805813393)) (node (lf 62128917192783) (lf 1098986069003329604) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846315731) (lf 81369229656084) (lf 16846315731) (lf 16846315731)) (node (lf 3449251) (lf 8560280149878373056580) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 80273610948740) (lf 95667175669776) (lf 134154915053648) (lf 80273610948740)) (node (lf 127005875298439) (lf 860288693024784392) (lf 127005875298439) (lf 127005875298439)) (node (lf 133055269986450) (lf 14496292944) (lf 133055269986450) (lf 133055269986450)) (node (lf 974963) (lf 1062930883168305172) (lf 974963) (lf 974963))) (node (node (lf 1155085) (lf 109961632350236) (lf 1155085) (lf 1155085)) (node (lf 1482805) (lf 122605479100436) (lf 1482805) (lf 1482805)) (node (lf 8389369885) (lf 8707529810309797806088) (lf 8389369885) (lf 8389369885)) (node (lf 974943) (lf 129749620490276) (lf 974943) (lf 974943))) (node (node (lf 810733704834072708) (lf 138553498501216) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12886417590) (lf 860285396503117862) (lf 12886417590) (lf 12886417590)) (node (lf 16443613413) (lf 1044953869933412360) (lf 16443613413) (lf 16443613413)) (node (lf 3391773) (lf 828760193340211250) (lf 3391773) (lf 3391773))) (node (node (lf 121506840682637) (lf 8043681241621995257920) (lf 121506840682637) (lf 121506840682637)) (node (lf 126458200178888) (lf 1044940129259290680) (lf 126458200178888) (lf 126458200178888)) (node (lf 16980517101) (lf 8707908114877520871436) (lf 16980517101) (lf 16980517101)) (node (lf 3162451) (lf 909834881834975292) (lf 3162451) (lf 3162451)))) (node (node (node (lf 13221601413) (lf 9297978747454954586128) (lf 1098999269853921372) (lf 13221601413)) (node (lf 1053944579064422538) (lf 1004423672310235144) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 12618104422856248672278) (lf 1044950569250971730) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528069060857757752) (lf 91263491948580) (lf 13872528069060857757752) (lf 13872528069060857757752))) (node (node (lf 3154255887) (lf 123156980039726) (lf 3154255887) (lf 3154255887)) (node (lf 64325255864341) (lf 990896931314827284) (lf 64325255864341) (lf 64325255864341)) (node (lf 778319) (lf 7231889363602151653384) (lf 778319) (lf 778319)) (node (lf 9445859000902036996286) (lf 828753594928267302) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 14429642887) (lf 8855256909476329340980) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504349) (lf 828755794152849450) (lf 33539064504349) (lf 33539064504349)) (node (lf 1908841) (lf 8117234002149041668108) (lf 1908841) (lf 1908841)) (node (lf 3211559) (lf 1044932977064804402) (lf 3211559) (lf 3211559))) (node (node (lf 778255) (lf 138551887888456) (lf 778255) (lf 778255)) (node (lf 15638012041) (lf 120952655151164) (lf 15638012041) (lf 15638012041)) (node (lf 8855513644349823500462) (lf 7231871355800711905300) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3473761) (lf 134148203872316) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (node (lf 16040452263) (lf 860288693293219852) (lf 16040452263) (lf 16040452263)) (node (lf 123159866687688) (lf 134154915053663) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846250171) (lf 1098976173398310948) (lf 16846250171) (lf 16846250171))) (node (node (lf 10035389081661512728588) (lf 117659958689846) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 65424767508531) (lf 122607492284452) (lf 65424767508531) (lf 65424767508531)) (node (lf 1013431976714764448) (lf 8117396129536604045320) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 17248952513) (lf 118758396526630) (lf 17248952513) (lf 17248952513))) (node (node (lf 6107144219) (lf 123157382692916) (lf 6107144219) (lf 6107144219)) (node (lf 516143) (lf 1062942977796333610) (lf 516143) (lf 516143)) (node (lf 1925227) (lf 6789203536828359393292) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 882806687403638840) (lf 3424567) (lf 3424567))) (node (node (lf 8191210140627507527822) (lf 131956025983066) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 128656686538890) (lf 1004418178778546244) (lf 128656686538890) (lf 128656686538890)) (node (lf 1990771) (lf 8707664924895688933396) (lf 1990771) (lf 1990771)) (node (lf 3309933) (lf 990899676335702084) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1812045835) (lf 98966515908636) (lf 1812045835) (lf 1812045835)) (node (lf 11289668611578937106450) (lf 1062926485121916940) (lf 11289668611578937106450) (lf 11289668611578937106450)) (node (lf 138003407790235) (lf 6789032397843495747592) (lf 138003407790235) (lf 138003407790235)) (node (lf 139105067245789) (lf 909834881834975268) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12013707411) (lf 123158724870216) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925142) (lf 115455096930340) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1990891) (lf 8117450172732132589576) (lf 1990891) (lf 1990891)) (node (lf 3195149) (lf 7453367404769078444074) (lf 3195149) (lf 3195149))) (node (node (lf 33537319477269) (lf 138550679928886) (lf 33537319477269) (lf 33537319477269)) (node (lf 125907571875973) (lf 990896933328093234) (lf 125907571875973) (lf 125907571875973)) (node (lf 16846250187) (lf 9002920912068589207564) (lf 16846250187) (lf 16846250187)) (node (lf 3195205) (lf 1044936275599687736) (lf 3195205) (lf 3195205))) (node (node (lf 15101075617) (lf 107764958093380) (lf 15101075617) (lf 15101075617)) (node (lf 53331750363153) (lf 122609103142986) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 1098959680723976212) (lf 2007157) (lf 2007157)) (node (lf 3219847) (lf 9003074065242245660740) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3539325) (lf 1098989367538090058) (lf 155653)) (node (lf 1315106070263537668) (lf 129755190755423) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12396716465226540187664) (lf 122610043666506) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 958517) (lf 8560172037099036901396) (lf 958517) (lf 958517))) (node (node (lf 5033517067) (lf 7084369465202851627036) (lf 5033517067) (lf 5033517067)) (node (lf 100617462112403) (lf 860278798225293332) (lf 100617462112403) (lf 100617462112403)) (node (lf 9224371956382669815962) (lf 9002641686692668473352) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527069) (lf 1044942872669356068) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 14161240211) (lf 1785946) (lf 14161240211) (lf 14161240211)) (node (lf 4362543159) (lf 120959097602084) (lf 4362543159) (lf 4362543159)) (node (lf 7047258181) (lf 945830694042075144) (lf 7047258181) (lf 7047258181)) (node (lf 3408145) (lf 972888581595545642) (lf 3408145) (lf 3408145))) (node (node (lf 51131384569869) (lf 105565599039546) (lf 51131384569869) (lf 51131384569869)) (node (lf 15302434948) (lf 1062947375842844722) (lf 15302434948) (lf 15302434948)) (node (lf 13429788193594314408036) (lf 1062926485121794060) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3162443) (lf 8560235107285029503032) (lf 3162443) (lf 3162443)))) (node (node (node (lf 4630585349) (lf 109960827043856) (lf 1099005860212703312) (lf 4630585349)) (node (lf 1035927981531652230) (lf 909801897895477256) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 6241804309) (lf 127550328922192) (lf 6241804309) (lf 6241804309)) (node (lf 7986667575) (lf 9002956945263654748180) (lf 7986667575) (lf 7986667575))) (node (node (lf 1206980094170578948) (lf 131951865233436) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 33538661834789) (lf 909808494965243924) (lf 33538661834789) (lf 33538661834789)) (node (lf 139103322218653) (lf 882780298319003656) (lf 139103322218653) (lf 139103322218653)) (node (lf 2105567) (lf 1098993765584617508) (lf 2105567) (lf 2105567))) (node (node (lf 98966516703364) (lf 8264952088618760306734) (lf 98966516703364) (lf 98966516703364)) (node (lf 94905178124558541550665754) (lf 1004413778718703654) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7047274535) (lf 8707908112678497615880) (lf 7047274535) (lf 7047274535)) (node (lf 3440927) (lf 118759201669170) (lf 3440927) (lf 3440927))) (node (node (lf 990879889489084556) (lf 131954281152576) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 1646665) (lf 122608700391484) (lf 1646665) (lf 1646665)) (node (lf 7584210991) (lf 81367887282196) (lf 7584210991) (lf 7584210991)) (node (lf 3359063) (lf 1044942872669356092) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1543577607) (lf 8265042144118633463824) (lf 9003074085033454960744) (lf 1543577607)) (node (lf 15839084684) (lf 1098983321566609416) (lf 15839084684) (lf 15839084684)) (node (lf 16577667287) (lf 1099000918718709842) (lf 16577667287) (lf 16577667287)) (node (lf 2056315) (lf 909820588183601188) (lf 2056315) (lf 2056315))) (node (node (lf 11745239183) (lf 109963242962996) (lf 11745239183) (lf 11745239183)) (node (lf 93091568025198314593337364) (lf 1062954525352886292) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1843297) (lf 801715504489578504) (lf 1843297) (lf 1843297)) (node (lf 8658067521) (lf 8707691956389057855526) (lf 8658067521) (lf 8658067521))) (node (node (lf 3825377289) (lf 105565196386356) (lf 3825377289) (lf 3825377289)) (node (lf 68723839311901) (lf 1004410480452206634) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258185) (lf 76969840771084) (lf 7047258185) (lf 7047258185)) (node (lf 3244331) (lf 9003001997752602951730) (lf 3244331) (lf 3244331))) (node (node (lf 1564833) (lf 9298140907827865796680) (lf 1564833) (lf 1564833)) (node (lf 1044953874296242312) (lf 129755190755388) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 70926084153425) (lf 6789167512429386874900) (lf 70926084153425) (lf 70926084153425)) (node (lf 3228003) (lf 127557845188668) (lf 3228003) (lf 3228003)))) (node (node (node (lf 9740205138888510980100) (lf 1277980) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8781505959233624260750) (lf 909804096918732812) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 104576584825608357357961242) (lf 1062972122370768988) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 70926889558077) (lf 118759604289572) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 10805715085) (lf 1523770) (lf 10805715085) (lf 10805715085)) (node (lf 93696104730989123407855638) (lf 14965768228) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 876645) (lf 909801896486076424) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 9003056034351061729318) (lf 3219847) (lf 3219847))) (node (node (lf 12550643867) (lf 8265123228703135580212) (lf 12550643867) (lf 12550643867)) (node (lf 1581121) (lf 122607492366386) (lf 1581121) (lf 1581121)) (node (lf 7449960523) (lf 8560117989505461846028) (lf 7449960523) (lf 7449960523)) (node (lf 3244349) (lf 8707746009480191049784) (lf 3244349) (lf 3244349))) (node (node (lf 6509830173) (lf 9298122896727891165262) (lf 6509830173) (lf 6509830173)) (node (lf 16040714443) (lf 990899676537126980) (lf 16040714443) (lf 16040714443)) (node (lf 7718199347) (lf 828743700665794580) (lf 7718199347) (lf 7718199347)) (node (lf 3457393) (lf 8117513256112264724548) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 1161938600137375748) (lf 3506559) (lf 990907372917112912) (lf 1161938600137375748)) (node (lf 56628540203047) (lf 666607518017028104) (lf 56628540203047) (lf 56628540203047)) (node (lf 1728595) (lf 1044946171204460618) (lf 1728595) (lf 1728595)) (node (lf 138554908754148) (lf 8560199058696801173524) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 13624254603) (lf 102265050841116) (lf 13624254603) (lf 13624254603)) (node (lf 133602810945683) (lf 860285395295158292) (lf 133602810945683) (lf 133602810945683)) (node (lf 53332555816989) (lf 666607515668217864) (lf 53332555816989) (lf 53332555816989)) (node (lf 1153060609606910172) (lf 945866977925742628) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1946329107) (lf 123159127523406) (lf 1946329107) (lf 1946329107)) (node (lf 466997) (lf 127550328922148) (lf 466997) (lf 466997)) (node (lf 7315693605) (lf 1062924286098538504) (lf 7315693605) (lf 7315693605)) (node (lf 3522833) (lf 118758664962090) (lf 3522833) (lf 3522833))) (node (node (lf 85837127663780156267462668) (lf 117660227125306) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 15503909065) (lf 882810542673657912) (lf 15503909065) (lf 15503909065)) (node (lf 1639378441399517284) (lf 8707809035685718540300) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3342667) (lf 1044953873154637880) (lf 3342667) (lf 3342667)))) (node (node (node (lf 2483200005) (lf 138548129792016) (lf 1062968273408983122) (lf 2483200005)) (node (lf 1342130966160039946) (lf 122604673957896) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 7852499013) (lf 134148203995216) (lf 7852499013) (lf 7852499013)) (node (lf 16577781943) (lf 1098997066267262996) (lf 16577781943) (lf 16577781943))) (node (node (lf 10537246859) (lf 8855419025868775440412) (lf 10537246859) (lf 10537246859)) (node (lf 64324987412517) (lf 122605479264276) (lf 64324987412517) (lf 64324987412517)) (node (lf 1135030266232520860) (lf 1044909887320260616) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 2056415) (lf 134154915053604) (lf 2056415) (lf 2056415))) (node (node (lf 450583) (lf 9298023799943902789678) (lf 450583) (lf 450583)) (node (lf 855786745484361882) (lf 118760074952742) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1908967) (lf 6789068428839538032652) (lf 1908967) (lf 1908967)) (node (lf 3178789) (lf 7453367409167124955186) (lf 3178789) (lf 3178789))) (node (node (lf 270359) (lf 8855446067257749012544) (lf 270359) (lf 270359)) (node (lf 57729796874249) (lf 6375997500) (lf 57729796874249) (lf 57729796874249)) (node (lf 16175194319) (lf 945837291111481364) (lf 16175194319) (lf 16175194319)) (node (lf 3391835) (lf 118760812396604) (lf 3391835) (lf 3391835)))) (node (node (node (lf 11208302727) (lf 119856431841296) (lf 11208302727) (lf 11208302727)) (node (lf 11142328850567594852390) (lf 1004384090159480844) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16577650839) (lf 127557845901416) (lf 16577650839) (lf 16577650839)) (node (lf 16980599027) (lf 1098971775351734308) (lf 16980599027) (lf 16980599027))) (node (node (lf 11745222791) (lf 123157382692916) (lf 11745222791) (lf 11745222791)) (node (lf 134702591025301) (lf 1098959680724262932) (lf 134702591025301) (lf 134702591025301)) (node (lf 106390194929471084095471648) (lf 9002812823478508863496) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 8657969249) (lf 1044926379994873894) (lf 8657969249) (lf 8657969249))) (node (node (lf 1261038683465875464) (lf 109963242962996) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 11658900736126696767516) (lf 945860936517435434) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 132506789388489) (lf 118756651335692) (lf 132506789388489) (lf 132506789388489)) (node (lf 3522863) (lf 945857082320977976) (lf 3522863) (lf 3522863))) (node (node (lf 1564827) (lf 131955220676686) (lf 1564827) (lf 1564827)) (node (lf 1486246157188947978) (lf 909834883244310596) (lf 1486246157188947978) (lf 1486246157188947978)) (node (lf 132507192107241) (lf 8707628896098669903892) (lf 132507192107241) (lf 132507192107241)) (node (lf 3211625) (lf 1062977062656868412) (lf 3211625) (lf 3211625)))) (node (node (node (lf 900799099506311300) (lf 131951865233436) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1581201) (lf 118760074739724) (lf 1581201) (lf 1581201)) (node (lf 121510733439131) (lf 1062977062656868447) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727329235005) (lf 107756703416356) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 3422724115) (lf 109964048269376) (lf 3422724115) (lf 3422724115)) (node (lf 101717107859607) (lf 111063492804644) (lf 101717107859607) (lf 101717107859607)) (node (lf 942187) (lf 990866690986704904) (lf 942187) (lf 942187)) (node (lf 3318163) (lf 828755795293700138) (lf 3318163) (lf 3318163))) (node (node (lf 12550627467) (lf 7084387493895012302902) (lf 12550627467) (lf 12550627467)) (node (lf 11806492703664705601568) (lf 909832140035276850) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7181262891) (lf 118756651532300) (lf 7181262891) (lf 7181262891)) (node (lf 3408193) (lf 972888582535069752) (lf 3408193) (lf 3408193))) (node (node (lf 4362346513) (lf 9298140915524447191126) (lf 4362346513) (lf 4362346513)) (node (lf 53331750412361) (lf 1062957277017636932) (lf 53331750412361) (lf 53331750412361)) (node (lf 16443662515) (lf 8707691946493453205524) (lf 16443662515) (lf 16443662515)) (node (lf 3252619) (lf 1044953873959944260) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138823) (lf 7379400270195359711248) (lf 120960775323728) (lf 1138823)) (node (lf 10847144912193109417990) (lf 122604673597448) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 133605361377491) (lf 115461539381328) (lf 133605361377491) (lf 133605361377491)) (node (lf 1135041812513980596) (lf 118757188567060) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 13624369291) (lf 105563585773596) (lf 13624369291) (lf 13624369291)) (node (lf 1089971177462849682) (lf 1004403881905946644) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 8389402717) (lf 7748299118475156291592) (lf 8389402717) (lf 8389402717)) (node (lf 1056863) (lf 14496170020) (lf 1056863) (lf 1056863))) (node (node (lf 3557007381) (lf 123159932829786) (lf 3557007381) (lf 3557007381)) (node (lf 105565532897460) (lf 134148203995172) (lf 105565532897460) (lf 105565532897460)) (node (lf 15906709733) (lf 8707809033486695284744) (lf 15906709733) (lf 15906709733)) (node (lf 3522841) (lf 9003056036550084984874) (lf 3522841) (lf 3522841))) (node (node (lf 121506572230797) (lf 8043744288718243676218) (lf 121506572230797) (lf 121506572230797)) (node (lf 14430101639) (lf 945860937456959544) (lf 14430101639) (lf 14430101639)) (node (lf 16980484331) (lf 1062968268711362572) (lf 16980484331) (lf 16980484331)) (node (lf 3244369) (lf 9003002001051137835064) (lf 3244369) (lf 3244369)))) (node (node (node (lf 10000343173) (lf 98965710602256) (lf 8707908153360427843666) (lf 10000343173)) (node (lf 15772016811) (lf 118756383383560) (lf 15772016811) (lf 15772016811)) (node (lf 1531287651155066900) (lf 990907379560972370) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 8658002025) (lf 9003056024455457079316) (lf 8658002025) (lf 8658002025))) (node (node (lf 10537246853) (lf 109962840309806) (lf 10537246853) (lf 10537246853)) (node (lf 64325524332597) (lf 118760074805268) (lf 64325524332597) (lf 64325524332597)) (node (lf 794719) (lf 8560036922513145774088) (lf 794719) (lf 794719)) (node (lf 2023615) (lf 1099008059235991588) (lf 2023615) (lf 2023615))) (node (node (lf 12282159251) (lf 6863008549512073887796) (lf 12282159251) (lf 12282159251)) (node (lf 35738222026805) (lf 1062954526560845862) (lf 35738222026805) (lf 35738222026805)) (node (lf 2023655) (lf 666609716033650700) (lf 2023655) (lf 2023655)) (node (lf 3309861) (lf 8560172053591711318066) (lf 3309861) (lf 3309861))) (node (node (lf 778267) (lf 119860189937736) (lf 778267) (lf 778267)) (node (lf 13490495625) (lf 14496292924) (lf 13490495625) (lf 13490495625)) (node (lf 16040911055) (lf 1098959680723779604) (lf 16040911055) (lf 16040911055)) (node (lf 3375457) (lf 120952453726268) (lf 3375457) (lf 3375457)))) (node (node (node (lf 11208417415) (lf 8265123208911926280208) (lf 11208417415) (lf 11208417415)) (node (lf 11745452175) (lf 860280996711710732) (lf 11745452175) (lf 11745452175)) (node (lf 123159866687688) (lf 129756868477023) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846315739) (lf 97861903990820) (lf 16846315739) (lf 16846315739))) (node (node (lf 1187857) (lf 105565330604086) (lf 1187857) (lf 1187857)) (node (lf 134152768102548) (lf 105014769303588) (lf 134152768102548) (lf 134152768102548)) (node (lf 141302345474209) (lf 828737103596027912) (lf 141302345474209) (lf 141302345474209)) (node (lf 17249050849) (lf 972885282792177702) (lf 17249050849) (lf 17249050849))) (node (node (lf 1946378259) (lf 113261777895476) (lf 1946378259) (lf 1946378259)) (node (lf 532543) (lf 1044940128319766570) (lf 532543) (lf 532543)) (node (lf 128108541542600) (lf 6789149493632830849036) (lf 128108541542600) (lf 128108541542600)) (node (lf 3326259) (lf 1062950674377441336) (lf 3326259) (lf 3326259))) (node (node (lf 1826967) (lf 131955757547606) (lf 1826967) (lf 1826967)) (node (lf 129206509461643) (lf 107758515519556) (lf 129206509461643) (lf 129206509461643)) (node (lf 17248952557) (lf 7231925398996240449556) (lf 17248952557) (lf 17248952557)) (node (lf 3195245) (lf 972888583340376132) (lf 3195245) (lf 3195245)))) (node (node (node (lf 109960827576452) (lf 6862999529118679597084) (lf 109960827576452) (lf 109960827576452)) (node (lf 1466419) (lf 1044940126306500620) (lf 1466419) (lf 1466419)) (node (lf 138003407855819) (lf 1099008064269221996) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658288700) (lf 127550328635428) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 5570453523) (lf 138551351017536) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 6375997476) (lf 135801968418983) (lf 135801968418983)) (node (lf 1990885) (lf 882780299124572168) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 93463857561642) (lf 3293449) (lf 3293449))) (node (node (lf 1286173) (lf 8043645207327418089526) (lf 1286173) (lf 1286173)) (node (lf 1153027620231119008) (lf 118760075051058) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726059) (lf 972885281047347212) (lf 15906726059) (lf 15906726059)) (node (lf 3522881) (lf 945857082321141816) (lf 3522881) (lf 3522881))) (node (node (lf 12953329821) (lf 105013293342740) (lf 12953329821) (lf 12953329821)) (node (lf 53331750412305) (lf 1099000917779185732) (lf 53331750412305) (lf 53331750412305)) (node (lf 16846315699) (lf 118757188403220) (lf 16846315699) (lf 16846315699)) (node (lf 3506553) (lf 9003002007648207601732) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1089541) (lf 98965710602256) (lf 1044956066809086032) (lf 1089541)) (node (lf 100067236438150) (lf 105012487749640) (lf 100067236438150) (lf 100067236438150)) (node (lf 133055538421906) (lf 14967046224) (lf 133055538421906) (lf 133055538421906)) (node (lf 974951) (lf 1098959680724140052) (lf 974951) (lf 974951))) (node (node (lf 9887580933094851559428) (lf 113260167282716) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 33538930286643) (lf 882810540257738772) (lf 33538930286643) (lf 33538930286643)) (node (lf 12839492374438441861148) (lf 9002677715489687502856) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 115457138689183988937637950) (lf 134148203872292) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 85771907383428) (lf 138554572243056) (lf 85771907383428) (lf 85771907383428)) (node (lf 12886417588) (lf 860288695038050342) (lf 12886417588) (lf 12886417588)) (node (lf 15906676933) (lf 1062968268442927112) (lf 15906676933) (lf 15906676933)) (node (lf 3473693) (lf 972878686527619122) (lf 3473693) (lf 3473693))) (node (node (lf 121506572181645) (lf 113262583201856) (lf 121506572181645) (lf 121506572181645)) (node (lf 117661570236550) (lf 1062954527768805432) (lf 117661570236550) (lf 117661570236550)) (node (lf 16980484325) (lf 9003056020057410568204) (lf 16980484325) (lf 16980484325)) (node (lf 3227987) (lf 107757508788284) (lf 3227987) (lf 3227987)))) (node (node (node (lf 13221666949) (lf 8043618164838932889616) (lf 1062977069904658536) (lf 13221666949)) (node (lf 1400973) (lf 1044940126038065160) (lf 1400973) (lf 1400973)) (node (lf 1540295950055694358) (lf 1062964973599031378) (lf 1540295950055694358) (lf 1540295950055694358)) (node (lf 1693423836555280440) (lf 91264834125860) (lf 1693423836555280440) (lf 1693423836555280440))) (node (node (lf 5301739535) (lf 138550143057966) (lf 5301739535) (lf 5301739535)) (node (lf 33538661720085) (lf 990873288258060308) (lf 33538661720085) (lf 33538661720085)) (node (lf 1843423) (lf 7453250292487068925960) (lf 1843423) (lf 1843423)) (node (lf 2105473) (lf 7231952430489609371686) (lf 2105473) (lf 2105473))) (node (node (lf 14429905047) (lf 9297978767246163886132) (lf 14429905047) (lf 14429905047)) (node (lf 68723570860085) (lf 860288695306485802) (lf 68723570860085) (lf 68723570860085)) (node (lf 7584161895) (lf 8559955859918876213260) (lf 7584161895) (lf 7584161895)) (node (lf 3227943) (lf 1098976173398556722) (lf 3227943) (lf 3227943))) (node (node (lf 86441664369572614215221262) (lf 8265069196502723313736) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128107668906181) (lf 122610311200828) (lf 128107668906181) (lf 128107668906181)) (node (lf 1974385) (lf 747678907372978196) (lf 1974385) (lf 1974385)) (node (lf 3490145) (lf 118761349333052) (lf 3490145) (lf 3490145)))) (node (node (node (lf 1140924423) (lf 100066027552796) (lf 1140924423) (lf 1140924423)) (node (lf 16040452239) (lf 105012756185100) (lf 16040452239) (lf 16040452239)) (node (lf 15034163400) (lf 134155385634932) (lf 15034163400) (lf 15034163400)) (node (lf 16846119099) (lf 101159096746020) (lf 16846119099) (lf 16846119099))) (node (node (lf 10035389081661512728584) (lf 119858981978166) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772698647) (lf 105015708942372) (lf 31339772698647) (lf 31339772698647)) (node (lf 9445746397716005191840) (lf 8560117987306438590472) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 17248821441) (lf 1044926379995037734) (lf 17248821441) (lf 17248821441))) (node (node (lf 3959644179) (lf 131953475846196) (lf 3959644179) (lf 3959644179)) (node (lf 1581247) (lf 1098983323848310826) (lf 1581247) (lf 1581247)) (node (lf 7449976939) (lf 7231952416195958210572) (lf 7449976939) (lf 7449976939)) (node (lf 3473719) (lf 7748515317645549535288) (lf 3473719) (lf 3473719))) (node (node (lf 1318945) (lf 138553095848026) (lf 1318945) (lf 1318945)) (node (lf 128657491845258) (lf 118760410701892) (lf 128657491845258) (lf 128657491845258)) (node (lf 7852679251) (lf 9002812830075578630164) (lf 7852679251) (lf 7852679251)) (node (lf 3342701) (lf 1044942872669454404) (lf 3342701) (lf 3342701)))) (node (node (node (lf 2885787659) (lf 7896017197248293535772) (lf 2885787659) (lf 2885787659)) (node (lf 11289920815357227335731) (lf 1098983321835044876) (lf 11289920815357227335731) (lf 11289920815357227335731)) (node (lf 9224371956933029675210) (lf 630578718649188360) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 139105067180253) (lf 107757508788260) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 14161191059) (lf 131954818023496) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651826838) (lf 122609640030244) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 133056612319460) (lf 9002893888271801679880) (lf 133056612319460) (lf 133056612319460)) (node (lf 3244301) (lf 882798990822244394) (lf 3244301) (lf 3244301))) (node (node (lf 33537319477261) (lf 8043708257722201391158) (lf 33537319477261) (lf 33537319477261)) (node (lf 15302459589) (lf 1004423675128807474) (lf 15302459589) (lf 15302459589)) (node (lf 16846250155) (lf 945832893065330700) (lf 16846250155) (lf 16846250155)) (node (lf 3227973) (lf 1062950674377605176) (lf 3227973) (lf 3227973))) (node (node (lf 1008911880453062800) (lf 115461539487826) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 62127843385361) (lf 945866978798223434) (lf 62127843385361) (lf 62127843385361)) (node (lf 8389566579) (lf 882786896194338836) (lf 8389566579) (lf 8389566579)) (node (lf 3391869) (lf 945866977925791818) (lf 3391869) (lf 3391869)))))) (node (node (node (node (node (lf 90119) (lf 3359103) (lf 1062968272872112202) (lf 90119)) (node (lf 1315106070263537668) (lf 860264503768612872) (lf 1315106070263537668) (lf 1315106070263537668)) (node (lf 12396716473473078771728) (lf 990902975072010314) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8389566517) (lf 9002893894868871446548) (lf 8389566517) (lf 8389566517))) (node (node (lf 9597722763) (lf 100066027552796) (lf 9597722763) (lf 9597722763)) (node (lf 133602945179827) (lf 1004393986301149204) (lf 133602945179827) (lf 133602945179827)) (node (lf 1810525) (lf 666607514057605128) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 1062957271447273508) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14161436819) (lf 1835104) (lf 14161436819) (lf 14161436819)) (node (lf 4362543159) (lf 120952655151140) (lf 4362543159) (lf 4362543159)) (node (lf 7047258149) (lf 118756383260680) (lf 7047258149) (lf 7047258149)) (node (lf 3440913) (lf 8560199070791429079082) (lf 3440913) (lf 3440913))) (node (node (lf 85837127537679366701088780) (lf 8265006138411358617658) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 14430101705) (lf 1098983324385181746) (lf 14430101705) (lf 14430101705)) (node (lf 13429788193594314408036) (lf 1098955282677628940) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195211) (lf 8707809059874974351416) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1409392645) (lf 1179664) (lf 1099008059235991632) (lf 1409392645)) (node (lf 1400875) (lf 1004413776705437704) (lf 1400875) (lf 1400875)) (node (lf 7852417093) (lf 129755190755408) (lf 7852417093) (lf 7852417093)) (node (lf 16577880279) (lf 990910675210174484) (lf 16577880279) (lf 16577880279))) (node (node (lf 1206980094371930116) (lf 138548935098396) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 33538661834773) (lf 1004413777510744084) (lf 33538661834773) (lf 33538661834773)) (node (lf 138553499295962) (lf 74772159692808) (lf 138553499295962) (lf 138553499295962)) (node (lf 2105535) (lf 120960775323684) (lf 2105535) (lf 2105535))) (node (node (lf 1237015) (lf 9297969756748374245422) (lf 1237015) (lf 1237015)) (node (lf 102816351084699) (lf 105014501179430) (lf 102816351084699) (lf 102816351084699)) (node (lf 7449927719) (lf 9003056017858387312648) (lf 7449927719) (lf 7449927719)) (node (lf 3473695) (lf 990889780730888242) (lf 3473695) (lf 3473695))) (node (node (lf 990878240020267148) (lf 138551351017536) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 57729796874309) (lf 111063492804668) (lf 57729796874309) (lf 57729796874309)) (node (lf 7449731119) (lf 882786895388770324) (lf 7449731119) (lf 7449731119)) (node (lf 3408215) (lf 1062957271447273532) (lf 3408215) (lf 3408215)))) (node (node (node (lf 2617319431) (lf 9298059812248247402512) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 1098953083654496264) (lf 1433647) (lf 1433647)) (node (lf 14564384919) (lf 120960776134748) (lf 14564384919) (lf 14564384919)) (node (lf 8389615731) (lf 93463857414180) (lf 8389615731) (lf 8389615731))) (node (node (lf 13892722831) (lf 1474612) (lf 13892722831) (lf 13892722831)) (node (lf 101716973740181) (lf 1062930883168428052) (lf 101716973740181) (lf 101716973740181)) (node (lf 12987084341976450695248) (lf 7231925392399170682888) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 1056881) (lf 882796790993616934) (lf 1056881) (lf 1056881))) (node (node (lf 10330428900450144256008) (lf 8265006135112823734324) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 68723570810909) (lf 909832139498405930) (lf 68723570810909) (lf 68723570810909)) (node (lf 7584161865) (lf 882782497342259212) (lf 7584161865) (lf 7584161865)) (node (lf 3260715) (lf 882806686598266936) (lf 3260715) (lf 3260715))) (node (node (lf 1826977) (lf 117661569302606) (lf 1826977) (lf 1826977)) (node (lf 1486246157188972619) (lf 134153237332028) (lf 1486246157188972619) (lf 1486246157188972619)) (node (lf 13577380161132323242088) (lf 765693304540315668) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3309923) (lf 134154915053628) (lf 3309923) (lf 3309923)))) (node (node (node (lf 110510650499207) (lf 113260167282716) (lf 110510650499207) (lf 110510650499207)) (node (lf 1581231) (lf 76972189941772) (lf 1581231) (lf 1581231)) (node (lf 104576584825607806998102042) (lf 1098999268176199772) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 70926889492541) (lf 1044936275599491108) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10805715081) (lf 123157785346106) (lf 10805715081) (lf 10805715081)) (node (lf 101717107957927) (lf 107764957872164) (lf 101717107957927) (lf 101717107957927)) (node (lf 942181) (lf 74772159889416) (lf 942181) (lf 942181)) (node (lf 3252619) (lf 828755793951522858) (lf 3252619) (lf 3252619))) (node (node (lf 14698127515) (lf 9298140896832749518900) (lf 14698127515) (lf 14698127515)) (node (lf 70922862567481) (lf 882810542271004722) (lf 70922862567481) (lf 70922862567481)) (node (lf 7449960491) (lf 8707691942095406694412) (lf 7449960491) (lf 7449960491)) (node (lf 3277117) (lf 9002893914660080746552) (lf 3277117) (lf 3277117))) (node (node (lf 270353) (lf 8265123242996786741326) (lf 270353) (lf 270353)) (node (lf 13893197967) (lf 1004423676336767044) (lf 13893197967) (lf 13893197967)) (node (lf 16577896691) (lf 7748461254658811691028) (lf 16577896691) (lf 16577896691)) (node (lf 3482023) (lf 8560235113882099269700) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1106053) (lf 3539327) (lf 1044950569250865232) (lf 1106053)) (node (lf 1324087980348203014) (lf 1004384089891045384) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 6107619411) (lf 1062960575552520266) (lf 6107619411) (lf 6107619411)) (node (lf 1135041812513980596) (lf 8707773011286746021908) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 11476787339) (lf 8043618171436002656284) (lf 11476787339) (lf 11476787339)) (node (lf 102816619585683) (lf 1004400583371014164) (lf 102816619585683) (lf 102816619585683)) (node (lf 8389369947) (lf 7231790284410349322248) (lf 8389369947) (lf 8389369947)) (node (lf 1139548161054703836) (lf 118760812396580) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3557007381) (lf 131955220676686) (lf 3557007381) (lf 3557007381)) (node (lf 532537) (lf 129755190755364) (lf 532537) (lf 532537)) (node (lf 7852564549) (lf 1098953083654373384) (lf 7852564549) (lf 7852564549)) (node (lf 3375385) (lf 1044928579018293290) (lf 3375385) (lf 3375385))) (node (node (lf 85837127663781805736230924) (lf 123157785346106) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14430052487) (lf 909832140437930040) (lf 14430052487) (lf 14430052487)) (node (lf 1639378441600868452) (lf 9002956940865608237068) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3490127) (lf 1062968271664152632) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4630683653) (lf 95667175669776) (lf 1098997070428012626) (lf 4630683653)) (node (lf 1342130966965346314) (lf 945860934235734024) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 6241689621) (lf 118761350226002) (lf 6241689621) (lf 6241689621)) (node (lf 16577650871) (lf 8560280123490093989908) (lf 16577650871) (lf 16577650871))) (node (node (lf 86321394720901) (lf 9298167905236374257692) (lf 86321394720901) (lf 86321394720901)) (node (lf 64324987412501) (lf 945860935041040404) (lf 64324987412501) (lf 64324987412501)) (node (lf 138553297944732) (lf 1098953083654012936) (lf 138553297944732) (lf 138553297944732)) (node (lf 2056383) (lf 1098999263142838308) (lf 2056383) (lf 2056383))) (node (node (lf 712727) (lf 109962840309806) (lf 712727) (lf 712727)) (node (lf 1126004372998078634) (lf 122610043371558) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15638257831) (lf 666609714691473420) (lf 15638257831) (lf 15638257831)) (node (lf 3195173) (lf 882803388868755506) (lf 3195173) (lf 3195173))) (node (node (lf 778273) (lf 9298167925027583557696) (lf 778273) (lf 778273)) (node (lf 12101532530700077006856) (lf 115461539381308) (lf 12101532530700077006856) (lf 12101532530700077006856)) (node (lf 16175194287) (lf 118757188206612) (lf 16175194287) (lf 16175194287)) (node (lf 3490139) (lf 1044946171204288572) (lf 3490139) (lf 3490139)))) (node (node (node (lf 1122439) (lf 123154966773776) (lf 1122439) (lf 1122439)) (node (lf 11142328850567594852366) (lf 105012755988492) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9076798002144061571222) (lf 127557845188703) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599019) (lf 828760191729549348) (lf 16980599019) (lf 16980599019))) (node (node (lf 13892706439) (lf 131953475846196) (lf 13892706439) (lf 13892706439)) (node (lf 101167217918100) (lf 1099000914557960212) (lf 101167217918100) (lf 101167217918100)) (node (lf 12987084341976450596896) (lf 828737102253850632) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 8657969217) (lf 1062940778772791334) (lf 8657969217) (lf 8657969217))) (node (node (lf 1261038684136980488) (lf 8265042163909842763828) (lf 1261038684136980488) (lf 1261038684136980488)) (node (lf 11658900734477227950108) (lf 118760074985514) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1080992019110461640) (lf 1044912086343516172) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3162419) (lf 118759604322360) (lf 3162419) (lf 3162419))) (node (node (lf 1826971) (lf 138552290541646) (lf 1826971) (lf 1826971)) (node (lf 12175328519692063694858) (lf 1004413780731969604) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 16175194349) (lf 9002776801278559600660) (lf 16175194349) (lf 16175194349)) (node (lf 3309929) (lf 1099005860212703292) (lf 3309929) (lf 3309929)))) (node (node (node (lf 900799099506311300) (lf 138548935098396) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1974465) (lf 118756651819020) (lf 1974465) (lf 1974465)) (node (lf 138003542139083) (lf 1099005860212703295) (lf 138003542139083) (lf 138003542139083)) (node (lf 68726792364093) (lf 5369200676) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5570207763) (lf 1572928) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669479) (lf 111057050353700) (lf 135802102669479) (lf 135802102669479)) (node (lf 1594336947366314084) (lf 1044909887320457224) (lf 1594336947366314084) (lf 1594336947366314084)) (node (lf 3178761) (lf 972878685990748202) (lf 3178761) (lf 3178761))) (node (node (lf 14698111115) (lf 102266795671606) (lf 14698111115) (lf 14698111115)) (node (lf 11806492703664705568800) (lf 105015306485810) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 16040960235) (lf 1044912086343712780) (lf 16040960235) (lf 16040960235)) (node (lf 3440961) (lf 8117477220718175928376) (lf 3440961) (lf 3440961))) (node (node (lf 6509830161) (lf 8855446081551400173658) (lf 6509830161) (lf 6509830161)) (node (lf 62127843434569) (lf 1062957271447494724) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577880275) (lf 9002839851673342902292) (lf 16577880275) (lf 16577880275)) (node (lf 3375481) (lf 1062968272469459012) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 1204359) (lf 85771570872336) (lf 127557845188688) (lf 1204359)) (node (lf 100617059360903) (lf 860278797419986952) (lf 100617059360903) (lf 100617059360903)) (node (lf 133055538446547) (lf 115455096930384) (lf 133055538446547) (lf 133055538446547)) (node (lf 138554908639412) (lf 990873288056635412) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 13624500363) (lf 8265006121918684200988) (lf 13624500363) (lf 13624500363)) (node (lf 1089973376486105234) (lf 105013293056020) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 6510321693) (lf 972858892499451912) (lf 6510321693) (lf 6510321693)) (node (lf 1007711) (lf 120952453726244) (lf 1007711) (lf 1007711))) (node (node (lf 99516339626131) (lf 138553095848026) (lf 99516339626131) (lf 99516339626131)) (node (lf 105565532897460) (lf 134155384815652) (lf 105565532897460) (lf 105565532897460)) (node (lf 16443580645) (lf 9002956938666584981512) (lf 16443580645) (lf 16443580645)) (node (lf 3277083) (lf 828760191998033970) (lf 3277083) (lf 3277083))) (node (node (lf 88521223348365) (lf 9298167921729048674362) (lf 88521223348365) (lf 88521223348365)) (node (lf 15503843463) (lf 118760075100216) (lf 15503843463) (lf 15503843463)) (node (lf 139104396091621) (lf 1098997065730392076) (lf 139104396091621) (lf 139104396091621)) (node (lf 3293521) (lf 8707908139066776682552) (lf 3293521) (lf 3293521)))) (node (node (node (lf 13221568645) (lf 7896017190651223769104) (lf 9003056058540317540434) (lf 13221568645)) (node (lf 12550758539) (lf 122610043125768) (lf 12550758539) (lf 12550758539)) (node (lf 1761367) (lf 990907373118521426) (lf 1761367) (lf 1761367)) (node (lf 7852597305) (lf 9003074038853966594068) (lf 7852597305) (lf 7852597305))) (node (node (lf 702640716170477700) (lf 1425454) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 31339638464533) (lf 118757188689940) (lf 31339638464533) (lf 31339638464533)) (node (lf 778331) (lf 6789167505832317108232) (lf 778331) (lf 778331)) (node (lf 1958111) (lf 765703200144965670) (lf 1958111) (lf 1958111))) (node (node (lf 14429642899) (lf 7084369478396991160372) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 1098983323579875366) (lf 35738222026781) (lf 35738222026781)) (node (lf 16577781927) (lf 7748299120674179547148) (lf 16577781927) (lf 16577781927)) (node (lf 3326245) (lf 9002893911361545863218) (lf 3326245) (lf 3326245))) (node (node (lf 188431) (lf 123158724870216) (lf 188431) (lf 188431)) (node (lf 15638143177) (lf 14967046204) (lf 15638143177) (lf 15638143177)) (node (lf 16040911023) (lf 6789149498030877360148) (lf 16040911023) (lf 16040911023)) (node (lf 3408225) (lf 127550328799292) (lf 3408225) (lf 3408225)))) (node (node (node (lf 1237127) (lf 9298140877041540218896) (lf 1237127) (lf 1237127)) (node (lf 16040452267) (lf 765688908842614796) (lf 16040452267) (lf 16040452267)) (node (lf 15034163414) (lf 129757339123820) (lf 15034163414) (lf 15034163414)) (node (lf 16846315707) (lf 118759201587236) (lf 16846315707) (lf 16846315707))) (node (node (lf 44531361882121) (lf 109963377180726) (lf 44531361882121) (lf 44531361882121)) (node (lf 1499191) (lf 93464864047140) (lf 1499191) (lf 1499191)) (node (lf 141302345441441) (lf 7748461248061741924360) (lf 141302345441441) (lf 141302345441441)) (node (lf 17249050817) (lf 9002893904764476096550) (lf 17249050817) (lf 17249050817))) (node (node (lf 1946378251) (lf 117659824472116) (lf 1946378251) (lf 1946378251)) (node (lf 516155) (lf 1044928579018416170) (lf 516155) (lf 516155)) (node (lf 131957033582792) (lf 972868788372684812) (lf 131957033582792) (lf 131957033582792)) (node (lf 3424565) (lf 1098979471933276216) (lf 3424565) (lf 3424565))) (node (node (lf 1564815) (lf 138552827412566) (lf 1564815) (lf 1564815)) (node (lf 128657491869899) (lf 945863686705791044) (lf 128657491869899) (lf 128657491869899)) (node (lf 17248952553) (lf 801722102901522452) (lf 17248952553) (lf 17248952553)) (node (lf 3244397) (lf 945863679390908484) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1138699) (lf 7084360458003596869660) (lf 1138699) (lf 1138699)) (node (lf 32439284424723) (lf 1044912086343999500) (lf 32439284424723) (lf 32439284424723)) (node (lf 120410684874907) (lf 5460866824533992112136) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672121417788) (lf 129749620326436) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10134659219) (lf 1638472) (lf 10134659219) (lf 10134659219)) (node (lf 7010591510958326464662) (lf 14965932068) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1925351) (lf 7748515291257270468616) (lf 1925351) (lf 1925351)) (node (lf 3326217) (lf 118758664798250) (lf 3326217) (lf 3326217))) (node (node (lf 33537051025421) (lf 9298023804341949300790) (lf 33537051025421) (lf 33537051025421)) (node (lf 1613893) (lf 118759201955890) (lf 1613893) (lf 1613893)) (node (lf 16040943819) (lf 9002893890470824935436) (lf 16040943819) (lf 16040943819)) (node (lf 3547567) (lf 118759604486200) (lf 3547567) (lf 3547567))) (node (node (lf 15100813469) (lf 105015306608690) (lf 15100813469) (lf 15100813469)) (node (lf 62127843434513) (lf 111063492853834) (lf 62127843434513) (lf 62127843434513)) (node (lf 16309182643) (lf 1044916484390223892) (lf 16309182643) (lf 16309182643)) (node (lf 3539321) (lf 8707908145663846449220) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 872488965) (lf 100065222246416) (lf 1062970465587003472) (lf 872488965)) (node (lf 126456052433063) (lf 882810539452432392) (lf 126456052433063) (lf 126456052433063)) (node (lf 1089990970954113170) (lf 120952655151184) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 974935) (lf 972892978165727252) (lf 974935) (lf 974935))) (node (node (lf 9887580933094851559428) (lf 117658213859356) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 31339638579237) (lf 882786897200971796) (lf 31339638579237) (lf 31339638579237)) (node (lf 139103322218715) (lf 801715503818375176) (lf 139103322218715) (lf 139103322218715)) (node (lf 2105595) (lf 118761349333028) (lf 2105595) (lf 2105595))) (node (node (lf 98966516703378) (lf 6715425586424339398702) (lf 98966516703378) (lf 98966516703378)) (node (lf 1531963) (lf 882810541465698342) (lf 1531963) (lf 1531963)) (node (lf 16443547845) (lf 1098997065461956616) (lf 16443547845) (lf 16443547845)) (node (lf 3490077) (lf 9002839868166017318962) (lf 3490077) (lf 3490077))) (node (node (lf 720662262378037388) (lf 117660629778496) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 126457663258758) (lf 1098983324787834936) (lf 126457663258758) (lf 126457663258758)) (node (lf 1135039063399416036) (lf 9003074034455920082956) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3293523) (lf 945863679390810172) (lf 3293523) (lf 3293523)))) (node (node (node (lf 882786900221427845) (lf 105562780467216) (lf 1099005866923688040) (lf 882786900221427845)) (node (lf 1941675) (lf 1044909887320743944) (lf 1941675) (lf 1941675)) (node (lf 14564384979) (lf 1062964968028889170) (lf 14564384979) (lf 14564384979)) (node (lf 1693418338862825528) (lf 1062940778772611108) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 5301985295) (lf 100067638165556) (lf 5301985295) (lf 5301985295)) (node (lf 64325524299813) (lf 1004423673115541524) (lf 64325524299813) (lf 64325524299813)) (node (lf 1827035) (lf 765686708812726280) (lf 1827035) (lf 1827035)) (node (lf 1056893) (lf 7453313359374526644262) (lf 1056893) (lf 1056893))) (node (node (lf 963870385950048390) (lf 102266661453876) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 68723570860061) (lf 105014769451050) (lf 68723570860061) (lf 68723570860061)) (node (lf 62129454243913) (lf 8707529812508821061644) (lf 62129454243913) (lf 62129454243913)) (node (lf 3309863) (lf 8117513246216660074546) (lf 3309863) (lf 3309863))) (node (node (lf 1319067) (lf 8265105225299742343240) (lf 1319067) (lf 1319067)) (node (lf 119310502109321) (lf 127550328660028) (lf 119310502109321) (lf 119310502109321)) (node (lf 62129856946281) (lf 7748380189865518874644) (lf 62129856946281) (lf 62129856946281)) (node (lf 3514795) (lf 990907372917112892) (lf 3514795) (lf 3514795)))) (node (node (node (lf 40133315338247) (lf 102265050841116) (lf 40133315338247) (lf 40133315338247)) (node (lf 96218744414351) (lf 882810539720867852) (lf 96218744414351) (lf 96218744414351)) (node (lf 1794139) (lf 1044956066809110620) (lf 1794139) (lf 1794139)) (node (lf 9298289549712696230074) (lf 882806686598234148) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731956877) (lf 123157516910646) (lf 9731956877) (lf 9731956877)) (node (lf 65424767508519) (lf 122607894986788) (lf 65424767508519) (lf 65424767508519)) (node (lf 1153045214564941984) (lf 8707691939896383438856) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1157563658807279808) (lf 1062940778772955174) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 85232590957988797898440714) (lf 138550545711156) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1564859) (lf 860288695843356722) (lf 1564859) (lf 1564859)) (node (lf 8255283307) (lf 7453313345080875483148) (lf 8255283307) (lf 8255283307)) (node (lf 3522871) (lf 972885284000137272) (lf 3522871) (lf 3522871))) (node (node (lf 270365) (lf 131956428636256) (lf 270365) (lf 270365)) (node (lf 1053962173398212746) (lf 118760409915460) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 7852679219) (lf 828743699323617300) (lf 7852679219) (lf 7852679219)) (node (lf 3285391) (lf 1062957271447371844) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033271307) (lf 8264952078723155656732) (lf 5033271307) (lf 5033271307)) (node (lf 11289920813158069854226) (lf 105013292859412) (lf 11289920813158069854226) (lf 11289920813158069854226)) (node (lf 8191345281055680184474) (lf 7231754255613330292744) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 141304224719085) (lf 945863679390810148) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013723795) (lf 138551887888456) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 14497079332) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1876069) (lf 909801896888844296) (lf 1876069) (lf 1876069)) (node (lf 3293453) (lf 972885283060613162) (lf 3293453) (lf 3293453))) (node (node (lf 33537050976269) (lf 8855401025763917086774) (lf 33537050976269) (lf 33537050976269)) (node (lf 13423386756) (lf 1044940128856637490) (lf 13423386756) (lf 13423386756)) (node (lf 15772246187) (lf 118756651696140) (lf 15772246187) (lf 15772246187)) (node (lf 3293509) (lf 1098979471933440056) (lf 3293509) (lf 3293509))) (node (node (lf 160532187619332) (lf 14497079391) (lf 160532187619332) (lf 160532187619332)) (node (lf 62128917192721) (lf 1004418179181199434) (lf 62128917192721) (lf 62128917192721)) (node (lf 8389566579) (lf 7748515297854340235284) (lf 8389566579) (lf 8389566579)) (node (lf 3416479) (lf 118760812445770) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155655) (lf 3383707) (lf 9003056054142271029322) (lf 155655)) (node (lf 1368103) (lf 630578720997998600) (lf 1368103) (lf 1368103)) (node (lf 101553901350691461298454544) (lf 1004423676739420234) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 139104664576181) (lf 909808493958610964) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10403029131) (lf 8043600157037493141532) (lf 10403029131) (lf 10403029131)) (node (lf 102816485367955) (lf 860280997248581652) (lf 102816485367955) (lf 102816485367955)) (node (lf 6510321755) (lf 6567707497755597504520) (lf 6510321755) (lf 6510321755)) (node (lf 1153060609606975724) (lf 1098986069003108388) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 7748434236364146507923) (lf 1966192) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 466999) (lf 122610311200804) (lf 466999) (lf 466999)) (node (lf 7852630117) (lf 990866690986868744) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 9002920928561263624234) (lf 3457297) (lf 3457297))) (node (node (lf 85837127663781805736280084) (lf 9298023806540972556346) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 15503843529) (lf 105015708975160) (lf 15503843529) (lf 15503843529)) (node (lf 1639371844329750628) (lf 972892977628856332) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3244363) (lf 9002956965054864048184) (lf 3244363) (lf 3244363)))) (node (node (node (lf 2483134469) (lf 113259361976336) (lf 990910679370924114) (lf 2483134469)) (node (lf 1342104577880973322) (lf 105012487913480) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 5570600981) (lf 129749620613200) (lf 5570600981) (lf 5570600981)) (node (lf 16577880247) (lf 1044953870738718740) (lf 16577880247) (lf 16577880247))) (node (node (lf 86321394720907) (lf 8043708243428550230044) (lf 86321394720907) (lf 86321394720907)) (node (lf 64325524299827) (lf 105013293219860) (lf 64325524299827) (lf 64325524299827)) (node (lf 123160135155868) (lf 945830694041714696) (lf 123160135155868) (lf 123160135155868)) (node (lf 2056439) (lf 127557845188644) (lf 2056439) (lf 2056439))) (node (node (lf 188435) (lf 9297978763947629002798) (lf 188435) (lf 188435)) (node (lf 138001260109995) (lf 945860936248999974) (lf 138001260109995) (lf 138001260109995)) (node (lf 16040927463) (lf 9003074032256896827400) (lf 16040927463) (lf 16040927463)) (node (lf 3490079) (lf 1044932977064640562) (lf 3490079) (lf 3490079))) (node (node (lf 990879889489035404) (lf 8043708263219759530048) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 44535120437257) (lf 111057050353724) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175194347) (lf 909808493555646484) (lf 16175194347) (lf 16175194347)) (node (lf 3424599) (lf 1098986069003108412) (lf 3424599) (lf 3424599)))) (node (node (node (lf 9597689991) (lf 113259361976336) (lf 9597689991) (lf 9597689991)) (node (lf 25841409253391) (lf 860268902083624972) (lf 25841409253391) (lf 25841409253391)) (node (lf 16577650899) (lf 120960775348316) (lf 16577650899) (lf 16577650899)) (node (lf 8389615707) (lf 945849385739436068) (lf 8389615707) (lf 8389615707))) (node (node (lf 11745222795) (lf 113261777895476) (lf 11745222795) (lf 11745222795)) (node (lf 134702591025331) (lf 1062972117538930708) (lf 134702591025331) (lf 134702591025331)) (node (lf 12986944728738600452128) (lf 801715505831755784) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 1056865) (lf 909818389160493094) (lf 1056865) (lf 1056865))) (node (node (lf 1261025489326342152) (lf 8855301945472603127860) (lf 1261025489326342152) (lf 1261025489326342152)) (node (lf 11658630518499585720348) (lf 105014769614890) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 13282160193960349040712) (lf 76971182948364) (lf 13282160193960349040712) (lf 13282160193960349040712)) (node (lf 3309867) (lf 909828284765143096) (lf 3309867) (lf 3309867))) (node (node (lf 1269911) (lf 119860592590926) (lf 1269911) (lf 1269911)) (node (lf 1486237360290619402) (lf 134155384815676) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 13577380161132323242064) (lf 7453250299084138692628) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3342691) (lf 1044956066809086012) (lf 3342691) (lf 3342691)))) (node (node (node (lf 110510650499205) (lf 119857237147676) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433745) (lf 945860934504169484) (lf 1433745) (lf 1433745)) (node (lf 121510733439179) (lf 1099000919389798492) (lf 121510733439179) (lf 121510733439179)) (node (lf 68727329366109) (lf 1062950674377408548) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 720655664502898824) (lf 131953878499386) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 101717107957911) (lf 107758515421220) (lf 101717107957911) (lf 101717107957911)) (node (lf 876647) (lf 945830694041911304) (lf 876647) (lf 876647)) (node (lf 3285391) (lf 7231952432688632627242) (lf 3285391) (lf 3285391))) (node (node (lf 12550627475) (lf 8855446060660679245876) (lf 12550627475) (lf 12550627475)) (node (lf 11806208975238779568160) (lf 882803389875388466) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 8255266891) (lf 9002839847275296391180) (lf 8255266891) (lf 8255266891)) (node (lf 3350935) (lf 909828285167910968) (lf 3350935) (lf 3350935))) (node (node (lf 532513) (lf 9298140911126400680014) (lf 532513) (lf 532513)) (node (lf 16040714383) (lf 1044942878508122180) (lf 16040714383) (lf 16040714383)) (node (lf 16846332147) (lf 972878684514353172) (lf 16846332147) (lf 16846332147)) (node (lf 3506545) (lf 9002956971651933814852) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1138821) (lf 85771570872336) (lf 1062964968028782672) (lf 1138821)) (node (lf 1324114368627269638) (lf 105012487553032) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 7718232147) (lf 1062960569982378058) (lf 7718232147) (lf 7718232147)) (node (lf 138554908754100) (lf 9002920916466635718676) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 13624270987) (lf 8264979100320919928860) (lf 13624270987) (lf 13624270987)) (node (lf 837769598330101906) (lf 828743699524943892) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 6241869853) (lf 7453151213295266594824) (lf 6241869853) (lf 6241869853)) (node (lf 1153060609204256988) (lf 1098989367538040868) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 237589) (lf 119861129461846) (lf 237589) (lf 237589)) (node (lf 106115288719541) (lf 129749620613156) (lf 106115288719541) (lf 106115288719541)) (node (lf 7852564517) (lf 8117513223126915891208) (lf 7852564517) (lf 7852564517)) (node (lf 3424537) (lf 1098971775352045610) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 131953878499386) (lf 86322065875085) (lf 86322065875085)) (node (lf 15503794311) (lf 105015709139000) (lf 15503794311) (lf 15503794311)) (node (lf 139104396091627) (lf 990910674673303564) (lf 139104396091627) (lf 139104396091627)) (node (lf 3178833) (lf 1098997068683182136) (lf 3178833) (lf 3178833)))) (node (node (node (lf 4630814725) (lf 7084360451406527102992) (lf 8560280157574954451026) (lf 4630814725)) (node (lf 12550791339) (lf 945830694914506760) (lf 12550791339) (lf 12550791339)) (node (lf 7852498965) (lf 118761349439570) (lf 7852498965) (lf 7852498965)) (node (lf 1112522164304265398) (lf 9003001981259928535060) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 9731940485) (lf 98967723868206) (lf 9731940485) (lf 9731940485)) (node (lf 33538930286629) (lf 945837291984273428) (lf 33538930286629) (lf 33538930286629)) (node (lf 138553499295900) (lf 6789149491433807593480) (lf 138553499295900) (lf 138553499295900)) (node (lf 2023663) (lf 1062977062656868388) (lf 2023663) (lf 2023663))) (node (node (lf 3691175955) (lf 113261375242286) (lf 3691175955) (lf 3691175955)) (node (lf 1126004372998078618) (lf 1044940128051331110) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1958119) (lf 7231790286609372577804) (lf 1958119) (lf 1958119)) (node (lf 3227941) (lf 972885283597484082) (lf 3227941) (lf 3227941))) (node (node (lf 221207) (lf 113263120072776) (lf 221207) (lf 221207)) (node (lf 14564270277) (lf 115455096930364) (lf 14564270277) (lf 14564270277)) (node (lf 16040943823) (lf 1044916484390027284) (lf 16040943823) (lf 16040943823)) (node (lf 3277149) (lf 115454224498748) (lf 3277149) (lf 3277149)))) (node (node (node (lf 11208351879) (lf 131951059927056) (lf 11208351879) (lf 11208351879)) (node (lf 11142328850567594819598) (lf 76972189581324) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 123709622509769) (lf 127558315868264) (lf 123709622509769) (lf 123709622509769)) (node (lf 16980599003) (lf 97860561813540) (lf 16980599003) (lf 16980599003))) (node (node (lf 13892968591) (lf 138550545711156) (lf 13892968591) (lf 13892968591)) (node (lf 134152768102578) (lf 105014500835364) (lf 134152768102578) (lf 134152768102578)) (node (lf 141302345474265) (lf 7231952413996934955016) (lf 141302345474265) (lf 141302345474265)) (node (lf 8657838145) (lf 882796791798988838) (lf 8657838145) (lf 8657838145))) (node (node (lf 1261038684136964104) (lf 8855337974269622157364) (lf 1261038684136964104) (lf 1261038684136964104)) (node (lf 11658900736126696718364) (lf 118758665084970) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 131957033582820) (lf 1062926485121433612) (lf 131957033582820) (lf 131957033582820)) (node (lf 3227955) (lf 990893079265771576) (lf 3227955) (lf 3227955))) (node (node (lf 1237135) (lf 119861129461846) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 107757508788287) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194345) (lf 6789203541226405904404) (lf 16175194345) (lf 16175194345)) (node (lf 3342697) (lf 909834882237677636) (lf 3342697) (lf 3342697)))) (node (node (node (lf 109960357789828) (lf 7084333436405832597532) (lf 109960357789828) (lf 109960357789828)) (node (lf 1974417) (lf 122610043158540) (lf 1974417) (lf 1974417)) (node (lf 121510733373595) (lf 1099005865245966440) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672658419804) (lf 14496006180) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3422773267) (lf 123158187999296) (lf 3422773267) (lf 3422773267)) (node (lf 135802102669463) (lf 122609103093796) (lf 135802102669463) (lf 135802102669463)) (node (lf 1892581) (lf 1062924286098374664) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 8560118005998136262698) (lf 3211529) (lf 3211529))) (node (node (lf 14698373275) (lf 9297996782744185028662) (lf 14698373275) (lf 14698373275)) (node (lf 12953526433) (lf 97862910869554) (lf 12953526433) (lf 12953526433)) (node (lf 16846266603) (lf 882782498147827724) (lf 16846266603) (lf 16846266603)) (node (lf 3473729) (lf 8560199078488010473528) (lf 3473729) (lf 3473729))) (node (node (lf 6510092321) (lf 9298239996915272777818) (lf 6510092321) (lf 6510092321)) (node (lf 44535523123217) (lf 1098986074036666436) (lf 44535523123217) (lf 44535523123217)) (node (lf 16577880243) (lf 882786895388966932) (lf 16577880243) (lf 16577880243)) (node (lf 3424633) (lf 1098997069488488516) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 1204363) (lf 8043483056850111528976) (lf 129756868477008) (lf 1204363)) (node (lf 127005875364007) (lf 860285394489851912) (lf 127005875364007) (lf 127005875364007)) (node (lf 119861130453138) (lf 122609640030288) (lf 119861130453138) (lf 119861130453138)) (node (lf 2023543) (lf 1044916484390387732) (lf 2023543) (lf 2023543))) (node (node (lf 7453250302387237781643) (lf 9298023790048298139676) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1089973376620322962) (lf 81370236289044) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 68725987057693) (lf 8559955857719852957704) (lf 68725987057693) (lf 68725987057693)) (node (lf 974959) (lf 127550328799268) (lf 974959) (lf 974959))) (node (node (lf 99516339626117) (lf 131956428636256) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416630964) (lf 860280998456541222) (lf 12416630964) (lf 12416630964)) (node (lf 15638241477) (lf 990910674404868104) (lf 15638241477) (lf 15638241477)) (node (lf 3375389) (lf 7231952437086679138354) (lf 3375389) (lf 3375389))) (node (node (lf 121506840682645) (lf 109964048269376) (lf 121506840682645) (lf 121506840682645)) (node (lf 15503908999) (lf 122610043519032) (lf 15503908999) (lf 15503908999)) (node (lf 16175177957) (lf 8560280119092047478796) (lf 16175177957) (lf 16175177957)) (node (lf 3342673) (lf 9003056044246666379320) (lf 3342673) (lf 3342673)))) (node (node (node (lf 10000375941) (lf 8264952072126085890064) (lf 1044956074325377116) (lf 10000375941)) (node (lf 15772115115) (lf 990866691188293640) (lf 15772115115) (lf 15772115115)) (node (lf 1540282755446358038) (lf 1004423677276291154) (lf 1540282755446358038) (lf 1540282755446358038)) (node (lf 1693423836555280488) (lf 828753594659684388) (lf 1693423836555280488) (lf 1693423836555280488))) (node (node (lf 1171471) (lf 113261375242286) (lf 1171471) (lf 1171471)) (node (lf 64325255864357) (lf 122610043224084) (lf 64325255864357) (lf 64325255864357)) (node (lf 778327) (lf 765686707470549000) (lf 778327) (lf 778327)) (node (lf 1958079) (lf 7453250308979743342630) (lf 1958079) (lf 1958079))) (node (node (lf 12282159239) (lf 100067638165556) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 860285396771553322) (lf 68723839311931) (lf 68723839311931)) (node (lf 1892519) (lf 972858892767887372) (lf 1892519) (lf 1892519)) (node (lf 3162407) (lf 118759201833010) (lf 3162407) (lf 3162407))) (node (node (lf 778263) (lf 131954818023496) (lf 778263) (lf 778263)) (node (lf 14564270217) (lf 120959097602108) (lf 14564270217) (lf 14564270217)) (node (lf 16040714415) (lf 747678906030800916) (lf 16040714415) (lf 16040714415)) (node (lf 3440993) (lf 129749620490300) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1368199) (lf 95667980976156) (lf 1368199) (lf 1368199)) (node (lf 11745419407) (lf 860285394758287372) (lf 11745419407) (lf 11745419407)) (node (lf 14564376776) (lf 134154915668084) (lf 14564376776) (lf 14564376776)) (node (lf 16846250203) (lf 990889780730806308) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035172900632860393480) (lf 1490998) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 31339772796967) (lf 105015306240036) (lf 31339772796967) (lf 31339772796967)) (node (lf 1153045214564942040) (lf 972878683709046792) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 17248952545) (lf 945847186716491814) (lf 17248952545) (lf 17248952545))) (node (node (lf 3959660571) (lf 119858847760436) (lf 3959660571) (lf 3959660571)) (node (lf 516151) (lf 1062954526829281322) (lf 516151) (lf 516151)) (node (lf 131957033566408) (lf 7231889365801174908940) (lf 131957033566408) (lf 131957033566408)) (node (lf 3359031) (lf 7453367412465659838520) (lf 3359031) (lf 3359031))) (node (node (lf 1826959) (lf 123159932829786) (lf 1826959) (lf 1826959)) (node (lf 119860593516682) (lf 945863680263340100) (lf 119860593516682) (lf 119860593516682)) (node (lf 1153054011731837160) (lf 972875385979420692) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3260781) (lf 118760409792580) (lf 3260781) (lf 3260781)))) (node (node (node (lf 1006739467) (lf 7379508363183486566428) (lf 1006739467) (lf 1006739467)) (node (lf 63225878470707) (lf 1062954524816015372) (lf 63225878470707) (lf 63225878470707)) (node (lf 138003407855771) (lf 630578717038575624) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105067245805) (lf 134148203708452) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10403094675) (lf 113263120072776) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651925158) (lf 115461539381284) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1990887) (lf 972885280778911752) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 1044928579018129450) (lf 3178765) (lf 3178765))) (node (node (lf 51129237069837) (lf 109963377180726) (lf 51129237069837) (lf 51129237069837)) (node (lf 1459221259681832964) (lf 122610043469874) (lf 1459221259681832964) (lf 1459221259681832964)) (node (lf 16040943787) (lf 972888579582279692) (lf 16040943787) (lf 16040943787)) (node (lf 3178821) (lf 990893079265935416) (lf 3178821) (lf 3178821))) (node (node (lf 15100813457) (lf 105015709261880) (lf 15100813457) (lf 15100813457)) (node (lf 62128917192777) (lf 111057050402890) (lf 62128917192777) (lf 62128917192777)) (node (lf 9224480056519836713138) (lf 1062930883168141332) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3187075) (lf 9003056050843736145988) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1409359877) (lf 102264245534736) (lf 1098999263142838352) (lf 1409359877)) (node (lf 126455515504774) (lf 882780300131205128) (lf 126455515504774) (lf 126455515504774)) (node (lf 6241804357) (lf 122610311200848) (lf 6241804357) (lf 6241804357)) (node (lf 974903) (lf 8117513229723985657876) (lf 974903) (lf 974903))) (node (node (lf 1206973497100812292) (lf 119857237147676) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 31339638579221) (lf 1004410478975811604) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709890977949) (lf 828737101985251336) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105591) (lf 990907372917112868) (lf 2105591) (lf 2105591))) (node (node (lf 98966046916740) (lf 7084360467899201519662) (lf 98966046916740) (lf 98966046916740)) (node (lf 33539064487979) (lf 1004410480183771174) (lf 33539064487979) (lf 33539064487979)) (node (lf 1099008067021611204) (lf 8560280116893024223240) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3522845) (lf 882803388063383602) (lf 3522845) (lf 3522845))) (node (node (lf 8117288054694580748428) (lf 119859653066816) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 126458200129670) (lf 107764957872188) (lf 126458200129670) (lf 126458200129670)) (node (lf 1957999) (lf 801722100888141844) (lf 1957999) (lf 1957999)) (node (lf 3342675) (lf 118760409694268) (lf 3342675) (lf 3342675)))) (node (node (node (lf 1105927) (lf 109960827043856) (lf 1099008065946943596) (lf 1105927)) (node (lf 15906201741) (lf 1062954524547579912) (lf 15906201741) (lf 15906201741)) (node (lf 135804250415315) (lf 1098993770618060882) (lf 135804250415315) (lf 135804250415315)) (node (lf 1693423836555182136) (lf 828755793682972708) (lf 1693423836555182136) (lf 1693423836555182136))) (node (node (lf 9731956875) (lf 102266661453876) (lf 9731956875) (lf 9731956875)) (node (lf 64325524299797) (lf 1044916484390510612) (lf 64325524299797) (lf 64325524299797)) (node (lf 1827031) (lf 8560054936911655288840) (lf 1827031) (lf 1827031)) (node (lf 8658067569) (lf 828753596270444582) (lf 8658067569) (lf 8658067569))) (node (node (lf 1543675913) (lf 8264979113515059462196) (lf 1543675913) (lf 1543675913)) (node (lf 35738221977629) (lf 882810541734133802) (lf 35738221977629) (lf 35738221977629)) (node (lf 7047274569) (lf 9002677717688710758412) (lf 7047274569) (lf 7047274569)) (node (lf 3162411) (lf 990910677223440434) (lf 3162411) (lf 3162411))) (node (node (lf 1319063) (lf 8265123239698251857992) (lf 1319063) (lf 1319063)) (node (lf 128106595131529) (lf 127556167467068) (lf 128106595131529) (lf 128106595131529)) (node (lf 70926084186217) (lf 8707610881700160389140) (lf 70926084186217) (lf 70926084186217)) (node (lf 3539297) (lf 1044950569250865212) (lf 3539297) (lf 3539297)))) (node (node (node (lf 1140924421) (lf 105563585773596) (lf 1140924421) (lf 1140924421)) (node (lf 131403384971431) (lf 882782499154460684) (lf 131403384971431) (lf 131403384971431)) (node (lf 51133398278219) (lf 1062970471157170268) (lf 51133398278219) (lf 51133398278219)) (node (lf 2072701) (lf 101160438923300) (lf 2072701) (lf 2072701))) (node (node (lf 9731956873) (lf 105565599039546) (lf 9731956873) (lf 9731956873)) (node (lf 30239992635415) (lf 12818284580) (lf 30239992635415) (lf 30239992635415)) (node (lf 1153045214564909216) (lf 9002839845076273135624) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3162371) (lf 1098969576328790054) (lf 3162371) (lf 3162371))) (node (node (lf 10537361555) (lf 8043744285419708792884) (lf 10537361555) (lf 10537361555)) (node (lf 1564855) (lf 1004403883919212594) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 828739302619283468) (lf 7315742795) (lf 7315742795)) (node (lf 3359035) (lf 8117450199120411656248) (lf 3359035) (lf 3359035))) (node (node (lf 2214830097) (lf 138553498501216) (lf 2214830097) (lf 2214830097)) (node (lf 1695823) (lf 122610043617348) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 7231952420594004721684) (lf 7986896947) (lf 7986896947)) (node (lf 3375473) (lf 1098986069003206724) (lf 3375473) (lf 3375473)))) (node (node (node (lf 2885804043) (lf 9297969746852769595420) (lf 2885804043) (lf 2885804043)) (node (lf 11289920815357093109778) (lf 81370236092436) (lf 11289920815357093109778) (lf 11289920815357093109778)) (node (lf 9224371956933029675162) (lf 630578719991365640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224719069) (lf 118760409694244) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14161207443) (lf 1687630) (lf 14161207443) (lf 14161207443)) (node (lf 1515577) (lf 14496292900) (lf 1515577) (lf 1515577)) (node (lf 7315726437) (lf 8560199052099731406856) (lf 7315726437) (lf 7315726437)) (node (lf 3326221) (lf 8560172049193664806954) (lf 3326221) (lf 3326221))) (node (node (lf 51129237020685) (lf 8855419040162426601526) (lf 51129237020685) (lf 51129237020685)) (node (lf 125357748953220) (lf 1044932977064927282) (lf 125357748953220) (lf 125357748953220)) (node (lf 9224444023324234301610) (lf 990868890010124300) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3342661) (lf 972892980581646392) (lf 3342661) (lf 3342661))) (node (node (lf 160535408967717) (lf 120959097626716) (lf 160535408967717) (lf 160535408967717)) (node (lf 12396716473473078771784) (lf 118760813355082) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1024117) (lf 972885281584218132) (lf 1024117) (lf 1024117)) (node (lf 3441021) (lf 990902974870585418) (lf 3441021) (lf 3441021)))))))
set_option maxRecDepth 524288 in
private def p34045 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7e426f5125818a039a7fcd1250a1e142c7fc51259d0a141c7435123a2463f742869024a247141c2848fdea243041420e42e386ae0b8a372c6e50ef143c61a990f0a23f008c1bb511d80a2033c1d0511b80ae446612c821ea22f022c1eb511582ca05841eb5113897e04d400c815f03b144461fe83f1108d443e3b4910d900e1d22885c1c303aa039a38cc7fd0e314426326864b09f5441e2ba85b8a20b022c1ec510386b60dca880c5150a9d43fe32784a10d15413626080cf209943f604583daa1f7128434650f9896607bc87884cb21ef1dc43ddc7bd0f7543c60f7836ca1cb0d7432c90d38b4e1ae2867c4bd06ba196c35c507b80760dfa0d3c5e50c2106960d281bd034d080e28282028fab059c00c46ef84021bae031872d0dcb1fe437746e189fa1b847c585171cc63d7401786e50dd60812372cf4d0e5e1b943ea86e11f16145c7ae85151f1e144c7c684fd0cd2162c83d855f1ed51bae3708f8b0a2a1b8e73190cf1f1d1b863708cd70dd61b8a868c17308ba197c25647cb8ca21ae2375c0211cc51b8e27e86eb1eba146c7318f8d04023dd42e086e119ae0eac27e872d0e5e1b8c37287cb0faa43362a384e70b0d430e1d590c2a18f16243c1d0d90e5d1bae3708cd707521e0c3be86eb0e6643347c784fd21a2398a861c0d5210f1704201507b886210ac2128de71f123dfc07d90c68f0713f41bb473f803a035404f46e1a19a3e3c27984ef172a4394009801700ea421c27585db0bba3dfc78d87831eba146c7318f8d20f63dac04a808b1dda358401390d30e561b8439f822d21ee0c7414b83b3073e112422382faa0f743943c18f5d0a363e348668f8f210e176c7bf84eb00ea005c27e84f308363dd422e85c1079641ec2c34783a19a3e3c3c1842b1f111e0e8668f8f21ca005c3c190c71ed542e63bd85c10dca1f542c34783a1ca43347c790870bb63dfc2758075002e13f427990c321721ddc37087830796117420d50df84823582863c4f3084a431a843d0f11f1a146c7ae90e500ea005c00990cd1f1e13f42778b97218642e43bb86e10f061f048438d61011602247b58eed0ad613b41e583c90a4611741ef8ec1074213cc2778221083642c2843c4fd219a3e3c872851b1eba430c85c877d0dd61ccc3bd86e50df6398c86f8075002e003c05190b3040a05cc8438de6a1ef43947b580951dda158403a801309de43d61158245043d43c687285390b02433428f800f21e143968728f5d21e700d4878c3b306f943be0138204a1db1704875c55f0b0d43968668f8f21ca00cc874c4311bcd439602690cd1f1e439400c50e7857a0812872c4311bce109407d8f7ea1c715842c350e18cd2162286fc51b1cc600bc7ae50dd86ee162c86dc77b21b31fac3ea50cda19a398c28e8f5d005e435e27e8200a1870e8c86150d58efa1bac3998200a19b1ccc375877d1cc614747ae802f09fa0ddc28e8f5d0a2a4332869c4fd21a30814867c2bd1e994326316813b05f1430e86490c31ed54326864802f1cc543367ba90cb874a3e2a864c4fd09de01d400990c91f1e14647c68e630abe0e741ef83c90f061b843958200a19310c421584251bce3e247bf84f3002e106c0b6841909de004c0078b95172e0e7422480c903b2065c08d50c79efe4316233841aa18713cc277801700260e741e88f7508360e947bf8f8b084a14547c750c18f061fdc3bb50bf87be0e7285ec013001e01b285dc7830fee1caa85cc4311bce005c0078377085600a47c48d61216f066c08d50b589e60e0a859c50f05820812858c62d02761132857c7830fee1bda856c03906fd42ae0a690a98c7e429e38887bd0fe5048e1e08070823b193c23f40738246004408e407180e6003403850a58976137a851c52d21430bac2c6c053044116262c684e30b11427e2af858aa13b15f404a83d8a1370eec1c050998cb20cb23e4c4e70a8d03de07b80f503b11cde3e48736a09b16dc1f4468f831e065405581d901ea4132346c68d0d3a1a3a826c0b50032063c0ca904ca12f015400c505f8592417a84ac0012105424e26083e8a1231a6c2e48805100e1f7a847c7f70f05423607c811e8f931fdc3e4508b8ac2157c72150898fee1cfa843c299024142162b0822a8ea31b8c3e546e78dce1d42841c55f079142063c387eb0f3541fe1e487890e8d41f62c5907b8f061fdc3e847398ff21ce283cc51d070541de07c81208f131bac3c447418e721fe43a050758fee1cda3a7c74f0fd61d0a839c0fb024141c63dc906f8fca1c1a09ac13502720062836c13702660062835c64f02ca11fa834c0b901b5419e02b822086d70d4c1b55065811a094c11c5063858a185607c82928c1f1854279860ea0c33d7420f8f7ea0bf03e482ec5eb0525416e0df81c7034541660b0816507b53c760e081c903453936215841f1f0d0a8672682a11e39413e827905905360abc72950599e420a7473642a1854239dc14e8f28a0af1a9434e82350661393672682b305360abc72c50558d4a1a740b1832e85430a8415b8e4e9e3b4154726cf1d054e0af47264f1d9cd20a8c78e50559cb63c541558f549ea73d442e08f52a0a726d41fe883ea0a30fdc1f689c8a09f3c6472f82a31e91413602981d8a09700e41c15049806e0482823d047209200740108d28a093411c642802718e9411e00f8025005631da822c1ef06d1) (ReplayFast.packedGroup 6 0x8e28f9c659066147c6327849d0d1547be3958204a38f0d0c8e351ed842a0bec8f5c6af04c547a636b84dca3cf1b0c1b5867523cb1f1c3b551e380c2036a8d6d1ad0b8d478626691970299477e01c837ca3bb1cd43bf51db846615fa8ecc65b0905475e0878148a3ab165c27d51d3815e02a400c51d1895e1202401c03701691c7e38f8802a39f012c10f51cd8b5a175a8e5c52d043d472628d837aa38f1b0c1b551c588523f528e1c537073d47060e480e6a37f142c8ded19f23771e0c2c551b9821e061a8dbc6cd06d546d624f84dc8e131c243b851ab894646aa8d9c5150aa546c63ee85c88fd31dcc3f451af83ee13728d6c7e7099946ae0fa84dca3531c443b851a7a0d201b23f3c7bb0fcd454e40580daa27709ac03851298a56154a87cc64708c5439e3e387b4a1a741c406d50b383ea429283fc12d029141a6023804903b14116289854e901b06ec3e2480b8e161fa2404c51322e1201e2d585d68ebf32142148cac86471d7c1914805820a17d414a47fd801a0054090462186ba18823fdc4ff06ed1a3e01b868e84c30d8413046ef80421bba3fccdbd1fdd132636384c886a70d4c87c47f78c9a434a3f8c08320fd1fae1ac91528e7712ec39d47e586a644ea3f1c56b22511ef601590b28f63143c873436d86a60db2126c35904991eb60f59068899712cc265424f86b2093a125c35904951dd61a9904486d30d4c1b4436786a60d9a390c7750e411dce3ba87728ebb1dd43ae474b8eea1d2a389c7750e251c2e3ba870a83771ef40dd471d8f7a1c723c6c7bd0f191d9e3de87ac8e131ef438447118f7a1c4239ac7670e691bfe3b386fe8deb1d9c37a47538ece1d4a005c7b100151e563d887948dfb1ec437e479d8f621e723eec7e50fc51d563f887548f4f1fc43d347c78ffa1fea3d5c7fd0f551e863fe87a08f83201c3e046e9900e1ba23d1c8070f451d7e403875e8eaf201c3ab415d8fba05723d7c7dd0f5d1d963ee87648f271fac3c947878fd61e1a3b1c7eb0ec51bee3f586fa8f231fe43c847298fee1ca236fc7f70dbd1e663fb87988d37203434d47c590161a6a3e1c8090d351f06402869a89db1f0c27647298f8213b2393c7c709d91c963e284ec83771c9c0dd47238e4a06ea390c72903751c5639181ba8dd31c840dd415d8e2a0572005c6e900151b7e36f800aa34b141c873435580760e0a191c3550645119625a846488c712d42314439896e10e221bc4b7086d10ee25b843a87c312e41f051a389661322262c4b30989131e25984c69da307bc768518386ba460a08ec4bd0239137e25d84de86e70d6c1b9515b86ba456a89cc1ed2271468636790f09a4315ac69051218bea44828cfc50b21dd467601c90b4a137145c84d509986ba4262835c4a120d5098e1b0826288f712f423d42f786be0bda17dc35f05f50bf61af82fc865b0d74196432b86ba0caa226c4bf08990bd61af82f485f30d7c17c44db8976136a241c4bd090511fe25e847e88fb12f423e4481897a120226cc4bb09b1135e25d84d689bb12ec26e50b1897e42c2864c35f2191466e01d9078823300cc8b28118a33305248cbc7b70e1f1fc438751958b82397a88dc5372235464e27b860c8eb31fc43ac4dc182c606726dccdb91b8146460ce81650949463e02780c7043d463628d83828b1f163c2ca84fa84c31ae413081d8a0af015c29b83a0819719443258296818f032c06380189da312cc36784c89c3b05ac82b4dbd9b7a10a42128dfe9b7b38742188fe09b7336e46de84311da136e621484251b71462e0f083352313055c0c34fe388523f8a8c3c43108523f928c2c5130aa51c7e3ba871ea307194419644cd896613328c0c035070145fe25f84bb08a145f62968552a2f73fac713842d206d45e62d485a709f545de3db87ef8fe21fba8bac4b303c6125426448d3861a0c1c4695173816206928b8c52d0a9d45be01980689fe738bc7f98427206145b62fa916c9dc30584055819c9dab1b442cc86869b83370477084271da945b60828418a2d715f427d432f86ba0cba8b4c0fb0835459e019811b22cb00540345163897e12ec22a5161897a12fc20a515f8a6a14c435c515d81f610628adc651065d434e36890d286e71b541b947cd8f9a1bce3d886f2a2b300cc03751578a560e728aac52d0439454e05c824e86630d74198515186ba1944198514f82c6068a8a6c07b044d452e2da85b109f5452603d822c89bf1b5c26f514786160c1c1868934a0ff15ac83f8d20a28b0d742f385eb06593486041822c8efb1ec43be4d0f8baa173c35c4cf99a1e34842128cf8a28713d427b865ca28313c4279865ca0cf14dc833513f8226061a3a4c6ad0d521a9c10b82fd039e098a1f4c4bb018a0fa23a1c35b0db607e41b9473b8db61372383c6d50d1518861fe81ed0d9612cc2d1835901720c743d987b9100e1f943908749100a1c1c3f1913d049e036406d85c70b920894291804500f600742b084ff045a1d1c3a187b10fd61ba43e1873b001613b4108812f0c4206ec34d81510c860cc289ec5a306b202e4126513b8d860da289cc4b30d960ff4265468f816202ac347804f003144de2848376a26b141c01090e6a267141c334858aa263142c2b0807b21de08ac897d0890e5544b626084bf0741449e36d9126a257098c04780cf07b144a6041822a8e9b1fdc3a651278976)) (q (ReplayFast.packedGroup 6 0xe94609534d8e0a4b641ae835f05320b0414885eb084e30fa382c27306ba0d7c38282990eba4b241608a9a8e0b4b645ea827306ba0d7c382875d269a4b22382c1ff14ba0d841ad872d0ea21c1450e934f0b760384138534f8622148c1ae835f0a8e0e8c9a78bef0bd60a5c00a935380620384035470594ba1c141208beaa6a30d741b0857326211c1618885230e5641d4022820f04220084139870507562f429a7d2d917aa18d45c582c5269b10a454d534b86c24d261ad82708e0b1cb43a887330de6018c2a380b903ca04ac18385c10c3e036417187590e094d1e3c18586a68b0eac39f80d5000a018a3e6c0630f9a151a9a1c5610abe2d4c9838c08a6830c7c9664a6194a64c1c530533f86c20d6c88585d704e14cf61ad910b04e14cee2f48418a67313e411c533780f601f459f930717914cd699a85050a062b9299acbe70a222c22999c4f50b394cc61d4911e963b0b4c99582ce86232c74188532f8a32182c27c859ca65b0c64166532b86ba0d7c994c0f9052d4c9e0969283264b429c0a453238a324c86341860aa63f0d7c1ad88d306322b6a98ec46708294c6e1af835b228e0c545c5460d89f2183298cd2a915b54c5e14d8adea62b003400a811ea6270d741af83610436005414b84f704394b261ae835f17de4b245b25311811208e2987c07b013d4c363a88546a61743541bb53098e6a0802983c35d06c24c162be809504714c0e8ff8546a603158439452ff801a0dfa97ec35f06b6234a97dc56b07912cce00883828f3b1e743994b2580161cca58ec35f06c22c6e29b821c962f15c487e4acf87664602541c06b142b004c05a431196362a0c567831105322c9458b8a1516392cbe026806e962f2c9458d8a8300764634599929b165e170458b835509fa2b3c188829925f3161c97bc7db0e6a07fa970c72b0e661cbc84786fd21b20f2404f83f50b0d2856288802f040a1ccc3be837707460e9c9238a14a537145c1aa4b3580fa2cae39986fd01452c6e5928b1b166a10c458e8b2b0a362ccc58b929b25c22cbc39790d9159e143c97ac5c10b0d4bce23390fc96572c6c59a8431163a2cac978c3af06f54bbe21e92ed809a0e7a593c07d01452c6e96d810906222c6c0a18a1516562c6458e8427164e4b64166529b959e0c4414c929aa5d70a6410252e986ba0d842b9918d001e08e2973c51d20954b961dd837aa5c717a430552e188622cac58e92df87764b7628b837aa5b70d7c1ad8318a5b30d741af92d7820a17d414b52d58ae2167284dc51720952c8601d909a962f15845908b16a5a70c7c46f52d1a1b21612967d2cb03f94b360008003045a1d3c13f52cb8e661bf404f52c98bd60a42963c33512814b1603d80a296430d741b085590abe08e404a8b20a587197c30952c1863e4afe2b09148a57b1bec39752bb8336412295cc6830c1d4ade2f486830c254ad60ce817d256721d4439833710fd4ac628e9180a55f10f48ae52ad887a0ed4953c52b073d4a9607d811e9633147449bc3bd23010c461af8311126e2c6495288bc926f2b3c1af835b254e0c441af8936877f0efc956431186be0d6c188830716354ab628b9180a55717a48b452a986be0d6c18852a7853a0c4458d52a586ba0d7c148875d0bd62a0c59a82c1159d4a8e025821aa543168c2e352038be6480a94fc6490ce94a766f18f7d0582397a94dc02b03f94a6628e90aca52f168c1fd85c8a52b07dc26f5293838e120a84bc1d924fe425a948c16f0cb611fa05fc0bf01820062384c70906d91cee0fc873aa51f18ac17e528d83ee4292911c1ed07e6488a945c12d086d4a2639a8726a50f09cc2fc82d0a50b41b400c828305f11c6e3ee871aa507187431d528182be067293fc10301fe076293ec0f724f700cc08d51e18d8e07a48f0527983ce0d04361830906d149de1ae816303b149d60b18330a437018490d527385321d7415052718076047a937d10f049949b60b1915aa4d717ac308455782b2123c89f45558aaa13bc2ab521f82c6487a391c22f06611c5639180d8828b1c543878144a4d314643065267808a0842932c0610299498e35386270c5a457423f5261806601aa92fc13305e91d7607c828e8c470b8c3ae869a826304c4311880ca4bb0a5417c525b8d3a1a8492cc48124af0724849471f8e1e1c52339c71f0ce54956014837724a7027c928c6ff0efd493e116804500161d1a926c7510ef149160d28f1d03464914073524b8d5a1a2a924c1f523d1491e0269158a48b00cc032921ca48700cc08f52418cb208dc198520586ba4812834c03320d2006291fcfc51be610c47cf523da0d201a2873d0e7234548ee01a837ca4731c3c3b6836ca46f14cc1cf523588de0762909c1e3021e484c8ba5233806648c607b811ea45f059424f81a2a45b13c427c8610a44308d4910522b8a2a1842914c25705f5489e27890fc83130dac0c492258e3a1dc2911c0bb01b146ae36991aaa4430a3400c521f845e454290ec15f02c2006290dc12b02991e060b281a28e171c2c3c052198bd2457290bc1d905e2098a391d06f0e4548560b19150a427465c0a752118d3e1a9c345520f8dfe1f6a906c64d241708e412152098da6194434552078c4a1ae2902c655065e480e2f786b8a403169412651ff8ea21cb28fec7710f7613328fdc7890e4947e601480a2a3ef013403551f58af6) (ReplayFast.packedGroup 6 0x3ac13f85d909d642244f8815d14c2427c1bb85870cbe182c28a854514e521be075835f06c20d6c18f8a5314c223a4213842d14ce29c42f4932314ee427c19b886f111a220a474c31f14c2294c075835f06c20d6c0c0833d066a29c484f8a770d0625d4495888d84ee177e188835d06c2177a3b0c31110e20b5c393d2a914b1177e10582090e4e1b7c2ac8075047111963a3870508ca177c3828b6505460d7411d8761167d177e54d802b16ca0a8c4fc82cd04822fac28582050e561cc439790890e9a43649a7815d8eca0bfc075831106a20c7c2b0888d04fe09e4114822d0cca19842ef82df0492091c04087c5037607740ae488d81d60c441a8831f0ac208a4116827f06920d3413c85850492091c04085df0bc21b340bc82df10191196017851115920a6416682d1040a1ccc397877d21b211945458b03084e10b45b88b790bd22234632860a911b14545be8377074a2db2232c02f0a220a64102872f21b21cc43b2872b0e9a422439a88e908ca08ec5434465863e1194114822709d620ee004827e88cb0c7c1208ac30ac21194116800904f11196188820b05c20b7c1238249063e27cc1a88561045a1c9c04085e108ca16141a4834d0d9a07844064465863e25b41a386c30622082c17082df048e092418f8d21154227cc1ae83510ac219b4330822d0e4e2ae43e280810bc61d9c0dd8aad08ca07ac233888d016220ea4b6c35d06b62a420aec31f0eca0d1c0f386c306da1dc43b481bb0f8203bc040864702b923a601785110532081439790d90e621d94395874d211217e417f831106ba03ac213842d16060c7c13c8d2104fe0b8427585d9045208b4123808112da2bdc4748665021e0d1c0f3931693ff1db43f7863a92db27fc4b6860a93ff13c428c8c5f181a4bcc61d496d85fe0a6432f834d02f225b44ff868314052c0e01785110532081439790d90e661df411d842d084e14445a58b510bd22c0c305865f0d062d5c2c585590abe4bcc5a24b038a2200bc28a8b53168e0dda564cac9151610c45c28427085a2de415d8511005e081439790d91606183c632c65f0d062e0459bc5610b152c0e5c28b710bd22cdc9a88c6517021564278861315ef197c2c54ac985462bdc5648427086210b49a88511005e4c6496182050e5e43645815351a6a22d6c5a58b51256f146495b52c398e630ec5ab85e925863192581c55f16054c6698c930718ca48b4608531996b62d2c5a88b450bd24bcc961c4f10c212c0e2c5865f0476183c5ad4ac98a2200bc543935118ca2b0c2ac84f109f2081439790d92266162c9618ac895ef0a8c1ae8760910b1dcc3fa4761863e22fa3a3c70515ca2934442931915b61d1c53e82cb162200dc212842b15ee2c0c07d90b68e8f0a6456f8ad70386072c08482d126ba05cc0d08afd0ec2197c9ad935f161a142401680eb06220c7c2b093550c1613bc27885151612148c9b085e315ee4bcc57580831a421fc43a383df0efa002c1bb803f07460e729b0c27f0ea61c9a9afc5190c164d562f4842715ed1d860759355161a4d4428c868315a6182c18f85d9069a09fc3a68760a6ab4d7c2ac856126a94d7e284802d21ba109c1d1935f15ed4d760168adf084e2bdc57e85e926ba2b4c9a88c65161a156427885090c16197c86e83a326bf10f422b535d86ba0c7c087885ca6b31b2498bc63b0fea1dcc1b6496d86220d4416f81bb0ee20d741ad88df12d71b241b64885949a2b5c98b824115ae0c4416b82ff06ba0d7c1ad9359061a451c4b5896d12ea17fc588888515ee2b7c20f833d1606066c441496d961a2b5c32f8adf059e0c7c4428ad315ee25b42f180f30fa21d3413e535b95a631944b7c4f109f2182a440c35d06be0d6c4b5896f068622024b6c50918ca15642c5487186ba0d7c1ad8933126a0cd44384885961a1ab435281cb01f617a420d8885160612049838ad30d160d741af8adf0cda0c7c4b7488583362b7c1ae835f06b622144b8833512d94d6656b831105ae0bfc1ae835f14fa109c2188af7162217a456f82cd1266184418f84f126ab31945694be1887a0e7a382d2d90e0a2b9457b935526b22c441648be0a6b31c1457292d9084a2bda9abd0d922654d561ae835f0eba0a442f58b1115ca10c453e532184821a1a964d075041d2f862138a7c8e0b4b64139870509fa1444287850b17aa4b245f78beb059217ac54d842326422f829a6c4f709e6154a541c031150530ce008801701692e4e1d1807095230d0c46f4705a5fa1c146198a9125b24b6c2138b9295234b645568a91269a1094564534d86ba0d7c2f582c705211c16619870525b22f9c52e8bd515364d34214827325922fbc1638b8b0286038450e534da5b22f54139835d06be10a49648bef0bd60b1c14b8b8b002200549a6534f84762cfa9a6c14317b628741e0806a98674b641af905f01f230cc52e8bd5006e2fbc21090b717c130ce1af905f25b230cc988ca67084a29ea619c35f01f2417c96c8c3298cb0d741b09310987f00dc85b4c33806e30fc01b8425085642dc6194c3f987e107c85b8c648e0b4b641ae835f0e0a00bc9a6905f0eba0a6410187330efa0ddc1d28c1398261094614534d8e0a00bc96c835d06be4d345568425159217ac148829904061ccc3be8377074a2a9a9a6c705269a4d3a5a3c3a5168d4d3e017820325b2109c399877d06ee))) (q (q (ReplayFast.packedGroup 6 0x2a940cf8ab108be369c0c18a989b4f12f444f4d9d8a0a43ba6cdc5eb01f20b2414a4d798fde1f0a627d163189d2ede97384bb038a073425e919b176d354601c918c9a7b00e48c686ab0d4612ec25e8687094934ee25f84c1009a0ecc1cd4d398a360d5269bc4f9083934c625e84c1012a15f41ee4d278bd60a52680c65f0951327625e9161097e105c27b80152259321e97386868ce347943384c83897e12f48904c7d8bd6184a05ec0bd240131b61db8b788b4b1b3c87880bd0b4a49ba61dcc3b06d9319636583fd2272317e3f385c8987746c43b74c29897e12f45d64c0d8bd245825dbc19d094d2eb607d8416970b12f42608b7d8ae20f525bcc04d07352dc630e812d0d920c345b6c36d0eda1e9c21d4b538cb605bc1984b5180ae470a5a5c4b3092617fc26491770c751f2e36887ca968b49342a34ac1a4fe1062550c1bd23811d7e3af82ab055a32123afcc8705823272311c07d0abe4b822b1c6af0bad0f262b883d886f315f41ed4223807200d401d801b0022003c00684ef09fa13c428e851b06f2145c11184290792158c693875f19062ae48cf872f21b2188c27592f51a19188e8cf872f21b21cac3cc80ed1a1a43b468083db08ba188a2b1c00d001e004400d822308520f242b18aa11b392ab6128821e954310a427e8d5109e20804396875109de2a842748ac31b092a86100872b073e10d439790d90f3203b4208845d07b635e48768d848ac7003400780110036088c21483c90ac63a6c1d588f48ac7003400780110036088c21483c909fa158c10087330de61bf481283ab01aa018c002810f00b6026a2b1c00d001e004400d822308520f2427e84ef0ac6006c10087330f2a1cac847800d16a6400c1ce83ab01aa17041ef8402948f03540524563803613f410087330f2a10a421184f109de003c00683db07b2291c06a8562948f13c400783d907be0f6c2148423001a291c2778563897a407c614901908de0e7c1f285629523001404d4a478756421a1e4c4f109de410c7588d9b1a4a2ab41e4456780fa027a1e4c00d233e1cc43b2872b0f3241d4076801b001e0f24771804501e21b7c03d807d00ee3c4c80383db08ba159c122820f09d2188a2b3cc7118da003c11c831d1f9a05f41a3834d03ce04fc0a1866503761dc41b643c9801a087c122825122623c4a111c4f1044638c47198daf192e34ec550919f0e561ccc37e83c91c160f6c22e8d3b0f32176c27785671c2d03c607880790dbd159e39f80090c450f2603e8a908447088c64c8c85193631d45a2919f0e5e436455385c11921088e27984f109fa13bc52382230792159c6d98e0f07b208041ef87330f2a430c70d456789e213f427785671b4e0f6c22e85db09de2b043e887d90f321bf41cf84351b521044004873e958336a42e08aa78bfe16222b3c2010e661bcc37e8567268a381a319c4a502ca12ba318c1650905159e1ed83d904021cac22e87990bb6159c311c411086a0e7a2b3c4210012080439986fd0e7e12f41cf83e5154e3854709846f0ac711145a843c99c6a36c470685db04020f6c395873308ba1e64379839f086a386420883ab01aa001c031422380fa2d2c71a8db10bb60804395874d0792158c2b3856b1b96088c6ec82ab01e609fc36f831d008a08e41288dbe844738d46d882010e5641d45628ac104e6088c0228ac90dbe0b54097829305a60bfc31986310c45088e71a8dbf0c6a37ac1728297045e088a1e4c2010e56423c03e839d07be0f225abc6c910192d2e5a58b53211e1f448768da896a742fc5a34b4b8abe01f4100872b0e661cbc84786fd21b20f2c39f80a30b16117424681730cbe12b470a4a4789e213f42778d3d1a5234fc86b84211a6e1cbc69c90d91496291c1ce839f088a2d2c69883db08de0f945a8c1d909a2116a5a5d0ed1a652d1e03e9082968b0af46454b3d82e612b2581c2e504412bde32886869593148c9334ac3875617042a34ab9857633c2556c2bb1f992a8615e8df495231cfc70b4a8b8d4e1a7c543c6090d0d29c61cc83a1009a0f0a533c07d0abe41f41e44763840a0d343b1872e9257009c0108c7c8ff708d40b5832a8dcf03cc151827f0ff60812272c6e709ca07fc39590890e9a24aa373c27b259a1b9c39881fc8e8b00ac18f80eb045a1d1484486e70e5609fc272820493ff0b24935472794ae27fc14c829d0e4d294e288802f040127fe4ff8a5a9407084439cc7390e5927fe4f8802f0a22081439590890e9a27fc530908f20ea0c4452c82d714a609f427584e90bb2178c1088a67000a280a529c3110012001c079821114ce139c2f48a03a2d211741e549ff86220c7c49582d714b227c616592a892eb17a44b6c46722d124ae13d827909d6002411648e98d9e132a446c511005e0812441c9ff06d121be28785dd040a09f43fdc74d0e5511961db806a831307840c4415d8e8e1c140ae8b9f14b6119411d8b3c88cb2a542188bc5084e2eb42f48465178600bc2888b610552081439790d90e661df42b0858b0cbe182c28a8bbf0ff615142c34465952a1194213842d08622eb45db92b717891d86341926888cb0d7c1ad932c82bb1d1c38281c30396119452e8a57148e06740178511054603ac102872b0e661cc439787350e9a1df43b290d90ec20b34168886f04fe17640ae8a770a324c8c3058a710cbe06041a6415d8e9a) (ReplayFast.packedGroup 6 0x7d48da508583c2471a841c1f5245d1dd63678774a0d712f4835507d805e0dda789c50326613b8e47f83f3120938c603d90849c5b119c1ed4e0f83e24912706c04d076e4562705c5270a521ae26ecc5eb058e1842556c52d1559375e28b90ac85c7187c1714dcb845e2d4a6dfc49f249136c60b2847e9b5f07d426c4da78d5e1aa42fb91789a7b01541cd4d318ada144c27d4d018a5e0e7264ec6b7097e04e4641c05103b10fae1f5884d07de27221f5c3f907d6211a636cc6d07f20fdc4274c6d909a0fec4ee4c6798ce375c1518dac98cf0aec1528e5498c710ac2188e2c8e4f1c9c52e4c55839a072c624d2030529310e26080c503b130de0f38148982f14dc8844c07892a3892601c57d012a12841ed4bf98b5e13ea1a9c6cf06a50f862d083e097e707e436d84da97b317ac3054bcd812611bc1ed4bbb8d421aa43424ba383e6440a5c2c5dd04f92dee94187a30fd92d7e0188b5e96d34b9c69e47e38f7a44bc3f14b6380422bea486c3eb12192d7e0258a4a968703ac13e4b2d8a462ca68b1885296474b443bd4acd85962b1e0cd807295634d84394800323dd2aae162908c954b0b1407c8037023d2a7e25f84c116f1292e070806889db13b414e82af16c513b65c482a316bd11862078c4f14962a042768461158d2a36172829088c314142308d51153e2a26017930a88c30e8c2308a9f1083146c85644ed95022a94627850515562a244208acd151a17042764aa5881e292c6278aa508c22c8c28e8a9e954b2ac4544c55f0ac22a946988a8896470e8c23090ad153d2ac6540840f1496313c55892e7153d2ac6282802f155642e41bb44ed89da43642c1c5ff0b052a3625f84bd0bb61774558912115192bd627f930095df05248d4836895d3060c0514ab7808a1bba512c77f0dfe4c3a207c40f1a622894515c099048528965c2840e94270a6408f453d857a3672254d2510145117e3a6827a881f103c22f853d144a157c03e8a13189e13fc25d84bd0952197c2c587d90dfa028c0b984a68953103c22f853d189e13fc5098a2500fa157c55b8a2b097612f4254817301461bfc3ed90ed15e92ade25d84bd0e661cbc37e8ab6958700cc8b2811e945714f462784ff14260802512ca13189e14f427f8aef0402313c399877d158628945158d3b179928ae27f8a2a95871cb43a88b2309fe2b0c5fc4ab7a1b2028c2c581731a0128c62918045041d284e013801d00522ba469d8a128e4b178c16b827c8a7b458c62a445f881e117c69c8c4f0a7a28c4392850315d128c60148ae88e4b103c22f853d0e4a1dfc37f8a311a7230a455b4a31897612f434184a902e6028c03e8aee8e4b14f469c8c4f14562ba229ecb2d1a7230a462784bb097a1414013853d0d0612a40b987250efe28ac5e68b69174601f415180a3257a3672515c37707520e945158b2918351c960138505261114f60138c4f0a0a34e43928bf321aa14f2392c027189e14145968d39146214f43bf87351b3a0af43924a31989e14145968d39179a2f645188b690bc60aac6ce872b0e5215ac11e8b42965b34e46278c830ec208f455b8505004e2cb439587330efa14f45e68bf317b228c45a185db0ad61ca2596c02715f714141004ab795d22c542128afa8ec317ac16487608a7b0ddc29e8ab6963f17ac3b04abd83de1b3c1b690f71da12ade5ef8c5b084a30c2506d25106ed117e22f840e88c312fc26083a307520e6c0268a0c88bf07140e68099033a12ec25e84a6881f103c2308abd154a2b3422f842b153d210625f84c10a46415c542445f989e2adc64e8ab108be02640eb81c5097a2aac1d78d3b141a039c1d5884088c3103c2308b1f165a0ebc8bf4b2d98522cb462d484181aa2102596c42118612c8e25f84c10a462c8a58fc461081e2c7c6148b2d0856310a596c461081e107c58f4b23a0ae2c8a594c4bf098231b258fcc2917e610845ec4a31897e13042919057163d214e25f84c120ae2cb23c4c0f905291c961558b6288c3103c230453d897612fc1d1845888c3319c6148c3708c234e42128be488c330a461b8c4f0d6a1a8c25f84bd18c6307c2eb85c113b210344e9440f989e369c4298a3116522f940148c4f0a06303461b807d0d6a1a8c25f846118c6103c206853d0bae274a29ec5c1183d103e2af8503097e12f44e783cb081e423c3c487770fa21c941bb853d0b0d11866068c370bf202642c08c0308c22dec5834461897612fc0e281cd08c210344e889d50d8219bc40087bb22ea068c44e4b7b813212fc25e89cf13b6103c0e281cd097a068c5dd889f067a0d14373895705922dea601c581181a30dc25d81c5039a12f426081a30b32301c20689d7138e227c60189d8980f12ec25f84c1113a27444e289d31807078c2d083f10d961f9c2634b29946201f46068b290a0600a420f8c17074a0ddc3bf86ff01462ff625d84bd091e12544eb4b29981a026425d81c5039a12f45ec845f13ae12540d1889e8fcf1f9c2e34a31981a2ff4603841f1799214e6d88c031892147401d8381074630346d78c1700fa02640eb84bf038a130482b8d3b1652039c5188045003a035403188530de2123c37d809c9b5f117c60d8daf01aa34ec51a4daf8132075c0e288531a76039a429c4bb097a36bc24a88529b63147401d83af070136be0e281cd097a068c40b4da7981a02640e281cd157a)) (q (ReplayFast.packedGroup 6 0x3c4c8ee8202a863182428f542d8d521a8434381ab285950be35486a10d1550b63038bf8a8571b2c62f542991460fb444d418982ae06224b8c893134625c43629427821e0774a12c30726e946b636581e92359508e0f3830d283118f6364863d06d9508635b86b5283f49fc20b541d8a8a17229bdc6a90d424dea9bbc10f26ed387e357852f26d24eb2700ce1f084a3802a0dc5050ebd4e0635486af27015066366836ca82f1444544541587e226ba2e3c6cd0b8d504e07c811aa82314c427d4eff874e3bfa603c6cb23591f860878c068b8b1f842e2540f8d9a1712a06c7e9236d502e1e192c908a950260b881d8a80f06fc0e780e6911f501c19b8343111d501e4ca83351159501614b82d0a80716d4a01860727dd0a2e35486af00324fbc303828b05a203ec2fb54038d521a8434381ab0c0e452a8e8c16923a14b2629792c8a79f1adc35a857704724f3c04681d8a80317fc80c52798c0249e431ec8850c7946e624c91b88f430c2c3d053ff871613ea9fec60705a1225e19c833b112d4f5e36493d6a7f700c405a53f9874a140c5445283910a4a0a9fbc2bb1c354fd67ba93f3a03218d480a53f18ada167278acddd1e2a0aa472d53ef8ada4fb62cd84faa7d74b0c00c53ab8d524eac2cc81ab22f14fa6082841aa7cf127434253e586160c3441753e387d620fa9cac281272a0cba9f0c03100d54f7e0de84dca7bb1aa43508686942b003450a53db837e0bea9d9cd0527663dd29ecc11503394f5e35e89aca1cf125c87347fb85021fea9eac607050a0b3a961c6b70d6a03f496153d3846a025a9e8c6cd06d14f3e04893b6a79b116c37053cb805e00ac6ff53c9912a261419e89aca78b4f1445293c7866e222a9e2c77513230cd44c84f3b9e760a8c74d53c39cda3c841558fb8a78303ec08d53bf8a5e0e829dec38508a926ae36386c9135546d636491b4a7771aa419793b6a3831b248e053b980421bac0fe497d8c3a187c4be53b78aee08e29dacd051fae0ea480a53b38286384a9d8c51526e14ebe1858946a75b14bc1cc53a189de4e829d5c6071da92246199833f068222429d4c01304714e9e7eb9009083e404a9d2c9a313420fc44cd53a38a264dc29d0c4f10b714e7e28486e4a73b15d41ec539b8d6e1ad4043c087010a0762656ccad10494e66006800f01a14e5e028839ca72b071c17c539382764d9c17e5391802e046a9c7d36705a14e361839386a7170c343f253898fc218f2992d3250c7d4e1e35e81dd021e4e162ff9374a707043c42c53818c0e17da2abc33f0aad4dfe07c92ba8827104c2fb537d96a6129a9bdc4a30d154de627b84f90b71061e0ee818706d14dde0f386c90d521a849ba85f90d0d1f9608781e7068612643f281878eda1dc4387871d030d4dd6095861f26a9468e17c82f7026e087a3d0c6c1021a125c3d0513f82ae0ce489f4b4b83d22d2a3dac10f26a91e860ee91a30f6e1ed43878719030f061c0a4443388661e843d253738a4e153a9b8c5270a994dbe01086eb16c52fe62d98bf885130a241974aef8d6e1ad407b811a86130c240f38aeea6db0444301935495df043419f8aeea6d700dc08d5369889a04e41ce53678bea13ea9b2c28505f14d8e15f8eaa8d230e8402a82fc829f0444301814e8c8317a4308463d8c821a4431e536182ca106a9afc0d103b125463018950a6bb180c4ae535b8222231294fc1e902564662873d0e7253d3b461868ed08317043c0c55355a64a18ea9a8c44f09bd46668cc84c6a69f0a0486453459e1a0ea477d4ee382760bf2656c4c31dc506a60d48caca663360431a8d84a65b31fc6c083a91add4c6614082d0a613103421c50a783e2310a3bac49706861dd2052c12b060e429c05253018502456a97cc28122b6071c17e42e382560b8a97ac61d08754b8636584cc898b1b2c26252d1893a1202966cca51cf60ea474b413d81ee04f2964c3850b711c7e38f8148a58704040ec50ab8c3e04ac85550a7a14e053295bc0872362310a937c16f02ce106a928c14d214e18ea926c13b05f54916964872aa45f00540354f09884a3c2285dd2d10e5d332e0f083430fc91d7e013875f261d2a1e01380a10ebf4af410041a98ebe326c1548cca831b42ec1e5418b831606a40c641ab8d521a84543414f8c821fcc388814b829e06ac0a54187835e061a90dc30d132d47be72e8c9f074e397a8f2c80505f9471e6548e93074e39fa86ac057043d42a630f90a921a9470e02286e48e6f1cdc2a34cad8ebe32b28e0c1e7236b0da4442863ea3630154222839ea2ff0bf418b51779c06318c7195175801e004c03751618c3e04ac40651598096012417e51318d8e07a426647418e82083a768c1e722611dd676890f70ee944c636791fd0ee9029630f863e8143029400080a08dcb008c372512f877201348ab46e580c61b9488f4d799af218fa3f0c7ef0fc11d5e3ab90dca25b07c40ce512b809a0e72890cb4506ed43c62af90d6a1db03ac5c250dd8fda18ea581c4f309de0b945818015052d303628592f88dcf178c3734ac1981a2b023a2c2a50e89435e28490dc8e4f1c143934ae980f62ba2437c2ab10dd2d2e35e8b4a948f007452350d583ca486a861c361225534c62938d3098ab040462a50bf804e08023e5c35d0f95427e284909ea17313fc87644c98966132283ec51120f924ae017892aa10f) (q (ReplayFast.packedGroup 6 0x2c489693d9022e02faa37c03b06f951b62bc83d4a8d71aa434e85d6a8d315242a59108a8cf04ec858828b23c9517e18d90c8a8830d8c13851fd8d9207bc8fe91a0a87f004c1ed54338a560ee42a84b25808a2c940fe46338c6644b4257542d8a3616729e4c85f11e60cf446f488f911e4f2212fc25f28a150ae4898919092221a2433c49510cd3abe2888eaea817066ca1f53eb8b0250ca9ebc6c727ad26ae36289aaa5a3193c96842e3860e0b8a926c0210405485e28590bea1ab18b4926428b8a6e43520d5c361242d03060d5828b28560302145c0c1051606ac2cd917501be0394a0582d3059e00cc02693eaa817181c5fc8d008a4f1aa435085270b96502c343542ba85a3402a05c6090aa54e8ea1592e08b97172c9d151198d060b4a2bbc17d150d06ae35486a122321a1c30381ab0aee517c1215119a8161664060828b0ada019c03286a90d421a2407080df01ca099c11e82cf05a64fac29785b907c6025c0c88aee944b28941bb428b84de0a2a828c011002a01ba145c6a90d420a2c34382c704d6414406086af22ea0c648ac806f223202bc97c826726f74edc1215051851650b4060806505161aa435086af04d64464343937b063204ec9df46b590c6238c19a88ec85170a2c82885b704d60304a2886b50b66166c357856d06324e3c9c9d39321614146060828b1a012436a34905112194fbe0488325020205c29c0cfc3074a3e7a961cf9f23ba39ba680c04d1a010a2e135828a8fcf149c2dc428b8d6a0c649f7859b0ada1f9c0628385051607c4250942117f20a149c0428b818215b43f383e30a5e019c03286a1251a166c2b686a92586129c0b6828aa7df1aa435086890c0e51042d993eea883166c2b6852f229616e235ac6a128821ad43419409a35e116a35ac26b2882519c35486a10d12127425181f704ce1ad29c7c5b325d91ad6060945122ea1adc35a86af08ae0c6409d92f9271e0a0c06f9408a8d341444ee5467a882116aa32c03523192bbe0198aeea8c7146c8c054558a5e0f8c895545180965112a14d429113135c62148d70a8830edc0604daba06a109c7194c9d993a51046d94c9d884a10c46d5457781c20306137857728a203042bb8c9d03ee5152060cc9d0aee07dca08844f01ce03049df54598d8a4c9aa28c6a1251950460fb91248fcf099ca2c44c58d961f9c26253658a6208723f4c7e9283115de64e93650aee090aa05c6070a5e4fba9b2d45128164e8c2cd856d08b609ac64e86af280e518c46982fb26ca5042a31d40f11e9171e2e39418a817514464e86a9280e2a84133823d0662166c9b9856d0d6e1aa435a86a10d5e518c303940b27de0e0c69c915f00220b3417d8296a8c715b41698d39281515de2bb86a10d521a1c30381ab28b951861409182a8a3327435486a128a206ac34382430c0e517e2bb945d8a5e13eaa2dcabd11d95146133859b0ada09ac64e911b28a2516629785b8a8a3501c35785b306320bf414284faa6f70b1c9bd539ba8a2241a478d39b11e1515e2af85611dd15156073912501823402a29c2c705f9061e087818686a723b41a98904a8a324141f888fea81f3dd466b83ab1f1546660f491988fd31fa4a0754478186039a8dbc5c7236d505618688f096e3079c5b852fba82a26da2e3c7e90b8d392e04192fa9c8f0c7c3734e419c9639042128e46a64310ac20f8d14a1e304ec22a4867890e219a75ed44706313ac62868eb0993b09bc64e4e3d861a23b26f2cddf1bda10946f24c9da2360904878932126e602bc05880a904d632741d180d301ba038c29783830c0e197c14c86af15de514416693eb285a13ec02a939d0ab20bec4698ebd1cca368464f8e5d0a06007c71e4ebd9fea3af45448ccea8a31abc163944f8632513683682fca3bb22348ee907ca6431aa43509320a8970b4ca0982cea8930b4ca23c2e505a150de37594370a1e14148214eaf8a12140c7574e3da386435c71e4ff58a0a142c2888ff4a88b14c410f51198a624462878c59b03553e1e8788431084e3e1a878cf6508523d6a75ec6eb00423b0c75e90f11d75510ea218c8d1926109464d5443a88610c42138d14a88733ec2148cf4a883109c751543f806e4f02a1ece7d1b4a10a474353e98a2615429cdc8e7066a21aa9c7c2cf26f70bf418c52c38d06129c961848302364e3a961c683094e120c07d810505a1327613782410d521a8496186870d16181ca168c9c83130cd40c44c9d81c614bc22d8c9ca6ef23bc434833511c94b0e9cd86a101c6137424e928d04824dec06e826b035602bc05486a90d421a1c35b86b50d5e2bbc22b93e9059a4b0c09a81d902e2446c97c88d312ee22649bb8996a7d31abc6ec83190276446c17e539b84824e6c29381ab0aa14e6e13586b701ba1ad407186a1251a09048ef852f236207649cd911b09ba12749bd86a90d5e06ac343860717f2340400a817125f20c644698e1f268b241c1f688fe9c3f3d6466983a91ef132761cc8d011c3e4fa42358c9c9dff380c1d38c96997b3bfc65c8cbf074a32f277fd34507563bfaa1dd43b19da33841d28ce4a87750ec1d583a91f3550ee7d183a71f691bae02286eaa87313fc2848feaa86f011428586eb80421bac102510787c6441a9f4cd011c3e005420d45f58bea4fa2967c07b259d50d6288875ea86714247fc4fa599de3f2c73a8fa50046) (ReplayFast.packedGroup 6 0x30fc3c7840115ce30fc3e8872b20de2f2c2af9133174141be06984f109fa022c9798bd7216e02d400d8200987f13c48478799078a2f2c9798c3f17ad31c606b8a5f01ae2fb436f8aaf097212cc83784010f2e1cd46388ae6a8ab0edc4da89b728aa133c2eb506f81ae41bc28f54b9801e01a2533ca670c0a467a837c0d301aa287c5d9c3b900e12c4e210842f17ae4abc54e4abb81ae1b7c5ee8be3157610845eb4abb97c610bc0dc8a9c9513090452f41b989e64aba06bc6df151206e406b802d085613cc55d8c47084a4abc61a40d781ae2abc27e83770ef21e44527842b18c1293e25c84b30b820ffa3b7c241149d1c0e83e842b1609035e5578b130e06035c212824114d11c0e1208a6c81af13f427984b909661dbc88f87790f221004381842b01ad2ebe160924c962713f455784b9096600a421283770efe1de439a8791080203543e3876f152f2be429e8bae8f8f2bfc29e8bb28edf10f427984ef083200541cf83b7298106e636f84250dbe06e42798af915fe1c0e95794b88ceb30f456292af18a506e654485390dbe2abc28f8a9703710dae01b8c33023506e62428b1301af13f401783770efe1cd42c08695035a06e434984b70966166c5b1888d01ae0af4381906f0f8e1dbc33a836b13be26944dc89d5296b113c8934b59896a12cc25091ab13ad2a5e27e8aaf005e10941bb87770efe423c39a853d148a2e9c25c84b5096e2ebc23389b3138e0e144e74a45897212d45224a898dbe2abc2798a972976144ca6187770efe52fc84787351512290450883c5084a288c517846722d21ef45054a89890a1de43c88777211e13c425c84b3084a2d641e2840101aa2a245278af925e62bb2544c4fd151129265348a49255e29b293ec5dd055609ea5acc4f1097212d493e8b1301aa29e4a5a83c7010608ec5ac54c389fa447c5208a11005e44daa60c42b146d52fe2798425085610c46238c35255e2aeaa5dca3d297613f45578425187213cca5e916908622afaa5ec4b9096a119c605911f0eee423c1e283c718d601f404194b794ea08fc5aa4a978dbe2abc02694b722de2a5ca5cc43114fd2a5ea5c802f20fa1dfc39a91a520fa1dfc39a87bd152d52e6a5b927d20fa1dfc39a94b90a2601348b787bd158952e693e907d0efe1cd43de8abf009a109461c907d0eee423ca5c94bb88563172a5cc4f3097212d401980fb22d200642338075078e302a93ed27d161552de06984f3086210945898a7f15f24abc57f54b598c229e460792f3187949f62898b0e955f13bc1d18aaf24fa0e9c1d28a3d189a4bb4a59c43d295b109461c527d955e0e8c5f483ab143e01c41d18aaf17d20eac50f8bdd09de4bb421e8bd7225601348d880c5295a03944fc84b1085249f454e54b19c1a2a72a56c9f9096207c40ec921d006652b285bc19b295930fe2ed84b5096e104407480ed187e2a72638c027234a2e82557caaf18e22f5c85b94ad88522a7285bcaaf18e22f5c2898bed15ce0e8c9238a1f2962297ca568015006e108485b8be2a96300842ed84b5096e035490b872b0e661e6437e84110012027aa56c5db006e52b43959135174152be0269352a95b12d425b908f0f320f142088bcb01d2521e045801898e32abc1d18bdd09e613bc6384aaf874613cc27784b1074e2abc51989fd225e01342128c2f290e10c42158ab522d2311c01980fb08d6006406481d9032e4f02557c4f309de2abc2128a2f18e310f41cf8c59802a1062557c4ef25da10f421284311c1a2aba620c0850116424a36fc6df17e312e425b88f511fe0e1448043c5897212d42af83c495970ec42aa4a4580fa0f1a36fc6df15960e8ca568bf1074e0e945228c7118b214ac976843d084e3102a56c3a3295a29141d592dd18e152b61d1923aa957423c3e890b88dbf1b7c5f8946f075e3162a54c3af08b5529e36b84d6a94b26dc4d789b529431b5c4034b13897212cca5246df9626528436f8a44a94b41f43c98400a91712e4259948aa947178c20854a19c1a316236fd41707560e9c6388bf1164231620add089010208b40ad86de84fb178c13e549f8abe0f2aa4ec01d00c5526e39a8b62a933148c3bb830720ea499a265c6cb0995525e33485070b09117e16b81fd09ca1cac275845ea7c74f8c4da83f3135d525624e873aa3ab16448ea4379812a0de2a49c0572929374ea4982c10556374aa4ac5370739524e6d282ad1ca1524627a84f10aa525462ff8950a91f17c42f686b8a91b108473e4e9f884a3a7aa45d07d0f260ffaa44c52d04411e4e3c9877aa507179c2f286b8972f07ac364928306d919be323848d0cdd2e5608a8117018d202e19781070cb6195420a476b972e2e540ec47198e321dac1b347ad87f61b343d6880b252d06d61b681b50eda1c3c8d453ed8b264fb2384c1eb0e114bd67bf8f8f084a3d72857c567215e2d1a384c70901b52db6096861d0d922db2932c12d25e946a60f292648f6f46a4a0c44cd8d96133234bc6c507fa13343db87b90fde1f7431b86970b9113360f683fd0999468618691a0a90f112402a839ea90b145c1c053ad87324eb4a41c5330d715206705854c98ab3154150547f8a360e0281ac41f085640d2a3ec54511994e262a29389283951ee2168e2aa83b1b14a0e54798bd21052a3bc52b0a9936ae6d58ff6a8eb0e64a39c39f00a2424aa38c1c10392))))) (q (q (q (ReplayFast.packedGroup 6 0x279e1aa92e5187210a455f47af8dbe116c1c286008f1f14a431284fa880b1b7c20283cf0c0312e42598a55139110162ba857909ea035c25a84b3080a18041bd876f889e275a381c5ff13cd18062dd800701ae1b7c2588583089e133c2a68a0117d21ae421f94ac8b0712d425989d6880b12d425989d7080a113ca4844058aea15e400380d70dbe12c45008405089e133c35c843f0a7b30e41bd842517d110162ba8571096a12cc4f685d70da212921ffc43d08ce38b427c8414800f282c300853d0dbe001c38184b5096e160c52f8a9117960ffc3c78799080a2f5c2ed8411216e10a4074936b1539101621e876e87ff1c0c2e084b909660ffc20283a30756034c50f804d27c1160e50586df000e1c0c2c187af15cd28de128828a945f099c1454a0b8a7a035c978460194d2180400386df01ae2b3c51b83ab145d180629e83af000e1b7c06b8a0b075618042178381007629fa505c53d075e035c36f842f159e0e0401d8a0a94d314f436f80070e062f8c2108bd714d20eac50f89e909ee2c4a534c6df161e001a517c601160914f636f80070e062f7406b853d0dbe001c1d5860115fd26c633385888e0717042c085010a720e94527948b16621e443bc8431226e10ac212802913622bfc212842b223e12cc3818c3528aa28ba381c43d0e061dbe25a84b708ce273a232c0d308c914f65678a32800f001c29e8d390edd1f5e2b7857108f51dbe003853d0ede1f5c8e486df0d2a12d40d684b7096629a44e889cf224e311c4ce849f093a22744ea834323cd29a625c84b509660e144e489c7188e295624e8a078bfe27323ebc6750dbd1f1e2b884fa8edf0ebc8e4453d800e035c9788c52800f160c36f8501096a12dc003853d0ede298c2128c53181e30f42158c6108ce10f44e7476f8b06001c29e86df084a29e461e842b18c210c43eb453d8a7a00bc014876e8a7b1b7c2808a070a7a15c406b84b9096610941bb877f0ef21cd43c883ff0b76167412087c714da295453447c78f8e2a5c52ac43d096a12dc25989cf13a2193c23386d30d11281e120850114c6295488f8431084a281a52ac777211e020c11e8a5494c700a452290c106ed14f6120853d14c529263c983768a7b140401483770efe1cd4576853d174d281e5348a49140e13dc53689e9876e4bba4d8ca63180a2feca058aa2800f2fb44d8800693cb009c3d849b184821b7c4d88a5f143e007406a823d15ce2e845a082bd259d26c61db8bdc879b0e141ea4083897212d4041856b0799101e25c84b5096e12cc4f4838513c903fe369928c800f2fb42c18ae701fe287c5b18ae700421b7c25b8bdd000e2f5c21e89b0800f1ccc379872b0f3212d425b85db0822001c03180d5151103fe5ee840701fe2f5a203c4070dbd160e06b86df07460e941d5837b143e2f7407f8bd7080f10a4a5840ff809a27e4977843d09ee2de420a841902d2004407f806b08a607dc62140d781ae101c28b858315aa3132570c6d309ad2b562c183a30a2e13cc56a8c3904460df256ac3a306fa0044562c43d08312a46a5583c48b070eac1d184ef0b060df491d800d14662f845174797873244ac519843d145d19d62178ab48b07088c1d1837c89370e8c8ef440781ae13c427e86df093619d454885c1158a2cc43cb858315da4bcc57c8ae1080e066c2148a7e880f2cc4576808b007212e425980b50476034c56a84070ac21e443e994968b072d8c54885c109fa1cbc39690d90ea2151c27384fd0b051e5e2e08b0f160a2d8c397872d21b21d442a384e7292e2ee2300c5c1097212cc1ff87970f221cd43e9860124992cc625c84b3078a0ffc3c88784961f170425c84b30cce0ffc3c887d30b112b1624d86df01ae145c28d8a910b822b1451983b3155d2b1650886749577005408d4a918a3619d45088c5294eb0ef40384a1180720ebc1be47d7a8162b1233ac51b09e61f5c50885c114ea12d42598675136a127c4d9467598c210bc210867494eb146c50885c114f22c3c01387d702e60ecc52080d5097212cc20087970dea1bfc548949c94231f5c28d8abb14220ebc6294a11897212cc1ff87970dfe05cc53a87af0766291c5084abb8a36145c55747d78a36145c3eb8b0f0b822abc1d78afe955f12e425994a48faf13cc3eb8aaf0022088c5348419087a29b2557c37d14eb0ebc53647d78a361ebc25c84b30fae1ccc3ca840101a603545208035076647da3ebc7af0a3613f4877829905820aac5628aaf17051ebe25c84b30b820ffc3cb87910e6a1f4c8cf86018c02162224dc0d70a2e1b7c24d8a750a2e146c58587af18d61f5c8cf87bd05320aac55f8b7f155f00ec83b47d78a2e12e425987330f2a100406a87d68f5f31ac0b987af0e661bf452387d7a1e628f23d7c027234a2f0224dc0d70a2e146c63584fd0dbe2abc0b987af093631723d7c4b509662d645e0866913b6127c4ef449b896a12cc333849b0f5e1f5c11d858b0ac22d52557c0d70072145c585851b18d61b7c25c84b5155e01d40458c0b0abe0f3484787d122662f02557c0b501a6099c0708bc1147a0af4a1b828b166126be162807281af2aec06b86df187e2a245d08ae70a262fa44fc8aaf09de12e425a84b1096614f43958733211e1e5452284011796035450f8bdd076e26bc4da89b323620f942689234987f2aec06b86df155e12e42598bed18e2) (ReplayFast.packedGroup 6 0x1764181447b800e17a42f585d9074a14f45b3847b08f914f6279837a88fb12d425b8bcb17ae297c07984112102291223dc4b5096e08ec4208bcb17ae2d0407984112102020a1e3cbed16322902181c4b5096e302c5bf8c3901e610443cd8787078a020c52294b718d5035e00384b9096a12dc06b847d0d5e16dc18185d90bd617a422683e3038e30046178b7501e610443cd878701060f1c5a7807527750c0e2d78007070a0f8c181851d28b90c0e2d58007096a2fe428c851518a60c8c181847b138111f606b8007096a12c425990930c4a0e141c8867508fa160429e85150bae0c8c4df928d0c010c8e1918bdc8a7b11f42c084b50b064a3429e86008ceb14741bd447d800e314c1c0c5190f8d035e06b8385070211f2312d2830bd219d223ec39121260f3c00384b108fa13ec31286758bca0744226447d8bd213ea1c0c0070a3a2f74003851918a614541918aaf0b82313206bc38107c6035a23dc5c117d10e06003897b0bd22fe206bc0070a3a145406b8bdd06070c8c18183c518162bb42e0948a86470e946264303a11e1ddc3c28791149e41f458540d7800e146462940078dbe035c003832306060e0433a847d214a0704485847b212631341c28a688c4b194c35c90930c4a229a485c381064611f418184d7093a242a23ec38108fa1b4c485c6df0972281a23ec0d707021b5c00383230cea0e141c8847c8f2f06cc0d684b7133a22741a19085244a46e233ac38106060c8c06b86df097212dc3cb85ff0cea135c852849d0382278c23d90928ceb1b7c2ff8381096e1b4c4ea447b8cea11ea3cbc38106060c8c36f84b70d42135c24e840487031c5c1c083850f1d19d61c1803b0cea311c2338ab5085230ba0b4c16900311c5e25984b9121511ee5ee8425085630bc2338c4687030e0419180070a5631321c0c4b3097211ec4dd832301ae1b7c1ce800d0e2e0e04617842517b91c5e1ce800d0646035c20583810f2e0e9c5ee447b88f61c5c19184b7096626f44d3847b0a564bb44c649a78646001c06b8c4d0a564bfc1cf498d97ba0e9c519497b8d5e1aa41f192930899229e1e784fa8e2f0e4406b85528e0707241f28482860712cc1818ace8a7b154c2eb447d8a9a3132203c1f122490dfe18390a8860712d425b830306fe11f44f5437f86060dfc191800701ae1b7c3818385072214f42a684df0dae07d44c64369a44a0da2181c323224e0dfc00380d723561b4c85281bf080e42c4226862906060e142a9847a860712e425a89a7114e25ec087830315210dfe25a84b706fe273a23ec5ff0dbd0dfe25a84b906fe0e144e3447b8646001c626437f8b0611ec19186df096a11f41bf90b30e2e263625684d68e2f12d436f83230b0611ec23e860106fe42940e180d70e2e12e442ac4b5138d1c5e25885ab291e1054223839115a918064d9884b07f6276223ec4b1251a07dc35086a50da6136493f8703095a105c20d83e909f2112482c81d886ff1b5c369837f138511ee19186df096a070485286d70da6270c38180c506ff0dfc1fd85ff13dd0dfe2ff8854864712cc1918601159d0c8e00386df064629b419183a3000e1b7c1da83af076e2fa451e850d085652f462e43238c020c8c25b84b3087a2742191caf90c020dfc06b878f152e180425989b506fe1aa43188af90c021e3c221847b15fe16ac35484850c02035c34a81b3035a12cc25788a1131a31b45fc80c10bee2564139913f06720c8c38b447b88f611f435492568c47188c8cf4aff82de476257cc4b9096618044e44acf896a244a300c601000e1b7c25a84b7159e17fc4f591ab0da622a40878a9105fe0c344d48ae783f2440a567c60106fe1b7c25b840515471b4c57c4703897212d43814601889e0dfc06b86df15461b4c567860115ce2be624e93df25a12b9e25c84b50962271c84984430722075456ad1090d712b3e22780d706f6001c36f94b317d1180625c84b526e2172c2d58bbb0c02271a551ca890dbd2a5e849843d072207243298482951317fc48446578bfe276a329c6530cae13ea53fc5ab21250dfe1bf8a971546113c53f8a8895470dfc00386df15463174567842b17d12b3e1bf80071546317406b86df070610bc01d8abe9547035c972837f0dbe2a8c567843d152d2b3e212842b18692a8e36f837f152e2f8c25984b513ae2e8433589df0c9e1a341208a5f0306228421e8db0952f12dc25989d108ae0dfc39d80070dbe12dc4ce830d152210bc54b83bb18b92a5e218842f17c52a4634c81ad036e1a4c9924a89800e035c36f8c5d085610bc5f4907b157d29b61d783b5295a2fa2203c4b5096e273a1bfc37f096a12dc3c78407139d1e3e25b84b313a1101e1bf86df093a12dc202c5ff13a90dfe06b84b5096212cc202878f080e29b41ea83db001e2a241bf89f913ce13444eb4a89896a12cc3b74a7f81ae44a2536c78f080a29e2203c78f080a101c5368a7981260f6a203c78f09a2101c22d4a6d887a29b24e1c5ff138529b63c784050dbe0f5421284b113f6279a534c5ab26e1279e22283e503b11ebe1d38a3c8f1f279c36f80d7000e10143d7846d08ce109461c878f13f612c4687838528ed29561d1845a93cf180436f47af88da119c202800701ae1b7c25889e717d227e45eb8429153a1ebc22784cf093e520450583d90b561e3c35c4a0b801e4e424f6c38508b5)) (q (ReplayFast.packedGroup 6 0x12c42a1843d0bb227844d1938b114517662a28be918ba107c61c44b1878a001c035869d0d4a051c36986db099e135492d8583096205944f345838b0617640b28db1243206822c1c4b70bcd0f1603586d30646001c30583c517e10d9e33883668a8722644cb80d71371051e03585830db6051c25a830d133d051e25a84b3122612dc25a890f00d61b5c25a8543028e0e144e0414780d61b4c19180070c16001c2fc8699035a06dc349851d0a2a051a2a1c06b0db61b4c19180070bf21a6425a81ad036e1a4c2a1844f0c76182c3fa851d0a2a1dcc2f28999028f494402c81468bcb06b4349836c8a8701ac36d8007096a0e142f289990c72146462980070bf21a640d686930b82150a31cc06b0da60c8c30580068bcb01ac3698323000e0f14305447b83ee1362191c47b000e17e403585eb06461b4c36d8639096a179417f90c9061a0c1c4b945e580d611ec00383230db612d42f2899e8c731a6425a81ad0d2612dc4f589a90c72196c4414639896a12dc1a18337115241544c945e58bf21a640d68693262d11ee2598acf064711ec035869d000e17a4191847f038e1a7c25b84b313a227b4226447b80d61a7400385e906464a446d88699035a1b5c36986db08f60e142f288a51132228c44588930a8a0c3419b91b48bcb001c23d85eb0bca432417f80070bf21a640d681b70d261ed22f2c0070bf206b43498971271625e4087830d26e914f61d7867486470c8c3c7806b000e19fc36d8323093e11ee25b879713a90c8e03580070cfe17a427984f70d421a7434f83850e06424c1e8847b2162113409a85e50dae127c2a680070cea0c8c29e45e5800e19d433f84af0bd2183c08b8c2f17ba109c55a447b899e27b21e2c0070a3a145419143098a321672035c06b08f618e48d585d900d611ec31c80070bf20f1435485e509ba1cec0de867308fe17a45fc851d0a2a0c22339c699035a06dc349865b0f69179623d863900d612d425b849d139d0f1631c847b00d612d425b83c505fe19cc24e87430bc919ce1e2806b08f618e400384b109ae137439d81c10386424c9418457070e0ebc1da8309114e196e25a84b70bcb0c344d443098e76001c28c9431036e1a4c25b8955061226721e2c63908f6001c1e2851923e218e400385150a3a1464a18806b0d3212d40d681b70d2612dc9b6895e878b18e423d806b096a12dc1e29495139d0f1631c847b00d6001c25a84b1096e196c4d48aa3078a0f3c2f2853309f5196e34c8693000e17e431d87f50ee606b41b6463988f601ac25a84b70c72421c4e7463980d6176423d806b096e179c312c0070bf21a640d681b70d26043c9aa82ff0e85180618787428bcf26749c589d48bb312dc44e447d8bce17a46d8447b80d61e3a0b7c16f0cb60cba1e2c64f093a1ae40e184dc81af0d0c1e2406b81ae01ac2c143038a3214542eb406b80d6070485284dd089e035c06281d5000e12d425883e708864a0c35c93230cf2182c28a85d70c01051e0a387af17d1035e03580c503aa070400385f90d321a5425881b3035a06dc34980d725060c0c8529087089e137424e93230c1614542eb8443219e11ec23e881507f6228a29ec9b912ee4e3444c430380d6035c29e83028a870db444286388a7b1a9c2238702860703140ea84b10d720e441c280070966194c28c85150bae31b44da40d787ce01ae1c280d700d6116a0a3c3a50756287a035c0d7000e0c0c03590870d321a540d981ad036e1a4c0a3843d15fe11f4431414781ae001c181806b089e421c2fc8695096206cc0d6869307c6110c0a3847b0a7a001c2fc86990d2a06cc0d681b70d2611f4452888b11260c3419b92510756470229ec35b0e7611b435c447d8bf2043c9aa82ff061a11f457389a488fb0f1419e874313050f1624c83c488f726e444c898909320cf41e2c67323710c0e03580d7093a13740de843d0239051e22183e3219d01ae1c880d7000e0c0c03590930b5e16ac21e8385028e147427d4147800e4ec41e284b5028e15144ec4147800e17e434c81ad036e1a4c5f4863718720e9c3f984270e22051a035c0d7096a12cc3b780d7087a001c33a806b07890f1e28a860a878b12d44d9406b87c60e4406b83c5000e12c41e3835f00d646cc5f48c39074e11f2035c0d7088612c41af86b90af20e4c1e283a507562f5c50f806b14f2279a1e3c39301ae0f141e383a507562f5c50f847b00d713440fb8be300d6108c0198a9c88f7035c22184b1074a27e435c85790a7211141818007096a137499186790bae2fb432e85c124ee22ac4bf89ef08f64e1a1e3c007078e46cc5f443c781ae0f1400384b1074e0f1c8d98c3908fb28f4213841f157e317401984d113ce03dc0c8811a878f46cc50043c588b6035a181c0d7096a12cc181876f000e12c41e283c707c64a0a23dc30711b50f1e2f485eb0bb212d425b831113f627d44f980f3082227c43cf89f70ea60c2c39243c5896a001c4d985eb09f2116c08484b5021e0f1417f830d060e43244b98ba3110d0f1600385f90d3212d40d681b70d2618ec3f98711029a46a402c83c5102e43f4a0843c583ea43f482c819c8607035c25a90930b560e144d9800709e64dc418185d9074a0eac2a1853f078e11ec1e28bca88f7176458c8a23078b157c8fd83c4878f001c279937106060eac1d2847b078d0c0e00385e90bd6) (q (ReplayFast.packedGroup 6 0x4fc2224c6af28a20bea113c57107b508260f38b6c827b1c9c526409d827a076204dc1f5214a082435284bb013602740588226813b013490e84648137026c0588daf03ea429434f8209013a1a9489384bb0322112409d831911a63582224c44d03b203ec05f409b83ea429435284bb01360a643bc81f5214a1a7c04e82090d4a12ec058912d01be071c224844c8ef3037c91947539ba63cd41548e0486cb0e941b2409b83ea429487986a1252a46ac04d8779265e1d4c27e85110a1e141496a8ff707d244ba3a9c09b03ea429434f8209013a1a94069817309761d4c39247798136009c87992952356034c0b98779040a1ccc3c2c6fd01411de627e85111fea1e147fc44058a12140c28690428137026c0b9877908091e1630584f70a9d1de627e81f5214a43cc350929523564cbc96a83e9225e39fc3b7c5031d61026e0fa90a50d3e027410486a50976026c3a9c075026a113406f8448813705cc04d84048893013490e844903b110262a28906880b034c2618e931d52028437c86ff0f221dfc20284090b823a9c1df8e7f0e8300a489b4405a52a0e8c91d8e7f074a1554753409b84124a540698173231a39fc749802901361bfc3bf837707460e94753852b27d1030e0148a0d0135027610481f5224e4a5425891ab080a0e8c032809d231a4cbc90e869501851c960138205257a026a34ac5130cae1672061ce3d0d2a030c281850d20791a5605880d302e63fac6b98f5d01420c6c37e82990e66367473f40c381a605cc061802906cb283405040c39c7a02c46ca8d6106364f6420b83651b0d027620283a30962034c0b984c307720ecc061901720763fb4281869500520ddc3bf87790dfe1e4404e840100ea01f41ef83d72009030e2029127041238f41d983b900ca0e8c06984c3287203840618f751eba3e2c6b085c10cc700a45248408818707d4852869f224e0c6c18c8663039e030c14582fd058a03c2331d12703ea429435284b1235612eca0f921d06360a640698173225a0b2c33147179eba3dfc2138de68d2b03846c946638cc635cc6c384251b29198e05086fd0e66467c331469386f2090a311c0270c45198e75583651d39195e27a84f10a9d119606f81d8880b08245974365880a103432b42dd89ea13c42a642dba162419a104c1f5015a003c85286a1096208241f483db06f215c4121420983ea12c4852869f015a019c0198209002244ac27b841b044e1132104c1f500ce003c00690a50d4212c41044227838e0672104c39b073e0fa427a83da83770a2c86a414586c21b5c2d686b8825f145c29583b10aa503c690e819c81db2e7c98d829915ca0c441ae836101da2cfc982823d04762f245f58a5d0abe142c8cf9337004e46f4399865f0cd21bf45f7871101462a6c0b9833d05960b244408693171503b698d829915ca0c441ae835f01e20c7c5b292d70e0a2f5499b8027025e2fbc6cd85eb15360a5c0be80ed002200540fe8b250e66287437e809b08ca2f6a097c22501e20c7c5b287050132090c1af835d25ae2f5498d842915360b149958b8b09ee2f6c31a8be70ba20ed49f440f1a5b60d7c1ae812f16ca4b5c5ea8ae50e0a009c99b931b05320c444fc8351171607f439587330e62422437e8765044e08b412482470ad2051410482dd05b6002c07880e9052e17ac5f784e502f606ec3e283650cc60d22272c34d01360d1c33181eb101905161ae835f11a104be98d829915ca0c4409792db17160b5c0ff84e309c904be98d829915ca0c44395874d028a04bc5c5414585ae117c0018278825f1cac097874d21124c6c14c9149045a057400482cb0d2a09fa097c2ff0e561d34844931b053227e4188835d06a20d6c27585650ad2158413f827b001204bc07580ef05c2089c12388df0e2e079c0a2471786b60d7446f8beb048229744fc83510e2e239c137881f01aa2f4238bc6cd0f8a079c0dd471586ba2172388c02502fa028a381c50b268e485a36fc5230a8d1a661ae835f058a0a3a34ac5dd17dd1a4e16b8b648ce738a47f68427205519c69f686868bcf179c583465ba41e4b122f3cc1f0ce2313c2f38be51a7628e45948505097613041d5865b156e0ff41fa89c88ce3179c5f284bf09820ec406b465b8bce2f9459685470f9e1cd45b18d3b1471179e32d8a390bce505a32dc511005e0804399877d06ee0e8c54f4639802652e2312d253223d179e1d184bf09820ea406b8c4e8bcb1b847c78f7f084a10a47ae83551bcd176628d92d489c300e405a422b8bb2138c27087410455176610085b50e56139c844822a8b6b4914100458383e606822a1c1f509bd135614580cf292511f626690f728310c8e0b281f5093e06820dbc0b90e2906ce3d587a4835b0d842da86b880d707c405881a2800f12e4003806b10a9035e2958398800f035c191806b000e06b48d5908702ca11f434e84810c1613c48829082835b035c191873b00d6001c2fc8699097206b40db8693113613544cd40d7864612e4035849f10ca0c8c24e81b301ad135618687b48367189419140d780d6001c2fc8695097206cc0d6869301ad12c624f8dae81af266c06b89cc82d305b40b443c58062521a1c0c65307021202191c71700d712cc0358904828f4ef422d406b828e01ac1e284cf09aa1b6c36986d706461a7400385f90d2a06cc0d686930c16147428a8583089e) (ReplayFast.packedGroup 6 0x1ae2492c4931211244e043935e921f0c2c46047a1868a1e82485c38b11b718b49c948d1856e0abc7e248ab85960c6a454d0191c263ff474987e31e1512068268480914f066c6d748a3822a0b42082c4e5020a42c244ec77b21b2162244dce7f1d3a109c6d648978bd2106a1e9c0c907a522267fa8eaf1d0a13fc741487f8c5a0c5a439c6d515ed1d767148431207d1d4e01483768e2b1a7c17e46cf805a0dda318c0290c27140c29191208c1b02ac50545df863e20ec11643d387a6424a2b4c683061115962d593be84470df4111837a89cb18b477144e38ea63a1a240c2db20ad117e2bc846d07b5102ea47841a86a32e8c13842e188da51b216fc5e92189082e15582bd058237420e8c1d105520aec79441d19bf20a8c6ed40ef89e21832075cbb101de03b40e181cb03a22acc0758275041605f49738a6a84eb4b9c0ce420b841621640e88ab305762bf2123d2b31122225c44440eb83a22acc105835d06be0d8462b82bf15fa00ac28782e1040a1cac39a827518a219a421489411276249461692d916e603ac2ee831f048d09d60e88ab318ae0afc17082df04e90b8607780ed0d5a1a94343851b20961ab4352868703a22acc62b82bf041603bc076835d0386072c535819d02fa21cc2148c2d25b22dcc974831f169909d60e88ab304160d740e181cb06b64ad453541d195fa03bc076919b06ba082c1af875d16e60a8c35686a518ae074462286890cd625720e8c0ef01da074461680fb18ae143c1ae820b06be1d745b985dd05461ab435283611a724aec628868714d619a44a080270f62229c49d892504ea1cac39a82478bbe2d320e8cc5706ba082c1af875d16e60a8c07780ed03a21ab435286b306c20d6c205844d1a7231443438669128225244b08335081a091c43f8965260a18c216fc0ef1aa203b2105c2df18ae082c5b992d9185a03bc0768429156600ec85a932a85bf082c5b980ef01da0d741af851d0bd608fe599829684172bf45d88273053203bc076820b169a08fc1238ab305a200ac9738a6b00f60b7c2718744848f2ec45a6831f01de03b41888d3918a2090c825850b0ac24b9c28b8c57189617742918ab0847f08fc62281c31762082c5a6831f03962acc0d081810e2908fe07780ed233608fc0108109188a070c35284db1762082c5a6831f04e61ab41ae835b18ae0b3c344866b05fe261c4ca86cf029508fe62281c30d4a136c5d8820b169a0c7c14c831103a21ab41ae81d50396117c3b582cb18ae1a243d8866b0e6226543b284950699082e1058027047629aa105c36106ba4c145ff823d18a2157c5d882990a160814399872f0dfa4364105913318ad082e28580ef01da4b9c535807d0e22228c55940ef81de2bf444e8b73005e14441058c51176208fc123889b05bf0a8c102872b0e9a422403d831f045a1b9c69084eb185a2ffc13f85e908ce03a420d423f85be2bf444e8b7317620a8c1058c5101de1464017851106ea0c440e881d50386072c535815d047e2d3418f86e708be30b43b585e90596184a16fcafd113a2dcc5d882a301de00bc288820b18a20dd418881d103aa070c0e5865f0d06091c535815d047e08145a68731063e1d94373845f069a30b43b5817301f60b2c8244247988a2bf444e8b73054603bc01785110d5a072c102841f085a1ccc6168ab30dfa4aac5748481260e2d32077cafd113a2dcc017820b18a227f4188835118ae0aac4548bb10f621cac39890890e9a1d94272865f1136177418f87c52292453413f834d06920b7c17085650ad2091c077817b16ad13961058c5109ca226e11e8b4c89cb00bc3d887330856311439887650dfa1cac3a69089113a2dcc2ee82ab13fa0c441a8807b063e1f148a4914d1a4209fc16f82e10aca15a41238bff01de139444d8b3c91532bf45358bb10416314411f8b4d113a2dcc01787b1063e1cac8448d2117fe226c58b489da5b230b444e842518ad227696c8c2d06ba366c454420b86ba082c62b889d16e64b646cd8c2d1153109c559489d95fa2274844872b0a1200bc4558204913b2bf444e8b4d0a1200bc45582050e5e4364454809906ea05741058c57166e2ec418f866d0dce34846228c2d12ea2ffa455c8a901320dd40ae820b18ae07440ea81c303960a744f8876a915322745a68a6b15fa2ec4453d2c105464224395919e913b22740178afc913b2ec41b0835d260a2ffc1058c570a12227411d8a6b15fa228e03e855f0546467c8de872b0e66423c37e83cb0146117419e92ab0dce30b244ecbb106c20d749828bff06ea2acc152889d0132057244ec50914d601f40be80a30dfa1ccc1028afc84172ec457e802f084a30b496c8b73113a17742fc85090b020c44356835d0d4a0d8433491a50d0e1cac397874d21b2427c5ff9307169a158418f87c50e52082c494489d854e2ec244dc425085630b42338c44911712fc9034887a4060a5a442c4f30b39220e1fa91b690cb095c10f485583ee022c1f486a10d6e16cc95b928c902f0d5c0958720902b071c19747f58c4e0bec17e828506350a2632a82888fe713bc8c947c7861e43523e2c5dd063e09ea3dac5a30d9613341fe8c5e8f5f11a420a479b9bd6109c7b146238a16188a3cbcf871bc91e4618588c48f1f17fc9ae4787877a48ea3bcc2c50635052e0a581e7247109f6079827c8e4f14140ff4465a742)))) (q (q (ReplayFast.packedGroup 6 0x4812130c1c504c11c660e287f68d7307148af468f838a1a3a2f6c1c521c903de0e280f68bcf071435c41d9838a07621b4c1e1066a0da48c5455783c20cfc38c8556898300c452544bf838a2d9c1ce40038012000c04f44bd89ee17b48e782fc83af170487141c583ae12f425f84c1038a0e8c5bc41c5838a47742f3476b84de0faa358d19f004e4b2a2f3c5e722c62f7a2f3cd3b097b458c3b58bdf18361ac451a8b010f9e29bc06a81c5097a179c5db8c5b0a1e1bac42947cf8ed62f7c25e8b690bcd1dae3588b01038a4772358c3a30d62313c4878c1a8d630e8c4ed45db8a56153a276c4f30a9d12ee2ed8af488c314ac54f440fa39609a48b842a589ee18420e2c1c5054a0a6425e85e703ae12ec207846122c62ddc9bf8a6e897712ec25f82bb09d90736a4d87ce838b073428a81c5054a37648b18b76839b07348b18c5a839b12ec25f81cd09db11545da41cd854a0a6425e85e7057a0afc56c8a8101f2073420792bb14a107360e6800d1721075e25d84bf08aa2c020e9c66921ad073615e82bf15020a9456c80f91425071627681d703a607140e691630ed50a962768299150a0a9c15282a3162a2b74549851504e6074c358831706360bf41369170952712f42f38461081e2b1c5284a85a2c62ed2276c4ed15322e24276c4bf09820bfc35881d309da415c17d44ed952612fc26084ed20ae2a1415a8ad095270bfc54982ff0d62074c10382fb09da2b8c5c4c2b7055e2f1a571c4ed15332c541598ae289db0bfc82f84ed15b20a6c5714a93973e2e2454982af15312e2615a82bb17112e7e56e8a8105622b8a5c8c4bf09822e2e29583a08aa314b42a84a9d863e2a725c1cd3707b92a7e2e8904493b712fc26080d6921f0eac54f8a34913f035431246a3a9323c4a25ec4bd0d462e0a355c30d121d1a8e24281c5039a1a8c0d044bd897612f444f89db13ad1a8e24286ab0d461a2c6148d3922c62f7c20f8c3093b712344ef48a5890e276244fc493090e276a24bc497114a122444f44978916125c4ed4b83897a219c25d8bfd11412dfe1ae84bb0da619445984a3386fa0dec00684ef0739200605d92008fff0c2c93c4767893a46ba0d7c8010ece1ffc3d381ae8eb30c3c3ac939505f21a745194b75806248f25b9c1e70d9242aa5b7c28b11b52db65a982968def1bdc9624b6780aa320a1f4d41107d22d9c35083b725192d9ea08938f07d12d96834819e96b348740cf47738f7e1dcc8d04b579e9e3d2c20f8f4496ab39dc1568e4e969f033400c4a8ba7da08dc54584fa969b02cc055813496970a2c8269492969309a49824b419a363fb41d39016967f3b6465883a71da52cf6327868696670794030915328392cc62979482965f17c4234841c965b0e943a94af789ca0c623a7c1cb0e9d279e0f18af68f8b168c4f3424786c6091a23ec2a70f8907be0f7847c87d70fac9f147af8be21eba3b7c5110edd2ca604584e0828b12ec0a243d38b5e0f4a34cc0f90d312aa60038aa8964b001c5e94a29800e28a258bc00718452c4e0038c1c961f001c5c84af3800e2bca532c00714c92c2e0038c26960f001c5fb4b05800e305257fc00718552bf60038c1895f30d5c8b04af78d82439a0a7c30b029d2b062f48ac095db057c9ec455783c2155a574c0c521252b9e250806a95cb09b418c4ad58da647c2567c4dd037e0bf255fc00716912ad60038b6e9567193c3834ab18fba4a82557c00717552a8e01492c4953b178c9a086e68f0307cc3c04a9b8b0228aa54bc4e508a90a7e7298e5f053e36a2548c4e508ad29b622783a094d7073c131488383d6220a534c64923cd297e7e48e7105563c9252ec5b104c5269e36487088eb31a9c34f89a7065d18ee30f812b0e1e1d643f7814905c618ec084928689d316dc9ce427b842213a413d4a4f8a220e9c37549bb8336022c40147f99b7a26ec3fc406d806a01b2526c341114929266b48fb302fe37c2520c6cd187528f6289859c94732a840ce47b783ce1edc61b4a33837e440a511c6a90d1110e632886d3094649b40fa81630d1227fc0d041af881a10e40d790f89403187c5004a1f8ca23b5250ecfa1084a3ef2506d0030cd23ea2503c1e5284928061838b4a93fb06f434e84dc93f71b142a2837e93f3079ca0c41878d920c340c349f79ade35ec2128d8493270fc44c949f5a32e13224f9c1ed21a527be14082cc93db0cf48c448838b42220a13fc5e304fd27ae112824293cf1b342e449e380fa15ac116474f839a1ae213fc0f3063e09fc3a78d2093c3058c19549d5855e22324e7c4b7096a10424e6c50b0abe4a2410249c39fc2108c6ff4891857a0aec7154247848e22424e0c0210a164d1c10049bf85020bdc17a86a7102926f60f3863c937738ac213902c84171a9c34340d983da03620e8c20b03a126a61768220934f06f4881499d83da301a4ccc1f306e5264e2d08c06931b3efc7e3841f1f45261e0e381bf0341260e8138fe9084a40e24bfc2bd1ca91dd63ba8904848f0d0c1234891848e2244963497b9efa3a6c1578fb892f325e415e81d092f325e46d982a71b3d25e615282bf1cb125ce433942a88e71ae4239840a8f271a0433d86b888071e4c20149719bd23d842138f828eeb218c3ba890892c30a0418d495f82d64f4a4a4cfd7203210c470949419c36109c80844e39ba6138a494c56d0ade) (ReplayFast.packedGroup 6 0x12340d7480b8d7a202a815c50b166d2cc636a8b308ecf1b4c3b3502788ce13c41ed801709e6106a35cc2070d712ae61608ab8826312dc098462580461892405c3072709059e0b3880a86cb140c1b2501b8c5a519a4d0d04d0515204e41e8813134132b665689049fcf432410b93669caf0aec15e8dec915b3fa47f7842f1bfd22567ac8de308623df243ec8ad112a0d041a1887c8d870af41538e568d831b0c4eb8abd0d81308e2118c231fcd401671e8774a0070c344774895928a0d1444a48ad915a26b419f8968890745742414ff398020bea4efc10103b12286450888e932323141a0890891434f149e447e58fca4f241a189908fcb21b49e3885e8d8726844ef87e511410d9e36183669fc74c14144916a9a2f04d422645019fd63fbc6b98e7f0a021c92683c0910471307e7f98c1f1fc62d92123c2472791222e68b8fe9075240da205c853081518ce31991728d83269444986c1242516566838fd90752406a2c7c5950da2163c884888a8c5318a42f349e7867a279a744ce531d223a24722827f1cd93fd68ff8a529f7b2dd410f4fa18bd20b42056c54b09f5029e05380ad003130f60b28c3c9f0f2a049154f7f8ca231827a5c64f0bcd3cd6a35868a9e5307748eb44bd8bea12f420d4f25822a045c00c4c3d83961d3c0b18c3c9dc751ac3434ed399d23f0c1d58fb086cb00a41b24ed1840e087435cc3110d713ac669e8eb09d672b646184eb185164a3c1cc446d88da1292757c28b09c93a9e0fb80e69d0b068c0d2803324393a0e60089609ce3071c04b906c82d7071c0b585f305f9396608b81151711393e1688e2fa2da1fe2715c33102ce2ec4196416d8a32182a09ec13d02b905ae0b6816b0cb9388e1af906d0032076408082fc9c3f14646944e0b82d229e2700c2d11b820a5a61ccaa12216449461c4dfd81ee046a4ebc495092621b2433c86713ae123c4504de5920a376e24a88629ba71b240c4491191e62dc44884d299502182a016c02d1a511dd63ba88ec9ba30d740ec4dbd8da2175c3548c869b3f1a946cec6b70bad1cde29187371591366670f8d939b260eac1d38f608ac71a7c2b14d93999e0e9466d496185f6258417e4613805e184a6c3c0f726d5353e83683189a9b13bc27b860a87bb024c0b483dc9a770e9c69b4d0f874e343a201c403226d34de28891c29a1f01149cf4cb192b22af44a145a591da241447f85a511692dbe1af862d16de15ec2f34ca381220062641c9051da223b2638c4a7167a12ba635d49309c91dce482877311d93186368868698bf2a0450982d098bb17cc1674c5ba3c2256262bcc0105f1210e7ef91c51bf51e863d0884298a7300417e4c51888e179a627ca4b22013136472864912312f8e2968b7517c5312e362863e97ef143428893eb1d6519565fb8cdc8bdb0d742f385ed0ca930fe3538c3e989323e43f08860988f3d6431a8fde95f305643238af8987f15fc6004c3d9252197261dca8124d130e60e283a0986f2a1420c4b9197220f940ec4c3581a2444a618c1c5073d30be5ba821a833f07c40cf4c2d9802179a615c6b9044130a617685e6984f07ec18c82eb03b1308e2168b64983f2d942188ff2820f041c00c48458ade195632a84fa8c53222c31484fa8f431e84418481387e6266a3d0c8130f42211260ed17b12920e941d58cf68827194c2094c1b884e10c46c64c19950a30564298418981f34bc69f84251a69302e218842f1fd1301656c839c980318ac31384fa8af315e42f3475d8eba3fb25ffd1410bcd2ff6509906297f717cc32e4bf79ec60e9c7bd4bef9e9233341d38f44972301545c84bed996a3bac1d38ee697d703b450d83a9177d2fa67a88ccd07563d225f3d3311abd26a636894690d0d14d629a89a897cb081c1888a1305e624a427d4be38442487483681d897c307240e081a097bf4b345ef8ca307563a0a5efc3a5074e32aa5eec199032607625edc7cb219e12925ebc5150bd645aa5eacf55058237725dbcbb71f712f4e33e8a8097a31fd418c4bcb8a0644825a2c503168a1d4a58dc2e516351f3602285230f990ae615c8e7697932f246a784ff1a992f26282850b1b312f1e04b801896572cac0fe466b8cda19ac8124bc18aa60c6c18c852928a52eee285850f1c69159e0138566831b157c0c64bb9864a090a5dbc2c11be12ed61608fc49763284c149447788ee1d3a194c32904712eae2a9949114960d7411c46b180fa1ac25d3c5d10aa92e865d082b5053a37525d0cde305523c625cfc16b0fa92e462259236971302fc07347738ee644c25aacb530be907460e88b551b451d66140875896ef031c1314b7580a6013c0ec489f8046227a5b4d0d522d90ab615690ec96cf005c08f4b6596ca2d9c711842b1bf92d9e20f84211c092d967008e2e966319443444b158122076223fc1f31b810f5e1ec83d70af211fa580c50b03fd07160e28b6695c7071491e4add838a2dd256cc1c516612b460e28b64922707144894929838a24a2239c1c508e5102e0e2840a8f2707143c9409d838a0272563c1c52461221e0e28886835b07140d64a99838a48ca549c1c51891021e0e28086950b0714a474a81838a4a0a537c1c5275929460e291a6949707147054a35838a343a3e5c1c50f95284e0e2920293b7071484b490f838a49da429c1c524fd1fde0e29068835707140d547cf838a)) (q (ReplayFast.packedGroup 6 0x32b447691fd12092ede15e93f696df2edc73643678bfe0d9a597c4311d3529c614282d0949b3274a1e49ab87e641ba471c33711c525e62cc93ab0bad25867ec91dd1d2924c6019819703222b8a23ec72b0e9a11f2449d1dd0e2b3a442128e9a8acb15942eb45778aee250c43c834312b907464bc81d08aef15dc4d28345112515de19f8a4c8adb3cbc7f08fd304fe3bf20b5cc3d033905160b583b7028a4a3434f82670516026c03380e501be43cc18d8299063201341d18e230ff621320a2c57702d60514026827100d200c41218233045e43cc1db83b906320c6c13882510ada0134034803122de0a641d18e4f058e1c54426427d9e3e09f47ce471583ea067485981c70e2915de0b5831b05320c641db90f3009a0e8c2bb80df01ca019c133809b251a0a2c34f86d31c461fec3f292c28aef08f4120816b028a0c6c18c83b721e60134138916f0aee164c369859b1142300426b914b0f25169e3f2923e8aef0c6c14c8319074615dc2d3893104c61a844e490a5027621340de832e92630c6c14c83190392073c197884d8d6a4b0a2d3c1f5033a42cc0e486a104c515de99794488a0342d4102416b828a0c6c18c83b9076e43cc02683a305fe01640b58501109a038406f80e500ce099c12185a71d5e03040698577021203dc00c809515d226ac7a5457791120a644508c152586226c8ee8dff0aee35ca450c28527f914060b583b9028a0edc879804d074624c406980e101be039403383190486222418d829905fe01644b0810901ee0b2c00c80750ff602544508f4b135605cc1ef8d770a0247746a58ea9005242ba4b0c0f10d8124c60a2884da1e60edc1d190691e9515b62728c1f12150c268a18ad882d724c403380e501be09040a2884d06360c641db90f3009a05ac2c980c10b3630044858e2321da005c74282ef0236393a177c67d0cee30b20b5c93104ce019c07280df047a09041dc8145109a0c6c14c8319076e43cc02683a305fe1b74898816b0d5e15b471185b90ff60f8c5e388a082d744c4033816b1d5e29c4574857125aa0c2470582d103b20cac07b87f705de0f445ff416b85ce277c17481d9003224a40b585e6926301348b7814504e208f4426831b06320edc87983a305fe24c42c9859b1802242c4b08263139316dc9df496186360c640e782fd058e38ba498c271047a090449882630b6e0fcc3b94931853243cc0e481c1039e067419788a0909b0c6c18c804d16be14d414582e5146e14dc133916f0486512442693fd27d9213618488158dba24a22d3c2e713be328c0ec458f850220544b04145809a09bc03480310c720c6c18c83b9076e051426f86d7037a06fc134828b109a0cbc12193b70bad05163b983b70b1e137c0df86d7009a09bc03480310c720c641dc884d0ac651ac2eb81452236169c4b0920a909b0edc26f81bf0dae529c026826f22de410c18d831921e6173413485910b2e0a2c4858c01185a0bf459782c70ff1163e026826f00d200c48b7831b06320ee417f805904d20a2c2c782c71d5e159442689310bae1b4436049318ba616642cb8d28909b06948b2856305fa204e0e3903a8b1f09a4026826f00d200c48b7863906360c641dc83b721e60bfc16882e7050a0a044098e4f05160e2c2c791d526f5204e1688281050a09a4026826f00d200c4821863907720edc87981a51c9e1214137838b070a42c48ea80d10836090c28f8165044a4edc5b781d910261aec0ed836d157a1da4886884d126220044e451658ba6317c991458f86360a6418c83a305fe0e2c09d862d12c2163ca358c611141163e2c788a191424b0a8b1c2bb11191206240828a987f1abc61f48bd860e22f28b0c29526f22a4a8afc01913bf03f44ef50c5876e42c2611c38b2211307e163851e96cb307c5b2842f18454176369860e9ba323048fe88ca88ef38b427c90c4881711dc2054101a0ba17ac08080fd1ba20a428a4d47d1185102620488f4a0af15d41ed40ef8ad21a0c0774f4ba2923a4a631d17718c6415a025c35b009614d48e794512262277636a8f4a8af34de454045758aea15e21f9c3f313b9444647a890707ee24124e5c467082d213e9a288f487e7444442783f31395421647f890707ea2092486c90d2109454e4a9895b07e225628a6c1f11b81394e15382bd1ca52de65bc92ed0b662ba2850c0ef061109860d690a104c11fa62d187e8a293505c7eb4c5b98b644fe4ad883307fa2562898c4ef2665448680490190852384a85ac02f2169318e8bb8c63085a4102616c35f18592f1e576921d178d35fe7d98d7f02fa38526bbce8d0e4a35da889c0c127e144162c98c0121d943de7ea84211fbd43b60608792a1cf117c2f3425f8a6a097c2f350e589420692869d339052d430647188ed066e242285bc46728f100b6014802ca16b009c0158d2e93bb21344e483f513b942ae0b18d06a1530de40b79304a12f384c6be817d1f61421697d89b489db13dc276502d883e40b2840c505150d3fa68ee842b1d55246e0e1819c91cf3fa48ee8ea490d721ac48d891713ce239a837cfd723ba3a4a834c907104a0ff44824a258052289282bcff7085e3fc2197c281065e4156353896093574e944d5814a910b13e444250438022459262dcc5b025a255281fc2bd23b940ee0df819ca06f0e945a2489f874e227a0ebc4ff03ad2dce1868b72835f) (q (ReplayFast.packedGroup 6 0x3a6c15f8da89ae7081c188819903262dd40cc8193122522fe75f858685370a6c1578ad6866b22fc42c8335118135c66d591871c4210947014d678da23cd260dc9251209303e6078c1b1ae235d26abcf59084a3dca65cc8250f9f0fe448247838f9e382c3c14c77a2121a1a62ec1c503b212fc064801897df3bec7848f0e97db355c06a8cb8962b125455e48b791263d623f6c08d16291e0e3e78f9c8cab16243c18b00837703e454941a9835209b471e41a9835236640d4917b035236640dd826d116e138e47688f5089e082448041a98ba209b471e81a888b3351488f8c76835322dc5f6826d0a7206ec13785bb0fda4d3422b90d511ea47bc32a892b17de0a649158459143e46ac14880731ae6138c1d381a897df142c102872f21b216245f7865f0cd20f1c7be8cdf074e3d9222cc60f0f1e11646b38f7d01aa337a5f6c26d1c7a08ec0dd86d704de16ec3f6934d11ea19548f78bed17de15846068299057a0aec62e922b1bd93e1629591b298bb18343188073032a13725aec4190f2d279e56d82a316b920f650d8a430cd228fa40fcc5d186d203e2b091b88fff32542188d1c8eeb20a4407882b13ce207a318c19b1005116641e88330ffe21420e6c821101e0d0c41541bb8eea09b40dd921b11a6435422c88b70ba23faa0ddc1bb039a366431841cd83761dd42dd824108b607320ddc7750ba2116c0dd4ebfa1b60dda3bac26d1f0a0e8c3ba86ab1d7e45ee12086309d7f16ec1d18f8504da1dd435591e104de26443688807178d26464c888ec8eeb3e1413683a30eea09041e191f10c6309bc2dd8ebf0c6220923bac8b704da47c47c2897911120a6413683a304de16ec8f0917b0eea3afc902863103fe2084414882b1cce19b455e47759f0a25e4136823b0ee925e636889788eeb16ec1d191e128d61dd4471c8ed121249d4471520798024f6a900c1cf1ce118c6903920101aa333c3188caea40331e46ad80232402354a903ccdb01aa358a902c7330e5a1df43a885470a463aec3a98d52811f023c0ec52018a464802901c9e7117548066b18bcb1ab53afe7bc8f591d7e18c46af51fba4ea2d4ca3651f191a6479e86a8454a3c3396c7a88f450c263ae27c2c5d10fdb0ed445b46378fda18da3cdc79b1f0947667ac91dd1cbd2c8e2848b23226d22de45b91d784d20a2a8e6cc33209122de0dd85bb039a0f0c1368feb2435131e2639071116d471639c8ac8916f036491180b9116d07367c58cd71f1a3b047ae852328720ea42a381cd1cc5470604380b4a37b442476a51b98a164d1c10251b7a342280e1d18a02a34b3f147cf84251f75382e11b84fa986f0b3c99482d2917b0c2c45e4b3f801a0e7a501cf5d19ae3dd41d388f48377469413682690b7630dc705912909de1b84469921b0d560b540dd8b41238e0a641cf828b181a00fc59f8b0109ce280a61bc12f186d46d62b089c0986f46942e785d504da09a407591b511a606ec295839f0aa6005428a8c370ff146d6370912881af51cc06b51a5876246928d4c0d50ddd469e28590e2a34b09b471e91a4a17742ec10051a5874646867ae94171cc5465e7a294171cb5464e00a8f2ea3231ae47de518d83ee511a69ed4931a79462e5a889be9e331b5c8e64d739ae63c62468c8d10dc5462636c8806a30314ac618517b9cca47747b0517785163b028b2ce6323ba3d72205c40b03b1456652584faa053145c8b84d3da1aa0e6469e9028a28716dc8284feba76a3fac68c83a519ed3fae1d583a71fd542be06a8822a0a3033c131503b861a2082814c62b05f53e768f984fa9e970dcc0de91509e93179c56c862e9e5f004c0b88b749577003455d4f218a56411278fc5030a123e52754cb6925ad388e4ef82969c1700eca424d77857a3d226b9cf7d0556397a651cbf915d1318e5ba91ca97ff168c60348d191a239bc1598eaa97ab2f5472d4b7993be0a52569c9c3095d216e43688691402216a4e1d191034926b649f833712d11f563fd87d5065512f609d84bd2189026e04d874586be0c62286c0ed23ba1d142868b1093372ea41d28bbe8e8b03b48ee8747144a2b4a360cf9f1e5e3bf46b98dff00f61d12305cbff0c0e4cba177cf3f1c4a0aa4752425f91ce226c8ee89c2828b27145b8899a8137026c0a292b10636026c1638319028a01c413380e122ea1b041778243135a13d43158d4d0472456436992f90ca2097a177c07104ce146417785190c1526b68e784e525d91b0618d809b058e22ac18c814500e209bc2aa826720a2116c757933b08123fac713842720510bbe06082ee8c173abc30584f725d9026e0a2905122ea026c019804d0031026e18d82d106360c640a282ff05d20b9c04d446b936a2af44cb409ba63201c413380e122ea026c01a918128fe13c4905409b80e24c6413380e122ea026c1219305276e08e457484f52255026e03880df01ca076498c905122ea26b4360847b013605c4235846f21622de2360c07104de1b048768c628d8301c407080590c661b024d6c07108b626b436990ed235d26b6038826f135a318e2aa840918c526b603880df01ca07641378ca308d626b2651c07104de17d44d6c55508122a246d5498591fa23ac19b88e086130c241cf433b930a0cec4d64c9d8a3216642e685d31a5130f679082a91be1307e74884271b512ffe28c914b0c160bbe2c982ee978f) (ReplayFast.packedGroup 6 0x137434f805705f9105ea08914304e1104e542915c8037086439d801a84fb40d420b401b847a181400d841304fa297c23e898284fb3cd4140827c8827104c52f8f0e88270b1479a8283050a2b145b2401b80360c6a13ec27d0fca104a13ec7e51f81006e302823d00361f5c23e827d08251f5e4c18fc104fb0f343f2401b8c0a0864025823d00361f5c13e485ba91a3a1a20bcfe508423fda13ec2d105320c644b282d5082e09f4195c32d13fa0caa13ec80b0fca26347518b630e561ccc3a6877d1e2609f23ebc319047a2d4c00d82990c0a0864025824105aa216c3eb888b08ae245c289917126e6300417e81cf280e0cea48bc3a310161f944c68ea312562d8c39587330e9a1df4282837704f9222e22785550fca10244c6401b8632245c1688abb0532181411e82d5082e222c4b289250fca0c743ea801b133e141410289950e561d3493e8f31084a3cf24cfcead1d3e3a024cacf430dce40c24b2c3b50aa9105e07d843d082d245e302885b122e222a492d0411fe210948174917847a2d4c3f2488b943a3f2242dc2d1110a4aba302c2190da61a2432786050bea26bc5b2480ba64233d42108cfa8c0b086436986890b36442411e86050631202670582708c0b1d248d7827088fb11f42158daa88fb40b47f74367890e124c4b242198432216a19dc26304e10b0e302833b06820ccc4ca421988fa0d9c10c82c5115a10aca3d421988fa0d9c405823d05a208644048115022e090411e880b06ce11f44048f1d06321b7444582c309262442161c80b047a0d9c23e82c31011222e1af90b10c5a139402b911b0032487423980969013104c4eb888a84330d9c23e84131016086448b44139f8a10ac7cf421985a2045408b824120b6164c2cd847d06ce202c02582ff0632300417e880904324fb488485f7124a121c20989ad082d104e757841304ce27644cf81ef109524962cd85931802090482d82fd04324fb488485f710123c7411e892513f1086610c8217243a01ac13849f9a2ba105c27b89ad82ca01ac138821507860e7a492c59b0b26300402b8537003248749f6809708260f541c28feb1369245e11e91831bb64dda361c281063111f611e836713060f347e0880b05fe245c23e8a5f0d8627e4302c9ad128911f6120847d034a08f41b38fc105320b14302892493f33c4455e92d31e7d181617f90390bfe1812492c47d122e202c12081a5047a0b0e2c082c2922f202c18d8367130611f412081a50cbe08f41e68fc105fe0a641628605047a3c4479f831f11c918166c78f111d4a40e455e8f3f13ca0c7c3988765069111f611e836713060f347e0880b0fca202c18d85930b360d9c4c18fc11016012c23e82c51c5e4d9c1c5852b183a312223ec23d04820c6416a8d8f1e223a9481c8f3f08fa27921e6cb530bea0f322f8c959092a21e21e6c32d065617c493743678c0a0d9c40582411e3a416c0d285930b3608f418d831908aa116c08a8117058a300417e8e0f04e2085410b8019243a4fb404b84130799239e2d185c68c0b202c17f89051bb6516a1b3c80b047a09042c082ff06ce069430282c28eab402c80f84251fb11816476892515790d9e405900485870bfc48c891711de079c4fc876d0eaa0b0c4f088e5189a0cdc1b342c382120bfc13982c5119618141a082c2911f2a5c18c488b911e2d4ca15485b8636202e025823d048209ac1b88a9305320c3c5008f3505a2042440586890c96193c8b489831bda31b49d3480b85321a54405885b1116239a42dc4870926125448a878110b52806549830f06e209ac11e845508b63cd416881091402166c61186889403202c46b8a0112113d064b0889321ed3cee2108fd49e6b0b145aa8b6495271604135826515263a32787c07316c92a4e132837106de0d6c025823d04820c5c5498f0f0d122cc4325901b176e1e244bf4f0f8d2a3c3a549c31708aa116c316828b09ca24a452f8b6500e603e4964914f1525297e52f85f49e4706948a787889e1f180c68e8eab1fde40f4784c3a9282d297e5a988048d871b0c52f4ea39caa39aa746d13f119a232c40d88af133b168c4ce4e558856107c75141b786b206da724ce9d1c923a3413f8e549c9f221472784ac8097026c0259127076e380a77ed37918bd394e7cd8efb1e5a394c7e74ebf8e621d941a74e5384fe3f526bac0291a8d316e7298f3a8d871b0c75682a31e8525fe62d8d75054e25fa6bacf4105463aaa62dcfc51e460aac737404b8096026a53cc6a70d5e1acc314425f8ae229e2025c04b074644ea025ce0304be012c25ec30f0135012e04d8265051608f412f826504d6410c0258ac300b20bfc25e85191bb213946ba8c5a897b08f412f826504d6410c02584bd227e41ba25ec23d04ca09ac821804b158612f45b74e4f96a60a5225ec3f3070a2eda025c455097a431409d862d00962d4c8f24e0ba0ce450a701d13b0135097e04d825f227537b67f48fef1b5710847f04b5596aa4b5a5dbce2f03a1097e04d825f076e0c5c14c906e84bf09ac12f889b809a45ba12fc3b704d6410c18b826b04be08f446e8b5325ae0b4428c85e925c64cec1c593ec84bf08f4120825f0d830e141f9425f8532393c44d825f058e146434191dd25aa1b0477e856b1fa523762fa8fa10835202e41488dd123207944054b6f976e2dba6bacc671f3e505c7374bb7976e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6c025823d048204ec31984d1099e1c84302849f22621c4c1e48191044e076425f8b4b07be0f9c27281bb063a23d465e84090f1e1fc48034713910a18b41af8929048206746e0928120b20a545a584e48c0b155403990470c0a2f7c145843d0e2518164a888fd118621841a286048e4318b41af801b0c66133c268827f0aaa0b5404e804b047a090433d84a3093a1e4c03990470e420a2c47a8bdf0e271de4100872b20ea1c4a390c35f079a297c2729191288a040c7974713a88635c45648db88c67116c13fc27f0bef0994238c09d063509fe13f863288cb406c1e690b088b320bc10488348793003c5b3427f876a012c11e801b013a0a2c18d826b06de0e8c12082ff04fe113c1e4845903a22dbc52f8db92886293460780450ef246a222cc8af103623240f28359017212dc09692650f521c4c3908f2902a2067442c43c985fe042403991ab0792180c483882512020794a2c43c9919a206c46488cf0d8a07942ff932684ff08f418d837104d60d7c2c084551d1a13943168385071624a49cd85b916de1e4c0dd8b530949027600d804b047a09fc135809d07920c3c2aa848505fe245c08491271fd623e441188fb11aa0ff494f43c984fe027422b843d04d623d42aa8409120e20941fd879485c32df417083c8813b012c04e8530880314a43c942e1a106282a0fed16908d23144209409d876a07f422782e1110a130c13f826507460dbc1ad840108ca0f9c1c48c150139100613f837106b644c418788850c5e24a42ce84c306de006c11e82410bce100424f816b22820b144f0440180361ebc13f836f06b612b423881c5013b09fc132828b061e0dc41b7801b009608f4120858108b20b1404e42e184fe0d6c1b882650096006c33d81fd23560b8456c93ed093a113c145830f06de08f4120858108021abc1f394210bee0b143b7440184fe0d6c1b8801b0cf62b649f681fd2356100462f45c58d8a171462542e195b2164c2dc889283fb09fc13283a306e20d6c00d8455088610f41c2838b125216e43c985e704fe09ac1b782990036012c11e824115a60b8416283f303f9236e34a83c29127164c2cd8ad90c524fb41d08abb1df91ce61af859b22091c960f8947101cd169e81e8d1d1fde365406a836484ff09fc2aa88930e72006c025823d04820c6446d85a7125644c4392492ba47e4c647f589848b4f12bc256841716a6169c8988abb07391c9618c835f0e4a065c0c88c3091b70d7c11e859b0b2619ec3408c0121da09c48a181ad11b60e6248bc2d116aa1fe2449c01b04fe1ce418c944905da224c4428b51169625b416d4893840e0c44876879304b209c2421c843074a0e9c67f4843a0020ea467e47959fb6403421290228edf0b4422c8b550f291ce613f804b0482210c3b790470aaa0a6418c845705aa10f4a218a4d1b7235c456487790e720812421c27f0036081c188831908b6115c09d862d09a2133c49484d5131a2d2a3cad4431ae20eac1d488428edf0b143adca9106311c961628af684ff09fc319c04b0a633c841e14501a0ce446c616427f8096006c48b853105a209fc14c824106320b54a248285050618cc8b69443149a36e434a87790a0247146b846338482012c01e8173047a113c3198271048a2ddc8a584fd1a62411c01e838d087a0064a218c0f149a35c46dc80750e4a016c4cf4531847a09040cb8191022e0c641af850d03b204ec1758e7108aa420c20b8b7c8a1b51c45ca827084ff245c00d86810cf6128c2c9859b08aa09fc18c8c2d1142517213fc59b0b261a0433d82c5032e064408a811706320d7c616813b09ca0764298918e83fb2fbc4498e891e5a3e6c7ea892b0ef2391a04ec299047a090444291310c5e0e841ef81fd04fe15c45e683e5013a03b4988850d282e0354507427f853209fa0fec3df047a09043ad892903fa2f341f2809c83fb07f4744475b982603b20fec92b03fa1cac847877917de224c4d744598532411c168827316aa510c6078a4d1b7235c402281fd0ef2148c37785b50e561cb406a90750ea2499c2a382e30d8a2ac43ad440180361a0433d83a30532012c11e8241058a282c55d896508aa130c24e8bad044e265456c83a107be26b413fc4011c8211647358e511cf209fc73e44598ede1e54725908f0eee1d4c22c47959d1610947474401925607f43bc872b0e66423c3ca941708022fb44d7ce4b1f323cac7238fd0935b2fbc744892b03fa1cac84788931c963f3a4cac0ed1826505c507874701aa14324b2c443087a0e2c2fb93ec922f006c48b804b06320d7c4b282d128920a141418f210482411c01e823d132a09c41228b77018e452c27e84af089e13444e48c15007e29346b88db9133f148c2da4995848202fc75384ae92cb0c6400d82c515762594138823d095e113c268835f22620e8488e9143209a0bac2b8898d979a07624b2c01b0096099c12084af089e134461c940705164a3a48bc01b0b36164c33d8681122e25941384983949641124b2c319185a300412c914b050a22843fa85f709ca282c0e38455175a38b496849178182222e616831890b7166c88486888be717cc93a47d782fa365a3bcc76f0a1e14147fb46059cee505c7d34219938e27641fa884a8037086439d801a88fb267c72a885a8037090400d81a50ef2090400d81a5043207d40d1905b03ea0c6c18c8117243a) (ReplayFast.packedGroup 6 0x12c14c823d11b609940e883a30b022414257877516a6125c4b04775920a1dd4435899d10ad012e0e890690095207e44d83c28097236c1b981bf047a3d2c132804b0d4e207c509c28b05f5012e46d8373037e08f47a586d506b6074402593ed186e18ac35c82fa80971a2424282cf0b02012c50947e385060a143f149ada27e1aac6e848db83a241a43b9487592f635dc72f480b845e1e223f1c59b27da452c10b823d16ed1c864228330854f3d347c782a71e351b8e15a82af056e37e226ccc471fb5134e4058cf8882f337c667842519a9074637181d10db61d0c00d89950a36167420b8317135a1ea220bc6db06b61d0c00d851b0b3a24a44429131061e52d431741d194020742146ce3d09c5074651186ab0dc61c8438981d10c72410c11e82710f52091444282951b96089c2bb84d283a3105c51186ab0e421c4c120828d03a2432443a428d8dc61c845118271048a08f420b86ab0e26236c28d85d90b3a4fc4269824723e606f40e48263051a1362269ce5b1bba3b947aa87e31e8d0a3628d93f1047a0d7c442913117ca095c269828d16f1105e51186e30e42221420b904305261ea220bca230dc61c8420b87a983a2231220bc271048208f4442913105260a4400a8dcb0442105c3d44a238e421c4c169428d851a393a3d4c3a30f511c868b38d3911b61b8e39091270dc61c845268713059e0b4c11e8a231a722d5497a4a4d8dc6288c4694a499f1e3d3415f8de68dc71c4c39086ab0dc6231243ac8751ac23d340be8de68e431c843a18a1d875e006a390c721143a288e389859b0b26300411e93d527da09c48a5821714d60bea50ec0730e2608f41d786ab143a074452f8796943b1aac22789ae8e431c84500ce3d13f30e8c27147218e421d0a11fc01b075e08fc4ca858113f222a24fec90b16363aba454ce8d112322a444893631b5927e613287128e430c5c11fc713003608fc1d79126847f265439087130daa216c27b8b31061e006c28d823f05a11c8600d851b07062654168867b090a1c4c18786d506b61604008823d133e221c834804b8b3e012a389c7130e42090411e801b0a3634e40d284a30b3a0c6c4178ebd14ba09c24ebc541156d1c8639089c9a392006a4d7c9af12a91c86390831a935f08244a1472180360ebc00d87210e2608f428d859d135e1c8400d85d9047a09c41228d390fca37cc7d58ef51f8a1f8c73749af96a647cc25681bd09b11c8638986d3047a006c28d835507060b4400887210c0a1a24065944904e2251e4a382628e431c4c369867b0036146c1aa872089571764a1684ab110a15bc8e88b6c8e27006c38991c890f703ac56c416182c2025a389c7130dba08f400d851b05fe4fc42ce8885132a21ec4d789c703a207ba4e3c9ad052121ee38986dd0036146c2ce899505a226b418c4287847e2d4c143841b10ce21ea4d7c56f06ba426471589ad86be0ba449447138e2609c24cfd27526f922a66f98bb51cdd1c4e18d8713047a26542c9801b075e181412283192892450c86183f31151265669c801a8e270c6c00d859304821c4a390c24101360c6445087208e271a0433d8d390a36519438984fb11420c622d9d0930b660e7a21dc61d025a2dec21d4815902a1672491c923149121ee4ca900b0852385243ac87b041221d24cace1b2022108c80f425d84ba086a220c011245d102e220843f081526361ae828e92db2a640ce43c598660f124b3c6d3235d25961409055065925668c9821e8f43139475846978d2e1e841d283a71a49254e19381ba929f37ec70b83a91921253606a875e928f070426e492b80a20342491c181030634ca48bc117026a18ca458cc3d05760a8c6ea4857916224149018856891f226424789b283fb2a140fe488392a6256c41988831285239e26790e691ab2ffc4a348cda2da104c16848938c662aea0f7c95b1066250c0f7895890bb02ac05980188b4f19dc33e86070b4d20d633e85798af21842418c33310b920be0e481c103391fc61ad835d048d1ea647f886317e220944848903120e235c05d85a103be1af457c47a199f60eac7fb479595da38023c9c0c9169d1de66369053136d1a5e8118fdf07523432302c6a1144515b64ef8886898b47f44b388e71245012e48284c5120d006e00d804b265d14c69618e4923ba15b2025c04b0c0a14c400d86830cee19f43bc835b04d6313c7f584d70bf210244db89b50d2e20fa3bcc01b0ef2181c18d4779803619f433b804b04821c8638993ec8c0b006c997801b0d061814390831b0e76116a3b7c26b06351c8633e86770d0614646ec860727da1ae422d84dd0e7606fc94783188c0b006c33e86770d06012c120871327da181c18d8605070a1cec22a47138a662b640d6933c8c0b0d6c13285788bef2a4418b45a78d724fb2238c60b04e111965b78e8c84ff01cc01e409d98b64f0a00dc01b013a0c5a00dc5f70c0a09fc02585551fd618142389127013a1814238827f0aaa0dc4135801b090a012c120846502e6169c4a8859b0b2619ec616859f0c061c4a232c27f08e209ac04e860500960904039846512a21e8468e8d9501aa4062232c01b04fe11c4135823d013a18142328371090a166c2c9867b185a167c5db8713929e45244188c651299169e2d390188c0b02743028265063518ce0cb819103b1181613f845704fe15541af82d5013a)) (q (ReplayFast.packedGroup 6 0xc641e1835f13fa34e462f88cd09f60e1c23890b3089511c618d831926321f94232cfc51f7610a46f9444b922232b4a0041ad81de06b41368a1c809709b402541ad81de06b413ec31b06320d7c64e8470835b0ebc07787130b2e164418c8c0106be06b42e682690ba60a2c13e844b058a0a1427d838b119a2d92225c319159e223a13ec0ef0e2617342cb85d30b220c642cc82ff185a27e413e437388ca1d4a13ec455094a0e2c32941ef84fa24920d6c31b01df03bc2e8804b0d2a2a7c33b867d0a5206b49a4898281df07bc28c80ef047a112c69c8383059a00442f58bd90b32164c33b85a706e609c4305914b04c60a5c0e4872286e73d2c1b99207052d112e0f7851901de0e8c22585d30b3209b42e68d2917b20d7c16688d3103e138c0a38bc6889707bc28c80ef047a4cbc34185930cfa169c303844b0e8609c48a5894688971464997860709f619f433b93ff08aa21ea0f7c0ef05a634e402582690eea0edc40f40ef889607bc28c868f01de42842f88373133209943a181bd0c22069c27b85e90bd6468c08e88bd10ce3e22347c5d30b3217340758c3a8be3112c0f780ef214219f426b827106c207bc85086770cfa260c07786ab08961464120868f034a17c430885eb18ce3c522f8c0ef0d5617c47c4468fa336207a225c1ef08960d6c132826d0e86428428c93bd1069112e0f7844b0d560e8c0f788c50d1e1464120823d01de18440d285eb228a1ad478a468f8a32090411e89ff00e64ae4308860f1332416c27c85990d56315c40484e3099332b43b9444b8b32183a161c2690ee907be0f7859904da0b0c355878f1f1d0b0e0f7826904da1aac3ca82b10586113c2cc844a858707bc2c885970ba60904134826d0b9a1aac3ca82b10b32160422a93d7092e250c0f3836d0ee21eec16181a50d1e132443e8f4e858712145ed84c905851e5669c8ac30eeb0a2c0d446e39bea368c6e28c8b1a5a14144a6420384061414981436786ce25a424689628dbb00eca25468f80e60ac42f842c3906e07944b48945127e0b0c534463ba4e60ac21e2ca1507890a6e14d89e68c5f09bc889461582ca2b9a12ec04f04b917ce1ad89dc8b6f02c48a6458d860e18ea2b9c515178115be1fd8b3282630d5c098450d85462a721c0c519070113167f390d489571acc5c844a98562185415044a380f6009c595447384ca0a2a22cc9231afd10760d0815f02ca1072225c459119e232446085ff172d10e614591e685c303e417043519c9a3d92170c6150be60a3a15cc3411ea9097e0a383f28357112c0ec40c7a8be0c52047c25f011e089a025c241018e265402581ef034a1c4c23f81f306b60c3c168879525ae221425186d504ca3bf49de90692241031e12080c70356012c0f782cf05a607d45768743047a143413883610572166c21c86d30946181444342b985a6045c8988885186e49d448786a90b1a2dda0d5c2410096031c0f782d3059e045c0fa8aed0e8608f4286827105720b842b890590b6e06aa15cd20102c247b400c41d189ee189c8d140c78096031c4cc82b903de34e408b8299074608f490a82cf03a21f8c46992d710120fcc45b41d183a2031a16dcd571ef9031e15c81ef009634e408b8885018e2e8c132869f0d3a08f412092750d2a30dc16d920114250b6e0f9835b0ae2416457183c308aa0a2c3e340c7910a0ae40f7804b1a72045408b83a3047a0904063827106a20b6c96a4351a0b63c740b0801906a247b461b4351859e0a6414083cd10120fcc7a042db89e2416c4428b1d059e1b748988d39022a045c82c82db186e0d4493182fb04b20854239928507a20fcc71e84839eee3dcc20f8f5886a32df48a085b720a20bcc2f342db850249d45a991fb0d52089c16d9050818f08f444281ef163a0ae40258d39022a045c0c884a516a630dc1a8851304e2031c498863321e20f0a1a8c88522624b5440a86530c5a120a15cc2d303df012c0f782b90036146c2ce85730ade49d43898995110a0d4436d89c70f510d4602581ef05721c4c0f989950482270a191c20706221a3a15cc2b911890b6e00982208573012c0f7888505720a843c481630c2a44c411e927523e61a9c3548845147a146c16d832303ea06ac0e7922886470a1c1f993bd103d0b6e0f7888505720a843c4804b047a49d434e8350857f39a4a0b8f6485730ac40f78885009608f4120882f10260ae413286ab057e07d41919281083626bc22782db23d6113215fc2b904ca0ac44d642b98096090441782b103de22142c084a903ea1d0c1918ee11b824a04113841b0d561e5c28d93f12126220c4ae8943066e24f2159c4c5123e23544a242b1857e1b8c15882b91b450ac615982b11b650afe5ea8e571cd20afc6d044a9809607bc120827103e6270a0f7c04b0b3607bc00d89950706003438986d506b609040d2867b094607cc9408813047a4854132859b0b26160418b8c01185a511417e9161277a22a20f7c04b2356012c4cc86ab095226640f744a9a0d20a1a24bc69f14f1119601484a8850f21d44bd82b3056e39b20e8c04b133209c2025c1d120d2012a11fcb6f1189012e02588db04ca074411f858108c908fe039804b91b60d6c0e8804b003608fc18783710a3644c4442859d125218bc36081d1009608fc44288db061e006c28d899505a208f425582868097074483482d31a72) (q (ReplayFast.packedGroup 6 0x35f2046c3290482023413185db8a2a176a19dc23b0675082e34f820a84c743ec194808d0cae43f404688ab09da0ca43468193033202c49a5888b033643ec9ee80ab016604bc8d5826304ca223c1c283b5082a1fe2447c199032602ac05980b10a56071461a83a084c70e8c9a58271209a0fcc5b7888f16ee098c48983b50a56041488e491391a60c648ec48ab811a1552447c25717c5222e11d832889530c6c9808318865304bc04691ab111613bc27985130a2a1a34242855507460ca40cb81911156034c135893d04ce223c7de9407034638f4658831b095243544d748ab9116144c12188ab04ca023427885150b6e4f7434690fb06f212148d5891291570ca444585130a2a023427882430b6e4f7487d83790aaa0e8c09791ab04e221cc11c83c905320ed484989aa8b6f094c4554329811a15541d1888b0a26145487d824306f24f74278812f235620bc19485b70782424c1f98b6f20dd16de44584f10a260ca404685550a2a1a3424290fb04860de49ee84f3025e46ac01e85b7105e06740f98913a12638f41a9c3f306a516de8d5815f243a106c1c483f3076a4482194d12d0b6e0ca2455d06510e609c2447c35f062203b497e831915b634dc50c488b811a176a38cc1cb123519ce02585548b4b19fc33c8a8122b113260598382811b46ac137826d011a13222b9c2692395023609791ab0da209b42cc90ff011a51a476a857304d20ee41c491cb0b56152c2a483a30b76197c0d48dd90e8a2a0427d83190ab2139444784150e3219cc6ff8fed0b4a39fa339c023164619ca38ccd1b19ee32a49e58b228ae71b442cc808d28d21a2c76a854b0a9209b41aa81970322173c13483b90ae60d7c76881a905960c4a2b9cf871f7a22aa067c35f13e23b440d4408da5ba033c13780710119033e13780cf04d216642969155239604dc00991b30d1a3dfc6308d7324190236067826d0da206a49a69491011a14548bc85730cf2222a046c0cf0b321b4487f81a929224d3413791ab04d20234136868d1efe3184356871922ae004c9054719816602ac0c981991a9e244c00a841b08b61fe2067c5ab011a166436890ff019e20bc121837921251696015898c819f02342d292dd013205740cc8193016609b48d580cf03b22d348c040cf84de294496e80cf0f26318c0d4918108b6041418c45a58b321b44346868b0a2a14ac884408d8b321b4487f826f0b4a02348cd8795242250bc3e5871913ba271c0598195031e29444c349dd8b4a02342b945a58b321b4487f826d23561a347bf8c6127ba066c0cb819125361ab43268243138e0894134912f18c606a417f85a4938f090c1bc9065212502360cd92dd0b321b4487f86790a2a090c1bc85cf04d2271c849808d1755271e89789878a2a154c8be82a511570b2c0d445738da21664345868d0a2a51a48be912f04da271c0d488ab130e15ca4e3d07b253206922d6c26d063516a613691ab138e1adc2d6942f0b5616a44ee8243044a1aac2d249dd84de06640c98fbd15ba06a24e3c26d2356270c4ee86d113ea51a42a48ed51f0e48b41af89c693eb09bc8be89e780e206a24eec54b0d564f324e3c6d118ee13ec7c38553228e17ac07683a3170e2b6c14d91dc93871b442eb49af8d56115437049ad9466524c0d4499580c220924c6c50b2175260e1bd837d09de2cfa21dc6c5087525ee95591690c961a124b4c027166a42fa4b0c9611545258e9628961a41e2cda4aec1170079251e3418e1e8f5717041d288be8f4f0fec0da47a584de01c2384c0b90adf168c2b741b583ca0184364830d036a1c220d8c61d0c8e103494587a50f4e1eac3e181b121f125160f489f5029124fe5c583c2927b0ee43f14931a3ba356c7b186231ead249613588d2805b42d4016492384d6026a3e2d40d0f89247e0768a5915b650d459d4911a0c23e2246dcb6916a923560269260919b012c4e442ed85da0872464cb750a69230622d8d188f430a2c3d048bda38638e2159c26f056607a40f38944916f168c9c441a383e2068c08a8117017d22a661f82fc91372dfc43e48879cd63b143758ce0910707c451c487d94da0e7243dc51b003514be29791068f9b17043e648758a460842435c4ed245502fe05f86328653099c19448678a1646ec90b48578ca2211636986868e9f139494783a088f3024c23c874e8653341c121409181221d3c2bd8328906f01f4a4f483597ee3fe240ac3bb1bad015e02b80189013147483d47e384de15523e3c40509fe141c7fb447988f20f6a3d4ce651ac63e543588f6e854b13bc152425984b230a23cac6a524951c8e9538fea8e271c4c66483a519891c4e1d583a71e650a7e5d0829e8d2309bc892890c88eb040c049847517051a3e28786ee8a1b158428645ed8bda06ea318d0cf05d205ba305c533074106de0f281b6898f07b426345f19b0638640be8fb6894b26345d844718e760c6a042c08501a1112e2919036820f487408342ef9c263f5c213900884fb42c434841ad863206a208ec35f0fe2451c5c340ef8c1a18c2025c0ef035a09f413683710036012c8cd851b04ca0d6c1208383265e00343418677034a2fcc08e860715b24fb208ed32f0d0637642c08611034e13dc2f4821f05de219c08e81c722fd0bbe1778e8c8097012c13ec0ef04fa03bc38982690b2e17440d685910ba617342cc809b0636) (ReplayFast.packedGroup 6 0x197c0b982b30b161f443ec908f0efa3c4c1a9823318f2357c3d5909507be0edc68089c312190d4e12f8193042a01ac0468f1f0cbe0d4c194cc030afa02540d282a720d60f6a159c215011a01ac78f825f0326039c32f85590abe0acc1a98c03034a0f2419482a720d50d4e6ae8f67074a170444e875286530f6c7b642b38abe156412f8193042a039c24281a507920a9c83583db083e3da2153c5e9255d097e0c9821501ce01ac05f8f8d1eba142415382b31ac2097c0d2921912210ace05f82151eba01ac7c68509011a3e2c11d8e631dda00bc2b087ab1ee90a9e37082a7017e3d747c685090dc2358412f921120b6190422642a7816602ac30881a70bd2345a0c9c08d00d61a3410a80bf03263e343e38f8f017e3d7412f8d61033643a212fc65f02e608cc7b58c0312c23bb2119c07d213e483c8fc4193842a01ac8d5845508b60e1407381930da21a34242899919624e6c143419380d61a34242821501ce26648d586870ca2192c0c9823304ce32c421c82a6846746ac03581930d0e192c328821501ce08cc12f82a708b611548648789070a0fcc94e42a7854e1e24524425f80d602347714233a35601ac0738999042a1a342428cb083ff0f24770419380d60854073899923561a1c328868d090a18ec65840f18c9a476a073c0e7059a03c425080e7011a01ac4cc80bf235650c416986070cfe19e4159845503fe0d4c12f80990e0a08cc0c9425f81ce097c16980f10cfe19e48d5806b05662664194845b07460a6405f8243180624c48ec4193816202cc0c9819915c606a41384233a80618a411982430afe450c88b4353a62630ac7688015243e0a5a0ffc45506be07fa194c45511a64bf40ff42b381e2039c05f84a10bea266471e871684bf03c425085f501ce02fc10a819684632d344094215933238f20ffd0d50c5a0a2ca0185e6832f368472e84271cc103c6035942f011a270c07381a5015602cc03591732422023414c8999017e46ac078801520864a144698d9923b2097c8b240f181ce0694035868d0c0e2f848b9942f13320b3405980ab003208ec19d8271242a085414b40e780d6045c08a80e70f2a03c40558195031e071400c40f180d6039c34682c92422416c17c824324da18243038115022e023414c899911a603c4069826f04ce4c143d48e0f081103c605f806b048626648d580f104e208c4119801909f60e5c1c7839524320fac24140f180d650bc04689c281cf065c0c8819b022a045c046806b133202fc8d5817312f203c40ff80e701d645d43fb40e7817e26640ff83a30532039a0ffc08d017e01ac4cc91ab08b605cc08b81150336065c4bc83b701e32e24078845b08aa0e8c1c6838500320fcc03a8e3d1eb2357c78f837281e30f0c7f5877924363dd2073ce3d22c901ae073806b0b3202fc00d89990b2646ac8ba80710482037c0f88615044e03c4486804d1342424c0378e850b66030401984850ad243548a382b1196103c6073806b00e2099c92381fe81cf46ac2cc806b01ce02343bc845b08124052073d1ab00d607c4058869104ce07fc72c806b03e202c48d5869104ce03c478e80e681e301ac2cc80bf003626642c98581235615a407841ff80d6166405f801b1332164c2c091ab22e615a488c80f188b61aac159406b809602c4035888303e2019c03280f080d7012c05881f101a6166405f801b1332164c035803300ca08f406f8e85243a48542b4868103fe030416787390ada234c48f41ff92da1aac48f406b809602c403586831c1d01ae02580b100d61a04707406b809602c40f88e59009602c40f88599235644949cd859b0b26166405f801b04ce26642c091ab047a4854035867b03fe0a8431d878926f230b2035c23d242a166405f801b0c0a01ac62a88c4817f02fc69c8328856723441594329817e472402580b128ca220a0ffc6ab056502fe05f81ff0a3a1322131c23b242907fe05f853d017e07fc38c81a50cfe090c28e8383001e0d4c417867518060ca48728011112e00d40068679102602348d5865f15b20e8444184fb089a15642b186c104c50d4e2f58a8124da09549db43298a3a424c8268bf9276e17ac93641ffa33602fe346832906aa13c401d81ff04864f7404689c306a6073c0ea906524da03e405f85b686a74f7434681ff0486300c849808d13860ca40c88197021212148d5835306b609ac4cc81d907e60bfc092919912090d4e9ee868d03fe090c6019093011a270c194835509e600ec0c8819706a614ec87980e68a774d2c13880f703b2487c118811f20da30da1a9c197090a46ac17f809b01ce0d4a194c68d03fe090c601820b27ba02348d5882f0a760ca4158909313862dbc1f9809b11051fe618d89ae86534f7410581ff048614ec417868d180602348d5909313860ca41f991531106026c169453b8daa07cc132809103390ca60ff90fb0416090c40993dd105e1a346019093011a28cc1d793f5146e44842fa82d122fd07fe8ef83af041602346de90fb099213c487e84fd0d1a46748ef819b016212148d5865f02e622440ff8b4d089a0e1487985f507e6341479b901520323a4c80b8ffd004217742af898d0a7627320ffc41522420ecc0ff8e271b5a38a47048c950b82157c4e041ff912244fc16982ff03fe3aac2148e9c83ff07fc55e8b7113a107fe0ff8ebf08c9098e749901710ce)))) (q (q (ReplayFast.packedGroup 6 0xd4611d8dcc8423148c022802115f61cac83a82110e5a1d4439986f30a0a0ea403186df0d8a281a180c5c11aa238d2147c5130b9615342009130840703548e140498a46080a023d3e11506011c0248bdc835b081c1888a15009e014c5ee41618596116c039811da356183a078c0f106a23e4a078c0f11f0210947af40f19c9a10847ad40eb8b6203c2067c0eb01da047406781ad033605820d6c0cf01d60264382835f06b601cc18c82ce82c30c44356835d0d4a0d6c9a580d301c202c412086850fca2ea45e18d0f143503ae50880ea823b0a3c09786a50d5a0a3c12080cf0d0e06b42dd835d06be0d6c04c80ed0e0a1d1c41a92db0c760b3c4469147023a1cbc5cd819b188a43640b0428f8d4a09046ce428598de19a463441ad8622081c1af835b02462c840d64161a1d626c48718c11260e2d6a067c161019e0c4410386b703aa1a941ad833b0482175a0b0d2fd019e27c40698b99233603b4070816107522862067c0eb0d5a1a941b0835b0132048c59089f1019e03b43a3855510d614441d1829904e20c441af835b01a61bac4698a1883c7019402541ab9f5235a44b48e6c832f1afc366834882c30c4456d8a19266a2ada072c1ab0bcd019e135831b0e720c62032c92321e6019414280e1127a034c1d180671ac639947b0907d0efe1bfc049823d1ddd037e15191dc8127009c987406781260a1407080e501be019c1d181971ab235046ad816123b9065e032828501a60e8c0cb8e5d0052140c1bb877f0dfe08f49878e3e832f034ca0d8065050a05a411e8ee682d30e8ca0b416194b20a641548ac71a5501968798a2f050a038449e83a300ca358c6af8d651aa6356c2e0828e826b46547324065850a024c517806500ce0e8c0b480e501be24f409a816100ea006403e81e310a603dc00081971e3e4c2a0f1d307171905a6517809300ce0e8c49e806501be0394142816100ea006478b80ed01ee377c72e82a9076e45920b0c0d307d23d8c7b08ebb089213fc2918161013e4c3437c4161804e397209ac0d3026a0fa47ac8f631e2e3b9c7b081d70fa242249608f44826b2c3c13780d3000201d403e807900ee01ec59d8eeb1dde2ce41808ee71de2140c1b285c10f56198c20185590aba156c0f183df07ba00640ec925f0d8e049409a897d1019024e517828501c2039406f806500ce24f406983a321e6024c0b085b302d201d400c89df14b201ec59d416982d211241f48d631abe17046b244499eb23d8c2e08f6087d33c7c92a4169911205a46b18d531ab60a3e3098d4082d349542d44161927a038414283b721e6024c7ba8d611f163e347b58f5d0a06157c01487aa812743cc1db8a2f050a038407280df00ca019c069809304ce09ac11e891f13be00644af8161012e071c0b4859d070a2ba41f486af0d421aa42248e23051e17ac2b890ed0d1115c625785708b3b167486a860b05f5167671192d709ee17bc22683a08ae31f944b98f4e8127039406f80d301c20a14879806700ca16cc48f89df0032024c2b8826f074609ac2db859d01ce454435a91968b6f0a141db86e08b674c1c04a915e8b533d8472e941b1dcd162e5cf91508adb043c0888858850b09ac71e41d1850a07422b4c005007e43d229dc3ab215d0bb6353869f0d720bb2252c69f05d21292264c26700950d064dc899706824772250c2bb1f610c061808e428873034c8e9803f0ddd0c061808a2f1d6d0c06180893d1e0a43cc77c93f91e010c0665d80451e020c0478284a1087214ec2648f068a77034c34744c98042011406980630dda41d413791010a42084416a831705324ee221cc021008a034c1038f0106023c1425080630dda41d41378ee908723c1c28a854f0a42084416a8924894309bc1d183a71df2145ca3b430180420114069850507561bac03182990dda41d456482d506020c5c77444838aaa45f40d4443981a63ba415b850f1d6e1bac24184391e09120e77480d31d6e3c0c15b81431b8e2c8477c8a4f1e0110e61d58f0085c70eac28281430a464934395872d20ea1d44933854705c6187c2e1875687d7146c49b439581aa34ea1c7c333282d0d4e49e83b923ed0cce0198329874647da159c93d1765098e02593e884bf012c03842338dfa1cfa10ac6e5000a1892091c93d0245064e06a87cc81cf085403580bf03263d8c073825f04661cd45298e6684671dfc83e8e6681cf02fc035821503263d8c6b28029011a3e5407381730466098c3bf86ff0e6a2a8c8fc8ef100fa3dc47338c0316c606945618cdc84c70854046806b017e064c7b18f1f1f2a0ddc1d28f7a84673d8c7ca80d306ca3dea0c9c2150326098c05f8d5b011a3d8427f865f05661cbc86c82330b110ace05f90bf1cb9098e0468215017e064c7b08f4501ce266403582b30466256c4d1833304c6263a119c5c11eb1064e10a80e7133201ac32f8193016208cc12f82b304e208ec90f83290b82397c01790d70ac23baa194c58912b6268c4c787d906661df483e8e5a856702fc2d4425f816602c410a80bf011a0e8c8fb8d988467064c05980b1042a02340358f1f01ce02fc8d58f51046637a412f83a30b521de47bc425f8d9e1dfc39a91631cc908ce0cd92a51f22107c7c14193842a02340358f1f04be064c32f81730566358c01482331ede258c1948eee856701ac1218215011a01ac78f825f2356) (ReplayFast.packedGroup 6 0x46e076810b04224cd409e836106ba0264121930502361b1a142c17d12d1046e1ae8d9b023631a45868bc317020b7406f411b86b6026c1ae8d9b02362e1c56f8b61053a266c8ee411b86b6026c1ae8d9b06220a6c08d828526862c246048b99237e25a416b865f02e60cf4440411b80662b5c5b591dd0d6225a41d180d302e6110408d428580520a14575855f0f562bc2142c0df07460e945fa86b112d2034c0b98abb24c104f6365813c8423042c076831104221c143a3815d005e033c52d8a7314ae29dc53d8243057a148c2ee8225139a2982108c10b01da0d741b08a2b260a0cdc1088c69161a31cc51f8bc3075240fa108c0ed00521014142821117d6505a108c31105760af4637821114850a16076888d23ba1ccc3978beb0dfa43641428c0907522882142c31100fa157c84f871122660a14108883c880b2c245758adf1622283c1d4855f03a50cde0768a2b02160d6c19b809b06ba042c1af863b080a4d0c5848c6f177e19a48df440581321a943568687080a1afc5c3863517891016076802906c20d7498283110a460d7c31d8033080a126456f8bc5174a17f44e646bf86ba070c0e5835b033a0b4c123440586be0d7431d810b01da0d84982840506b612643348b11173a30448a3896902e6512a24cc0ed06c20d7498280290932477486b855f15d51266076835b074a38f45c7433798d22c346398bc3207e0b761d28c248217042c98f41d5a5fa2b6a085c6cf06220d741af835b021604f453d8a5b0e0a295c15592db14b20b3c16b8871126a24cc19b808d1275042e1af835b06320b7408580ed0a220c4410381d5143606a450c89d50e661df428a80ed0ea60e8ca3b41d58d9e0d7435b81d506c21bb42e88243260a424c89742dd8d9e03b41ae835f06c24b6c31d82dd127a1bb42e8824323ba0e8c85e844121a60b3c46242dda5b6042c29c80ed0622081c0d4835f06ba18ec44687330dfa1cac3a68a1b1432290c188836106b640fc2128a2d25b20b3c50b82d7123a2e1449a89390f5a000a090c35b0135042e96d80ed06220e540858c250622081c02c81a90d9e1b94339410b8622081c02c81a901da0e54a0b83a309321be435f86a50d5a160418894170746485c37c86870e66011401782dd0dfa003c03a801723f2002c0b9810b0fe2048454a46f98a2a51da35fc2cf25b2304a16ec35d06c20b7411c44998b021b3c12141df83be438c71892bf15462cdc24c86bf13da1c6c94b46ed86c20d6c49e827082330a6408c46eb874614a2372c93d22151b3e04c86cb819e0572363c35b0e321ad2359c43d26751a8604d836f15c51a661ab861f1af10ffe21e83fe8d2309ac4cb468f88ce0de2320d3dd138518be1ba87131e720dd41d48713198d0ffe4e5801707fd189616a83188c2b157c03e9133241e1c420bfc615030205fc6b646158fae3f1a302c26d0eb517be6b7817d1f35172e0f0896a8b8722b4605842d207101a603280688b6f09bc00d4449929e3bfc4a783ab089116ce1d185548b5342243a685a88b630e9c88f45a98bba177a210c90d235650a2175c2eb185d007e2108da9003e32922cec4fb221224a43454477a04e0e0c007801108ed1436285850c8ae31a645fe418d8a1606322b2c50921d5153635988c889431b4c25044a58d5e1292027c04f10c900b61ba802c8a5324f403844e38b2e21ea265c509117d12c642d868c81af14ac06b44639a82505c6ad41b388c606cc94544a18c9e4f9a248c03b20e5019e2cc80f10036166c1aa82ff11ea012c035826b10c61284025806b10c603fc48280670fc103c647a804b00d609ac03280f11c7a124443183c3094323b458a84e3120912461d7804b00ca08f4120806b04d61242078c8f5009608f4120806b04d6019407883bb09232a848a886b51c7a3d32078c53911ea012c133806b04d616642c080f10d5601cc43582b110f2256c4a1892103c21fa2078c59b11ea012c317823d048209ac06985990a9e13b471e91710a5203c433b867d123e179a078c8f5009608f458e82cf21da236c078448984da09ac41f8581136e27243a18779092209042428743136a128444c89990f0226e424489b289431d0c24a89b489231d0c4da86cb03da132c3dc87dd254209944964449992e0e946464421804200ac64844039c26128474943e98b8227021a8c3511d2e140c73d43518a0a14447ed42158dae15920e6c3a90a060852036ce1b1b6601b470283e9282d01b60e683b1039a01b42aa41cd86a2073491d8c9a880312c4913838287bb0fcc258911686a307341d98c9a831b01f490b818d0abe25a42488866839b0d4471a81cd047a37320e6ce331b662d8c39986fd039a34fc70d80d501250d4671981cd1a7e36cc5b1872d0ea2386c180c3ab06c907360e68e330602386a0e6c241047638d46e691b51b6501b61ee8e3500da326c13785bb06a234fc00e8db317760804399872f0dfa436470d8a4701aa05cc2c4865f04da07346fc435186a20f7471a856100da326c2dd89c11b650f761ee82411a7d0f760368c9b04de012c2e88e330a76386a036c04d04de01b469f803123ee0ecc2008e0480db36cc1598e3300da0e8c1ee8e1a80db09bc200806d1c09100670d83e9282e36ca1f4c3a7074a326c1598e3287bb141485f872d0ea20d9471a87330efa1d4ca328e0486cb14142e087c90e05)) (q (ReplayFast.packedGroup 6 0x5cc24843ff968e1e2c39a850714cd0b5e202841322d210fc2348324810709045328aaf05ae2bfc293804b23922bcc4f2872b047a2c948478425157e2bf4582808307fe2c1a293c04b15fe4724589842b16490b5e57f8241047a034c5328af30a1e1d7c55f427b85ae0a7413d43c7a9224d341e385152456149c2d246ed809608dc12146e5999e505c64f419d847642ac0ce445f8d52117c84944db8a1646ec10042eb8a5a314c27281bf08ae136a00dc01b05d5167600d859c8d43006c35046e38036429a072c01b01c91b3e00d8dfc808f006c023428f80360a3a2d2c01b0b49068e00d81a28d97006c6c34579803615e212cc01b04b117b600d85ec8817006c20546c78036470235fc01b12b1104e00d84128d6f006c44946b18036239a0fec01b03f918ce00d86328377006c0dd46ad80362f72352c01b18b91a8e00d91908c77006c7a4463980362de2314c01b2301184e00d90568bfb006c4ef4575803615d22f3c01b0c51179600d8d288bbb006c62f45b780363aca2b8c01b1861154600d8c268a67006c6024501803630aa269c01b17a512fe00d8b748947006c25f41c58036071224cc01b15b911b600d8ad88897006c568444180362b1a043c01b010d101600d8a8487ab006c5404395803629ba1b0c01b18850d7e00d8a4a86bb006c51a435b8036276a19ec01b10a50cde00d87f681ef006c07b43258036179a0ecc01b03b10c4602582428613006c60c4301982e14020f7c1ef16ca498434b84d307560ea479d875483ff006c368864f1495073600d818f1e4a06540e241aba69a0f1a0b5c42d0399033600d87ed0471025e0f291e2811f006c2cc826f009609042e685d30356023c0d2882f012e317c8ea80cd05ba29fc2368ad8819b07d4299816a812f089c134826f0096165c136828b06f60c6c0d4408f844e06ac2e98269048208f42cc826f0096165c2c8826d011e006c83d80cd05ba420c92481f521660f540c8863308ae025c48b813b063630bc0d440cd803629fc14581a906360c64162895d1802278462984e5289a01541e88308811f09bc025859720f6089c0d58269048216441368f1d011e0b7418080cd01923c9422d81ff06361aac71685e4811f006c0e081cf0482420c047826f0096165c83d822704d209b40ff895d022a1e4c19b8319135907fe0e0826d04de07fc98a831b01a226840d4422784de097a0d5c31103ea09bc025859706f6090484185d10b3209b40b9832503fe089c1a8899103550cde1378071135a0b143d0432584820b8c137804b047a23d414c826f00e217440b9832486230b8c137804b0ba20c42192ccbd17be128c996431180e2116c7f588f48603006c2e985cd128d0b8e137804b0b2e0dea16ec76b12190a6e31c93fa845f006c16280f9094a095414d82e705ba08bc17184ed0cae1e2419383250bce07641f387e685c7006c2e7895314690b76162876f0baa0dc4276880b04e10a6e162829b06e20c4a12ac36f063508be00d822f04aa06ea14dd0630ae2173c27642858c0e182427d42758d0a193c4bd4273803610f45604211857600ac3b141df854643ba09ecfaf083e3e6a090c1211bea070c6f783b1024237d40e192dd1bdd04866f88da3027a322c5b1813d012637dc6458da307561704285872f0e5a43643a890e30dbe04820eac30123fe485a09ec13d038737c40e18df5074a505c6d141cb8b82184a0e1c1cb1916070c5d941cb8396368a0e6c42b00d9072ea0b83a71be1070e0e18c8b04ce024c6fb81b91bde034c1458db71a1e37c20e1cda3037237bc49e8df127f237d20dcc26f03722b2c6fa41b99be2024c6fb85c102bb09bc48341219b6e28dc6e2409381260484120823d0dc637c2090c121027b43cc6f741219be2024c6fa8da30a0a0904696823d1b8a01ec1d2925501a6097a049cdf1012609046964093812637bc2e88513047a37146d1807b0a22227ca198c8a81270ec46f885d1077e322c28d85511b6e01144208d2d0242368c01080d500c61bc437d8093047a3712090c3a3174d042e2db804a819f1a0c997401b8d4a1adc00d80cf021604848e491df267d0486067923b0035046e0dc907a8217006c96e80cf86b61d140ea801b07624b6c08d810b0242057409e8299019e006c188835d0386072c1ad82d3059a17e413a87e504e62a545df8a1b05c62ea208dc1211b3e046a09ec121021604f40aec01b0d5a1a94643413d821604846cf835f06b64aa49a59147016215dc5c341218216354400d410b80361adc35283b107664cfc00d83b30215046e032934a8217442c02540ed8a2200a41008733282e1cbc86c86fd0e5642243af81df1545006e085801b02363084085801b023603b47848af0823703b41d3811b027a1d1c0ae80cf14f640fc52d411b81da0c441ca80d5039a2c2200dc11b021603b418892fd0482084400d85bb024228ec502844b144d0486076810b02364bf4090821184822b6c5cc8a59005e2bec399877d171e081e2818b2c8237042c108811b040e28ec0768311027a2c241ca8c20840f046c10880ed0622081c1ae836106b604f404c8243260a4b6c0d482dd050a09c46cd80d3039a283c50d8a2105361ac2142c503050a0ea478994170efe2b7c53e8aeb0dfe01f43884285941e286c504828514410b761888a3f0d462e6a08dc10b01da046c56f899b282d) (q (ReplayFast.packedGroup 6 0xb14938439d81c212621bec1b511d9040e0819360852f0b4c16885fd05ce0a5a111c3af23be4b7c1d7839d06fa1e1c1118a33239240cca548d131b16504429d900e873b0ebc21e898286fb0ebc1bd84ef06fa00341cf843d04460e7429e9011075e0e74111837b09de0df4006839f087a3ebc1d7839d044651bc1bd84ef06fa00341cf843d1c220ebc1ce91df04460dec277837d001a0e7c21e8443001e28cc6bd86151ff60f8c217900b0d62116a1dec1f116b10e761d7853d23be0dec1be822328de4b7c3c384ef09fa00341cf843d073a0ef46a48ca71d4203542e089b704de20fa1dec3bd091232041b2d21723fe0d92244c5c103aa363469a8baf05821cb43a8854709ce30321decd89046634421cec3af04464b7c3c3837d001a0dec277839f087a0ef427e946f23be14f42448d891c42344406a839d150d12261d585c11a2a324c55c86550cd2339a1decca707563a8214fd3830241024e049804a83bf1b4c34184d68127077c1378065047a4a3407f86db0786146ca168d3909ea090455088830e421f940498207821e218a0efc1df251a012a0efc5d10da61a520ebcfb70cce3eca0bbc65b21c503c6285896880871d2c14f40419bc601046ef80f10a2e010c69583b1215903c60218d2b0082377c6a880411bbe010c695803906fa01046ef80f10a3a36846f48deb0b82010c69583bd191208ec0108dc30562203a078c0431a5601048258dde8087010c644804121e6377a021c0411bbe010c6f492df1bcd010e0218deb03aa3682021cda10a0a253411e8dc2808301046f580f1191208f41208dc303ae34aa020c509008232241d3911f0efe1cd40ef8da08083010c02085c10dd637a2021cda1008217046f485bb23ba0ac428a94328083010c6e18041047634aa021cda1005e14440208d2b048237ac2b0880f09961eac15880431bd101060bb8c890082370c0ebcda100f6144444f404182ee322406a83a7008237a46d08d3720fa36d43bf8ddd0a5a1bfc06f903f0ace373c0368bd71bc105de02082b31bd1030e14c85150cbe31f2021c3a31f0901060148375074a081c3bd90d9008203c46f581d70912370c6ee90e1099642e42c4806d0ab2378432f809504a24a8c8e7823913de1fca020ca8f19120e9428180d50cc6081c3bf86f5293a00140208043128a07a40618177080912266ef8db5039636821a0c66d09b5072e1d281ca81e3078c6f194631bbe097c6f483a528c6377c24480f11b420d046ee425f927a097a1dec3bd1bcd149e28581de87d315ac1f4423381aa142c85f86ef0e6600141194507a03a19a480f44c1825a4c2225cc06b242112de33c867f064912d6364814a8967012c1bd441383da264a088c10f022221da1cecfbf02fa362219fd11507ad0cd66d684311d5504e69b4844d039e29fa074c39d272e04e4074425b82e2076212ac3250ca6184a0b1c33502c6217c19c88de82c70cfc418410d821a0cfc090415f888618ea08fc6b9043d034607384130c12047c18d85eb05220a540af8015002e366c0f986d52206068431c82e90cf20c9412d83e701a1047e073816320be194490a84130c1217ac12a82e705d2243c11d82531e4619fc19280f9023e0f9c9cc416382c6485407384a9047611fa248d071099910fe2248bdf057650ea209c5eb0c220b1c0734007800e1a620d8c007036106de00381b6880b001c38f43ff800e424216fc007102d0aa600387c2854f001c374429f800e1a6a14ec0070f8105ae303860917f1046e8d5845a81e722b42e1816b1c4903a63568a14810714541ea84fa800f2bf400383b51f0a020a003cafd07fe2c9400380e9083e2c12074cafd07fe2c9404182a7085a2aa2003cb1705be2bf41ff8b2507522bcc0748b0f000e020c0798b05087a0a9c8b6829f23b903ce2138aa901e60a74446879d023503a620282df15fa2bcc58b83a901d22aa42138b05087a45b455a82a923b903a657e80e901060a9c5668b05083e2c4a16fca29009a130407441df80420802079c0e901062ad458982c926fd03a62028083087e2aa40748ab501f217ac1648af324562c5ca0b83a9248628a2074ca6509222c2c259808303be03a40798b0505be104a0efca6509222c2c2598083087e2aa455784050a122bcc0ef872b08261e6425a8975160912d625a84b72945124624884b91609124624884b2897310fc2598aaf01062aa43b08ab5080a12d425b80f30bc610443cf873525720b2c58789d515e512ce5898405083e2c1457e843f15520a9c041443f880a12e457e85071616020c21f8b0514ca101428485e9096e12cc359843d02064c743d78b0714c627441d184cf09a216da283c43f160a101424884b9885a2c4a248c0830a321a0c971443f884e1012209c413160d0d7e1af8552880b10145924413948a1e2c39a921715e5101657e83ff8a7a020a08dc5e301e6273a041c08315fe299408d8405160a0ffc592843128162aa21ffc08307fe2992202c425164a0ffe5088afc878b03841e2411b9626046c57f408395fe020c589811b823610bc554411b95fa10ac5928413160a0ebc08d408395fe020c5858413160a2bf45798405164a10c455480fb07fe2c1c21e89ca87ff12e41ff440588262c1423b8b0709722d1c3c587350dfe104c58280270f7a467c59384051551104e2128b2515fa0ebc11144058532) (ReplayFast.packedGroup 6 0x44c411e8d391aa2220c15882d315421c84123829e81270fe4032810b04de13b489883c30126051422a8a2f21a9051613784ed226205141fc80650786024c085826b273609d421e88d305b509d613783f900ca13b489883c308aa024e032809303ee0d7a0a2c26f09da22141fc8065018a0e140a283c308aa0904753414584de146c2ec8ca28217042c13a806504de042c20084e3047a01ac13585931aa2501c5509151075e28bc07f876f06321fd44858c5327da0b1414183870289100620085930cee19f423682850edd10060858275875e09ac13a43f984de3c821cdc399073613dc62c43f382e207121f8c6d506360fae355803487af14b413882510c31068607c927082cb1d0c0f981650f0203ec0d043ad86e2026a1b3c7eb249e093213ac27510c623b49c5890884eb02c40328aa1280e068c13a432391a60c6401a42758ede09d20a2c419028a4484232937707e223c213ac26b0965075e16280f9094a17b20e6c1d71f7103ee0e68195006e11041d680dd01f6229c18b8195006e11041e483231556066c1b384b904e90eb618b8195031e00dc22083c91556066c931827584ea51321b3c60f12fe0d9c89f9012864716b40e6c60d039903ee07d819b08aa11c43068037155606540cd80fb08aa137434f873b031e3c9425f944e84eb095c14540fb831e06540558b4d03b203ec55281cd09aa17da07dc037089e088c058804b074606540c78b4d03b2066c191826d06e20f5c1f580fb254a09d43c9829907e60eb48ee8e9b08563a52191c03715560c6c08a832315ed0f5e11d80371556113c1d180b1032a063c5a681d9044602ac0cd826d04ca0fac75783170532045423e879323ba0fcc1eb8e52875b306c7ec409780c2025c38583ac84c31534130401b838e006a016c57508f100960168024846f196411b40eb8b2603aa1f5c2cb00e6183c8d5845507a321fc18d826b01a20c5c09d847305f90ef63608778866f1d644b2432f8eb20cba184c039080106c624681b08607140c3d542f585021f52130c2610d450b7628a85a48347068c896422787461c8a0ffc40b0611078e35588d305020bd20cfc3eb03c601c4135826f1c06048c0cf8e0d05620b4c8a486ab1f2e3d842188040833f067c113932e833f1a0c33e81e3281201c207accb911e9029e0ff848709860b746ed8165033e2ba41e881f1038a121437180a7002203d405883bc814f029c181419f8986121424381ff1bb60594354819f1b610c0e0f8844b080d067e0f882dd018a0cf424280b1080e0cdc0cf41ff890e130c16e84850ef216ac1fc864f0da249641e7849307aa0c0c27d849503fe218c03589c289271b442cc868487f31a041fc849313711a062498850890f121c137868107ee2292243c68107f2121c4254681890e26ca315c2411f95189ea30862b0c4e2a2a21bc43710c50cde8ba83368373218c03981b8886f01cc21b467b83ea218a333c22304da12ce71e80348373043c020406785c6019a049c44f0125019e28d84b3048208f413591c90a360e8c0328067154244c43908d39225a218c35a810f0371198e40a81a88cb7143c28590248c8b038414d41c3856a0abc0e146218c4244e231cc30d275d18661218311230918569ea93ec8bfb4d3c8c540ad8a9202b211bc237065917ee9f782428bcf173c04145e38bc600bc0138d6e8bc735d473d4025a16a35140128da4886f043c0904433a39651142eb412d825a103421984368b87060c431459d8c1216722dbc45910c115ce4918a748ad7449c04d44d7a55e13dc26b92ad00a21ada2b3c43d076a4ab400a934d083101be29584d680d301a4037455984ca08e4188455396964352276c3a300cd0d7e1208c3883ab0754033425f88b600d20eac6810cf60e8c0ea851306bd075601a859b0b260e8c340867b0d0647246cc846d13d24bb489585e707ce29548d584d115de1e5a061c073008100d60ea8cd71e9a030c2ac84ed0aa601bc01a825f0acd15660ea8cd70ab20e8c1d991a08acf398c0ea8cd7006a00cc8b282bb008115660ea807119ad154e0ea804d19ad097e7ae8f752196030e0ea8cd701860efc7ae40c384be075466b85530b76030c0188352818735847c6850906ea3d3473185590ea640fc8b280df0ef63e3c78d90d9018616222acc6e1074644a22a9c1d519ae1b84a19425f83aa097c66b41d583aa3e2c02c855300b246da0eac5591f1a3dd429c80590ace0f0c3708e6303aa412c6b045678ab23e3429c80590dc23dd4a078e63004207545b18d610e661df489b90ad1eb9156686f8f7501aa08f4731941b1dd9064e00e84ff0756064a14ec6190c8a17ec35e829d21b9154e7ba8cd71cc600842a9823b04823d347768f8d0ab23e3c3d886690e5e43648154559a5ce154e2ac8d610aa619cc7c68cd71cc6159c1194559876215ac2ac8d608ad709bc66b8f7501aa20922b3ca03025e503a2acc6e12159154e7ba8cd70aa63d741d391a08aa7099c66b80d31cc6154c3f18f8b281e141455b91768aa70ec4276453d8b0227aa276cf8b1cc6019466b83a301a6141455b8a2f1d81098e8e994068267014ca4481330276154c29e8263214640a42768b5c8aa7014c2b9453d8a2a014c20742638a5a014c8e58aad01ea073c0df826704d2098c121885d0d95135e1da91b0862b451c18a80408933265447a448981f2))))) (q (q (q (ReplayFast.packedGroup 6 0x3cb47ef85a90e5505e6040813f1ade3e6c07d80371cf6008400885610a1605e47ef82dd1fb62d8c395908920ea08a4122828b1d9e2b2416a905f1e5a1b9c8398fd482f3020409f8d6f1f3603ec01b8e7b004215843d882bd0e5616a483b8f2c827f39ec0108011257e42243958b631fb60b747ef87b11f3504ce8da8e7a81030a5404081331eb102066fd81791fb60a546798e7b16c600442b0872b211208b40028229048a020495f872f21b20bfc2858bcf1f3644cc09f853f116e0a2c57a85851d9e092414e413f8dde04fc0db417985fe00442b08e7b0a1614e416e8fdf05821ef439587310e5e42243b290d904523e6c334949704220d242d1817914810a566fd80111cf600ac2858f9b057608143959089257e35bc148c031009a01a2023c0371fbe0a449e08f3b1fb1004673d80111fbe011c7ac82b716021cbc86c856122663e6a148c19b006e512a023c40d07ee35bc5528dfb00223f7c206831d08523f5496b82d51cf600447ef87bd0e5e43642b0840d063a10a47ea88051f36525c36283210e561d3496b837b1d9e12f46799075179e011c93385250c360ffa023ce7b00223f7c3de872b0e9a41d4206831d06f63b3c2918ac9097633cc7ea84bd10090046206831d1cf6142c16e8d9b0bd63f6c6fd802b008e3d641638a8d052a0a447678011002a0b54100872b20ea2b240348cf2808f103418e8d9b1bf60fdc6b784190846011a20cc40d063a366c1fb8d6f05fe3f547548b5f0265011e7ec8fd7026603841db8046881b3cb418f8f9a87ef089454d4141828204fc7ac809b19e50fc63e8913287af1c446fd43c790420184475437b85aa0b941568f2c86d75054195d00307ee486a17cc033157601a2179cc710daa12ba178c07306550bae274852e85bb176c7c2822705d60ee41614237990a31d464786231931089e0d582270bb63e142a4841905ba0b1c14c83a305d64b0c136823685d70ec47c24237846e1ad216ec86b054a48b420c4227811a089a14bcf371e16402480b8fb10a1a3a4a113c5151a9a25bc20c854e83574b7c1da81230a2a46cc2aa848303560f1c136822684b70bcc16641b3a0ba15e20d6c40d036504ce67981431bf5042e2d186c50b91037e08583b1199e042c1d18c9f23ba0a6428a8ccd01be49ac660410b8a2a19d4241410589ae00d2041ccdd156e3b0a029c10b035a13cc041808d00a6041414a4053810613cc28993dd0416014c0999066835b144c279808327ba082c18d80538a5a023413285f32396455435f801500a60dbc92e410b82160b3c0d68265061e45520d6c10b059e0b4404681050a261a3404184f104b606b4128936b048506b62258013035a482a12dd0a3052d04ce17c86ab0265042e2398083160613cc046810502160a54a2482f10a261a3412d82978a5a013c13386b72395096e041851309e2096c1eb824304d24ea4556425b811a0daa082c5130022005c00a91cb155a099c05a82428107287c2aa83b5143e144c439852d09e6020c0828e1d011a0a2c133880320ce51241f84105945e0f5a041c6510ce100968eb8083074604142e7949104da009420c82dd044f1454a4886d106360c6416382eb08b50096012826f07461744046934d0da22cf46eb8c3306d60e8c137807108361264a214105804a020c1d187a50cc5020e2e7808300de00942e883a304161b446eb81a9269a524413787cb064a193c046826d06320c6c08281c1142a43f453f9156820b14ac6eb81a9044e07240e7857105fa113408281bb11b9089e365813985a20a5c141808704b5020e1d194910a561062037c3a30f4900961d1802504de4b744f3402587464b7413783a300e217441d1934d010601bc3688b3d041604e4a4885bb0cbe2d0429584fb09fa00948e385890fb609b439a92eb063504e61d185cf29224d3429491690a5604e4a3a943f044d04e629583a3092604e2037d2df092a09bc1d1811b00de13441bd406f874617442e7826f01061b4459e8f7f023601bc2958071094a06ec30244a5874600f4136831b06320b4414185fb0d49125604185d10d19020e1d185cf29221b442958082892709bc50f8b490c31123631383248917110c22b4487863601020f4c1e92745112e13891cb288a270a0ddc2c5037501266c88d4b009235521cdc43d073511067ed8ecf146233ca198cb9f0661012e225826d00950cae3c7856d00d9012e2e891d700961b5c12384410656138c2cc8591013642948598241037e11e423887e488f33ec46b58ce90a763f0a195c08f033e091c02584e30b32173411e831b05c60cac1e6d43b11e90cae36b847916a617941e684ad06560b145b244719d060c62025c04b08971104466437b86de07ea025c59909c61104238844b011e12bc0258071011e08f42cc837b090e11e45a989730b2a23d2243ce6d1f3611f6a1d941688f309b435a44718ba21104339444b848e03d2220c09304de272207ac0f504de444220cc5d50bcd102e1e784ac880f23dc41183f511f51006145906716a2131485843f9858e183a1afd1c7223d0a3e025828e85b70c6c01a42b183c2122c474429fa42e2d8c8104275887a316495642478126012a0a2c26f22225044427410b986e0a42049c06701260fe4032826f0786033c997867d0cee164c4b3846d27da134c22a84c92591024e085806504de024c13584ed0a36) (ReplayFast.packedGroup 6 0x38f42048a408047008c01f80b1015e019406e80e300c601fc0008045078609cc68186cf084e324203fc0650046088c682406385ba0ec4022c065004634340008431084a32440318d02804700fc05480af01260114000802304ce0374071823b00fe0cf48e980f702660e8c139843d06b60e2423a8080826700fc03f804501ba038c19e8093000204c41d1843881ef024c0008131004601941d180d307860a2c1ad8389071a0b7423a8081156e3b2481f8ede8103000474c8e6d1d36422c0e9407f807e024c02280010262038c06e80b1015e0e8c0698a2f00fe2adc21c8ed7084e03dc6dd407f9d22109c3678da880c700fc05880af2781011613380b701260e8c0698063008a1bbc9dc936f0cb6142c15a9021044e3dea022c223008a01fa031c22301260e8c0698063156e01fe1458ed880c7196c285919b1c3100fe040803f00ca01fc00f826701260e8c13780d315960ebc145813f02661ccc3798063008a3b6209fc065007e0ebc682413384020a7c5e44081810200fa05bc2231d2502061d78e92807f019403f801f01260e8c0698001017e0ddc3bf86ff0102351c6d4803f014102060b4800080ff024c03f80bf0002099c14580650746034ca0b8ca5238638ea03fc0650126090c03f822523360dd4034803b04d6020405b88cf0aee316c0f880f9171102de1ba808100d200ec13594071542068c3f29413280e2a840d1886d04de241c13388bb0b4609ac47986cd03ce0b3c0b782ff122a0db43b887690f764434158824d123202dc753413186ea448c284850305ba4082085c10b04d603d4641410b84de4634a08826b109e241c47688b503ce15143e2410181365042078c2e70201036e1a18908817f20d416e8888814746ac6e0865c813f0ed422782148103000402b824700fe020405f803b011f512c0394081817e1a34040823b0446023c25382f316a6058c162940b052d023e07f80ee810302fc346820b27ba00ec121808110ae211436984a1070606ec2bd864b06f213bc832916905f2282c84986cf1d4e47d42ac84d104a209f418c4081817e1a34105803b05e6090c51b8aab1416513a03fc3af1f6101a6000806900fe34e480b407f800201a48cd80799f6219a480c406980020ebc02bd46f0001014e3358506808f1e3c7be404389fe3a6201fc17d1cd900261748318800b003ca42400180123f740218fdb00023bec73d823b1f3635bc90b872b0e6641d437e8053048a09440238ecf0a46083c002803f07ae00ce019806880a700247ee8e7b00023bec11d8d6f242e1cbc86c87330dfa1bcc395879920ea178c7cd80431fb6015c7e783792152117402990810006027c0b981830bde05ec0ba807f000a01dc7ec8dfb0b12219c34780f90b7e16f4275855d1faa104421a813110ea49ec7678cf3293a0e8c5a8405380023bec02b8fcf260a0c741bc80091fba39ec11d8d6f242e1cbc86c8f9b00f216240298183121222d456a86211209014e06980091fba39ec0008efb047635bc90b87310eca3e6c0299441069501e60008efb00ae3f3c85493050afa00247ee8e7b047635bc90b87330dfa178c7cd8bcf0cbe19a47ef807f10c6028c03b8079010237ec0ce847f03b6050415383f90e023d640a180da81030b24307407f80023bec7cd80091fba19a47ef823b0bde0d146fd82c91189015e0048fdd1cf6000477d823b1ade485c395908f0bc6157c0c6807d01e20f2c26d90d11fb1011e0218001008e3bea029ce7b00863f6c0298cf300023bec1368b630e5641d451b8ecf03521894564405380023bec11d85e31cf6010c7ed8afb0e5a1d442dd8d6f001209bc7ee83510e06139c5c98546808f0914128844080870acc2958e7b05ba3f7c67980091fba3e6c33482bd0086153c73d80011df600247ee8f9b05ba3f7c15e8669226a010c39590750a1e14e448385550746011c029826504a23b3c022820d05aa0c1c18c8f5880a70b747ef8f9b0cd239ec010850f1176014c76780450b6a139c26d40478b46042c3ef910d049644f455b40438b761952004c001047a3bea000cf9b00023f74025800909b200042308fdc801300047ee80091ade010c02380570b9a174c1ea816c80af00047ee8e7b001235bc021804700963d6415782dd1fb61c9c395908913c63f3c28c92d4808f39ec0258f59055e0b747ed87270e621d9432f8683069a060c7ec4043801235bc03d8e7b00023f740258f59055e0b747ed87270e661bf418e831f1e5a366c1eb401184da023c2cc87e4801300041208fdc800339ec2b08011010200246798f9b0a7a03840218f59055e011c7ef82dd1fb61c9c3959089045a34840008fcf13760d047ec40478ac2142c1f89089045a000410293570e5d010e0048cf30a7a020407d82f880133e6c73d80110042142c0bc8f5904021cac84481330ac208a42d1822d00ea001439887650e9a41d4040813f1ade2f3c157819700123cb407c80431eb239ec15780210a16080439887650e5641d401b80571fb60b747ef804700fd015e43a80571d9d01fe334834d02e64122021cf591cf60abc010850b04021cc43b282d520be3f7c334830506910026157822d00fe002400282290bbe09e413d82d90bc2010c12740479eb239ec15780210a16080439887651fbe19a41a68173008d05e673d8021010215842858f9b02f20a6416282cb040a)) (q (ReplayFast.packedGroup 6 0x1a60298057047d007e031803f00d20eec029837500ae007c137826916de0b4c40d88c3115e02e404b4069807e0efc02b93b280c700fc16e8001007e015c4a480630862159c4a040638022015c0318b6f0b76386409f806c80c700fc16e800100ae2cbc6d4405780d200fc03782dd0b9e175402b800100c63a5438a82d71d2501be03c8057007e01bc0d58001013a1f6c39a8a531d3610942b38e90813b004413785bb0aca162402189bb141901e6008803f00de06ac02b8001204a10942b3900e80df015c0008037007e00440378e99282e0d4c5a0406f80ae0004284806f033609bc4dd85bb1ffa15943ec87db0efa1cd452982f900020d7c652406f80d2404a02bc03f06ea0ec402b4069807e0b74242801100861a34484405385ba00fa00ec027003a329201fc011003e00fc74b82431f6a014c14c82af05760a8c7bc8e171e7200dc07d907680a7007c01f801120423c342b08e970b76303201fc011003e408474b85bb047601bc0318d0901da02747bc8069007d010e02981cc803f09a405b801f0122018c008804300f242fc39790d9000205042dd90e304463c2a00fc143002201e405b8141008616ec00f80310c8a058c6e4856102420284036816d20f200020b6c143003e02dc3228163028201e46e4856104de16ec01781690995058e0ca818f0739007e03c814302da14e405b81410b76007c0b18011000236f40ba401f816e004402185bb003e0804396875123ae1b7c6dd417580d224220b6c16d093600020b6c0b7028214e42dd816386ea058a0a1c53900f202dc0a085bb02da050c0b180008287004402180b70056080439790d904da01e429c80111b7a02dc0a0804328d609bc2dd8143234e2ca44718ef282db43cc05b826f0002505c0b4c0310651058e529872f21b2505c8d38cbc828743ac8d38f008143525c15e92f680f308ec05b81410022010c2dd8091217e1cbc39690d90ea2433405b809100c6004429c8043028242fc3988765000201bc1d1805701422d2418e81431da6100c84b834d0cbe01e428e8bd92151050e05b806304460002050c0b700c60e8c02b85bb0022010c0a08091217e1cbc86c90eb0e661bf40378e0719fa3ea40be80a0816f050c048806f194a00740a085bb016e0ea426584e71689050e0a18163016f02dc0004163874614e41ba94af17bd050e0a0823b1c8a004402185bb21c61f4c3a88011008616ec36f91d71c7505060088e990022050c0b6801102823dec0b4816302ea00020a1c01102823dec0b481630002050c6858175963218d48124143802205047bd81630746015c0a18e18828305a40b18001002215cc685802102ea0e8c02b814115f61ccc37e80910be2028603080a0828300440b1817502d200042b981411a1505d6008816902c600042b9816d9a16008428280110b762bec39687510dbe475c76e41698022405a0b1c011202e058c17f806306ea475c0d4804d076e4d4a0b1c0111ef63a64021816923ae058a0b4c3a30752380c685416380223b742dd8ff50dbd05061d48a11000103b62dd806f013a024413486bd242e1cac83a82ff1a120a2c3818edb09ce15742ad800724cd027604890c7242d018e076809d06ea01bc13485bb012205043819417242e13ac2af856100c6112439587330e5e210c65e874d0dfa4364982858923ae0c7432f81a928760fe415d8711107618ba0a0c0ed00de00448108f091a1503b6076809d002216ec0488141086238620a0c511217e1cbc86c8aa681db0b7404e806d282e0e8c9a69019084e09d4808409d86ea01bc13480110b76024404e80ed0a720b746869025051606a476f82ff0a4e1c0c395872f09ce15742ad907521b2499c2c48fb90cca001a076c37500de09a43ba809d06ea01bca0b83a31fd6058434b409d86ea01bc13487750bf20dd4008809d0a3e01bca0b83a31fd6190422d878f08ae1b5c162843d1b4e175a04ed41707464d3428883750122009c03780110b76027410284250e5e436407690e1168209d480740ed9f624abc7d7409d8bf2050415e853902120044048809d1de603b47db414184d20dd40378774827f17fc32a406f84de2e4c037409d96de08bc04e406f827e01bc1df9417000104fe03783bf0002004416e85bb01223a6474d87410ef643648708e6c80871414021406f80de024400885bb027e00a40a094171d32132c2738bca8283505c74b413fa1e60002093c0110485024604883751a8e178c288813f1abe0c2c10287330efa41f40488375027e357c6be83a3024e31fc996814303564d3469992af13ed049e0488d470a220dd42f1813f1abe0c2c10287330efa35f40918be71c1a049a09fcd4701220dd409f8141044e4cb4a0b4141827e31fc04883751b0a05041d1932d00c215543f180250bfe20aa0a0cd851a8e024481f8d68827f351c70183a3027d049e1db81ab1b02049c048413fa82e02466be82231add006e00d809103b104ce9f692110da6167434640118022067c8eb804b05c606a2008c2470b22165c025840104de09b42e8824100e200d419184790d5626fc0084127a0fa0e946be8d3308ae109c21e8d7a81ef101c1f683fb104d038e6eb80a984463b4a005c1270252002a040c431084a384203fc7ff19ed018e34b84310891011619a8e7e807f050c70b4023804609bc133826b116a241c47685a303ce) (q (ReplayFast.packedGroup 6 0x2092046c26912f216b43ba408390c223ac6e988e08103047c10d8679289101d6046826d01ce25e418d406986360c643a4828480cb0194008868c80cb004416e8d6680bb141427f8e74803f0a2c123800f04ca007c0388247009614dc83385fd0c2a017428d90c10799017600892d51341007e1239492803b003c0258247047a007c008890700ba09c43a1801d1032168c032401d809601a43a18091003a22e405c80110ade241a00ec011120e07b403a85a3003901d600889070b02301a034c04b0e86091c00889070b0222cc411899d11f1019600889070b0246b4414405d801e091c11e801f04ca019200ec545003a3a5c7868d091db601ec02e822a80cb450c1238011120e160403288eb11ee208c0f585a12436171a032d143048e012c03380691b31007e008890700961de43a18271228603da007ca2f001e007c03240178472005c505940480cb012c02c826b280e2a840d1826f05320c641978065120e1ad4025802300b2034c01085c10a8215146778e75156e3b32032c05904ce090c135826f01a6153c2aa865709fa145c1d1823900ea1ad444391dd24aa350a00fc00f0096090c02c826704d6501c27784f5003e07dc23880cc803f008c137939b070e018a007c00f0a56003c1358065145e007c03183a301020a3407f4081804609bc02c890709de13d4a038ff31542068c4698f5310c6036c476401f80b213bc27a94071fe609ac040826f120e008c22d801e81030e2c22a8322801f003c032c09300c7008c02c8144801f018c02c8267280e2a840d1800f248213ec032821d043e2aec4f7406584d60164a0381e309fa0164a038aa1034609bc14c89070106019428e86dd05a50196011805900ca364c04091dd0269020e27e802300b209bc06985170aaa0e8c23186e5012e08cc04140979c6e080c72e400f84860164133826b280e2a840d19305013a13c40669065047207dc009821f001e025c17d86af21260282007c05904ce090c2788239001e501c55081a305ba512a04ec26b01390286011826f27350276137854f00b2501c55081a31c7a09bc483809d0045025e011826f11a60274483406380b2099c13594071542068c011826f09ee13cc144809703a20874469854f120e018c04ec6b51ea5018e13789070d6a01640698063199a396c75c8be913ad025e02c8aa1051213e427b826704d6501c02582430472004c10f8bd08103008c02c8d5b199e3aec0c98f6080cb01646cc80651ec501e6221860a80cb01640698cdd23863b0a02cc065124644ec51780591c7a435422b803480b301e4032913b00b209bc483854511ae2dcc476407980ca23d203bc02304de0daa037c79b0b8225c2034cd3d11a5009e1118e6e804300848798fa31ce6505c001c0210746000c7018f50800701dc01380031f6a008419981a500c63f2c8798fa31ada39cc0e1862300dd018e03180271ada01dc03c81a5002200848798fa300d23f34341851925aa3eb403e81731ce614441b94079804243cc7d18e7300060e3a03bc02121e63e8c7398003071e01dc008802121e63e8c0138863024201a40bf80cf1f9901de7da802121e63e8c0138d6d10c639cc7e58077024205fc03c862323ba01be0378fac80f301dc4318113024101de01090f31f4639cc001833302324772037cfb5004243cc7d1800327020ccc09080691f9a109c7df843d216d018e7da802121e601ba013c021000605a4739802121e63e8c52987330efa00bc89b862a804300847e5806700c50086676806300ee020403c8fb50006008404e83e507c6088c834912706750086739850b00ee33b401082010e56423c040890700f23b2c7da8fad012e0fd47258026812f39cc01082010e56423c7da8ab704760fb47258ef680f33ed403c8d6c80ef02047da8097120e0fec03b409780c639cc285808119da00847da8003120e028411d8ef70ac208043959089211e025c37783f51c963eb45948223061241a2050ce731f6a08cc6b6409d9652088c1ee40978a6e15a2031cfa32876018a040c0111f9633b473980811ada08ec77b85610b762702040cced1f6a01e606a807780062092034c4310241000e00180691ada01dc049884080ef01a46b68fcb1ce6142c00190f319da034c03b8ab7145e3b2a03bc00321e60e8c0714069800643cc6768fb5013239cc0338fcb04660e8c08540039f4601dc7e5850900d233b40708d6d12463d440698e73000600a409081c3040a1ccc087878480ef3ed47d1806919da03846b680d3047a3bdc7398511144a01be0cf938080d33e8c7da83a700c7505c739402784763bda001cfcb1ada3ed473992170e661df4285806300063e8c2d8941719da0e8c49188d480070bfc7da92170e661bf40138109177a43cc67680d5148e1cfc119800302aa01dc1d18ed303ba058424484051f9a3c9c095886e80c73ed46b68e731f96485c39986fd00c643cc01d8ced148e08cc0b983a31012023a031cd6d1f6a39cc90b87330efa142c7d185b1282e33b4706938080af00c411d8330807f09bc002803f1959014e0088562807f1e941368e3d007e44bc36b801104de014c026809f2166207c103804080a70ecc3d2403f8dae00441dc8806803f0cac01a400981022502002c057007e00440318053003e09a413685cf0baa01a484d82d10bba090c004835d064e15ec8fa80ad0009) (ReplayFast.packedGroup 6 0x115c22d875b027614b402780690c664922034c04d06360b143ad85d5157609a4219404d82462c840d4852d292206ac22b845b00d2013401b808f03364922034c6d7079201cc98a908704420f6c2a9404d8a5a52441348135043a087c9a793a8805b00b402b84550063015c01291ab0da602dc11d8031009a14d41928069061e099410d40698c9a01a2026c04b00ae00c411d82c715aa1824012804d015e04048a181cf222e22a418c404d80ae00c43698607061e0dbc31d867909b900c68d580b702d64efa016c02d2356191401691ab0da64b9c1638299044e449c8528feb037a456c426402d8c0e015c04084bd005a19e433f804d08da18ec0b583a0805b00c497382c70c0e0b2c14c8057009650bc908823b0136191408583ad028607cc20e802d0a6102069738299044e00947f583c3222241ba02bc05700360b1c30386090596012c11880b3015608ec040906b020e01441c983970d5a445c88484fb285e15fa040c057004a46ac07f801b0c0e0b2c08180810b061dca040c01b0c0e015c1638679020619fc0cc826109ca46ac18c8265088e024a02bc01b00ae1b4c05b82c70596021433c808109ca0c648938057089e021400d82c7059602dc3698679010213943038609010e13ec07485af02be12da040c08104b21402043c6d308d9021600d86070096015c369823b004a04cc34584f50e7601a61638069015d015e042801b00ae02d416386070c120094057809909ca04ec0548257042e021c06984fb02e203ac1e7939b0ee5026618c80858036012c11d80b525ce181c304802504ca02140498ab30e0e106c611845b22224e9a049c0250132121425b816b2736024a042c04b04ca02dc1b786d50d4e1abc9088497094e15fc23783cf010a039202bc01b058e031a00dc01b0ca2009402580c701a217ac05a8293047645440e482e500ae50bc383810080af006c06380d1016e194402b80b50bd60a4c11d812b16a6089c01288972162267c44d838510c6038c204810f192d031e328823b0659006e00d83d1016a349c757831680370f4405a8d2704ca031a001c0030035024e00180928287000c0b440ef800603ba0a0c003078d04fe00184e08273000c495413780060a3a09ac0030c3103a600180e88257000c8e6408580060212068c00301a1047e00183108233000c3764111800607ba085c0030d410406001833a81ff000c1de40fd80061b1a07bc003043103b60018cac81c7000c24c40e1800640ea06ec0032109036e001906881a7000c2a840cf800626ea062c003100503060018b28817f000c9f240b78006285205ac003186502c600180b4815f000c13840a9800607ea053c00310490286001881c813b000c410408d800620b2041c003108d01de001882880df000c4244063800620ca02cc0031055008e0018838801f2044001c0770006379403182ff04d6516c011826f00064e6c1358083015e03d4483800f11de2464366838910d2026411d81890b162392007c26b0cbe4014001c08304de241c11d806304d6000c07f822303ee0374365831906361d9c45094610272089c14c86b50119000e135800f235e1a7434f847b00c6012c517800306360ebc05f809d05320e8c02c80d3110e016403280d323ba22f2001ca2f001e46bc34e869f0fc601bc001809d80c60c6c18c858f0d6901be137806f120d0236031804b0046016401085c11f49003e0ae800f11d9000e011805900ca0eac001400f890a018c17f808d10c6027466583430ee21c7400780990315023643189a5011a027618d8062811b018c04684ad0d6a025e361816e811b018c007809903c2121417f93d10ee21c740c5408380c609ac007831a80df1a4403780772716218a037c06f137101de03180b1011a1dba037c26b132e01dc03781f70ece018c135810101fe1b4c062896710aa117c23691b106c205448d5848b064a03040888099091e0bfc0f394190ee21c740c2886280ef01bc3b391ab091e1b4c031826b05fe008c1378421132e26cc366810f0aae1edc1b4894b0256262406089770ca21232037c9b500c609ac17f80830045018e031826b00de0e8c12f826b00de0e8c031807680df01bc011826f00c64e6a046c0590e4901be71e803500de0e1403184548107029c235406fa436097c031ca2f010609ac469806f011a018a037c26b0106234c137890703ee008c05780b1012e031411d82410d9601042b6944b059a0b7483c8b5500dd025e1378023109e02361d1828d0069020e13590d501061a7c9468a0108ad020e02c82f705f604dc07e826280eb0044997407180b201c2032cca100ca338403a82dd19e210c4090842b084a33a467584d719cd01960418ce500ea023428b835505ba33c409082c100c9023684d80758042339403a808d047a33bc11d8c7b01520d9203ac075011b11f4670407580ea020e0338cee80eb32dc67285610106008428285c10b0e1f6c39a92e700e9020e0108cb70ac233942e08cf101063032017c02f0605006e12882ed04e20c3c1b7837104ba4d9400d4083853243cc16082ab0242068466140758a0a2d8c85f8c7a80cb048463d862319c60194675847725be0b742324065885e0b74678402580ca09b4012406585ba0232012c08d004a00444d4809900ca121403a8a1f0105023604680111b79023603a826f05360232049c905098e)))) (q (q (ReplayFast.packedGroup 6 0x116c01cc269051609b4033831b0632009c11380390ff60a0416880370476353c19b4039804e019c113831b21360c6401c802500ba0b44029803701f606f40e380fc80bb524411382e9058a0d745fd8e2f216211a40794053844e0c6c18c84e505a203ec05486288073019c0138227004a1b5ca5390a52166375c0de81bf29220c6418d832f0b9e00e427282d1019e035a01cc22705d20d745fd84690d6a4692013d1d7004a017401383c31fd6019c01c826d018a014c18d858f05322614961405d80ce014c013801104da475c03d80890dae027c069800d0026015402e408980f6020e019810280f7001407a80c50dae0324299846d016e02ac924405d80220c6418d87f5289a0b1c28f9178804f009c8ef80330206088c2a1403995ca019a013c06704da0c640128039016e09b409f8089018209a48ef82d5004e15dc17a87e4804f0e8c00885bb00ca00840138b6300ba1cdc39687510a8e148410f8eb51d9a3b1c1f4800480cf09b471e82c3142200d2017c08d017a020a014c029199e088c01a40298052337401780c700ce011c14c8c9f19a601ec66f837523ba10c420b8d93020a0102033c029048e3372014c029005f3364215802e805300a4077806680f717e4017406799a60dd40148c9f00ce32bc01781cb0bf2336c0828416805f0dd464f8cdf01be3664a0b402986ea01040148ccf008200bc2168cd8805f333c017843119bd00be667807b005e334a03dc0df199e033c0208c9f00ca0aec6cc91dc805f037c66d8c9f0476515c017402998f2333c01485090862109c216803519be335466c80df0bd236641bb8777211e10f420a931d08ba20dc6684067999e019c2dd807b05ba337c03285b3207d01ee66d85c119a5019e63c8ccf193e019c51b8cb480cf00a42848177101e05cc14c81130185018e066811e80bf017c301806307f6256a02fc6031295016e35e861d0982024c0d7866f0f4616f431b401f8cce06a2005c5a301720d640f692e1003e2ffc3da80670f661efc02d805f221a44f43f5856100f6002c0ad81070ded002e16f82a71592002c39e41078172055c0a98366820703b40024101a28602ba07fc0e300c903ae0719442809b004402640df844e037a074c011026d039624f816481b31d0c04040d580223c62035c06b21fd034e00885d681930044a5040c780960752062c01128d502fe1d1811081670df405340ad82be0c92055c0e90731027618684b481271af40d8406787fa124406c401d84820072023c09300ce012c355860f008d026600880af047a450a033c0670127027422d808680cf183c0498ba700220264033804b00e2364a04cc63907f602fa049c95100ce012c90d82be811f071443e400980120044123884e80130904043819f0126091c047800901322dbc4a54099848e2c7c0d285b68013024c043804b00120a1c0d58067087d0026049800908b2069442c4009811e2c7c043824723920004049839b0011024e047823d048e024c17080728127012c69e408f810e091c033808f002202ac268809300e646ac0c891310945024e047808700ce02ac26784d10096440c12380670132024a055c08f0e760264123804b000202ac7be842b1eed02ae0258d3d228d024e043804b08ae024c44a4099811e091c04e8099257241740258f7709ba07d40398067008210b4000409d80961d0a04cd05d0096024c00890a10cee0e52049d0c9228d023e025904f0022160448388c700c6104c465406983be01a2043c0810096023c04386db07d5023e025808103f20faa043d0a50101021610b80ae803f0ff44f984cc803b007c00e4081848e116c034c247174e0044123911100d2012c9fa406984820044123911100ea01ac341804981223ec42e19012807700240004033802201a4019803b231212ca019c03b00d200448c4809b07860bfc1c28033071200141d1831b06320a640409047002216ec8eb8049010a03546548d1906ca346a042c09d041201ba040c0110ac616ac6208039003241b414191d705f901a601983890102089c136831b0632021c03482d105062172034c081044e04bc01d826d010a021c0348033095e03ca034c5ab1882152c2a48033294e150c36b84df038229fc12a84ad079e01a2043c08104da02142a5803b0712021ca53854309be06fc0e08a7f011e103c5e8408f881602b2043c08104da0c6c18c82270066021c53880ac810f04bc01d8081044e09b418c8033013600f418d808507120f4c00c80f30506228c2574085844e152c2a491bc810304bc1c4854b0772103c0d4403b876a0044a508146806700ec01986d10dae1b64802403b807602040648a7f012a047a040c0330db20e2479286ab07123c9401986d90dae051c16d403b80661b6436b85ab0712310401b8019018a058c07d8115070a0b0c3fc8354806700ec00885ab0bae0e24019812f058500ee00885ab0bae04bc01d801104da0c6c14c85ab0bae152c2a481d704d201341c4840f05ba26a404280c91e4a0202042c31b0022013453f808501f648747f18242810b29fc18c8a0b0d9e353c0548c530816529a01dc01104da0c6c14c85ab0bae152c2a481d704d2013401b803b022e047c04090a914fd020613680110b56175c2a58549074607243c1884c80d3152c0568c010bba0c4a027c5f50ca60d72026c3b504da013418d82c50632) (ReplayFast.packedGroup 6 0x113c8d5886303ba004c36984dd040e071c092849d090a17e421b80150e860bfc0a4870d0f4600c419c801922b649944c54019839e03c200ac073038e1aac00f831500820b9c8ad400d8da6137424e84852356218c009820700e60014227801d0bf20034476810d006100360098005003a00bc36984dd0e86004c91682a5235601cc00a8009062e09941218235001a0ba45dc84b703b20f9c022400d8da613740098025089e059c01a851d007a00341c48018806b48b462989a100fd00be916826500c50076002844f002646ac36984dd040e12742428009002f46ac039806d10c61b4c34386430c06255c4aa81590359001600991ab00e6081c00b8457035601b496e8005087a00ea00bc013235601cc103801511ea088c224401580e20edc893801301361aac00a4009848e004c00480868027005c02580d9002638f40634013802e091c36980130096036404c85a709620b4c1678689010a03e40654017803a005c33c91ab10c61b4c0ee802f11da17e418693590c2e0c94a018026805f46ac43185f90c02020c362942711ad007e0178862802f00748d58863090a1b4c42b86870c9a192c00f80ef002e00be47686b5030d005e3008743002e090a00fd1ab10c6043c36986870c96193442b82d102421ad43008743002e032c05a8242802f005c1328318803b007436991ab0e762b84904868d003e113ca3c88630d6a043c090919b059638f45ab401f8c121a2c884845704460e4403d88630d6a043c0908fb3255604f2009c07b0025007624e86d309ba06f432786890d16181c2368380802b0edc01a4013848e0024040801300d22b8406380e927e5004e004804b002603a403a93f4802700240408daf04820122004cba700960024023807505a6383400e4009809602043a1859b0b260204369819f0602007404c8008801b19e433f846d0742005499d805500a2004c00683af0d0612142fc84550d6e12748d584d10162007c0478863021e00bc018805f025a2714037803f07ea015a02fc06700af2ee400088b1183d00c64aa812d12ad00be009800d08aa46ac0588119050900b62a28082804b0b7433f802d00d600c4973802f078a02dc04580cf054a009404484b700be0f0c07a839f00ae4eca02fc44308a900c6012807901ea00b4017846f00be456c2f586110a3a1a0c33f867908ce01ac01882a5011212dc049862d073e11443fe82ee812703d42f5905f015a0bba03cc02d005e11bc02f915b0d0619fc33c806b05ba00c4121922d07b201e42f5922d07b202241c283b70c7618c43c8803480f317ac308851d07c60f0c1c480ad04fe488202fc6830cfe0094016806b005e00c4121922d07b211bc11c808904ca12dc0d3805f070a1fe202fc0a9095500c604a8242805f0b74018802f005a19e433f846d01560f3c14240318cfe00b4035802f078a02dc04592e70cf20f0c2368089050a12dc1e78078805f181c30486790cfe1a0c121846d22d500b602f8025005e129c06880cf005a0b32017d22d06f21a0c87e8242804b024c0188743093a0de48d5867f222e033c04580b721fa184c27a922d004a00ba018c49d012600c491690fc8127127402fc6830d250016002805e810b00140424003800a000a044c00505d5020e002890680ff00140d9407b800a213a033c00501ed017600280dc80a70014204404f800a036a026c0050aa9011600285b8807f00144e94039800a2602019c00513b100be0028100804f0014057402584b6088200fc3f3003100460a091fd036a01da002c26d004e218c01f802f03ea1b5c002801f05fe009400888ed03ce1b241b6814b0eda04243878dc1029a049406980d5279e090a017d1ab03ea1b5c00280e31b7e4d44069859f1212240c0498900804f09b4013801f05fe00944768269006600bc071403391da007c17f86c9021e052a017c02f044a047a017c3df006600bc88785ca806722d42e5910f1001009e013826d007200cc134892e8073001447a88ff014e02cc06487ce804f001400f82ff048a09b401380e3007223fc06480f4804f00cc47f4005825e013c00f804d007e0ed4893831b0532150c01383a3000a089c012801110c61d74022807f021e47741198d2e809f00fc00f804d076a137c0e081bf224e0c64a5385d50a92152c01985cf009e075c35b81fd09021d3a026c03f0baa173c00f804f00a6013489390a506360c640e082c514fe31ac06b4053a5ba09b4027802501c6014c9a6949100e200fc002801f044e004418d8319053208dc02e81c123d2115c31680eb06ba043c23480a310c501760278071003e00940718011000a0c6c14c823700a600fc2ea85cf044e03ac087867b03fd014e038801f044e4b74071807e807f001404180f4803f014c00f8033007d007e8eb801e80a70014027807100ba2684029405d80e2007a027c05d0cce0174027803300e20b0a02ec26d0636009400882431692025c1bc405384da038c014921b11fe0fbc053404f804a4274093403991da029c45a80b9134d00961488024804f0f042b5402584da009c0128033000a00e41da854301d900e60298067004e089c01280390a92152c01980b5016e0ed418c936b127e0b44858862d009d014e18d80668073426c0134025804e019c01c804d004a014c1369491269a089c18d831905a20a04174835d0cba03fc6df86b480a7)) (q (ReplayFast.packedGroup 5 0x144824007800a013c3b94001918a001c002860f0002000c3a1802711da1aac00c88fd12a20ae2000c8c50002020c362805301c6053a000c007000201cc24f82ff000a1214084844f0f1e2404096843b0065001e0008073000e18cc2228454800f116c000807303360f2404093bd0272094c121400180e64c54000800f08a610f4040822301ea046c307804d008602fc47e40018746088c007808102e60f240038011070a10f4076833f00020244098837300fa3ffc20f8ffa8023003c22a400781f6039c3078006801f003c00c873b004d003e039873b11da1aac08481f509ba1aec071814a8017020c053800b1169001e01b908d0029000e00880050746013400d80030106151400388ed003a0384007401d8022006c00183a3009a020c2a280070f4e23b2007c05903ce17fc31e400781061b1400282650e86008430082ff00c20164050808d0c3e168c00386610b89000e1d18071009a00b40018d25001e00a4655801d004e23b418c824505aa1b24014809d03ce1ef44b5872b0eda41d43a6870f0fde0ab40a6863f199204a430d82e5042632ca00ec02d07460134038800f0052012c69180031a4a006c0088005061e01943348265003a079402c401d805a007405286c50105007601c80230e12249a007c00f0021000e0088003001f0bfc3a18e3c800717e4016801b05320e8c0388011000a0134014804b05960b1c6918cab00ca325c664850b00560814398876512de34640018d1f0cda06044de834e80070e8c0268071005a006c032801109a2342401683a300e2325c0878003137a23b2001c0291956325c01582990096348c28582050e621d94395874d06c60c3c1a3834f0c920c7c35e8cbf000632cc007837f07f62d0c27591b8801f003c00382770ab61494394400f801e09940ce401b874601c40088005009a231400d802d003a019415e8caa803b183c692401b8746038a008c011005a0e8c132801b010603d40308077011a168c0f4401b809a01c44604011874601340168e3d00e2230407a801080330994500401796e2240200ac2cf05422312009c0050c1e0bc2006c0051511002630080051212240c053808311ae1af432381e500b60d5c30f89fb0b1a240447a82a9070a168447f40058da6001485281bd002646ac5708485224e1aac00f84a9037100168d5801310c60024006873b292a12140878005089e005c2fc8901025a240a006c00d002600248d5886303ba23b405a9049021e1aac020896b0eda10dc086870f0d6a41fc42b801b12a90036009800d235601cc431810f03f21aac243400d801a1b4c26e849d090a002400991ab040e00142278017000a) (q (ReplayFast.packedGroup 2 0x774893844f01061b14a13810f264e2362002c00b001a000443180e5001100060058005002604743c7935b00da00048934003800623d2005c0a7001e002c02e88ed0106508c3b8878d010623fc05d83e0801f020c47687a711e9002e4768385002d001e027800b120900160038005009e003c132800a801f) (ReplayFast.packedGroup 0 0x2002c13280068003002c00086010e860bfc001800d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34045 : (runProg 6 (evenMask 217) (s34045,get4 s34045 0) p34045).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4217 := (m.poolC true [19, 37] [16] 0 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4219 := (m.poolC true [19, 37] [32] 0 0 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5903 := (m.poolC false [24] [30, 46] 1 0 (by decide))
  have Z5907 := (m.poolC false [27] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6121 := (m.poolC false [9, 27] [30] 0 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 40] [46] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 51] [46] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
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
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6705 := (m.poolC false [51, 57] [30] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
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
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h42 h76 h82 h84 h86 h88 h94 h99 h102 h104 h106 h124
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u35 := (R u99 Z1765 99)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4217 u20 20) u38 38) u84 84) u102 102)
  have u81 := (R (R (R (R Z4218 u20 20) u38 38) u84 84) u102 102)
  have u33 := (R (R (R (R Z4219 u20 20) u38 38) u84 84) u102 102)
  have u97 := (R (R (R (R Z4220 u20 20) u38 38) u84 84) u102 102)
  have u12 := (R (R (R (R (R Z4928 u20 20) u38 38) u76 76) u84 84) u102 102)
  have u60 := (R (R (R (R (R Z5283 u20 20) u38 38) u84 84) u102 102) u124 124)
  have u44 := (R u60 (R u42 (R u12 Z2258 12) 42) 60)
  have good : Claims4 f s34045 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3878,(R Z7800 u104 104),(R u1 Z4 1)⟩,⟨(R (R (R Z887 u17 17) u20 20) u22 22),Z5943,(R (R (R Z887 u17 17) u20 20) u22 22),(R (R (R Z887 u17 17) u20 20) u22 22)⟩,⟨(R Z2052 u38 38),(R Z6611 u44 44),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u60 Z2978 60),Z7133,(R u60 Z2978 60),(R u60 Z2978 60)⟩⟩,⟨⟨(R u1 Z211 1),Z5115,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1262,(R Z6104 u82 82),Z1262,Z1262⟩,⟨Z2345,Z6725,Z2345,Z2345⟩,⟨Z3217,(R Z7253 u82 82),Z3217,Z3217⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R (R Z5279 u20 20) u38 38) u84 84) u102 102),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u60 Z1398 60),(R (R Z6216 u44 44) u82 82),(R u60 Z1398 60),(R u60 Z1398 60)⟩,⟨(R u49 Z2543 49),Z6862,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3392,(R Z7461 u104 104),Z3392,Z3392⟩⟩,⟨⟨Z690,Z5651,Z690,Z690⟩,⟨(R (R Z1762 u97 97) u106 106),Z6442,(R (R Z1762 u97 97) u106 106),(R (R Z1762 u97 97) u106 106)⟩,⟨Z2753,(R Z7019 u104 104),Z2753,Z2753⟩,⟨Z3660,Z7674,Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4773 u20 20) u84 84),(R Z7830 u104 104),(R u1 Z38 1)⟩,⟨(R (R Z967 u81 81) u84 84),Z5998,(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u42 Z2142 42),(R Z6642 u104 104),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u63 Z3031 63),Z7160,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5161 u38 38) u102 102),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1292,Z6138,Z1292,Z1292⟩,⟨Z2384,(R (R Z6753 u82 82) u94 94),Z2384,Z2384⟩,⟨(R u127 Z3250 127),(R Z7280 u82 82),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z5422 u38 38) u102 102),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1456,Z6262,Z1456,Z1456⟩,⟨Z2594,Z6880,Z2594,Z2594⟩,⟨Z3460,(R (R Z7581 u94 94) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R Z720 u94 94),(R (R Z5721 u38 38) u102 102),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u99 (R Z1817 u97 97) 99),(R Z6495 u94 94),(R u99 (R Z1817 u97 97) 99),(R u99 (R Z1817 u97 97) 99)⟩,⟨(R u63 Z2814 63),(R Z7041 u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3708,(R Z7693 u94 94),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4863,Z7850,(R u1 Z89 1)⟩,⟨(R u88 (R u86 Z1118 86) 88),Z6023,(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2219,Z6671,Z2219,Z2219⟩,⟨(R u60 (R Z3097 u44 44) 60),(R Z7192 u82 82),(R u60 (R Z3097 u44 44) 60),(R u60 (R Z3097 u44 44) 60)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5224 u20 20) u84 84),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1308,Z6161,Z1308,Z1308⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6806,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3267 63),(R Z7338 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u12 Z568 12),Z5531,(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1513,Z6311,Z1513,Z1513⟩,⟨(R u60 Z2658 60),(R Z6905 u82 82),(R u60 Z2658 60),(R u60 Z2658 60)⟩,⟨Z3519,(R Z7626 u44 44),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z744 79),Z5780,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1864,(R Z6523 u94 94),Z1864,Z1864⟩,⟨Z2871,Z7067,Z2871,Z2871⟩,⟨Z3765,(R (R Z7723 u44 44) u94 94),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u12 Z159 12),(R (R Z5063 u20 20) u84 84),(R u12 Z159 12),(R u12 Z159 12)⟩,⟨Z1174,Z6070,Z1174,Z1174⟩,⟨Z2312,Z6695,Z2312,Z2312⟩,⟨Z3186,(R Z7232 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u88 Z391 88),(R (R Z5248 u20 20) u84 84),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1356,(R (R Z6191 u82 82) u94 94),Z1356,Z1356⟩,⟨(R u49 Z2509 49),(R Z6829 u94 94),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,Z7387,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z646 79),Z5576,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6406 u94 94),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),(R Z6977 u44 44),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3598,Z7649,Z3598,Z3598⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5815 u38 38) u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2002 u35 35),Z6554,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R u49 Z2930 49),Z7110,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3828,(R Z7754 u44 44),Z3828,Z3828⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3883,(R (R Z7818 u44 44) u104 104),(R u1 Z12 1)⟩,⟨Z934,Z5958,Z934,Z934⟩,⟨(R Z2056 u38 38),Z6618,(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨Z3009,(R Z7147 u44 44),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z226 65),Z5127,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1268,Z6112,Z1268,Z1268⟩,⟨Z2351,Z6736,Z2351,Z2351⟩,⟨(R Z3226 u94 94),(R (R Z7265 u82 82) u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z459,(R (R (R (R Z5284 u20 20) u38 38) u84 84) u102 102),Z459,Z459⟩,⟨(R u12 Z1406 12),(R Z6222 u82 82),(R u12 Z1406 12),(R u12 Z1406 12)⟩,⟨(R u49 Z2547 49),(R Z6866 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3397,(R Z7468 u104 104),Z3397,Z3397⟩⟩,⟨⟨Z695,(R (R Z5663 u38 38) u102 102),Z695,Z695⟩,⟨(R u99 Z1798 99),(R Z6452 u94 94),(R u99 Z1798 99),(R u99 Z1798 99)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7024,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3668,(R Z7678 u44 44),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4780 u20 20) u84 84),(R Z7834 u44 44),(R u1 Z42 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R Z6003 u104 104),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨(R u42 Z2146 42),(R Z6650 u104 104),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3061 127),(R Z7165 u44 44),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u86 Z276 86),Z5178,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1296,(R Z6143 u104 104),Z1296,Z1296⟩,⟨(R Z2397 u106 106),(R (R Z6759 u44 44) u82 82),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u127 Z3254 127),(R (R Z7285 u44 44) u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),Z5453,(R u15 (R u12 Z517 12) 15),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1493,Z6272,Z1493,Z1493⟩,⟨(R u113 Z2622 113),(R Z6884 u82 82),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3467,(R Z7587 u94 94),Z3467,Z3467⟩⟩,⟨⟨(R u15 Z726 15),Z5738,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1834,(R (R Z6506 u94 94) u104 104),Z1834,Z1834⟩,⟨(R u127 Z2837 127),(R (R Z7046 u82 82) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3724,(R (R Z7705 u94 94) u104 104),Z3724,Z3724⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4870 u38 38) u102 102),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1142,Z6031,Z1142,Z1142⟩,⟨(R u99 Z2230 99),(R Z6676 u44 44),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u63 Z3128 63),(R (R Z7197 u44 44) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5229 u20 20) u84 84),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1324,Z6166,Z1324,Z1324⟩,⟨(R Z2477 u44 44),Z6815,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u63 (R u60 Z3271 60) 63),(R (R Z7346 u94 94) u104 104),(R u63 (R u60 Z3271 60) 63),(R u63 (R u60 Z3271 60) 63)⟩⟩,⟨⟨(R (R u12 Z588 12) u44 44),Z5541,(R (R u12 Z588 12) u44 44),(R (R u12 Z588 12) u44 44)⟩,⟨(R Z1522 u22 22),(R Z6323 u104 104),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2679,(R Z6911 u82 82),Z2679,Z2679⟩,⟨Z3536,(R (R Z7636 u94 94) u104 104),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5792 u38 38) u102 102),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R (R Z1894 u33 33) u38 38),Z6538,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,⟨(R Z2884 u24 24),(R Z7075 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩,⟨Z3793,(R Z7729 u94 94),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R Z5069 u20 20) u84 84),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z6079,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2327,Z6702,Z2327,Z2327⟩,⟨Z3195,(R Z7237 u82 82),Z3195,Z3195⟩⟩,⟨⟨Z406,(R (R Z5257 u20 20) u84 84),Z406,Z406⟩,⟨Z1371,(R Z6196 u82 82),Z1371,Z1371⟩,⟨(R u49 Z2515 49),(R (R Z6834 u44 44) u94 94),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3325,Z7426,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z657 79),Z5583,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1629,Z6412,Z1629,Z1629⟩,⟨(R u49 Z2718 49),(R (R Z6985 u94 94) u104 104),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3614,Z7661,Z3614,Z3614⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5853,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z2027 u104 104),Z6559,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2946 113),Z7115,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3832,(R Z7759 u44 44),Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4755,(R Z7822 u104 104),(R u65 Z21 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z5963 u82 82),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨(R Z2109 u33 33),Z6626,(R Z2109 u33 33),(R Z2109 u33 33)⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7152 u104 104),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),Z5137,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1283 u81 81),Z6122,(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨Z2358,(R Z6741 u104 104),Z2358,Z2358⟩,⟨(R u63 Z3233 63),(R (R Z7272 u82 82) u104 104),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u42 (R u12 Z475 12) 42),(R (R Z5302 u20 20) u84 84),(R u42 (R u12 Z475 12) 42),(R u42 (R u12 Z475 12) 42)⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z6230 u82 82),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u49 Z2551 49),Z6871,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3437,(R Z7479 u44 44),Z3437,Z3437⟩⟩,⟨⟨Z704,(R (R Z5679 u38 38) u102 102),Z704,Z704⟩,⟨(R u99 Z1808 99),(R Z6467 u104 104),(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R u86 Z2783 86),(R Z7028 u44 44),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3690,Z7682,Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4816,Z7839,(R u65 Z62 65)⟩,⟨(R u86 Z1052 86),Z6008,(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u42 Z2156 42),(R Z6656 u44 44),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u60 Z3073 60),Z7170,(R u60 Z3073 60),(R u60 Z3073 60)⟩⟩,⟨⟨(R u86 Z287 86),(R (R Z5210 u20 20) u84 84),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1300,Z6148,Z1300,Z1300⟩,⟨Z2401,(R Z6774 u44 44),Z2401,Z2401⟩,⟨(R u127 Z3258 127),(R Z7291 u82 82),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5477 u38 38) u102 102),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u94 94),Z6283,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u113 Z2633 113),Z6893,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3493,Z7593,Z3493,Z3493⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z5755 u38 38) u102 102),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨(R u99 Z1847 99),(R (R Z6514 u44 44) u94 94),(R u99 Z1847 99),(R u99 Z1847 99)⟩,⟨(R u127 Z2847 127),(R Z7051 u82 82),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3756,(R (R (R Z7713 u44 44) u94 94) u104 104),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z127 65) 99),(R (R Z4875 u38 38) u102 102),(R u99 (R u65 Z127 65) 99),(R u99 (R u65 Z127 65) 99)⟩,⟨(R u88 Z1156 88),(R Z6036 u82 82),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R Z2289 u106 106) u124 124),(R Z6682 u44 44),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨(R u127 Z3154 127),(R Z7217 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z349,(R (R Z5235 u20 20) u84 84),Z349,Z349⟩,⟨(R (R Z1339 u82 82) u94 94),(R Z6172 u82 82),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨Z2493,Z6821,Z2493,Z2493⟩,⟨(R u127 Z3292 127),Z7356,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z618,Z5550,Z618,Z618⟩,⟨Z1553,Z6334,Z1553,Z1553⟩,⟨(R Z2696 u84 84),(R Z6916 u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3559,(R Z7640 u94 94),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5803 u38 38) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1912,(R Z6542 u104 104),Z1912,Z1912⟩,⟨(R u88 Z2898 88),(R Z7096 u94 94),(R u88 Z2898 88),(R u88 Z2898 88)⟩,⟨Z3810,Z7742,Z3810,Z3810⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z5102,(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z6086,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2331,Z6707,Z2331,Z2331⟩,⟨Z3199,(R (R Z7244 u82 82) u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z5265 u20 20) u84 84),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1381,(R (R Z6206 u82 82) u104 104),Z1381,Z1381⟩,⟨(R u113 Z2526 113),(R Z6838 u94 94),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,Z7432,Z3353,Z3353⟩⟩,⟨⟨Z669,(R (R Z5599 u38 38) u102 102),Z669,Z669⟩,⟨(R u88 Z1650 88),Z6426,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2732 113),Z6995,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3618,Z7665,Z3618,Z3618⟩⟩,⟨⟨(R u79 Z786 79),Z5879,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2038,Z6567,Z2038,Z2038⟩,⟨(R u113 Z2955 113),(R (R Z7121 u94 94) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3861,Z7763,Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z4769 u20 20) u84 84),(R (R Z7826 u44 44) u104 104),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z963,Z5982,Z963,Z963⟩,⟨(R (R Z2133 u97 97) u106 106),(R (R Z6635 u44 44) u104 104),(R (R Z2133 u97 97) u106 106),(R (R Z2133 u97 97) u106 106)⟩,⟨(R u63 (R u60 Z3019 60) 63),(R Z7156 u104 104),(R u63 (R u60 Z3019 60) 63),(R u63 (R u60 Z3019 60) 63)⟩⟩,⟨⟨Z247,(R (R Z5148 u38 38) u102 102),Z247,Z247⟩,⟨Z1288,(R Z6128 u94 94),Z1288,Z1288⟩,⟨(R u42 Z2367 42),Z6746,(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u63 Z3242 63),(R (R Z7276 u82 82) u104 104),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z5309 u20 20) u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),Z6242,(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2572 113),(R Z6875 u44 44),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3452,(R Z7571 u104 104),Z3452,Z3452⟩⟩,⟨⟨Z712,Z5712,Z712,Z712⟩,⟨(R u99 (R Z1812 u97 97) 99),Z6482,(R u99 (R Z1812 u97 97) 99),(R u99 (R Z1812 u97 97) 99)⟩,⟨(R u86 Z2794 86),Z7034,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3697,(R Z7689 u94 94),Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4837,(R Z7845 u44 44),(R u65 Z68 65)⟩,⟨(R Z1075 u81 81),Z6016,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R Z2212 u44 44),Z6663,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u60 Z3093 60),(R (R Z7177 u82 82) u94 94),(R u60 Z3093 60),(R u60 Z3093 60)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5218 u20 20) u84 84),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1304,Z6154,Z1304,Z1304⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6783,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3263 127),(R Z7332 u94 94),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z556 79),Z5518,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1506,Z6301,Z1506,Z1506⟩,⟨Z2647,Z6897,Z2647,Z2647⟩,⟨Z3500,(R Z7615 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z5760 u38 38) u102 102),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u99 Z1854 99),(R Z6519 u94 94),(R u99 Z1854 99),(R u99 Z1854 99)⟩,⟨Z2855,Z7058,Z2855,Z2855⟩,⟨Z3761,(R (R Z7717 u94 94) u104 104),Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z141,(R (R Z5059 u20 20) u84 84),Z141,Z141⟩,⟨(R u88 Z1162 88),Z6054,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R (R Z2293 u76 76) u124 124),(R Z6687 u44 44),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3165 127),(R Z7226 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R Z377 u24 24),(R (R Z5241 u20 20) u84 84),(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1345,(R Z6184 u82 82),Z1345,Z1345⟩,⟨(R Z2502 u104 104),Z6825,(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨(R u127 Z3299 127),(R (R Z7378 u44 44) u104 104),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z622 15),(R (R Z5555 u38 38) u102 102),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6343,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2700,Z6959,Z2700,Z2700⟩,⟨Z3575,(R Z7645 u104 104),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5808 u38 38) u102 102),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R (R Z1920 u97 97) u102 102),Z6548,(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z2912,Z7105,Z2912,Z2912⟩,⟨Z3816,(R Z7750 u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5106 u38 38) u102 102),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R Z1256 u17 17),Z6095,(R Z1256 u17 17),(R Z1256 u17 17)⟩,⟨Z2341,Z6719,Z2341,Z2341⟩,⟨Z3209,(R Z7249 u82 82),Z3209,Z3209⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z5273 u20 20) u84 84),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R Z6211 u82 82),Z1390,Z1390⟩,⟨(R u113 Z2534 113),Z6844,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3373,Z7445,Z3373,Z3373⟩⟩,⟨⟨Z683,(R (R Z5624 u38 38) u102 102),Z683,Z683⟩,⟨Z1754,Z6434,Z1754,Z1754⟩,⟨(R u113 Z2743 113),Z7015,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3633,(R Z7670 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z794 79),Z5915,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2048,(R Z6604 u104 104),Z2048,Z2048⟩,⟨Z2965,(R Z7127 u94 94),Z2965,Z2965⟩,⟨Z3868,Z7768,Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3879,(R Z7802 u104 104),(R u1 Z5 1)⟩,⟨(R (R Z888 u17 17) u20 20),Z5947,(R (R Z888 u17 17) u20 20),(R (R Z888 u17 17) u20 20)⟩,⟨(R Z2053 u38 38),(R Z6612 u44 44),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u60 (R u42 Z2981 42) 60),Z7134,(R u60 (R u42 Z2981 42) 60),(R u60 (R u42 Z2981 42) 60)⟩⟩,⟨⟨(R u1 Z213 1),Z5116,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1264,Z6106,Z1264,Z1264⟩,⟨Z2347,Z6730,Z2347,Z2347⟩,⟨Z3220,(R Z7254 u82 82),Z3220,Z3220⟩⟩,⟨⟨(R u65 Z450 65),(R (R (R (R Z5280 u20 20) u38 38) u84 84) u102 102),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u12 Z1400 12),(R Z6218 u82 82),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u49 Z2544 49),(R Z6863 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3393,(R Z7463 u44 44),Z3393,Z3393⟩⟩,⟨⟨Z691,(R (R Z5654 u38 38) u102 102),Z691,Z691⟩,⟨(R (R (R Z1763 u97 97) u102 102) u106 106),Z6443,(R (R (R Z1763 u97 97) u102 102) u106 106),(R (R (R Z1763 u97 97) u102 102) u106 106)⟩,⟨(R Z2774 u38 38),(R Z7020 u104 104),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3661,Z7675,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4774 u20 20) u84 84),(R Z7831 u104 104),(R u1 Z39 1)⟩,⟨(R Z969 u81 81),Z5999,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u42 Z2143 42),(R Z6643 u104 104),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u63 Z3037 63),Z7162,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5162 u38 38) u102 102),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1293,Z6139,Z1293,Z1293⟩,⟨Z2390,(R Z6754 u82 82),Z2390,Z2390⟩,⟨(R u127 Z3251 127),(R Z7282 u82 82),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z5427,(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1470,Z6264,Z1470,Z1470⟩,⟨(R u49 Z2598 49),Z6881,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3463,(R (R Z7583 u44 44) u94 94),Z3463,Z3463⟩⟩,⟨⟨(R Z721 u94 94),(R (R Z5722 u38 38) u102 102),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1818,(R Z6496 u94 94),Z1818,Z1818⟩,⟨(R u63 Z2815 63),(R (R Z7042 u82 82) u94 94),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3716,(R Z7694 u94 94),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4864,Z7852,(R u1 Z90 1)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),Z6026,(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨(R u99 Z2223 99),Z6672,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3124,(R Z7194 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z5225 u20 20) u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1311,Z6162,Z1311,Z1311⟩,⟨Z2454,(R Z6807 u94 94),Z2454,Z2454⟩,⟨(R u63 Z3268 63),Z7341,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z5533 u38 38) u102 102),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨Z1516,Z6312,Z1516,Z1516⟩,⟨(R u60 Z2661 60),(R (R Z6906 u82 82) u94 94),(R u60 Z2661 60),(R u60 Z2661 60)⟩,⟨Z3521,Z7629,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z745 79),Z5782,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1870 u104 104),(R Z6526 u94 94),(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2876,Z7070,Z2876,Z2876⟩,⟨Z3769,(R (R Z7724 u44 44) u94 94),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R (R Z5064 u20 20) u38 38) u84 84) u102 102),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1181,Z6071,Z1181,Z1181⟩,⟨Z2318,Z6696,Z2318,Z2318⟩,⟨Z3190,(R (R Z7233 u44 44) u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R (R Z5249 u20 20) u38 38) u84 84) u102 102),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1364,(R (R Z6192 u82 82) u94 94),Z1364,Z1364⟩,⟨(R u49 Z2510 49),(R Z6831 u94 94),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,Z7396,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z647 79),Z5577,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1606,(R Z6408 u94 94),Z1606,Z1606⟩,⟨(R u49 Z2712 49),Z6979,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3601,Z7650,Z3601,Z3601⟩⟩,⟨⟨(R u15 Z762 15),Z5827,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u99 Z2015 99),Z6555,(R u99 Z2015 99),(R u99 Z2015 99)⟩,⟨(R u49 Z2932 49),(R Z7111 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3829,Z7755,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z3885,(R Z7819 u104 104),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨Z935,Z5959,Z935,Z935⟩,⟨Z2083,Z6619,Z2083,Z2083⟩,⟨(R (R Z3012 u106 106) u124 124),Z7149,(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z5129 u38 38) u102 102),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1271,Z6118,Z1271,Z1271⟩,⟨Z2352,(R Z6737 u94 94),Z2352,Z2352⟩,⟨(R Z3227 u94 94),(R Z7266 u82 82),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u42 Z466 42),(R (R Z5288 u20 20) u84 84),(R u42 Z466 42),(R u42 Z466 42)⟩,⟨(R u60 (R u12 Z1410 12) 60),(R Z6223 u82 82),(R u60 (R u12 Z1410 12) 60),(R u60 (R u12 Z1410 12) 60)⟩,⟨(R u49 Z2548 49),(R Z6867 u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3399,(R (R Z7469 u44 44) u104 104),Z3399,Z3399⟩⟩,⟨⟨Z696,(R (R Z5674 u38 38) u102 102),Z696,Z696⟩,⟨(R u99 Z1799 99),Z6454,(R u99 Z1799 99),(R u99 Z1799 99)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7025,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3670,(R Z7679 u44 44),Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4783 u20 20) u84 84),(R Z7835 u44 44),(R u1 Z43 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z6004 u104 104),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u42 Z2153 42),(R Z6651 u104 104),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u127 Z3062 127),(R Z7166 u44 44),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u86 Z281 86),Z5184,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1297,(R Z6144 u104 104),Z1297,Z1297⟩,⟨(R Z2398 u102 102),(R Z6761 u82 82),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3255 127),(R (R Z7286 u44 44) u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z5463,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R Z1494 u94 94),(R Z6274 u44 44),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u113 (R u99 Z2623 99) 113),Z6889,(R u113 (R u99 Z2623 99) 113),(R u113 (R u99 Z2623 99) 113)⟩,⟨Z3488,Z7589,Z3488,Z3488⟩⟩,⟨⟨(R u15 Z727 15),Z5747,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1837,(R (R Z6507 u94 94) u104 104),Z1837,Z1837⟩,⟨(R u127 Z2840 127),(R Z7047 u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3735,(R (R Z7707 u44 44) u94 94),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4871 u38 38) u102 102),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1151 u24 24),Z6032,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u99 Z2235 99),(R Z6678 u44 44),(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u127 Z3151 127),(R Z7201 u82 82),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5231 u20 20) u84 84),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1330,Z6167,Z1330,Z1330⟩,⟨Z2478,Z6817,Z2478,Z2478⟩,⟨(R u63 Z3272 63),(R Z7350 u94 94),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R (R u12 Z589 12) u44 44),(R (R Z5542 u38 38) u102 102),(R (R u12 Z589 12) u44 44),(R (R u12 Z589 12) u44 44)⟩,⟨(R Z1524 u22 22),Z6326,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2685,(R (R Z6912 u44 44) u82 82),Z2685,Z2685⟩,⟨Z3543,(R Z7637 u94 94),Z3543,Z3543⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5793 u38 38) u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R (R Z1896 u33 33) u38 38),Z6539,(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,⟨Z2886,Z7080,Z2886,Z2886⟩,⟨Z3794,(R Z7730 u94 94),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z5070 u20 20) u84 84),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R Z6082 u44 44),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2328,Z6703,Z2328,Z2328⟩,⟨Z3196,(R (R Z7238 u82 82) u94 94),Z3196,Z3196⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z5258 u20 20) u84 84),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1375,(R Z6202 u82 82),Z1375,Z1375⟩,⟨(R u49 Z2518 49),(R Z6835 u94 94),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3326,(R Z7427 u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z658 79),Z5587,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R Z1630 u24 24),Z6418,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2719 49),(R (R Z6987 u44 44) u94 94),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3615,(R Z7662 u44 44),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z766 15),Z5856,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2035,Z6562,Z2035,Z2035⟩,⟨(R u113 Z2947 113),Z7116,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3854,(R Z7760 u44 44),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4758,(R (R Z7823 u44 44) u104 104),(R u65 Z24 65)⟩,⟨(R Z943 u17 17),(R Z5964 u82 82),(R Z943 u17 17),(R Z943 u17 17)⟩,⟨Z2121,(R Z6630 u104 104),Z2121,Z2121⟩,⟨(R Z3016 u106 106),(R (R Z7153 u44 44) u104 104),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z5139 u38 38) u102 102),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R Z1285 u81 81),Z6124,(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R u42 Z2360 42),Z6742,(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3235 63),(R (R (R Z7273 u44 44) u82 82) u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u42 Z478 42),(R (R Z5303 u20 20) u84 84),(R u42 Z478 42),(R u42 Z478 42)⟩,⟨(R (R Z1442 u84 84) u124 124),(R Z6231 u82 82),(R (R Z1442 u84 84) u124 124),(R (R Z1442 u84 84) u124 124)⟩,⟨(R u113 Z2568 113),Z6872,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3439,Z7487,Z3439,Z3439⟩⟩,⟨⟨Z706,Z5693,Z706,Z706⟩,⟨(R u99 Z1809 99),Z6470,(R u99 Z1809 99),(R u99 Z1809 99)⟩,⟨(R u86 Z2788 86),(R Z7029 u44 44),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3691,Z7684,Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4817 u38 38) u102 102),Z7840,(R u65 Z63 65)⟩,⟨(R u86 Z1053 86),(R Z6011 u44 44),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R u42 Z2159 42) u44 44),Z6658,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u60 Z3082 60),Z7171,(R u60 Z3082 60),(R u60 Z3082 60)⟩⟩,⟨⟨(R u86 Z290 86),(R (R Z5212 u20 20) u84 84),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1301,(R Z6150 u44 44),Z1301,Z1301⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6776,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3259 127),(R Z7292 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z550 79),Z5509,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1501,Z6286,Z1501,Z1501⟩,⟨(R u113 (R u99 Z2634 99) 113),(R Z6894 u104 104),(R u113 (R u99 Z2634 99) 113),(R u113 (R u99 Z2634 99) 113)⟩,⟨Z3495,Z7594,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z5756 u38 38) u102 102),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u99 Z1848 99),(R (R Z6515 u44 44) u94 94),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u127 Z2849 127),(R Z7052 u82 82),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3758,(R (R Z7714 u94 94) u104 104),Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4894,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u88 Z1158 88),Z6042,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R Z2290 u76 76) u106 106),(R Z6683 u44 44),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨(R u127 Z3162 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z353,(R (R Z5236 u20 20) u84 84),Z353,Z353⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z6174 u82 82),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨Z2496,(R Z6822 u104 104),Z2496,Z2496⟩,⟨(R u127 Z3293 127),(R Z7357 u44 44),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z619 15),(R (R Z5551 u38 38) u102 102),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6338,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R (R Z2697 u84 84) u124 124),Z6920,(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3561,(R Z7641 u94 94),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5804 u38 38) u102 102),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1913,(R Z6543 u104 104),Z1913,Z1913⟩,⟨(R u88 Z2900 88),Z7097,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3811,(R Z7743 u44 44),Z3811,Z3811⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z5103,(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨Z1235,Z6090,Z1235,Z1235⟩,⟨Z2338,Z6710,Z2338,Z2338⟩,⟨Z3200,(R (R Z7245 u82 82) u94 94),Z3200,Z3200⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5267 u20 20) u84 84),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,(R (R Z6207 u82 82) u104 104),Z1382,Z1382⟩,⟨(R u113 Z2527 113),(R Z6841 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R (R Z7437 u94 94) u104 104),Z3357,Z3357⟩⟩,⟨⟨Z671,Z5603,Z671,Z671⟩,⟨(R Z1655 u94 94),(R Z6430 u44 44),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2733 113),(R Z6996 u44 44),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3619,(R Z7667 u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u79 Z787 79),Z5883,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2039,Z6568,Z2039,Z2039⟩,⟨(R u113 Z2956 113),(R (R Z7123 u44 44) u94 94),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3863,Z7765,Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z4770 u20 20) u84 84),(R Z7827 u104 104),Z35⟩,⟨(R (R Z964 u81 81) u84 84),(R Z5986 u94 94),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R (R Z2134 u97 97) u106 106),(R (R Z6636 u44 44) u104 104),(R (R Z2134 u97 97) u106 106),(R (R Z2134 u97 97) u106 106)⟩,⟨(R u63 (R u60 Z3023 60) 63),(R Z7157 u104 104),(R u63 (R u60 Z3023 60) 63),(R u63 (R u60 Z3023 60) 63)⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z5157 u38 38) u102 102),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1289,Z6130,Z1289,Z1289⟩,⟨(R Z2372 u38 38),Z6747,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3247 63),(R (R Z7277 u82 82) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z5311 u20 20) u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),Z6246,(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2573 113),(R Z6876 u44 44),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3455,(R Z7573 u44 44),Z3455,Z3455⟩⟩,⟨⟨Z715,(R (R Z5717 u38 38) u102 102),Z715,Z715⟩,⟨(R u99 (R Z1813 u97 97) 99),Z6486,(R u99 (R Z1813 u97 97) 99),(R u99 (R Z1813 u97 97) 99)⟩,⟨(R u86 Z2797 86),Z7035,(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3701,(R (R Z7690 u94 94) u104 104),Z3701,Z3701⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4844,(R Z7846 u44 44),(R u65 Z70 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z6018,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R (R Z2214 u35 35) u44 44),Z6666,(R (R Z2214 u35 35) u44 44),(R (R Z2214 u35 35) u44 44)⟩,⟨(R u60 (R Z3094 u44 44) 60),(R (R Z7181 u82 82) u104 104),(R u60 (R Z3094 u44 44) 60),(R u60 (R Z3094 u44 44) 60)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5221 u20 20) u84 84),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1305,Z6155,Z1305,Z1305⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6785,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3264,Z7333,Z3264,Z3264⟩⟩,⟨⟨(R u79 Z557 79),Z5520,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1507,Z6302,Z1507,Z1507⟩,⟨(R u60 Z2652 60),Z6898,(R u60 Z2652 60),(R u60 Z2652 60)⟩,⟨Z3501,(R Z7617 u104 104),Z3501,Z3501⟩⟩,⟨⟨(R u15 Z741 15),Z5764,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1858,(R Z6520 u94 94),Z1858,Z1858⟩,⟨Z2859,(R Z7061 u104 104),Z2859,Z2859⟩,⟨Z3762,(R (R Z7718 u44 44) u94 94),Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z5060 u20 20) u84 84),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u88 Z1165 88),(R Z6058 u94 94),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z6688 u44 44),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3166 127),(R (R Z7227 u82 82) u94 94),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z5242 u20 20) u84 84),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1349,(R Z6186 u82 82),Z1349,Z1349⟩,⟨Z2503,Z6826,Z2503,Z2503⟩,⟨(R u127 Z3300 127),(R Z7380 u104 104),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z630 15),(R (R Z5556 u38 38) u102 102),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6346,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u49 Z2701 49),Z6972,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3577,Z7646,Z3577,Z3577⟩⟩,⟨⟨Z758,(R (R Z5810 u38 38) u102 102),Z758,Z758⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6550 u44 44),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨(R u49 Z2920 49),Z7106,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3817,(R Z7751 u104 104),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5109,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1257 u17 17),Z6098,(R Z1257 u17 17),(R Z1257 u17 17)⟩,⟨Z2342,(R Z6720 u94 94),Z2342,Z2342⟩,⟨Z3211,(R (R Z7250 u82 82) u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z5274 u20 20) u84 84),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1392,(R Z6212 u82 82),Z1392,Z1392⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),Z6847,(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,⟨Z3375,(R Z7446 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z685,Z5627,Z685,Z685⟩,⟨(R (R (R Z1759 u97 97) u102 102) u106 106),Z6436,(R (R (R Z1759 u97 97) u102 102) u106 106),(R (R (R Z1759 u97 97) u102 102) u106 106)⟩,⟨(R u113 Z2744 113),(R Z7016 u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3635,(R Z7671 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R Z810 u76 76),Z5931,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2049,Z6607,Z2049,Z2049⟩,⟨(R u60 Z2966 60),(R Z7130 u104 104),(R u60 Z2966 60),(R u60 Z2966 60)⟩,⟨Z3874,(R Z7797 u104 104),Z3874,Z3874⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3880,(R Z7810 u44 44),(R u1 Z8 1)⟩,⟨(R (R Z889 u17 17) u22 22),Z5954,(R (R Z889 u17 17) u22 22),(R (R Z889 u17 17) u22 22)⟩,⟨(R Z2054 u38 38),Z6615,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u42 Z2984 42),Z7136,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z5118 u38 38) u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1265,Z6108,Z1265,Z1265⟩,⟨Z2348,(R Z6731 u82 82),Z2348,Z2348⟩,⟨Z3224,(R Z7255 u82 82),Z3224,Z3224⟩⟩,⟨⟨(R u65 Z452 65),(R (R (R (R Z5281 u20 20) u38 38) u84 84) u102 102),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u60 Z1401 60),(R Z6219 u82 82),(R u60 Z1401 60),(R u60 Z1401 60)⟩,⟨(R u49 Z2545 49),(R (R Z6864 u44 44) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3394,Z7465,Z3394,Z3394⟩⟩,⟨⟨Z693,Z5659,Z693,Z693⟩,⟨(R u99 Z1796 99),Z6446,(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R Z2775 u22 22),(R Z7021 u104 104),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3663,Z7676,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R (R (R Z4775 u20 20) u38 38) u84 84) u102 102),(R Z7832 u104 104),(R u1 Z40 1)⟩,⟨Z1023,Z6000,Z1023,Z1023⟩,⟨(R u42 Z2144 42),(R Z6646 u104 104),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3056 127),(R Z7163 u44 44),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R Z5164 u38 38) u102 102),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1294,Z6140,Z1294,Z1294⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z6757 u82 82) u104 104),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u127 Z3252 127),(R (R Z7283 u44 44) u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z512,Z5430,Z512,Z512⟩,⟨Z1490,(R Z6266 u104 104),Z1490,Z1490⟩,⟨(R u49 Z2607 49),Z6882,(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3464,(R Z7584 u94 94),Z3464,Z3464⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z5724 u38 38) u102 102),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1830,(R Z6502 u94 94),Z1830,Z1830⟩,⟨(R u63 Z2826 63),(R Z7043 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3718,(R Z7695 u94 94),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4867,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1129,Z6027,Z1129,Z1129⟩,⟨(R u99 Z2224 99),(R Z6674 u44 44),(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨(R u63 Z3125 63),(R (R Z7195 u82 82) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R (R (R Z5226 u20 20) u38 38) u84 84) u102 102),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1317,Z6163,Z1317,Z1317⟩,⟨(R Z2475 u44 44),Z6808,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u63 (R u60 Z3269 60) 63),(R Z7343 u94 94),(R u63 (R u60 Z3269 60) 63),(R u63 (R u60 Z3269 60) 63)⟩⟩,⟨⟨(R u12 Z586 12),Z5538,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨Z1519,Z6318,Z1519,Z1519⟩,⟨(R u60 Z2664 60),(R Z6907 u82 82),(R u60 Z2664 60),(R u60 Z2664 60)⟩,⟨Z3522,(R Z7633 u94 94),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5790 u38 38) u102 102),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z6530 u94 94),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,⟨(R Z2881 u24 24),(R Z7071 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3773,(R (R Z7726 u44 44) u94 94),Z3773,Z3773⟩⟩⟩,⟨⟨⟨Z174,(R (R Z5065 u20 20) u84 84),Z174,Z174⟩,⟨(R u88 (R u86 Z1210 86) 88),(R Z6075 u104 104),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2321,Z6698,Z2321,Z2321⟩,⟨Z3192,(R Z7235 u82 82),Z3192,Z3192⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z5254 u20 20) u84 84),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1369,(R Z6194 u82 82),Z1369,Z1369⟩,⟨(R u49 Z2511 49),(R (R Z6832 u94 94) u104 104),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3322,(R Z7423 u94 94),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z648 79),Z5580,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1619,Z6410,Z1619,Z1619⟩,⟨(R u49 Z2713 49),Z6980,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3602,Z7651,Z3602,Z3602⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5828,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u99 Z2016 99),Z6556,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u113 Z2940 113),Z7112,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3830,Z7756,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3886,(R Z7820 u104 104),(R u65 Z19 65)⟩,⟨(R (R Z938 u17 17) u20 20),Z5960,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨(R u42 Z2084 42),Z6622,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R Z3013 u124 124),Z7150,(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨(R u65 Z232 65),Z5133,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1273,Z6120,Z1273,Z1273⟩,⟨(R u42 Z2354 42),Z6738,(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R Z3228 u94 94),(R (R Z7267 u44 44) u82 82),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u12 Z471 12),(R (R Z5289 u20 20) u84 84),(R u12 Z471 12),(R u12 Z471 12)⟩,⟨(R u60 (R u12 Z1413 12) 60),(R Z6226 u82 82),(R u60 (R u12 Z1413 12) 60),(R u60 (R u12 Z1413 12) 60)⟩,⟨(R u49 Z2549 49),(R Z6868 u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3432,(R Z7471 u104 104),Z3432,Z3432⟩⟩,⟨⟨Z697,(R (R Z5676 u38 38) u102 102),Z697,Z697⟩,⟨(R u99 Z1800 99),Z6462,(R u99 Z1800 99),(R u99 Z1800 99)⟩,⟨(R (R Z2779 u22 22) u38 38),Z7026,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3686,(R Z7680 u44 44),Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4804 u38 38) u102 102),(R Z7836 u44 44),(R u1 Z44 1)⟩,⟨(R (R Z1048 u17 17) u22 22),Z6006,(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u42 Z2154 42),(R Z6654 u44 44),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u127 Z3063 127),Z7167,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z284,Z5189,Z284,Z284⟩,⟨Z1298,Z6146,Z1298,Z1298⟩,⟨(R (R Z2399 u102 102) u106 106),(R Z6763 u82 82),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u127 Z3256 127),(R Z7289 u82 82),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z5464 u38 38) u102 102),(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R Z1495 u94 94),(R Z6276 u44 44),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u113 Z2624 113),(R Z6890 u94 94),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3489,(R Z7590 u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u15 Z730 15),Z5749,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1844 u44 44),(R Z6510 u94 94),(R Z1844 u44 44),(R Z1844 u44 44)⟩,⟨(R u127 Z2841 127),(R (R Z7048 u44 44) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3739,(R Z7709 u94 94),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z118 65) 99),(R (R Z4872 u38 38) u102 102),(R u99 (R u65 Z118 65) 99),(R u99 (R u65 Z118 65) 99)⟩,⟨(R Z1153 u24 24),(R Z6034 u82 82),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2238,(R Z6679 u44 44),Z2238,Z2238⟩,⟨(R u127 Z3152 127),(R Z7215 u82 82),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5232 u20 20) u84 84),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R (R Z1335 u82 82) u94 94),Z6168,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2479 u44 44),(R Z6818 u94 94),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u63 Z3273 63),(R Z7351 u94 94),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R (R u12 Z590 12) u44 44),Z5547,(R (R u12 Z590 12) u44 44),(R (R u12 Z590 12) u44 44)⟩,⟨(R Z1525 u22 22),(R Z6330 u44 44),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2694 u124 124),(R Z6914 u82 82),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3553,(R (R Z7638 u44 44) u94 94),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z5795 u38 38) u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1897 u33 33),Z6540,(R Z1897 u33 33),(R Z1897 u33 33)⟩,⟨(R u88 Z2889 88),Z7081,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3799,(R Z7731 u94 94),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z5072 u20 20) u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u88 (R u86 Z1223 86) 88),(R Z6083 u44 44),(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2329,Z6705,Z2329,Z2329⟩,⟨Z3197,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3197,Z3197⟩⟩,⟨⟨(R u1 Z415 1),(R (R (R (R Z5259 u20 20) u38 38) u84 84) u102 102),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1376,(R Z6203 u82 82),Z1376,Z1376⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),(R Z6836 u94 94),(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,⟨Z3351,(R Z7429 u44 44),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5589 u38 38) u102 102),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1631 u24 24),(R Z6422 u104 104),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2727 113),(R Z6989 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3616,Z7663,Z3616,Z3616⟩⟩,⟨⟨(R u15 Z767 15),Z5863,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2036,Z6563,Z2036,Z2036⟩,⟨(R u113 Z2952 113),Z7117,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3858,(R Z7761 u44 44),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4759 u38 38) u102 102),(R (R Z7824 u44 44) u104 104),(R u65 Z25 65)⟩,⟨Z960,Z5966,Z960,Z960⟩,⟨(R (R Z2130 u97 97) u106 106),(R Z6631 u104 104),(R (R Z2130 u97 97) u106 106),(R (R Z2130 u97 97) u106 106)⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7154 u104 104),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z5144,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1286 u81 81),(R Z6126 u94 94),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨(R u42 Z2361 42),(R Z6743 u44 44),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 Z3239 63),(R (R Z7274 u82 82) u104 104),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z491,(R (R Z5306 u20 20) u84 84),Z491,Z491⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z6232 u82 82),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R u113 Z2569 113),Z6873,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3446,(R Z7567 u94 94),Z3446,Z3446⟩⟩,⟨⟨Z708,Z5704,Z708,Z708⟩,⟨(R u99 Z1810 99),(R Z6474 u44 44),(R u99 Z1810 99),(R u99 Z1810 99)⟩,⟨Z2790,(R Z7030 u44 44),Z2790,Z2790⟩,⟨Z3694,Z7685,Z3694,Z3694⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4820,Z7841,(R u65 Z65 65)⟩,⟨(R u86 Z1057 86),(R Z6012 u44 44),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2189,Z6659,Z2189,Z2189⟩,⟨(R u60 Z3086 60),Z7172,(R u60 Z3086 60),(R u60 Z3086 60)⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R (R Z5213 u20 20) u38 38) u84 84) u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨Z1302,(R Z6151 u44 44),Z1302,Z1302⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6781,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3260 127),(R Z7296 u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z551 79),Z5510,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,Z6290,Z1503,Z1503⟩,⟨(R u113 Z2635 113),Z6895,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3496,Z7596,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5757 u38 38) u102 102),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u99 Z1852 99),(R (R Z6516 u44 44) u94 94),(R u99 Z1852 99),(R u99 Z1852 99)⟩,⟨(R u127 Z2850 127),Z7056,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3759,(R (R Z7715 u94 94) u104 104),Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z129 65) 99),Z4897,(R u99 (R u65 Z129 65) 99),(R u99 (R u65 Z129 65) 99)⟩,⟨(R u88 Z1159 88),Z6043,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z6684 u44 44),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3163 127),(R (R Z7222 u44 44) u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z366,(R (R Z5237 u20 20) u84 84),Z366,Z366⟩,⟨Z1341,(R Z6175 u82 82),Z1341,Z1341⟩,⟨Z2499,Z6823,Z2499,Z2499⟩,⟨(R u127 Z3294 127),Z7361,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z620 15),(R (R Z5553 u38 38) u102 102),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6339,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R (R Z2698 u84 84) u124 124),(R Z6927 u44 44),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3566,(R Z7642 u94 94),Z3566,Z3566⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5806 u38 38) u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R (R Z1918 u97 97) u102 102),Z6546,(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨(R u88 Z2903 88),(R Z7100 u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩,⟨Z3813,(R Z7748 u104 104),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z194,Z5104,Z194,Z194⟩,⟨Z1247,Z6091,Z1247,Z1247⟩,⟨Z2339,Z6713,Z2339,Z2339⟩,⟨Z3201,(R (R Z7246 u82 82) u94 94),Z3201,Z3201⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R (R Z5268 u20 20) u38 38) u84 84) u102 102),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R (R Z6208 u82 82) u104 104),Z1388,Z1388⟩,⟨(R u113 Z2530 113),Z6842,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3359,(R (R Z7439 u44 44) u94 94),Z3359,Z3359⟩⟩,⟨⟨Z679,Z5607,Z679,Z679⟩,⟨Z1712,(R Z6431 u44 44),Z1712,Z1712⟩,⟨(R u113 Z2738 113),Z7000,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3620,(R (R Z7668 u44 44) u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z788 79),Z5903,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2040,(R Z6602 u104 104),Z2040,Z2040⟩,⟨(R u113 Z2958 113),(R Z7125 u94 94),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3864,Z7766,Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z4771 u20 20) u84 84),(R Z7828 u104 104),(R u1 Z36 1)⟩,⟨(R (R Z965 u81 81) u84 84),Z5990,(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R Z2135 u97 97),(R Z6639 u104 104),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨(R u63 (R u60 Z3024 60) 63),(R Z7158 u44 44),(R u63 (R u60 Z3024 60) 63),(R u63 (R u60 Z3024 60) 63)⟩⟩,⟨⟨(R Z269 u38 38),(R (R Z5159 u38 38) u102 102),(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1290,Z6131,Z1290,Z1290⟩,⟨Z2377,(R Z6751 u82 82),Z2377,Z2377⟩,⟨(R u127 Z3248 127),(R (R Z7278 u44 44) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z5418,(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1447,Z6254,Z1447,Z1447⟩,⟨(R u113 Z2575 113),(R Z6877 u44 44),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3456,Z7577,Z3456,Z3456⟩⟩,⟨⟨(R Z718 u94 94),(R (R Z5719 u38 38) u102 102),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u99 (R Z1814 u97 97) 99),Z6490,(R u99 (R Z1814 u97 97) 99),(R u99 (R Z1814 u97 97) 99)⟩,⟨(R Z2800 u102 102),Z7036,(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3704,(R Z7691 u94 94),Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z4850 u38 38) u102 102),(R Z7847 u44 44),(R Z87 u82 82)⟩,⟨(R u88 (R u86 Z1106 86) 88),Z6019,(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u99 Z2217 99),Z6667,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨(R u60 (R Z3095 u44 44) 60),(R Z7186 u82 82),(R u60 (R Z3095 u44 44) 60),(R u60 (R Z3095 u44 44) 60)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5222 u20 20) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1306,Z6156,Z1306,Z1306⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6786 u104 104),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 (R u60 Z3265 60) 63),Z7335,(R u63 (R u60 Z3265 60) 63),(R u63 (R u60 Z3265 60) 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5523 u38 38) u102 102),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1510,(R Z6306 u94 94),Z1510,Z1510⟩,⟨Z2653,Z6899,Z2653,Z2653⟩,⟨Z3505,Z7619,Z3505,Z3505⟩⟩,⟨⟨(R u79 Z742 79),Z5775,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1859,(R Z6521 u94 94),Z1859,Z1859⟩,⟨Z2860,Z7062,Z2860,Z2860⟩,⟨Z3763,(R Z7719 u94 94),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z148,(R (R Z5061 u20 20) u84 84),Z148,Z148⟩,⟨Z1167,Z6062,Z1167,Z1167⟩,⟨Z2295,Z6691,Z2295,Z2295⟩,⟨Z3175,(R Z7228 u82 82),Z3175,Z3175⟩⟩,⟨⟨(R u88 Z382 88),(R (R Z5243 u20 20) u84 84),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1350,(R Z6188 u82 82),Z1350,Z1350⟩,⟨(R Z2504 u104 104),Z6827,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R Z3316 u124 124),(R Z7381 u104 104),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨Z643,(R (R Z5558 u38 38) u102 102),Z643,Z643⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6402,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2705 49),Z6974,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3579,(R Z7647 u44 44),Z3579,Z3579⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z5811 u38 38) u102 102),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R Z1923 u97 97),(R Z6551 u44 44),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨(R u49 Z2921 49),(R Z7107 u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3823,(R Z7752 u104 104),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z5111,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1259 u17 17),(R Z6102 u82 82),(R Z1259 u17 17),(R Z1259 u17 17)⟩,⟨Z2343,Z6721,Z2343,Z2343⟩,⟨Z3214,(R Z7251 u82 82),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z5276 u20 20) u84 84),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1393,(R (R Z6214 u44 44) u82 82),Z1393,Z1393⟩,⟨Z2541,(R Z6856 u104 104),Z2541,Z2541⟩,⟨Z3378,(R Z7448 u44 44),Z3378,Z3378⟩⟩,⟨⟨Z688,Z5640,Z688,Z688⟩,⟨(R (R (R Z1760 u97 97) u102 102) u106 106),Z6438,(R (R (R Z1760 u97 97) u102 102) u106 106),(R (R (R Z1760 u97 97) u102 102) u106 106)⟩,⟨(R u113 Z2745 113),(R (R Z7017 u44 44) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3639,(R Z7672 u104 104),Z3639,Z3639⟩⟩,⟨⟨(R (R (R Z885 u17 17) u20 20) u22 22),(R Z5935 u44 44),(R (R (R Z885 u17 17) u20 20) u22 22),(R (R (R Z885 u17 17) u20 20) u22 22)⟩,⟨Z2050,Z6608,Z2050,Z2050⟩,⟨(R u42 Z2971 42),Z7131,(R u42 Z2971 42),(R u42 Z2971 42)⟩,⟨Z3875,(R (R Z7798 u44 44) u104 104),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3881,Z7816,(R u1 Z9 1)⟩,⟨Z917,Z5955,Z917,Z917⟩,⟨Z2055,Z6616,Z2055,Z2055⟩,⟨Z2998,(R Z7145 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u65 Z225 65),Z5122,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1267,Z6110,Z1267,Z1267⟩,⟨(R u42 Z2349 42),Z6735,(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R Z3225 u94 94),(R Z7256 u82 82),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z455,(R (R (R (R Z5282 u20 20) u38 38) u84 84) u102 102),Z455,Z455⟩,⟨(R u60 (R u12 Z1404 12) 60),(R Z6220 u82 82),(R u60 (R u12 Z1404 12) 60),(R u60 (R u12 Z1404 12) 60)⟩,⟨(R u49 Z2546 49),(R Z6865 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,Z7467,Z3395,Z3395⟩⟩,⟨⟨Z694,Z5662,Z694,Z694⟩,⟨(R u99 Z1797 99),(R Z6450 u94 94),(R u99 Z1797 99),(R u99 Z1797 99)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7022 u44 44),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3665,Z7677,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4776 u20 20) u84 84),(R Z7833 u44 44),(R u1 Z41 1)⟩,⟨(R (R Z1044 u17 17) u22 22),(R Z6002 u104 104),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R u42 Z2145 42),(R Z6647 u104 104),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3057 127),(R Z7164 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z275,Z5167,Z275,Z275⟩,⟨Z1295,(R Z6142 u104 104),Z1295,Z1295⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z6758 u82 82),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u127 Z3253 127),(R (R Z7284 u44 44) u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),Z5442,(R u15 (R u12 Z513 12) 15),(R u15 (R u12 Z513 12) 15)⟩,⟨Z1491,Z6270,Z1491,Z1491⟩,⟨(R u113 Z2621 113),Z6883,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3465,(R Z7585 u94 94),Z3465,Z3465⟩⟩,⟨⟨(R Z723 u94 94),Z5727,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1831,(R Z6503 u94 94),Z1831,Z1831⟩,⟨(R u127 Z2834 127),(R Z7045 u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3719,(R Z7696 u94 94),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4868 u38 38) u102 102),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1141,Z6030,Z1141,Z1141⟩,⟨(R u99 Z2229 99),(R Z6675 u44 44),(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R u63 Z3127 63),(R Z7196 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5227 u20 20) u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1318,Z6164,Z1318,Z1318⟩,⟨(R Z2476 u44 44),(R Z6811 u104 104),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u63 (R u60 Z3270 60) 63),(R Z7345 u94 94),(R u63 (R u60 Z3270 60) 63),(R u63 (R u60 Z3270 60) 63)⟩⟩,⟨⟨(R (R u12 Z587 12) u44 44),Z5539,(R (R u12 Z587 12) u44 44),(R (R u12 Z587 12) u44 44)⟩,⟨(R Z1521 u22 22),(R Z6322 u104 104),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R Z2670 u20 20),(R (R Z6910 u82 82) u104 104),(R Z2670 u20 20),(R Z2670 u20 20)⟩,⟨Z3524,(R Z7635 u94 94),Z3524,Z3524⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5791 u38 38) u102 102),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R (R Z1893 u33 33) u38 38),(R Z6532 u94 94),(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,⟨(R Z2883 u24 24),Z7074,(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3774,(R Z7727 u94 94),Z3774,Z3774⟩⟩⟩,⟨⟨⟨Z180,(R (R Z5068 u20 20) u84 84),Z180,Z180⟩,⟨(R u88 (R u86 Z1211 86) 88),Z6078,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2326,Z6700,Z2326,Z2326⟩,⟨Z3194,(R Z7236 u82 82),Z3194,Z3194⟩⟩,⟨⟨(R Z401 u104 104),(R (R Z5255 u20 20) u84 84),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1370,(R Z6195 u82 82),Z1370,Z1370⟩,⟨(R u49 Z2514 49),(R Z6833 u94 94),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3324,Z7424,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z656 79),Z5581,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1627 u24 24),Z6411,(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u49 Z2717 49),Z6981,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3613,(R Z7660 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5831,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u99 Z2022 99),Z6558,(R u99 Z2022 99),(R u99 Z2022 99)⟩,⟨(R u113 Z2943 113),(R Z7113 u44 44),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3831,Z7758,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4751 u20 20) u84 84),(R Z7821 u104 104),(R u65 Z20 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z5962 u82 82),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨(R u42 Z2086 42),Z6623,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R (R Z3014 u106 106) u124 124),Z7151,(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z233 65),Z5134,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1282 u81 81),Z6121,(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R u42 Z2355 42),Z6740,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R Z3229 u94 94),(R Z7271 u82 82),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u42 (R u12 Z472 12) 42),(R (R Z5298 u20 20) u84 84),(R u42 (R u12 Z472 12) 42),(R u42 (R u12 Z472 12) 42)⟩,⟨Z1421,(R Z6227 u82 82),Z1421,Z1421⟩,⟨(R u49 Z2550 49),Z6870,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3434,(R Z7473 u104 104),Z3434,Z3434⟩⟩,⟨⟨Z702,(R (R Z5677 u38 38) u102 102),Z702,Z702⟩,⟨(R u99 Z1801 99),(R Z6466 u104 104),(R u99 Z1801 99),(R u99 Z1801 99)⟩,⟨Z2781,(R Z7027 u44 44),Z2781,Z2781⟩,⟨Z3689,(R Z7681 u44 44),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4815,Z7837,(R u1 Z45 1)⟩,⟨(R u86 Z1051 86),Z6007,(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u42 Z2155 42),(R Z6655 u44 44),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R Z3068 u124 124),Z7169,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨(R u86 Z285 86),(R (R Z5208 u20 20) u84 84),(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1299,Z6147,Z1299,Z1299⟩,⟨(R (R Z2400 u102 102) u106 106),Z6767,(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u127 Z3257 127),(R Z7290 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z5473 u38 38) u102 102),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1496 u94 94),Z6282,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u113 (R u99 Z2632 99) 113),Z6891,(R u113 (R u99 Z2632 99) 113),(R u113 (R u99 Z2632 99) 113)⟩,⟨Z3491,(R Z7592 u44 44),Z3491,Z3491⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5753 u38 38) u102 102),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u99 Z1846 99),(R Z6511 u94 94),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u127 Z2846 127),(R Z7050 u82 82),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3746,(R (R Z7712 u94 94) u104 104),Z3746,Z3746⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4873 u38 38) u102 102),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1154 u24 24),(R Z6035 u82 82),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2273,(R Z6680 u44 44),Z2273,Z2273⟩,⟨(R u127 Z3153 127),(R (R Z7216 u82 82) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5234 u20 20) u84 84),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R (R Z1336 u82 82) u94 94),(R Z6170 u82 82),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨Z2492,Z6819,Z2492,Z2492⟩,⟨(R u63 Z3274 63),(R Z7355 u104 104),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R (R u12 Z591 12) u44 44),Z5548,(R (R u12 Z591 12) u44 44),(R (R u12 Z591 12) u44 44)⟩,⟨(R Z1526 u22 22),(R Z6331 u44 44),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R (R Z2695 u84 84) u124 124),(R Z6915 u82 82),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3557,(R Z7639 u94 94),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5802 u38 38) u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R Z6541 u104 104),Z1911,Z1911⟩,⟨(R u88 Z2892 88),Z7095,(R u88 Z2892 88),(R u88 Z2892 88)⟩,⟨Z3800,(R Z7741 u104 104),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z5091,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z6084 u44 44),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2330,Z6706,Z2330,Z2330⟩,⟨Z3198,(R (R (R Z7243 u44 44) u82 82) u94 94),Z3198,Z3198⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5264 u20 20) u84 84),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1377,(R Z6204 u82 82),Z1377,Z1377⟩,⟨(R u113 Z2525 113),(R Z6837 u94 94),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,Z7431,Z3352,Z3352⟩⟩,⟨⟨(R u79 Z660 79),Z5597,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u88 Z1649 88),(R Z6423 u104 104),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2731 113),(R Z6994 u104 104),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3617,Z7664,Z3617,Z3617⟩⟩,⟨⟨(R u15 Z768 15),Z5867,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2037,Z6566,Z2037,Z2037⟩,⟨(R u113 Z2953 113),(R Z7118 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3860,(R Z7762 u44 44),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4763,(R (R Z7825 u44 44) u104 104),(R u65 Z28 65)⟩,⟨Z961,Z5978,Z961,Z961⟩,⟨(R (R Z2131 u97 97) u106 106),(R Z6632 u104 104),(R (R Z2131 u97 97) u106 106),(R (R Z2131 u97 97) u106 106)⟩,⟨Z3018,(R Z7155 u104 104),Z3018,Z3018⟩⟩,⟨⟨Z244,Z5147,Z244,Z244⟩,⟨(R Z1287 u81 81),(R Z6127 u94 94),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2364,Z6745,Z2364,Z2364⟩,⟨(R u63 Z3241 63),(R (R Z7275 u82 82) u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z502,(R (R Z5307 u20 20) u84 84),Z502,Z502⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),Z6234,(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨(R u113 Z2570 113),(R Z6874 u44 44),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3451,Z7568,Z3451,Z3451⟩⟩,⟨⟨Z710,(R (R Z5708 u38 38) u102 102),Z710,Z710⟩,⟨(R u99 Z1811 99),(R Z6476 u44 44),(R u99 Z1811 99),(R u99 Z1811 99)⟩,⟨(R u86 Z2792 86),Z7031,(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3696,Z7686,Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4822,(R Z7843 u44 44),(R u65 Z66 65)⟩,⟨(R u86 Z1058 86),Z6015,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R (R Z2211 u35 35) u44 44),Z6660,(R (R Z2211 u35 35) u44 44),(R (R Z2211 u35 35) u44 44)⟩,⟨(R u60 (R Z3092 u44 44) 60),(R Z7176 u82 82),(R u60 (R Z3092 u44 44) 60),(R u60 (R Z3092 u44 44) 60)⟩⟩,⟨⟨Z300,(R (R Z5214 u20 20) u84 84),Z300,Z300⟩,⟨Z1303,(R Z6152 u44 44),Z1303,Z1303⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6782 u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3261 127),Z7299,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5512 u38 38) u102 102),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1504,Z6298,Z1504,Z1504⟩,⟨(R u113 (R u99 Z2636 99) 113),(R Z6896 u44 44),(R u113 (R u99 Z2636 99) 113),(R u113 (R u99 Z2636 99) 113)⟩,⟨Z3498,(R (R Z7613 u44 44) u104 104),Z3498,Z3498⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5758 u38 38) u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u99 Z1853 99),(R Z6518 u94 94),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u127 Z2852 127),(R Z7057 u94 94),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3760,(R (R Z7716 u94 94) u104 104),Z3760,Z3760⟩⟩⟩,⟨⟨⟨(R u99 (R u65 Z130 65) 99),(R (R Z5058 u20 20) u84 84),(R u99 (R u65 Z130 65) 99),(R u99 (R u65 Z130 65) 99)⟩,⟨(R u88 Z1161 88),Z6050,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R Z6686 u44 44),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3164 127),(R Z7223 u82 82),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z374 u24 24),(R (R (R (R Z5238 u20 20) u38 38) u84 84) u102 102),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1343,(R Z6182 u82 82),Z1343,Z1343⟩,⟨(R Z2501 u104 104),(R Z6824 u44 44),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨(R u127 Z3298 127),(R Z7377 u104 104),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5554 u38 38) u102 102),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6342,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R (R Z2699 u84 84) u124 124),Z6936,(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3572,Z7644,Z3572,Z3572⟩⟩,⟨⟨(R u79 Z755 79),(R (R Z5807 u38 38) u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R (R Z1919 u97 97) u102 102),Z6547,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨(R Z2906 u104 104),(R Z7102 u44 44),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3814,(R (R Z7749 u44 44) u104 104),Z3814,Z3814⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z5105,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1248,Z6094,Z1248,Z1248⟩,⟨Z2340,(R Z6714 u82 82),Z2340,Z2340⟩,⟨Z3208,(R (R Z7247 u82 82) u94 94),Z3208,Z3208⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z5269 u20 20) u84 84),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,(R Z6210 u82 82),Z1389,Z1389⟩,⟨(R u113 Z2531 113),(R Z6843 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R Z7441 u94 94),Z3372,Z3372⟩⟩,⟨⟨Z680,(R (R Z5608 u38 38) u102 102),Z680,Z680⟩,⟨(R (R Z1735 u33 33) u38 38),(R Z6432 u44 44),(R (R Z1735 u33 33) u38 38),(R (R Z1735 u33 33) u38 38)⟩,⟨(R u113 Z2739 113),(R Z7011 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3632,(R Z7669 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z793 79),Z5907,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2047,(R Z6603 u104 104),Z2047,Z2047⟩,⟨Z2961,(R Z7126 u94 94),Z2961,Z2961⟩,⟨Z3866,Z7767,Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z4772 u20 20) u84 84),(R Z7829 u104 104),(R u1 Z37 1)⟩,⟨(R (R Z966 u81 81) u84 84),Z5991,(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u42 Z2141 42),(R Z6640 u104 104),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u63 (R u60 Z3025 60) 63),Z7159,(R u63 (R u60 Z3025 60) 63),(R u63 (R u60 Z3025 60) 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5160 u38 38) u102 102),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1291,Z6132,Z1291,Z1291⟩,⟨Z2378,(R Z6752 u82 82),Z2378,Z2378⟩,⟨(R u127 Z3249 127),(R Z7279 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z5420,(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1452,Z6256,Z1452,Z1452⟩,⟨(R Z2593 u82 82),Z6878,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3458,(R Z7578 u94 94),Z3458,Z3458⟩⟩,⟨⟨Z719,(R (R Z5720 u38 38) u102 102),Z719,Z719⟩,⟨(R u99 (R Z1815 u97 97) 99),(R Z6494 u94 94),(R u99 (R Z1815 u97 97) 99),(R u99 (R Z1815 u97 97) 99)⟩,⟨Z2806,(R Z7040 u82 82),Z2806,Z2806⟩,⟨Z3706,(R (R Z7692 u44 44) u94 94),Z3706,Z3706⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4859 u38 38) u102 102),(R Z7848 u44 44),Z88⟩,⟨(R u86 Z1112 86),Z6022,(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2218,Z6670,Z2218,Z2218⟩,⟨(R u60 (R Z3096 u44 44) 60),(R Z7190 u82 82),(R u60 (R Z3096 u44 44) 60),(R u60 (R Z3096 u44 44) 60)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z5223 u20 20) u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1307,Z6159,Z1307,Z1307⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6790,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3266 63),(R Z7336 u104 104),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u12 Z567 12),Z5528,(R u12 Z567 12),(R u12 Z567 12)⟩,⟨Z1512,Z6310,Z1512,Z1512⟩,⟨(R u60 Z2655 60),Z6900,(R u60 Z2655 60),(R u60 Z2655 60)⟩,⟨Z3517,(R Z7623 u44 44),Z3517,Z3517⟩⟩,⟨⟨(R u79 Z743 79),Z5779,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1860,(R Z6522 u94 94),Z1860,Z1860⟩,⟨Z2870,Z7066,Z2870,Z2870⟩,⟨Z3764,(R Z7720 u94 94),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z5062 u20 20) u84 84),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1168,Z6063,Z1168,Z1168⟩,⟨Z2300,Z6694,Z2300,Z2300⟩,⟨Z3177,(R (R Z7231 u82 82) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u88 Z385 88),(R (R Z5247 u20 20) u84 84),(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1355,(R (R Z6190 u82 82) u94 94),Z1355,Z1355⟩,⟨(R Z2505 u104 104),Z6828,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3317,(R Z7382 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z645 79),Z5572,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z6404,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6975 u104 104),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3589,Z7648,Z3589,Z3589⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z5813 u38 38) u102 102),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1977,(R Z6552 u44 44),Z1977,Z1977⟩,⟨(R u49 Z2927 49),Z7108,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3826,(R Z7753 u104 104),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z5114,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1260 u17 17),(R Z6103 u82 82),(R Z1260 u17 17),(R Z1260 u17 17)⟩,⟨Z2344,(R Z6724 u104 104),Z2344,Z2344⟩,⟨Z3215,(R (R Z7252 u44 44) u82 82),Z3215,Z3215⟩⟩,⟨⟨(R u65 Z447 65),(R (R (R (R Z5277 u20 20) u38 38) u84 84) u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1394,(R (R Z6215 u44 44) u82 82),Z1394,Z1394⟩,⟨(R u49 Z2542 49),Z6860,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3380,Z7450,Z3380,Z3380⟩⟩,⟨⟨Z689,Z5644,Z689,Z689⟩,⟨(R (R Z1761 u97 97) u102 102),Z6439,(R (R Z1761 u97 97) u102 102),(R (R Z1761 u97 97) u102 102)⟩,⟨Z2750,(R Z7018 u104 104),Z2750,Z2750⟩,⟨Z3641,(R Z7673 u44 44),Z3641,Z3641⟩⟩,⟨⟨(R (R (R Z886 u17 17) u20 20) u22 22),Z5939,(R (R (R Z886 u17 17) u20 20) u22 22),(R (R (R Z886 u17 17) u20 20) u22 22)⟩,⟨(R Z2051 u38 38),(R Z6610 u44 44),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R u60 (R u42 Z2977 42) 60),(R Z7132 u44 44),(R u60 (R u42 Z2977 42) 60),(R u60 (R u42 Z2977 42) 60)⟩,⟨Z3876,(R Z7799 u104 104),Z3876,Z3876⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34045 ok34045)
