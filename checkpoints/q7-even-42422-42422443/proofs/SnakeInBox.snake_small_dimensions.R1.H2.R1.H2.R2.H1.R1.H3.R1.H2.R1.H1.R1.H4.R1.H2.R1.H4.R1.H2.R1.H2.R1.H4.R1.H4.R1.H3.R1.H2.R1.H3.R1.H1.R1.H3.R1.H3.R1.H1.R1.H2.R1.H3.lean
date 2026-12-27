import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1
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
private def s31635 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178841) (lf 972875381952970802) (lf 57349)) (node (lf 7046897703) (lf 131948912214051) (lf 7046897703) (lf 7046897703)) (node (lf 1728595) (lf 95665565368366) (lf 1728595) (lf 1728595)) (node (lf 1657395039200723048) (lf 990866690986704904) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 109960827576452) (lf 783715955024183312) (lf 1098993765584617532) (lf 109960827576452)) (node (lf 64325255864341) (lf 8264925050528321617936) (lf 64325255864341) (lf 64325255864341)) (node (lf 66526963769429) (lf 864793388674187322) (lf 66526963769429) (lf 66526963769429)) (node (lf 113643749955257345633878072) (lf 8117396136133673811988) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 83418980840614172431630340) (lf 927848736091652124) (lf 8117540285406610391122) (lf 83418980840614172431630340)) (node (lf 33539064422427) (lf 95663149137944) (lf 33539064422427) (lf 33539064422427)) (node (lf 138553297944732) (lf 9298167932724164952142) (lf 138553297944732) (lf 138553297944732)) (node (lf 8658034785) (lf 990889780730806308) (lf 8658034785) (lf 8658034785))) (node (node (lf 14832345243) (lf 1080963977066709046) (lf 14832345243) (lf 14832345243)) (node (lf 118211393167559) (lf 138546787581976) (lf 118211393167559) (lf 118211393167559)) (node (lf 16040927463) (lf 14967046232) (lf 16040927463) (lf 16040927463)) (node (lf 3457327) (lf 1098969576328478758) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1597575) (lf 3539297) (lf 990893079265771576) (lf 1597575)) (node (lf 61026049810471) (lf 1135024766928781398) (lf 61026049810471) (lf 61026049810471)) (node (lf 64327403610195) (lf 8855274923874838855732) (lf 64327403610195) (lf 64327403610195)) (node (lf 16577880243) (lf 8117477194329896861704) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973579) (lf 1008913528579162128) (lf 7969939303522319876164) (lf 1140973579)) (node (lf 1499191) (lf 8264979093723850162192) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 9298059838636526469184) (lf 1794139) (lf 1794139)) (node (lf 2072701) (lf 882786898073387028) (lf 2072701) (lf 2072701))) (node (node (lf 3691175955) (lf 810743601377476654) (lf 3691175955) (lf 3691175955)) (node (lf 35738221977629) (lf 1135006070465789976) (lf 35738221977629) (lf 35738221977629)) (node (lf 141302345474265) (lf 1008923972329013334) (lf 141302345474265) (lf 141302345474265)) (node (lf 3285391) (lf 118753161871396) (lf 3285391) (lf 3285391))) (node (node (lf 1319063) (lf 1008913531397734458) (lf 1319063) (lf 1319063)) (node (lf 57729259986953) (lf 837755298235498524) (lf 57729259986953) (lf 57729259986953)) (node (lf 8121098345) (lf 8559955857719852957704) (lf 8121098345) (lf 8121098345)) (node (lf 3506491) (lf 9002839861568947552294) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13221568645) (lf 3539313) (lf 12348915768) (lf 13221568645)) (node (lf 16174817425) (lf 131954482544752) (lf 16174817425) (lf 16174817425)) (node (lf 64327672045589) (lf 8855364995867386429492) (lf 64327672045589) (lf 64327672045589)) (node (lf 112434676557187077582258228) (lf 747678904554389524) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 149534722342920) (lf 107214866432024) (lf 127556637229126) (lf 149534722342920)) (node (lf 9076653869361651826838) (lf 8855364976076177129488) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 9298122889031309770816) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 140754468946164) (lf 8560235087493820203028) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 84628054252200188107210772) (lf 1080959579020197934) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 11806208975238779568160) (lf 963875879145439256) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1925351) (lf 9932890132) (lf 1925351) (lf 1925351)) (node (lf 3375385) (lf 990902974870536228) (lf 3375385) (lf 3375385))) (node (node (lf 6509830169) (lf 981891934036115520) (lf 6509830169) (lf 6509830169)) (node (lf 1044953874296258756) (lf 1008892084881096732) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 7181262891) (lf 747672307753074696) (lf 7181262891) (lf 7181262891)) (node (lf 3227973) (lf 111061815083046) (lf 3227973) (lf 3227973)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 107759387836476) (lf 7305658333200028598407)) (node (lf 8929061901273685835922) (lf 1080943082922508304) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8191327264458147414166) (lf 1008905280631341108) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798647) (lf 8117315071340380995604) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161207443) (lf 10939727896) (lf 1098989367538319434) (lf 14161207443)) (node (lf 3825639449) (lf 819740897712504856) (lf 3825639449) (lf 3825639449)) (node (lf 68725987057749) (lf 8265105225299742343240) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 945847186716147748) (lf 2105535) (lf 2105535))) (node (node (lf 14698111123) (lf 1080971125033140276) (lf 14698111123) (lf 14698111123)) (node (lf 1728707) (lf 119852807913496) (lf 1728707) (lf 1728707)) (node (lf 7852630117) (lf 1044940128856637490) (lf 7852630117) (lf 7852630117)) (node (lf 3522847) (lf 1098997064119549988) (lf 3522847) (lf 3522847))) (node (node (lf 3557072901) (lf 109964249989192) (lf 3557072901) (lf 3557072901)) (node (lf 7315480645) (lf 8264961095818015064110) (lf 7315480645) (lf 7315480645)) (node (lf 16175194347) (lf 1044909887320309768) (lf 16175194347) (lf 16175194347)) (node (lf 3457359) (lf 11945787434) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 155655) (lf 3391835) (lf 882803390747803698) (lf 155655)) (node (lf 7046733833) (lf 13087211604) (lf 7046733833) (lf 7046733833)) (node (lf 102157552558725185994768402) (lf 981880384332185646) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 140753663541480) (lf 7305793433487435923464) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 1269899) (lf 878301992559493136) (lf 1098999263142838332) (lf 1269899)) (node (lf 64324987297813) (lf 6715425569931664982032) (lf 64324987297813) (lf 64324987297813)) (node (lf 66526426865689) (lf 900822185693216826) (lf 66526426865689) (lf 66526426865689)) (node (lf 8389615675) (lf 9932603412) (lf 8389615675) (lf 8389615675))) (node (node (lf 99516339626117) (lf 963877533110681628) (lf 990907373990936658) (lf 99516339626117)) (node (lf 94905178124558541550600218) (lf 1080959575597105176) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 778327) (lf 117655797940308) (lf 778327) (lf 778327)) (node (lf 8657838145) (lf 101159096746020) (lf 8657838145) (lf 8657838145))) (node (node (lf 14832345237) (lf 1135007172595253302) (lf 14832345237) (lf 14832345237)) (node (lf 127008023109831) (lf 6862999529118679597084) (lf 127008023109831) (lf 127008023109831)) (node (lf 16040911047) (lf 884831) (lf 16040911047) (lf 16040911047)) (node (lf 3277107) (lf 7453286337776762372134) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1335443) (lf 3309923) (lf 107764488110136) (lf 1335443)) (node (lf 11142328850567594819598) (lf 1080983770423492698) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51132995624981) (lf 7600923348458071916596) (lf 51132995624981) (lf 51132995624981)) (node (lf 9224480056519836713138) (lf 127552476479496) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3154239499) (lf 89619862323216) (lf 9002956971651933814852) (lf 3154239499)) (node (lf 93696104730989123407757334) (lf 7600923328666862616592) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 104576584825608357357961242) (lf 8855365002464456196160) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329366077) (lf 7748542319452104507412) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642899) (lf 837765199141748782) (lf 14429642899) (lf 14429642899)) (node (lf 11658900736126696767540) (lf 1008906378532012056) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 9445746397716005191840) (lf 1080987063925211232) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3457287) (lf 134148203708452) (lf 3457287) (lf 3457287))) (node (node (lf 1564827) (lf 107214866939962) (lf 1564827) (lf 1564827)) (node (lf 57730333745161) (lf 7379562406379015110684) (lf 57730333745161) (lf 57730333745161)) (node (lf 132506789388489) (lf 801715503818375176) (lf 132506789388489) (lf 132506789388489)) (node (lf 3277117) (lf 972868784883204134) (lf 3277117) (lf 3277117)))) (node (node (node (lf 4764803079) (lf 3309941) (lf 9002956965054864048184) (lf 4764803079)) (node (lf 92484965266054652776169490) (lf 138551552344184) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1761367) (lf 981883680853753908) (lf 1761367) (lf 1761367)) (node (lf 139104664576181) (lf 882786895388770324) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 1187983) (lf 107215269134360) (lf 115462277578826) (lf 1187983)) (node (lf 3825655861) (lf 79172890951696) (lf 3825655861) (lf 3825655861)) (node (lf 1810525) (lf 9298140903429819285568) (lf 1810525) (lf 1810525)) (node (lf 140754468896988) (lf 972858890620960788) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 1269787) (lf 1135002774548742190) (lf 1269787) (lf 1269787)) (node (lf 11806492703664705568800) (lf 105561169854488) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990891) (lf 12818284580) (lf 1990891) (lf 1990891)) (node (lf 3490073) (lf 14496235556) (lf 3490073) (lf 3490073))) (node (node (lf 10805813393) (lf 1080969474624847936) (lf 10805813393) (lf 10805813393)) (node (lf 1044953874296258696) (lf 963856090218020892) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 8389501035) (lf 7231871349203642138632) (lf 8389501035) (lf 8389501035)) (node (lf 3162439) (lf 118758396592166) (lf 3162439) (lf 3162439)))) (node (node (node (lf 13745036271621) (lf 3539325) (lf 13556596796) (lf 13745036271621)) (node (lf 31339638579221) (lf 6862891436130552741904) (lf 31339638579221) (lf 31339638579221)) (node (lf 1777753) (lf 1135006070466347060) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 9932455956) (lf 16577781975) (lf 16577781975))) (node (node (lf 7748434236364146507923) (lf 783715955829489692) (lf 14093746258) (lf 7748434236364146507923)) (node (lf 8120705081) (lf 927827290380009496) (lf 8120705081) (lf 8120705081)) (node (lf 68725987057693) (lf 8855446071655795523656) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056383) (lf 91266713174052) (lf 2056383) (lf 2056383))) (node (node (lf 8043618171440365453450) (lf 1135014320561684532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 5704818693) (lf 138546787287064) (lf 5704818693) (lf 5704818693)) (node (lf 7852564517) (lf 945857083193573432) (lf 7852564517) (lf 7852564517)) (node (lf 3309861) (lf 1099005860212703268) (lf 3309861) (lf 3309861))) (node (node (lf 3691372583) (lf 981897981551394894) (lf 3691372583) (lf 3691372583)) (node (lf 182525104832580) (lf 864786794020339758) (lf 182525104832580) (lf 182525104832580)) (node (lf 16040943823) (lf 8560090965708674318344) (lf 16040943823) (lf 16040943823)) (node (lf 3195219) (lf 13153894442) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1106053) (lf 3539291) (lf 127555295051826) (lf 1106053)) (node (lf 1333122668064718856) (lf 981902379597906006) (lf 1333122668064718856) (lf 1333122668064718856)) (node (lf 120410953375891) (lf 1080959576134516782) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986896947) (lf 7969876220142187741192) (lf 7986896947) (lf 7986896947))) (node (node (lf 10537279627) (lf 878307490117713936) (lf 111063828348996) (lf 10537279627)) (node (lf 134702591025331) (lf 8264952072126085890064) (lf 134702591025331) (lf 134702591025331)) (node (lf 66526426767385) (lf 1135009369000935482) (lf 66526426767385) (lf 66526426767385)) (node (lf 16980599003) (lf 1044916484390223892) (lf 16980599003) (lf 16980599003))) (node (node (lf 98966046916740) (lf 1008892084880957468) (lf 9003002018643323879512) (lf 98966046916740)) (node (lf 1126004372998078618) (lf 864790088797028376) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1827031) (lf 1135026961187029076) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 972878680487821348) (lf 17248952545) (lf 17248952545))) (node (node (lf 270351) (lf 900827140340645946) (lf 270351) (lf 270351)) (node (lf 8486466154191170060422) (lf 810733700471226396) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15503777959) (lf 666607514057605128) (lf 15503777959) (lf 15503777959)) (node (lf 3408183) (lf 801732000385220646) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3260781) (lf 8560172056890246201400) (lf 1409359877)) (node (lf 131403384938639) (lf 1135026965952036954) (lf 131403384938639) (lf 131403384938639)) (node (lf 51133264076869) (lf 8855301945472603127860) (lf 51133264076869) (lf 51133264076869)) (node (lf 68727597867109) (lf 8117513223126915891208) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 11745222795) (lf 89620666875928) (lf 9002983993249698086980) (lf 11745222795)) (node (lf 101717107859607) (lf 8855301925681393827856) (lf 101717107859607) (lf 101717107859607)) (node (lf 121510733439131) (lf 981890277923520576) (lf 121510733439131) (lf 121510733439131)) (node (lf 114852675792889672658419772) (lf 115458653700116) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 963870385950048390) (lf 927848737299611694) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 516155) (lf 864793387331960856) (lf 516155) (lf 516155)) (node (lf 942181) (lf 860285394489851912) (lf 942181) (lf 942181)) (node (lf 3457297) (lf 972885277557686308) (lf 3457297) (lf 3457297))) (node (node (lf 8191210140627507527822) (lf 927847087293972544) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 110514274869385) (lf 8265006121918684200988) (lf 110514274869385) (lf 110514274869385)) (node (lf 128108541542600) (lf 909801896485879816) (lf 128108541542600) (lf 128108541542600)) (node (lf 3408193) (lf 1098969576328626214) (lf 3408193) (lf 3408193)))) (node (node (node (lf 10134560903) (lf 3408249) (lf 990893080339775544) (lf 10134560903)) (node (lf 100617462112403) (lf 819734300642705424) (lf 100617462112403) (lf 100617462112403)) (node (lf 103367511432038389123694614) (lf 1135006070466052148) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 138554908754100) (lf 990873288056274964) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 3422724115) (lf 117658683621400) (lf 13556875338) (lf 3422724115)) (node (lf 35737953558553) (lf 8265123208911926280208) (lf 35737953558553) (lf 35737953558553)) (node (lf 53332555816989) (lf 1080969471739166784) (lf 53332555816989) (lf 53332555816989)) (node (lf 1007735) (lf 9003001981259928535060) (lf 1007735) (lf 1007735))) (node (node (lf 3959644179) (lf 900827139937992756) (lf 3959644179) (lf 3959644179)) (node (lf 1597507) (lf 1008916274136809496) (lf 1597507) (lf 1597507)) (node (lf 1990819) (lf 127556167467044) (lf 1990819) (lf 1990819)) (node (lf 3473693) (lf 16375513124) (lf 3473693) (lf 3473693))) (node (node (lf 15101075617) (lf 107215269593152) (lf 15101075617) (lf 15101075617)) (node (lf 50033081278475) (lf 1080949680529866780) (lf 50033081278475) (lf 50033081278475)) (node (lf 13429788193594314408036) (lf 8117315064743311228936) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342663) (lf 134151559610406) (lf 3342663) (lf 3342663)))) (node (node (node (lf 40133852274697) (lf 3441023) (lf 1098989367538040892) (lf 40133852274697)) (node (lf 64325524299827) (lf 702640714760290320) (lf 64325524299827) (lf 64325524299827)) (node (lf 48934106603545) (lf 900819989085880374) (lf 48934106603545) (lf 48934106603545)) (node (lf 66528440295481) (lf 7969795161945964691476) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 29139004497941) (lf 878301993364799516) (lf 14496399448) (lf 29139004497941)) (node (lf 105565532897460) (lf 1080949679992307736) (lf 105565532897460) (lf 105565532897460)) (node (lf 8389369885) (lf 9298239987019668127816) (lf 8389369885) (lf 8389369885)) (node (lf 1958079) (lf 344100) (lf 1958079) (lf 1958079))) (node (node (lf 10478020867438799962132) (lf 878307492667850806) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1026930679425286276) (lf 1135024762163740696) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16443547845) (lf 13154115652) (lf 16443547845) (lf 16443547845)) (node (lf 3457321) (lf 91263491981350) (lf 3457321) (lf 3457321))) (node (node (lf 1035927981531652258) (lf 1135020366734786638) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 12322920488879339913230) (lf 900815591039369262) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040714415) (lf 7969822176946659196936) (lf 16040714415) (lf 16040714415)) (node (lf 3391829) (lf 15570108458) (lf 3391829) (lf 3391829))))) (node (node (node (node (lf 1597573) (lf 3440993) (lf 9002983983354093436978) (lf 1597573)) (node (lf 10994736881380318601250) (lf 1080981571400237142) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1089988771729391762) (lf 819754096281436212) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16846332147) (lf 7969885227341442498568) (lf 16846332147) (lf 16846332147))) (node (node (lf 1286289) (lf 963877532305375248) (lf 120959433146436) (lf 1286289)) (node (lf 134152768102578) (lf 8855256889685120040976) (lf 134152768102578) (lf 134152768102578)) (node (lf 15034163414) (lf 1135009369001230394) (lf 15034163414) (lf 15034163414)) (node (lf 16846250203) (lf 7748515297854340235284) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910035) (lf 89620667629596) (lf 1098999263142969436) (lf 1677910035)) (node (lf 68723839311931) (lf 963869282075574296) (lf 68723839311931) (lf 68723839311931)) (node (lf 12986944728738600517664) (lf 131949449314388) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3162371) (lf 1098979471933243428) (lf 3162371) (lf 3162371))) (node (node (lf 188431) (lf 963872585778118714) (lf 188431) (lf 188431)) (node (lf 57729259987013) (lf 810733702887145500) (lf 57729259987013) (lf 57729259987013)) (node (lf 7584161895) (lf 81372987424776) (lf 7584161895) (lf 7584161895)) (node (lf 3522871) (lf 101166210285606) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4630683653) (lf 3441009) (lf 115461069619256) (lf 4630683653)) (node (lf 1974447) (lf 123158389522528) (lf 1974447) (lf 1974447)) (node (lf 48933972254741) (lf 8265042163909842763828) (lf 48933972254741) (lf 48933972254741)) (node (lf 66528305913909) (lf 972852293551194120) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 13892968591) (lf 98966985670680) (lf 1044942872938086468) (lf 13892968591)) (node (lf 135801968418983) (lf 900799095949033488) (lf 135801968418983) (lf 135801968418983)) (node (lf 138003407855819) (lf 1135012667535818816) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792886373586534460) (lf 9932996628) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 48932092846101) (lf 981880387217866798) (lf 48932092846101) (lf 48932092846101)) (node (lf 1564859) (lf 1135009369000722456) (lf 1564859) (lf 1564859)) (node (lf 1925349) (lf 945830694914506760) (lf 1925349) (lf 1925349)) (node (lf 3195157) (lf 1098986069003108388) (lf 3195157) (lf 3195157))) (node (node (lf 4362346525) (lf 107215269298240) (lf 4362346525) (lf 4362346525)) (node (lf 128107668906181) (lf 900805693018800156) (lf 128107668906181) (lf 128107668906181)) (node (lf 7315742795) (lf 990866690986508296) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 7969876236634862157862) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13355835527) (lf 3506553) (lf 909834881834975292) (lf 13355835527)) (node (lf 6863008549520194945170) (lf 79170474541072) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804250415303) (lf 8265123228703135580212) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023543) (lf 747678906030800916) (lf 2023543) (lf 2023543))) (node (node (lf 10403094675) (lf 123156241842200) (lf 9002956974950468698186) (lf 10403094675)) (node (lf 66524279136281) (lf 9298239956233342550032) (lf 66524279136281) (lf 66524279136281)) (node (lf 8389369947) (lf 1008916274136907848) (lf 8389369947) (lf 8389369947)) (node (lf 115457138689183988937637950) (lf 91263491948580) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537361547) (lf 981891933230809140) (lf 10537361547) (lf 10537361547)) (node (lf 680003) (lf 113255335444504) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 11140849702) (lf 7315726437) (lf 7315726437)) (node (lf 3408159) (lf 115455969345572) (lf 3408159) (lf 3408159))) (node (node (lf 352291) (lf 963880284506996808) (lf 352291) (lf 352291)) (node (lf 1053955576127045770) (lf 810743596075876398) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7584211023) (lf 801715503818424328) (lf 7584211023) (lf 7584211023)) (node (lf 3457357) (lf 8560280133385698639910) (lf 3457357) (lf 3457357)))) (node (node (node (lf 900799099506311300) (lf 109964249595939) (lf 15570108476) (lf 900799099506311300)) (node (lf 33538930286629) (lf 7379481334988652527632) (lf 33538930286629) (lf 33538930286629)) (node (lf 66526426882121) (lf 1008906380142968886) (lf 66526426882121) (lf 66526426882121)) (node (lf 113643749955258445950943288) (lf 7231952420594004721684) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 46732801187861) (lf 878307490923020316) (lf 134155183489116) (lf 46732801187861)) (node (lf 12886417588) (lf 819750793317302296) (lf 12886417588) (lf 12886417588)) (node (lf 139103322218653) (lf 1080977167783460942) (lf 139103322218653) (lf 139103322218653)) (node (lf 8658067569) (lf 828760191729549348) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164998020038606868) (lf 981884785264377910) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 98530627489893313900199942) (lf 1080987063388209176) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7047274567) (lf 13556768842) (lf 7047274567) (lf 7047274567)) (node (lf 3260715) (lf 945847186716180518) (lf 3260715) (lf 3260715))) (node (node (lf 3825524773) (lf 119857706909780) (lf 3825524773) (lf 3825524773)) (node (lf 999912930287337614) (lf 9298086850338686091310) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161132323242088) (lf 882780298319200264) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3408215) (lf 101167015591986) (lf 3408215) (lf 3408215)))))) (node (node (node (node (node (lf 90117) (lf 3211609) (lf 1044932977064640562) (lf 90117)) (node (lf 7046750217) (lf 131948912214083) (lf 7046750217) (lf 7046750217)) (node (lf 50033618231379) (lf 1135002771931168814) (lf 50033618231379) (lf 50033618231379)) (node (lf 1657395039200706664) (lf 1044909887320457224) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1138699) (lf 810737552788455440) (lf 1044953867785797692) (lf 1138699)) (node (lf 33538661720085) (lf 8855220860888101011472) (lf 33538661720085) (lf 33538661720085)) (node (lf 53332287332377) (lf 8855301948771138011194) (lf 53332287332377) (lf 53332287332377)) (node (lf 2056315) (lf 9002839851673342902292) (lf 2056315) (lf 2056315))) (node (node (lf 83418980840616371454885892) (lf 89620667334684) (lf 972892975481421906) (lf 83418980840616371454885892)) (node (lf 67624059232299) (lf 963865983540641816) (lf 67624059232299) (lf 67624059232299)) (node (lf 138553499295900) (lf 1080977168320561230) (lf 138553499295900) (lf 138553499295900)) (node (lf 8658034753) (lf 1044932977064558628) (lf 8658034753) (lf 8658034753))) (node (node (lf 10805813397) (lf 1080971125167358006) (lf 10805813397) (lf 10805813397)) (node (lf 127007486189767) (lf 6715398554930970476572) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577798375) (lf 14764728412) (lf 16577798375) (lf 16577798375)) (node (lf 3506479) (lf 6789203551122010554406) (lf 3506479) (lf 3506479)))) (node (node (node (lf 1204363) (lf 3162467) (lf 1044936275599523896) (lf 1204363)) (node (lf 11142112669538808283150) (lf 1008926174237950042) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 48933972369429) (lf 837768494790950964) (lf 48933972369429) (lf 48933972369429)) (node (lf 16846315731) (lf 115457848393736) (lf 16846315731) (lf 16846315731))) (node (node (lf 1140973575) (lf 1080943082922598416) (lf 8117513256112264724548) (lf 1140973575)) (node (lf 93694038668630720082395158) (lf 837748703581650960) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398278219) (lf 927847081992372288) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727732084797) (lf 9002893894868871446548) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 3691175943) (lf 878300895061114926) (lf 3691175943) (lf 3691175943)) (node (lf 68723839311925) (lf 864791188308672536) (lf 68723839311925) (lf 68723839311925)) (node (lf 123709890961569) (lf 1080981566367072342) (lf 123709890961569) (lf 123709890961569)) (node (lf 3293443) (lf 120952453562404) (lf 3293443) (lf 3293443))) (node (node (lf 1319055) (lf 1080966176089964602) (lf 1319055) (lf 1319055)) (node (lf 57730333745221) (lf 8855274910680699322396) (lf 57730333745221) (lf 57730333745221)) (node (lf 7584161865) (lf 9002677715489687502856) (lf 7584161865) (lf 7584161865)) (node (lf 3522875) (lf 882796790993616934) (lf 3522875) (lf 3522875)))) (node (node (node (lf 1220741) (lf 3539315) (lf 134152767569976) (lf 1220741)) (node (lf 131954281660560) (lf 1135039058432458864) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327135043605) (lf 927840487338524724) (lf 64327135043605) (lf 64327135043605)) (node (lf 112434528969722038816768052) (lf 801722100888141844) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 149535729000462) (lf 105557411520536) (lf 13288439878) (lf 149535729000462)) (node (lf 9076653868811560468630) (lf 963849490866536464) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 8265123235300205346880) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153060609606975708) (lf 945837292856688660) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84628054252196339615170568) (lf 1080971124630487086) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 11806492703664705601592) (lf 981890277923356696) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990887) (lf 105015306240036) (lf 1990887) (lf 1990887)) (node (lf 3408153) (lf 1044946171204288548) (lf 3408153) (lf 3408153))) (node (node (lf 4362346513) (lf 1008911880586788928) (lf 4362346513) (lf 4362346513)) (node (lf 972888033719779464) (lf 1080949679992766492) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16040943819) (lf 6567788562548890320904) (lf 16040943819) (lf 16040943819)) (node (lf 3260741) (lf 7748542329347709157414) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1122313) (lf 3391869) (lf 1098986069003108412) (lf 1122313)) (node (lf 1482805) (lf 79172890460176) (lf 1482805) (lf 1482805)) (node (lf 9076798002144061571222) (lf 9298167918430513791028) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986667575) (lf 8560036929110215540756) (lf 7986667575) (lf 7986667575))) (node (node (lf 12013756563) (lf 13087211544) (lf 118761349382226) (lf 12013756563)) (node (lf 8120639541) (lf 837755296490422296) (lf 8120639541) (lf 8120639541)) (node (lf 53332555767837) (lf 8855401035659521736776) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 972868784883023908) (lf 2056439) (lf 2056439))) (node (node (lf 12550627467) (lf 98966986227764) (lf 12550627467) (lf 12550627467)) (node (lf 1613893) (lf 123151745450008) (lf 1613893) (lf 1613893)) (node (lf 7315693637) (lf 105015708975160) (lf 7315693637) (lf 7315693637)) (node (lf 3178789) (lf 1044956066809085988) (lf 3178789) (lf 3178789))) (node (node (lf 6778429477) (lf 1135017070347386952) (lf 6778429477) (lf 6778429477)) (node (lf 7315628107) (lf 8855256906177794457646) (lf 7315628107) (lf 7315628107)) (node (lf 16175194343) (lf 97865662087176) (lf 16175194343) (lf 16175194343)) (node (lf 3490127) (lf 909828284765110314) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 155659) (lf 3440987) (lf 108863597101106) (lf 155659)) (node (lf 7046897673) (lf 138549404860500) (lf 7046897673) (lf 7046897673)) (node (lf 102158438002440724053245970) (lf 8855446057362144362542) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 1990771) (lf 7453367386077380771848) (lf 1990771) (lf 1990771))) (node (node (lf 1663115) (lf 837759150552727568) (lf 108864805060676) (lf 1663115)) (node (lf 93091568025198314593337380) (lf 7084360451406527102992) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 66526963769417) (lf 8855337977568157040698) (lf 66526963769417) (lf 66526963769417)) (node (lf 8255135803) (lf 945837291111677972) (lf 8255135803) (lf 8255135803))) (node (node (lf 810733704834072708) (lf 981874339434151964) (lf 9003002015344788996178) (lf 810733704834072708)) (node (lf 138001260109979) (lf 95665565057048) (lf 138001260109979) (lf 138001260109979)) (node (lf 778319) (lf 1135024762163740756) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 882806686598234148) (lf 17249050865) (lf 17249050865))) (node (node (lf 990879889489084564) (lf 1135014320695902262) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118211393151111) (lf 7084360458003596869660) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040911015) (lf 16375513183) (lf 16040911015) (lf 16040911015)) (node (lf 3326259) (lf 97867675353126) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1597587) (lf 3342691) (lf 7748515317645549535288) (lf 1597587)) (node (lf 11745419407) (lf 119857707155546) (lf 11745419407) (lf 11745419407)) (node (lf 64327135158341) (lf 864790090139303988) (lf 64327135158341) (lf 64327135158341)) (node (lf 2007157) (lf 9127690248) (lf 2007157) (lf 2007157))) (node (node (lf 5301985295) (lf 107212048367632) (lf 8117540277710028996676) (lf 5301985295)) (node (lf 101717107957927) (lf 864770298930003984) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357895706) (lf 927847084408291392) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68727329235005) (lf 7969903248337021779988) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12282159239) (lf 878304193596047406) (lf 12282159239) (lf 12282159239)) (node (lf 11658900734477227950108) (lf 1080963973643681816) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1153045214564941984) (lf 9298240000213807661152) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3375377) (lf 909834881834975268) (lf 3375377) (lf 3375377))) (node (node (lf 1826971) (lf 1135009371618508858) (lf 1826971) (lf 1826971)) (node (lf 12101532535098123534344) (lf 7600923335263932383260) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 1080992019110461640) (lf 828737101985251336) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3326269) (lf 990883183661121574) (lf 3326269) (lf 3326269)))) (node (node (node (lf 4765048839) (lf 3342709) (lf 8560262128882793775160) (lf 4765048839)) (node (lf 92487031301390908245950482) (lf 702640708586242064) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 48934106587207) (lf 1008905279020630068) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664461493) (lf 9932406804) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1187977) (lf 109964249595928) (lf 118760812511306) (lf 1187977)) (node (lf 31339772813337) (lf 1134986279256752144) (lf 31339772813337) (lf 31339772813337)) (node (lf 53332555817045) (lf 8855446067257749012544) (lf 53332555817045) (lf 53332555817045)) (node (lf 1056891) (lf 9002983966861419020308) (lf 1056891) (lf 1056891))) (node (node (lf 1946378251) (lf 1135014320159031342) (lf 1946378251) (lf 1946378251)) (node (lf 12953526433) (lf 1135012667535654936) (lf 12953526433) (lf 12953526433)) (node (lf 1925315) (lf 107764957872164) (lf 1925315) (lf 1925315)) (node (lf 3522841) (lf 14764703780) (lf 3522841) (lf 3522841))) (node (node (lf 12953329821) (lf 1080969471201927232) (lf 12953329821) (lf 12953329821)) (node (lf 1044953874296242312) (lf 8265123215508996046876) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 68727060930661) (lf 7453232278088559411208) (lf 68727060930661) (lf 68727060930661)) (node (lf 3211591) (lf 120957419880486) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1140924421) (lf 3359103) (lf 945866977925742652) (lf 1140924421)) (node (lf 64325255864371) (lf 7084252365015470014480) (lf 64325255864371) (lf 64325255864371)) (node (lf 53332287348821) (lf 864791189650931766) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781943) (lf 6789203541226405904404) (lf 16577781943) (lf 16577781943))) (node (node (lf 1220629) (lf 878297595318222876) (lf 134154512400466) (lf 1220629)) (node (lf 66524816023577) (lf 85767544340504) (lf 66524816023577) (lf 66524816023577)) (node (lf 8389369941) (lf 1008916275747618888) (lf 8389369941) (lf 8389369941)) (node (lf 2023663) (lf 1098969576328445988) (lf 2023663) (lf 2023663))) (node (node (lf 1286173) (lf 837769597188259894) (lf 1286173) (lf 1286173)) (node (lf 97926681115941660810297348) (lf 1008923970718318616) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 1044936275599810616) (lf 6778560549) (lf 6778560549)) (node (lf 3326245) (lf 134148204101668) (lf 3326245) (lf 3326245))) (node (node (lf 100617059360903) (lf 1008919579315667022) (lf 100617059360903) (lf 100617059360903)) (node (lf 182526178721860) (lf 900815588623450158) (lf 182526178721860) (lf 182526178721860)) (node (lf 16040943791) (lf 828737102253850632) (lf 16040943791) (lf 16040943791)) (node (lf 3277139) (lf 107759387836458) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 11946262578) (lf 1138821)) (node (lf 1333122668064702472) (lf 1008923975214694486) (lf 1333122668064702472) (lf 1333122668064702472)) (node (lf 133605092909203) (lf 9298239972726016966702) (lf 133605092909203) (lf 133605092909203)) (node (lf 7718199347) (lf 8560172030501967134728) (lf 7718199347) (lf 7718199347))) (node (node (lf 1187979) (lf 900827137522073616) (lf 7969903274725300846660) (lf 1187979)) (node (lf 134702322573461) (lf 8855247882485865283600) (lf 134702322573461) (lf 134702322573461)) (node (lf 103972048137830297584173128) (lf 981886981401952314) (lf 103972048137830297584173128) (lf 103972048137830297584173128)) (node (lf 16980598971) (lf 1098959680723976212) (lf 16980598971) (lf 16980598971))) (node (node (lf 810733704834072708) (lf 1008913529384468508) (lf 1044953868054364248) (lf 810733704834072708)) (node (lf 137451705688218) (lf 900818886352863256) (lf 137451705688218) (lf 137451705688218)) (node (lf 1827023) (lf 1080987063388209236) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 990893079265738788) (lf 17248952513) (lf 17248952513))) (node (node (lf 221207) (lf 927848738104918074) (lf 221207) (lf 221207)) (node (lf 8486466157489704943750) (lf 7896017197248293535772) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 6124985639985762959368) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3424567) (lf 9002812839971183280166) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3285391) (lf 9002893914660080746552) (lf 2483101701)) (node (lf 1071961176664227982) (lf 1080987066810892384) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 64327672078421) (lf 864790092555223092) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727597867093) (lf 9002956938666584981512) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892706443) (lf 95660598911000) (lf 8560280149878373056580) (lf 13892706443)) (node (lf 135802102669479) (lf 864770301345923088) (lf 135802102669479) (lf 135802102669479)) (node (lf 138003542139083) (lf 1008911876090396736) (lf 138003542139083) (lf 138003542139083)) (node (lf 114852675792889672658288700) (lf 118757188632596) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 48929945346069) (lf 95668451049518) (lf 48929945346069) (lf 48929945346069)) (node (lf 516151) (lf 102260219002904) (lf 516151) (lf 516151)) (node (lf 942187) (lf 801715506838388744) (lf 942187) (lf 942187)) (node (lf 3490065) (lf 990899676335603748) (lf 3490065) (lf 3490065))) (node (node (lf 1318945) (lf 927848738507571264) (lf 1318945) (lf 1318945)) (node (lf 128107668906183) (lf 8855301932278463594524) (lf 128107668906183) (lf 128107668906183)) (node (lf 131957033582792) (lf 9127100424) (lf 131957033582792) (lf 131957033582792)) (node (lf 3440961) (lf 7453367402570055188518) (lf 3440961) (lf 3440961)))) (node (node (node (lf 11208302727) (lf 3424633) (lf 9003002001051137835064) (lf 11208302727)) (node (lf 133602945179827) (lf 837748699420622864) (lf 133602945179827) (lf 133602945179827)) (node (lf 119311441748167) (lf 8265105214304626065460) (lf 119311441748167) (lf 119311441748167)) (node (lf 134706416615604) (lf 1044916484390027284) (lf 134706416615604) (lf 134706416615604))) (node (node (lf 5570207763) (lf 117660831105048) (lf 134153975529546) (lf 5570207763)) (node (lf 66524816023607) (lf 8855446040869469945872) (lf 66524816023607) (lf 66524816023607)) (node (lf 6241869909) (lf 9298239982621621616704) (lf 6241869909) (lf 6241869909)) (node (lf 1007727) (lf 91262283989028) (lf 1007727) (lf 1007727))) (node (node (lf 3959644171) (lf 927848737702264884) (lf 3959644171) (lf 3959644171)) (node (lf 565315) (lf 1080973869248479256) (lf 565315) (lf 565315)) (node (lf 1597603) (lf 127550328922148) (lf 1597603) (lf 1597603)) (node (lf 3490077) (lf 972892974139195428) (lf 3490077) (lf 3490077))) (node (node (lf 1008911880453062800) (lf 1135012670153392192) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 120410416439435) (lf 9298239962830412316700) (lf 120410416439435) (lf 120410416439435)) (node (lf 1957999) (lf 8560036922513145774088) (lf 1957999) (lf 1957999)) (node (lf 3457353) (lf 9002956955159259398182) (lf 3457353) (lf 3457353)))) (node (node (node (lf 4899086345) (lf 3473791) (lf 14093533244) (lf 4899086345)) (node (lf 29140480991253) (lf 9297861653864642740240) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332287348809) (lf 9298059833138968330294) (lf 53332287348809) (lf 53332287348809)) (node (lf 66528306077785) (lf 8560090972305744085012) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 46731190542357) (lf 837759151358033948) (lf 134154915053656) (lf 46731190542357)) (node (lf 105565532897460) (lf 85769960259608) (lf 105565532897460) (lf 105565532897460)) (node (lf 139103322218715) (lf 1135017065582624840) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 120952453414948) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10478164982626875818004) (lf 900827140072210486) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 125357547602052) (lf 1008926169741606936) (lf 125357547602052) (lf 125357547602052)) (node (lf 134155989721284) (lf 1044942878508122180) (lf 134155989721284) (lf 134155989721284)) (node (lf 3522857) (lf 882796790993469478) (lf 3522857) (lf 3522857))) (node (node (lf 1035923583015338118) (lf 1135020368882270286) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405532717255) (lf 9298059828740921819182) (lf 131405532717255) (lf 131405532717255)) (node (lf 8855513644349823500462) (lf 8117396129536604045320) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3424597) (lf 884778) (lf 3424597) (lf 3424597))))) (node (node (node (node (lf 1138823) (lf 3473761) (lf 882806686598266936) (lf 1138823)) (node (lf 10994736874783047434250) (lf 117658683899990) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 1089990970752647314) (lf 7084387492795500675124) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662547) (lf 8560181037701221892104) (lf 16443662547) (lf 16443662547))) (node (node (lf 1286277) (lf 981874338628845584) (lf 127556503011396) (lf 1286277)) (node (lf 1098979476296319124) (lf 819734305072136208) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14564376776) (lf 8265042170506912530496) (lf 14564376776) (lf 14564376776)) (node (lf 16846250171) (lf 7969876226739257507860) (lf 16846250171) (lf 16846250171))) (node (node (lf 1677910023) (lf 107212853674012) (lf 1677910023) (lf 1677910023)) (node (lf 33539064504349) (lf 1008905279020367896) (lf 33539064504349) (lf 33539064504349)) (node (lf 106390194929471084095537184) (lf 1135039055815114836) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3187075) (lf 107756703416356) (lf 3187075) (lf 3187075))) (node (node (lf 516119) (lf 963877535123947578) (lf 516119) (lf 516119)) (node (lf 40136939708425) (lf 9297969746852769595420) (lf 40136939708425) (lf 40136939708425)) (node (lf 8121032807) (lf 7748299118475156291592) (lf 8121032807) (lf 8121032807)) (node (lf 3359035) (lf 7969822193439333613606) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4630814725) (lf 3457393) (lf 118759604551736) (lf 4630814725)) (node (lf 1581201) (lf 1135030262339436640) (lf 1581201) (lf 1581201)) (node (lf 64327403610133) (lf 8855337974269622157364) (lf 64327403610133) (lf 64327403610133)) (node (lf 68727329169461) (lf 8560280116893024223240) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7600842263877932630150) (lf 100066497314840) (lf 1098986069003436100) (lf 7600842263877932630150)) (node (lf 135801968320663) (lf 8855337954478412857360) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 8265105220901695832128) (lf 120410684874907) (lf 120410684874907)) (node (lf 139105067245789) (lf 134150351650836) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 48932092846089) (lf 981891932828155950) (lf 48932092846089) (lf 48932092846089)) (node (lf 1564855) (lf 900825483422728216) (lf 1564855) (lf 1564855)) (node (lf 1990885) (lf 1044940126038065160) (lf 1990885) (lf 1990885)) (node (lf 3277077) (lf 13288128548) (lf 3277077) (lf 3277077))) (node (node (lf 6509830173) (lf 963875884313002048) (lf 6509830173) (lf 6509830173)) (node (lf 119310502109321) (lf 8855337961075482624028) (lf 119310502109321) (lf 119310502109321)) (node (lf 7315742763) (lf 1044909887320260616) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 8117450189224807006246) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11208417415) (lf 3539321) (lf 13153894460) (lf 11208417415)) (node (lf 8929061901273753084066) (lf 963849490866044944) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 119311441649815) (lf 8855419039062914973748) (lf 119311441649815) (lf 119311441649815)) (node (lf 8121147479) (lf 7231871355800711905300) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013707411) (lf 123158389325848) (lf 8117540281008563880010) (lf 12013707411)) (node (lf 4362543157) (lf 1134986279257047056) (lf 4362543157) (lf 4362543157)) (node (lf 6241869853) (lf 1080973869248577608) (lf 6241869853) (lf 6241869853)) (node (lf 2105595) (lf 882796790993436708) (lf 2105595) (lf 2105595))) (node (node (lf 12550643867) (lf 1008905283517022260) (lf 12550643867) (lf 12550643867)) (node (lf 1614019) (lf 113257751363608) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 1044926379995160614) (lf 7852597349) (lf 7852597349)) (node (lf 3440927) (lf 1098993765584617508) (lf 3440927) (lf 3440927))) (node (node (lf 417827) (lf 981894683016511560) (lf 417827) (lf 417827)) (node (lf 1053962173196812426) (lf 8264952088618760306734) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7584210991) (lf 882780298319052808) (lf 7584210991) (lf 7584210991)) (node (lf 3490125) (lf 9003001991155533185062) (lf 3490125) (lf 3490125)))) (node (node (node (lf 900799099506311300) (lf 13086916643) (lf 884796) (lf 900799099506311300)) (node (lf 64325524332597) (lf 7600842263873569800208) (lf 64325524332597) (lf 64325524332597)) (node (lf 48934106505241) (lf 1080963974181027894) (lf 48934106505241) (lf 48934106505241)) (node (lf 113643749955258445950812216) (lf 101165002326036) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 83417800140907063963435012) (lf 900809546141335580) (lf 15570141288) (lf 83417800140907063963435012)) (node (lf 1531963) (lf 864786790262095896) (lf 1531963) (lf 1531963)) (node (lf 138553499295962) (lf 113257751412814) (lf 138553499295962) (lf 138553499295962)) (node (lf 8658067553) (lf 97860561813540) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164998020239958036) (lf 981891933365026870) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 98531217785703672605851654) (lf 123153356161048) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274535) (lf 1044946177043005514) (lf 7047274535) (lf 7047274535)) (node (lf 3326251) (lf 990883183660974118) (lf 3326251) (lf 3326251))) (node (node (lf 2617548809) (lf 119859854393428) (lf 2617548809) (lf 2617548809)) (node (lf 1071978770998050958) (lf 963865983540953134) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13577380161132323242088) (lf 909801896486076424) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3424599) (lf 8560118010396182773810) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3277145) (lf 1098976173398392882) (lf 155653)) (node (lf 3825508361) (lf 131954482479188) (lf 3825508361) (lf 3825508361)) (node (lf 50033618214931) (lf 8855401021365870575662) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194345) (lf 74774038937608) (lf 16175194345) (lf 16175194345))) (node (node (lf 5033517067) (lf 878300893047848976) (lf 1098997064119550012) (lf 5033517067)) (node (lf 64325524299813) (lf 783705508053106704) (lf 64325524299813) (lf 64325524299813)) (node (lf 66526426865737) (lf 864793391090106426) (lf 66526426865737) (lf 66526426865737)) (node (lf 8389615723) (lf 882786895388966932) (lf 8389615723) (lf 8389615723))) (node (node (lf 83418980840616371656237060) (lf 107212853379100) (lf 9002984000946279481426) (lf 83418980840616371656237060)) (node (lf 94905178124558541550665770) (lf 981880382318559256) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 794719) (lf 1008923970718318676) (lf 794719) (lf 794719)) (node (lf 8657969249) (lf 97863783039012) (lf 8657969249) (lf 8657969249))) (node (node (lf 121506840682645) (lf 100066497855542) (lf 121506840682645) (lf 121506840682645)) (node (lf 113812943986823) (lf 8855220867485170778140) (lf 113812943986823) (lf 113812943986823)) (node (lf 15638257863) (lf 15570821224) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 801731997163995174) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1335435) (lf 3195235) (lf 101162318004280) (lf 1335435)) (node (lf 11142328850567594852390) (lf 1008926176385433690) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51132995625029) (lf 9297996781644673400884) (lf 51132995625029) (lf 51132995625029)) (node (lf 16846315699) (lf 118756383326216) (lf 16846315699) (lf 16846315699))) (node (node (lf 3154255887) (lf 1080953530431176720) (lf 8560235113882099269700) (lf 3154255887)) (node (lf 93696104730989123407855654) (lf 9297996761853464100880) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 50033349713947) (lf 8043708263219759530048) (lf 50033349713947) (lf 50033349713947)) (node (lf 68727732019261) (lf 108861583835156) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5838921751) (lf 819750800632234030) (lf 5838921751) (lf 5838921751)) (node (lf 68723839311901) (lf 900819985864507416) (lf 68723839311901) (lf 68723839311901)) (node (lf 1153045214564942040) (lf 8855446081551400173658) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3326211) (lf 127550328635428) (lf 3326211) (lf 3326211))) (node (node (lf 1269911) (lf 1080971125435793466) (lf 1269911) (lf 1269911)) (node (lf 48933166948361) (lf 837755300651417628) (lf 48933166948361) (lf 48933166948361)) (node (lf 8121032777) (lf 747672307484622856) (lf 8121032777) (lf 8121032777)) (node (lf 3178813) (lf 909818389160493094) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1613957) (lf 3178869) (lf 7969939296925250109496) (lf 1613957)) (node (lf 1466419) (lf 1135039060579942512) (lf 1466419) (lf 1466419)) (node (lf 102762974726248130400632852) (lf 9298086853637220974644) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 112434676543674628493180980) (lf 828743699055018004) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1224996691971784712) (lf 105564055535640) (lf 134153707094086) (lf 1224996691971784712)) (node (lf 1515577) (lf 1008885487811330064) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 8855419045659984740416) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 140754468946140) (lf 9002956945263654748180) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 84628054252200188107210760) (lf 95668451344430) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 96718788228421268288241696) (lf 1008911876090232856) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892547) (lf 105015708942372) (lf 1892547) (lf 1892547)) (node (lf 3424537) (lf 111057922768932) (lf 3424537) (lf 3424537))) (node (node (lf 6509830161) (lf 1008911876090257472) (lf 6509830161) (lf 6509830161)) (node (lf 1044945627757707400) (lf 85769960718364) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846250187) (lf 6789149491433807593480) (lf 16846250187) (lf 16846250187)) (node (lf 3293509) (lf 909818391442309158) (lf 3293509) (lf 3293509)))) (node (node (node (lf 1140924423) (lf 3416479) (lf 909835981346619452) (lf 1140924423)) (node (lf 33538930286643) (lf 1134986279256260624) (lf 33538930286643) (lf 33538930286643)) (node (lf 9076798002144061472918) (lf 1080962874669400116) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577880279) (lf 747678909252026388) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161240211) (lf 138549404860440) (lf 120960372670546) (lf 14161240211)) (node (lf 66524279119897) (lf 864776894657298456) (lf 66524279119897) (lf 66524279119897)) (node (lf 8389402717) (lf 963880279473832008) (lf 8389402717) (lf 8389402717)) (node (lf 2056431) (lf 990883183660941348) (lf 2056431) (lf 2056431))) (node (node (lf 14698111115) (lf 107214464286772) (lf 14698111115) (lf 14698111115)) (node (lf 5704851525) (lf 131948912214040) (lf 5704851525) (lf 5704851525)) (node (lf 7315693605) (lf 12819300408) (lf 7315693605) (lf 7315693605)) (node (lf 3227941) (lf 120953527566372) (lf 3227941) (lf 3227941))) (node (node (lf 10773348927598900822020) (lf 113262784577614) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 7315628101) (lf 9297978763947629002798) (lf 7315628101) (lf 7315628101)) (node (lf 16175194319) (lf 7969795155348894924808) (lf 16175194319) (lf 16175194319)) (node (lf 3539279) (lf 12348489770) (lf 3539279) (lf 3539279))))) (node (node (node (node (lf 548875) (lf 3473755) (lf 111062620389426) (lf 548875)) (node (lf 1333096278577676296) (lf 138551552344148) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 102158438020455122562727954) (lf 1008901982096457774) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7852679251) (lf 107761266884616) (lf 7852679251) (lf 7852679251))) (node (node (lf 13624270987) (lf 878304191582781456) (lf 7969885260326791331908) (lf 13624270987)) (node (lf 93091568025198314593337364) (lf 7379508356586416799760) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 53332287234073) (lf 1080966172667183162) (lf 53332287234073) (lf 53332287234073)) (node (lf 16980599027) (lf 972858889278554132) (lf 16980599027) (lf 16980599027))) (node (node (lf 85771907383428) (lf 981891931620196380) (lf 1098993765584830546) (lf 85771907383428)) (node (lf 104466155454618) (lf 1135002771930857496) (lf 104466155454618) (lf 104466155454618)) (node (lf 1843423) (lf 1008926169741606996) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 12348489764) (lf 17249050849) (lf 17249050849))) (node (node (lf 270363) (lf 864793393975787578) (lf 270363) (lf 270363)) (node (lf 127008023044231) (lf 7379508363183486566428) (lf 127008023044231) (lf 127008023044231)) (node (lf 16577781959) (lf 990907373118521426) (lf 16577781959) (lf 16577781959)) (node (lf 3375413) (lf 8117369124431514189862) (lf 3375413) (lf 3375413)))) (node (node (node (lf 7158066364012550996100) (lf 3178861) (lf 7969876246530466807864) (lf 7158066364012550996100)) (node (lf 16040452263) (lf 119859854639194) (lf 16040452263) (lf 16040452263)) (node (lf 46734814781461) (lf 7896071253637961613364) (lf 46734814781461) (lf 46734814781461)) (node (lf 68727597867123) (lf 134149546344456) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956871) (lf 1134996725959720976) (lf 8560262135479863541828) (lf 9731956871)) (node (lf 101717107957911) (lf 8043645186436697161744) (lf 101717107957911) (lf 101717107957911)) (node (lf 121510733439179) (lf 9298086860234290741312) (lf 121510733439179) (lf 121510733439179)) (node (lf 68726792364093) (lf 8117477200926966628372) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14429642887) (lf 864786796906020910) (lf 14429642887) (lf 14429642887)) (node (lf 11658900736126696718364) (lf 100063611633688) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1153045214564909216) (lf 1135039055815180400) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3408145) (lf 13153894436) (lf 3408145) (lf 3408145))) (node (node (lf 1237135) (lf 1135014320964337722) (lf 1237135) (lf 1237135)) (node (lf 119310502125765) (lf 864776895999770652) (lf 119310502125765) (lf 119310502125765)) (node (lf 131957033582820) (lf 74770817515528) (lf 131957033582820) (lf 131957033582820)) (node (lf 3350935) (lf 1044926379994873894) (lf 3350935) (lf 3350935)))) (node (node (node (lf 79187223900077411688054791) (lf 3252619) (lf 9002983986652628320312) (lf 79187223900077411688054791)) (node (lf 92487031319405306755432466) (lf 783705503086870544) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 103367511432038939215151126) (lf 1080962874132299828) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 138554908754148) (lf 945837291111481364) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 1319057) (lf 113262784528408) (lf 120959835799626) (lf 1319057)) (node (lf 66524279136309) (lf 8855401004873196158992) (lf 66524279136309) (lf 66524279136309)) (node (lf 6510321755) (lf 1008911877701107776) (lf 6510321755) (lf 6510321755)) (node (lf 1056887) (lf 8560280123490093989908) (lf 1056887) (lf 1056887))) (node (node (lf 3959660571) (lf 837768497676632116) (lf 3959660571) (lf 3959660571)) (node (lf 17248559289) (lf 109956800512024) (lf 17248559289) (lf 17248559289)) (node (lf 1925283) (lf 778276) (lf 1925283) (lf 1925283)) (node (lf 3375389) (lf 15570108452) (lf 3375389) (lf 3375389))) (node (node (lf 15100813469) (lf 1080971125838446656) (lf 15100813469) (lf 15100813469)) (node (lf 1663051) (lf 9298140883638609985564) (lf 1663051) (lf 1663051)) (node (lf 7584194661) (lf 91268592222216) (lf 7584194661) (lf 7584194661)) (node (lf 3260743) (lf 127554489745446) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1677795333) (lf 3383707) (lf 990902974870536252) (lf 1677795333)) (node (lf 33538661834789) (lf 702640712344371216) (lf 33538661834789) (lf 33538661834789)) (node (lf 48934106603593) (lf 864791192066850870) (lf 48934106603593) (lf 48934106603593)) (node (lf 16577650871) (lf 801722101559345172) (lf 16577650871) (lf 16577650871))) (node (node (lf 46731190509587) (lf 810737553593761820) (lf 120960775323736) (lf 46731190509587)) (node (lf 8120639513) (lf 963856087935844376) (lf 8120639513) (lf 8120639513)) (node (lf 6241820701) (lf 9298167929425630068808) (lf 6241820701) (lf 6241820701)) (node (lf 2023615) (lf 101158828195876) (lf 2023615) (lf 2023615))) (node (node (lf 33537319477269) (lf 878304194132918326) (lf 33537319477269) (lf 33537319477269)) (node (lf 125357748953282) (lf 1080981565829988376) (lf 125357748953282) (lf 125357748953282)) (node (lf 16443580645) (lf 778300) (lf 16443580645) (lf 16443580645)) (node (lf 3375401) (lf 801731996492840998) (lf 3375401) (lf 3375401))) (node (node (lf 127005875364007) (lf 1080977173353726030) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695823) (lf 8265042160611307880494) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 7231952413996934955016) (lf 16040911055) (lf 16040911055)) (node (lf 3293523) (lf 14093533226) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1204357) (lf 3375457) (lf 134152364916786) (lf 1204357)) (node (lf 32438747488267) (lf 1008923977362178134) (lf 32438747488267) (lf 32438747488267)) (node (lf 1089990970954113218) (lf 1135002771931463726) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 111830139851395719213236274) (lf 9002893888271801679880) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1286283) (lf 107212048072720) (lf 115461874925636) (lf 1286283)) (node (lf 134702591025301) (lf 810727105817378832) (lf 134702591025301) (lf 134702591025301)) (node (lf 103971162662587912732344344) (lf 1080966173204283450) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 16846315739) (lf 7453367392674450538516) (lf 16846315739) (lf 16846315739))) (node (node (lf 98966516703364) (lf 1080953531236483100) (lf 1098997064119713880) (lf 98966516703364)) (node (lf 35738222026805) (lf 927840484519739416) (lf 35738222026805) (lf 35738222026805)) (node (lf 1843297) (lf 123153356161108) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 1044936275599491108) (lf 17248821441) (lf 17248821441))) (node (node (lf 221199) (lf 102265520816186) (lf 221199) (lf 221199)) (node (lf 1646665) (lf 8264952078723155656732) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 6567707497755597504520) (lf 1908841) (lf 1908841)) (node (lf 3473719) (lf 828753594928267302) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630585349) (lf 3375473) (lf 111063023042616) (lf 4630585349)) (node (lf 1581231) (lf 1080987068958376032) (lf 1581231) (lf 1581231)) (node (lf 51133264076821) (lf 9298023803242437673012) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867061) (lf 8117540244724680163336) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 11745222791) (lf 95668450738200) (lf 990899677409542212) (lf 11745222791)) (node (lf 135802102669463) (lf 9298023783451228373008) (lf 135802102669463) (lf 135802102669463)) (node (lf 121510733373595) (lf 1080969471202066496) (lf 121510733373595) (lf 121510733373595)) (node (lf 114852675792889672121417788) (lf 120956211920916) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 31337759285257) (lf 107214061338670) (lf 31337759285257) (lf 31337759285257)) (node (lf 516143) (lf 1080966172666970136) (lf 516143) (lf 516143)) (node (lf 106994141370981130044981282) (lf 860288693024784392) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3522833) (lf 1044942872669356068) (lf 3522833) (lf 3522833))) (node (node (lf 2214830105) (lf 105558753935395) (lf 2214830105) (lf 2214830105)) (node (lf 119310502125705) (lf 864776898415689756) (lf 119310502125705) (lf 119310502125705)) (node (lf 131957033566408) (lf 945830694041714696) (lf 131957033566408) (lf 131957033566408)) (node (lf 3473729) (lf 107763280150566) (lf 3473729) (lf 3473729)))) (node (node (node (lf 13355786375) (lf 3449251) (lf 1044936275868319800) (lf 13355786375)) (node (lf 102816485367955) (lf 864770297587499024) (lf 102816485367955) (lf 102816485367955)) (node (lf 135804250415315) (lf 8855401024664405458996) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135041812513980596) (lf 81371108507668) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 5570453523) (lf 119857706909720) (lf 7969939306820854759498) (lf 5570453523)) (node (lf 3825655833) (lf 1008885489422041104) (lf 3825655833) (lf 3825655833)) (node (lf 68725718605909) (lf 1135012667536113728) (lf 68725718605909) (lf 68725718605909)) (node (lf 974959) (lf 801731996492808228) (lf 974959) (lf 974959))) (node (node (lf 6107389979) (lf 107214463991860) (lf 6107389979) (lf 6107389979)) (node (lf 581699) (lf 109959216431128) (lf 581699) (lf 581699)) (node (lf 8929278100447367282850) (lf 801731999512805414) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3522845) (lf 990907372917112868) (lf 3522845) (lf 3522845))) (node (node (lf 1335331) (lf 1135014321366990912) (lf 1335331) (lf 1335331)) (node (lf 1053962173398212802) (lf 1134992876326813724) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584211051) (lf 747672312182259720) (lf 7584211051) (lf 7584211051)) (node (lf 3375437) (lf 8117540261217354580006) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4899151881) (lf 3506559) (lf 14496235580) (lf 4899151881)) (node (lf 64324987412517) (lf 6641611572038928285712) (lf 64324987412517) (lf 64324987412517)) (node (lf 66526963769431) (lf 1080963973643927606) (lf 66526963769431) (lf 66526963769431)) (node (lf 66528306077753) (lf 9002812830075578630164) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 46730922074117) (lf 864780749122306076) (lf 127558113624156) (lf 46730922074117)) (node (lf 12416630964) (lf 1134992876326060056) (lf 12416630964) (lf 12416630964)) (node (lf 123709890977949) (lf 963883575726997582) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 127550328487972) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280084) (lf 927848737836482614) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1630279) (lf 1080983764853276696) (lf 1630279) (lf 1630279)) (node (lf 1892455) (lf 13288333382) (lf 1892455) (lf 1892455)) (node (lf 3162411) (lf 909818389160345638) (lf 3162411) (lf 3162411))) (node (node (lf 1035927981061849222) (lf 117658683621460) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 131405532684431) (lf 927837186387722286) (lf 131405532684431) (lf 131405532684431)) (node (lf 1974385) (lf 8560117987306438590472) (lf 1974385) (lf 1974385)) (node (lf 3539285) (lf 16375513130) (lf 3539285) (lf 3539285))))) (node (node (node (node (lf 1204359) (lf 3490145) (lf 12348522552) (lf 1204359)) (node (lf 10994736881380117200906) (lf 117660831383638) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056095482002) (lf 7379535397975390371892) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16443662515) (lf 111059801817096) (lf 16443662515) (lf 16443662515))) (node (node (lf 85771571773572) (lf 981891930814890000) (lf 13154222148) (lf 85771571773572)) (node (lf 134152566751380) (lf 7084387473004291375120) (lf 134152566751380) (lf 134152566751380)) (node (lf 123159866687688) (lf 8855337980866691924032) (lf 123159866687688) (lf 123159866687688)) (node (lf 16846119099) (lf 8117450179329202356244) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 1134996726765027356) (lf 3691192343) (lf 3691192343)) (node (lf 68723570860085) (lf 1080962874132037656) (lf 68723570860085) (lf 68723570860085)) (node (lf 12987084341976450695200) (lf 138546787582036) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3219847) (lf 111055640952868) (lf 3219847) (lf 3219847))) (node (node (lf 86441664369572614215221262) (lf 981891933633462330) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 57730333745223) (lf 7084387479601361141788) (lf 57730333745223) (lf 57730333745223)) (node (lf 8121032805) (lf 7969660047360073564168) (lf 8121032805) (lf 8121032805)) (node (lf 3391803) (lf 8117396146029278461990) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1122437) (lf 3482023) (lf 120958627840056) (lf 1122437)) (node (lf 1974465) (lf 1135030264486920288) (lf 1974465) (lf 1974465)) (node (lf 64327672045637) (lf 9298059832039456702516) (lf 64327672045637) (lf 64327672045637)) (node (lf 112434676557187077582389332) (lf 1044909887589253128) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 1187857) (lf 107214597963800) (lf 111063962566726) (lf 1187857)) (node (lf 9076653869361651925158) (lf 900799098364952592) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 138003407855771) (lf 8855401031261475225664) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719069) (lf 7969939277134040809492) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 84626873552489231146975240) (lf 1008901984982138926) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 1564847) (lf 927847081589604376) (lf 1564847) (lf 1564847)) (node (lf 1876163) (lf 1044909887320743944) (lf 1876163) (lf 1876163)) (node (lf 3293461) (lf 13556596772) (lf 3293461) (lf 3293461))) (node (node (lf 2214797329) (lf 963877535526600768) (lf 2214797329) (lf 2214797329)) (node (lf 128106595131529) (lf 963856087936303132) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449960523) (lf 74774038741000) (lf 7449960523) (lf 7449960523)) (node (lf 3178821) (lf 882796793678037030) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 990899676335603772) (lf 13355901063)) (node (lf 8929043885775664726162) (lf 981863889643962384) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 118211661586583) (lf 981883682867068980) (lf 118211661586583) (lf 118211661586583)) (node (lf 8121147447) (lf 91269397528596) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161191059) (lf 131952334995480) (lf 9002983996548232970314) (lf 14161191059)) (node (lf 35737953542169) (lf 783712100156669976) (lf 35737953542169) (lf 35737953542169)) (node (lf 68725718605853) (lf 109959216529480) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 909818389160312868) (lf 2105591) (lf 2105591))) (node (node (lf 14698127515) (lf 1008913530995081268) (lf 14698127515) (lf 14698127515)) (node (lf 1630403) (lf 1135020364117164056) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 127556167467050) (lf 7047258181) (lf 7047258181)) (node (lf 3473695) (lf 990910671452045348) (lf 3473695) (lf 3473695))) (node (node (lf 1368227) (lf 1008916280780783688) (lf 1368227) (lf 1368227)) (node (lf 8634058124478159274122) (lf 810743598491795502) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449960495) (lf 9127149576) (lf 7449960495) (lf 7449960495)) (node (lf 3359055) (lf 1044926380263669798) (lf 3359055) (lf 3359055)))) (node (node (node (lf 109960357789828) (lf 89619861536784) (lf 16375513148) (lf 109960357789828)) (node (lf 31339638464533) (lf 783705505637187600) (lf 31339638464533) (lf 31339638464533)) (node (lf 66526426882073) (lf 1135007169977974838) (lf 66526426882073) (lf 66526426882073)) (node (lf 113643491687329514818043960) (lf 7748461254658811691028) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 83418980732527781374738436) (lf 900827138327379996) (lf 134155988795496) (lf 83418980732527781374738436)) (node (lf 33539064487979) (lf 900815587817930776) (lf 33539064487979) (lf 33539064487979)) (node (lf 123160135155868) (lf 1135020364117213262) (lf 123160135155868) (lf 123160135155868)) (node (lf 8658067521) (lf 11945787428) (lf 8658067521) (lf 8658067521))) (node (node (lf 10537361557) (lf 1008906383028650038) (lf 10537361557) (lf 10537361557)) (node (lf 98531217821732469624815622) (lf 131949449314328) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 7449927751) (lf 14093639762) (lf 7449927751) (lf 7449927751)) (node (lf 3359023) (lf 1044926379994726438) (lf 3359023) (lf 3359023))) (node (node (lf 7046750245) (lf 123156241842260) (lf 7046750245) (lf 7046750245)) (node (lf 1071978770998018190) (lf 1008901980485746734) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1657386792662171752) (lf 9127297032) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3490135) (lf 9002839868166017318962) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 286725) (lf 3359067) (lf 107764085456946) (lf 286725)) (node (lf 7046897701) (lf 10939727956) (lf 7046897701) (lf 7046897701)) (node (lf 102158438020456222141603906) (lf 9298122879135705120814) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 17248952553) (lf 1098953083654209544) (lf 17248952553) (lf 17248952553))) (node (node (lf 1171595) (lf 819744752043212816) (lf 1044956066809086012) (lf 1171595)) (node (lf 64325524299797) (lf 9297942718657935556624) (lf 64325524299797) (lf 64325524299797)) (node (lf 48933972287513) (lf 9298023806540972556346) (lf 48933972287513) (lf 48933972287513)) (node (lf 8389615707) (lf 909808493555843092) (lf 8389615707) (lf 8389615707))) (node (node (lf 99516339626131) (lf 963859940924637212) (lf 8560280157574954451026) (lf 99516339626131)) (node (lf 94905178124558541550665754) (lf 1008901980485435416) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 778331) (lf 1080981565829988436) (lf 778331) (lf 778331)) (node (lf 8657969217) (lf 1098976173398310948) (lf 8657969217) (lf 8657969217))) (node (node (lf 14832378013) (lf 107214598504502) (lf 14832378013) (lf 14832378013)) (node (lf 118210990497927) (lf 783712105122873372) (lf 118210990497927) (lf 118210990497927)) (node (lf 15638257831) (lf 15570108511) (lf 15638257831) (lf 15638257831)) (node (lf 3227955) (lf 7231925408891845099558) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1597579) (lf 3260771) (lf 1098979471933276216) (lf 1597579)) (node (lf 11142328850567594852366) (lf 1080983768276009050) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 64327672045651) (lf 7379562419573154644020) (lf 64327672045651) (lf 64327672045651)) (node (lf 16309182643) (lf 120955406614536) (lf 16309182643) (lf 16309182643))) (node (node (lf 5301739535) (lf 1080943082922860560) (lf 945863681135755332) (lf 5301739535)) (node (lf 93696104730989123407855638) (lf 7379562399781945344016) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 104575551798932480008470554) (lf 8265069192104676802624) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 68727329366109) (lf 111060607123476) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159251) (lf 878301994572759086) (lf 12282159251) (lf 12282159251)) (node (lf 68723570810909) (lf 100061195714584) (lf 68723570810909) (lf 68723570810909)) (node (lf 1013431976714764448) (lf 1080983765390327898) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3482023) (lf 7248248868) (lf 3482023) (lf 3482023))) (node (node (lf 1269903) (lf 102265521111098) (lf 1269903) (lf 1269903)) (node (lf 57729259970569) (lf 9297996768450533867548) (lf 57729259970569) (lf 57729259970569)) (node (lf 132506789404873) (lf 74769609555976) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244349) (lf 11140562982) (lf 3244349) (lf 3244349)))) (node (node (node (lf 13221666949) (lf 3277173) (lf 8117513249515194957880) (lf 13221666949)) (node (lf 32439284441139) (lf 138549404860536) (lf 32439284441139) (lf 32439284441139)) (node (lf 102762974726248130400518164) (lf 963869282075836468) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 112434676557187076642734132) (lf 81367887282196) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 149535729000456) (lf 105557613084696) (lf 8560262136579375169606) (lf 149535729000456)) (node (lf 35737953558581) (lf 1080943082922999824) (lf 35737953558581) (lf 35737953558581)) (node (lf 9224371956382669815962) (lf 981890279936835648) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139105000128732) (lf 8117540251321749930004) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 84628054252200188107194376) (lf 107214061633582) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11806492703664705601568) (lf 1080969471201902616) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1892515) (lf 101161445556260) (lf 1892515) (lf 1892515)) (node (lf 3473689) (lf 14093533220) (lf 3473689) (lf 3473689))) (node (node (lf 6510092321) (lf 1008913531800387648) (lf 6510092321) (lf 6510092321)) (node (lf 8560262138234951729288) (lf 1134992876326518812) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 137454927306954) (lf 747672308961034248) (lf 137454927306954) (lf 137454927306954)) (node (lf 3342661) (lf 115459861659686) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1677795335) (lf 3506557) (lf 13288128572) (lf 1677795335)) (node (lf 31339638579237) (lf 6420169578360718196752) (lf 31339638579237) (lf 31339638579237)) (node (lf 9076798001593970114710) (lf 9298239976024551850036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577880247) (lf 9002758786880050085908) (lf 16577880247) (lf 16577880247))) (node (node (lf 14161436819) (lf 138551552344088) (lf 127557442535506) (lf 14161436819)) (node (lf 4362543129) (lf 900805692213133336) (lf 4362543129) (lf 4362543129)) (node (lf 6510321693) (lf 8855419050058031251528) (lf 6510321693) (lf 6510321693)) (node (lf 2056415) (lf 1044926379994693668) (lf 2056415) (lf 2056415))) (node (node (lf 14698373275) (lf 1135006073083625524) (lf 14698373275) (lf 14698373275)) (node (lf 6778691653) (lf 8053751832) (lf 6778691653) (lf 6778691653)) (node (lf 7852564549) (lf 12348809272) (lf 7852564549) (lf 7852564549)) (node (lf 3260709) (lf 127550597431332) (lf 3260709) (lf 3260709))) (node (node (lf 1368103) (lf 963883583041880142) (lf 1368103) (lf 1368103)) (node (lf 1495254456089526340) (lf 864786791604420654) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 16175194287) (lf 8117369107938839773192) (lf 16175194287) (lf 16175194287)) (node (lf 3162451) (lf 127550328635434) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490139) (lf 120958225186866) (lf 77978150488493595035746308)) (node (lf 1333122668064718884) (lf 981902377450422358) (lf 1333122668064718884) (lf 1333122668064718884)) (node (lf 102158438020456222074355730) (lf 9298167915131978907694) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7852679219) (lf 7748515291257270468616) (lf 7852679219) (lf 7852679219))) (node (node (lf 13624369291) (lf 864780748316999696) (lf 8560181070686570725444) (lf 13624369291)) (node (lf 101716973740181) (lf 810727103401459728) (lf 101716973740181) (lf 101716973740181)) (node (lf 66526963769369) (lf 102262635135034) (lf 66526963769369) (lf 66526963769369)) (node (lf 16980599019) (lf 990873288056471572) (lf 16980599019) (lf 16980599019))) (node (node (lf 98966516703378) (lf 1008895937198424092) (lf 990910672525819992) (lf 98966516703378)) (node (lf 137451705688242) (lf 819754091852234776) (lf 137451705688242) (lf 137451705688242)) (node (lf 1827035) (lf 1080983764853276756) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 945857082320945188) (lf 17249050817) (lf 17249050817))) (node (node (lf 270359) (lf 878307492936286266) (lf 270359) (lf 270359)) (node (lf 8486430125394151096454) (lf 7600869292068403839004) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577781927) (lf 1044950569250971730) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 8560090982201348735014) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1089541) (lf 3244397) (lf 8117450199120411656248) (lf 1089541)) (node (lf 16040452239) (lf 1135026963804553306) (lf 16040452239) (lf 16040452239)) (node (lf 64327135158293) (lf 8265006135112823734324) (lf 64327135158293) (lf 64327135158293)) (node (lf 66528306159701) (lf 7969939270536971042824) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 13892722831) (lf 1135014318145765392) (lf 972885278900027460) (lf 13892722831)) (node (lf 135802102669491) (lf 8265006115321614434320) (lf 135802102669491) (lf 135802102669491)) (node (lf 138003542139091) (lf 963875879145603136) (lf 138003542139091) (lf 138003542139091)) (node (lf 114852675792889672658419804) (lf 909808495837659156) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14429905047) (lf 878307492130979886) (lf 14429905047) (lf 14429905047)) (node (lf 532543) (lf 1135007169977434136) (lf 532543) (lf 532543)) (node (lf 843877) (lf 666607518017028104) (lf 843877) (lf 843877)) (node (lf 3440913) (lf 945863679390810148) (lf 3440913) (lf 3440913))) (node (node (lf 1564815) (lf 900827140743299136) (lf 1564815) (lf 1564815)) (node (lf 128106595147973) (lf 8043645193033766928412) (lf 128106595147973) (lf 128106595147973)) (node (lf 1080992019110461640) (lf 882780298319003656) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3375425) (lf 91266713354278) (lf 3375425) (lf 3375425)))) (node (node (node (lf 9597689991) (lf 3375481) (lf 8560280143281303289912) (lf 9597689991)) (node (lf 102816619602099) (lf 810727101253746704) (lf 102816619602099) (lf 102816619602099)) (node (lf 103367511432038939215052822) (lf 98964100251700) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1135041812513980596) (lf 972858889278357524) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 1204243) (lf 13086916632) (lf 127556905664586) (lf 1204243)) (node (lf 4362543159) (lf 963849493148254224) (lf 4362543159) (lf 4362543159)) (node (lf 68725987057755) (lf 9298167925027583557696) (lf 68725987057755) (lf 68725987057755)) (node (lf 1056879) (lf 990873289130475540) (lf 1056879) (lf 1056879))) (node (node (lf 6107144219) (lf 864790095440904244) (lf 6107144219) (lf 6107144219)) (node (lf 1153027620231119008) (lf 963880277192015896) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1990851) (lf 115455096930340) (lf 1990851) (lf 1990851)) (node (lf 3391773) (lf 884772) (lf 3391773) (lf 3391773))) (node (node (lf 15100813457) (lf 105564055994432) (lf 15100813457) (lf 15100813457)) (node (lf 6107553867) (lf 9298167905236374257692) (lf 6107553867) (lf 6107553867)) (node (lf 8389533805) (lf 7969741112153366380552) (lf 8389533805) (lf 8389533805)) (node (lf 3293511) (lf 11140956198) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1677860873) (lf 3408255) (lf 111057922768956) (lf 1677860873)) (node (lf 33538661834773) (lf 8855139796094808195088) (lf 33538661834773) (lf 33538661834773)) (node (lf 66526426882133) (lf 8855337975369133785142) (lf 66526426882133) (lf 66526426882133)) (node (lf 1112522164304265398) (lf 97866467393556) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 15944596496389) (lf 819744752848519196) (lf 127557845188696) (lf 15944596496389)) (node (lf 106115288719541) (lf 1008892084880637976) (lf 106115288719541) (lf 106115288719541)) (node (lf 68725718556701) (lf 1080973869785677896) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 4026875940) (lf 1958111) (lf 1958111))) (node (node (lf 51131384569877) (lf 864791194952532022) (lf 51131384569877) (lf 51131384569877)) (node (lf 109964384813188) (lf 117655797940248) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638241477) (lf 127556167467068) (lf 15638241477) (lf 15638241477)) (node (lf 3424553) (lf 828753594659717158) (lf 3424553) (lf 3424553))) (node (node (lf 819750800901554310) (lf 113262784872526) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12322920488879339945998) (lf 8855337970971087274030) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911023) (lf 101164197019656) (lf 16040911023) (lf 16040911023)) (node (lf 3342675) (lf 14764703786) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1335429) (lf 3408225) (lf 7969939293626715226162) (lf 1335429)) (node (lf 58827831894059) (lf 1080981569252753494) (lf 58827831894059) (lf 58827831894059)) (node (lf 981902380672499858) (lf 7084369478396991160372) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16577896691) (lf 108860778528776) (lf 16577896691) (lf 16577896691))) (node (node (lf 1187973) (lf 963859940119330832) (lf 118760409858116) (lf 1187973)) (node (lf 101167217918100) (lf 9297969740255699828752) (lf 101167217918100) (lf 101167217918100)) (node (lf 123709622509769) (lf 9298239979323086733370) (lf 123709622509769) (lf 123709622509769)) (node (lf 16846315707) (lf 107762072190996) (lf 16846315707) (lf 16846315707))) (node (node (lf 1237015) (lf 1080971123422527516) (lf 1044956067077619804) (lf 1237015)) (node (lf 35738222026781) (lf 98961684070424) (lf 35738222026781) (lf 35738222026781)) (node (lf 12987084341976450695256) (lf 1135030259721961556) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 1157563658807279808) (lf 101162317971492) (lf 1157563658807279808) (lf 1157563658807279808))) (node (node (lf 778267) (lf 107214866645050) (lf 778267) (lf 778267)) (node (lf 48933166964805) (lf 8855247889082935050268) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642343) (lf 7231790284410349322248) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506487) (lf 7231952430489609371686) (lf 3506487) (lf 3506487)))) (node (node (node (lf 2483200005) (lf 3408241) (lf 8117477220718175928376) (lf 2483200005)) (node (lf 1433745) (lf 123156242038880) (lf 1433745) (lf 1433745)) (node (lf 64327403610181) (lf 900818887158333492) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528306045013) (lf 8560262102494514708488) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 13892706439) (lf 95662008287256) (lf 9003002007648207601732) (lf 13892706439)) (node (lf 100617327796375) (lf 7600959357463881646096) (lf 100617327796375) (lf 100617327796375)) (node (lf 138003542139035) (lf 105561170018368) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852565098911132447113276) (lf 127553281785876) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 48929945329673) (lf 963877534318641198) (lf 48929945329673) (lf 48929945329673)) (node (lf 1581247) (lf 102262634922008) (lf 1581247) (lf 1581247)) (node (lf 1892581) (lf 9127583752) (lf 1892581) (lf 1892581)) (node (lf 3178773) (lf 107759387836452) (lf 3178773) (lf 3178773))) (node (node (lf 2214830097) (lf 105564055699520) (lf 2214830097) (lf 2214830097)) (node (lf 128106595147913) (lf 9298023790048298139676) (lf 128106595147913) (lf 128106595147913)) (node (lf 1925227) (lf 972852292208590856) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 7748515307749944885286) (lf 3506497) (lf 3506497)))) (node (node (node (lf 11208351879) (lf 3473785) (lf 1098979471933669432) (lf 11208351879)) (node (lf 133603213615283) (lf 927820693310210064) (lf 133603213615283) (lf 133603213615283)) (node (lf 119311441748119) (lf 9298122882434240004148) (lf 119311441748119) (lf 119311441748119)) (node (lf 138554908639412) (lf 1098959680723779604) (lf 138554908639412) (lf 138554908639412))) (node (node (lf 10134659219) (lf 119859854393368) (lf 8117513259410799607882) (lf 10134659219)) (node (lf 8120639543) (lf 1080943083460100112) (lf 8120639543) (lf 8120639543)) (node (lf 51133398294557) (lf 963880277192114248) (lf 51133398294557) (lf 51133398294557)) (node (lf 909375) (lf 828753594659684388) (lf 909375) (lf 909375))) (node (node (lf 10537361555) (lf 963869287243235380) (lf 10537361555) (lf 10537361555)) (node (lf 614467) (lf 1135017065582231576) (lf 614467) (lf 614467)) (node (lf 1876069) (lf 12819152934) (lf 1876069) (lf 1876069)) (node (lf 3359007) (lf 1044950569250865188) (lf 3359007) (lf 3359007))) (node (node (lf 303139) (lf 109964249694280) (lf 303139) (lf 303139)) (node (lf 981897982089117834) (lf 7379508373079091216430) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7584211047) (lf 9002758780282980319240) (lf 7584211047) (lf 7584211047)) (node (lf 3391821) (lf 8560262118987189125158) (lf 3391821) (lf 3391821)))) (node (node (node (lf 79174032212100) (lf 3539327) (lf 14764703804) (lf 79174032212100)) (node (lf 64324987412501) (lf 6715398548333900709904) (lf 64324987412501) (lf 64324987412501)) (node (lf 53332287348761) (lf 100063611879478) (lf 53332287348761) (lf 53332287348761)) (node (lf 113643749955258445950943320) (lf 828743699323617300) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 46732801155093) (lf 864776894858919964) (lf 14764834908) (lf 46732801155093)) (node (lf 12886417590) (lf 810743593928343576) (lf 12886417590) (lf 12886417590)) (node (lf 139103053766813) (lf 1008919572671791182) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067577) (lf 7248101412) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478164998020239958042) (lf 107214598209590) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 98531217821735768226848834) (lf 119854821228568) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449944167) (lf 1044943978019749958) (lf 7449944167) (lf 7449944167)) (node (lf 3244331) (lf 11140415526) (lf 3244331) (lf 3244331))) (node (node (lf 8486322024707295297670) (lf 117660831105108) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1071978770998051014) (lf 8265069182209072152622) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 62129856946281) (lf 9002839845076273135624) (lf 62129856946281) (lf 62129856946281)) (node (lf 3359063) (lf 828760191998033970) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1335431) (lf 3514795) (lf 972878680487854136) (lf 1335431)) (node (lf 1433647) (lf 1135024764781297750) (lf 1433647) (lf 1433647)) (node (lf 48933972369477) (lf 837768492375031860) (lf 48933972369477) (lf 48933972369477)) (node (lf 16577880275) (lf 7969903241739952013320) (lf 16577880275) (lf 16577880275))) (node (node (lf 1171471) (lf 1008895936393117712) (lf 134153572876356) (lf 1171471)) (node (lf 134152768102548) (lf 837748701165731856) (lf 134152768102548) (lf 134152768102548)) (node (lf 15034163400) (lf 900825486644019264) (lf 15034163400) (lf 15034163400)) (node (lf 9298289549712696230074) (lf 8560172037099036901396) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838675991) (lf 1135014318951071772) (lf 5838675991) (lf 5838675991)) (node (lf 68723570860061) (lf 98964099989528) (lf 68723570860061) (lf 68723570860061)) (node (lf 12987084341976450662432) (lf 8855446079352376918102) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 3260675) (lf 491556) (lf 3260675) (lf 3260675))) (node (node (lf 1319067) (lf 1008908582051905594) (lf 1319067) (lf 1319067)) (node (lf 48933166964745) (lf 7379535384781250838556) (lf 48933166964745) (lf 48933166964745)) (node (lf 66528037642313) (lf 8117233999950018412552) (lf 66528037642313) (lf 66528037642313)) (node (lf 3440955) (lf 8560118003799113007142) (lf 3440955) (lf 3440955)))) (node (node (node (lf 10000343173) (lf 3506545) (lf 127555697705016) (lf 10000343173)) (node (lf 1974417) (lf 131952335061104) (lf 1974417) (lf 1974417)) (node (lf 51132995510293) (lf 927840484922605620) (lf 51132995510293) (lf 51132995510293)) (node (lf 112434676557187077582389300) (lf 9003056017858387312648) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1224996691971784712) (lf 102265520603160) (lf 118760544075846) (lf 1224996691971784712)) (node (lf 9076653869361651925142) (lf 9298059812248247402512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 963875881427320896) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609606975708) (lf 8117513229723985657876) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 84628054144109948558278664) (lf 1008913530592428078) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1581121) (lf 105558753935384) (lf 1581121) (lf 1581121)) (node (lf 1876131) (lf 747678908379611156) (lf 1876131) (lf 1876131)) (node (lf 3326229) (lf 972888576092618788) (lf 3326229) (lf 3326229))) (node (node (lf 4362346521) (lf 981890282822516800) (lf 4362346521) (lf 4362346521)) (node (lf 128107668906121) (lf 981870486714220572) (lf 128107668906121) (lf 128107668906121)) (node (lf 7449960491) (lf 1098953083654012936) (lf 7449960491) (lf 7449960491)) (node (lf 3195205) (lf 9002893904764476096550) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 1044942872669356092) (lf 13356032135)) (node (lf 8929061900174174208146) (lf 1008885487810838544) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 9076798002144061571270) (lf 8855446060660679245876) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 7986896951) (lf 7748380189865518874644) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013723795) (lf 131954482479128) (lf 990902975944425546) (lf 12013723795)) (node (lf 66524816023605) (lf 810733698323546136) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510321749) (lf 1135017065582329928) (lf 6510321749) (lf 6510321749)) (node (lf 2105583) (lf 11140382756) (lf 2105583) (lf 2105583))) (node (node (lf 12550627475) (lf 1080962877555081268) (lf 12550627475) (lf 12550627475)) (node (lf 1663171) (lf 117653516222488) (lf 1663171) (lf 1663171)) (node (lf 7047258149) (lf 11946156082) (lf 7047258149) (lf 7047258149)) (node (lf 3490079) (lf 1044953867785797668) (lf 3490079) (lf 3490079))) (node (node (lf 1466531) (lf 1080973874818842696) (lf 1466531) (lf 1466531)) (node (lf 6241738821) (lf 819750795330633774) (lf 6241738821) (lf 6241738821)) (node (lf 7449731119) (lf 990866690986557448) (lf 7449731119) (lf 7449731119)) (node (lf 3408207) (lf 9003056034351061729318) (lf 3408207) (lf 3408207)))) (node (node (node (lf 109960827576454) (lf 734172510832263184) (lf 972892974139195452) (lf 109960827576454)) (node (lf 64325255864357) (lf 7895990169053459496976) (lf 64325255864357) (lf 64325255864357)) (node (lf 53332287332425) (lf 7379562422871689527354) (lf 53332287332425) (lf 53332287332425)) (node (lf 113643749955258445145505848) (lf 7969822183543728963604) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 83418980840616371656237074) (lf 927831143905607708) (lf 16375513196) (lf 83418980840616371656237074)) (node (lf 33539064487963) (lf 927837185984806936) (lf 33539064487963) (lf 33539064487963)) (node (lf 1135030266232520860) (lf 1008919574282502222) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034801) (lf 972875381952888868) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572230805) (lf 1008913531129298998) (lf 121506572230805) (lf 121506572230805)) (node (lf 98531217821735768159698950) (lf 1135039055815114776) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 6912794663) (lf 14496292952) (lf 6912794663) (lf 6912794663)) (node (lf 3440943) (lf 91266713206822) (lf 3440943) (lf 3440943))) (node (node (lf 3825524745) (lf 123158389325908) (lf 3825524745) (lf 3825524745)) (node (lf 8781650092016033906830) (lf 1080959575597416494) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1657395039200723052) (lf 972852292208787464) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3539287) (lf 11945869362) (lf 3539287) (lf 3539287)))))))
set_option maxRecDepth 524288 in
private def p31635 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dba3fec81f0ff91e4e42a8792a4970dac733c7c51091397e72f8e66a49346fc3b652478e7a2122118c6f3046206c2922c05f0b220e4a921c1df0d261a3413040b1816a02c4016436b86a60daa920c545004246c291fc5050e12146a894c163225142868508421087610dc74c50a1a14210bc2158e9aa1433af422190a09f6f1a4427b86c288330d8420c4e5fa47e397c2218fb6a47f10bc2158e5aa47b06e418b923b829a05d291cc42f21451fe63808509246e100c403880910da219440a87f923ce063c22647558f761d5290dc1c7243548de0aa868b080612a291ac693061d39467288f2f1c9210a4799451f8a0a147a1b8c04106e148ce2c385b0a4631224240846f16d517862f185e10aa948be40c885390aa214a916c5050376138c28d522b85da0b5c1748b22a453161c2d6522780a6489601f8076a4473a8c8588423215142de76890b7085a442a908c6dd0dc61afa7e9c3530072040439f836a8833189c20c4c6d98da48427dfc70b0d81399e7338fd3085a3efa20cc0e7083148865b3806f1591487e5aa806f1579487618b8b36a4371414384851b231e0d1a90cc14f0806129a90bc9d1062e26a290acb7b00de2b52909c545004207d2188c33906211dee3d6877a98db0b9c16a8c6ca4232cb41678b48a41f037420d520d8032008403b520b807e0434904c01d00ed481e288850d0931481602981f4a407143c2888414a403163c2c586f28497076c12551ff884610b47084c8f978a323c18b8cb6a3fb0d8406e84189eab1a4c1884e519eaa39342128e509eab10fc2168f54869f1c3c1a751fb86c210628a1c1dd0b0e07c23bed1430ef947e6052822886270ce418951f786721a4c18951f58dee18d435950c78bde17ac2aa452d8e2214b2846d0c7215a0e8484650c7874e0e6c8634ce18922338260cc47d08ee11ec6754c17874e15741b542c7858e47d48fb8c1705d630628fbc2d105b230ca8fac2c7163e2c3c1698b10a3e71be435951f183b2021410e47c590261f128f7c0d3006e0a2421791670e76040239ec8130e7947b630386050de51cfe3e387ad0e7d47ae2a085430d3d44c62c891308dcf1b94373838107ed47a637486e50dc607b416181ad0465479e240851a87f7143405783faa3cb0cdc38a81d1069d478e38a852aa3c31c3c36251df8dfa0d128eec5050e0a1472364c099012a1b2402b802ca3b715840199174a3b31dd43b151d78c1e10ec068810104961e1439b51d18e2a47428eac137087604028e9c08504351e1642e8784a3a314340e8852ca39f473c84e856721fd473e2b08563213d4736073841c854f0ccc153518d865e46328e5c35d00b202e41c94fe183b2076c7f041f383ba017c11681f2a3930aac89851c7a12e0f9487651c581160f5a8e1c15d02b20f5a8e0c511025a00b40ab81b0a37f21b43be51bd8a0a14740b991bb902e46e6432874ea31719748c551b7a2861f728dac68f0d1a15528d9c5c30be546c60ee81f2a35f022c1ec513183ba44c28d5d1a72356461e8c383e11f8246b60fd8f3ca3573f3c8d4c1fb1e9d469e70691a59c560f8470e51a3866e0d3a8d0c56d0b59467e0ca80c2a33b1a4427b86c4a337053c25551998bb618028cbc5db03d208a28a5c5130172452a8cac08b07b5464e27b86c6a32314140e3918d0a3a463e3db881d903e20728c6c1c70691462e19981e90bb608a40cc82a8a3131a2c0aa8306a30f3ed40fd8f2ca30b189c073825ca307185c329518184ee110c0688102a2ff15fc025837ca2fb0ae4379517b8d261bca8bcc7f710da1d028bbc71b0f7945d60eb81e5850a07923e0c7c1105f21344175173850a45c635486448e431c844238644a2df19b409782bea2db075c0f2516b8036004c03d43738a9e14ec1b95169885e034c08151678ad20a240f251658cda04bc23151638376067428d875710da20528b0c1030e771d9c419873aa2bf047c32d915d828a456e33f91598e92207c42c5157877e01fa08ac333023a1974154867f0f1e21b4427410f8d22130a040c115002a043a03fc081002201fa8aac50d0a59454e2c382b100b607d2085d14d021545461ad83b906e1453e34d830ea29b036406b81b0a29717c41fd51218a2617c41ff436f86b60dba364c17d030602540d880d722411b1e36386db0d9144860ee809d005a05f40c19120a293017401651478a260fea3e7c8130f9d451636c860110d6450e43688348f930d6c1b9471b8e361f228a0c0db02211f6641e87d8a27f0d6c89f477590ba1dd2003c007000616ec10d47eb8e421faa3e5c57906f51e2639087888e3b1c743e5513f8ae20dca89ec0db022544ee3c38777909a1dda89cc0c7226f206c398c83d0e6104b6094812d005944d60958127005944ce348815d098544c602f81f4868f0cbc1a347278e0a141c05281c50a3a195e40d87270e62030a328c6570a761942163c2c722620b941668b22a2630b1c63682cb16910b1e16f82c705ba2cb2897c483090211ac5b7512d87ca389a895c15902ba0f6a892c43d084a4122891c399074e0e8c70c4ef99df2448c8928f2904ce4012894c6e10db60c4a77ccef904f6099413c8f06a24f1b8436d815b06214496135827f1df5448e8918ef9a24a09c41428ef8a24b3c641368ffca2473c247fb8275204d448602d81b0a23f01141b9511d8086044a88dc1c70689) (ReplayFast.packedGroup 6 0x1f1a96ad1370a3d4b4e8df872aa5a31a2c1e784aaa59f0d149378144a59b44d416052cb81560fc2964d1df01854b1e34e84c6a58b025c049802ca587049422752c1829a13a495fc1bb23754af68dc8176a50b176494252bb814a4ada95cc04301394ade1a392b5a51e030a959c5db2565488e95987b10da6488a959d29324f217fa433c5cf0df213c40a78687079e1ad443384aaa5631ad4434c75510d14abe0aa84aaa55b161c955c0532361497e92f851ca33f467c0bb52a98cda1bca953c58723614a9608f8144a5471bf41a352a182ba131294fc5d907dd4a762179094a537053c26e92998d0e12aa94bc2091c55219e3d68866a52b066409e460387020fe22fec6030d9e17f2949c1b90e0e0d1a948c4f50a554a3e39987b6a51b137c627527189f249c2945c709068d46ee8dd8176a5131c241a39287a31e1472942c0a707dd4a0e39880c4a50315b42d8527f9076180293ec1772376147293dc691098949e63dc8840a4ef073c2954743a3721d0a93ac2e7068149ce934851ea4e30734295526f8e921eda03dd1f900f549b62ec8600a4d71474934c81d107d499e11d807ea4cb177c1145263818a477c300526190321fec226525f8d6a49464238816a46f496c915d1370189488e42386b4a43307348aa51f9809e01440d851ef899214aa8f3c7230eb944e689c925aa3c7030c2ff91df8e6a21028ebc5e507f947562f28608a3a70e0423251bd8d0e20f28cdc0a70189464637d918b89d2146a8c0c0e70c4e097a8bac011003a044a364c0430d9108c619e8230a2c714148b14727899a1c9a8b9c1dd24a11fe632d87f8a2cf076c8eb515f837646f288dc2d7231531b623e915e982f428491148778a0e486243ac03123a921ce38091e6822b0b6408a48718ad245ca437c32f232121b6283923690d700d460b4865866a47e2431d22b18d9217e28691e290bb0cbc8ef485583ae47ba426c5c123a520f6283919a8f970d543e5481f806e459a409c56922e9203e01c91808493076c1244349865e0d22113c335044d08660ec8218843b076410e421b83b2086a28ec5050a390dde1aa837686fb0d541be42a986660aa2114c3350451088e19a8222854b0ccc15242a386660a8a182c3310609089619a8224849b076c12647bb865e446a1a2c32f06890d0e197834286830cbc1a0440b86b2102a1bcc35506f10dee1aa837a86ff0d541bf440786b2101a207c359081d10261ac8408894f141c25344ab8a0e12aa1f7c50b07dd1d5e3dd87568f731eec3dc47a38f761e8a3ccc7bb0f311dce3dd87728e971eec3a547358f761cd20cec81f03391d4e40f87528fb7207c3ed47e3903e1f8a3d6c81f101d1cce40f87328e93207c3a4400f8f5a003a3d5c7ad0f551dae3d6876a8f171eb43c5472390261c8a3f6c8130fd9013641e804c907720f441d47e1907a1f823e9c83d0fa51e0641e87808ee320f43b847f390aa1fca3fdc8550ff5211e43288629013219440447f190ca1fc23ebc8650fad1e76432879c904b21b4412472590da1c92403c86d100d1fde43687f68fbb21b43ee479b90da1e6a3c7c86d0f1d20ce4198846900b20cc40247a990661ea23d3c84d0f4d200e42f88028ec321743b0471990ba1c623f3c85d0fcd1b6643986d8908721dc36c482b90de1b62414c8750db1209e43886d8904b21ac36c46159086185229ac8270a69208e41285348ec3208c29a475f905614d23aec8290a6906763af819c8eb71d740ce47578ec20672394c75b03391c963ab819c809b1ca4026400f8e4a003a391c723001d1c7e38f800e8e331c64007474f8376141428e881710ca1d3c0a6817510c61a24359881510da1e6c13b830683cb075c2b081e4a4bb011c3e4430786620c1a184c331061112a628384a8889b142422644518a121142227c509089d0fc628583f0881b0d64206451b8a0a146a28bc5050a2d14662828518a47f071c91f5235867248d21b8c35b06e1043e287810e8a5b1434296434f866e0d3a902c1dd2409447e1ad911e9eab0ce47aa520f86c2483a8e4c5912391496e0e291dca31b1c248c651f18b8247c28e1c35f238547161af91c4a39b189c8e6519586be46528c4c331231146be1af91aea2ff0d548bf4373808a0dca8a8c56f22a1453e19c914ea26713dc8994233867a08ca1ffc51307fd49161af911e897f143c25f436d86b60db21eec35f07b90f5e1af83d687ab0d7c1ea43f98a260fe21fbc51307ed0ff628983fc857b0cec15e42c186760b02161c33b058510561b08414861f0ce4187430d86720c320fac1dd03e907c60ee81f083ef07740fb425983be096212ec1df04b910761b0841c882f0d8420b41ef83ba07ba1c8c35d0721119e288846688cb144423244638a22118a15fc33b057d09860ef826084b7077c12d425f83be097a1c9c35d07250e3e1ae838e87b30d7c1ec43db86be0f6a20dc3610835117e288845e88c3144423045298a1a14a2263c50f098d130e28784c28983143c26044c58a1e1312895c35f2255149e28685268a4b1434292452b8a1a14aa909c35d2489480e1b092028aa7154c90951658a2245928c2c1df230945be19d916ea2a707748a95259808e44fa92bc56d0c9d49560a0925390321d1642a8744a4a344c40fa8587078d07ce2c881f28eb31d640ce524f80720daa926c1030e7f1cfc1b5476f90aa)) (q (ReplayFast.packedGroup 6 0x4e960db8176a74715c41b653a18e2249da9cfc1cf0a594c260559308a29306c49b79148a73b16541e2539b82ce1a742615399838201c498a5397a51e0d220a5c14b02ed4e560a693938d120c1a42fc1d110bd4e46266938f879e43329c6c1cd0a514e2e0e79154a71307149965387838a147a9c2c11f0cb61132958c4f125614e0e3b5875ea7030914315829ca6ff15ac1b552b1863e4ac29bac79910414dc689a802d04a20afa8ddd1bb0a354da616c937099c30b6408e865d0551306623e84891a092dae60c8b7b16a211e45b54c1998323384690447fa6d22d9c23f8b5488e711cc9ba537d8cb64dcc42c881d0ffa147c9bdc18f089949b62d0926c88e712342395379825e119a96dc1c125b54dde0e08144a6eb4dd4672848f169d4dd623a847716a911ce245847316dd4dce32d867aa6e304749b2536f81ca03840d8536d89ca139c2668bcca6d712342418cdca6d3122c2408b4ca6cf139427384df178d4d9638081c1091e4b6a9b1c1bf06461bf416e8344a6c30ce40ad81b098cb02dc2f28c64a6bf056c189532380e24c8a733c5f101720ff231ece670c794cee092933aa6bb011c088535b8f3a1ec2945c1c725154d6634592aea6af056c7aa53558c3a194a98ec1b70df24ba22dac825263916ce2d985370b69467e0db87330ea6467a9a9c7eb08194d463ad80c28267071428280c50e561cc4392881b0266147a9a7c7290e8a04f29a6c07102894d2e07881b502e94bbe0dd92eea6931a1c35a53478dc6199c33691fd09854d1601f8078a68704bc2325341a4a21aca99fc7991085497e37d925ea67b0d841af84c0a677198c1535339a64a051299bc7570fc94cd612f82bea66705840d8532b90d205da958c14d0d124ac40bb53258e8a1ca23a7c4e90e9d4c5e0f38210a6231ba436252f7839a4b9a97ac37507f11a6e34d8312a51b00fc8fc802ca44700fc702d1f900ed313e020836e98671d143d98348963f38147d781fb1e4d1d0e0da80f3028e1d0c0b94225a37e089208dc11b01322c7a5ccd14d02212c7e08d823b189e30cc5cc8b1f05f2020417380f31cf546ae29c85490ca531a63fd881898cb0e141fe4c619c5236cc0fe8dcc98473ae487f8443085e4274874804506e60dbc5eec49708292a562b6865292cb20ec2fe496381e605ca08dca95023646ac61981c3184631a49388c610e12258c632823912ca2f7489bc51d18bb44dc9794963984631a454a811b235630cc0e1809b012a49c46308963251a1c240e1886f227208147a54c23952a46ac61981c30dfa308c632823917ba488c9794c23a35630cc37e811b012a2a540e185cf25d241ec5ee83191846056c189869d0d3631741ed914b25ee4342975c809102d488e39887b5264a0d228d5c11b152a08f411a8c6517ba46ac63492710e1e318498b91ef838a1c1498851ab952a1be497481bd163d45f60de8c4380de031208dca95173206dc8f78c33244631a408d8c650e1608e45ee80a525e61cac39687310fba46e440d87b522fa31848d584c909e64be462e8c2326161a4c8fb923518861b040d3861d0bca451c3298539232946ae0db86c50d26308c58f831724e945f638492eb0a39046e9118c6923de30cc5cc870726564bd4630870d023645f436290770d260c5c611517d97321c3408d850d067a2a540db84f318ba053c998831718461a4c8fb92350d82057c0b1861d04ba0274329803d008a14e48ca91ab045a45f2998c34702ee4cbe3a987b6a65b029c06152f7879e310a97aca95173247bc61981b70e124bdc2738c6525ea1472995c5f50485488e8f78c3317322a540db92a30f6e1d4c399832509e2467a8f7ca95173206dc11e823518ca2f7405291ef18d21c3c9118c6103a214ac26484f3189e31740a780c30e5a46e40b980f3163d488e97b8a94a3df2a5411a8bdd047a31945cc81b70df24bb49778c610e2a07448f792228f8f1f1c1b552e98b9e4bea938c70d24e11c7e3fb88150a3d046e26484db25d1046608d811904961e2438f4309829a0c22994c5db232e1df42ff532782ae05640164309863e0c22992c2e7163d4c8e08e8144a64306c415b82328eb71cc43ad531f90121f7a98ec8350bfd4c6e2d1807324c54c660ad91f6a62f13942668c69233a317298ac51f24a6051a989c6dd0dc61b12988d2ed24b54c3e37e8319256d259627284cd18d23174385919c92c730cc384896512c613240c081870a3a21bc40d873101864bcc04f80a717ba310c19e8513036244d4163530d8cca1bca985c3cf2613177c1f746218c421bca983c5df044d4c163db9303903a147a980c05500f14bfe34884f30d894bf63b1916ca447319454a8b99036e1be42e792fb17ba08d4619832524464a8a97dc0a50bb6478a97cc14d062e05da951c32525454bd640d823925e94bde27381b70e0a496c89c881b0e62030c0ca915f25ee30cc4378135163d4bde0db84e724b6206c39880c3014a08d45ee52f597ba1cc497952c1863e4b02979c0a501854bc63758232a5df13a437d851ca5db206c41d8731102a46fc05285db2332219410180c4a5d7132426892e98d8a1a4462e43098d120c22973c7110a554b961b29090a5c71ad4970c8470f611f4e3e9881aa5bf01c40625289838e4a2296ec1c500e2123496dc51f24a6051296cc04506dd4b5e0ca92b6a553144495447c78ed6) (ReplayFast.packedGroup 6 0x52ae7758e4108863b6aa33c42f28cd52a61d2843906d5529e2b383a506d5529625683daa94715442a7812d005a0e1c23253438cda4d0aa50c56d077e48caa4fc5810b061bcaa4ec61d0522194aa0cc4812831526e32e82a6a93313d497b549782ba130aa4ac1cd0a4d524e2a2853d0b55524602c81b0a91b5234738826d1c9d5236141826f1dfd522ea48948b291a0e8484d548ba9163832a48d49129163822a48d48d2115523e1cc8f3aa8135024139828920295026a048ebaa91b0e9c1cd90c0a91738a41cc8e16a9130a3c0c554878c42097aa42c513015e06c2a41c1bf028152060ee835d0b2246d2a3fc4d10a35234e46888d30aa951a60dc81c3037e292a836c47528d141760df8b7aa0b341641f283e120d9416682e83e320b12e2e5c5947f185603c459f547f81f203cc5884b8b95ca2e2c07b8bac9bff36dc6f2826d1bfd51f660680a515a944be20184d71d7d34868978b7b225e11c4690428d848e0a32a3dc5e90aa921be384886e87e3029c2ec83f0a8f3074438a8528a8ef18743265475811e12d41ed54738dbe1b9435f53338a1e4ccaa38c4cd24b551be0e591a2a8db11ac43692eb0a3151ae0dd8176a5f306e497c54698e024dca9f6c4170a764fb2a33c037051250e2125c60f04951c7e38081c10e3e4e12927c399249d476601e9462800300041b5481f83ae207c8ec884c82df0a1c0b75465862e040a321c42f0c85518e0299456a8c30aac12e801d280d05be0b786ab2871040601b8100a8bf0a540c48080a8bb0a3c8a0545b851e036ca2cc0430221515e065807698a7515c6298b1aa8af11d42478b18a8ab0aac12d5139838a44e29f8c1d90ab24fc2a29c14124de0d12a28c0d5289f184c3c5544d8c72346aa25c03f24120442a24c1c70e120d24a23d18f247d4cde3a08144a64b4cdc1f7413fa64a04faa22c3750789510e06d825ea88349a42ff543f85fa47c2a1ec61d01b60a4c12f482790a6209aa1dc04b0afe0deaa1cc60d248e45a2a1bd22f0cfd30662478c18a86b05ac040543385da31b28b1c70122c54d4e06993528e431c843e1441d8a921072a18c61d04bd50be9ea86c0a85b1b3c28e542b8202491e9238644a60f02ac98354298376509ea11851c8f7f125440187bea84b034c30691e6a4ff49fc1a45423a4d2180293fd27f0f69508697086b298a711f462952038c36480aa0fc0dd082d47361b091cca6631c3427c938ca5af13c40db86f9064a4b5c998541d8d3a059c189541b864a0c7c59854198a0a13843198873282f48bc33d517b8e1645ea3f6d36f23f5102e39e87ed020211f4205479d8f3a0c1aa0ac585071d1036081840d0fce1cdaa09c6eb0c11504634884bea81f075c40f540d89f60574281540b82ba131aa04c2751cdd501e15581f4a80b1a4c36054038c961b029bcc66d26f150068b6832b0f4f1e9c3b253f982c60c323c4c0d504da09349fc916c8ef300dc17e80d1043a1de43ba87890ec60934298916ca6ab0a4c9aa53ff895a483a9fec56b007645b29fdc703068a4f8c33d53f98f0a1d8a9f4c1b926614f9e005824ca7c71ee442d4831906620c23c5c24d0f161d7a9e7c7030cf64f1642d87b906914ed63818348a76712b46b9841aa61f14e42a4864ca3c702940e1930ea2e30c7c6404d7b8a8614ec2d84d77807a4f8a6b9c015004602726b2d3ef279e35926b7c61d0522096a6b0c42f0c1a45c26aec23f0b5d355e2e791e29aa300f46a5c0cb00f134d619e8337048534c617e93c48f9f186c8fd41f79aae4f940fb475d8f9e1d722bac7210f9907de9f481f70aea157c2ae8d4a8aeb35cc2b58d5083ef4fa46ab81f71a6234d49d985749a771e4c3944575a7ce35dc6b98d3b0736012401d833b067a07bc0f893f5003615042ba8d611aba45b46b7876305fa1dd438d91f106f635ec1f683d89a6b355c698833b066e081c10493b305ee34d26b1c0db04c1352608f93731a8b45640a04d43a75e1df44324c77859e31da698c33b066e218c17b8d4484cb12b420a41f79a62098c0fb8d4304ca4ed46a2426584ca3522698c2631a6209b41338d62a7ef004400e81109ac74ed46b14d3183ee358410493b31a614fd619c833b067a07bc00e82610a8607c20fbc33906760cf412d82590a8600740fb53f38a8215d48d783ed06f54fa66ab833b067a4fa429b81f0a7e316ec3b053ef86760cdc43153ed802a1f22981d3030f2d4fa69f48d5690eb491c43a53eb8a1602ac0ce53e986760cf43e4801103dd4f9e19d833d0b22017c0fb53e586760cf48a153e380f24f8600d809ca7bf15bc92e53dd8abe00ec20f83a30f8e45b29edc57906ed4f66256919499230c5c1928c90a7af01043e453d58ae2447a9e9c61b0c994f462b7836ca79f0cec19b82f6a79b039c3138260a79715bc1dc836ca79315bc88f5151808e45429e3c82f0ba14f160018005043a44ec12653c38cba338437f933e984b0c5c6124b9b831244725c4cb8b17120c645cd53c18ce6046a1bec3a10af201241be53bf807e4ef606e8110a77702a41144371877a0dc29dcc64310964ede3b5916c86e315bc1b85261887e10b4930923ea76b0cec19b82f0a7670cec19e93b180a607ba9d7c5db0bfd4e1623e9384a75b0c8c42e53ab86621a2441252b78e0e070c95b44138826119a310c6250c414ea634486b4a74f39ec82182891e19))) (q (q (ReplayFast.packedGroup 6 0x569e38087031995533638194cc815b02b403054cf8e06533a85fce25217e0e8487754d3838e06ec0e08ae499af122423e8cd6969f2d345a7846f16a911b6236847b0922121c684446da9a62d9c2368b6eab4b389484b839b217d568e7129097074e43baad0c1351d65567e9a184728b5715b42d5559d815a04ac03045f38a6e17ca7fec26f1ff93fde6698bb3063e320a73bd0271cee09dc7fb559b9d4e3ae41f08e9696d743c486583e1212d11ce2398b6aab3319247df4681aaa61a02acbc65b10552e9e18a832106462e9a5d8cb45036a2ec2a29c11f28a55656381870719dd564e865909707be43b22f9c5390be5324e0a7814d19253086ac98b97062e3082ac9c321062a2e8aab2c5452ac956462e183d891fb26bc47e832112a1563e0448087036154ce2409532ab1b11d45af558b834a0afa9b5d36b1a2a121c675558980460432ac3c48f091232ca6a2c2d91a895616aaf896eab070d849cd8a30ab031ff43db557f879e43426a2c6f71a89555e24495569a8b06d424480f30c66351215ec2c5057955f646482d912e155ee0ef82c2aaf307a46e9557781b62e6aabac4f90d8955ce2a185490be520ae28592d10d1620aaa6cc1b5068a1ecc3db87450ea653626a2c11d0cba3512ab8c2dd023555be0a69394aadb0afc15e812b236155ae40c851aaad318d4836486989de21a2a57c6ff0c6a173ca578678aacf03cc1b28e96aacb152c2f9543983b650e2929d2530a35558e0ad9561849e0c42aafc1dd03be0af2a6cd4d9028120ae404882aaabb16042d645ab8b0216aaa3dc5ed28f5556e761841f1d41556637886ef229a0432a29c1bf28a5555e07b86391a89514e078832128a55556021810caaa70d841ae845eaaa3094c15f4f4185a63d02aa7c2871ec15536345815509511b3607b86ccaa9704dc720554981ee168437f84890d9b18e40a34681825a119233ec6810d9a19f2aa3c15d0835551637d953caa870c6434495418c661acaa9fc0bb036154ce380863909be54ca943c1c706424a1aa9ec4e50a2d4afe95f8518aa1f1194a87845ea4ab070426f844324a954ee9689539a63e4c2aa9bc6330c6a2c5a434c6b310d205d2a9ac63b023551160319444aa67505c28b533f8d464cfa0bcc0f302f154c627b92a09a8b351433d552f8e02147aa96c023003a02eaa95c4970a59495692a8518aa53093c8b75527825e0b0aa92c1250899548ea929523172d549607880f31899352607986331a91548e07b8bc2aa4350247a88e4b04ee3bf2a8fc0f10281547637d84e10a35546e127829caa33545c67784871a31545e248848919b55316a628ce9092234a28bcd179028954561e790c8aa27047416c94f31e81544624b9342aa1f04a420d550d849e3d52a85c1a50585542608e949aa50f139c94387baaa0f1c0489155058cb6113aa81c84710a1448e0e09122aa031c1428f54ff823a0502661c4d3198553f63828516a6070d9427680f31d39448e670848f260542368469122a9f736cc79683a71e995396a728e2aa9f3197416c867ea9ef0e042f954f581c606c2a63c0af298d457632e811d22b953ce8ac8144a98f02240459485298e0fe22bfc6ad0d52414a1bfc57f06fd53c60b3815f083553be247870129db05148ac867aa9d704bc16054e9803a01e2a73c48d270d4f1e9e38764a9cb42741cd90c2a9c7068423254e183424552a6fc491022953760dc94db864a2172995d36f083505ee0a7932b269105e60bc818d02f5500e37286df2805051e34088590e92050e0a3818f028553660c981748e9f1bec3a74a899a522df423b8d2285970b2c5448a4f059a2942544c2d905ca2a22165ca9b02360b2c53154d785da2d1aa6ac05b03e9534e23c848516bd4b3e0df92cea9a3014423354b38e0252caa64c4030e3d3d96a648b7d1a32120c6944f45969233342418cb69e573cac7a28f3707be3d92a5dc05f23614c8e02d94baa2b719748ad9322a99f06fca66c34527c619faa65c63901ee122476554c9a9922de42408b64a993123c2448d12a89b18d4a2654198cba5062891ce3722463842a63c05d08b60e42a62c48d091e33ba23fd36b08fd530e07b8aaaa9831bdc31a867aa97f014c02882c2a97b1c040e0848f0a3d52ee15881f4a97311f495247d38fa6147aa5bc0311b5d52d692a851ea95f52bc42b54b3891650dea1b851e9e83197433f4f2b9e823ccc1f18f2a9e830f841f28f40a96348bc28f4827904e19faa57c83b0bf1529e30780d10499092e068824aa94714ec29b82ab280e514600e82608d930774364543986b25142901c42f28711e2630987888fdb480c3f6477984de1de2930c46b24c1352623e8d48a62b070498a537d88ea4df2a3fc665294551b6265946c82df10a40b74d61850e3582a0cc6f728314e6624693989a87176c6a15323837a4c8a959c70725654aee0e192ba8ff311d43fc474f863a1d3a8b3c27722cd4fae21b94a6a46306eca3f4d21a462348238fc4750e3d493e2ae924ea2f70ce48bd5395866a4faa9b5c48f26d54c2e055930aa5a3055496852f383864bca43bc4d710ed21ce2828872a32f0cd48cb44138cca104a951c31f27294a460e6929090d706e4951484d86a621aa0ecc1d910991eee38487baa95b02bc8eb51338a1e44ca4d5d4ad295e26ac18b891ca95f0c6419288f2a95b26344e9831f11e9) (ReplayFast.packedGroup 6 0x53d67968fbb9f6a07f484d4f339f763ccc0fe90b283e7032c0f9544185d22dea7ecc3312b2d3aa607983cf08063aa272ac705288253f26e8cdd11caa08240fd8fd88b17162c0f84fd39fa657e2a27cf951bd607ec784526b8e0a49ac2ff4f599eb257e2a1fc24f2469500e9bc84989fc716e42dd8fe2a3530a44161510b9c6e373c0fe8db69fbb3f3c8d48e2a9bab37547ee8f6703f638f26ead10b1b7a07f46ea510b841215ea7e9d2792bdd3ece03a81449f4316942d18d189f3716942d18b7c9eb349e4afb4f43884610d48854ebf887610cc2108ebe9e4f005c7cd4dd19ba236e40fe8e3a9e0b08140fd8fa09def07fc7754e559ec6080c77247c7a7fa15ac01d87c69c2b107c7ad4dab83d60bda3f6cdab05ed07ce11f81f28b573d0c1018edc8af73ba41018f6686a739e4741842b1cf907cea01955d012e1f242d583cb03e6500c9b5955d012e1f2404c8093047616ac1ca80c9019a08dc1e2956506a50fce069842d1fa50d4e3e486490dd655641a9829703be53d4af9805d2b220b044318f0d1c2a469a1a9c2630de21bac14882f70586017422d91352b561fb40ea83f31f663cb4b128f3d06a60f8477b8f271ece3d6472a8ee91e0a1704069857b05fa513a7d9d623234e00cc0fd916d0ec61da43ba87c52c423dcc7d18f87287e3eca0f9d4032aba025c3e481f30b55586e14f95f505313b5e14f8dab85560a726d2ced71bea36ec6d282011b5537d66fa820703f2374a6fad61b1be93b5e76b820b03fe081477341f383e60f1276bcf9f1dae080c78a4f9f841207ec7cf56258ac615747b356238abe15942b590b8ac430dac72e842d1f8d587e2c591b0ac3b3d3c1f08f3cac3707f46e24e339c66110c21690489c6740cc217902a9c2b07ec7cc4da39c2a365c6cd842b1b45385670a8443085a38ca70ace15085e383ab0cc42d1eb5585e2338498ac2b010c68f56139e6a3b6c1018daeac2337840fe8dc0ac1f1834322560dac1a380c6d681fd1b8d5836b068f2504063b62b06c1fb04123eb2b05cf2f1c9210bc79c56078b4253ca7cdc02903be043414e46ef9be23c440fd8f9a8b5708fc37286df0dde500c04982370d820db4ab285ab2c0e57ccac8960aaaeb0c5caba560b893e11fc5b5560984123d22b03c1dd18c1509e3829426ac0b38947a481fb1f913366b008cd88ddf08dc3775601ac0658046d9560383fe081476f4cd99f323c340fd8dee8ddf1b7c066852b09e64e2c66c80c92aca08eca01809701261bba8d9c5e9232a56a2377c6e50dbe1b0432486ef0b561bacaac849b23660a5c0ef812d08ce07cc63051b38dd6527417b9379025e07cc1614c61a3663182b00c1f91b993df601481df246a05a277acef5040608247694ef59dea07ec7be51b3a366080c1048edea3673d340fd8fcc93eb34844fa4a0787e646ca4faca0713fa11d44fa510dac02107c21b910cac0344542159102a9eb077ca7a55bf8c4e56faaffc0371b2d545e169886e976333bca8b8b52969f192c2b9446d88da2d3a577caef176157ce37286df0d82500caf955fd8dca57ee36f86c4abe71924a3d55878e0a508aabac14d27d1534e0df82eb2bf13d167a295872be52ec6a698bb0a9e71c0ca79834899cb4dbc20b4cd78b3e18025a7cb4f19ae33742388ce499b31b9436f9574917b06fc46c46ef8de21bbc99542d1917a0b425a8cebf08563a7223fc47f19b22d445b1848516f557e63838348abe757cc5a2557d88ca11ca45ec8bd05d655f2afbc7070bfd49a693485fcabeb036c08655f389022cfaaf8ccd908fe2d124b1c1b512c557be38385faabdb342423b8b66ab8f005c01481df2b8d5636ac68b62abd70d741ad83c295df534c0df81b915dd57a6343814f09ba12a2af3c7d7102d326637286df0d82500c32490c697ab0c5464c42d185a2238a5d2cbd506320c945d24bd597aa0c5c64c54f78b1253daaf2c70108ea52c483648438f3a2ad23c8c79129351e8e198865d059a091c42187990f46578ea4d95e183260c1a93ec1c509ce49f2a79d3e30cf9514e08f94f326e5462e37b848f231529a623e94528f3b29a4535831f15391e463ce8790abbf173c9d455dd8702119aaedc6490539576618d831d176d575e27a92a0abab0c8c18e8c84930f1c0c4c355d38f021e52ae8c03d0139344627884db09da3442ae7c4d3105529a618c832514d14eb631a86f703860b7c9d693e326e557361418ebaab9706fc0da8a6aab93137c22255c7821a0a5aae2c1c70a3d570e42386aea9eb53d401652878e124a1aae0d22b0a3950de380865b08ea50daadfc0e708351afe27986beab7b56f4adf8ab305ca2952adfc2dd05be298aadec11b15160bac527558b849e562c18854e3a9c645521bfc04b06fd01e601e8078a6d71b9436f86c099b311fc9b5849109123362addc017004a02729f0c01127c1568671295a1207505ee192817aa57f053495f48bdaafa0b4c45e49878dee333a168c9d105a2261aadcc31b190931fe18d8c7ea9eb1bc437780df29e91f4e24f903a87571f4c1d554ef838253baadbc03b006e3a6aadac703068955961ae9564ab6740541368f50ab5f3c7c7ff827520f9347e06e810c95132a2468f95af16f156c62e791189a3f123c23e8d1eab5f11d45b655ad88a60f12ad5c589072555961af95652b5302bc1fc4c21984230c4641831b1765)) (q (ReplayFast.packedGroup 6 0x2d9c5ac86ff0b4218045afd1b7261508a65b2870f160207a405285db04521e0c40e8b5f233a2d825afcb6528e238ca289d27116c607145b280bd03960d3c162870f066e2d9c2d0943716be19b4097851323a611fc2d98b4d00fe01cc71b451396ce2d8c2898469093e593447b83810c562c049bc8fb70be202e4b32932a9c6749c45b14c3385d246324e2c1e9014a176c43292d30189244617794ea91ef176c411c7052846593a257c4af08290d4e7198352900707a4a6f47a3ab7e4de23cfc3bb189d1e5614782f88f231684108478d88064e123bdc1430ec306fc6194737a0b241ea359cc4f0f920ec429d950e8d6340b4822842d1cfd185617494d68aef2df41738cd08a5b150429c85ac8897151429e85ac886b151c29f85ac867b4d0ca5d94ea860b0cf438885e70de50a361468ec9215e10b4881428daab610e421190a6851706fc0e18a5e832f006cb464153877248ca0a8c045013903f60b080e8809b0b34123865d0d121bdc31a95e12bc61e443c6884f10c22174146828b298219e435986b101d600dc0eb8469086a156426496cd0f3e4a8c8c48307060a06540c98197029205440a985bb29361e8c3ca87990bee15dc2d2820903fa1dec07e87370e72200c27284950a5a1d8438c8615089601323bdc469091e11f4296877b0f9a1c743f588f7104514b62968911138a272e0e5818a8a5b51e4296477b8ef61fbc3af88f7881218523bdc77b001e086c02685df06ed14b647b89cb039a14b2b66c6350d121bdc12382cd2bc6197442786790f1a0a2c3c981fd05491e4616682470f21578e3c7879b2bc559a6a5d80b92cd1463eb27918f2bf15b2e0ae81cd09ea062a2f7c33d0bde1bca8ddc1bb23755b2627a9494ad8f1c342798524821f13cc08756afa2aa149c35e864c82cb0594b57567f807a59fab60c49f09320e04b6056c5a2de56fc8b256c3839e149a970c6b325c256d2b60d6a707f95afe17791e4ad7b5adc32656bb82ce5ae634e8310a7af0f049eb83c8ad6f15b430453e3a7c619e2b5ac53f0aa21932b59c56d0c990e262f6838907f95ac60bf810cacaf1b7c36e9656ad5f0584016515b85b2456a971d2e306895ab69978344ac8b59142aa56ab870617b41fe56a987ee0fe437596a7835a119a963c691098d1a660b392c68d2b1a5434c8554ad4b17948a346c38d221b0ab51c0af07f95a8600b8029021956260099588ad3f114c25694a50a921052b4ec23729755a6e022808b013933ee3398cfaad331c349c556978e1a1492b4ac01d02195a4e1dd807ead230ec41b7568f851e0202b46c01300ed5a2e0218d7302195a2624b91d0ad0f110c14480fead0b141c284860d080d5a0e0658d76ad0301546a8567f811600b2b3ec0cb013959ee40287ccacf3021c0459146a7b7142c28493daacef201424a56758a0e14240698408ace71c442924c6980920de2227d50118d2113ab38c6a90ac21742b37c4f310bd456e248915aa86706f40379432acd3017cb34566d8e22179429581a307f959ae589806f151959a62c8838e949f01d40398a4eaccf19a423253b98a8214e42d84ecf8ad24ee2757ceaf141a292431c89689d5f54d4504863512a93a867678ea107be3abaa9ac6332a695996311861f0de5598e2c381f4aa07540c8fa56618c32185c379565f8d3646529a0c6fb09c218ec34493410a2d49960559264a60b1c240e393050691597636a867eacb70d240cc87b30e8a4d32937c2e724dd17fe2ec85fea72f070c9cb56598cb611f433f56578702474c0d683fcacab070c0379397a72e0312937c06f26ee49bc8c65653823e196c38183490f661d143fd885329064e14217867aaa0b047c23e9504a69b06f49a65651a4de57e2b27c705270d4f1638082df278a41b23bec5a10dfe02948cc877d232d593637f93871032206c429883b0cee592e36a8600ac930b148f2564785d64632b22c02507b5491e22e805d0721203e2b3880f0c1e491a85fc3952b4a4f4485f56438b1a1bca978d2f1058542ce2ed873a99af070c1a3473b8dfe335a07dc73b01f542968598429214959060398a96ac7f0ba4b03563d808e0dbaa6fc5a529bd1e460c7818d0f2157863d987af0f261e6caf082a6ac771b9436d8608ac73169c2d491b4820b0be48b740ff820a001407f54298e0a50a22fcc3cf0bb21be42e784d90d0e17e441f87ad0fc612acb1bc19507dd2f4e18c8bd2ac6b110c3e354a9806252a2a33c56928cd35862b08d608ff3132c3fc56258ad65892b0ac1892c29261e3808986ab9706f4ae555a78dfe569aaccc68d2b3155463339550aa130b64a8452cb8bbe4b2a9f5c03527d554c63489530a9d719b4a7554bb8b2252ea209c129082545261ae9148a64b142c992478b83b61e2a205c0d308154ca619a9328a6430cf49904119823a0462a68c05529a1561eac39500ac6758cc10382011dc558ce7af81f91fad57b617382e916cd3e66380851a9a433c3481f81fd1f313456690958d2bda3452ac6cc192b1958c6108962f8ede1ecab16ca191452100c502562b885a1f1ab14cf491f9207f4877562787024d0ab10cc17214210e420f8ec49f53420c7d481fd1e4158662d08d14abe707f483c55ef89b6139c6865597811e12ec0b45565aaca586472b55658856110c726505f9f463c6c0fe905e9cb7392472d81fd1d3d556601c803b1c95) (q (ReplayFast.packedGroup 6 0x273498e95a9112154e64e084f10fca24bc1e7953923791f660b5802700321f644e68eff847e0272433c35d06be3bfa3ecc7e5125e0d741af931d11221f64ad489b28fb31f9449785db0df213c41af83610a16219c4e08699131e2d6443093ab0fb227423f2c2370fc95c061ad835f25ca26bab7fc4f3263d498e37f80a70bb216849314a15856607d24edc11f08ee4b6a46bc8d70d3223024bfc35f06c2264434c89da913325fc9bc8a14911322249bc8898adfb067c8d156fbadf628e43828a40adf71bfc3808a34adf30d7c4f98a31272228f2b7bcdd51ba21ab4b0656f583960d3a866c3e121991f9611a87e491e323c49bc8908ade71bfca08c5a128654c7e1af836128214a7e94f931f107950b697b809c8fb30d741b0865d0cb625c49bc89bc8fab1f543ec87dd103650b41f756f1a67a2702b77c24f05311f9611c87e490d303e431d8868addb11844de539d804e0064938809ca63713d499e47e5add226cc4e685d91122029c1ad835d241a1f944ea86f92dc65bbc062931b0e6626bc41f939d0c011f964e688910fca2704b7196ec8fcb2244b7189cd2dd226cc05383cf253e1f9439a80c52ddf06f446456ed86be0d8434884bf099213cc89c89c6add317c4b7456eb931e1a1c34c89c0add30d741af80b907fd5b9e0d281a103155b8e448806f11915b861ad83612dc1441e883842d1d995b8688090ab08564442afdc4df09a6289299ec15d26794b4e27584d314614ade2528904a243026444a4eff8bca0fda745d38925a64c1a252c4a5034e3a2c4ff815d13f60d741af83f927222792745c099094a056c4cb81a7112a217c4dc8e8b24e24bdc5068a0506324ada745c35d06be02940538efe894b3a2c4ff84a510be26e2252d33d13f63a2c4ff9121141a1bf446781bf065e5b8c283835f06c2136404c889525ee28142e792fb2212437c49a84a5079e4d444f285f12dc14486745927113fd3a2e74591212632265a890c8cf2dca0704b7191211372272c50480eb05da1c04a5a5121a67a27ec2668709267a27ec34581550662233cb728e8b03825b8c28391210a3620544038725255e57ecb7056e5891e2822b71c35d06c2047408f9088a2431a2c0aa83310382141c1ae83610dc61b94890851b102a201c95796e10e4a045c08f846713ed5b861ae835f013e0ffc1e789e4a24311a423b955313ed3a2e5048e8b132e4cf44fd8a0d099e233c0e0848f1f3220843dc912113720c6417587baa24320544038e8b132e4cf44fd8a0d099e0d741af8099047a225450292d10e4e279449a80b922413a2e5068e8b12aa5b8c0c196e113720c4c18686db291251bab70ca0d2dc2233ab71c8cf139626e4b70d33d13f6133c43782eb141142264bb937913ed3bfe4f2912112693a2e1318eff141a00ac00c8e8b064626e40e590889d17098c01580191d1627fc0e690898222062a745c54f04c614f477f8655141a4cf44fd84cf2112133c131802b00320d7c1b08f23051204447454eff84c6153c29e86530d8d3a3e1428efe9d173a1c74784a31d155b7e0ab810703155b763118414adb7173c93553758382462c9ba9508984b0c945c44ba797122e9c61256d985da0ba45a54f07a0863d4413c907c9c87390c1428e749c873c1c72b82711c853c1e13782871e0d5b5e37984b929355b5612782f8ada7425c87984431d655b4684f96cf9d7610b487553a986324ea21d5c48b0b4a0eaaa9fc4cd09ce137c5df5377891e047416c93769fef563ca9f4c97aa462bc407c8b1c97a70a5417c4ba39fee2f4c5d18325192d2f4e18b8bd2a5870624a4a51798cc6047c8bc92c2ad9b535cb46c0e722c959de1f09034ac4b3cc47a9842d1c9d588e30d841a9e6f588cb128f370ab23cd2b25d1672021321e1938c86abc719b417a55e18e1e5012925d24b0c89577e729826f1e0556361f090f0ab130254ac4555b843e52ea59fc229167d102e211840aa7cf0bf49f3821caa7b11f408f91792a092e760a78b9caa5f06ec268851caa4f3c7c1028dfca9bf0714a97473f8e7e03faa6bc66d2a4d531e25695bea9830e04b5152c980ae4b22a57c5c509660f6aa4dd66508351f36b3b87cca847186c995c4ad083539d673a82730506401273ace9304da39d2947d28f018134ee08e8d3b2a114ca619386350d714a4e18b9292973b06ec26891dd25d612a25c4cb89174e57645ce530d89be318a6abc5112619350e31082608fc31be46ab4191879e1a2c0aa92d11a8620340c887e107dd4b262c39269845646c21fdc1cf01160fec36f86f10bda531c9c5440d8a621032060c0c10322031a8e9c6ff0f661ed4429883b2313592c33f4757866604743ab45cb8c62172c35751038a36111c3f88816a15f1bf40a784dd27d1429e26683cf1a8538ce33382c10586094c17c4d438a3a4bac255422984522d9a593c1ff040619fa114cb270dfe168411d8a5904522bac0db823516020294964919896c711a48e84b598df2577a593c23d16c908a611a82288a2749a492d404d863a0132114cb0104522da40e5823b047a29645b280a50df2176c2e79329275e350c5938839107e20dc0f38853103a211c5b385a10a260b141a682ef162e54dca57867d0da211a435784c909ca14a45b14513a3ca53ac5b1958d2a7908a6114823b14b108a611e870f233a2d845b28235160208a42ed8b270a26) (ReplayFast.packedGroup 6 0x254eb7489e492a30d6c1ae939f12a524be4ae895891c7238c465892f11b5232e24488ca91c728e44a888e28bf30d7423495530dd60d7c1b08461035a0ffc0d286e3098e153c29e89fb13ca2814506864d079e17e42e7867321c1234e24088e29197282424789fe890b11a41ae836108c20684a95848513ae282424888ce890b1214244848713c1121647184851195152e192934b265e4d8a2a2c9f70a9e14f42a5854511a628724b4c3190319257623e846f119d234e24488d292b3282423888e292ab5b944674953a41a0f0a4a8c4832dc924be24088ce924711a4aa986dd06ba0d84a708460915f0f3c8de4405858a1012449c1b9029e05d2448d35b254506ae0d586f2910b0354252c2fd049a44ec8f844a382b60c32207c5090a0e103a202d1a305a1012e0eb85650b724e0c8b64021880a0e540258021003201f2202c4051e92224c44890ed01324cf425184cd09be27ea251d33d0946228444e933109b222ba251c4a3267a1294969888528f24e340c686dd2aa6282450693ad13ed221651e84d91449129699e9331144a134c25244a3a67a256404c888509461364266896926622572251c4a30096018c2a7853d06b642ac49187c712ba5b8499886549123224c202804b00c613240c4892f01322214251892312ba4cc444889549247071491585188947029c25189532dd2248a497c89303123d241ad835f20ea0a0c74d8eab07c23b22448c54f0a7a195444848fd850a0a0c76548938096009c00c967c90f308f40c64553984a2e9a251c0a5015622142358952880b10141318f490f8e26cc2518553031243b22a9c02b00320432251c36121c610b4759440586b6425a025c35b06ba569402585531c4a0f4429e95eb0a8a21e471243d187a23f5c0fd8f5e87a308241018ee2809724bcaf5835d06c24de44ec804b07a21014177818d119627840df965313ad101681d83d1840a3d22025d5eb06b6012c7088f3106b6082444990ac809757ac1e8804b12a21014af582e1119510161b08f5306be3cfc4a88f2111fa0c5420284a312fd23f629e85450fca490477185b104063d7a202c951067e0c8ca2488fd13c64cc44ee43d1abd6012c4a883d1080a09b4104889321050f46af5804b07a2082410281fb1126412c1558fd6912714f42a288799aba224c03788ca880b1014015801902210f462a7802b003209741e88111080b0d8480b8e71085a275a1e8c95104da09cc746895104da09d4842897312a2091c4c8854f005609742a7802b0a7a006432a93570225012eaf589510a9e00ac025825d1bfd012e6db89bd1be215ac4dc95eb12a237fcaf5835d06c24de44ec835f1c3e38bc70c88790a9e00ac1a882ab04be373c17d804b12fe1014201836b0f7a1c6c38c83d1287526f61b08e2f2bd625442a7802b06ba099c6f2825d04be4de417d89d912fe100c4eb49b9806a00ec6db49b386be0d841ef842521a926be1ad835f06c2424c21590d4931f45dc1b54971a6360272497c35b06be23e67088e1f07c238e2464c1bf05ce57e2448c35b06c2428485888099d9610b488247df8dc61b023ecc98b26f22882374c4cd2a750636374818d08d70d741af95a8831b1f644e38505031a27543f2892f066a0d844d980ab0fbe2704899931f0fae23e42648149037611ac28c88150e4a25c44de811f119111ae0c689d50fae06944dc87d9138e0d741b0846908d65bb23efc7d91366271c0c689d50fca24bc26683cf261654ec3ef87dd131e202440a8891263223e2448c83d0d9654ba3ecc6e9031a2754015801906ba0d7c1b0870d2dfe27043ec89af2716125c4dc95a924e2232408689bd13663aa447c47d9831a2754b7f89c10dd20d741af83952b5226cc4dc83cf2e011e36b5383fe8dd31f9412186e90f191f5e1af8361258d1ba644887d7138e071437484c90fca24bc3ec89c126161f7440a851d0e0227423ecc18d13aa0714264835f06c21a6489988f913721f649c449cd88d258823ecc98f029a1cb439891b9103651ac43992168faf06349ce89d48dd306344ea931f13821ba49ce89c68a1f0714061418d8a1e06344e387d911f2132426796f08f1b219c4d9450f831a271c37d850f1122071428e881b0e621f9449780a52dc60312287c50f047e173c4e6450f831a271c3c689cd0fb223e4287933d13821ba61af8867272226ca287c18d0d42143c25084fa8caf071432b851c8a1f27043f2892f0fb223e41af836128161b941ae83f7136602ac4dc86e90d32263c0ae850f031a271c27286fb0a0a4c7419a8021030e062404c88911fee071408b851d24be205440b87250fae0c041f58fed085a39a23c6c18d138e1f6447c90d9099202643c650d9831a271c3ec88f9267a270426790f68f1b1f9449785db11220714935418d831a1f6447c931b13821e344e685cf21b2273437c87e5125e0d741af95a925d2224286cc35f2afe26ca3c6c7d911f226e498d89c1039a1a842a7853d06be0d8443389b3079e5c04a9589bd13a21934201863321b106363ec88f9263627040e6818d09b226e4a9c886713660f3c94c9701101654ac3fd88c9137a1e344e855398fb223e44dc931b13820d741af8361139a173cabf89b32d5226f420190e892e30d741b0937912e20474464531d86be0d8434496ea8fb31f94497835d06be0d843ec831f131e1a64a9c89b310ce))))) (q (q (q (ReplayFast.packedGroup 6 0x205441088250f72177c4a58c330fc924060ba87d7123e0d7c1b0940b0dca0d741fb48f190e6070447348eb86be0d84341868b281628c2471c5df0bb627cc4338a4491b71eb443648998a9e14f43268485141a5b84518816b00560d6c00c8361021a239c98180f313c644bc24b8a208faf05d43eb87f989e213b450647d7848205340b580270032027411d818d0e061fe23e5c35b06be1cda0bac241090a05d4b7f931f09921f5c3e5823f047606340dc831705d2486c44c8a350b4253323e5c7d702ea4c7c264836122665bfc12089130e02121428b88191036214c41d87cb047e245a3e5c8e3090a168433f919905d21f2a455c24106b60e541b294930b3e426a3ebc02702ea00641b0913301390b4637f859f22b506460df95f882eb06443868027003249c44e388db115613240c892710fae0d7c1b082d12dd21f9419f88eb122e27b40ba83cf2c5a4322475c23905a322ac264819124e21f5c168894311d6219c49892d110221d5447892f903190b4645584c9032249c43eb82d1122e219ca9d890085a313240c887d7048223c44844175831a0c5c0dc82410e0605541ae836126f20b441a287b70ea61eb40ba92d101e62332484c18d062e1c0c0aa93e9031923c6938892e91b722ac26487d7140a219c4f282392a7624d2455c4c9032249c43eb824106ba0d7c37f88ab0e4e236c2e985d907ee2792393c24106ba0d8439348db8662009c00c835d06be20ac4f295a9013922ae12086ff0992064493887d70d16141c198835d06be0d8445588e311b620a441587ad120221b4b54890891b70d741af85d30bb20fdc48048ab832249c445588cb925e0632455c19124e2009c00c809d06ba0d7cad48317037213243eb824125f21d348dc88070f624b4443695b505a6248a450c5d910551f5e0c8824113f61f5c5149271121a13b444e823b031a0c5c0a686ff27d12276013801901391fe618b93e88faf064493886e9804e006477f41918dd2064411f8a25048221e43808485113a4e1c41087b9186506460c886e910f21334242923f102a201c9688867048212144f287f90fad064637488a104821c0c43389eb0322177c11c893e914327fc26987e5127e219ca9d89ea9113100ca9247d792460b4ca2447278cb6197484446e9919609041ae835f06c21ba43eb8727140a28d451487f92d522862393c6e90fae5ba4b7d83310482246c283868b0e4e226449f895911421b640528731018606f446d47278d16141cb7496fb06620904242835d06be133428b881d0e4e25fc41447278cb61974478872711111ba6b7d88ab0fca1ba42ec8191123727ec512893b113a137c8f748abadf61214455819113f6289444e84df0a2e206c39893888dd328d451486e91285232e23587d7046e232c2ec85df1285232e28596fb06620904242819113f62894514893b09be53f440a881d237e232c414823b031a486c181930691970d741b0865b0cba232a0c8c91b099a064248dc33104822264ae789fe91571b4c2ec8a351452071c0aa90a68faf5bec1988241090a27944f589ed13d214143fc84cb0d16248c28b865d103a20a42ed89312a2e1f92120c8ab013222ac4a88a3906ba0d7c12084fd145a1f5ca56939113dd1f5e48d8241145a053c4b88951147206ec4558a0909be2904b7d91dd22be205407c87dd023607cc4b989ef261608dc4a3424192e2246c45589511472282426f848506be0d8434c87d702920904b7d91bb0476485a120c9a912a228e448d81bb1156282426f8485257e090490b497192a222ac281823f138122ae45589711482275c11c894693af254451c8a0909be12140e28c5d0a3127461af8361098e503425f497192a228e450484df090a071428c881b0e6225c44a396e9271227ba4b8c705090a0714976851892a3274411f89d110ce27bc013801906be0d844eb895112e243224ebc9d110ce27bc013835b00320d7c8488971879e25c4516495193a228242a7802b0a7a00641b2842b085a27844a88497143a100c51696ff293219344eac10d1d752746013801913a22924938809d13a22924b7f8a2d0e1a28241ad835d06be0d84ad4938b13de0f3c84890c906ca100c4f08497143927465208a090a9e14f41ad83610d42173c32690ff213a10ac87449c7a4ee02724e0c54f0a7a19345208a0906b60d8452484eb0b9e442485a842b22311e361ae835f06c21b8c372878c937b0704a5a497386ba0d7c4b949b98e0248c23e5c7e511d515d62ad85750f951f661ae83610cb61f623ddc32305be1eea4d9c2e105da046a4bac1c524551c4e389946e91330d741b0865b0cba22624b4c7e30f5a0f3cb1b929892ab079c932493785d6537246bc35f06c2235a497c027003226ca493c31f2475248e1ae836112ea4de44f3488986ba0d8444447d98cba1f62478c35d06c2249c9bc893691c70d741b0865b0cba23c2469c23d12d1232e508937912f51516ae18816890b12144aa88d3090b11a41ae83610a8a11840d084852aa61b7429488db119628e20bdc1b90e0e05ea242c4850a8b24bc2a245f9864a42ba242c4690a9e14f41ad8361124606244719331090a19344e685f91411248e23495530dc60d7c1b0835d08c20694263892309f926ce11d809c910b184c44248d38906234a4bfc5d307ed25ce05783fe92bb1bf49cb49598bb2176c4f596e9127d) (ReplayFast.packedGroup 6 0xd741b093791306197424288df023a0b6492a867a80430d841ad9095048205ec07a8175134a0d841af86991452134c0108351146a112c32d815b0a9e14f420286530c9a3d54a86949d26aa260cb7a8125031a49841698e7c8897196c1b0835f0d3228a424286330c7229144b0869326ae558c1228983024a22243ff87f70f322054153923f10e60b140c681b3069d10161b090ea86a300841b0835f02ea03d44d2869902f609042a7853d06a258b4938864d148a18cc875435181ea0d4420289ec86a3008407a836106be05d44d28699145205ec242854f0a7a0f3c1a8962d08964cc44d7864d21b9112e1e7835b06be125c97289de86a30d841af90c8804305ec07a836106be05d44d286991452134c1208485122e053c1a88a35089627b41e7802108d658b450c84a710161fec9c288de88d7245c015835b0032125c08688df2ace277a225c46b113910161ae835f06c25aa21a8c0f506c20d7c0ba89a50d3228a448b817b0482121401380190a2a1c0491684fd102a1f741a88943261627b4235809c86a30d841af869914525ba49c889ec81eb101407a84c902f605d41208485004e0d6c00c835d06a218ac225809d09f24c6444689a12272593445580630b2a0f144c8435182ea03d4202817b06a2112e06582372482112c63043518992009c00c835f013a54c427c9319031226844ce888d06a247bc4c996e9125510160bd82410a9e14f432684050c6614d62e790fe880b153c29e864d01ea05ec0ba835d06be0d844d686990a0228c40c4835113e60fdc372935e86a30d7c1b083cf21a63a9c21790c881eb05ec120854f0a7a03d4326857d06a20d741b0817b0afa14d40ba89ad2b06100c51093790a9e00ac1af85b502b64d7c18686e30db61e3412e846713e606841e78405291240da2dac36106be05d44d6869902f615f4013801906ba247c04e88992b525be22bec7f909d6228448f40f581ea1a4c362870d090a009c1ad801906ba008424f9319013a032c22583c481eb4c7c0bd8175133a134c29a80f50d8d14d61ad835f06c2435c85183e1221103d6315835b06be05ec0ba931f133a134c12086ff090a0d741b08403133614d432e857d0b9a1f2c98984671e56045c46082d90cf6216442787490f1e0a9c3c480f50066050a2bec35f21be0d741af8361079e5aa44c9453586ba0d844cd937912d90d4631995b082f705ec5068175132e4c641a88a0502f628341b0835f02ea265c34c857d09fa14d4363457d82f628343868175132e1a4c3608351140a14d6315890504821214497818d037258fa1a8c175132e05ec50686930a9e14f401380190e1621e47df86c50c56194c77f84c904821c0c0ba89970d261c9c24284f92ac627fc4bb923f05a6505a0bdc36106be05d44cb869913f61c9c12086f70a9e14f4350864d0a6a05ec1a888672afe27921a8c9050d0e141c502835122420cbc0e192fb0b6a24d42ec895286a3281434385070fca24d419a835082f715f40ba89970a9e14f4350864d0a6a0d841af869913f61364013801902d6140404e93a1140a05ec465457d82ea265c12086f70a9e14f4350864d0a6a0d841af869913f6136434385070e4e12144ff84fb256e26e440a8817100e211c457934913ca0c94b74818d126a0cd42be88248a6b0d841af869913f6173c502886713ca0f3c86986a920d105d612083310fae174c37b886d120a1c9c0ba931b13f6136429a85cf140a219c4f2882b0bbe23aa29ac5d310da1f5c0ba872704821bdc482931b13f613642838689066214d495788070f5a218441493a90fca063449a857d8bb608f45024535920a4c6c4fd85070d120cc41e789e52dd2219c49a8a0506a3176c2da417590da1c9c3eb89050482174c37b854f0a7a05d4326848513fe13944698eaf0c6218b444a835111c61f940c68935256e13ec4e886db28de0bbc467897703d2448a1a8c4e50a0a241443d8689066212141a8835d06be0d842e486a907c2551440a92b720d64194403882503124abc2be8e8726a614d244ac1750a9e14f432687d70ba6090437b886d11a63abc4ff84e5120a239c2e786a9140a026411e8895031a4aec475c2391269239e4ff890505f612142a7802b06b6238c0c692b709f6274436d946f20c23fac17782fd04c24022471d3a924a248fa469c9ff06b6238c85d835b0b9e2814469906291c71a24242835f11c6239c2e78a0511a641c2473c35f21c1238e27283e10a8a5512436c24102ea174c2a7853d0c9a18cc1ad909f06be434c1f090fe8fb3126401045d382ea0d741b085d326f228843eb891f0482283445087d9146221b4201880b0ff64e1447347d982ea28343eb891f11420d741b085d326f2288428488eb04821f6419884852636240451e89f30e022422450c4c9267a4b4a2e9c7d702ea247c50685d3147a4c6c96981750fae247c2e98a3d263628c41208331141a23ac4c588e313e60f3c0e687d9090a0d6c1af92d110161fec4448a2111422914a9592e513c5228619886ff1141238e28387d9090a0d741af83612dd2219c4a58a4511c61bfc41487fd11125aa451045d382ea1f5c48f88eb04821f64506833106ba0d7c2828701121a28c426588f1102a20942e9891307ee27ca489c4cb11e2205440392d0921b0904380850502ea1f5c48f88eb0fb20cc4242933d120213244f989098a2e)) (q (ReplayFast.packedGroup 6 0xa400b87e491c7077c441831d064e222c251887e90c3007c00b8077047a031c0ef81dd086a238c43088a5115216846dd8dd31bd207a413688872d7e220a471c0c703be077446e88e10b4236ec6e98de903d209b445d96bf1171218611e8435003e005c03b91e50aa2077c014853f03ba06f443082f50c9e535c3f2895f02361be42d0943312ad218611e96bf10c25ad47934861818e077c0ee886111c62024473898103d2370c17e8dc091cf031c2d089c5130920260ef880891c7031c0ee89a3134e25ac2d0957891bf227c46c806f047a28ec51b889f003e005c51986f900ee23640de843503ba369416280c703be16846368dd3142607a4a6b897c91af01bc46c48d383fe3b8a467c5a10c0123360ee960c9197535c24c48c183be0774a6b89f49143165430040c7818e08e445048b589025472455c14d24f922860638237111922760ee8fdc9133270c4628477137522560ef81dd1f163bf40fe90109127029c9cb488d803e077400b8077086a3182444cefd1e1a09a47254881921e0c5c4cf487b8d7222fa43cc88f11160c5c43f486d838e49aa433c86d1446219c487486d90da242c265890290db134427189f890cf135c4fe485d838657e2415d4d70935202e17485a106b51fe617489188fcb044472147d9803e005c03b47d7803e077400b84350fb11b0e34484d9079e4aba35cc2e72ca9152e1e7929e818f152c063813d847e56ea063c54b027a24f406384c925ed04f606384c90a961394266894912721c2c34886c4818f2184494854b047e220435c893d027a24b40e187090a3a206c39881dd10de580c06346b9827a24b40e192f709f224cc4a486fd06321a2445a894505d618cc970454b8a961ae447486c324e224f2361c13d125a202c3eb86c310dd1f5e0ef87f88d87202c2a586b911d224cc26f84d3127a24e43868fb68d73152c35c8929101604f449689410e0e077c0dc87d7062e0a7414c80eb058a1b0a3ebc9210fca152c35c8929027a24b4490832103722504383886d0d870d143db8753247a13242a5880b027a24b441584db127a24e438686c28a97202c09e892d12922174474832510f2248443387b70f5e1d4c3cd854b12720da449492a310f603ac13b87d68a9704f4496814f09ba152c45a4879929204f4496885d11d20c940dc880b03be21e4a6d87b70ea60a74075887b12520da449c84dd112521ee09e892d09e248f243cc80b03be0b1414c485d9016077c42e87f9858a1fe4436c13d125a0b7445a485d929221844948689027a24b418c89410e0e173c45a8933037e21743d8884709d61ad232ac5510a7e1952433c13d125a4d8c45a486183be128a415c4e72511202e4a0862b128a24cc45a813d125a06fc17584892c0d1f6603b960c827b08ec44088b50fb204f400f81dd0a8e005c11e807700de58348d08e068fb322d44a287d91252077c00f8017047608f44408077128210d403785a11013378417e8de88fff5bd4b50413d83be18ac09e8ef90ff30a64490413d858a1ffc31581df1012248414e82ef01d6249445a811d128a1f64494801f0a7e151c00b823b110201dc037813d0e821e3ca848ce105fa369c0fe87f91bc104f60de806f027920263ff828504e208ec44081df003e005c45a807700de36a23ffc23b003e14fc0ee8547002e01dcb0687f9847a16b23f2c0f111691f660ef84a311d20c3418788b503ba069437182c3124a1ae44a489451a8a24ca3ebc1df1cea3ca23e5cfb11e5207ec703436982ce0da235cc1df24691ace02086b28d6f1ae436586b68f330bbca37478d8dc61b74b7e83108283197408e87450f26214c0a095090cf61c9e07593808dd317c4ac84699837a4a5405f46318bb20d6a2e9c1890b93022c95c45b5887e10b4823457d8e2249c4b5e40fb8512503c01b80fa8a9f428460b89cd101111ae37e94210685112ead2846b08960e5c70b453d8e124e5a253c2031dc1121613a8ece88d73834225c39f074a422a202c31f18690da60ef96b886cf06e40db888e86c306ec27395c086bf131c26086910a050d7624f934286b71c1c93f42d3837e5944a4142418ace0daa0bdc1f518c105d603a8da081eb137c437402b8bb62d7cafb40278342468a010c1a50619006600c817b02ea14f41ad835f06c24244864802106ce0da421690d31d4e4d548068f3d0f1241a2010c35b06be0d84848842b219100660bd81750482153c015853d06b600641af836101ea008434c96ff263619344d68633213e43ac21689d4804303d4010886702f609042a7853d06ba19342028633004e0064169835b06c214040c496d0880b28c41e789f286bb03d41ae84f90dd200821aec02700320084169d3a1285903d60bd80f5099257ec98f857c81eb05d41af836101ea1a644d082d313260d841af869902ea090438084850a2e206c3988021047e4e2444643518d263efa169c8670041063632e82d30cf503d6010817510ce03d446683cf11ad03d6120802110ce06340bd80f506a20f3ca64892286a312141ae836112f64de43ec418d944a0f3c4f540f58482197424287010a2e4da4891881910a62c9a010c17b02ea09041af836101ea269434c8a2906a25bec51a80212c5a134c242835b06ba0d7c1b096a913da0f3c8488517245e0632010c0f506c20d7c0ba89a50d3228a41ae802114325aa4a8a89ec831b) (ReplayFast.packedGroup 6 0x139c47a464f86ce56ea113c0a909921b143488866844b02a40ef87ff052d088e111823b003e077400b8ef11eee07ec03b8ddc8447031c10f81dd044623d44e1813d048627242ed84e72852165477a80cb1bb9088e11281df015248d4063864f062e243c38486830e1608fc43c80a51d1623fc2f286090b2a246461982e90f661ebc42991bf044e088c36a81e90caa19fa351c7b506911a0e063821f03ba090c0658f771bba07ec7784655918223ba327ceef03ba3dc429f8547027a07f42d68fe6844b077c0549235133e077c054923511e608944c681df015248d4063888b014a23cc0dd84d50f6e1ccc05f806f117d135661989a6844b077c0549235131a031c11f89a30bb606ec27391dd285221bc40a820104490da63db834082ef14242838a0e81530da40bb83cd0c9e1a0c05489d3137e13641e789b12b76031c10f82430eae13544e140a981521a0c063821f0c9e090c1b48177079a1a8c4d586d9145e0f3c4f886550eaf179429f81dd0a8e1c443ec921907ee31841d985b08db3031c37e83191116029443d46a38d6a05da341c0a90c9e1a8a1b4c1770152193c34189d306d208fc4e485cf019622721b4c64f13a6031c10f82430d6a26aca4c83688d6b07747d38f1f03fa07ec83c8dfd06e241ec1f0905a8d0702a4341864f018e087c12186a3813226ac1b34683815208fcadd94990cab08fc32a8a3b0db21a0a32ac65509ca1a0e35a928882ef02a40bb86a30032193c4d58099018e087c2a8853f0a9a151c12186830fb214fc0ee80170f923f0479e81fb234d1a8e3518367813208fc1b34755847e10d2351c64f018e087c12195bb00321f642a8853f0a9a07742a394992c8a3e9478e81fb1bf51a0ea4c964482ef02a40bb86830d4628ec18c899e8d471a0c32789ab018e087c35186d90132090a36cc709018e08fc27288ad014a1ae447246a38d061a8c11f86b58e12071c06386b5063244dc44546b5818e44dc45646a38c9e031c10f82430c9e02644d546838c9e26ac4e9836993861bec272846a82ef05dc327836913a623d44e184e50c9e274c26ac6fb08d7031c04c888f014a195a1b4c17706d2247451d8709018e026495d88ac86d305dc05486fd08d61ec4423836909aa02642728655818e267c8f1889e89ab243c270890288d70d1c94588bc86d31bf40549289133e28dcaa189fc82ef193c054816b135605dc1b3c53f03ba151cadd80cb0b5a58320bbc16b027902a632781df06d20c3c18686550d061b6c0a4819f02b602a44e98989145e247416781b902ee0d9c23584aa86cf20443dc83490e06291a0bbc0c7015219544c481e90c9e274c16781df061a056c48e81490a7e07740bb832112ce0d9c26a83e11db649742e0d3d5053913561b381df05f614fc0ee84d50eaa18ac14e925d07c23dca26ac565018e087c0ee91f10b821dd43b1882d0ba245b42fa80330486032c6e6446b899213442958a3a82ef06e40ee83411f5e1edc3a983e302ed02a60ef830d02b6195432780c708d61a8c0f480a911ea0b3c35a81df061a056c32788f5064623b41b484d50a02077c0ee8f8d1ef63b947ce83670b76021435487791fb60a5473046b58646031c1b481e90db20da417d855103be00a40ee8fc51dba3dd47c485650b761ad420d8fc289ab135448540a9818e193c0ef830d02b611ac32a86a303d20c9c054836786d20bec0ef853f03ba3ba47c88f7f0db23f142e0808523e21de43ba8e650ec649749fe8fbc81530da43278325137e1374193865503be0c340ad86a30d521d540548367047e173c4e4475586d20bec2a881df005207747698f6d1f0215949ea8f7300761e2420d8f7881530da40ee80a91dd64f5476d86d907c23b7236cc0190aa214fc2a685472c8902a600c85bb06d20bec2a881df0a7e15340ee85470aca02a47c993d51f0e4ff43b1877523e259147c440a986d2193c4df850703be0c340a4830f0d060bec06386b5095220443aa81730ef202a43ab88c48d6b184c69887888d4725bc19288ee88d7193c06386a303d211aa351c1df061a056c32a836912de25e485788ee88d7077432a864f08d6098c16482f11f2911ae327836903be0c3c341830d02b607740a4853f0d4623d4476890b0dfa0b3c1a187b70f621eb442384d508d61ad494c862b07c20a7492e8fa289ab135448146a386d21a8c27784dd13f11a8e0ee8fab06d2077c186815b0a01193e11d864e8cab077c0ee830f061a1b8ca85464f818e077c0ee864f11be08f432a88ad1486071438292ed2c9e23940378477138a287ca6b89888cab1f6411e864f11be077432a88a5038a10d446686a30d5a3752351c6fb03be07744668da50d46257c18e83271346128c48a46a3858a0bbc51f88dd1302123c0a0956a8cab193c46f87d90caa139406385db10fa0704b6d4655818e176c37d81dd014a0714976925b0992030c39996f7107e2282327c64f115a14fc00b823d14861f643e4865500de239232aca0b018e02942a881df0052077400b80c10e5646fc8cb898929ae5afc8fd86550222368a327c23d0fae218411e84350c9e5afcb5a80c7066a077435188a510fa22a444385db0df216840f4865d19c23f7c6ad933e8d47031c19a81dd014a01bc46e88e11176176c37c85a103d219748cb8fdf1ab61e0435186d88c9f21842a8853f0c9e238c03788b903be))) (q (q (ReplayFast.packedGroup 6 0x1ed417495b4817b048c05e407d804a026403e4177815e451a091c099004900a601489c3137651b44db407d8246075403e82f68243031c05281c5099a030c235872b0d9e46fc432407d83be0774a6b807d024626ec2848177018e06740528121004a02a419a801f002e231403b81bd00de047c0f087250e8205142349331113107860ef830105fe37620eac12300fa05dc0638121004a02a40ef801f03ba005c0ea81e912de5614a6b93131376273c462807709f211f424c86ee83ab077c0ee8f6f05fa3e0a0bbc8c505da273a03ec07d05ce0ba4470407d833a031c03e918d0f6e1ccc979407d833a070c06380a500fa05dc0f4802903aa235c05f41d583861cac39891bf0f6a2194367834882ef0094054927112f901f603e8121033a0094054927101521c2c012919d02ee0554511417783be0774a6b81770386031c052833500524d440ef81dd29ae284c08f88d8833b048c09080a900fa1c2c01280c7111e467444d819d03d2221c0ea81e124e2227a0f0c515099a2304a2441d585ce21f20cec1df03ba067417e8f8a833b07747bb412183be02a491a89a703be02a491a8121117d04f697980c6824708f403e4121804a077c054923502421c04938899e824304f40ef80a9246a222c03e8121024625aa09ec02503be02a491a82c505d65bd44c6412383be02a491a81dd29ae266432d811f024606f43858025027a25343cc898d2ca6265209ec1bd03be02a491a95571329048616c8120824700940ef80a9246a11a42479331133d048615081df015248d4445807d018e007c0ee801700ee01bc0f48dc5022708f417b407d80fa02f606381df015248d444580a5134602f44b591970f061ccc8be88be817b077c054923503ba535c4cc89a72de622fa03ec0a9004a0af4387919d003e005c03e879900ee10d408980bd110e22ec1128984817b031c2ed833503d202f444d887d1152141c34593c2817b031c0f485db014a21943c18733017a45f44704113803e005c03b80c7066a229451388dd130228fc052850702aa06f469d82fd044501f60548025057a5bd4162870f233a031c19a81df03ba01f408988a5144e0294283815502422604a6b8a17147e237423e811f037a01bc99c4121818e077c00f81dd0a8e005c0914113857a02a4012870f233a01f406381df003e07742a380170226226c3458121110e048e12381e91daa0a147c991a11f1e082403b8dc282430094054870f233a226c28380c70bb65bd4162833503be0774a6b8897115221f423e865b0dfe16844134113804a02a415e96f50e1e467403e8113086a0bd400f801700ee08940ef81dd29ae05dc37f80c70bb60cd446a88d10b421a2c32d91448227044c0de88e082270094054870f233a044c06380a5066a077c0ee8a2b130a141c0aa94d71436238408f875b22f9044e00c80c7014a15442a3853f0a9a591405480252dea0b141238113048e031c19a81df03aa07740f491971aaa3db476a8f890efe1e0c10b82150602078c0f083570f26067415281230242198432f91e68227031c05280a9004a5bd4162818f03d2465cae982a2817b1df4063407d817a220a014c02524e202a2012c0250eaa56ea012c02502260d9c11d88f500520774113960c8053044c0ef81dd005201f477d8f8503fa400a014c1130052077472c8e4703fa3a4203ec02503ba23b40548113027a0d9c11d88f504d201f4b0643678226077426a411383be02a491a802511e6044c476831511ea08ec11e87d910fe245445882251231044e01295bb022608ec47a4113827a56ec0ef80a9246a0094479870d03ba08fc48a82271b4a0b1445881bf06ce044c47d43678b4601d44044227ab8e0094054813d058a01f6386801f002e22c403e81bf02274e2c24b8903123211a4b298906805300a400b8112804b56ec09e81cf047602a4386850d03be48d401281dd06ce089c0f987550192032c18192771b4a3df479386bb1aca06c437982b505ed13563ec960c86071c3497f42bd818e087c1214227844e2634190894c844f0c5c18d894e817b257c05e801f002e01dc45c84350236089603785a11011088e06381dd03d201bc6e0413d827a08ecadd413d8446270c09e89c9018e176c47a81dd0caa56eca1480cb0b2a3182111c1df015248d43278881044a088c27382cf10dd088e0ef80a9246a193c112822311e60bf406381df03ba07a47c5422583be02a491a80c7066a077415e8225060608f4385823f12de23d4341888f29ae02944dd8227118223144e7811f22c5089615e864f03be02a491a899f121e25f44e1831b044a256a181c2bd0c9e077c0549235060613544d1898113920c6c4af822585de089226ac2bd0606193c11181df015248d406385db09aa263417e86552852165444a44d584762232181c1df03ba23d447789150476535c38288b1123221fca088906857b193c11181df015248d4063833503ba220428286d90e1213543ab88f311de245418185db1182540440a8821104a1ee432c82bd23191d5e0ef80a9246a193c44084d5062e25ac0ef80a9246a193c18b88c111021d5c27189948eaf031c4d1833f03ba47bca248879058a032c21a8da489ab02a438584d511de089c46087f928911356054864f03be48d4385831712d6089c26a88c1288d1b660e381c5037623d411d887e8d0726340a688f48cab) (ReplayFast.packedGroup 6 0xba458849ab867206c24d4c70b0c121b94a17445b825a011422d49a78dba504a4d2c2c12daa0b0a1aec35d0939268e45795549343121417b45ab8b5636c24cfc5370a8619324cec2ed05ce2ed24cdc295173526667da83e11f81265e17682e7193d265600b802c9327183c7a84991a8822d124c6ce2b040a3d3a4c5cf5f041636da4c4c78d15e9261646b8621053924ae6809309181d2486495892104fe3aea4c1d09f253a3a5a4c0c48f189525fe33582c292fb171c235497b91aa46824bcc587120a24ca4bbc6ff0cfd25ce38086f71a5525c6b46916e92df1614b33496b8dc625aa4b6d0290cea427a4b5c5c70cd525a646c91fa92cf548c64b8b6489ab02ec26a496180ba0e424afc90503dd256e234959e92b322c40fa495785661bca4a9c1d305ee0ac40d84129a30a04a24a8ccb1099a32ca4a7c43f11f5253647d8443216d252e074802c8cd3355c334846a9293070452a494791b2251645f91fa9287250c21f84412065250e817844320a5250621e8e80927f1b341c7466b8cd6199c23544c582ca13122e2c5c50de524f66db8f5f074e3cc222dc3c508b60f2a49dc70b0caa1b0249cc58f142924d622b835f09f924ce0fa8661090a06c2498c1a7125f068c0c5492d830e06040d8492b9242392a3f6c7ed05f1246e48d907c9253419c6fe839b20b5249671982f69247033406481b089870594261492184fa0a047a8491f8b620be417b8583235124760968460892759ec249491b85123a2248cc2892109245e310825c87bb17141ee44bd897a06aa48ad6310691244e34184c484cf244c13e82671cdd244e73d82731ff1058e0b1890f82be00b2486c3df087a434a485c12701d11e2e3c594bc92135074adf413f8666047409f4027849e009a483c0b10465241602d80570361240e0d391c3225617a41fe4901a9d61062125c27704950446011811091ff05f40d848fb91f623fc762843d1d3123fe21284271d4523ee5a88ed091eb4db4a2448f3891e1c04a7c915926ed23c62d082ed0cf923be14496348a1b0f641eb85c509850176286805c91db143470248678a1a219a366c50d0d9923ae2868ff691d31434b6b48e78a1a526a472c50d1731238e2868d428bdf14342f748e18a1a339246fc50d290d2376286958e91b31434b3248d78a1a598203dc50d00f5042e286810a91ab1434a4f48d18a1a47b2466c50d22f518862868620918b14348a448c18a1a4d8245fc50d26dd15562868554917b143491148bb8a1a4c8245cc50d23f108c628682309163143490044f98a1a13e2457c50d22991bce28686f2836314340d848ad8dee5502454c1b9062e5ab491e48a5807a515a450c50d02fa042a44fc50d00ba0e3a44ecf550c99187e2a1861f25560b0a44dc2eb26091d6e306875a91332cfc5b4831916651436903850d1b010936309824c912f0f0c2c285ac912b14ec2d6488f8c1a4fc2446d2290585222e9538887847248a2441c23d0b6522062a1865290ff0b8416d8b3a883b10741ee473f80721cfa407c277101d14461748c768a1b14342888d1490fb047c4de487b89e649da43cc6fb25b91e36a0d8ae306322b92013c2ef0f1a562c15f86db004d219e01e8e0490c32184580848f1801218624084831615209ea5d93428c8b183c2b086a90b76191442287750f0a4f9a3adc56b007610ac92541298eb604a4230481189ca136462c48098722522a3ffc6f90b9e4eba3fcc7050c011fc62e78f588fcb139c8f7405d80ba52423ecc1670d3a5582188c1670d3a4e6c20c83108faf13948ee479987b61714362478b90421ee4b2340b7816e00b23c4c19902891e0627394488eff026c04a812c8efb186ca788f548ef3071491b475b88be4d0c332825c8eaf1d741bd47558a8e161c2c2870980c200b2377c6910d811b6626c85d912d11b362c496428d9311bc32d84cb08064dec43946b58cfa11143f8885087571c040e080750755006600c8c988d2b0064b3f468380321a520b2c01902c9198600c93268cbf00649664655803258e2327c01928f5184600c93708bc30064863455580324a322a9c0192589153600c85e089f3006436444d580324702257c0192369121600c9134825b0064096402d803200b2235c0190aa90d9e01b860f090904663088118860b07f487d43018b42474a17fc0d10c1e1e2a15ecef52c22369a152d4d705ed06ae0d481aa842b122410a42a389b222ba145c33f0aa5091e0e3918e8247048c6fa41e18e060782113c7092b89089631184ae8447071c14542178a1a0c12058c019043e031c058421585ca1b3208cc1db0231078e8d996a283c30bac53441df85d6533a0eac2ed2a91067637e9542827b1c049be4123840a3e7a090c4ed2bdd02f621d8f42815306d48c5407d862a5762014c7031e8100967bb81fb1bb9005e00b84c9017a02a4091870b004a4674014927114461a2c0aa823f113e08f44e181c3018e029403e80c30e56201c35a84aa802f006409180a9004a15442a3853f0a9a1c2c8ce964500fa1ad400b40298152048c3858025233a08f411f807d027a13340149289111d00a62668123047a02f403e8025018e077c0ee81c5251200a4a6b812103d225ba09ec0c7137e226c38492ba802f01f4837853f002e1f2482c4123804a026444640bd83be02a491a8123111601f405e823d131a070c09e8731134e)) (q (ReplayFast.packedGroup 6 0x9ce7ff82731d111f8e1de8017032e285412182f905220bdc01e91d9134237623cacf47085a392a1dec3bd05f10c161828fce8c3f0a14ae6459392363c7a1dec0cb1aae0b141de82f726865444336812f18fa11a48ab83bb121a58ec2b98795142a065c00b80630472546c7df861f0836153430486f5007a476403b859318ca25f41e68dfb097602740c581b30fc624ac4fd8bc0925728a45e047e386924c143db87b10e661f8c42380c112562b545508ac509d60672486c2f72686455c1dd8de48d0700f48ec8906877b032c0cb801705ee273c51e83bd077e169c2d48607007a47642428e3308d624343419219013924ee6488ba0921b253490546838c0e16a42d38263072a24ec14e82af11a2170c3418d1509f624325b0cb3326b22d826f0cac314b211f45644a3d939e032c0cb8d57007a476404e8a3d25ee37841dd8dff9a2a58a26f0c197007a027451e92f71bc137ee01e8197147a02726fac60923aa56426f8d5652c15273e13180cb142a065c6ab83950486399c4e783bd077e14b401e91d9016208cc36f83d9013a28f490c8d151219273e0658197139e37c402083bb013a28f4a4a4df3884210ec7264df181960bdc6f2c57323b2090c50a8197002e00f424280b11c6637c24e7c0cb1aae379402083bb0486399c0cb8d1527ae43c429c83d9013a28f44e74df18bc208ca6f2cd571bc312641e04dd981624bc25e0d0f51f9607f47a5412182422f026e9c16513e532fe65f8dd308de11f459f4dd3969211c465b4cbf997e2d042448cae9b9f3d4c727842f1ec1264e4c98efc9b9b3d1c2158f509b8f397475b81fd1c9537160fe8fbc9b873ce479884211e5d370643e8f249b632e945da4d8184a6576a6abc0cb00aa355a6aec5f12b55355e01e80769aab0fe4b5185e928e9350e0b284c69a771bfca194d2b85064ff24b5c6eb12d52c3e587811a9a2f1e8c24c4d018a02217a672c0392499285e0968463076a119a06fc0df142d31f68b283b526f1253e16a8c7c929b00f40be818311d923ee4a688fb0882253a587c2ed161d333e2e183d4996752942a4932a996312f44ff49ab81c6037c4d5825a9933046c2d285a11875321e2e183da85930b2459649e1969a30dc0788bb88b8b1c3c4f045c38b86171263bc0f10285105e256841690ff09c41428efc8fab050c0e092528bdf21fc3ea8c26846317bc991823098db0bacab84b0f85ae2c3a635d4671d6531762d285a319a130d6a878d14984b52ec1e04c1ba95e1bca60bc1970d0115de30a8576981f2dec16a8c78979f2254b594ba78cba0474a7746298dd61b94314864e912b150c44a4ba197422f1c18c8bac9737193c1fe4b998dca0ff25afc6e313492926335865e904f4594adf8826942b0054904487d90fa0a0c1368e7290fb400c1398e908f2b489c0cb803f00ee197c3ca94be88ef11dc43e464584e21912407c1bf1491189e2738a148c3f189c30f418d8e06063200cc01700311a5e221880e84af1a5c12b49738dfe25ca5a8c1bb232121ee386887a937f00ec9bf46258c4a26fa57ac4ad0a720f6c011853b08352b8e00b846a9163079c4584a698b1e1bca434c32710d12926237965290db17644364a478dfe49b22e5c6ff0b951ace3cf86b2948b1bdc994489b88fa226a521c31d268129060e393c48c23557c3084a3fa29652ea51ec1870302219a51dca1509d62f3a51cd367142a2f0251bc2ed156528d605d81b0946759dc8204a2f945e39e4211902a946350748e6497d802e25f2288c51118d60b5c65b490da12e563479587c7121a436a517c41f087239f2490c921274d28b68148e7b0886410a351c7710d4503a630e80e8945705349a547d585ce2c4a1f4c7d507d128a666784eb19650f9e1f395e70a39253e214894f2151289e17482e71615289617482e716b526464c882e705da3332511c62729e24602510d59d0aa5197eaaf865e943f0b9465b4a1d85be0b745b347c18f82174250dd04120520f9481e4a1988d255f250bc0e3036127f6173878d13f9095e12b830e93fb0b9c4fe8b38942b13b42788d16942709541864a1183721bf49714a0f8d8e1bbc27e4a0d8dee18d433c49859aca2612505d5b9023510162028c1a80fb01f46434a09825a118a4bec54d12f9253685b894d247223ea502c12d08a601824ffc8bf11cd27f618b89888a8b1bec2a2851c93f7139426f8cb893f3153437946698cd21bca4fbc70b0d8927d67d38f1f03f637f2074c61b01d127ce04783d693e324148d849ef8c360a724f6c5a908d527ae3548e2c93d306e41a449e791ae2a524f2d4bb0789278ea5d8da493c31a4437949df820e042401643d187a2442a0ffc9df040a07fc76c49df9b5a07e46e349dd937a27664ec8f25040a380a4ecc207041636b24e2c9c51e123b641008f24938b271410381f91f590d0e381834293af3c4482582091be127569e3916c93a708140fc8dce916307dc45849d1a1e2273e87683e321952736a6b94bb26f1272600e88e6938f183c025c3570095209e41394d6932f265c59d82e916a927167ca81fd2045270e0b284c093833c8c7008209210d26fe18580e304c126f66f58f090412408a4ddc33b090a00b40d880e3058526e66f9904f04123c4a457c8af021926de46b864c935b26cc4d682db05c62d224d6c9ad023526c60209690935f07f481849ad85da) (q (ReplayFast.packedGroup 6 0x3ac27edd13118c13f4e211843b2101332626d84f119913f1626c8bae9f87392c7a3842f1ea13ef67dc90e5085e3ad27dccebb21d610a487c4ec79d8e444421791009f0b507c0ae8f849f6f388c7a3820921cd2a8e5518ab29f6343b4879842721c53ebe00a94e89c33115c22a8e189f5b02cc1fe4e859d0a0a248314b199632046a7d5c65d023a53b219cc33904b1337666d85a119b93e960d191548d2b005c6b986949f3f0a143ad4f9d8e1a49da5afc24f16be0c3a703ce0723613e560d1852a9c87390c575446f88de296a7c9c059017524be1fe8903125d39be084812d02fd09ce139828304da39ba7c8c06f24c526064c0811a8cf71c0433d4f8f85ee26841614c1b8a42306a7c6c035007236427c5c17f1c093e2604a809b005939f60f381f71cf93076021911d227a03641864bcb983a309c18b8b8c824354fc5e581209f0f30ac640831b17593e168fe941f0a86244a51ac905056228d27c1c06f160d3dfea0e93f907b50c2ead1830b07460ea4706430ba1360e9471441ab855a0abc18581ab0361364e6c98f7e9f033274678832517753dfe1428f7d9c7e07ec7ef4d93850a2e2610481fd1bad10160fe8d92851709bc725407d880a2e24145807c9ef741e46fe82091e3d10161458405171102de4b986fb0e0a34b2059c0b3016d3de671681fb1fa12e7e18a8b9e9eef164ca218274946328c48c048e381be238a7a9c23b05f120ae41582f49e073d4c2158f608c7b09042b3863c84eb09d4ad74ed59e063b541018da8830b08d417c417f830a05fc0d84f75a9ae2e548b24ea385060a147514111802604427b9d4d7172a4de27b8c5b318c13dbe7968fb503f638327b6caab14da0c5c54f4f6395562b2c1928a6c9eb32d245c0832515e53d5641582f69c6307ec72f4e21962e30ac3c58c4a963311bc2448b189c0343b4879843d212d273e3c68489139d330e26f8cc2861706c41858a289bcf12141614b919722136c6244ddfa3a606425e6c8d923f92236ac09504910b38c46f38e011bbe221471044ed89d613b42698bcc8cd719ac44644cf98a2133c6244f43899a31227a0c4e518a13cfe04095209deb08cc1214b4d9dea57e2090d53f02412ae65a6806f15713ca617b8f27a2ca3452792d41d2b7e0c3c186862329e13c8e2d085fc9e3b16848cc4bcb89a613b45e54f1989be5122789c15d0981232e46582f68c4b4fd43124eff80de1dea62cc4df09a631625caceff2b7d2046408930c8c4f4d9c3138b949dff50748c0462583e2257c31288b09df70394acb4eeb9b7e3da41018eea8fc317643f04ef5a4f217f2747ce53050e3da2721ce43178921fe7f490072122221484a427590fe56ca138c2751dea09c47474ef5a03209b47b04275a10a400413a8f208cd31b8c37586ed0cd126ae4d5825c9ddf399c8988b549dd30bbc1de4ee5a4ce0ef2484c909279927beadf89ef083531e663c8c0d28fa465a2c9c5930c3e3d441438e4a95472a8c18b8a709dc70ba45794e93825e19b470c93789d17079c0fb8187030224144754b1582362c541758c28944b289465582ed1d1523ae0c3818111d539b6102820b1ec50a0638094b10e0219da135ce93050209ac7364e939d2609a48024ee1895e1b0244fc05d0362227c059802c9dbb16149404edb81b6237a769c49b22a92d9e5b38b3f05be2c5a6a4c6f71a913b4622a88e886a747ec1a945758c1a15d22bfc57f20ae1aac8284e79a0b641a41f0907a9287062495c4941928639e44a08e829d9f53ac24c4e6b84e20a1c7354ecb836e297a587c1c50376292a164c2c9161d3b260d380609bdb40c46f682091e153b1611c94ba9d5f139c4374eab8136025432f4ea991ba027274dd1c512f93a66af68b3f05da32da748c8d72d6528de74882e7146d3a4652a82e914c53a2e5128b3c9d0f273c176878c9ceb39d404e4d638532358c14f4e7d820e13e273ac08b0b8d39ce02f865e8f83158c3e0836a9ce32e6c1ec4e658d52480a730d03520820f8c81e4b39823612042448b1a946728cc814498984720f0ca5d8cd88f1b1e344c48b4b062e2ce24e7cba5139d381e00e8e069cb337bc09b8e7a9c8f22c44f84e4388fa2ef2704c3a91c1138e61c380609c6716144b04e1f8ff654141ba83c896a34b045a84e19996206c270bc8d508d531c62b79228858319ac1604b558be22d52562c2d505da31c24ebc9d71317262c1038ac496ab02e411943e9879e029c1f44b25964a0b5c5aa4e118de61b343374e07803605a44824e0580225a52701d56d228537ee5a985a116a9225e44b85b29bcb037c1304dd9a9760f0a6d8c06f037a498a594c2d71651324606680c91345191e0fd8f948c83191c2988640947f28fc9094c7d8bfe46dc1f84bc1a07e37bc1048f0c97430a1480e4ac5840a38da550c481167d274e3698fd291a7274c4694a3d9e0a3c622c7c905254d117e8b2913108be11842c794d491a7234c6db4a2981be097a508d41d23290b264d982e3059124365d1890d0b42273a4fdd5f90692569c69449cf9b62321418f8cd4877b0ef419d82f693073ee479881fd2159253664f85a119390ef61de893b819601fa495c93b174245c465c491b86ca260a3f1c32514210ef61de87e305f20a4417b823f032e005c01e91d900ee2684a5f8e330dba1b8c4d38dfb0d8a5aca486cba30b422e923f1c0cb0fc5) (ReplayFast.packedGroup 6 0x28ca4bcc07b0b651e6611589788dc31af435d88d50b5917962b781ae8bc71af435d88d71c2d06be04d87c880f7005c03d86550e16169c2d485e30a9206bc8ce8e9a8bc7005c23595990bc50ffe11c92a6835f49c411e807b002e19547df8239035e319495385a919b2527417b94d711960f5e68a9604835f08fc1db91d7034e068c0d7886680f74f442f2807b07fe0f5c7b743ff8bca08fc03f83fe8bcb08fc03d82390b0e450c953812b25023a2c36343ff80f61c2c8ce93b907aa469c7ee899907c246b203dc70b1aca01ec7df88d5250101ee37087991aca061c0c080950136179411e801724e252bc03d81b107fe1dfc719407b847e01ec2f28017017202cc2c78cd907ee3b847194da39b4638c46f84e859d463a12770c49f2d9a0bda3ccc5e50e16467400b86c70d8a15b425787990b0a24c41ff46e1847e41640c486e10136060c0be807b1dc141660c486c69dc315b42d8923311020a5466c4755834e055c3aa43d7847e1c2c8ce85e3002e566403f81970caa169c2d483d712f9178e2f186f1847a0be22f1cee10de2179cafe85e3047e061c0c089f110ce3362770c23d24e23ffc82c906f0b4e3b82837c23f246601fc66c50598b5226b423f87d29dc31c2c00b8ee113cf35944f34fff8e161822756cd15093240ea750ca8b2986295274ec11b196e03dc5a447a7865a00dc3d3916c9d2b3a847568e9d07c63a524d5cfff036106ae0d589aa9e5f14ec29b946098c73cbc21c8c629e5f3cbc2118e48911f0d644474fa5a0b23e92835cdb1194921e624682268df708fc03f419b8df621e40cd93988cdf206c0cc9282833706640c9819b02650cde38a833711ae217cb5b8609136e194c2d386bb0de65afc3374fb3837e11f432d82eb279d11ee08f847b1f6541a637c85cf0bfd3e9624b83812cae3e941fe47f18bb21fc2833ce2d088636626efc2eb1bbd41960de807109221c0c175965b272d418e05381bd256a534a830c70524e6291a82cc3810dbe1bac24b94e2a0a34ef48b282f4a09f16ec10e489184760ef2435c89110d5412e84e909107c6426281bc3e5219940d68e390f0a06722fca1149019202242213bc277294d386e1d283971c3540c615981f0a03306dc0b950178406552a806c905127138de24f8e36a013168c696500592d60b0a355c5cf222a1aac8875003a1d20f848644bbf89b234445df4e859d0a3c6a7dec38f092e0e4a503cdbb026e394a2c4c589140d3ee67dc8fbca0031264ad6849e9fff115c4a24ff7887a3ad27f5cc4d0b9e3142781c8951529385661e85cf1875370e70a8f031b8528be36886788d6328bc3584fe78d263e8638686c09c2b38546e14bcb8d9a0e425cfc3a5074636ea4f9cbcb13e60c845cf4f6bac3a3cb279ac1211f093b2e91789769d03081c1028e129c17167c33e4cdd9f4233726edce7b205210b481c47a38f4645ba6e0c4d71a4d36e60ee805f005936be7158f4f041243ea675d02f0b6a3a024dccdb91371220629b888092af08b44ab4c7f8ae252725d4c66908cd038e30e80e2937755ec4dd49f398fe2ea212bd14f04ad1b8637093109113358471147219bb647c4705426784ce2222145c28b19d5159e43e95df1b8112ee25a89f2875336bc1d48f34883b159c390408f81ca023c25d841c98bb157c2ad85591ed5095e12b846a929b31744a6428b8b4a1684674427384e63bf41458f1e922f1d143fd92a5288a5412111c223122d3b261118fe7037a2aba6a1c1b51d95131e2638ec91a8537669568dd88b87181c2e14fe78446245c5a247398e3a1ce27abc3e10b553ab61f283e11d5904a69a181289a3b34745b495051a1525260df81c314b1245e0e2894886730ce448b44c18a1a1302253cf57094e36d27efc85f05f13f6ea348ae49e8310a48154e4d875a0fe2631c41f1c991abe37b86ae929719844a54a698dee330a487c30d27f2243a51dc1f10b1647ac5344a3994724d9c51d43e7838a0f9a625cf41189613ac6314f4189be3d027e2d58912853a363c6806f0f3939b6842907f085e3a3271dc2011e992f065e08e3b1c52081c6d94e3b841608147a64db99cda38ec1038db887070e0c5cd4f95811a2e6a408c2051b45133e40884ce9f0b389c7a5820921e93d6e49094431df122860d488a08d2b4f8434a4a0581b25ac2407c2eb101d02de28a80b68b8b0cdc2e2497983ba25e2499c1dd1265050616c8140926b0044502491f8ada247a3abc1a512690d561aa87569143067c4504cc388fa514a3ccc08b0f310bfe13b82fe92a3330c4a844cf899e312a7a1cf850a7647f24e7c9cf12551f5638087d49e430cec9544f09a24a40ca70ac4371c293c1e7ed83c4827304e409d8d98820b041417948fba3f623ea62cd5bf082a106ca6b822b117d2c3e0e08b0e81c7097412d80e323ed2ce662c8f431895260659c8981162d199e2a186672ad92e86215960e89f3079c0fb84f88cd31b74334427b97423c1c13d827f1e3d27964f28da493c7278c1e34e7789ce44e25d0cf0717423c32552cf090f8e406a4b6c96d213509ae1358e7694e7413480f82871cfd246668a88fd923223f4aa78e4e9087167c714479d90861e74552831714e5395e1fb83f90dbe3e52664ccc91f8a2eda6f9cdf31eb6108c72b4c6b9e9243cc63590e292333a3448c8f208bdb451c1fc85ed07213ee67dc8441084e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35c4fe417b9c524304024803303ae0d5c102903f281e1d8c3ba871b1fe20214827871905f6033c0688c2b20221124130917f05563f3207dc46907c64f5487e8f4d25b2447c29b8c911d6e00dc07d8e29079204dc0fd8fcd00be2f040bd94070542592a07dc3e327aa43f47a692d906e6324475b8037223e14dc1ca846901960ec48608d5521ce03ec224934320f243f40f287630e3645fc9028fcc81f710ec61591fb0832089420a8d732022575c0b58367183203ea648c1891b0a32447e24d558aca102ca0743e3a19e0f8c87a4d5181a2183ca154d4389ee56fa252c28701a2183c252487581a60a1c43a8d6097bb5b2c5ee49fd924635ca205c76710661da401b82890c1a102c32141a9835227f200fc01b003d272600b89c88d63359435846ed8dda4032450c1a711411afe38686be86731bac19c4a1380ae49a21f4c2c507d1057e0af8a12946b3b24111c515044527e60dd8d4283ef005c0f381f70e1627e247fc1831aca23fa19dc33b146927ee8c689fa986b11a461a4d359da225a2658c2631eed27f60cf8cb0926b0cfc4fe401f803e24d23abc4970ead31ae8a78f7e907b069c6aa46bf8d221afa188c4f506210fbe053814f079e40643a687dd100e0fbc369883c8cdf19bc9b243d587b63e541ea4c658dfe1be46794c63836a06dc0dc8a548b1b07fca27438f88c611842c6838e98b303148ef87f89857033c06991fb21cd2d9e01980371b312d6605e8ec68b87170c2964a7384c60be203cc0791aee013c028892c930f079c0fb93e100ae016c49645eb8bd63c2482945eb8bd6411c215902e8bd74494213902a88bf17ac22f494f930e253c5c0498785da0b5c59748678196060c0be86a79aca219a2aacd650aa915fe2bf902720421a9c8124973930e08f44b94a1f9f5e01e424f955500a2013c0e688fe943b318cb124675a03a41e433a907c8c4318341aa41ab8c4206aa4e4c16323ed271e26f8e54935f06d4ab7497989d62d62458c6e30dba22c481843398dba0abc19c492f879e4a148db8a468c87183432148eb81960edc98048b980a635423efc23507791d763028fac8eab032c8ab473f826e10e41d2873e8d6345d402780111142060c45c463d8ada178cb594603990e008c473426ba356465200cc26b07d2006408a8a1b09ee46ac8ca8a328b734a3c42e426b87d2006493886c72326135430184691a2a26042dc8017013602540c48a09230a09aa301c6c707d20064b7a811524e2180c816904d031229cc73f811b08863882301c63d24e201ec26a8499093e0fa400c96f5022a1a8430186b084d709ac7358ffd1d051ac61e286b308ce461477c811b1c424efc5164603872a0ed422986028c7b49c424f83950932464c1f480192dea0454350916f0f4656fc1da8603a07240a46f790430c1a00d4215863d04f638822dcc4692d8a345222fc68f0b8d0fa600c96f513590f5e5b383d7143a287a1ebc11b05d630aa00cc3e9052e0f5c27b83e924e20a7c32486bd0d76117c00c85b91aca026404d8181030e23b466c45b9a7ea256400e931904c1006624c833b0031117e1eb83e90b72045403d84f72b7e098cb7a927102d6117c43191651a2a58cc8ec898a88bf1ac4301847f1a2a0e5422f87c7135e3e5a301c6b11cfe407c81690452b6e34ac06991608b730f5c27b95bf07d201ec131811524e205ac3018f371c8a3c2c7878f150b72034c67283950746127c78846e788c61ace00b877e8c070f5c27b83e92dea0454938886327de3a64adf829f18c61af435d96250932006668b94eb0cda52ec00c86f28b733914785842d1e1d0f5eafe807b1ffe025404d93132dea04542dc801d0c220f5a2dcc3e90d8e192449880992bfa5bd414b809b002e02540168ef504864c640f5826087d35bd408a8189262639f475583d790c6286a1bec0b30c05076e1858996822b04542b881ae822b1b1c26484d523264dac1b1807b24e206240d792d906e6155c29c919513520f5c1d6879f07ee126404c859308d20e5400b816b08921dfc23395bf08360a74067811b07d204547a68f3d1e9e36cc4c98f3b1dfa165c1ab85b906fa076c3ae4115822a38a470e8d991bc638b47158597006e271a08ac033022a4bf21f4ca931882316c62f8b1d037a0fa208ac7850e361bfc35990fd1d6e430480880fb049645fc08a46b38066165c1be90c5218642f44e3900a87af1b1c0c484d52326005c93883d71a2a1dfc23195bf2a420a744c043d789aa01ec8c986c706e60624350816b07ae1acc2f2ce252c1243ba1ebc41518d501ee373807b0bca026404d83d7012a0624afe87550ada48a429693131e060a54b7a865f0fbe46bc63247df802e02cc77a4755820e3c0a373c6e700f6179404c83d71a6a15b400b852d112a55742d685e30b0616143aa8799925e46ba3aad2712a6230d4ac946e780f6026404d83d71a6a15b404a80170a5a16ccaae85ad2452178c1df96e70eaa062c0d181cb1de9135636e87de87af464c03d852d232a01ec4bc86c70302061c04c8d3510ce06248c9936b012a026c2f2801724e21e6438782350d82163c37184d507ee1b9c1d983d689ab061c0c080950136026447583c30b0a017426a839291d702641d984990efe119c4e488ea8f33225469a82430f32241c1198c651be231644858d17078537c61d985852d9a472a632c86305ee) (ReplayFast.packedGroup 6 0x34da205c569081528961cc93da8d3b1a74aeb496b8a161424024839b06f10ad615d82b519b11d7620a91fb09ea35ca389c099058a1d7438981cb2346225436e86db142a0b1475586a726be0b24130817d052d1d7616280990eaa2fac03f83b7142a018c00b8a35048628dc43185a90eba28948cd872b0fba3aac4b583cd2612289c57d82ed17d12fae8e892190e22090a5f3cb5705ce32824f3c9e70ca12f7e7448fd31cd92f669f68414960303ec87d4a7da5b2522a449d1e5048521e684688790746386a43cc879073e0e7470948799c12423a3bdc071037a206440d87450e6205140cc8e6a83231dec6bb802914fa070c600870310f20d243d9874503222f645fe8b0100de224c9cb8bf503323e940a2847d17f52f66580878b180121e63bd88791aed226e3158fb290f30ba4600477b97fe300458082ed16021dec5fe802914fa2184b27881b107620644298c010b4211243f8c6d512ed1dee6008191005229f43bd8bf51f4a5bcc5fd477b805229f46d88c00832330045f5819117fe08f45f3802914fa4194580419197d617d42d98c010b3e2fac0148a7d00e601fc7144029847e3a4c11b8b0117fe0b9c0c887070f661edc3b78853103a226c5ec802917d6168c03a887904262ff43f8877b18020a247054029846e300c5ef8e93047e08dc58082e717fe06443d988531802168401488610fe22ff2601c237180208dc60194bb1d2608fc58082e717fe06443d988530e0e1684b2c8bfb2a221e2c5fe4c0391363a4c19f823f046e2c041738bff03221ecc429870718020be42d0965929d62fea44dc2371d2608fc5808bff1802168444d8bfd1bbe1fc611b8c0108d23a4c11b8b0105ce06fc11f8bff092211f45f58bfb2d323e9460187f117e9226e749823f046e2c041738bff03221edc40e81bf11361f5c601489b846e3a4c11f8b0105ce2ffc0c887b7103a21e45f581bf03e63004430906111363afc5fa44c3805a10442614e3983d638e275fd4c117f53af637c92b098ef3134a268d1885c301d41708c7694570c6c5154e93847608dc5f34dc18e064f8c0dc49e79e061c2c4f344279a3237045e840bd884e02f475f8eba8a53161c4bf94d70342126c2944e3b91ce119a213c0bd1d8e3aec2138ebc81e303c47444d65834e12eca3a8549173534864488a179a42285c0fc82071f99285e71d8ede91231d541de834b142e0bbc448807f032e0ed41dd823527621a9cae8818112060f7ca7a4a17877a08ec1de834b007a1a9c0d281a71aca285c1de885f06961a9c0d3807f076a0d3417a8e930931285e1de834b0d4e00f403b807f032e005c3758edb10be285c511d4bf05e9285e375803d1446285c24c4edb807a0ef41a586a7034e06946b2c92d1d5128be6b28a2e85ff359417f4de59aca3792457cd65115d170e6b285c2943f359450f40799aca01e22f1cd650bc518f66b2863c8dc3359437046039aca180a5e5cd65179506ae6b281aa9da3359481949a39aca268a4abcd6512ad27c66b289f09477359451d4e199aca3862754cd651d51381e6b28e069cdf35947374bcd9aca2f32764cd651f15306e6b28c1a9d273594749417f9aca05fa471cd6511c534d66b28d3492f735944bd4ea39aca3b6a748cd651d2124b66b2892c913f359444f4e479aca391a708cd651c2125a66b28968945335945144c879aca321a06fcd6501bd25166b28944999f359466749ff9aca27fa4dbcd65136d25866b2896092a735944a9493f9aca24fa4accd6512b1257e6b2895e920b359448249339aca24ca491cd65124501766b2805c91db359447646cd9aca1b32474cd6511d1239e6b288e691cb359447248e19aca238246fcd6511bd23766b288dc91af359446b4e9b9aca5212745cd652665042e6b2810a91ab359446a48d19aca2342462cd65118922fe6b288be917b359445e46f39aca1bca0d8cd650361251e6b28946935735944d54e839aca05f44ef818300b939fe075829c8b5f10fc2d748d99aca55cc46c4e6b837a4b7a72ac1c3014e4ad442e413982725682524ca4910c5391617c8cd89c67065cae84e31836a53fa0c6d5092702063207ec41101f9385e324864b08d5380e21b84391d7537c61418037280120261ca880887bf40dc86883df21ed1d7600b803d0eb916be21e8eba875f15bc2c283af0b5d36162b787c89aef08f45f34d55837a59449a64d519972173c65a454b89b6152a659c5f1048532464b88db898c703ec85c47618ec2520a615cc632b963f6a60cc65d0cf5163e9f2858e96b3161c7014a3188a61f3a4f4c70713d120c60298787819648923bbc12914610fe605983f885ff0ef41a588ec801b1aa42b0860f05fa16ec13b8b670f0e20b442287770ba218fc8278597001a0bfa20bc453082d13feb5d923509fd10a623a8f98882f105c011969e806310ec09b80311aa110764188640817b2d6405e8441085244120dcc1b92769090620e824096cf1dd43c2860f27cd2bd67fb8e96945f0ac44af49fd96ce392c0188db2919f52f440c8853091e1c04a83865d164e4da23f7c8350e3346fc3c7911a88931bfc46743e38d9628ba1b3c4af0d890d5e4198870844b2bd43e48013002a32ca0bdc565276e1fba046c08d01660f6207dd0cf07c2426c1f18f4d219e4f540228d8521fa03ec87792d90f3e0dcc1ca83ad02f63adc0c49555140a)) (q (ReplayFast.packedGroup 6 0x16c42b7844a8a13181c162850928de0fd490c823910c60cf42c391b10256284c30283e90b52142c0bf8bcd136e3a6468a8fb08a170b14285829e8a5f438c879842f1d65142e1f489b687eb181c162850928de218c2c38239236204ac00e8ec5142618141f4850b0b520fd44db82c5053d0fd600b817f07ea4bdca01450b8b0e4a0473e829e8a1308f44d645078d761af43794505836a0b94a8f4379a57a0de225ec4b90c05125607980f91625107e20f91ff1c1e10e4717449381e603dc5c6441f9b2e367420f8d9a88d7006c739441d8d521074b3844319eae584a1d4cb9f075110861ca847e882f393c2218f6082d305a40d8440987ca3d2a203c0332bfd0fd669a896911ce244c22a84bc876f0f7c82542bb857606c21cfc04301b613e4afa439dab7e1df2099c1c50e0201bc24782ed2b0e4d9498a86d70332064c099439988d24e2a157c23b05220be20abc157003108be2348f2682af0e642b6864b26320be430e825b04be055c00e8023002a4604899943d24e2072c38791a3031628a4a2a82af05fe1aec379822f01760fd461a8d1707a10e6e234962708fd0e6630e86530522006209fc0170a99031e10f80c70bc10006000813e872f00049a7437f80024eaa1bec0010e510de6000875884cb0004392420b800220a2100c0011049073e324864b0c9d05ee1dd963c82771234982412da4e2127a070c06f1691033e4ab82f6815f179c333858b19b100260d59520800b15b446b846a800300146bf800900020ecc76e80ae80130e7c0678d36800b35340678d370012001421c83a5026e05ea067cd57000100260048004800300046ba40098012350402180e1019e060c68f40e1802e03740218001010e00b402c8d74819f010c067817d1a3d033e057861b23fa005c02181b12b1204b2004cd41039e0e946a680cf137e1ef43f380af001215b4070813b008600042838509002e35f46ba8d67080e0e742c282950c16357c450846b0d3650f2067c0e1039e04ec057841f06fd002607081cf02760e946a68009015e141c2848d8f1ad6107c14a89bf0f7a1f9c0678408839f00246c38d37040200046ba83b7039d08060658d36839f34dc000934500aa35d2070c043000203841ca83a51aea34dc02a8d4a81c3353401d80e11af905ee28485050f7e26fa070c5090a0a107c24a85070a12200440287e70f86101c298836a80133534004826327ba35f2004c0090d621e1a004cd37074615742848505006a00241b587bd0f861f9c40284950276082405785070a12353c6a38409052a033e06794588013107c6be400180020de410080091a72363c1048d4e80130de4100826500120dd443c80e10e361ef400280af1afe361c69b817b109a082c6a084311ace03744cd8d8282f708040028379087205ec0e78d3c84030de46c3837d000202bc6be8d41072e359c10088311ab10e5e14a93be86ff10c46b4945f1b190df61328d7f000a0de421c81cf1aa6001421c81cf072e0de44df87bd0e360dfc8ec8d5a86f336240008d7d06f20024057861b1ae20f846bc80cb0d2a01ecb5980ae86f309940048001015e35c46bf8d7d1a6e158c1f0861b12d635e438d87bd29520f946a093ff1b050dde06e84f92571099600480011ae235f413285391b120f846bc83e527b2360a132c0af000235f430d80091ae24f4c6c483e11af20f940458d83095a0df41324009a7aa02ba000c001000b02bc9ea8d708003142c28385090732107c1cb80010812101c00280088003142c28487e90fd61c743e1837706f214bc00043999afe0e64212842d07360e743f4871d08410e6e6a080af1abe360c149957687330e643de871b0fce59d42494399815e141c28484172cea0e742048407000a033c298860b06d60e641cd85491a5e34cc69e8293152915266a0803d10ce043220bc7e90e3a105c249cd7f084328941bf80af0ad2361c1df94a10196287c69f44178fd21c744b58d7f1a6e073c3f4871d06fe02bc6ac94a11b0d00260048531131e0de2207c8d50b610e7e2498d4c81c34f6c0708d3c873b184c06a840e86fb115435e8c86839f0e6457d924e82f714242828137073e1f34070c50b0a1231a2057cd8b073a02bc0708d7d02f635c422196151a8105ee6c580af223e15bc6a68d87039e05ec6a041cf88762fd20bdc0af073a362c07096151af903862158421085e2faa057cd891b1602bc6be96850fce21143068d4d10e235b2057c39d015e35c4022850b0a0e142428282250f920dbc29f80e119ee3434682841106f903860578d71073a01143e4856f1b0e0dbc6c5850b0a12038467a849719f635fa070c373008a0dbc7d28bd923f61d7425880e1039e3a6a057c39d1b1636246a6817b1afa0f846bc84ad27b215249078d4111de503c1ca87690f8a02bc34b83e11af24f642a493b2815f0f846bc93d90a8212b48e281e3015e105c9238d7f125a4fac5fd8d3682f700ecb42817b050a35b234bc16b031235046b686a90d2e357ca6383e11af12fee1f08d790883032c34a439d9b12360c1ce83e51ae10e766c184411b1601143e4836f1a9a15bc6c3839d17eb35fc3cf82091a6d0e761ce82091aea0ec469b44419b1610f4219844117d735c46bf8d411a9a2fac3cf8d3697d74544249c2091b0d0dfe285850906fd0e762848505073a19cc24993da95f745dc9ed456992d6) (ReplayFast.packedGroup 6 0x54b445f4359891a1deca7343538a8614ec8d8897e85e30fdc1fc80db0c5101de03b82f08253065c3408d1480ef313c1dd835306b204a403b8c4f07620eec065804106be006c00e805105fe3454230947f003e381489f829c86bf0104a2b4359989e0eec83a412980ee3ba462783b10776010400b90751a2a032c50a819705fe51fc48e94f104c101de62783b107760d4c03b81291a2a41d203bc0cb2896010406583590ae2460c511807686b301041b88c4f07760d4c0659521130201dc0298fa886a747441de42f181960dc4020807700a62712158cf2f245104e6ad081391cb107fe0ff86471bd50a6e2fe91df0181077624989e0821733ac2da8f4081af016cb3182b7024e04bc0ee810b01ae0ac402d91530b2a4a9c6388895043e0d4c014829b189a2c5c5478c471a76046a0eec05b07fd054e2b78152821715b402d888a81af161c02d92a70472468402d858703ba06840d6915301ae07d415b80431f120a6408542b184c6016c953822d13ce161c0fa82b722a63be2156d6cb238909ee13182f483af00ec7c64039807200dca5b41a9aa4605ee0408e8882eb070423c87010a3e20643fd95050e8a196c95283a1296504c664c85b321dd043638186fd1a59039606d828f26b9037e06586a6817716940ba4087989a30c458e880f18a9021607d9116803f0394aa3400da796007c04280bb2d26012c00696e724ba14dc9918c60801b00349e58c60801b021400f8045227e447c00685371426021c0c181cb0fd9021e0d888c102fa021a05dc099003d021ea51829c810b011489f80850f3e0032042d3cb053e05ec5e0401f808a021404e801f077645aa042c0cb003f007c022913f0109007e02285e1010e032c00f804b10be447c89f853f019203344d180cb2c360a743f680df14420bda043c045279635cc9f0911f0f3e44fc29b95552c3606a4630401f8096007c9e58f34801b012c00f93cb008a178488f8539232a0214006808704ea517413d408783063e1459c93f71cae044447280c9055a02ea006c085003e447c29c91950a76012c96c93cb0d8e021c5ee95bf2a42133ca9081311d6a41dc87a90f91fde00348074087803e447c29c919525b2012c04289311c9a164c7dc8c49187e4e3c6248b3909b249c462840858102012c00f80850b263ee45c885a921ed021688f853b17b2106c22b8d7301ca248a025c01f25b24f2c02285e1099244fc88f83730aae14e429f919503ae13f40868501092e148c2908bd9056202746b98ea91fce021c1fc89a90b260594514811b1fc204c4580804b172e316c6268c411526325c1f7404b8dfe165c2fb804b187e307c6248fd9188d012e4fe8fc322da1d8c3b4808505e218bc217804b21910ac61588f5317810ac6064804503e613547d0829f053a1a4c0b288e32946237403089ba8013098c004892083af06240b5801f223e14e48ca855706e6011489f92d9279617844fe8593022a13ec5ee816103ae45b43b187690ece1cf441982b1010a308c178842f1f6d0bc675b8eb11cd23a942bc888e8563164c4fe82b11d763a247588eb90c1a21c2158c10301a63eda0b0c5931ea2392c7a78f1f1cca3d1a042cebb1c5a4314875804906b2034c217872321a602147fa401fa23e14dc9e58161003d0ab61158c6082c3284c630407d869a1c5a00fc01f00fa24b427a816082cb0a7c14e80df055a09820b0c6b3093104c683d90131fe63ae487f84a521a101f600f911f0a7e0dcc022913f25b24f2c086816127c20274b4d8d7302ca021ca0e82f11d5226ac3ab835f021e04c403e82b118c101f614f892123ca046c03e867485e3148c281936b09aa17140e941a9a36207d411a8ed705f10586022801f021a447c29f85390a6e0dcc89f93cb0bc203240668161034a51d425884b702ce08dc11d84c703e23b5c51482f9057e26b426a807d137905869e5801f008a44fc88f8537021a0584066853f035224142a941a9803e0dcc4918045021a447c29f913f279603340648093047650742428de50351058606680c9003a22fc0b080df121608ec0fa81a9853a0bc46d2410d821a2814b4580d71245007e022801f0352036608680d701b2248c6b941a9803e497429d93cb0bc206a404a845b06ee318222dc15d292e130437186db0dca4a44b6041a982ba032406680911356525c5cc84c0803f4b64a0e801f047e03240668099012608dc11d8017279601142f0911f227e14dc29c86c70352116c24c852b0db61b7c25f83fd07b1116e22d93791d1607c438441a98a7626ac45f89451df60fe424b84550be61c5c0d4401fa83a005c96c93cb008a179c00f93e1013a35cc0b289c3098a021c93d8623227e47ec4d5849703a60d2c658961b0c4e3e1200fc5e7283a005c9e580451e2654c40ae809512625b2c950818b0c4644fc0e58cb109321044016801f0fda0a7c6258f848bcf1784045969b120624c40c581cb248a14e41ec879923ae32ca2d4d07721ca3d2c87c860d0b5117861d692d88b5321c4425876b23b6503c6cf4569816e147a2b1d55d1de915764af815d1475153658e85cf164115260e28c588a6318ec75d450b84c63cfa24ac265266d0aa60f488650daa0aa2249c493092a2b9a02fc59100be24ca172c2e5195514263aa8cd887eb0fd411c8713058a33641fac607058a51bc2c382391d8a4ab41fa8509132e))) (q (q (ReplayFast.packedGroup 6 0x31d4b6a94ea815702ac68d823b196a1bf45b281bf02ee336c014834900ea1ecc3d7874510a61e6c23d8d071a32546466e8803028a245433f8c75022e064c0f38659134a535c64682450de105de3cf813b847632d2055cb65047632d41738b652a3208ec65a80ab260a344a055c70d05c207cc66d823b196a04ec5e18b65037e00a419a8f9d10f61324687814f02ee33e42ef80ab079e54ec9928c8d023a047c3498c751e42341a0bbc87b2d321c340f996a302ee0fec643845909350b8666d823b196a04ec5e18c4d250e344c170870d07310b861908b65037e0d043d9874505c104ee5b292710276344a3dfc08112ce39ea2bac4972d85149e5b281b9958e1efc0dc8d131eca49ba0dcc7bf03722f0c563806f05ce070c9388d1b0dfa0d243d987b70e8a1ccc3d681450aea11a467c87c3032a02940c892711a360734b6485272296343c26483cd25311f0e1738ac703722f0c9388d1b0dfa59523dfc1b917862b1c03782e7033214f4689927112ba346a2bac1c300de466a0dcc2e70aea1cc43da81b91a3115d6563806f01810d860528c4282931f0c0a483611969052619f8b65003250fc5e18c8d062e1efc3d987b70f5e1fec42991bf196a0c5c0c881b50292098c350824303e6346417387030aea16cc66e90228aeb0e540658deb00ce1f24683811f08fa5964a82938526e64e542ba47c9a98253ac4aa8cf886c31f0c0c88b6500322f0c11d91e5158e344c052806f1a321c041b047c38f8608d465a47c3a87e32345b282e7043e00a4563801917862d94131831700de37ac03f8077072a2a923dfcb65037e49d20a4c149029a5434646479f85ce2d923ccc28f1d451e1eaf98fa68eff380cb69416382c60c4a3becf3d0412433a3b5c34b03a51d760488080800b181c00240f1864e03c23acc8111f850dde1bb83c88eaf2ae43a6c07500e629620fbc56d03ee48a239bc56d293a3362394c0cb007a305a392cee315c91a0e29683d88a7300f41b8853911d6116c0e580df120606041db45398e4a14e401e83710196090c4758e6708b646bc50a91d9077a1a0c51986eb1d56218a392c0cb04862854aae86828e4722542968e7083570d2c0d5471d814e17642a4471388d24862384c2f920751bc618c93928d9706fc44693b48957053c9d293e90e9a1b2c40384aa8dc7122466f46d78902337a358c011003607ac32f4697872a522c34b807e8d4f20c450b46978196522a34ac56d0dc22f3a33ad3d116d519ae6b1825a8ccf098c7ad449d9a221272327c70f05f226b481d870d1301191e278919e8c770b647d543a19efa3baa1b9c373074111860db84608aab0ba42d0880b06921b549f14537a3ca133e0e5815d0122062a22ec7b925250f561a683bc8677194480a42f1a01233ca138c86305ee40ea098c52d0cd5044e244819081bb046caea811b17aa3352048c043054a4b0c00b818902fa060c09893bd052a0374048808b11ba3d0c22e80df0c7611fc1b790bf1c4a380455c40dd808604c49de80dd02260a94961801702fa060c4ef8e830aaa241431d847f0b660f42098c131030605f406f8113054a4b0c00b8189008609c42d9847f05e2277c48283d085e3022c1b7959284e304c40c1817d01be0a9400b864f0c7504c60c1804311ca04c406482a525860bd4117818300862394088945d002e06240be84cf2626379c1158a1329760cec29b85410a8622041ea82f082630a9496182f5045e060c0be80df00862394088811328ba005c0c49133268e19446f382710456163ca5d83c90261133e3288271099e43b2089c2a50086191c82882a50c8e044c00b8183268604bc46e8e828c8f1bc411f817d030622f415292c31a2a005c0c480430c8e193eac48e828c8f18ec1b790348c770f0c9e483c88c534bdc24c42a5854a062424c8fdf2b12010ca2e818303120a9424c852b0dba217c00b817d13be24147c74377801a0f12152c017031205f40c180950efe06c4152945b06ee18a431d8e8308ce1b74295463b85ea20acb3493788c530a9424f4377854a127c04a945b01320ddc152818908eb217c7aa42a58086517423a804328ba0be408384f9054911d6006809902fa060c45e8235047a005c3bf81b1012a06240218475139a0bd413181070166143439b83df10fd11d604c818302fa005c3bf81b1001a02540c4804301ba114c1bb83c50a5a02341ef8f6e885311d49b9922f0851189e72d828320bd188e387919c838f071c0e28ab284631bb4118461385b22e9a099c5a10265182e37f8f1c8c13069451743838a6e0e0a23cc01308f10436383810c88d7004423544078076101a301c0cb032d17de02188a08be708d4a5d45e788fa245a2f1c02716bd16d62348f288aaf082480b453f867e27ea118c2311c8d13b62b685e284af005c12b44c7802e243a1c1c543070510fe70c894687530ea449e4425887e3b3474f84251d8110fe852843f220d13168f284988983379414e44bfacda0eccb3944b7825e38e2258cf9b1bf51296527966a893b13b45df8bc68927026c73e818311c912360ad824f0619054e5e0815319b111e6011890688c3173c75e445b819638ca22bc27d04f23a22217c37507e22d721ffc1c3037a2d1a1fcc5a713d90016302800487ef19644d385951b810fbe953961f0c110eeea758c910d010ec6239849d20750e8646c841a86e7) (ReplayFast.packedGroup 6 0xfbc66c82f705f236044be409f879a078c24b81a9002e0efc1d984690ada18ac2ca825f0992148429186951aca169c11c89f119b21cdc16282f705f2095c30280050b86235c748857d056a13cc61581b1013e0adc07080bf0e5e1cac3a28853100e19f415c8145254a064c684874317910ae65b08b6f16ee21dc57942b798560adc15c8a6281c301bc15f80e116ee2cdc579831709550afe33e94f310b22cfc5988b4311b62d0215cc2b7159e2acc5388aa31926047c1978378856f19f4a798859155a2a743d6935884bf125c0d48017076615b4045825f24e21c346b9852b0f9e067c0d1850d23ae1c8a12fcbcf261e12fc8d741f385720a5a0f1c49710be1a54302833683bf078c8e241b9a25a38aa09ace0d026a3a5a0d4c23f07660ee42b6955d0a5a1a54b5181a5a35e0eda057c3bf0ada2f3c32694770e2202bc46b419ba61e00120b4c07b09f905960de8360824b176c37f860081af05a40d2853b024a01ec06b816504bd035e092853b26d613540cd807b16b208dc06b93e12cc5069629d812526d6135417c819b8b0e01ec11a85c5254e450c703801d00b60d2c99a418d85de450a0b4c169053a01ec0b2955481af0afc4d680d682d30494a51853b00f60594335825f1dae0adc36381690b0e284c11b8ec9254d05a603d968a82cb0054011801d254e08dc04e41258a760d442d98125076647dc0d284d51fce53c4b0b412586a2161ca028693061e16cc894856f00f6376411b95d127c24ae48b994071dae248432740ef872a08fc0778587250201ec11c9143024a5a2c76b4125872a03bc2c392810c0a08f4385823922864a9c095801d06a2237c17c84d5057d03be0778395024a181400b93b9047a059400284ed0ada4ee400b870b05f20bdc1488529093d059611f8395277201ec6bd870b0dde4f446b9968b232a0e5411f807f0836368c3a691a682932cfc599831715d504961ca86fb19b103be302812501de0e549e8844b09aa1c2c66c8d7b277208fc46686f30d2201ec11e82f705f205240d193e1232a5a94a0a41498b0a33640a481a7035a258416184632d9a1e644f7414993460a740b2825111ba05a20a1c2ef0981049607783952772005c002858527a2112a077c3950df502ee8ca8e7881571b6441f85fe815311a4a3c4029817602ac0548c4d023200a45638d1905c62d940a1896700de1a448f083030992344c7b287d4817702a46268d1905c602ac077870f02322f0c687814f00522b1c0db8b6512ce02043df806f05ea06a418d8c8d0d26578411a91ab1e060e740c88335014a0e5c08f8d072bc64de48b286f3112253dc05d8cda81df04645e180a9189a346c19381a916c902a605480ef1a0e049468c82d70cba0ccc0a48d1b0dee098c0148ac702322f0c0db8a0116ca01bc23e9179286605dca5c85790b3a32343a0878f0fee201c99d844d048a50e4b5d86851a1e08042de929a81df2d940778029037232d40c691d081df00a40dc8cb5158e01bc05481491a36346408c8bc31a2603bc3158612831b00a4563806f1a3202a416b81491a361bdc08c8bc3036e11a424b8cdd22b902a60a48d1b1a3204645e18029158e280463a8b65037232d41778027191a0c7c0a6868902ee341c8b78245060e1e8440e80a923ca344a0bbc14d06620bb403786f7036e196c08f847d297250cca9e8cc3092a1d042d2859b0b3a18b405180a70f360dfc1aa85bf061105260148b65037232d40a48c75023a0ccc0148d1905da2b1c0378119178606dc4678d1301820c0c397872b1a1e1d140a7814529720994a8c8d07014e3e9467c414985de05220a5c4e70cad050e08c8c770ca202044b38eba82332d9408c814b1a36050c37b8d18828705dc6898b650286336c0148ac7031a3134b5f8d1918ea33748ad418d8286336c0bb8d1316ca098c0148ac723ca08d41628191014a39ac39788530296050c68c951918ee337433e41779a32052c68d814319b600a45638b6500e20bb40cd414b8286336c0148ac724e2344c68c87010916052c65a96f5058a0d645b2414b9a320cfc98282c50a220b7c0a48c4c82872d9401481770296344c0148ac7037a479411a806f058a064405280c50e5e1d140c6814502860474b5f8c74831b052c68987150e25050e0148ac7037a052c689871500de08d40c880a5018a1cbc3a291e5058a07340a192a501d6341cb6584971f4a578c1b986e682ef06e465a414b829602ae0558cb4829700a456381bd046a0644052806f018a1cc440d94bd1a3104ee08e82a8823332d401481b881df2d9468c8d131eca2d440548c8d1032009c3a28c7526ea0b6471882451cfd02ae2938029813205dc09d8bc30052341c07780ab1a262a243c040ab8156032c5b296991a32346c23e865b29ba0c940ef87b30b2a387a077c46916ca00a46838bc3036a03bc68c81191a36052c18b8c8d11363f9a0a5c0ab1a32196c381846916ca0d140ef87b30b2a00342f3411996ca0784626865b0e06047c0da84f129ba0c94a6c87b3259e077c9fd80eb0f26214c315818d040631d41048ed71db103be24c8029978600a47578d1280532f0c05584970aea3e94b4c84c90a0233e468d832516ca06d468c89370f6e1d4c0a587af237e1ecc3c980290bbe043419f8a0324ca079c0f98c8d115228ac43589af06fe03bc08c41f39a322d94b5d82452a12)) (q (ReplayFast.packedGroup 6 0x58a201fc371002e04040198dc7007e11a402089b1077a515c77291d1003600740278d15069651fc48e8f251bc900fe234807713623ba49a1803f0506046c1de91d118a504061b8802d142d00fe1b88f4d18fe3d442c993c080670aac9d8402d8082518a001cfe9213a3cb4125802d0066383482d80cb007e40a413c80030572427a001c5bb0aca1aa40808775043a000c041916d0ece1ea4195816b2571040635487a5065605ac22d40538c1e34c45b392fc807f00cc706802d012200fa019cf2d02023cb4019802d0b76159482d805304c60a3c14a916d200e427c5b3876280a73cb4029909f0026082484d4053805a416c04880431e5a00cc2dd8813050a1d8c5b3913d200d00b6796802d1c1a014c080c2052051014e74b8053213600b415a8e0c80a70b1412585bb1e5a15942ca8013213e0a24a0787630ece1d943ba87a9105e086482d86a92ce237c419485db02da0d6a016cf2d1d2e00dc12585bb0aca00b4162905b050645b43b187690ece1d943ba873d0f5220bc10e82190016087c029859500264ab43aa909f03363ed435496710202040c1108329036a0d6a029c24b1e5a00dc2b2905b050645b43b187750b76086410f805281cf0154a2b4053912253d461288b8805b3cb474b8037049616ec2b2902904fa45b43b18775043a020c15f8017007a3cb474b8037205209f48b687630f0a427c09a8277212a401c073802d00a607e47da424b9e5a159417d82b70582092c1618135212a0a7c8c041359e5a427c74b940f0ece20cc814827f02690b0e021824b20523cb410281f91c1a518c7da424b856e516c160909f056e0bec7968e97281e0b0c3b187851e5a092ca7a8f6f0eaa3ba484b918108164252161cf2d281e1d9c41993cd212a358482d42c1856e0bec009861d057e40a4148945529e90afe79682b98026081c84d42b7a00e0bf482d42b584123cb209ac40b10aa190c84b81350eaa25b2125c2a10556092c80342b385be2d6a12fce031c9210ec79c422f8c9a1af435d8bca83ef0b9458a41a9a07639ec211843b2091069607b8530807f00fc702945683375b4c3bf909f08763a5a0c9c40722d905a677b8a3c817b238405e413f827e05a475d82851b2105a614182871b7d04fe74487cb051236b2070c46f14c5004e04f802f02d2004c81d80e123a204fc2b6834f0b5a06844b78d148027064c07081690e1e027c8e880130ada04fc914802f002e0d3caae85ad0a5a06840d184ed0b06235416083830b8a0b241ee81a513a105a60b481f70196004c09f84350352066a0b4c02f02d24f2450d416981c204fc0b442178dd216220fbc01703ee0384009813f005e15b4aae85ad0a5a066c12184ed0b0a399c1ec8e61035301140d441f7827e14e20f1c5cf09ca144a0d4c13f005e15b429692291491066e09f809f0ada225a0cbc47109122b3a0b4c6bb0d7a25ea009c01302d2180c04f81931b0a0f0a0c9c13f0b6505a609f8585234104fe09f809f005e4f544c4823f032e181c30288d70ada574403d864c827f005c303802f013e15b449d85b1246616140c9823d0a4a04fca75895b11a60ec209fc47f04e104c600b8b9a8243176c05285488217467c1b4402f821608fc017410b813e042c8e880170ada225417c82f7052204c40d096ae8217005c2b6810b047e032c15792290b5a161411d82f702625674093855282170484017c607021600bc04f845b27c208e41f79604824300bc04f856d245204841de9604824315b42d6899f0ada16b42c1955d2452042c017809f0dc2171429c81211c6a3d740fd8fd4805f00bc04f813f0ca24c3c0f1413f805e027c8e8802f0ada04fc32981a9034904fe017861b0c92066c04f91d0805f03842b6949d013e0be417b8649005e04fc9a194d70cda52040fb413f9a2a0c0c20a402f85ee038404f85b50e1a149435d816905f21a5446882b3002e19241fc85b70ada52748aa819f113a04fc2fa969922ca098c5e986a1077a0e5408582c50c564f2473a802f04be08bc10b425f851a287412bc56513a908be65f8c8f07ee390a10bc2170f8e3c7a10bcdf91e3607ec7d141e3a3a2069600b856d1a2a19a40708e170c920692070c01701c106a611e852c834b16142c085c51869066e11782f4832715b42d88581277213b44cf41698ada48cc04f888302d216cc38894e1123d05a644181690ada16c42c29233002e027c48f82f712b64ee40c989a1011619d20c9c045235e2daa0b4c5b30ada16c42c285432466005c11e8b9b035a247a002c56d1e06220432991ab0aa20012085c01700f603862b6899f261e00142d640bf8d7a1942057c10b1cf500e601c8e48813f027c94088810b02151c9dc85430c7a161c057829108ea027c24f40af813e4a042c38508813f02bc34a85a70352027c1df80bf01c208e49f0823d2362336439b88ca81c302bc34a85a7002e13dc0cd40bf815e027c0b484fa815f02bc5e785a7015e005c0cd40af802e02bc32a89f6815f0ee42b680af0e1e4684aae8583076e17140458c86815f06a41d983b90a5a090c73381a4813f06a400b856d03c6027c057870d0a56068c05f92290ac502fe32a86c4815f027c0f184970352005c2b680af179e1934a3b930f05ee18a497386190c2e4f840d0821706a5027e04f81e30352005c1df856d0d2a169c0cd852124e21aecb4593e10472) (q (ReplayFast.packedGroup 6 0x1c920b8c1e501961d9c299835682df10b4069840d19c90006000816584762aec673816f19e249c45dd823502e2136c5f78b5324e22eec0b2872d2372258c014416f99de339c11d8abb0d421bdc0b78bbb046a47945a98bef058a06f403781d918de0bbc61d86351986338c0148651104e03dc1528eba83b301bc0de811d03d233843cb87492a3205120b7ccef04762aec0db817103b230ecb5f8b53046a31bc5f78333023a07a467080a502dd07660db86870dee21a40144171829e339c000c001029a077a000c1d904762aec0528029044206dc0008c3b01f205c43a8873102ca2d4a000c23b157606dcb5f8cef16a631bc24480f300de0002110c30319e20c7c0efd41d1915076611a8bee8393000c216907282df1e4c1be41359be6373a066c44308563ac2064c0c90005032e3548256819303240fd8a2d0336224483340c9800602667a884431c95025e12f84171e61024e0fc8dd6811f02640318237011e52ec0658c60811f023c11f85b30132018c63080c91e9e005c11b8093012e033409a802c819b0334491848512bd04d61b184091ed620f425d40c98132018c047823f005a082411b80cd01925a740658bc121f6182407d83e51246077c25a90f4819708fc04785b28193018c7b84099805a032c0dc91a5013218ac6d983630192033400982211bfa3b44630945f1c465a746cc8697050658aa04cc0970132024c6d9808f1c5638b42b5803b1bfa00c414281e50ece20cc5d08e23015a110c68f8d98815b15ac142803b03ca1d9c4198ba11c460f8470e87c707ca21c43208e270a66529412b93b91085023e065808f049a0dda047c0132792032c0478dfd1b6638b41428031072a000c477875b1b3205bc711408f8126025c09b8003046e03240668017015a22fc2a981c9026a3d3c0478f6b03be12b4204408f802e114c4628385011e3daa09ac097015a02640498137046e03240668017117e154c0e48d1f0476032c0fd8209040a04d41e2969d1f9904d600180cb00260ecc09a8a2d05ee1fb4ace41c9802e032c1e183cb1bb20dd44628385070e023c7b581fb13320722056c137000608dc06580ad07860f2c6ec8375002609047a78f471e923c7c7a8887503b2392a120c39503f607247e38fa71fa21aa47cf40ad819602b4b4e83b318c102b611d8237015a04dc12080cb06ee004c09b8003019a032411d82370132025c0fd8135115e397c3ac91431bb63b5c7a94135872a1f1c13185930bee04d2120c0cb06ee004c0018035072a3d3c7b58f511e8e37342e7840903be183425a8135048105be04c80971a3d054eacd94a51d6902b605681d9047e04dc00180350132032c1ca8237047605bc4f281530442004c354829f1242092c12b8c21040a16dc5088fe2815b076409b8093012e032c11d80ad078a0936b4e8c60815b005c001803501960e540098593049607ec3e3877f0b5e0ecc4d087ed12463f7405691871f9620f46e9424b9e3e392c7a78ef11ea21aa42dd84430f81076604c80970192033445741c9a18652ec7e7413786c600b209ac02d06c6032c1318e4529760f14009858f254e164c0e491748253077474441018b9e3352072c09123c90356b0d80808107035412640538ab23d3a016c02d00064f7c020c041008e005c0298831136222441de962906960d348e8945700a2013c00d80cb24163b240948d15099e1bac4ff891c80a73dec02080e524b2012c13a80531b6638a47158de30abe04d46ee4053809609d40298f4d21f640448ed8763043a16ec5b34053809609d41048c5d1e9e3bf44c986a91de216ec5b3882d108a59c42d0863e80973d4487e82091c5901069ef86a7178100c671589eb1bf900b600180310082518c001802d00620dc43ef8a16806300b4001803104722f046388cd88063000c02993c918c200c4131827323923cbc0804031808a3d34630800d0bca44fc78f8db31c9604dc7a7855913fa3d44025824b0d522424018405393fa00b400180530206087c11b8082820736641048eb68107087408185bb0aca318404181d91c5a09dc8b687630eea3dec10c82fd05f6378c1558d6e84ef0a0c6fe41d98206082487e81d9050641e20ecc5710aca45b43b1877503b249143be4103a52e43ea041d40f0ed21cf43b18775051216ec10d800b01060114006809d0bca05ac21d810280a700b410f8003002609dc0298239075e399c012827f03f638b440f827d1c3909fe7e8881f1f8209f6045868284ef15bc443424b85420aac8b38efc84432f04009816c843b3fc41048ddc80a73664019ce4b03f63972016c02d000600cc02980131781014e66c94bb02a6014c0b7d5272039054e4c6904080a705b414f859313fa15840a98d991bba36cc2dd881300a61d9c6f18833172a22220a9c16d0d52158414f8593178227f410e804b172a00c40a98f488097392c2b089fd1e8e3f0c43a816f0b52012c7a4421d8ac245b410287671cf63f9441985bb00a635847fc903927961dda0b6cf511c5a08148214033805a000c9e48032826b16ec02940319c9600c477e410186ee0db201fc2ab06960d343124033801a3184a5d83c90bca00cc9d187ec806752ec1e488b1069647443048a18805b000c4d88371008200cc01f8891005a0d7c028810108ca1704af1410191220ef48e88dfe807f518c50b403386e200fc08088910066) (ReplayFast.packedGroup 6 0x26e206bc01301ad040ea5d87a28127369400981031bee024c6df41039e0a05a2070cde1032e038452c40ffa8a207ba077c06f00fd039e01e80e70781037e17c82f723d2385a066c1cd02ba13d405f9347031502fe0c596df09f23aaa03fc66f2979011e0408128800333bc0008c9d0e0602fc5dd807f00522d4c4cb951901e6203c3df87611cf6338c08e8c6f2a5245bc64595f5287a0c5c4548047203610f48134001800233bc1768b52800302fc5dd800119de00a403f8ce909021f4a05fccef16a60bb4677802900fe2d4ca8c80bf19e218cc81d849b093e479464e81bf279e033432e8319064631bc645952918750336014863316a60d0c0df93cf0f621b4442384eb115902fe1f492710fa501fe05f8cf100fe0c0c0668165193903365a98cef017e33c403f927117760c0c673814f0052135c07981b5058a4ed43db875302e501fe5a98ce90052120c162807f260a327203fccef16a633a403f82ef119e31ba05fcb53017e3274a8c80cc817f00a42758b5300fe0b140df86fd06921ecc3d88847017e33bca8c8141033a31bc2468c8a819b2d4c03f802904760bbc6778abb18de1bdc31981bd00de18ea03fc0cd177600a403f812d19e22d4c61d86510122069203fc07f18762d4c0668bbb012200a4a658cee80ff2d4c0668bbb1876037c64e823b157601fc077809101fe322c9ea80291e4a01bc20f40ff863a33c49388157298a5232077cb53019a2eec0148c3b01ee03ba06fc029187603dc0668bbb01be03be0488e8881bf0c541918c8b19e24d5c1578156819b30ec0668321193a037c000849e81bf30ec0668321193a08ec55d802901f205ac06f968f16a6499c03795191b39037e61d80cd286a2ec4a4640cd805230ec07c816b02f5032e9ab81570d8d02fe5dd81bf0dfa1a8419f8f81068e1edc0478647157502b62778178813310642f54053958a2c92020c0910b9100ee00b803d02c500de8ec8d20806b25043e780ae80670334b674025804a00cc22d4025806a00940198080806b08e4029802d06c600d401b8eb921fe077c4774037805a014c2c980352ab20d8c1f0803700763a244fa88ef1d8a24a201bc23900a6010401b90f902da434c7bc88b1011652bc468403b805a4ff43b2882f0ece20cc1b18053239e17d4354967102e22e842db85bb08862bd47f693d92b3500d60298593005a55640128037047e17d47a88f4f1e3e36cc12586a901de5902012c23d005a0d8c02991cf006600dc11f85f504c602b47ee8cd913ea00947a88db31de21aa401a85bb0ba220b45b38efd051e092c04c80ef00e63d8a012c0ad13ea3f741318053005a17d401d80251ef216ec06540ad806e08e4953803300a6161c0f88e051dad00ce01b8013013602540168041047e00cc05690f921fe06040c383e121a652bc476803702da3de437688d0815b00b4056859300664ff43b4873d02d6010411f80df017e3a2483b968711de0e5403a80791bf9037e01680ad0b2600cc9fe87690e7a05ac020823f21ee3ae4b4388ef072a01d403c8e2a817f00b4056859300664ff43b3883306c6473caac8095008217d406586a902e216dc5d0844302a63ac2019c0ad0066164c016803700f63d447a78f1f01321aa462840ad806e0fd40208189012240f2019c03700260a74131829f005a02fc44880331b6636647168443015900ce0168891013600dc11e816b0082005c06f8099012a2684019844321f203fc7bc4033808200dc75a803301ff4b2449640df847200b4aac8363239e010406f8f4b1e9e05841f094c71e79037e016955906c617d49fe87c70ed201d40ef873d01fe3a240b88eba817f00b4aac8363239e05ac2fa819b01be02fc83a8f4921e205c487940df805a0d8c0cd823d015a0ef46d940ad812a08f401687c7072a0ef47158dfd006202b471640bf805a1cfc1d287c71c95014e0098036808300b41f28f4f005a0f9483d8363006e08fc11c801321fe10f414287c7072a01fc0ef4037806e3d3483c804104c609e4141826d207e3adc808804b8086024489e4041806e43ec7f885bb1e9a17d4016803b04ae03ec1f286a1011643d46fa87110a0606040c380df006e43ec0168ff10bea3d3401d83e521ea16ec12b86a127fa1da43e280fb011637d4388823f12863adc281818703020d8c2b282391c523184a548ec512be43bc1e2835c806f08e401b85950082116c43391d91b8d010601b80410b2a08fc016820902062f041b180910b92469a01bc595008200b40fe803700a60a0c695804b0ed23b14b4087c5072a0ed44df84392c51014e8ec8fa6809700b402083630b2a1a5c01b81fd0f8e10e48ec8d211f9100de01683630082082401b859503ca17d410e8c611ef616eca5d82830d2e032c12b87c7234e06e402586a1085a388c98793d8808301041ca805325b2000a029c3950b2a0d8ca47968129f5010601680411b6600f40f2823f08b610240c3818111d901060298f490082003400140418b2a0104725806313fa07942fa836304963dac204808b1bea1c4438580bf09f6140c13184a1095a05ac0b78f4680a716540208e4b00c6079411c8053047e00b4630836329523b147b584090f7a3cec4c3871b00924fcc8d840418b2a01040f2823f00063dac2e9840883cb3d3c0f291d9252d07962ca830483bf5394a5d8fdc80a7157c02941d9933a))))) (q (q (q (ReplayFast.packedGroup 6 0x105e08d8417162230bc19b8025026630c220bcc290236105c588802518620cdc7d296f3185910a641195010daa3b2a20bc11b004a30c419b8c271622101e2cf86ff0922101c420885b2cba1cea203c7350e9639ac0cc934c87eb029c2a543ef814e1f82121cb55048504e609c826716250f8e398838a87770204241439b8e0210a21c6cf8305c90e2e0db932c85d70bac3654367816a12da19cc02504850cb627a853686570e5453e431b894613fa185c2e71dfd097633683ba8463173c5a3405d80ba3ef2117c6ff0bf507b68f289ac83d707b412141dd92ea593a0ebd15f039f065432b41b387c647d20d6cfd1088639720c5c0250a71058e048813186b25552044c06f057101c617185a108921b545064047811249c4b4192d906b24474279870d1fce4dac7d088e711be1a3c8ca8071093604c402389f3046a273417a41319236114c8d34071ad064b641ac911d0a9e0464a90811b162e0d0c248807111f104660238bb9186e0c6c6444089a4e25a0c96c835f0e1a007435d802f01122f2c43c927123a24554023819f23ee27ca044c6bd0d7649c41af8bcb09e64f5404f869706b244740ee805984d6566a022c22d048500ee01d801d0932005e01d801d005e0094938870d06be116c022805912721bcc00b807985de08d40f740178d1e005a02cc02f003a00ec938845b008a0a44181864b004a016412183f916aa06b48e283ef05ed0166017801d007649c422d80450e1a1924177834b09360ddc70886bb0a550116938835f039e56ac1bb849a807700ec938845b007649c41af870d06064f54324864b003a00bc8aa83cb0a4a068c236822f026247145b5403b8c92192c00e802f1a2a00ec77480450d761af403c93d700aa1b3470881cf072501169ea90348077007468a802f0bc90076044803b0522192432582950d66026c04a8045226611d400e811900b20e2c1c6892d238a0d4457195fd0b8d046689983f508ce1a3c37593130b8e24b405991c4808b022404a809b004a00bc93881d700760a440b593d51e6e1924325829504c618ac35082c5003e011449895fd0316272c0d9824305ee0fe410f81ed03d60d445718367082e16dc22f86f5079a47141cd816312a24c1408c855506a616e416041639382058c19587a50f521dd43b3821903263bca08cc11909a634920b1c9c102c60cb43d4876703263c0417e8ef282c714fc43787b70f5a4d640b18d2516e6061e03785b8808b00ec32480890d76007c35e8187046201140ebc08900760a443248295007a180c35981d7003e0bfa0ebc03d08ea5344027892d2625069e4ab89588073075c203803881bf116418540178522005c1214089811200ec9ea86490c9600bc012845b0486031c06f866d0a0e000c7c283e51b5d037e17b808980760d7c177823508b607bc022c02f18c100ee06f8693004a48d40ab861d06b209748fb81a7055600ecafe91e107f100ee06f923502ae0d7c349803b06b247dc04489c9008a507419c802f0d7a321c5808f6b020b08248d340df804a041406f824289072e2c7c38e8881bf041406f835928620d7caf182f529ae2734b0f85c52c45041606f83592862041206fc15701be041611a810481bf009417a815729ae090c4e686231102588c00e91b081970a24b798d0a802f005c06f408f811e032a020c08f008111d600b894a82a3023c0a84471811e3e4a237c08f0949119600b872888a7023c3a6444b811e1daa0e3c08f038d10d600b8e168777005c1dd442d811e224a0abc08f02ad108e00b8f88882f005c26141cf802e073a20ac08f0ead10360478c2a8817005c741408d802e02321b3c01706cd0bfe04782fe87f7023c7e24079811e01e21fcc08f1de90fde0478ea087eb005c5d443ef802e40121eec08f12910f660478a348447023c11143cf811e27e21e4c08f1d190f0e00b8e6e8773023cae840b3802e02ca1dac08f18f10ec60478f6c875f023c58743a5802e227a1ccc08f243d038604780e0872f023c51b4385811e1e721c1c01712390dfe00b8a0886fb005c4d04379811e254a1b9c08f0ba50dc604792b886db005c3304369811e56f21afc08f27c10d7600b86808597023c165435b811e51a21acc08f1ae50d5e047922086a7023c90a4351802e12ba1a7c01709090276047809c8487023c12141d3811e074a1a3c08f14b10d160478a608687023c5474341811e2a5a19bc08f15150cce0478a8c8663023c548431d811e294a187c08f14cd0c260478a76860f023c53a4305811e2a1a172c08f15010b860478a7a85bb023c56042d9811e295a164c08f15510b0e0478a648583023c56a42bf811e2a9a15cc08f157d0ade0478ab6856b023c53c42af811e2b3a152c08f14d90a260478aca84ff023c564427d811e2aaa13bc08f153d09d60478ac284bf023c5664257811e2b4a126c08f1561092e0478a928483023c55e423f811e29fa11dc08f149908e60478a84846f023c52f4221811e296a10ec08f14a107de0478a6283e3023c56d41e5811e29aa0efc08f14dd06e60478a4a836b023c53841a5811e2a6a0cec08f15ad065e0478a9882f7023c56c4179811e2a0a0b9c08f114d05c604788a282df023c52a416d811e2aba0b4c08f156505960478ab482c7023c5684153811e29720a7c08f1559050658a82dd03ed035602180d4825b449ca3741298a06) (ReplayFast.packedGroup 6 0x1a3c1819194808b1c3400886c10d1a059c181826324e20d6420d8f6b07f60a7414f92431dd2000c17891a70066114a008c1670606098c38692710c92192c022813706be0d6420d8f6b002245541fd81a101be0e54178c00305e2566a06fc0df071e11b45b540119ed649c41af86bb0e1a0fec04f801101be24fc001959b0d2e0bc6b1590028023027c35d870d006e0f1424b86cd0022105c571416786061c34b4b852b0342068c36386c52626192c1a881672d56333c88f83b682cf192c36283512626126c0b38389199e0eda0b3d3a306de17849089473002a38ea06ec1690a8e059c66a80dd176a50742308c8481bb151c178816902ce335466681c70fae206c41d87ff17d2205c42384e5020215dc3828cb7066632ac05c85f122960f341e983e7283a321434489790a8a03743158443086e10ac1b98499082244241e18ec286e71aac256910c8667151c178816719aa33340e387d7103620ec08087050bfd059e1788ccd06660dcc5da839102ce47da1c8c5470e0a05a46428a0b11550dce1788ccd06e6137c65b4373a266100419982f10a8e33340e391dd10321fcc74e9193196e3d1431595c886670ccc5da84f70d8e00ec00c4333996e507464282f1199a137c2a381c723ba205c8dc814d12c62d22178d41d190a151c0b482f1176a11841818cd485e3151c938810119aa32dc27584f521ed0b561b183c0848300b401b8363114a015412042b98a6208740908af885170bb4594425789ae0b542a941a583ee0b540d2424183160f02057ce51084a081c0574037877e00da11ece670671085e1b18f6b06e610220fad14b067107ce0378256827302242d282f081c702d419c409d843e0ce2044cb5701122f9c04e8ced2c92022604486e319e5022604480e3027207d40008c6503e507d666f8c3d011200040ea8cf283e70ae40de800105de33cc63985a12a2504e604482b900023284383801a81c7022411e409d99e61b5c15c800119e6537c41087b90e0a07149768c3317e608d4650401b837e0d243d987450f124e5a008c6bb0d7a1b341c9801b00221264938809c81bf1af435d801701c613cc93880df06b2588c93893a306be04e420b801d2d52479451986cd086a17ba09cc5ed03463b4a06fc0e32746000c00b86bd0d76037c58083a724e25a0c8d340e3893e005c9ea8f6b01c61af435d80df002e2c049ea84c900060e8c00082090b420a2c89c824081c74f5400b8b6a81bf15b4207408bac3200a200bc0170d7a01148ce81f32356004c9ea837306b211048d7808b1cce1a5c1e28001283a50c41398b8d066630e43f28bd68117004c35e8045233a4f540f9844106be022c1b98881002e085c28380df03ea0f2c1c8866d003a038c09c41f588b2126206fc0df101107ce00986bd008a467401d84411781011600b826b09fa055c1b9803b052d005e00b91e509e649c435e91c506e6022c1af9195190e15048d581f303e9005e279801704d50096012804483d700940f54001804a000210bc025042d1536012854c8053009401442f1804a0bc21ffc02507fd0436012810c885b009421645b3804a38522b4c0250ad1021e012808680fb009403e4427804a109a2d8c0251aa116be01295948b5b00947f543f9804a0fe2145c025051516a6012894c816f009405b44b1804a12c229fc0250a7d169e012890c8b3f009444a459d804a1852296c0250a59163e0128f648b1300945444585804a2e8a2c1c0252b4d160601294c48afb00949144579804a16ca2bbc0250e2d0d1601283448aeb00945cb4571804a2cd22b7c025192915ae0128b088acb00946204563804a32a22afc0251a050b7601282dc8aa700945be4551804a2de22a7c0251809097e012825e84af009412b424d804a0932125c0250495077e01281de8a9700945d94549804a2c722a3c02519a1150e0128c5e8a7300946654537804a320a299c02516d914c60128b2a8a5300945784527804a3312292c02518210676012819c832f00940cb417b804a05ea0bcc02502f114460128c668a1b00946914509804a302a281c025170913fe0128b7489df00945f144ed804a349a26dc0251a51135e0128c7a82e700940b94171804a05c2269c025168d133e0128cbc898700945e844c1804a2dfa25fc02519a512ee0128c128487009469641f5804a090a0f9c1f303e912de17d93cc895f00940148cfd1aa2395414442b1804a0ac20a8c11502a112ae01e845b03020bfa252c3510b8e2b8a118c02504622d2a250c0250aee173cb6c8b80892b00942bb449180064004019448b92b6127c4c5445589163752208c41108aa23a2245c6a907433bac5c483a0890b01d40b744838ef6537a233c0a30189117e4c28142886301d403981f6834f069c11941fd886203ec10481fd1b960f846e4435d9bfa082483c42b3964201bc1a0414182822c541598b3c847b24ec6f74159847a04dc22f815912220d742f983c486bb476448841599222161c8d08ed708ce0bbc8b78251122204bc33681cb0212284c0d8815902ba36e468b835c88cf24442c391a105de45bc76b82512aa9117e01285b312760bbc5e04129947204a20d9c6f70b4206cc36a86d32a0619e20d9c6f70c0220e441b8853108e06ca20bc5e90b8d0aa6397872b0f2646fc15443379622105c0128c31066e36c408d4417935a105a224c5a10851)) (q (ReplayFast.packedGroup 6 0x134a0aac62302aa07140b384ff0ae2132caa692eb10e505562408701063a054c0aa84cb0d1612a440388150a2d059e1f484810e0218e4b278819102a214c403867b01be1b4426581cf095104b608d804d00d2120431c8263037214a4b2780f910322e2c429804915c204b48c0916f02830b1409ac5a10cf904b6af0941d0739046e1318651009a03ac2c9410b89020714b2788b5098101c69bc916500b3127c01b83ad07661242026c4810c720164085804d044621cc40c881510421fcc42987dd0f721114024840100e2046c16187bb02dd046e28a811b0f762c8c269866d025e4de48b28375093e0fc4aee8b3c8237130408d8b2e80e301642408515093218e4131865121e50136131863900b2194428a848100e20d14161804d093204462e79114809b016403882c30216098c31c86511d760204240870102220874165804d0cba3064a0c831d109e063c3c782a7048a0bd4096411184c602040e581110a2a04bc28b8a4310320c743f988c1088a10048b29379046a127c1c0847080e318e4240810b038a21cc40c8853009201c429880590fe6111420082630ca23aec08880810a2a43e409a8235028104d603881c5021618e409a853282834594336812f26f2127c0bf95dd08e101c60858141038a21cc40c881b1076214c03841418c72120408581c510e620643f984450802214c02488150fba016428a8b2f02362dc409ac2e30735046e8b2866d025e4de424f95dd085d042e31c80590902138416180ad098103e616f824680b3137c02c40df8c46054c27f80ad8b42593202cc4810e0218e4131851710321fcc223844508020d8c05691ab01be44cc02c811107b606241db40df81023ad475c801707c23a9a056cebb20b20202034c4810e0218e4131816b01f206ec27180811d76440c1b182630ca203e40b580811d6a005cacd4049859a3062019c38b23be291a00ec6350365006e00d833701be046c00e8069015a2cfc01480492d1200ca056c0df0022046c3198b2101be0044288811b003a00b46d896f306ca311462b80879f4a0222034c0df00360cdc00891d10ca2007487f854d23ca22440378e2c8093046c00e8c3700520bb4203401b803602b44648086803702b4043801d02360124831801a80931edc399813501be004400e82b30181006e0438c6d023602b4383801d00d2006c1ca80df0092042a09ac0ad25ae0072056c08700d2037c00885110aea0c9409a87b70ea602b4014413581be004428880690aea0c9437e8cd70039021e06f80111642021c2a4410b97263e945c7408780d2007496b8ade80d300740e180df0022046c086813500d21524a9b855480d3037c00d810b18da04d4008810d02363e941f6816b072a00740e1833f010e0d243d988530092311ca9a848911e101260e183490f66214c3fd874508fa047ca5c96591f660bac9c282d3009201a42cb837b0e7245a209ac0df0036042c08d8fa500222c8462b880f18a1042e06f80110216159462285cf003a15940e1833f023605042d08b4c8217037c008810b1642037c0088511003a418c08d410b821600740e183ee82171bf400e80a70d72152200dc01d01be0044085851100021bf4039854905ce006c24380288217042c00e870708de4e5c0cc80df002204d42a685b30b5a121c6aa4135927611bc715410b85ce037c008846f12761534715401d81be092c00883410686194400e40df826a0d0c0b381350322037c0e2810b0e0a4bb44c0964e82cf08d408d8e21026b037c09a833702ce26b44374135846a04d41838af701be042c099811a82cf137c06f413581be137c085811b01be1204a7e881b023320ec305410f80ca119a085c0df0236092c2a481c5136603ba082c0371275037e58d89b30a860cc406f8337030e2c6a06fc54306622c6c11a8bdb014a45f4399883f0c16046a05dc2411bdd01166f78241127500ceb798c46803b173ca9a90fe802300cc9ea801d0022474402283d70e120074022802900661c348aa81a30342004493880812d2e1324b6391d109aa4dac7f383bb0e0e037c2318e43017655d41908c1e81bf00a4adf82252a42451c08d8b170686418c61f40bb87ae10340828cbf0216390a022d36b003a1c3493896c7008a0d64473404580220074938808123a201148b282c705e606a2022c01d002249c40408135008a2c6430f8bde808b00740089271010214ba019d2710e1a004400e91d12d8e0114040819b07ae1b0434791950065011600e9697002e1c348aa81a124e25b1c022835f06b2588c06f80130795011e1258639033900ce17c8a32803b046400892710102011c38681370006007401991ab0f2a02ec29583df033e043c8ca40bb89e6005c05d401d826e059c04f8119008a004493883592c4628c43e7966f09e60ddc00e85ef1435059e938870d0d7e0d649b588e68233011c022839506ca000c9e885e1065502ee0b380ba820b0d0c13f82a504fa0d1c0f08274808f04641ca927100220d6488e8045060604142c986c702362c5c1a1804720ca479419b4105801a027c13594fb020a2c0208cd27100220d6488e800d02320c0c8d5962304d602ec7b5816785e20a0cacd4119a4e200440068359223a1c3435f8fe702321b049b584970d1e5b7446f850b232a0bc47b54045a4e2116a008c01102ce04dc0224333846a0bda0b3c70d0d82) (q (ReplayFast.packedGroup 6 0x24bc34384d90d5e18cc651405999aa04046638cab0df202aa015c035072a00446648059017200ac0618cd5198e05a408b8caa818716840aa85cf1e4620fc41b87530e661eb43ed8847148a04b401981b70536030c1f58ca500de065434395e92032172c1f9412d85920a8c0a740b9849a152c25f85630a4e0a8c1f1880c80b3004401a8cc900b20dc41dc850103ea4654296930f13721fb46e84059acf217c419c402b8a962edc5d5802b175d00d60088141006a02e47d2840d01ba059c9a1916506ea100402c815f05da04f40b2813501e604b20b2c4bf02ca36c4656413d83ca152c7c88baa825b13ac31986b5088a16843fa824d0e6a1d2c037869880b304b409e86f7002a134c118805882cf09c409e815f802a134c5728033167905560b28033195902e60a08035002202e208cc24d092a134c25f84cf00de29a205cc0dd197e02e413885a10236173c889859f2d66046488a87d90c66320413e89b5175a2cfc0bb8cae81731034014849509a6152c25f8d49099d00d619c8141006e037424b801106b20d7c0069555283a00d4290852302be16c40b383c51aba05548a580b916aa59e477784b50576306a0b3c59f013e47ec03487ed1b45057e0068339006e057c1e28dd51aba08ac51f9131096a12cc45d81a7011d00d601b83592aaa0ce424b8011006a36bc01b815f813e01a43f68fdc806b0d64aaa800d006e08c42d882ed006a057c2cf809f11f5057e1ac955506be0f140aa8b550fda1f3c72884250412169c6fe41558726484c2a091af03f9054e3f6829e828303740a084f5002205540a9815f09ea003450d415f935a0334431415382a60bb481d415581225b2a0a9cb3f169608c4275910e828311a4b64413d891204d6014827d1b62328a096cb4b091232e208dcb4b02ca5bcc6604119803626b417c863520ae495c82a41178d0e0fd2088c93b1c51042e49d8e2a805700ac83440f9870208f207ac22308922d2206fc34d035502d65e28aeb054a00a4b798bbc81670a6477c801a815b00dc8e840a9834a0bb400a408f852e099c00d40098012117c00d408d853a006a038c6330c7501a6490805b853e006a02ccc7d16790136008865080571b6441f401d970200445bd4015802a06e400e83cf00560d1411b91dd103620ec026816f03ee182c02c404d803a08dc19f804c803b007400a80110586340400e8153002a06e42fc816e809b05bc015839710dd00ae00e8153002a06e426884dd046e0044161401d868a0134161802b047600540dc805b046e007400d807102de0c940344071868a07dcb5f860b0fde087200ec01503720134161832700b608dc1a2802b047600740b780698b9e4aca00ec01503720c9c1a281f70c16168431a82e31072007442984c9015219f202dc04d05860d1400a81b9075e016ca0e831c80b74bbc40b8847237220543cd84e90d120c7c3a792a3124e47cc393801a809b00ac11d801503720d140088237079e139c8ee881b1076182c0fb402b809a0b0ca0e831d005600540dc8011079e08dc273834523ba1174410404d802a06e41a285cf09e208d400a840d02de06e41a281f7072e16844e987e2805708d40b740158056006c026823703ee00541a3404d802200ac328801b058607dc31a8535068900ae1a2802b046e1c1402682c307d207dc1a384df01ea12040b78517046a206c08c823a809b0d1401582370e0a173c27281f7009a0d1a02cc235047500ae1a280110586173c01583452d7e08d40fb821d047616842ed8719106a08ba026c6330902271c28b86d3102e012642386ae80570d1c1a285cf20f605bc19783450df200ac11b83d909c2012416c851d10de17644368815284e1a94100867103ed01260b78319063a0c8c00d8339091a3bba015c16f06320c74191801b068a173c024823b009a056c34d834501360164059808d05b200ac34e815280b3057c00d404d868a0c8c00d8319063a012411d85db0b9e07340ad832f0df2230408b809b012a1acc1a782210622087433181532cbe1a1c015840304160b643fe92f508a101260e6815b061a0c4c12a86e500462304119805b0845008e05a8422802b18e4240804d002a012401184010832016403480710a66593c40c8853026901c631c80150092008c026841900b2196ca994069827a088202cc26304d20fa419d402380921204380802300b20714085964f0a3644cc26584fe80b3005431c822100b229040b74059802a08841a280230092145424c84810e0218e413182e326e621643fe86c901be194408882c28047012428a8015009a120431c82631032214c02c8023044241b4162806906d1016600a86390a660b8c83640238092145400a8499009a03ac240826301f201c45a0865b00460162038c049002a013424085150c720504034c49901d6098cb7a80598ca214ba024c01500d218e41d78aed05c6579200ac0690902145431c80ad002a06e4294964f1032205442987dd00922b84336812f26f245941ba849f07e25774574401584c6145402680eb023602b4047801504e5008e1f49532802b055c038825b04b2199400a8023082601641bf408f82360fa4056804d01d61454240808f26ae13240ab94492bc201c4a99865d164502b608d812d015a023c6a19356815b046c09683e908020134240863904c605540b380ad1e320fda0b3c3e901ea) (ReplayFast.packedGroup 6 0x406187806f15b903e60e281c1002903d66a2819081df02948cb8b2d076a01bc09040ed814a176c3c191bf0e6620d48be81250ff22dea01ac0050212167c00980b303125624205839f02fa060c4808383006a51bc9c680ab1d5900d605986dd0db602fc9af866a800b001401a40e596922bcc5c0886b166d02262e7808881c711e419c40dd92e6043405b8ccc81af095c17682d70a61033622a960c818b16841cc40818102024400c86510069013602e842c806b010c8a080b2803b01cc1ca893b003a15e4714401d809a00d400e839500ea168c258823523ca14940ce96bf058a029426b811d055239aa026c035003a0e5449d8075002200ac02682e71bde0bdc06285a3027237f41928319098612342b740c5872a24ec01a802b00ea01341738def05ee00740df8011021a15e448a81e701ae033412180c503e1035e17381bf06921ecc3a2847b055e031428640cd9c7a535c1488dfd0d5238fa062c2e70b7101361ca893b0af212c47144035872a15e449d85a51c5100761ca893b00ea00442bc801b00e600742d280dd1bfa0a146dd401d803a01cc1ca893b018a37bc17c8dfd00ea004400d8579006a04e40f88235182a02948be872f0ede084c142828304da38fc6d08de9287a039460e4035872a24ec0268030803b01cc1ca893b1bfa01d428a8579096238f401a801d0d52033201ac395096201cc49d801b00ea00442bc803501ae130201ac3950af201d449d8073018a37bc17c8dfd0962004400a801b01c608d458690b3006a20e40f3876f042619446c940e381ae006a06ec6511c7d035e31a80cd809a38fa062c075058a07b204cc61f1d1d01d604c85a5072a0314039c07300ea0052062c579127611fc71b409988420262058c5810aa5026604c8339014e168c1ca8579127610c471b40a789b614940ce80a500e607140628731103615a428c870f09921b1434884cd09d9026604c84db046a00ac24a9304813302c404c823500560b9c4c8950110361cc40538014816308d401581c720b902662d18099046a00aa04cc70706924c1431887b3058233fc3b78073262e2d5202fce811bd9017600882350132017402f849706b21f3caaa835f261e267c04f800d006e0f147de914b1422033474380b0819b1034008802b021a11a41a480b1019700ac2c285a723a62e92058c1c91d11017e24b802b013e18ac0068037002200a405a8e9913d21ecc3d887fb108e0f141ba8d1d064a173c27886b680bb026c04a81cd002202644cf809f046a003424b8037078a472c02f83f916aa1b7c02e81810a5502660668235001a125c00880990052025404d80c1016202440c480bb0afe0d5c0658b688133033411a8497001a025404d80c1016202440c480990165033611a800d092e00dc00883592aaa01a416287ed05f20bdc5aa829d2a3610646d1802912562c7c2e784ae818f00ac1c2830b0f1902c601b80690fda0be417b837d124a0a7412880b1132a241c03080c7076615ca061c2f91cfa1fb2060c0ab058a030424a8863132e168c061866d268625c42358422818715e423690ee8183030405582c510c6127c24d81cd2d9653ac04a87a32cd2026c02f40c1815600ac16d801b058a041c08488630182127c24d81cd019a19b4a75812f0f4611ac2c8836d07490306055963d015615e449d81da815700ac16d801b10c602ac083810902fa02540c18423069e038c0d840ab80560b6c00d8e9910c60fa405582c5005a5544060849917ba0034034808f2d66094421180af01c624b2060c02b05b6006c74c83e901560b1414f808f27aa106414682e7094102ae162849510c60e5c0558469092e00dc4c8964f10361cc443182c522de09441cb802b25e6108c1b38a26815745bc1289343070e108a053c073018100b6093812b084500ae01580a7168a00ac0538ccd02da02ac01696f3018603e465d40a7815600ac38280d703823d14a8088191036214c41d80a70b420bb48c440a78156035c0e0802b02d201bc05340d781561c1401583d91e8a2d2400a88c3118e2cfcb2780f50b42206c411964d0e6217542eb862f0c6618dc087875f1696137c1f48ae5029639dc050806b03ae03b400740c382da2d146d88ca6814f03746638ccd0e0a05a4a3884cd1cee20549768779176a201c5f48195014e32ac8a583cd25324d6466a9319190902e606b857c815700ac2a38539049a07142ce80ef09a500d62ed879124922192016c02b2be200b412685390002151c2ce848309a500b6015893b2be216a42bc802d02d2327c0398e36805b00ac016816d1322326c2038b44805b00ac2c183d9127657c42d485790a3e561c40c86d510a625dc4cb80351c6d00ae016802b006a0afc0378b3a806b01cc242402d802200ac01a802d0b4602242e7810a805b00ac01a8011005a0afc02c8088805b00b41b280110156062c2d88e2a815700ac08840598b9e0a6a01ac029005600041b2802c805700440158fa5006a016408d8cd480b332fc2e7833921e2399c01b83b31b5d00d612684bf0a8e0ffc0148633023100ae01580350022016412685630a4e0ffc269849500de02ec17b82f9097e09348cd872b100e1234361853680b300d40088059015605945a540ab802200d402c85cf1e4620fc05582c90db2053a055c011006a0164055906b168502ae008803500b2173c7918837108e)))) (q (q (ReplayFast.packedGroup 6 0xf448287c702ba007c27d80ae80a3027c0874047808e0204023829301a9011e034861d0026013c023800900d2004c02782631e6e064c3b387a906720cfc8f282630026002409189dd02220bec19486a10251013e004801b08ae39ec14189dc808f01a4009800906724794023833d13ae278c239404782b2131201ec05f0013011c031893b01760ef419f91d90012004c22d8867095605ac01e804f27aa3cdc7998e5b00ce189c35687a6809f01dc82f403d927600dc45280550012004c16a4009808e018c49d80bb006e0e5401e83bd07aa229417f91d906960144027805508b6219c255818b118205749c680090dd6119405e806d04c6050c3e3853b035e34544c1406d9232006a033cdc52171011e49d8207058a018c45291d9009e019c8f2804701ae08d40198087181e04840d24047858a2294027803723b2011c103806723ca07e47eb8603007a097468a4067858a00ac19c83f905d20b9c16786eb0d622cb2023c2c5002624ec01b8069004f00d406a400f801e154c007819d00660ce4023800f01f214542868589023e019c16289b301ae009c2b7806d0986006405b92d506c101b6052833501f20534132872b06c1019e02385150b12003c286811f006601bc07c81450e8e1cc41b04047808e003c01980f9033a0d84397872b0e621e4c8df881b00ce19b403684690a3e15a411385190d9e00ac26488652bfa1b1c0f385c529ae055c213406d8066003c02380f9033a0d8439787930e5646fc03387dd014a01bc28a833d26860b141ba853d259600ac2af83810162029c0004067833a035c09d84d6808f154c007c03301f21c0403f84690a3e206c398800f002a0294287400f80e203cc1ca80f90e0201fc234851f10361cc440a91bf1032214c3fd803305da0d840b98171008e097c32d871f2bca276ca1b84772a0a034c306855b00da019c593859b24ca0dec1aa87d10bba4eec0074047919e01c401980f90e0201fc234851f10361cc41b081970f1600ac40a87dd10321fcc28a80a102b24de401484010036011c07b8073088902861ba83ab259600041c082dc80ff01c401980f900fe0bb424788cf297a1e2c81d881b00561cc41b0819705de006c05082dd0146097c9a1962706ea0eac00040a3a97a206442987fb0e8a123c3808175023e276ca1b95692a0a000428280630b2a05ec1ba81df022a0f1a050c8cf032e52f440a87dd237e2064429848f05da1c0493292cb06ea4d0c12f865b164e276a03fc0710a2a163c00a8033014a537c40d87310a1d01ce26f802880e303e401985db0b42561c405848f154101ae17781031221019611a803280b30bbc00d404989b60bb42a84033809200cc19c8525161601bc02c8c0d002230542e78065003a2fc2032c0ad1c55016619c803300b2305438780490a4a1c14585806f1cee2e1c8ce83e9181213343bc819910c24b6a02cc04900661494585806f09ca44e2024c23900670164019838d10c20164024806f067204242d08033071a078c08380f900e2509c36a8073160a496c40c88530a2617342eb85d50da622cc45b806b00ca1bfcb26897707d204040a58b9d03ae0284a1240738e1e03e4377862b10c20a02038c4c9099a47843488b0480670164039804900de2bf408486ff0b420ce40088b0d0b9e17f441c885300662bfc7d291d1160611a432d86770c660642019c059021201240378339006624bc56e832d1609012619c805902121bfc2d08073002a0ad41768071071a004418285cf009217ec41c88532cb25a2411f404980220c1437f86d30bb20b847d2885f047e1324b2c819110a218cc024407181f252f424788192b0e214c3f8405980b201c400e811680e301fc37f85a100b20ce40388b0705da02ec05182ef003607540c840a3960e044c08d407190c201fc0388133116603e41ca80f507da168402c83392c9e593441181dd0852206440d86d50baa175c0cc80a305c6021c3fd883b003617f42b081591606113c310844c80e301fc37f85a10672005417688f3017601c418440f580fe168402c80f501f203ec247813320c20b8207dc0150e3a2bfa07acb0705ca36c45fb408785160bb416b82b880ff01640bc856b0a120714176807e80e30bbc00d82150321016619c80110232016400d82e300e218d404381790ad606f4661854f2d1203ce00e8000810f016400d80710c6a0044328853480e30044586801109760c14b798db1180e2fe47d2801d17e50166008833923ca0bbc02c84bb060a2f9458696f31b620b44603808717f1016619c91e505de01c407a80f30ad6016400a40f386724794177807101ea0b140088119032218cc244814701e6047207ac0110b4215ac25d850301ea13ba038c33923ca0bbc008811901f616840bc856b097613bc0c881bd091201c207dc33923ca0b140088119024a0644319812701f619f42b588570b9e2592093cb63067104960088119161a044c07d41198dfe1bdc25d40fb86724794177801101f60c1408c8be481f70ce48f282ed032218cc0a3867d01d6216c3b9821103ce03ec09b8013019103ee38a832d03a203ec255852a81f700441d08dd5261e465407d411d97060464187411b85ca2f8408cc1bd2a25045e57e8bf1056a00040998bec822307bc07f8e05011d043e04080688217394c73181fb1b4104260bc806f0ad5041e182806f1619) (ReplayFast.packedGroup 6 0x29cc0034009819252aa003c01b000e041400b800d18c2007400082350066176c17782c503ce44c403c858b0012015c3b683fd237e499443282b6801b006c0038105002e0bbc0068f06804b36441018e40802f009400b8007003a127c0008dd500220222010c24f0042178a012c017006a026c04a8031039a009201ac1e700560b141ad801d001216bc351401798c20ce4003805d002e00c604d80950122001c00682f700d60df4155900108e9005e19c800700ba112c11589a300060b140f3802b0672001c02e83d90a7e1ecc3b7820f05ee07ac11583790036003411684690fda00c4a1f8051002e3bec7289305011500c600182c503ce00ac1ec853f0f661dbc10782f70556112c0038339001a08b4115846900fa10fc0058075283a0c6c47a8e51011500260018001041a03141074007800e00249338015826e039a004c3bd000f000c00d8007052a0a3c00483d11baa583415e8ed50742191421983fb1ba10026003801b01220024702807880130ce411580070036010c048828f00d6131c00580310022074c457400780360054177834d069608d4003829100760024251855d18c1002600180070036005414880091e6e002c1af835900f2584c6ea82bd1daa0bf401a81fd1baa508c1f28dd0806b000cb098039075228741b587bd0f0a020c253403180060f242d38dba802b000c00d80070522002419c821f00160bdc15080151b7a36a46c88da701a20bf42dd82192276092200ac29100760bdc00a809b012a00b40188c61000601f419c822b00d624e4067892d08ea3cac25c8c868063000c19c81cd004a584c2bd8b5507c20ab42d5402585ee0ce4115806b03d624ca00ac00307925aec63580551e55002e0018f1e80134f54003c009000e37f2004c0030012025c1e584148013000c00d8f1f0012001e001801b053a36f46dd8db71b2236fc6d3867308761aa42dd841d0c821664422884910961dd4447873d0f5636d4003821f06720cfc17784b70651001e2dd8033043608640038235001651940154009853a002410f8339007e0d3417783d1019a0e8400a8011022a283a00ac02500063b9c50381e9165d00260018f1f058a00cc11a802b006a00243b887b50062000c7b38f691ebe1aa450384c110ba005201ad36b02a2054c0714009858a00cc11a802b001200c60a983d1019a0e84012c5570ce62e02004c0031e3e083c00481e726d611e40a8400980063d9c1078f691ebe079c3548a0716aa13045ae8e550029000e0048025000600c40098ef880630024012800300c600f401a9078801300240128003002602ca004c01b00620094004805f1b4900c60128003011d0096018801b00060094023800918c1009601280310036000c020802f0af2161c8a9806700ba0a7450988ff046a074c46e837080830094018801b00060104048809b09460a7401d806d012a0244006800300120ce4035837d04560db423a81b1039a4002020c04b004a00c400d8469058a000c004835f00e201e401d802b081a009c06596bb229e2844792849d00aa22141048084804b04dc018801b000600740128041008f00bc0b1829c808300246ea8fbb07a21f1c21c81fd0082011a012c0310036000c027809109460a7401d802500db08d41a5834d05de1572012c1370062013c048801b00060a7401d84a3012a026c19c802500d60bdc1be822b084624e41b681eb125a11d449980e9039a01f40d3930f097a1a7cac980fd1a29013e018801b00060d7c03c804f005e01b2027c009026e00c479b801b009601c414a81930ed21f143b1877500760074162800300e61f1c98780752d7628447928055009e107a03ac02b081a009c4e780ca80e7012c001800900e60bec8a78a110e42082463140738012169c1e48e1280e3006c001806d82620a72035cdab067100c6131875d00065024018802f041221f2033c18d067100d6102803480c7002410382091bdd017e0218e7d01b10156280801109f901463248b4f0949013eac994a91d2900f60048dfd04f237ba01ac26d1ff500c600180091bfa0a0c1368d94800704dc0014027821a0d2200cc2e705d20392001c003003600f400985790b3e0064158805100d200d460e86668033000c00c801b030a00240ff82850125000e01e8013004e098c1478019003a000c11a87ec80070b1400187c7019206b2013c031007a004c14f802700a900c601e8013053e0fec004804f0d8e286c1028031129d013e01e8013053e036c00c824f00aa0e5402e823500260a7c1fd86c708d203ac13180dd009e13e4767404f8056002402780c7040a2a94813901b087a408202ac5790079013e6fe89351bdd012e004835c808f0024023403d807a012c19980188097002401e82ab18c100f60048bc0803300f400c804b00320ce401f803d0036002402780130c3e3a1400e8e8911de1f2a027c019067200fc01e801b00121e1c141804782160824202403d80320a44147833905de00fc004803d1212368a01ec263003a1f1c0014019803202040348013009d006602383390396006401e829f001201548a18cd880ab002473e8122807b0024315861d0126257c0ad80fe8033011c19c946f0dba479403a80090396094c00c801f067a34544eb80350af1007e19c946f0dba072c8f283fb093202fc0ae806a8033006404d826300d2025400986110cbe)) (q (ReplayFast.packedGroup 5 0x340098009026e002c01580ab10c60764173858d05d2017c90e4017802a00340098009026e161c05c802b142602cc12284930016218c02f80188017002c0214015801a004c008c00900d1000e0048137002a00f40018042801700f4001805a801300340c58163001a002c296802f026e006ca90801700420ecc13d805700121264b65919500cd002600680210766006c005802f2a42005c13d8057027e04dc16280090452126405a806f002203c414440218036002c006802f2a42005c09b819b11fa09ec09f8229009e01bc070401b801a04dc005802f011a016401c91cf0b3e14b400d816b1212018a00dc00d026e002c017808d00b20d641308a1100cd002e1de801b0122002a00dca73001a167c04e800b005e0b1409b8595008e008c17b94d70042006c01988ca803700ac8fe8055016a00a400d89e88047003401582c50b2a079c05c840d004e58bc01a400b801a0094017809d00160ecc0618a7305ee0234025802d00460184211400b94e600340178025026e066c015807b058a165406182f7004200a41ee95f90f661dbc01f800b113201bc144831904ed0096539802b001a0b142ca809d004a11a40198aef0a7e1ecc3b78037007d00960068137005e00ac16285950336103417b804d005257e400dc7b30ede00fc00583b100de0522006c241001a369400d80652ab60dda007c00f0091006e00d80ab000e009200dc2410036001c015809d002a277418a8def007a01041908323007615642dd82190eea20b42e885a1036a01bc579401b8062006a00bc263002d0086010801a803f006c10f801e801f087c007400584c6001202ec21f01dd00ce02e80328007000c10b4023804600ca033c0031ed5018e001816080bf5bbc00d405784c63dca02ac0031b85014610f8dd8809f098c7ba404daa36006a025c2510035011e147801a8087000c785404180063c5201fc003042500f60018f168077000c77640358006083a018c241005600d40608030806b001c01a804d07b211a40158def0a7e00de9828353060207cc2a8403183b2218c17382e90062276201ac003000e098c6d289d7006a05ac0608e7d013637bc78a8f171cf601a42ac873f227e3c2a01ac9dd005600940ec886305ce0ba4018c3171eb250fc59b402580063c3200ac2db0055001e0068ee5000d003600380370029001e0038263010200c400680350ca2055c012400d800e098c040800d002e09ca004c003001100d61318081006900c60188c60806b000cb068099027e0e8410182871c810096001960d0ace3b5413780248063001c1318081001a005ca90823511020d7c8d84017807e08ac11680de801b) (q (ReplayFast.packedGroup 2 0x556c2454001800215e402280c5008100160018579000d000e006818b001a004c00880030012001400640038012000c8f28065001a002c00885950166036c00a8469001e007caaa401580060194005800d026e0144b00400b801204dc005400f801e02a407688f705160172001c241002e000c00a4017802e) (ReplayFast.packedGroup 0 0x1893b000a15e400e8da50002265c02991e500ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31635 : (runProg 6 (evenMask 217) (s31635,get4 s31635 0) p31635).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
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
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [41] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 55] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4175 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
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
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 24] [46] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6187 := (m.poolC false [17, 27] [46] 0 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6243 := (m.poolC false [18, 24] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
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
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h20 h38 h40 h70 h76 h82 h84 h86 h88 h94 h104 h106 h124
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u85 := (R u88 (R u86 (R u70 Z1105 70) 86) 88)
  have u118 := (R u88 (R u86 (R u70 Z1118 70) 86) 88)
  have u24 := (R u88 Z1182 88)
  have u102 := (R u38 Z1924 38)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s31635 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3725,(R Z7583 u94 94),(R u1 Z3 1)⟩,⟨(R u20 Z979 20),(R Z4661 u106 106),(R u20 Z979 20),(R u20 Z979 20)⟩,⟨Z2083,(R (R Z5492 u106 106) u124 124),Z2083,Z2083⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z6835 u94 94),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3990,(R Z7722 u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1304,Z4809,Z1304,Z1304⟩,⟨Z2254,(R Z5656 u106 106),Z2254,Z2254⟩,⟨Z3097,Z7114,Z3097,Z3097⟩⟩,⟨⟨Z483,Z4160,Z7833,Z483⟩,⟨Z1455,(R (R Z4959 u76 76) u106 106),Z1455,Z1455⟩,⟨(R (R Z2399 u102 102) u106 106),Z5834,(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨(R u63 Z3270 63),(R Z7223 u82 82),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u70 Z706 70),Z4458,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1796,(R (R Z5056 u76 76) u124 124),Z1796,Z1796⟩,⟨(R u113 Z2621 113),(R (R Z6636 u40 40) u104 104),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3540,(R Z7306 u85 85),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3764,(R Z7639 u94 94),(R u65 Z27 65)⟩,⟨Z1142,Z4692,Z1142,Z1142⟩,⟨Z2139,Z5529,Z2139,Z2139⟩,⟨(R u113 Z2953 113),Z6859,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z302 15),Z4036,Z7754,(R u15 Z302 15)⟩,⟨Z1341,Z4845,Z1341,Z1341⟩,⟨Z2295,Z5716,Z2295,Z2295⟩,⟨Z3177,(R Z7135 u118 118),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z524 15),Z4314,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1512,(R Z4978 u76 76),Z1512,Z1512⟩,⟨Z2492,(R Z5858 u124 124),Z2492,Z2492⟩,⟨Z3324,(R (R Z7243 u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z743 79),Z4500,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1828,(R Z5131 u106 106),Z1828,Z1828⟩,⟨(R u20 Z2665 20),Z6745,(R u20 Z2665 20),(R u20 Z2665 20)⟩,⟨Z3595,Z7342,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3832,(R (R (R Z7671 u40 40) u104 104) u118 118),(R u65 Z65 65)⟩,⟨(R u88 Z1228 88),(R Z4724 u124 124),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2155,Z5563,Z2155,Z2155⟩,⟨Z2988,(R Z7037 u82 82),Z2988,Z2988⟩⟩,⟨⟨(R (R (R Z376 u6 6) u24 24) u40 40),(R Z4076 u76 76),(R (R Z7779 u40 40) u104 104),(R (R (R Z376 u6 6) u24 24) u40 40)⟩,⟨Z1392,Z4880,Z1392,Z1392⟩,⟨Z2343,Z5742,Z2343,Z2343⟩,⟨(R (R Z3225 u94 94) u118 118),Z7160,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨Z588,Z4358,Z588,Z588⟩,⟨(R Z1627 u24 24),(R Z5006 u76 76),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2530 113),(R (R Z6143 u40 40) u104 104),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3432,(R Z7268 u82 82),Z3432,Z3432⟩⟩,⟨⟨(R u15 Z765 15),Z4536,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1865 u104 104),(R Z5174 u106 106),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u49 Z2719 49),(R Z6764 u85 85),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3635,(R (R Z7370 u40 40) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z139,Z3873,(R (R Z7695 u94 94) u118 118),Z139⟩,⟨Z1287,(R Z4748 u76 76),Z1287,Z1287⟩,⟨Z2237,(R Z5582 u124 124),Z2237,Z2237⟩,⟨(R u63 Z3036 63),Z7064,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4114 u76 76) u124 124),(R Z7817 u118 118),(R u65 Z447 65)⟩,⟨(R u20 Z1408 20),(R Z4908 u76 76),(R u20 Z1408 20),(R u20 Z1408 20)⟩,⟨Z2360,Z5775,Z2360,Z2360⟩,⟨(R u127 Z3252 127),(R Z7182 u82 82),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4412,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5037 u76 76) u106 106),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2546 49),Z6438,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3467,(R Z7286 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R u20 Z878 20),(R Z4584 u124 124),(R u20 Z878 20),(R u20 Z878 20)⟩,⟨(R u38 Z1930 38),Z5439,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2834 127),(R Z6790 u85 85),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3684,(R (R (R Z7416 u40 40) u85 85) u104 104),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3735,(R Z7595 u118 118),(R u1 Z9 1)⟩,⟨(R u20 Z986 20),(R (R Z4668 u106 106) u124 124),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨Z2105,(R Z5501 u124 124),Z2105,Z2105⟩,⟨(R (R Z2906 u104 104) u118 118),Z6839,(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z4000,(R Z7729 u94 94),(R u70 (R u65 Z225 65) 70)⟩,⟨Z1308,Z4813,Z1308,Z1308⟩,⟨Z2258,(R Z5665 u106 106),Z2258,Z2258⟩,⟨(R u63 Z3128 63),(R (R (R Z7121 u40 40) u94 94) u104 104),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z502,Z4168,(R Z7838 u118 118),Z502⟩,⟨Z1471,(R Z4963 u76 76),Z1471,Z1471⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5841 u106 106) u124 124),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7227 u82 82) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u70 Z715 70),Z4466,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨Z1808,Z5103,Z1808,Z1808⟩,⟨(R u113 Z2632 113),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3559,Z7324,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3773,(R (R Z7645 u40 40) u104 104),(R u65 Z31 65)⟩,⟨(R Z1154 u24 24),Z4700,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2143,Z5534,Z2143,Z2143⟩,⟨Z2961,(R (R Z6866 u40 40) u104 104),Z2961,Z2961⟩⟩,⟨⟨(R u15 Z314 15),(R Z4042 u124 124),Z7758,(R u15 Z314 15)⟩,⟨Z1366,Z4851,Z1366,Z1366⟩,⟨Z2318,Z5729,Z2318,Z2318⟩,⟨Z3195,Z7146,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z551 79),Z4322,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1522 u22 22),(R Z4987 u76 76),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2503,(R Z5869 u124 124),Z2503,Z2503⟩,⟨Z3345,(R (R Z7247 u82 82) u94 94),Z3345,Z3345⟩⟩,⟨⟨(R u79 Z749 79),(R Z4508 u124 124),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1838,Z5138,Z1838,Z1838⟩,⟨Z2685,(R Z6751 u82 82),Z2685,Z2685⟩,⟨Z3602,(R Z7348 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3848,Z7677,(R u1 Z92 1)⟩,⟨Z1256,(R Z4732 u124 124),Z1256,Z1256⟩,⟨Z2189,(R Z5567 u106 106),Z2189,Z2189⟩,⟨Z2998,(R Z7043 u82 82),Z2998,Z2998⟩⟩,⟨⟨(R u88 (R u70 Z382 70) 88),(R Z4080 u76 76),(R (R Z7797 u40 40) u104 104),(R u88 (R u70 Z382 70) 88)⟩,⟨(R u20 Z1396 20),(R (R Z4887 u106 106) u124 124),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2348,Z5746,Z2348,Z2348⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z7165 u118 118),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z618,Z4366,Z618,Z618⟩,⟨(R Z1631 u24 24),(R (R Z5010 u76 76) u124 124),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2534 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3437,(R (R (R Z7273 u40 40) u82 82) u104 104),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z786 79),Z4542,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1869 u104 104),(R Z5181 u124 124),(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R u38 Z2761 38),Z6769,(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3642,(R (R Z7378 u40 40) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z152,Z3879,(R (R (R Z7705 u40 40) u94 94) u104 104),Z152⟩,⟨Z1291,Z4756,Z1291,Z1291⟩,⟨Z2242,(R Z5586 u124 124),Z2242,Z2242⟩,⟨(R u127 Z3061 127),(R (R (R Z7075 u40 40) u85 85) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z455,Z4130,(R (R (R Z7821 u40 40) u104 104) u118 118),Z455⟩,⟨(R u20 Z1412 20),(R Z4913 u76 76),(R u20 Z1412 20),(R u20 Z1412 20)⟩,⟨Z2364,Z5783,Z2364,Z2364⟩,⟨(R u127 Z3256 127),(R (R Z7186 u82 82) u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z669,Z4420,Z669,Z669⟩,⟨(R u38 Z1730 38),(R (R Z5041 u76 76) u106 106),(R u38 Z1730 38),(R u38 Z1730 38)⟩,⟨(R u49 Z2550 49),Z6471,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3495,(R Z7291 u82 82),Z3495,Z3495⟩⟩,⟨⟨(R u20 Z922 20),Z4632,(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R (R u38 (R Z1946 u6 6) 38) u40 40),(R Z5462 u124 124),(R (R u38 (R Z1946 u6 6) 38) u40 40),(R (R u38 (R Z1946 u6 6) 38) u40 40)⟩,⟨(R u127 Z2846 127),Z6815,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3699,(R (R (R Z7446 u40 40) u85 85) u104 104),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3741,(R (R Z7615 u40 40) u104 104),(R u65 Z19 65)⟩,⟨(R (R u20 Z995 20) u24 24),Z4676,(R (R u20 Z995 20) u24 24),(R (R u20 Z995 20) u24 24)⟩,⟨Z2122,(R Z5506 u124 124),Z2122,Z2122⟩,⟨(R u49 Z2927 49),Z6843,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u70 Z275 70),Z4008,(R (R Z7741 u40 40) u104 104),(R u70 Z275 70)⟩,⟨Z1318,Z4822,Z1318,Z1318⟩,⟨Z2262,(R Z5692 u106 106),Z2262,Z2262⟩,⟨(R u127 Z3153 127),(R Z7125 u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),Z4175,Z7845,(R (R Z509 u76 76) u106 106)⟩,⟨(R Z1496 u94 94),(R Z4968 u76 76),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5846 u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),(R Z7233 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4476,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1815,(R Z5108 u106 106),Z1815,Z1815⟩,⟨(R u113 Z2636 113),(R Z6731 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3574,(R Z7330 u118 118),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3814,Z7649,(R u1 Z37 1)⟩,⟨Z1174,Z4708,Z1174,Z1174⟩,⟨Z2147,Z5539,Z2147,Z2147⟩,⟨Z2976,Z6870,Z2976,Z2976⟩⟩,⟨⟨(R u79 Z340 79),(R Z4050 u76 76),Z7762,(R u79 Z340 79)⟩,⟨Z1375,Z4856,Z1375,Z1375⟩,⟨Z2328,(R Z5733 u106 106),Z2328,Z2328⟩,⟨Z3199,(R (R Z7152 u40 40) u104 104),Z3199,Z3199⟩⟩,⟨⟨(R Z562 u76 76),Z4340,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z4991 u76 76),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2511 49),Z5978,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3395,(R Z7252 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z757 79),Z4522,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1848,Z5144,Z1848,Z1848⟩,⟨(R (R Z2697 u84 84) u124 124),(R Z6756 u82 82),(R (R Z2697 u84 84) u124 124),(R (R Z2697 u84 84) u124 124)⟩,⟨Z3615,(R Z7352 u94 94),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3859,(R Z7683 u118 118),(R u65 Z116 65)⟩,⟨Z1264,(R Z4738 u76 76),Z1264,Z1264⟩,⟨Z2215,(R Z5571 u106 106),Z2215,Z2215⟩,⟨(R (R Z3014 u106 106) u124 124),(R Z7049 u82 82),(R (R Z3014 u106 106) u124 124),(R (R Z3014 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4098 u76 76),(R (R (R Z7801 u40 40) u104 104) u118 118),(R u1 Z414 1)⟩,⟨Z1400,Z4894,Z1400,Z1400⟩,⟨Z2352,(R Z5750 u124 124),Z2352,Z2352⟩,⟨(R u63 Z3237 63),Z7169,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z630 15),Z4384,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1659,(R Z5017 u76 76),Z1659,Z1659⟩,⟨(R u113 Z2538 113),(R Z6222 u82 82),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3455,(R (R (R Z7277 u40 40) u82 82) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u79 Z794 79),(R Z4548 u124 124),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1886,(R Z5190 u124 124),Z1886,Z1886⟩,⟨(R Z2775 u22 22),Z6775,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3651,(R (R Z7382 u40 40) u104 104),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z159,Z3883,(R Z7711 u94 94),Z159⟩,⟨Z1295,(R Z4766 u124 124),Z1295,Z1295⟩,⟨Z2246,(R Z5615 u124 124),Z2246,Z2246⟩,⟨Z3080,Z7102,Z3080,Z3080⟩⟩,⟨⟨Z471,Z4140,(R (R (R Z7825 u40 40) u104 104) u118 118),Z471⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z4918 u76 76),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u38 Z2368 38),Z5787,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R u127 Z3261 127),(R (R (R (R Z7195 u40 40) u82 82) u85 85) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z692 u6 6),Z4428,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨(R Z1762 u106 106),(R Z5046 u76 76),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2575 113),(R (R Z6543 u40 40) u104 104),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3512,(R (R Z7296 u85 85) u94 94),Z3512,Z3512⟩⟩,⟨⟨(R Z965 u84 84),Z4646,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R Z2002 u40 40),(R Z5471 u124 124),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2852 127),Z6824,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3708,(R (R (R Z7471 u40 40) u85 85) u104 104),Z3708,Z3708⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3760,Z7626,(R u65 Z23 65)⟩,⟨(R Z1045 u22 22),Z4684,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R Z2133 u106 106),(R Z5519 u124 124),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2943 113),Z6851,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),Z4028,(R (R Z7750 u40 40) u104 104),(R u86 (R u70 Z287 70) 86)⟩,⟨(R (R Z1336 u82 82) u94 94),Z4835,(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R Z5707 u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3164 127),Z7131,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4182 u124 124),(R Z7851 u118 118),(R u15 Z513 15)⟩,⟨Z1504,(R Z4973 u76 76),Z1504,Z1504⟩,⟨(R Z2476 u40 40),(R (R Z5850 u106 106) u124 124),(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨Z3317,(R Z7237 u82 82),Z3317,Z3317⟩⟩,⟨⟨(R u15 Z735 15),Z4490,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1821,(R Z5113 u124 124),Z1821,Z1821⟩,⟨(R u20 Z2654 20),(R (R Z6741 u40 40) u104 104),(R u20 Z2654 20),(R u20 Z2654 20)⟩,⟨Z3579,(R (R Z7336 u40 40) u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R (R Z7667 u40 40) u104 104),(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1212 86) 88),(R Z4716 u124 124),(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨Z2151,Z5547,Z2151,Z2151⟩,⟨Z2981,(R Z6876 u118 118),Z2981,Z2981⟩⟩,⟨⟨(R u79 Z346 79),(R Z4066 u76 76),(R Z7766 u118 118),(R u79 Z346 79)⟩,⟨Z1382,(R Z4861 u106 106),Z1382,Z1382⟩,⟨Z2338,(R Z5737 u106 106),Z2338,Z2338⟩,⟨Z3203,(R (R (R Z7156 u40 40) u104 104) u118 118),Z3203,Z3203⟩⟩,⟨⟨Z581,Z4350,Z581,Z581⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5001 u76 76),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2526 113),Z6007,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3413,(R Z7256 u82 82),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z761 15),(R Z4528 u106 106),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1858,(R Z5150 u106 106),Z1858,Z1858⟩,⟨(R u49 Z2706 49),(R Z6760 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,Z7357,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R Z7689 u94 94),(R u65 Z127 65)⟩,⟨Z1282,(R (R Z4744 u76 76) u106 106),Z1282,Z1282⟩,⟨Z2223,Z5577,Z2223,Z2223⟩,⟨Z3018,(R Z7057 u94 94),Z3018,Z3018⟩⟩,⟨⟨(R u65 Z437 65),(R Z4106 u76 76),Z7807,(R u65 Z437 65)⟩,⟨Z1404,Z4902,Z1404,Z1404⟩,⟨(R u38 Z2356 38),(R Z5770 u106 106),(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3247 63),(R (R Z7177 u82 82) u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4404,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5029 u76 76) u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),(R (R Z6267 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3462,(R (R Z7281 u82 82) u118 118),Z3462,Z3462⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4568,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),(R Z5424 u106 106),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u63 Z2814 63),(R Z6780 u85 85),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3675,Z7392,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3934,(R (R (R Z7715 u40 40) u94 94) u104 104),(R Z189 u76 76)⟩,⟨Z1299,Z4803,Z1299,Z1299⟩,⟨Z2250,(R Z5648 u124 124),Z2250,Z2250⟩,⟨Z3093,Z7108,Z3093,Z3093⟩⟩,⟨⟨Z478,Z4148,(R (R Z7829 u40 40) u104 104),Z478⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z4953 u76 76),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2390,(R Z5820 u106 106),Z2390,Z2390⟩,⟨(R u63 Z3266 63),(R Z7215 u82 82),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z696 u6 6),Z4450,(R Z696 u6 6),(R Z696 u6 6)⟩,⟨Z1787,(R Z5051 u76 76),Z1787,Z1787⟩,⟨(R u49 Z2597 49),(R (R Z6603 u40 40) u104 104),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3522,(R Z7301 u85 85),Z3522,Z3522⟩⟩,⟨⟨(R u20 Z972 20),(R Z4654 u106 106),(R u20 Z972 20),(R u20 Z972 20)⟩,⟨(R Z2025 u104 104),Z5487,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z2880 u40 40),(R Z6829 u94 94),(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3718,(R (R Z7571 u40 40) u104 104),Z3718,Z3718⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3726,(R Z7585 u94 94),(R u1 Z4 1)⟩,⟨(R u20 Z980 20),(R Z4663 u106 106),(R u20 Z980 20),(R u20 Z980 20)⟩,⟨Z2084,(R Z5493 u106 106),Z2084,Z2084⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z6836 u94 94),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z194,Z3994,(R Z7724 u94 94),Z194⟩,⟨Z1305,Z4810,Z1305,Z1305⟩,⟨Z2255,Z5660,Z2255,Z2255⟩,⟨Z3124,Z7117,Z3124,Z3124⟩⟩,⟨⟨Z484,(R Z4162 u106 106),(R Z7835 u118 118),Z484⟩,⟨Z1456,(R Z4960 u76 76),Z1456,Z1456⟩,⟨(R (R Z2400 u102 102) u106 106),(R Z5835 u124 124),(R (R Z2400 u102 102) u106 106),(R (R Z2400 u102 102) u106 106)⟩,⟨(R u63 Z3271 63),(R Z7224 u82 82),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u70 Z708 70),Z4460,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1797,Z5089,Z1797,Z1797⟩,⟨(R u113 Z2622 113),(R (R Z6639 u40 40) u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3542,Z7320,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3765,(R Z7640 u94 94),(R u65 Z28 65)⟩,⟨(R Z1150 u24 24),Z4694,(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2140,(R Z5530 u124 124),Z2140,Z2140⟩,⟨(R u113 Z2955 113),(R (R Z6863 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z305 15),Z4037,Z7755,(R u15 Z305 15)⟩,⟨Z1362,(R Z4847 u124 124),Z1362,Z1362⟩,⟨Z2300,(R Z5725 u106 106),Z2300,Z2300⟩,⟨Z3184,Z7136,Z3184,Z3184⟩⟩,⟨⟨(R u15 Z529 15),Z4316,(R u15 Z529 15),(R u15 Z529 15)⟩,⟨Z1513,(R Z4980 u76 76),Z1513,Z1513⟩,⟨Z2493,(R Z5860 u124 124),Z2493,Z2493⟩,⟨Z3325,(R (R Z7244 u82 82) u94 94),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z744 79),Z4502,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1832,Z5135,Z1832,Z1832⟩,⟨(R u20 Z2666 20),Z6747,(R u20 Z2666 20),(R u20 Z2666 20)⟩,⟨Z3596,(R Z7343 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3841,(R (R Z7672 u40 40) u104 104),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4726,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2156,(R Z5564 u124 124),Z2156,Z2156⟩,⟨Z2989,(R Z7040 u82 82),Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z377 u6 6) u24 24) u40 40),(R Z4077 u76 76),(R (R (R Z7780 u40 40) u104 104) u118 118),(R (R (R Z377 u6 6) u24 24) u40 40)⟩,⟨Z1393,(R Z4883 u106 106),Z1393,Z1393⟩,⟨Z2344,Z5743,Z2344,Z2344⟩,⟨(R Z3226 u94 94),(R Z7161 u118 118),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z589,Z4360,Z589,Z589⟩,⟨(R Z1628 u24 24),(R Z5007 u76 76),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2531 113),(R Z6182 u82 82),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3433,(R Z7269 u82 82),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z766 15),Z4538,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1866 u104 104),(R Z5175 u106 106),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R u113 Z2738 113),Z6766,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3637,Z7371,Z3637,Z3637⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R Z7696 u94 94),Z141⟩,⟨Z1288,(R (R Z4749 u76 76) u124 124),Z1288,Z1288⟩,⟨Z2238,Z5583,Z2238,Z2238⟩,⟨(R u63 Z3037 63),Z7065,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4116 u76 76) u124 124),(R (R Z7818 u40 40) u104 104),(R u65 Z449 65)⟩,⟨(R u20 Z1409 20),(R Z4909 u76 76),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨Z2361,Z5776,Z2361,Z2361⟩,⟨(R u127 Z3253 127),(R Z7183 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4414 u124 124),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1712,(R (R Z5038 u76 76) u106 106),Z1712,Z1712⟩,⟨(R u49 Z2547 49),(R Z6450 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3488,(R Z7287 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R u20 Z879 20),Z4588,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u38 Z1932 38),Z5440,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u127 Z2837 127),(R (R Z6811 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3686,(R Z7426 u85 85),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3737,(R (R Z7598 u40 40) u104 104),(R u1 Z12 1)⟩,⟨(R u20 Z990 20),(R Z4670 u106 106),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z2107,Z5503,Z2107,Z2107⟩,⟨Z2912,Z6840,Z2912,Z2912⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z4002,(R (R Z7734 u40 40) u104 104),(R u70 (R u65 Z227 65) 70)⟩,⟨Z1310,Z4815,Z1310,Z1310⟩,⟨Z2259,Z5669,Z2259,Z2259⟩,⟨(R u63 Z3140 63),(R Z7122 u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z506 u76 76),Z4170,Z7839,(R Z506 u76 76)⟩,⟨Z1492,(R (R Z4964 u76 76) u124 124),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5842 u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7228 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4468,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1809,Z5104,Z1809,Z1809⟩,⟨(R u113 Z2633 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3561,(R (R Z7325 u40 40) u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3774,Z7646,(R u65 Z32 65)⟩,⟨(R u88 Z1161 88),(R Z4702 u124 124),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2144,(R Z5535 u106 106),Z2144,Z2144⟩,⟨Z2965,(R (R (R Z6867 u40 40) u104 104) u118 118),Z2965,Z2965⟩⟩,⟨⟨(R u15 Z320 15),(R Z4044 u124 124),Z7759,(R u15 Z320 15)⟩,⟨Z1369,(R Z4852 u106 106),Z1369,Z1369⟩,⟨Z2319,(R Z5730 u124 124),Z2319,Z2319⟩,⟨Z3196,Z7147,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z555 79),Z4324,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1525 u22 22),(R Z4988 u76 76),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2504 u104 104),Z5870,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3392,(R Z7249 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u79 Z750 79),Z4510,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1843 u40 40),Z5140,(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨(R Z2694 u124 124),(R Z6752 u82 82),(R Z2694 u124 124),(R Z2694 u124 124)⟩,⟨Z3604,(R Z7349 u94 94),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3849,Z7679,(R u1 Z104 1)⟩,⟨Z1259,(R Z4733 u76 76),Z1259,Z1259⟩,⟨Z2191,(R Z5568 u106 106),Z2191,Z2191⟩,⟨Z3009,(R (R (R Z7046 u40 40) u82 82) u104 104),Z3009,Z3009⟩⟩,⟨⟨(R u88 (R u70 Z391 70) 88),(R Z4084 u76 76),(R (R Z7798 u40 40) u104 104),(R u88 (R u70 Z391 70) 88)⟩,⟨Z1397,(R Z4888 u106 106),Z1397,Z1397⟩,⟨Z2349,Z5747,Z2349,Z2349⟩,⟨(R u63 Z3232 63),Z7166,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u15 Z620 15),Z4368,(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u88 Z1649 88),(R Z5011 u76 76),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2535 113),(R Z6194 u82 82),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3439,(R (R (R Z7274 u40 40) u82 82) u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u79 Z787 79),Z4543,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1870 u104 104),Z5183,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨Z2764,Z6771,Z2764,Z2764⟩,⟨Z3644,(R (R Z7379 u40 40) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3880,(R Z7706 u94 94),(R u20 Z153 20)⟩,⟨Z1292,Z4757,Z1292,Z1292⟩,⟨Z2243,(R Z5601 u106 106),Z2243,Z2243⟩,⟨(R u127 Z3062 127),Z7095,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z459,Z4132,(R (R Z7822 u40 40) u104 104),Z459⟩,⟨Z1413,(R (R Z4914 u76 76) u106 106),Z1413,Z1413⟩,⟨(R u38 Z2365 38),(R Z5784 u124 124),(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R u127 Z3257 127),(R Z7187 u82 82),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z671,Z4422,Z671,Z671⟩,⟨Z1736,(R Z5043 u76 76),Z1736,Z1736⟩,⟨(R u49 Z2551 49),Z6483,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3496,(R (R Z7292 u82 82) u118 118),Z3496,Z3496⟩⟩,⟨⟨Z960,Z4636,Z960,Z960⟩,⟨(R (R u38 (R Z1950 u6 6) 38) u40 40),(R Z5466 u106 106),(R (R u38 (R Z1950 u6 6) 38) u40 40),(R (R u38 (R Z1950 u6 6) 38) u40 40)⟩,⟨(R u127 Z2847 127),(R Z6818 u94 94),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3703,(R (R Z7451 u85 85) u118 118),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R (R (R Z7616 u40 40) u104 104) u118 118),(R u65 Z20 65)⟩,⟨(R (R u20 Z996 20) u24 24),Z4678,(R (R u20 Z996 20) u24 24),(R (R u20 Z996 20) u24 24)⟩,⟨Z2125,Z5507,Z2125,Z2125⟩,⟨(R u49 Z2932 49),Z6845,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u86 (R u70 Z276 70) 86),Z4012,Z7743,(R u86 (R u70 Z276 70) 86)⟩,⟨Z1324,Z4823,Z1324,Z1324⟩,⟨Z2263,(R Z5700 u124 124),Z2263,Z2263⟩,⟨(R u127 Z3154 127),(R Z7127 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z510 u106 106),Z4176,(R Z7846 u118 118),(R Z510 u106 106)⟩,⟨(R (R Z1497 u85 85) u94 94),(R Z4969 u76 76),(R (R Z1497 u85 85) u94 94),(R (R Z1497 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5847 u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),(R Z7234 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4484,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1817,Z5109,Z1817,Z1817⟩,⟨Z2645,Z6732,Z2645,Z2645⟩,⟨Z3575,Z7331,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3823,Z7651,(R u1 Z38 1)⟩,⟨(R Z1181 u85 85),Z4710,(R Z1181 u85 85),(R Z1181 u85 85)⟩,⟨Z2148,(R Z5540 u124 124),Z2148,Z2148⟩,⟨Z2977,Z6873,Z2977,Z2977⟩⟩,⟨⟨(R u79 Z341 79),(R Z4061 u76 76),Z7763,(R u79 Z341 79)⟩,⟨Z1376,(R Z4857 u124 124),Z1376,Z1376⟩,⟨Z2329,(R Z5734 u106 106),Z2329,Z2329⟩,⟨Z3200,(R (R Z7153 u40 40) u104 104),Z3200,Z3200⟩⟩,⟨⟨Z569,(R Z4342 u106 106),Z569,Z569⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z4995 u76 76) u106 106),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2518 49),Z5979,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3397,(R Z7253 u82 82),Z3397,Z3397⟩⟩,⟨⟨Z758,Z4524,Z758,Z758⟩,⟨Z1852,Z5145,Z1852,Z1852⟩,⟨(R (R Z2698 u84 84) u124 124),(R (R (R Z6757 u40 40) u82 82) u104 104),(R (R Z2698 u84 84) u124 124),(R (R Z2698 u84 84) u124 124)⟩,⟨Z3616,Z7354,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3860,Z7684,(R u65 Z117 65)⟩,⟨Z1265,(R Z4739 u76 76),Z1265,Z1265⟩,⟨Z2217,Z5573,Z2217,Z2217⟩,⟨(R (R Z3015 u106 106) u124 124),(R Z7050 u82 82),(R (R Z3015 u106 106) u124 124),(R (R Z3015 u106 106) u124 124)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4100 u76 76),(R (R Z7802 u40 40) u104 104),(R u1 Z415 1)⟩,⟨Z1401,Z4898,Z1401,Z1401⟩,⟨(R u38 Z2353 38),Z5751,(R u38 Z2353 38),(R u38 Z2353 38)⟩,⟨(R u63 Z3238 63),(R (R Z7173 u82 82) u85 85),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u15 Z632 15),Z4392,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5018 u76 76),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2539 113),(R Z6223 u82 82),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3456,(R Z7278 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R Z810 u76 76),Z4550,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z1912,Z5191,Z1912,Z1912⟩,⟨Z2806,Z6776,Z2806,Z2806⟩,⟨Z3656,Z7387,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3884,(R (R (R Z7712 u40 40) u94 94) u104 104),(R u20 Z160 20)⟩,⟨Z1296,Z4767,Z1296,Z1296⟩,⟨Z2247,Z5616,Z2247,Z2247⟩,⟨Z3085,Z7104,Z3085,Z3085⟩⟩,⟨⟨Z472,Z4142,(R (R Z7826 u40 40) u104 104),Z472⟩,⟨(R (R Z1443 u76 76) u124 124),(R (R Z4919 u76 76) u124 124),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨Z2377,(R Z5788 u124 124),Z2377,Z2377⟩,⟨(R u127 Z3263 127),(R (R Z7198 u82 82) u85 85),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z693 u6 6),Z4432,(R Z693 u6 6),(R Z693 u6 6)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5047 u76 76),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6558,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3515,(R Z7297 u85 85),Z3515,Z3515⟩⟩,⟨⟨(R Z966 u84 84),Z4648,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z2015,Z5472,Z2015,Z2015⟩,⟨Z2855,Z6825,Z2855,Z2855⟩,⟨Z3710,(R (R (R (R Z7472 u40 40) u85 85) u104 104) u118 118),Z3710,Z3710⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3761,(R Z7633 u94 94),(R u65 Z24 65)⟩,⟨(R Z1046 u22 22),(R Z4686 u124 124),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R Z2134 u106 106),Z5521,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2946 113),Z6853,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),Z4030,(R (R Z7751 u40 40) u104 104),(R u86 (R u70 Z290 70) 86)⟩,⟨(R Z1338 u82 82),(R Z4836 u124 124),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),Z5713,(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨(R u127 Z3165 127),Z7132,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4184 u124 124),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1506,(R Z4975 u76 76),Z1506,Z1506⟩,⟨Z2477,(R Z5851 u106 106),Z2477,Z2477⟩,⟨Z3318,(R (R Z7238 u82 82) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u15 Z736 15),Z4492,(R u15 Z736 15),(R u15 Z736 15)⟩,⟨Z1822,Z5114,Z1822,Z1822⟩,⟨(R u20 Z2656 20),Z6742,(R u20 Z2656 20),(R u20 Z2656 20)⟩,⟨Z3589,Z7338,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R (R Z7668 u40 40) u104 104),(R u1 Z45 1)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4718,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2152,Z5548,Z2152,Z2152⟩,⟨Z2984,Z6878,Z2984,Z2984⟩⟩,⟨⟨Z349,(R Z4070 u76 76),(R Z7768 u118 118),Z349⟩,⟨Z1387,Z4865,Z1387,Z1387⟩,⟨Z2339,Z5739,Z2339,Z2339⟩,⟨Z3209,(R (R Z7157 u40 40) u104 104),Z3209,Z3209⟩⟩,⟨⟨Z585,Z4352,Z585,Z585⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5002 u76 76),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2527 113),Z6018,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3417,(R (R (R Z7258 u40 40) u82 82) u104 104),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z762 15),Z4530,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1859,Z5154,Z1859,Z1859⟩,⟨(R u49 Z2707 49),(R Z6761 u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,Z7358,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R (R (R Z7690 u40 40) u94 94) u104 104),(R u65 Z128 65)⟩,⟨Z1283,(R Z4745 u76 76),Z1283,Z1283⟩,⟨Z2224,Z5578,Z2224,Z2224⟩,⟨(R u63 Z3024 63),Z7058,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4108 u76 76),Z7808,(R u65 Z440 65)⟩,⟨(R u20 Z1405 20),(R Z4903 u124 124),(R u20 Z1405 20),(R u20 Z1405 20)⟩,⟨(R u38 Z2357 38),(R Z5771 u106 106),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u127 Z3248 127),(R Z7178 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4406,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5034 u76 76) u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z6283,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3463,(R Z7282 u82 82),Z3463,Z3463⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4572,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),Z5427,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 Z2815 63),(R Z6783 u85 85),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3677,Z7394,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z3946 u106 106),(R (R (R (R Z7716 u40 40) u94 94) u104 104) u118 118),(R Z190 u84 84)⟩,⟨Z1301,Z4805,Z1301,Z1301⟩,⟨Z2251,(R Z5650 u124 124),Z2251,Z2251⟩,⟨Z3094,(R (R Z7111 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨Z480,Z4150,(R (R (R Z7830 u40 40) u104 104) u118 118),Z480⟩,⟨Z1447,(R Z4955 u76 76),Z1447,Z1447⟩,⟨(R (R Z2395 u102 102) u106 106),(R (R Z5821 u106 106) u124 124),(R (R Z2395 u102 102) u106 106),(R (R Z2395 u102 102) u106 106)⟩,⟨(R u63 Z3267 63),(R (R Z7216 u82 82) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z697 u6 6),Z4452,(R Z697 u6 6),(R Z697 u6 6)⟩,⟨Z1788,(R (R Z5052 u76 76) u124 124),Z1788,Z1788⟩,⟨(R u49 Z2598 49),Z6618,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3525,(R Z7303 u85 85),Z3525,Z3525⟩⟩,⟨⟨(R u20 Z973 20),(R Z4656 u106 106),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R Z2027 u104 104),(R Z5488 u106 106),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z2881 u24 24),(R Z6831 u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3719,Z7575,Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3729,(R Z7587 u94 94),(R u1 Z5 1)⟩,⟨(R u20 Z984 20),(R Z4664 u106 106),(R u20 Z984 20),(R u20 Z984 20)⟩,⟨Z2096,Z5496,Z2096,Z2096⟩,⟨(R u88 Z2892 88),(R (R Z6837 u94 94) u118 118),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u1 Z213 1),Z3996,(R Z7726 u94 94),(R u1 Z213 1)⟩,⟨Z1306,(R Z4811 u124 124),Z1306,Z1306⟩,⟨Z2256,(R Z5661 u124 124),Z2256,Z2256⟩,⟨(R u63 Z3126 63),(R Z7118 u94 94),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z485,(R Z4164 u106 106),Z7836,Z485⟩,⟨Z1469,(R Z4961 u76 76),Z1469,Z1469⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5839 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3272 63),(R (R Z7225 u82 82) u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z710,(R Z4462 u124 124),Z710,Z710⟩,⟨Z1798,Z5099,Z1798,Z1798⟩,⟨(R u113 Z2623 113),(R (R Z6642 u40 40) u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,(R Z7321 u94 94),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3767,(R (R Z7641 u94 94) u118 118),(R u65 Z29 65)⟩,⟨(R Z1151 u24 24),Z4696,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2141,Z5531,Z2141,Z2141⟩,⟨(R u113 Z2956 113),(R (R Z6864 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z308 15),Z4038,Z7756,(R u15 Z308 15)⟩,⟨Z1363,Z4848,Z1363,Z1363⟩,⟨Z2313,Z5727,Z2313,Z2313⟩,⟨Z3186,(R (R Z7138 u40 40) u104 104),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z531 15),Z4318,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1516,(R Z4981 u76 76),Z1516,Z1516⟩,⟨(R Z2501 u104 104),Z5863,(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3327,(R (R Z7245 u82 82) u94 94),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z747 79),Z4504,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1833,(R Z5136 u124 124),Z1833,Z1833⟩,⟨(R u20 Z2667 20),(R Z6748 u82 82),(R u20 Z2667 20),(R u20 Z2667 20)⟩,⟨Z3598,(R Z7345 u94 94),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3842,Z7673,(R u70 (R u65 Z68 65) 70)⟩,⟨Z1235,Z4728,Z1235,Z1235⟩,⟨Z2159,Z5565,Z2159,Z2159⟩,⟨Z2990,(R Z7041 u82 82),Z2990,Z2990⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4078 u76 76),(R (R Z7781 u40 40) u104 104),(R (R Z378 u24 24) u40 40)⟩,⟨Z1394,(R Z4885 u106 106),Z1394,Z1394⟩,⟨Z2345,Z5744,Z2345,Z2345⟩,⟨(R (R Z3227 u94 94) u118 118),Z7162,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨Z590,(R Z4362 u124 124),Z590,Z590⟩,⟨Z1629,(R Z5008 u76 76),Z1629,Z1629⟩,⟨(R u113 Z2532 113),(R Z6186 u82 82),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3434,(R (R Z7270 u82 82) u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u15 Z767 15),Z4539,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1867 u104 104),(R (R Z5176 u106 106) u124 124),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R u113 Z2743 113),Z6767,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3639,(R Z7375 u118 118),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u20 Z147 20),Z3875,(R Z7697 u94 94),(R u20 Z147 20)⟩,⟨Z1289,(R Z4750 u76 76),Z1289,Z1289⟩,⟨Z2240,(R Z5584 u124 124),Z2240,Z2240⟩,⟨(R u127 Z3056 127),(R Z7066 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4118 u76 76),(R (R Z7819 u40 40) u104 104),(R u65 Z450 65)⟩,⟨Z1410,(R Z4910 u76 76),Z1410,Z1410⟩,⟨(R u38 Z2362 38),(R Z5777 u124 124),(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u127 Z3254 127),(R Z7184 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4416 u124 124),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u38 Z1723 38),(R (R Z5039 u76 76) u106 106),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2548 49),(R (R Z6466 u40 40) u104 104),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3491,(R (R Z7288 u82 82) u118 118),Z3491,Z3491⟩⟩,⟨⟨(R Z889 u22 22),(R Z4624 u106 106),(R Z889 u22 22),(R Z889 u22 22)⟩,⟨(R u38 Z1941 38),Z5442,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u127 Z2840 127),Z6813,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3688,(R (R (R Z7427 u40 40) u85 85) u104 104),Z3688,Z3688⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3738,(R (R Z7605 u40 40) u104 104),(R u1 Z14 1)⟩,⟨(R (R u20 Z991 20) u24 24),(R Z4672 u106 106),(R (R u20 Z991 20) u24 24),(R (R u20 Z991 20) u24 24)⟩,⟨Z2108,(R Z5504 u124 124),Z2108,Z2108⟩,⟨(R u49 Z2920 49),(R (R Z6841 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z233 65),Z4004,Z7736,(R u65 Z233 65)⟩,⟨Z1311,Z4816,Z1311,Z1311⟩,⟨Z2260,(R Z5690 u106 106),Z2260,Z2260⟩,⟨(R u127 Z3151 127),(R Z7123 u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),Z4172,(R Z7842 u118 118),(R (R Z507 u76 76) u106 106)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z4965 u76 76),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5843 u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R (R (R Z7231 u40 40) u82 82) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4470,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1811,Z5105,Z1811,Z1811⟩,⟨(R u113 Z2634 113),Z6659,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3563,Z7328,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3810,Z7647,(R u65 Z34 65)⟩,⟨(R u88 Z1162 88),(R Z4704 u124 124),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2145,Z5536,Z2145,Z2145⟩,⟨Z2966,(R (R Z6868 u40 40) u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z331 79),Z4046,Z7760,(R u79 Z331 79)⟩,⟨Z1370,Z4854,Z1370,Z1370⟩,⟨Z2326,Z5731,Z2326,Z2326⟩,⟨Z3197,Z7148,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z556 79),Z4326,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1526 u22 22),(R (R Z4989 u76 76) u124 124),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2505 u104 104),(R Z5872 u124 124),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3393,(R (R (R Z7250 u40 40) u82 82) u104 104),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z751 79),Z4512,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1846,(R Z5141 u106 106),Z1846,Z1846⟩,⟨(R (R Z2695 u84 84) u124 124),(R (R Z6753 u82 82) u94 94),(R (R Z2695 u84 84) u124 124),(R (R Z2695 u84 84) u124 124)⟩,⟨Z3613,(R Z7350 u94 94),Z3613,Z3613⟩⟩⟩,⟨⟨⟨Z113,Z3854,Z7681,Z113⟩,⟨Z1260,(R Z4736 u76 76),Z1260,Z1260⟩,⟨Z2212,(R Z5569 u106 106),Z2212,Z2212⟩,⟨(R (R Z3012 u106 106) u124 124),(R Z7047 u82 82),(R (R Z3012 u106 106) u124 124),(R (R Z3012 u106 106) u124 124)⟩⟩,⟨⟨(R u88 (R u70 Z393 70) 88),(R Z4092 u76 76),(R (R Z7799 u40 40) u104 104),(R u88 (R u70 Z393 70) 88)⟩,⟨Z1398,Z4891,Z1398,Z1398⟩,⟨(R u38 Z2350 38),(R Z5748 u124 124),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3233 63),Z7167,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4374,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u88 Z1650 88),(R (R Z5014 u76 76) u106 106),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2536 113),(R (R (R Z6207 u40 40) u82 82) u104 104),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3451,(R (R (R Z7275 u40 40) u82 82) u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u79 Z788 79),Z4544,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1871,Z5186,Z1871,Z1871⟩,⟨(R u38 Z2765 38),(R (R Z6772 u40 40) u104 104),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3647,(R (R Z7380 u40 40) u104 104),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u20 Z155 20),Z3881,(R Z7708 u94 94),(R u20 Z155 20)⟩,⟨Z1293,(R Z4761 u106 106),Z1293,Z1293⟩,⟨Z2244,(R Z5606 u124 124),Z2244,Z2244⟩,⟨(R u127 Z3063 127),(R Z7096 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z466,Z4134,(R (R Z7823 u40 40) u104 104),Z466⟩,⟨(R u20 Z1414 20),(R Z4915 u76 76),(R u20 Z1414 20),(R u20 Z1414 20)⟩,⟨(R u38 Z2366 38),Z5785,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R u127 Z3259 127),(R (R Z7190 u82 82) u85 85),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z683,Z4424,Z683,Z683⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5044 u76 76),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2569 113),(R (R (R Z6507 u40 40) u94 94) u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3508,(R Z7294 u85 85),Z3508,Z3508⟩⟩,⟨⟨Z961,Z4640,Z961,Z961⟩,⟨Z1977,Z5469,Z1977,Z1977⟩,⟨(R u127 Z2849 127),Z6819,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3704,(R (R (R Z7468 u40 40) u85 85) u104 104),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3758,(R (R Z7617 u40 40) u104 104),(R u65 Z21 65)⟩,⟨Z1037,Z4680,Z1037,Z1037⟩,⟨(R Z2130 u106 106),(R Z5508 u124 124),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2935,Z6847,Z2935,Z2935⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),(R Z4024 u106 106),(R (R Z7748 u40 40) u104 104),(R u86 (R u70 Z281 70) 86)⟩,⟨Z1330,(R Z4824 u124 124),Z1330,Z1330⟩,⟨Z2264,(R Z5705 u124 124),Z2264,Z2264⟩,⟨(R u127 Z3162 127),Z7129,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),Z4178,(R Z7848 u118 118),(R (R Z511 u76 76) u106 106)⟩,⟨Z1501,(R Z4971 u76 76),Z1501,Z1501⟩,⟨Z2454,(R (R Z5848 u106 106) u124 124),Z2454,Z2454⟩,⟨(R u127 Z3300 127),(R Z7235 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4486 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1818,Z5111,Z1818,Z1818⟩,⟨Z2647,Z6735,Z2647,Z2647⟩,⟨Z3577,(R Z7332 u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3826,(R (R Z7660 u40 40) u104 104),(R u1 Z39 1)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4712,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2149,Z5541,Z2149,Z2149⟩,⟨Z2978,Z6874,Z2978,Z2978⟩⟩,⟨⟨(R u79 Z343 79),(R Z4062 u76 76),(R Z7764 u118 118),(R u79 Z343 79)⟩,⟨Z1377,Z4858,Z1377,Z1377⟩,⟨Z2330,(R Z5735 u106 106),Z2330,Z2330⟩,⟨Z3201,(R (R Z7154 u40 40) u104 104),Z3201,Z3201⟩⟩,⟨⟨Z579,(R Z4344 u106 106),Z579,Z579⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z4999 u76 76),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2524 49),Z5982,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3399,(R Z7254 u82 82),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z759 15),(R Z4525 u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1853,(R Z5146 u124 124),Z1853,Z1853⟩,⟨(R (R Z2699 u84 84) u124 124),(R Z6758 u82 82),(R (R Z2699 u84 84) u124 124),(R (R Z2699 u84 84) u124 124)⟩,⟨Z3617,(R (R Z7355 u40 40) u104 104),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3861,(R Z7685 u118 118),(R u65 Z118 65)⟩,⟨Z1267,(R Z4740 u76 76),Z1267,Z1267⟩,⟨Z2218,Z5574,Z2218,Z2218⟩,⟨(R Z3016 u106 106),(R (R Z7051 u82 82) u118 118),(R Z3016 u106 106),(R Z3016 u106 106)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4102 u76 76),Z7803,(R u1 Z426 1)⟩,⟨(R u20 Z1402 20),(R Z4899 u124 124),(R u20 Z1402 20),(R u20 Z1402 20)⟩,⟨Z2354,(R Z5752 u124 124),Z2354,Z2354⟩,⟨(R u63 Z3241 63),(R Z7175 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4396 u106 106),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5019 u76 76) u124 124),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2540 113),Z6243,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3458,(R Z7279 u82 82),Z3458,Z3458⟩⟩,⟨⟨Z811,Z4552,Z811,Z811⟩,⟨(R Z1918 u102 102),(R Z5192 u124 124),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u63 Z2808 63),(R Z6777 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3671,Z7388,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),Z3885,(R (R (R Z7713 u40 40) u94 94) u104 104),(R u20 Z161 20)⟩,⟨Z1297,Z4799,Z1297,Z1297⟩,⟨Z2248,(R Z5635 u106 106),Z2248,Z2248⟩,⟨Z3086,Z7106,Z3086,Z3086⟩⟩,⟨⟨Z474,Z4146,(R (R Z7827 u40 40) u104 104),Z474⟩,⟨(R (R (R Z1444 u76 76) u84 84) u124 124),(R Z4920 u76 76),(R (R (R Z1444 u76 76) u84 84) u124 124),(R (R (R Z1444 u76 76) u84 84) u124 124)⟩,⟨Z2378,(R Z5817 u106 106),Z2378,Z2378⟩,⟨Z3264,(R (R Z7199 u82 82) u85 85),Z3264,Z3264⟩⟩,⟨⟨Z694,Z4440,Z694,Z694⟩,⟨Z1765,(R Z5048 u76 76),Z1765,Z1765⟩,⟨Z2594,(R (R Z6575 u40 40) u104 104),Z2594,Z2594⟩,⟨Z3517,(R Z7299 u85 85),Z3517,Z3517⟩⟩,⟨⟨(R Z967 u84 84),(R Z4650 u106 106),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z2022,(R Z5481 u106 106),Z2022,Z2022⟩,⟨Z2859,Z6826,Z2859,Z2859⟩,⟨Z3715,(R (R (R Z7473 u40 40) u85 85) u104 104),Z3715,Z3715⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3762,(R (R (R Z7636 u40 40) u94 94) u104 104),(R u65 Z25 65)⟩,⟨(R Z1048 u22 22),(R Z4688 u124 124),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2135,Z5522,Z2135,Z2135⟩,⟨(R u113 Z2947 113),(R (R Z6856 u40 40) u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),Z4032,(R (R (R Z7752 u40 40) u104 104) u118 118),(R (R u70 Z295 70) u102 102)⟩,⟨(R (R Z1339 u82 82) u94 94),Z4838,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R Z2293 u76 76) u124 124),Z5714,(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨(R u127 Z3166 127),Z7133,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),Z4186,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1507,(R Z4976 u76 76),Z1507,Z1507⟩,⟨(R Z2478 u40 40),(R (R Z5852 u106 106) u124 124),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3320,(R (R Z7240 u82 82) u94 94),Z3320,Z3320⟩⟩,⟨⟨(R u15 Z741 15),Z4496,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1826,Z5127,Z1826,Z1826⟩,⟨(R u20 Z2662 20),Z6743,(R u20 Z2662 20),(R u20 Z2662 20)⟩,⟨Z3591,Z7339,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3830,(R (R Z7669 u40 40) u104 104),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4720,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨Z2153,Z5550,Z2153,Z2153⟩,⟨Z2986,(R Z6881 u118 118),Z2986,Z2986⟩⟩,⟨⟨Z353,(R Z4072 u76 76),(R (R Z7769 u40 40) u104 104),Z353⟩,⟨Z1389,(R Z4866 u124 124),Z1389,Z1389⟩,⟨Z2340,Z5740,Z2340,Z2340⟩,⟨Z3215,Z7158,Z3215,Z3215⟩⟩,⟨⟨Z586,Z4354,Z586,Z586⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5004 u76 76),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2528 113),Z6019,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3418,(R (R (R Z7265 u40 40) u82 82) u104 104),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z763 15),Z4532,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1860,(R Z5172 u106 106),Z1860,Z1860⟩,⟨(R u49 Z2712 49),(R (R Z6762 u82 82) u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3632,(R Z7360 u118 118),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R Z7693 u94 94),(R u65 Z129 65)⟩,⟨Z1285,(R Z4746 u76 76),Z1285,Z1285⟩,⟨Z2230,(R Z5579 u124 124),Z2230,Z2230⟩,⟨(R u63 Z3025 63),(R (R Z7061 u40 40) u104 104),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4110 u76 76),Z7811,(R u65 Z441 65)⟩,⟨Z1406,(R Z4906 u76 76),Z1406,Z1406⟩,⟨Z2358,(R (R Z5772 u106 106) u124 124),Z2358,Z2358⟩,⟨(R u127 Z3249 127),(R Z7180 u82 82),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4408,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5035 u76 76),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),(R Z6338 u85 85),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3464,(R Z7283 u82 82),Z3464,Z3464⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4576,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1923,(R Z5429 u124 124),Z1923,Z1923⟩,⟨(R u63 Z2821 63),(R (R (R Z6786 u40 40) u85 85) u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3680,(R Z7395 u118 118),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R Z3974 u76 76),(R (R (R Z7717 u40 40) u94 94) u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨Z1302,(R Z4806 u106 106),Z1302,Z1302⟩,⟨Z2252,(R Z5652 u124 124),Z2252,Z2252⟩,⟨Z3095,Z7112,Z3095,Z3095⟩⟩,⟨⟨Z481,Z4152,(R (R Z7831 u40 40) u104 104),Z481⟩,⟨Z1452,(R Z4956 u76 76),Z1452,Z1452⟩,⟨(R (R Z2396 u102 102) u106 106),(R Z5822 u106 106),(R (R Z2396 u102 102) u106 106),(R (R Z2396 u102 102) u106 106)⟩,⟨(R u63 Z3268 63),(R (R (R Z7220 u40 40) u82 82) u104 104),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u70 Z702 70),Z4454,(R u70 Z702 70),(R u70 Z702 70)⟩,⟨Z1789,(R (R Z5054 u76 76) u124 124),Z1789,Z1789⟩,⟨(R u49 Z2606 49),(R (R Z6631 u40 40) u104 104),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3536,(R Z7304 u85 85),Z3536,Z3536⟩⟩,⟨⟨(R u20 Z974 20),(R Z4658 u106 106),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R Z2028 u104 104),(R Z5490 u106 106),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6832 u40 40) u94 94) u104 104),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3722,Z7577,Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3733,(R (R Z7590 u40 40) u104 104),(R u1 Z6 1)⟩,⟨(R u20 Z985 20),(R (R Z4666 u106 106) u124 124),(R u20 Z985 20),(R u20 Z985 20)⟩,⟨Z2104,Z5498,Z2104,Z2104⟩,⟨(R u88 Z2903 88),(R Z6838 u94 94),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3998,(R Z7727 u94 94),(R u70 (R u65 Z221 65) 70)⟩,⟨Z1307,Z4812,Z1307,Z1307⟩,⟨Z2257,Z5662,Z2257,Z2257⟩,⟨(R u63 Z3127 63),(R Z7120 u94 94),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z491,Z4166,Z7837,Z491⟩,⟨Z1470,(R Z4962 u76 76),Z1470,Z1470⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5840 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7226 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u70 Z712 70),(R Z4464 u124 124),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨Z1800,(R Z5100 u124 124),Z1800,Z1800⟩,⟨(R u113 Z2624 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3557,Z7322,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3771,(R Z7642 u94 94),(R u65 Z30 65)⟩,⟨(R Z1153 u24 24),Z4698,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2142,Z5532,Z2142,Z2142⟩,⟨(R u113 Z2958 113),(R (R Z6865 u40 40) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z309 15),Z4039,(R Z7757 u118 118),(R u15 Z309 15)⟩,⟨Z1364,Z4849,Z1364,Z1364⟩,⟨Z2317,Z5728,Z2317,Z2317⟩,⟨Z3194,(R (R Z7145 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z550 79),Z4320,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1519,(R (R Z4984 u76 76) u106 106),Z1519,Z1519⟩,⟨(R Z2502 u104 104),(R Z5866 u124 124),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3335,(R (R (R Z7246 u82 82) u94 94) u118 118),Z3335,Z3335⟩⟩,⟨⟨(R u79 Z748 79),(R Z4506 u124 124),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1834,Z5137,Z1834,Z1834⟩,⟨Z2679,(R (R Z6749 u82 82) u85 85),Z2679,Z2679⟩,⟨Z3601,(R (R (R Z7346 u40 40) u94 94) u104 104),Z3601,Z3601⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3847,Z7674,(R u65 Z70 65)⟩,⟨Z1236,(R Z4730 u124 124),Z1236,Z1236⟩,⟨Z2162,(R Z5566 u106 106),Z2162,Z2162⟩,⟨Z2991,(R (R Z7042 u82 82) u94 94),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z379 u6 6) u24 24) u40 40),(R Z4079 u76 76),Z7788,(R (R (R Z379 u6 6) u24 24) u40 40)⟩,⟨Z1395,(R Z4886 u106 106),Z1395,Z1395⟩,⟨Z2347,(R Z5745 u124 124),Z2347,Z2347⟩,⟨(R (R Z3228 u94 94) u118 118),Z7163,(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨Z591,(R Z4364 u124 124),Z591,Z591⟩,⟨(R Z1630 u24 24),(R Z5009 u76 76),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2533 113),(R Z6187 u82 82),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3436,(R (R (R Z7272 u40 40) u82 82) u104 104),Z3436,Z3436⟩⟩,⟨⟨(R u15 Z768 15),Z4540,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1868,(R Z5177 u106 106),Z1868,Z1868⟩,⟨(R (R Z2750 u85 85) u118 118),(R Z6768 u94 94),(R (R Z2750 u85 85) u118 118),(R (R Z2750 u85 85) u118 118)⟩,⟨Z3641,(R (R Z7377 u40 40) u104 104),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u20 Z149 20),Z3878,(R (R (R Z7698 u40 40) u94 94) u104 104),(R u20 Z149 20)⟩,⟨Z1290,Z4753,Z1290,Z1290⟩,⟨Z2241,Z5585,Z2241,Z2241⟩,⟨(R u127 Z3057 127),Z7067,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4120 u76 76),(R (R Z7820 u40 40) u104 104),(R u65 Z452 65)⟩,⟨(R u20 Z1411 20),(R Z4911 u76 76),(R u20 Z1411 20),(R u20 Z1411 20)⟩,⟨(R u38 Z2363 38),Z5780,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u127 Z3255 127),(R Z7185 u82 82),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4418,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u38 Z1729 38),(R (R (R Z5040 u76 76) u106 106) u124 124),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2549 49),(R (R Z6467 u40 40) u104 104),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3493,(R (R Z7290 u82 82) u118 118),Z3493,Z3493⟩⟩,⟨⟨Z917,Z4628,Z917,Z917⟩,⟨(R (R u38 Z1945 38) u40 40),(R Z5457 u106 106),(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨(R u127 Z2841 127),Z6814,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3697,(R (R Z7441 u85 85) u94 94),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3739,(R (R Z7614 u40 40) u104 104),(R u1 Z18 1)⟩,⟨(R (R u20 Z992 20) u24 24),Z4674,(R (R u20 Z992 20) u24 24),(R (R u20 Z992 20) u24 24)⟩,⟨Z2109,Z5505,Z2109,Z2109⟩,⟨(R u49 Z2921 49),Z6842,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z238 65),Z4006,Z7738,(R u65 Z238 65)⟩,⟨Z1317,(R Z4819 u106 106),Z1317,Z1317⟩,⟨Z2261,(R (R Z5691 u106 106) u124 124),Z2261,Z2261⟩,⟨(R u127 Z3152 127),(R Z7124 u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),Z4174,(R Z7844 u118 118),(R (R Z508 u76 76) u106 106)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z4966 u76 76),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5844 u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7232 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4472,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1814,Z5107,Z1814,Z1814⟩,⟨(R u113 Z2635 113),Z6663,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,Z7329,Z3572,Z3572⟩⟩⟩,⟨⟨⟨Z35,Z3813,Z7648,Z35⟩,⟨(R u88 Z1165 88),Z4706,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2146,Z5538,Z2146,Z2146⟩,⟨Z2968,Z6869,Z2968,Z2968⟩⟩,⟨⟨(R u79 Z335 79),Z4048,(R Z7761 u118 118),(R u79 Z335 79)⟩,⟨Z1371,Z4855,Z1371,Z1371⟩,⟨Z2327,(R Z5732 u106 106),Z2327,Z2327⟩,⟨Z3198,(R Z7150 u118 118),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z557 79),Z4328,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z4990 u76 76),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2509 49),Z5959,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3394,(R Z7251 u82 82),Z3394,Z3394⟩⟩,⟨⟨(R u79 Z754 79),Z4516,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1847,Z5143,Z1847,Z1847⟩,⟨(R Z2696 u84 84),(R Z6754 u82 82),(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3614,(R (R Z7351 u94 94) u118 118),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3858,Z7682,(R u65 Z115 65)⟩,⟨Z1262,(R Z4737 u76 76),Z1262,Z1262⟩,⟨Z2214,(R (R Z5570 u106 106) u124 124),Z2214,Z2214⟩,⟨(R Z3013 u124 124),(R Z7048 u82 82),(R Z3013 u124 124),(R Z3013 u124 124)⟩⟩,⟨⟨Z406,(R (R Z4096 u76 76) u106 106),(R (R Z7800 u40 40) u104 104),Z406⟩,⟨(R u20 Z1399 20),(R Z4892 u124 124),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨Z2351,Z5749,Z2351,Z2351⟩,⟨(R u63 Z3234 63),(R Z7168 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4378,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R Z1655 u94 94),(R Z5015 u76 76),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2537 113),(R Z6211 u82 82),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3452,(R (R (R (R Z7276 u40 40) u82 82) u104 104) u118 118),Z3452,Z3452⟩⟩,⟨⟨(R u79 Z793 79),(R Z4546 u124 124),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u38 Z1873 38),Z5189,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u38 Z2767 38),Z6774,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3649,(R (R (R Z7381 u40 40) u104 104) u118 118),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3882,(R (R Z7710 u94 94) u118 118),(R u20 Z158 20)⟩,⟨Z1294,Z4765,Z1294,Z1294⟩,⟨Z2245,Z5614,Z2245,Z2245⟩,⟨(R Z3068 u124 124),(R (R Z7100 u40 40) u104 104),(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z470,Z4138,(R (R Z7824 u40 40) u104 104),Z470⟩,⟨Z1421,(R Z4917 u76 76),Z1421,Z1421⟩,⟨Z2367,(R Z5786 u124 124),Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R (R (R Z7191 u82 82) u85 85) u94 94),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z690,Z4426,Z690,Z690⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5045 u76 76) u124 124),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2570 113),(R Z6522 u94 94),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3510,(R Z7295 u85 85),Z3510,Z3510⟩⟩,⟨⟨(R Z964 u84 84),(R Z4644 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2001 u40 40),Z5470,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2850 127),(R (R Z6822 u40 40) u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3706,(R (R (R Z7470 u40 40) u85 85) u104 104),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3759,Z7618,(R u65 Z22 65)⟩,⟨Z1038,Z4682,Z1038,Z1038⟩,⟨(R Z2131 u106 106),Z5510,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2940 113),(R (R Z6849 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),Z4026,(R (R Z7749 u40 40) u104 104),(R u86 (R u70 Z285 70) 86)⟩,⟨(R (R Z1335 u82 82) u94 94),Z4825,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨Z2273,Z5706,Z2273,Z2273⟩,⟨(R u127 Z3163 127),(R (R Z7130 u40 40) u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z512,Z4180,(R Z7849 u118 118),Z512⟩,⟨Z1503,(R (R Z4972 u76 76) u106 106),Z1503,Z1503⟩,⟨(R Z2475 u40 40),(R Z5849 u106 106),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R Z3316 u124 124),(R (R Z7236 u82 82) u118 118),(R Z3316 u124 124),(R Z3316 u124 124)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4488 u106 106),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1820,Z5112,Z1820,Z1820⟩,⟨Z2652,Z6738,Z2652,Z2652⟩,⟨Z3578,Z7333,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,Z7663,(R u1 Z43 1)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R Z4714 u124 124),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2150,(R Z5544 u106 106),Z2150,Z2150⟩,⟨Z2979,Z6875,Z2979,Z2979⟩⟩,⟨⟨(R u79 Z344 79),(R Z4063 u76 76),Z7765,(R u79 Z344 79)⟩,⟨Z1381,Z4860,Z1381,Z1381⟩,⟨Z2331,(R (R Z5736 u106 106) u124 124),Z2331,Z2331⟩,⟨Z3202,(R (R Z7155 u40 40) u104 104),Z3202,Z3202⟩⟩,⟨⟨Z580,Z4348,Z580,Z580⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5000 u76 76) u124 124),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2525 113),(R (R Z6003 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3412,(R (R Z7255 u82 82) u118 118),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z760 15),(R Z4526 u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1854,Z5147,Z1854,Z1854⟩,⟨Z2700,(R Z6759 u82 82),Z2700,Z2700⟩,⟨Z3618,Z7356,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3862,(R Z7687 u118 118),(R u65 Z126 65)⟩,⟨Z1268,(R Z4743 u76 76),Z1268,Z1268⟩,⟨Z2219,Z5576,Z2219,Z2219⟩,⟨(R (R Z3017 u106 106) u124 124),(R Z7052 u82 82),(R (R Z3017 u106 106) u124 124),(R (R Z3017 u106 106) u124 124)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4104 u76 76),Z7804,(R u65 Z434 65)⟩,⟨(R u20 Z1403 20),(R Z4901 u124 124),(R u20 Z1403 20),(R u20 Z1403 20)⟩,⟨Z2355,(R Z5768 u106 106),Z2355,Z2355⟩,⟨(R u63 Z3245 63),(R Z7176 u82 82),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4398,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5020 u76 76),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2541,(R (R Z6266 u40 40) u104 104),Z2541,Z2541⟩,⟨Z3460,(R Z7280 u82 82),Z3460,Z3460⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4564 u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1919 u102 102),Z5421,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u63 Z2811 63),Z6778,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3672,Z7389,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3886,(R (R (R Z7714 u40 40) u94 94) u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨Z1298,Z4800,Z1298,Z1298⟩,⟨Z2249,(R (R Z5636 u106 106) u124 124),Z2249,Z2249⟩,⟨Z3092,(R Z7107 u94 94),Z3092,Z3092⟩⟩,⟨⟨Z475,Z4147,(R (R (R Z7828 u40 40) u104 104) u118 118),Z475⟩,⟨(R (R (R Z1445 u76 76) u84 84) u124 124),(R Z4952 u76 76),(R (R (R Z1445 u76 76) u84 84) u124 124),(R (R (R Z1445 u76 76) u84 84) u124 124)⟩,⟨Z2384,(R Z5819 u106 106),Z2384,Z2384⟩,⟨(R u63 Z3265 63),(R (R (R Z7200 u82 82) u85 85) u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z695 u6 6),(R Z4444 u106 106),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1786,(R (R Z5049 u76 76) u124 124),Z1786,Z1786⟩,⟨(R u49 Z2595 49),Z6590,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3521,(R (R (R Z7300 u40 40) u85 85) u104 104),Z3521,Z3521⟩⟩,⟨⟨Z969,(R Z4652 u106 106),Z969,Z969⟩,⟨(R Z2024 u104 104),Z5484,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2860,Z6828,Z2860,Z2860⟩,⟨Z3716,(R Z7567 u94 94),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3763,(R Z7638 u94 94),(R u65 Z26 65)⟩,⟨Z1129,Z4690,Z1129,Z1129⟩,⟨Z2138,(R Z5525 u106 106),Z2138,Z2138⟩,⟨(R u113 Z2952 113),Z6858,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z300,Z4034,(R (R Z7753 u40 40) u104 104),Z300⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z4842 u106 106),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5715 u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3175,Z7134,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z519 15),Z4188,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1510,(R (R Z4977 u76 76) u124 124),Z1510,Z1510⟩,⟨(R Z2479 u40 40),Z5857,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨Z3323,(R (R (R (R Z7241 u40 40) u82 82) u94 94) u104 104),Z3323,Z3323⟩⟩,⟨⟨(R u79 Z742 79),Z4498,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1827,Z5128,Z1827,Z1827⟩,⟨Z2664,Z6744,Z2664,Z2664⟩,⟨Z3593,Z7340,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R (R Z7670 u40 40) u104 104),(R u65 Z63 65)⟩,⟨(R u88 (R u86 Z1224 86) 88),(R Z4722 u124 124),(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2154,(R Z5559 u106 106),Z2154,Z2154⟩,⟨Z2987,Z6882,Z2987,Z2987⟩⟩,⟨⟨(R (R Z374 u6 6) u24 24),(R Z4074 u76 76),(R (R Z7777 u40 40) u104 104),(R (R Z374 u6 6) u24 24)⟩,⟨Z1390,Z4867,Z1390,Z1390⟩,⟨Z2342,(R Z5741 u124 124),Z2342,Z2342⟩,⟨(R Z3224 u118 118),Z7159,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z587,Z4356,Z587,Z587⟩,⟨Z1606,(R (R Z5005 u76 76) u106 106),Z1606,Z1606⟩,⟨(R u113 Z2529 113),Z6107,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3420,(R Z7267 u82 82),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z764 15),Z4534,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1864,(R Z5173 u106 106),Z1864,Z1864⟩,⟨(R u49 Z2713 49),(R Z6763 u82 82),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3633,Z7361,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R Z7694 u94 94),(R u65 Z130 65)⟩,⟨Z1286,(R Z4747 u76 76),Z1286,Z1286⟩,⟨Z2236,Z5581,Z2236,Z2236⟩,⟨(R u63 Z3031 63),Z7062,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4112 u76 76),(R Z7813 u118 118),(R u65 Z446 65)⟩,⟨Z1407,(R Z4907 u76 76),Z1407,Z1407⟩,⟨(R u38 Z2359 38),(R Z5773 u106 106),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3250 127),(R (R (R Z7181 u40 40) u82 82) u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4410,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5036 u76 76) u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2545 49),(R (R Z6423 u40 40) u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3465,(R Z7284 u82 82),Z3465,Z3465⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4580,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1929 38),(R Z5436 u106 106),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u63 Z2826 63),(R Z6789 u85 85),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3682,Z7396,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3978,(R Z7718 u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1303,Z4807,Z1303,Z1303⟩,⟨Z2253,Z5653,Z2253,Z2253⟩,⟨Z3096,Z7113,Z3096,Z3096⟩⟩,⟨⟨Z482,Z4158,(R (R (R Z7832 u40 40) u104 104) u118 118),Z482⟩,⟨Z1453,(R Z4958 u76 76),Z1453,Z1453⟩,⟨(R Z2398 u102 102),(R Z5833 u124 124),(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3269 63),(R Z7222 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z704,Z4456,Z704,Z704⟩,⟨Z1791,(R Z5055 u76 76),Z1791,Z1791⟩,⟨(R u49 Z2610 49),(R (R Z6635 u40 40) u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3539,(R (R Z7305 u85 85) u118 118),Z3539,Z3539⟩⟩,⟨⟨(R u20 Z978 20),(R Z4660 u106 106),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z2029,(R Z5491 u106 106),Z2029,Z2029⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6834 u94 94),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,⟨Z3724,(R (R (R Z7581 u40 40) u94 94) u104 104),Z3724,Z3724⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31635 ok31635)
