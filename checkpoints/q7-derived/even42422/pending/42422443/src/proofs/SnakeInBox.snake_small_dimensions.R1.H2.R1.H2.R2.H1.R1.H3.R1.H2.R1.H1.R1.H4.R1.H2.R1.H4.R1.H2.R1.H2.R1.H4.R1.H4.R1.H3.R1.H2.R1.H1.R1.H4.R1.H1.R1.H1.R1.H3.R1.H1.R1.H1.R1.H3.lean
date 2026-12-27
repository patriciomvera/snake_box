import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s28470 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326259) (lf 936859783100186644) (lf 57349)) (node (lf 1564827) (lf 6641584550441164013584) (lf 1564827) (lf 1564827)) (node (lf 14027382921) (lf 94562295398444) (lf 14027382921) (lf 14027382921)) (node (lf 8389500973) (lf 122609640030244) (lf 8389500973) (lf 8389500973))) (node (node (lf 11342520455) (lf 3309929) (lf 13960101938) (lf 11342520455)) (node (lf 129204361732267) (lf 810742494416699416) (lf 129204361732267) (lf 129204361732267)) (node (lf 120410953375891) (lf 927840484519837748) (lf 120410953375891) (lf 120410953375891)) (node (lf 16846315699) (lf 882810542271004722) (lf 16846315699) (lf 16846315699))) (node (node (lf 1187857) (lf 878294296783290396) (lf 1098999268511744068) (lf 1187857)) (node (lf 7852171315) (lf 6346436651858344083484) (lf 7852171315) (lf 7852171315)) (node (lf 9224371956933029609626) (lf 981897974907617358) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599019) (lf 1062972120894373958) (lf 16980599019) (lf 16980599019))) (node (node (lf 1237015) (lf 117660831105078) (lf 1237015) (lf 1237015)) (node (lf 855786745484361882) (lf 8043555127638289121320) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1892455) (lf 882810539720867852) (lf 1892455) (lf 1892455)) (node (lf 8657838145) (lf 114358336585736) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1335435) (lf 3195205) (lf 13556596772) (lf 1335435)) (node (lf 10805813393) (lf 6641611572038928285712) (lf 10805813393) (lf 10805813393)) (node (lf 7181295691) (lf 1116987273641459756) (lf 7181295691) (lf 7181295691)) (node (lf 7584211047) (lf 1004418176765280294) (lf 7584211047) (lf 7584211047))) (node (node (lf 11476787339) (lf 3375485) (lf 14765555780) (lf 11476787339)) (node (lf 59926403964941) (lf 981880382318559256) (lf 59926403964941) (lf 59926403964941)) (node (lf 14295916693) (lf 113254932676662) (lf 14295916693) (lf 14295916693)) (node (lf 112434676557187076642734132) (lf 1062954527366152242) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 936836693155233928) (lf 107213658521640) (lf 1062964974739882066) (lf 936836693155233928)) (node (lf 134702322573461) (lf 9297933718055750565916) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827035) (lf 122606687084582) (lf 1827035) (lf 1827035)) (node (lf 14020102025498824900668) (lf 127557309030504) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 6107144219) (lf 1080966176089964602) (lf 6107144219) (lf 6107144219)) (node (lf 35738221977629) (lf 8043591156435308150824) (lf 35738221977629) (lf 35738221977629)) (node (lf 9076870068535266164902) (lf 1004393986301149204) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178761) (lf 990873291277369356) (lf 3178761) (lf 3178761)))) (node (node (node (lf 10000343173) (lf 3490125) (lf 1062957271447273508) (lf 10000343173)) (node (lf 88859811120682653817520134) (lf 954842291477413904) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 182526178525196) (lf 9297969756748374245422) (lf 182526178525196) (lf 182526178525196)) (node (lf 62129856946281) (lf 1098983323848310826) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 80999653353768227677749252) (lf 810737552788455440) (lf 16376266868) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 6442893336) (lf 1433647) (lf 1433647)) (node (lf 1761367) (lf 102261024358458) (lf 1761367) (lf 1761367)) (node (lf 9298276040563618513076) (lf 129757338239036) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 12013756563) (lf 94568939520044) (lf 12013756563) (lf 12013756563)) (node (lf 3691421737) (lf 1116978477548355612) (lf 3691421737) (lf 3691421737)) (node (lf 1925349) (lf 860285394489851912) (lf 1925349) (lf 1925349)) (node (lf 1056863) (lf 134155385667700) (lf 1056863) (lf 1056863))) (node (node (lf 10478020867438799962124) (lf 136352529055808) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 1564847) (lf 927833887450071080) (lf 1564847) (lf 1564847)) (node (lf 136905372803301) (lf 114362028294164) (lf 136905372803301) (lf 136905372803301)) (node (lf 3375389) (lf 134149814779916) (lf 3375389) (lf 3375389)))) (node (node (node (lf 11208417415) (lf 3490139) (lf 114360349851686) (lf 11208417415)) (node (lf 7046766629) (lf 1080949679992307736) (lf 7046766629) (lf 7046766629)) (node (lf 16174948559) (lf 1080959575597252654) (lf 16174948559) (lf 16174948559)) (node (lf 1153054011731804368) (lf 1827024) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 1140973575) (lf 107213926793240) (lf 129756331606076) (lf 1140973575)) (node (lf 92487031319406406334308386) (lf 954876376337989656) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 2040021) (lf 116554675683392) (lf 2040021) (lf 2040021)) (node (lf 8121147497) (lf 1062957271447494724) (lf 8121147497) (lf 8121147497))) (node (node (lf 83418980840614172431630340) (lf 837768497676632116) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120705049) (lf 927827291588378652) (lf 8120705049) (lf 8120705049)) (node (lf 7315726437) (lf 1044909887320743944) (lf 7315726437) (lf 7315726437)) (node (lf 2023663) (lf 990873291008933896) (lf 2023663) (lf 2023663))) (node (node (lf 270363) (lf 954842291477086224) (lf 270363) (lf 270363)) (node (lf 1026937276495052932) (lf 6641611587432091074604) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16846266603) (lf 122607492284452) (lf 16846266603) (lf 16846266603)) (node (lf 3326247) (lf 120956211462164) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3359035) (lf 1098992668220751892) (lf 155659)) (node (lf 8191210140627507527822) (lf 7600815242275805528080) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1712325) (lf 1135001672419295276) (lf 1712325) (lf 1712325)) (node (lf 139104396091621) (lf 127556167467044) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11342585993) (lf 3408241) (lf 13153894460) (lf 11342585993)) (node (lf 129205167055019) (lf 927836086473162776) (lf 129205167055019) (lf 129205167055019)) (node (lf 8043744303020015894674) (lf 98962489475124) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 68727597867123) (lf 1004411580500721714) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1224996691971784716) (lf 837759151358033948) (lf 1098992671576195142) (lf 1224996691971784716)) (node (lf 64324987412517) (lf 756690503600504860) (lf 64324987412517) (lf 64324987412517)) (node (lf 139103053766813) (lf 981901273442500692) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846315707) (lf 945866978798223434) (lf 16846315707) (lf 16846315707))) (node (node (lf 5838675991) (lf 13087014966) (lf 5838675991) (lf 5838675991)) (node (lf 9224227823600260169882) (lf 9297933724652820332584) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7986798663) (lf 1004411577950584844) (lf 7986798663) (lf 7986798663)) (node (lf 141304157634800) (lf 990899679288393736) (lf 141304157634800) (lf 141304157634800)))) (node (node (node (lf 1089541) (lf 3162439) (lf 15570108452) (lf 1089541)) (node (lf 352291) (lf 8855220860888101011472) (lf 352291) (lf 352291)) (node (lf 120410416439435) (lf 9150512896649229615148) (lf 120410416439435) (lf 120410416439435)) (node (lf 7449731119) (lf 11409285162) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624500363) (lf 3539325) (lf 13960265798) (lf 13624500363)) (node (lf 59927477723149) (lf 1135002771930857496) (lf 59927477723149) (lf 59927477723149)) (node (lf 134704470319301) (lf 136347495432246) (lf 134704470319301) (lf 134704470319301)) (node (lf 139104664576213) (lf 1099000916571226162) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 5570207763) (lf 107213658783784) (lf 1099005866386817128) (lf 5570207763)) (node (lf 134152566751380) (lf 7600842270470639566876) (lf 134152566751380) (lf 134152566751380)) (node (lf 193520556818464) (lf 860264503768612872) (lf 193520556818464) (lf 193520556818464)) (node (lf 141304224719085) (lf 134155385569396) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 10537361547) (lf 113262784528448) (lf 10537361547) (lf 10537361547)) (node (lf 68723839311901) (lf 837761893560401960) (lf 68723839311901) (lf 68723839311901)) (node (lf 13282196226605860044900) (lf 14966489108) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178765) (lf 120955674591244) (lf 3178765) (lf 3178765)))) (node (node (node (lf 13221666949) (lf 3490127) (lf 14765654052) (lf 13221666949)) (node (lf 1035923583082487970) (lf 1134986279256588304) (lf 1035923583082487970) (lf 1035923583082487970)) (node (lf 12322920488879339945998) (lf 1080959575597170734) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 1657395039200723052) (lf 13154902084) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 86321394720901) (lf 79169132453904) (lf 15571058792) (lf 86321394720901)) (node (lf 11142328850567594852366) (lf 102258876825624) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12618104422856248672278) (lf 927843784262795322) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 9298276040562678857908) (lf 1004411581708681284) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 1220629) (lf 1135001675037114412) (lf 1220629) (lf 1220629)) (node (lf 4362526745) (lf 837755299040804892) (lf 4362526745) (lf 4362526745)) (node (lf 1925351) (lf 891817738707189768) (lf 1925351) (lf 1925351)) (node (lf 974959) (lf 1099008064269221996) (lf 974959) (lf 974959))) (node (node (lf 121506572230805) (lf 113260637192270) (lf 121506572230805) (lf 121506572230805)) (node (lf 565315) (lf 92365419708456) (lf 565315) (lf 565315)) (node (lf 136904835899561) (lf 120956211945492) (lf 136904835899561) (lf 136904835899561)) (node (lf 3359007) (lf 990899679556829196) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1122313) (lf 3440993) (lf 108863060230186) (lf 1122313)) (node (lf 11342758024) (lf 783718697226534936) (lf 11342758024) (lf 11342758024)) (node (lf 131955422773392) (lf 1080959575597514798) (lf 131955422773392) (lf 131955422773392)) (node (lf 7852679251) (lf 1802431) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301723143) (lf 4295254040) (lf 936857587298123844) (lf 5301723143)) (node (lf 133603213615283) (lf 116554675683352) (lf 133603213615283) (lf 133603213615283)) (node (lf 12765696389844703002650) (lf 119853210615872) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16712130805) (lf 909835982755938374) (lf 16712130805) (lf 16712130805))) (node (node (lf 117108525670547) (lf 107214463828020) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 963856088607408156) (lf 1531963) (lf 1531963)) (node (lf 7315693637) (lf 1098983321566609416) (lf 7315693637) (lf 7315693637)) (node (lf 1958079) (lf 114358336389128) (lf 1958079) (lf 1958079))) (node (node (lf 221199) (lf 1134986279256260624) (lf 221199) (lf 221199)) (node (lf 12027736546106338197510) (lf 783720899605282860) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040943787) (lf 107758515421220) (lf 16040943787) (lf 16040943787)) (node (lf 3260715) (lf 13959856148) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204357) (lf 3350935) (lf 11140382756) (lf 1204357)) (node (lf 4362346525) (lf 8855193839290336739344) (lf 4362346525) (lf 4362346525)) (node (lf 1613961) (lf 8855274919476792344620) (lf 1613961) (lf 1613961)) (node (lf 1135039063399416036) (lf 129757338239012) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 2885787659) (lf 3539313) (lf 14093533244) (lf 2885787659)) (node (lf 8633913990596238000266) (lf 1080958476085461016) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 1744981) (lf 954862083492184116) (lf 1744981) (lf 1744981)) (node (lf 68727597867061) (lf 114362028539954) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 114908697059469) (lf 89620667432988) (lf 120960239353930) (lf 114908697059469)) (node (lf 7852236853) (lf 6641602571436743295004) (lf 7852236853) (lf 7852236853)) (node (lf 1135028616763703452) (lf 981902372954128470) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 9298289549712696230074) (lf 1062960575552520266) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14429642887) (lf 136352529055798) (lf 14429642887) (lf 14429642887)) (node (lf 68723839311931) (lf 7600842277067709333544) (lf 68723839311931) (lf 68723839311931)) (node (lf 16577798375) (lf 945832893937762316) (lf 16577798375) (lf 16577798375)) (node (lf 3219847) (lf 120960238813192) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630585349) (lf 3342663) (lf 1098976173398310948) (lf 4630585349)) (node (lf 1466531) (lf 7822230214356251344912) (lf 1466531) (lf 1466531)) (node (lf 1053962173196812426) (lf 9150566939844758159404) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16175194287) (lf 882810541734133802) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944059559941) (lf 3539327) (lf 14765604938) (lf 15944059559941)) (node (lf 11068532865973856010252) (lf 98962489376792) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 14832803989) (lf 1080980466318344246) (lf 14832803989) (lf 14832803989)) (node (lf 139104933028053) (lf 108864469516348) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 5570453523) (lf 810742501865848876) (lf 5570453523) (lf 5570453523)) (node (lf 3691405335) (lf 6862999529118679597084) (lf 3691405335) (lf 3691405335)) (node (lf 843877) (lf 105012487553032) (lf 843877) (lf 843877)) (node (lf 9445872513900345131228) (lf 1062964973599031378) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698111123) (lf 119857706909760) (lf 14698111123) (lf 14698111123)) (node (lf 68723570745373) (lf 92365419626536) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196226605860044840) (lf 882786897200971796) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3490065) (lf 107761535320076) (lf 3490065) (lf 3490065)))) (node (node (node (lf 4764803079) (lf 3293523) (lf 1062977062656868388) (lf 4764803079)) (node (lf 1384489) (lf 756690501989793816) (lf 1384489) (lf 1384489)) (node (lf 114912858300559) (lf 837765194645454894) (lf 114912858300559) (lf 114912858300559)) (node (lf 132507192107217) (lf 13288333382) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 6346382602072256233604) (lf 927831143100301328) (lf 134156257230956) (lf 6346382602072256233604)) (node (lf 131403384938639) (lf 113254932676632) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430134423) (lf 1135009369001033786) (lf 14430134423) (lf 14430134423)) (node (lf 7986667575) (lf 114362363404356) (lf 7986667575) (lf 7986667575))) (node (node (lf 15944596496389) (lf 107214061092910) (lf 15944596496389) (lf 15944596496389)) (node (lf 8120623129) (lf 927827290380304412) (lf 8120623129) (lf 8120623129)) (node (lf 1990891) (lf 114362028195848) (lf 1990891) (lf 1990891)) (node (lf 2105591) (lf 76974940848136) (lf 2105591) (lf 2105591))) (node (node (lf 121506840682637) (lf 138549404860512) (lf 121506840682637) (lf 121506840682637)) (node (lf 1614019) (lf 927833888658145320) (lf 1614019) (lf 1614019)) (node (lf 16175145129) (lf 1062972117538930708) (lf 16175145129) (lf 16175145129)) (node (lf 3178789) (lf 945870280353005580) (lf 3178789) (lf 3178789)))) (node (node (node (lf 22541129293829) (lf 3539297) (lf 129753781469226) (lf 22541129293829)) (node (lf 127554691580040) (lf 92363272028184) (lf 127554691580040) (lf 127554691580040)) (node (lf 63228026200147) (lf 98960341909556) (lf 63228026200147) (lf 63228026200147)) (node (lf 7718199347) (lf 15570108511) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 113262784528408) (lf 990902981849858116) (lf 11745239183)) (node (lf 1089973376486105250) (lf 119853210615832) (lf 1089973376486105250) (lf 1089973376486105250)) (node (lf 121510733439131) (lf 131948912312384) (lf 121510733439131) (lf 121510733439131)) (node (lf 16712114409) (lf 122609506762822) (lf 16712114409) (lf 16712114409))) (node (node (lf 117110136348821) (lf 1135006070465789987) (lf 117110136348821) (lf 117110136348821)) (node (lf 67624059232299) (lf 1134992876326617116) (lf 67624059232299) (lf 67624059232299)) (node (lf 6778560549) (lf 122604942032908) (lf 6778560549) (lf 6778560549)) (node (lf 8658067569) (lf 97865662087176) (lf 8658067569) (lf 8658067569))) (node (node (lf 86441664369572614215221262) (lf 6862891436130552741904) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 13893165191) (lf 810742495222071340) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 111063492804644) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3391789) (lf 134150351650836) (lf 3391789) (lf 3391789))))) (node (node (node (node (lf 1204359) (lf 3506497) (lf 120957687906340) (lf 1204359)) (node (lf 6509830169) (lf 6641602564839673528336) (lf 6509830169) (lf 6509830169)) (node (lf 1908873) (lf 954857684640202796) (lf 1908873) (lf 1908873)) (node (lf 1135037413930598572) (lf 14966636582) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 9597722763) (lf 3424633) (lf 16375513148) (lf 9597722763)) (node (lf 24741897609229) (lf 95661135872024) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135043605) (lf 1080962874132398132) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 120959098306610) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 720655664502898824) (lf 107213658439720) (lf 8707809069770579001418) (lf 720655664502898824)) (node (lf 33538661720085) (lf 7600833263271384809500) (lf 33538661720085) (lf 33538661720085)) (node (lf 794719) (lf 1117012562409160794) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419772) (lf 122609641062482) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1677893641) (lf 107214866481210) (lf 1677893641) (lf 1677893641)) (node (lf 33539064438813) (lf 6862999535715749363752) (lf 33539064438813) (lf 33539064438813)) (node (lf 16040911015) (lf 1062972117002059788) (lf 16040911015) (lf 16040911015)) (node (lf 3326211) (lf 1098999264485212168) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2483200005) (lf 3342667) (lf 134148203708452) (lf 2483200005)) (node (lf 88255274414891845003001860) (lf 1080943082922754064) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7315480589) (lf 9150666019036560490540) (lf 7315480589) (lf 7315480589)) (node (lf 16040911023) (lf 114360618573866) (lf 16040911023) (lf 16040911023))) (node (node (lf 3020038157) (lf 107212047581200) (lf 14094565458) (lf 3020038157)) (node (lf 129753983303820) (lf 102258474139672) (lf 129753983303820) (lf 129753983303820)) (node (lf 134705007206597) (lf 1117024657037197366) (lf 134705007206597) (lf 134705007206597)) (node (lf 139104664461525) (lf 14967078972) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12013707411) (lf 94568939257900) (lf 12013707411) (lf 12013707411)) (node (lf 30239992635415) (lf 8855247889082935050268) (lf 30239992635415) (lf 30239992635415)) (node (lf 843811) (lf 860280996443275272) (lf 843811) (lf 843811)) (node (lf 1139548161054703836) (lf 1099000918718709842) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1286173) (lf 131952334995520) (lf 1286173) (lf 1286173)) (node (lf 516155) (lf 837761893963087912) (lf 516155) (lf 516155)) (node (lf 132506789404841) (lf 1004411578487455764) (lf 132506789404841) (lf 132506789404841)) (node (lf 3277077) (lf 115458116829196) (lf 3277077) (lf 3277077)))) (node (node (node (lf 11208302727) (lf 3490135) (lf 13960003622) (lf 11208302727)) (node (lf 2751782921) (lf 85765531074584) (lf 2751782921) (lf 2751782921)) (node (lf 8191291231262545068174) (lf 954858784151830574) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 9445818464107210014928) (lf 14966931530) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 774704907278172292) (lf 1116982327450206224) (lf 120959432949820) (lf 774704907278172292)) (node (lf 1071961176664227982) (lf 6442975256) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 135804116066455) (lf 1080977167783411776) (lf 135804116066455) (lf 135804116066455)) (node (lf 16577880279) (lf 120959433171012) (lf 16577880279) (lf 16577880279))) (node (node (lf 46732801187861) (lf 95668450885678) (lf 46732801187861) (lf 46732801187861)) (node (lf 3557105689) (lf 85768349941788) (lf 3557105689) (lf 3557105689)) (node (lf 1990819) (lf 1004418174752014344) (lf 1990819) (lf 1990819)) (node (lf 2056439) (lf 666607514057605128) (lf 2056439) (lf 2056439))) (node (node (lf 990879889489084564) (lf 756683904919994384) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1613893) (lf 1116985074618466344) (lf 1613893) (lf 1613893)) (node (lf 7315742795) (lf 1564708) (lf 7315742795) (lf 7315742795)) (node (lf 3326245) (lf 9932406804) (lf 3326245) (lf 3326245)))) (node (node (node (lf 9740061028098951421958) (lf 3309923) (lf 8707773023381373927466) (lf 9740061028098951421958)) (node (lf 90068884478223274941366282) (lf 1080956277062172696) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102158438002440724053245970) (lf 837768491032854580) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662515) (lf 16376127604) (lf 16443662515) (lf 16443662515))) (node (node (lf 11745222791) (lf 131954482479128) (lf 1062963874422947908) (lf 11745222791)) (node (lf 1482805) (lf 138546787385368) (lf 1482805) (lf 1482805)) (node (lf 138003407855819) (lf 1135039055815114816) (lf 138003407855819) (lf 138003407855819)) (node (lf 8389615707) (lf 120959568175174) (lf 8389615707) (lf 8389615707))) (node (node (lf 954862087519248530) (lf 10939269174) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 94905178124558541550600218) (lf 774711498508697640) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16443613413) (lf 9396019212) (lf 16443613413) (lf 16443613413)) (node (lf 8658034785) (lf 115457848393736) (lf 8658034785) (lf 8658034785))) (node (node (lf 1564833) (lf 8855139796094808195088) (lf 1564833) (lf 1564833)) (node (lf 8486466157489704943750) (lf 8043591158634331406380) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584194661) (lf 13959421988) (lf 7584194661) (lf 7584194661)) (node (lf 3506479) (lf 114359141892116) (lf 3506479) (lf 3506479)))))) (node (node (node (node (node (lf 155653) (lf 3424567) (lf 990902978628632596) (lf 155653)) (node (lf 1826971) (lf 756683905859649552) (lf 1826971) (lf 1826971)) (node (lf 1908935) (lf 94564442882092) (lf 1908935) (lf 1908935)) (node (lf 139104396091627) (lf 14765514788) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 92918464454789) (lf 3342697) (lf 14765408306) (lf 92918464454789)) (node (lf 102815948431499) (lf 94561624227864) (lf 102815948431499) (lf 102815948431499)) (node (lf 133605092909203) (lf 954862082686713908) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 882803389875388466) (lf 16309182643) (lf 16309182643))) (node (node (lf 9346855575561) (lf 774708756574732316) (lf 8707908145663846449220) (lf 9346855575561)) (node (lf 33538661834789) (lf 6420223628153316507676) (lf 33538661834789) (lf 33538661834789)) (node (lf 9224371956382669815962) (lf 1080977167783559246) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980599003) (lf 1098987173548294214) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677910035) (lf 119857706909750) (lf 1677910035) (lf 1677910035)) (node (lf 1126004372998078634) (lf 774711501327269928) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7047274567) (lf 1004410478438940684) (lf 7047274567) (lf 7047274567)) (node (lf 17249050873) (lf 120955406352392) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1597579) (lf 3260741) (lf 1703972) (lf 1597579)) (node (lf 10805805200) (lf 783705503623921680) (lf 10805805200) (lf 10805805200)) (node (lf 50033081278475) (lf 1135001672419377196) (lf 50033081278475) (lf 50033081278475)) (node (lf 7584211023) (lf 1062972118746890278) (lf 7584211023) (lf 7584211023))) (node (node (lf 13624270987) (lf 3391869) (lf 127556503011396) (lf 13624270987)) (node (lf 33538124849165) (lf 95663954444312) (lf 33538124849165) (lf 33538124849165)) (node (lf 121510330785989) (lf 116553870213174) (lf 121510330785989) (lf 121510330785989)) (node (lf 139104933028083) (lf 1062947375842844722) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 936836693155217544) (lf 927833887449874467) (lf 127558114476136) (lf 936836693155217544)) (node (lf 12148162708) (lf 6641611578635998052380) (lf 12148162708) (lf 12148162708)) (node (lf 1827031) (lf 107764958093380) (lf 1827031) (lf 1827031)) (node (lf 139105067245805) (lf 127557308317791) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3959644179) (lf 1116994973108994106) (lf 3959644179) (lf 3959644179)) (node (lf 68723839311925) (lf 810740298346299432) (lf 68723839311925) (lf 68723839311925)) (node (lf 1908841) (lf 860280997248581652) (lf 1908841) (lf 1908841)) (node (lf 3211529) (lf 9395535884) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13221568645) (lf 3359055) (lf 114362765885476) (lf 13221568645)) (node (lf 96218610196615) (lf 79171280175120) (lf 96218610196615) (lf 96218610196615)) (node (lf 1695823) (lf 95661807026222) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242088) (lf 12819251250) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 86321394720907) (lf 89619861782544) (lf 14765670482) (lf 86321394720907)) (node (lf 25841409253391) (lf 131948911968280) (lf 25841409253391) (lf 25841409253391)) (node (lf 65426781003847) (lf 1080966172667019322) (lf 65426781003847) (lf 65426781003847)) (node (lf 9298276040563618382004) (lf 134155384815676) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 14161240211) (lf 1080958479508570156) (lf 14161240211) (lf 14161240211)) (node (lf 3691421721) (lf 1134992876326273052) (lf 3691421721) (lf 3691421721)) (node (lf 1990885) (lf 105012487749640) (lf 1990885) (lf 1990885)) (node (lf 1007735) (lf 1062977068226936936) (lf 1007735) (lf 1007735))) (node (node (lf 10478020865789331144716) (lf 138549404860480) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 8657575997) (lf 954855485616947240) (lf 8657575997) (lf 8657575997)) (node (lf 16175145189) (lf 114359142178836) (lf 16175145189) (lf 16175145189)) (node (lf 3391773) (lf 909804095509331980) (lf 3391773) (lf 3391773)))) (node (node (node (lf 13355901063) (lf 3318163) (lf 120957419618342) (lf 13355901063)) (node (lf 57727112224777) (lf 1116978477548142616) (lf 57727112224777) (lf 57727112224777)) (node (lf 14027448465) (lf 1116988373153087534) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011597586640) (lf 14094426194) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 3154255887) (lf 95668450738200) (lf 134154378182716) (lf 3154255887)) (node (lf 92487031301390908245950482) (lf 113256140750872) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 16644751572) (lf 1080980466318344256) (lf 16644751572) (lf 16644751572)) (node (lf 8121131113) (lf 1098986074036666436) (lf 8121131113) (lf 8121131113))) (node (node (lf 83418980840616371454885892) (lf 98960341893155) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120508441) (lf 954848889352650780) (lf 8120508441) (lf 8120508441)) (node (lf 7852597349) (lf 1062954524547579912) (lf 7852597349) (lf 7852597349)) (node (lf 2023647) (lf 9127100424) (lf 2023647) (lf 2023647))) (node (node (lf 270351) (lf 79171279847440) (lf 270351) (lf 270351)) (node (lf 1630279) (lf 6862972516317008347180) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 12818284580) (lf 15906726091) (lf 15906726091)) (node (lf 3162411) (lf 936842190913880084) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391803) (lf 8707809040083765051412) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 7895963147455695224848) (lf 1318945) (lf 1318945)) (node (lf 15638077637) (lf 837764092986343468) (lf 15638077637) (lf 15638077637)) (node (lf 132507057823917) (lf 127550328922148) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 756683911430455428) (lf 3457393) (lf 13288128572) (lf 756683911430455428)) (node (lf 6862972516324592599178) (lf 963864884028997656) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 8929188018558074372242) (lf 1080962874132135988) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 66528306159701) (lf 909832140035276850) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1224996691971784712) (lf 89620667170844) (lf 990907380030652486) (lf 1224996691971784712)) (node (lf 64324987412501) (lf 756690505747988508) (lf 64324987412501) (lf 64324987412501)) (node (lf 139103053717661) (lf 1080980466318442580) (lf 139103053717661) (lf 139103053717661)) (node (lf 16846250203) (lf 1004418179181199434) (lf 16846250203) (lf 16846250203))) (node (node (lf 3691175955) (lf 131952334995510) (lf 3691175955) (lf 3691175955)) (node (lf 35738222026805) (lf 6641611585233067819048) (lf 35738222026805) (lf 35738222026805)) (node (lf 7986798631) (lf 909832137485139980) (lf 7986798631) (lf 7986798631)) (node (lf 3162371) (lf 8707745983091911983112) (lf 3162371) (lf 3162371)))) (node (node (node (lf 872488965) (lf 3211591) (lf 15838576676) (lf 872488965)) (node (lf 417827) (lf 810727101388193808) (lf 417827) (lf 417827)) (node (lf 1053962173398212802) (lf 8855392013067104190508) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16175194347) (lf 14966669354) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155085) (lf 3359103) (lf 14765572166) (lf 1155085)) (node (lf 11068532865973856059428) (lf 98959670804504) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 134704470319253) (lf 138546787123254) (lf 134704470319253) (lf 134704470319253)) (node (lf 139104664576181) (lf 107764957872188) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 3422740499) (lf 1080956280485314600) (lf 1044956073922723922) (lf 3422740499)) (node (lf 134152566751380) (lf 8855220867485170778140) (lf 134152566751380) (lf 134152566751380)) (node (lf 1585337444088922144) (lf 630578720997998600) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304224719069) (lf 122610312167506) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 12550643867) (lf 116559171977280) (lf 12550643867) (lf 12550643867)) (node (lf 33538661785629) (lf 92363272142888) (lf 33538661785629) (lf 33538661785629)) (node (lf 108807751488355205487820840) (lf 860285395295158292) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3375377) (lf 93467883945996) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1105927) (lf 3162451) (lf 134154378182692) (lf 1105927)) (node (lf 8486285992611741450374) (lf 927820694518611984) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 12322920488879339913230) (lf 1116988373153005614) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395039200723048) (lf 13154115652) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 95117487743109) (lf 89619861864464) (lf 15839494252) (lf 95117487743109)) (node (lf 11142328850567594819598) (lf 102261024309272) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12618104422856248573974) (lf 9298086856935755857978) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 8121147479) (lf 909834889686761540) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944596496403) (lf 95661135872035) (lf 15944596496403) (lf 15944596496403)) (node (lf 8120705079) (lf 8855274910680699322396) (lf 8120705079) (lf 8120705079)) (node (lf 1990887) (lf 1004411577682149384) (lf 1990887) (lf 1990887)) (node (lf 909407) (lf 1099008066416705644) (lf 909407) (lf 909407))) (node (node (lf 121506572230797) (lf 113256140750915) (lf 121506572230797) (lf 121506572230797)) (node (lf 581699) (lf 1080956277062369320) (lf 581699) (lf 581699)) (node (lf 15638241449) (lf 1044940126843371540) (lf 15638241449) (lf 15638241449)) (node (lf 3473695) (lf 936859782563315724) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271623) (lf 3473761) (lf 13960036394) (lf 13745036271623)) (node (lf 15570641062) (lf 810740295393411096) (lf 15570641062) (lf 15570641062)) (node (lf 1728595) (lf 1116988373153349678) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 1802335) (lf 7852679219) (lf 7852679219))) (node (node (lf 5301985295) (lf 10939269144) (lf 990900782826569796) (lf 5301985295)) (node (lf 133602810945683) (lf 1080980466318344216) (lf 133602810945683) (lf 133602810945683)) (node (lf 12765696389844702937114) (lf 1080983764853276736) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16712130793) (lf 1004413780866187334) (lf 16712130793) (lf 16712130793))) (node (node (lf 117110136283283) (lf 981883680853491747) (lf 117110136283283) (lf 117110136283283)) (node (lf 33539064487979) (lf 981870487116922908) (lf 33539064487979) (lf 33539064487979)) (node (lf 7315693605) (lf 1099000913752653832) (lf 7315693605) (lf 7315693605)) (node (lf 9445859000902036996286) (lf 91268592222216) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 188431) (lf 6198808649475800924176) (lf 188431) (lf 188431)) (node (lf 12027736550504384708614) (lf 9297942734051098345516) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16846250187) (lf 122608700391460) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 115458653700116) (lf 3309867) (lf 3309867))))) (node (node (node (node (lf 1335429) (lf 3375425) (lf 91263491948580) (lf 1335429)) (node (lf 6509830173) (lf 9150341744470226436112) (lf 6509830173) (lf 6509830173)) (node (lf 1908945) (lf 9150422824656682041388) (lf 1908945) (lf 1908945)) (node (lf 9298240007368016167084) (lf 134153237332004) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5033271307) (lf 3277173) (lf 1802300) (lf 5033271307)) (node (lf 8633913991695749628042) (lf 1116987273641295896) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327135158341) (lf 8855392017465150701620) (lf 64327135158341) (lf 64327135158341)) (node (lf 66528306045013) (lf 114361155444786) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 88520417976457) (lf 1080953531236483100) (lf 1062963874825601098) (lf 88520417976457)) (node (lf 3557072917) (lf 774704901438930972) (lf 3557072917) (lf 3557072917)) (node (lf 138553297944732) (lf 1080981565830070358) (lf 138553297944732) (lf 138553297944732)) (node (lf 2072701) (lf 1062960569982378058) (lf 2072701) (lf 2072701))) (node (node (lf 117657878806662) (lf 138549404860470) (lf 117657878806662) (lf 117657878806662)) (node (lf 33539064504365) (lf 9150368779262130241576) (lf 33539064504365) (lf 33539064504365)) (node (lf 15638257863) (lf 120959097995276) (lf 15638257863) (lf 15638257863)) (node (lf 3260675) (lf 1062963870396416008) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1409392645) (lf 3162443) (lf 13959135268) (lf 1409392645)) (node (lf 88253503491431971867082756) (lf 9297969740255699828752) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8634058124478159274122) (lf 1080958476085887020) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943823) (lf 891817740988891178) (lf 16040943823) (lf 16040943823))) (node (node (lf 1140957189) (lf 94568939282476) (lf 127556905664586) (lf 1140957189)) (node (lf 130303739125901) (lf 1080962874132037656) (lf 130303739125901) (lf 130303739125901)) (node (lf 16443416773) (lf 1117009263874179126) (lf 16443416773) (lf 16443416773)) (node (lf 139104933028021) (lf 122608834625596) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 82814444134824463330082835) (lf 94568939175980) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3691307031) (lf 810733699129049116) (lf 3691307031) (lf 3691307031)) (node (lf 942181) (lf 74773166325768) (lf 942181) (lf 942181)) (node (lf 1153060609606975724) (lf 1062964968028889170) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 12550627467) (lf 119859854393408) (lf 12550627467) (lf 12550627467)) (node (lf 95509714816837451367415836) (lf 1080956277062287400) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 13282196226605860028456) (lf 1004410478975811604) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3522833) (lf 108861046964236) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 93469628776486) (lf 4765048839)) (node (lf 2751782949) (lf 774704900767711256) (lf 2751782949) (lf 2751782949)) (node (lf 131405532717255) (lf 8855274920576303972398) (lf 131405532717255) (lf 131405532717255)) (node (lf 141303419347177) (lf 14966898758) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 702640716170477700) (lf 981874338628845584) (lf 114361155158066) (lf 702640716170477700)) (node (lf 855780147877691534) (lf 116553870213144) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 16577650887) (lf 9150666026733141884986) (lf 16577650887) (lf 16577650887)) (node (lf 16712130803) (lf 945863680263340100) (lf 16712130803) (lf 16712130803))) (node (node (lf 29139004497941) (lf 837765192095219747) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362510377) (lf 954848888547180572) (lf 4362510377) (lf 4362510377)) (node (lf 1925315) (lf 114358336872456) (lf 1925315) (lf 1925315)) (node (lf 2105583) (lf 7231754255613330292744) (lf 2105583) (lf 2105583))) (node (node (lf 121506572181645) (lf 138551552344160) (lf 121506572181645) (lf 121506572181645)) (node (lf 1630403) (lf 9150512894450206359592) (lf 1630403) (lf 1630403)) (node (lf 16712016041) (lf 1099000914557960212) (lf 16712016041) (lf 16712016041)) (node (lf 3195173) (lf 120960238845964) (lf 3195173) (lf 3195173)))) (node (node (node (lf 22541666230281) (lf 3162467) (lf 134151828045866) (lf 22541666230281)) (node (lf 15570641032) (lf 927833887449874456) (lf 15570641032) (lf 15570641032)) (node (lf 50033483997203) (lf 98962489393204) (lf 50033483997203) (lf 50033483997203)) (node (lf 16577896691) (lf 15571083368) (lf 16577896691) (lf 16577896691))) (node (node (lf 13892722831) (lf 10939531288) (lf 945870284111102020) (lf 13892722831)) (node (lf 1089970077883973778) (lf 1080983764853276696) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 138003542139083) (lf 136347495694400) (lf 138003542139083) (lf 138003542139083)) (node (lf 17249018089) (lf 945864786217418822) (lf 17249018089) (lf 17249018089))) (node (node (lf 117110136283269) (lf 1135006070465912884) (lf 117110136283269) (lf 117110136283269)) (node (lf 32439015923739) (lf 9298239962830412316700) (lf 32439015923739) (lf 32439015923739)) (node (lf 15906709733) (lf 1004393985764278284) (lf 15906709733) (lf 15906709733)) (node (lf 8658067553) (lf 9127297032) (lf 8658067553) (lf 8658067553))) (node (node (lf 1319067) (lf 702640711002193936) (lf 1319067) (lf 1319067)) (node (lf 15503909063) (lf 7600869300864496861228) (lf 15503909063) (lf 15503909063)) (node (lf 1941613) (lf 111057050353700) (lf 1941613) (lf 1941613)) (node (lf 3457325) (lf 801722101559345172) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1335431) (lf 3522881) (lf 11945787428) (lf 1335431)) (node (lf 4362346513) (lf 774698305040252944) (lf 4362346513) (lf 4362346513)) (node (lf 1044949476048404616) (lf 981879282807078956) (lf 1044949476048404616) (lf 1044949476048404616)) (node (lf 1135039063399366828) (lf 1004400584578973734) (lf 1135039063399366828) (lf 1135039063399366828))) (node (node (lf 10403029131) (lf 3449251) (lf 111063828348996) (lf 10403029131)) (node (lf 59926403964965) (lf 95661806960664) (lf 59926403964965) (lf 59926403964965)) (node (lf 12544308434414017740820) (lf 1135006070466150452) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 112434676557187077582389300) (lf 120958225211442) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 7674566190327676371080) (lf 837761900606865448) (lf 1062970471895367754) (lf 7674566190327676371080)) (node (lf 64325524299813) (lf 774704904257503260) (lf 64325524299813) (lf 64325524299813)) (node (lf 778331) (lf 9150666044325327929434) (lf 778331) (lf 778331)) (node (lf 14020102025499227619388) (lf 14765654207) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 10330320810210796666888) (lf 927843788759089210) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 68723570860077) (lf 810740296198815784) (lf 68723570860077) (lf 68723570860077)) (node (lf 16577781959) (lf 1098983321835044876) (lf 16577781959) (lf 16577781959)) (node (lf 3350935) (lf 666609713080860684) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630683653) (lf 3375437) (lf 114362363183140) (lf 4630683653)) (node (lf 88255274414894044026257412) (lf 1116971880478588944) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7315431437) (lf 9298276000423524368428) (lf 7315431437) (lf 7315431437)) (node (lf 16040714415) (lf 1062954526829281322) (lf 16040714415) (lf 16040714415))) (node (node (lf 24740957888517) (lf 734172510832263184) (lf 1802448) (lf 24740957888517)) (node (lf 129753983303820) (lf 4295409688) (lf 129753983303820) (lf 129753983303820)) (node (lf 121510330671253) (lf 1135039055815114806) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664461493) (lf 127556167467068) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 14161191059) (lf 107213926957100) (lf 14161191059) (lf 14161191059)) (node (lf 65424633258023) (lf 9297969746852769595420) (lf 65424633258023) (lf 65424633258023)) (node (lf 942187) (lf 12818907144) (lf 942187) (lf 942187)) (node (lf 1153060609204256988) (lf 127558113624159) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 33537050976269) (lf 131954482479168) (lf 33537050976269) (lf 33537050976269)) (node (lf 516151) (lf 837761896110571560) (lf 516151) (lf 516151)) (node (lf 16712016103) (lf 909832138022010900) (lf 16712016103) (lf 16712016103)) (node (lf 3293461) (lf 14765096972) (lf 3293461) (lf 3293461)))) (node (node (node (lf 13355786375) (lf 3359067) (lf 14765309990) (lf 13355786375)) (node (lf 7046766631) (lf 837755296490422296) (lf 7046766631) (lf 7046766631)) (node (lf 8781650092566125297806) (lf 963865983540789294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1153054011731837160) (lf 1703999) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 774704907479523460) (lf 1134996725959720976) (lf 114362497417276) (lf 774704907479523460)) (node (lf 8781505959233624260750) (lf 131948912050200) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 9076798001593970114710) (lf 1117005965339246656) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16577781975) (lf 1044942878508122180) (lf 16577781975) (lf 16577781975))) (node (node (lf 83417800140907063963435012) (lf 95662008434734) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 8120606745) (lf 1080949679992602652) (lf 8120606745) (lf 8120606745)) (node (lf 1597603) (lf 120959097962504) (lf 1597603) (lf 1597603)) (node (lf 2056431) (lf 81372987424776) (lf 2056431) (lf 2056431))) (node (node (lf 990879889489084556) (lf 810727101253746704) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 6778691653) (lf 1134999473396383784) (lf 6778691653) (lf 6778691653)) (node (lf 7315742763) (lf 778276) (lf 7315742763) (lf 7315742763)) (node (lf 3162407) (lf 801722100888141844) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9740061028098951421956) (lf 3342691) (lf 945870282366271530) (lf 9740061028098951421956)) (node (lf 90068884532266470469812234) (lf 1116985074618007576) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 102158438020456222074355730) (lf 7822257255745224917044) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 16375513183) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892706439) (lf 136350381572120) (lf 990907379896434756) (lf 13892706439)) (node (lf 4094074931) (lf 1117024657037197336) (lf 4094074931) (lf 4094074931)) (node (lf 9224371956933029675210) (lf 1135043453861691456) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615675) (lf 120959567388742) (lf 8389615675) (lf 8389615675))) (node (node (lf 954862087049461892) (lf 13086752822) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 94905178124557991190806554) (lf 6862963506918730334248) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15906676933) (lf 860285394758287372) (lf 15906676933) (lf 15906676933)) (node (lf 8658034753) (lf 14765064200) (lf 8658034753) (lf 8658034753))) (node (node (lf 1826977) (lf 9297861653864642740240) (lf 1826977) (lf 1826977)) (node (lf 14027382981) (lf 810742497369554988) (lf 14027382981) (lf 14027382981)) (node (lf 8389533805) (lf 14966980644) (lf 8389533805) (lf 8389533805)) (node (lf 3522863) (lf 1098959680723976212) (lf 3522863) (lf 3522863)))))) (node (node (node (node (node (lf 155655) (lf 3178809) (lf 120960238911508) (lf 155655)) (node (lf 1237135) (lf 6862945479326081286160) (lf 1237135) (lf 1237135)) (node (lf 1630345) (lf 1080958476085542956) (lf 1630345) (lf 1630345)) (node (lf 132507057873069) (lf 14764728356) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9731907717) (lf 3285391) (lf 127555295051826) (lf 9731907717)) (node (lf 129205167038635) (lf 837764092583575576) (lf 129205167038635) (lf 129205167038635)) (node (lf 133605361344659) (lf 963869282075672628) (lf 133605361344659) (lf 133605361344659)) (node (lf 9224480056519836713138) (lf 1004410480989077554) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10035172900632860393480) (lf 89620667088924) (lf 945870284245319750) (lf 10035172900632860393480)) (node (lf 33538661834773) (lf 6641584557038233780252) (lf 33538661834773) (lf 33538661834773)) (node (lf 139103053766869) (lf 1117005965339394126) (lf 139103053766869) (lf 139103053766869)) (node (lf 16980598971) (lf 1099000917913403462) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677910023) (lf 119859854393398) (lf 1677910023) (lf 1677910023)) (node (lf 1126004372998078618) (lf 8855211866882985787432) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7047274535) (lf 891817738975625228) (lf 7047274535) (lf 7047274535)) (node (lf 17249050865) (lf 1044909887320457224) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1597587) (lf 3293509) (lf 14093533220) (lf 1597587)) (node (lf 303139) (lf 6862972500923845558288) (lf 303139) (lf 303139)) (node (lf 99740291233317385788735498) (lf 7822347323339725979692) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584210991) (lf 1099000915765919782) (lf 7584210991) (lf 7584210991))) (node (node (lf 11476885643) (lf 3416479) (lf 129755526299716) (lf 11476885643)) (node (lf 59927477723173) (lf 1080959575597105176) (lf 59927477723173) (lf 59927477723173)) (node (lf 134705007206611) (lf 6442975286) (lf 134705007206611) (lf 134705007206611)) (node (lf 136905641320661) (lf 1062972119552196658) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 1204243) (lf 927833887450095656) (lf 129757137731692) (lf 1204243)) (node (lf 16376045746) (lf 6862972507520915324956) (lf 16376045746) (lf 16376045746)) (node (lf 1827023) (lf 122608834625599) (lf 1827023) (lf 1827023)) (node (lf 139105067245789) (lf 129756332286060) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6107389979) (lf 1135009371618508858) (lf 6107389979) (lf 6107389979)) (node (lf 35738221912093) (lf 8855247895680004816936) (lf 35738221912093) (lf 35738221912093)) (node (lf 62129454227497) (lf 12819005460) (lf 62129454227497) (lf 62129454227497)) (node (lf 3293449) (lf 882782497342259212) (lf 3293449) (lf 3293449)))) (node (node (node (lf 10000375941) (lf 3408207) (lf 120959835652132) (lf 10000375941)) (node (lf 127005338443943) (lf 1080943082922835984) (lf 127005338443943) (lf 127005338443943)) (node (lf 61028197556295) (lf 954858784151748654) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323242088) (lf 1564732) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 95117487743115) (lf 107212047826960) (lf 129756465823826) (lf 95117487743115)) (node (lf 61026049810471) (lf 136347495350296) (lf 61026049810471) (lf 61026049810471)) (node (lf 12618104422856248672326) (lf 1116994970222854202) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 9150688575524852891828) (lf 891820491177246788) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14161436819) (lf 1116987276527599660) (lf 14161436819) (lf 14161436819)) (node (lf 8120623157) (lf 837755296893321244) (lf 8120623157) (lf 8120623157)) (node (lf 1876163) (lf 882810539452432392) (lf 1876163) (lf 1876163)) (node (lf 1007727) (lf 1062977062656868447) (lf 1007727) (lf 1007727))) (node (node (lf 10478020867438799912972) (lf 138551552344128) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 11806492703664705601568) (lf 963862685005905960) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 132506789388457) (lf 122609506353172) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490077) (lf 120955674787852) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13356032135) (lf 3375457) (lf 1044926379994873894) (lf 13356032135)) (node (lf 7046766601) (lf 1134992876326060056) (lf 7046766601) (lf 7046766601)) (node (lf 132505178595473) (lf 1135002771931004974) (lf 132505178595473) (lf 132505178595473)) (node (lf 1990771) (lf 14093639762) (lf 1990771) (lf 1990771))) (node (node (lf 5301739535) (lf 13086670872) (lf 127558113624124) (lf 5301739535)) (node (lf 92487031319405306755432466) (lf 1117005965339246616) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1794139) (lf 1117009263874179136) (lf 1794139) (lf 1794139)) (node (lf 13872528070710259515496) (lf 1099000917779185732) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 83418980840616371656237060) (lf 98966985769012) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11511308763640348606488) (lf 8855392004271011168284) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 7047258181) (lf 1062924286098661384) (lf 7047258181) (lf 7047258181)) (node (lf 2023615) (lf 74770817515528) (lf 2023615) (lf 2023615))) (node (node (lf 778273) (lf 1080943082922508304) (lf 778273) (lf 778273)) (node (lf 12027736550504854511682) (lf 783720897457799212) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 15906726059) (lf 14965768228) (lf 15906726059) (lf 15906726059)) (node (lf 3195179) (lf 9932603412) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1106053) (lf 3506491) (lf 1044956069761974292) (lf 1106053)) (node (lf 2214830105) (lf 8043537100045640073232) (lf 2214830105) (lf 2214830105)) (node (lf 14027366537) (lf 7600896322462261133356) (lf 14027366537) (lf 14027366537)) (node (lf 139104396091565) (lf 129755190755364) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 1006739467) (lf 3482023) (lf 13556596796) (lf 1006739467)) (node (lf 8633913991695816810658) (lf 981879282806915096) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 8929206032956583854226) (lf 1116991671687970868) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 68727329415253) (lf 909824987639660594) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 1224996691971768328) (lf 107212853215260) (lf 1098999268645961798) (lf 1224996691971768328)) (node (lf 4094074917) (lf 9150341751067296202780) (lf 4094074917) (lf 4094074917)) (node (lf 138553297944788) (lf 1135023662652194900) (lf 138553297944788) (lf 138553297944788)) (node (lf 16846250171) (lf 120959835824202) (lf 16846250171) (lf 16846250171))) (node (node (lf 5838921751) (lf 131954482479158) (lf 5838921751) (lf 5838921751)) (node (lf 35738222026797) (lf 783718697763455016) (lf 35738222026797) (lf 35738222026797)) (node (lf 6912794663) (lf 122609506287628) (lf 6912794663) (lf 6912794663)) (node (lf 3187075) (lf 8707773004689676255240) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1409359877) (lf 3260743) (lf 16375513124) (lf 1409359877)) (node (lf 1368227) (lf 6862999522521609830416) (lf 1368227) (lf 1368227)) (node (lf 981897982089117834) (lf 9298113870836938735660) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16175194343) (lf 860285396771553322) (lf 16175194343) (lf 16175194343))) (node (node (lf 15944059559947) (lf 3383707) (lf 129755660517446) (lf 15944059559947)) (node (lf 11068532857727317475340) (lf 837768490630152216) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 14832804037) (lf 1117005965339246646) (lf 14832804037) (lf 14832804037)) (node (lf 134706483601589) (lf 107758515421244) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 5570224147) (lf 1116999921246863400) (lf 1062970472432238674) (lf 5570224147)) (node (lf 16376045716) (lf 9297942725255005323292) (lf 16376045716) (lf 16376045716)) (node (lf 1585337444088922144) (lf 1004379691844468744) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 141304224653533) (lf 1044950575089516626) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 14698127515) (lf 116561319460928) (lf 14698127515) (lf 14698127515)) (node (lf 68723570810925) (lf 927833887449989160) (lf 68723570810925) (lf 68723570810925)) (node (lf 13282160193960349040680) (lf 122605479100436) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3408145) (lf 990885385905455116) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1543577607) (lf 3195219) (lf 120960372588580) (lf 1543577607)) (node (lf 1035920284480454790) (lf 963849491537641488) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 114912858300615) (lf 1135002771930923054) (lf 114912858300615) (lf 114912858300615)) (node (lf 1657395039200706664) (lf 14966882372) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 95118293082253) (lf 79169334018064) (lf 16376365172) (lf 95118293082253)) (node (lf 96218744414351) (lf 1080966172666970136) (lf 96218744414351) (lf 96218744414351)) (node (lf 14430134471) (lf 1080966172667281466) (lf 14430134471) (lf 14430134471)) (node (lf 8121147447) (lf 909834883244310596) (lf 8121147447) (lf 8121147447))) (node (node (lf 46730922074131) (lf 95668450803758) (lf 46730922074131) (lf 46730922074131)) (node (lf 3691323417) (lf 9150422815860589019164) (lf 3691323417) (lf 3691323417)) (node (lf 1892547) (lf 909832137216704520) (lf 1892547) (lf 1892547)) (node (lf 115457138689183988937637950) (lf 5460866824533992112136) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 88521223348365) (lf 131952334995552) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 1116985074618204200) (lf 614467) (lf 614467)) (node (lf 16712081641) (lf 1062954525352886292) (lf 16712081641) (lf 16712081641)) (node (lf 3490079) (lf 990902978091761676) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541129293831) (lf 3490145) (lf 14765342762) (lf 22541129293831)) (node (lf 127554691580040) (lf 92362600939544) (lf 127554691580040) (lf 127554691580040)) (node (lf 50033618231379) (lf 9150666020136072118318) (lf 50033618231379) (lf 50033618231379)) (node (lf 7986896947) (lf 1827036) (lf 7986896947) (lf 7986896947))) (node (node (lf 9731956875) (lf 4496818200) (lf 9002902928456405270596) (lf 9731956875)) (node (lf 133603213598867) (lf 1117009263874179096) (lf 133603213598867) (lf 133603213598867)) (node (lf 121510733439179) (lf 1117012562409111616) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 114362498408518) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 99516339626117) (lf 98966986031156) (lf 99516339626117) (lf 99516339626117)) (node (lf 67624059232307) (lf 1080949679992864796) (lf 67624059232307) (lf 67624059232307)) (node (lf 7852564549) (lf 860268902083624972) (lf 7852564549) (lf 7852564549)) (node (lf 2105473) (lf 747672308961034248) (lf 2105473) (lf 2105473))) (node (node (lf 516111) (lf 6641530507245635469328) (lf 516111) (lf 516111)) (node (lf 14430101703) (lf 810742494550982700) (lf 14430101703) (lf 14430101703)) (node (lf 16846250155) (lf 108864469516324) (lf 16846250155) (lf 16846250155)) (node (lf 3326251) (lf 14765162516) (lf 3326251) (lf 3326251))))) (node (node (node (node (lf 1597573) (lf 3408193) (lf 11408850980) (lf 1597573)) (node (lf 2214797329) (lf 9297915697060171284496) (lf 2214797329) (lf 2214797329)) (node (lf 1712265) (lf 9297996777246626889772) (lf 1712265) (lf 1712265)) (node (lf 1080994218402152620) (lf 134155384815652) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 5033385995) (lf 3309941) (lf 15570108476) (lf 5033385995)) (node (lf 1417261) (lf 1135001672419213336) (lf 1417261) (lf 1417261)) (node (lf 46734814781461) (lf 9298113875234985246772) (lf 46734814781461) (lf 46734814781461)) (node (lf 66528305913909) (lf 945860937054306354) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 114908697043081) (lf 1134996726765027356) (lf 1098992671844630602) (lf 114908697043081)) (node (lf 7852171301) (lf 6862963500321660567580) (lf 7852171301) (lf 7852171301)) (node (lf 138553297895580) (lf 1135024762163822678) (lf 138553297895580) (lf 138553297895580)) (node (lf 68727329366077) (lf 1098989372571549770) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13745439023113) (lf 138551552344118) (lf 13745439023113) (lf 13745439023113)) (node (lf 33539064504349) (lf 9297942731852075089960) (lf 33539064504349) (lf 33539064504349)) (node (lf 15638257831) (lf 1044940126306500620) (lf 15638257831) (lf 15638257831)) (node (lf 3285391) (lf 1098992667415445512) (lf 3285391) (lf 3285391)))) (node (node (node (lf 2483134469) (lf 3195211) (lf 14764441636) (lf 2483134469)) (node (lf 88255274414894044227608610) (lf 79169132609552) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 7315480645) (lf 1116987273641721900) (lf 7315480645) (lf 7315480645)) (node (lf 16040943791) (lf 909832139498405930) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957921293) (lf 13086752803) (lf 129755928952906) (lf 24740957921293)) (node (lf 11611226252) (lf 1116991671687872536) (lf 11611226252) (lf 11611226252)) (node (lf 14295802005) (lf 136347495694390) (lf 14295802005) (lf 14295802005)) (node (lf 136905641205941) (lf 111057050353724) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10134659219) (lf 107213926875180) (lf 10134659219) (lf 10134659219)) (node (lf 7986405415) (lf 7822230220953321111580) (lf 7986405415) (lf 7986405415)) (node (lf 942183) (lf 122604673597448) (lf 942183) (lf 942183)) (node (lf 1153060609606975708) (lf 1062972121699680338) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 14698111115) (lf 10939531328) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 1116985074618122280) (lf 1564735) (lf 1564735)) (node (lf 136905372803303) (lf 891817739512496148) (lf 136905372803303) (lf 136905372803303)) (node (lf 3358995) (lf 111060070252556) (lf 3358995) (lf 3358995)))) (node (node (node (lf 9597689991) (lf 3424599) (lf 97867675353126) (lf 9597689991)) (node (lf 22542605918217) (lf 783712100156669976) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813078204559) (lf 9297996778346138517550) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507057856721) (lf 13557555274) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 774698310208405636) (lf 89619862126608) (lf 1098976173398392882) (lf 774698310208405636)) (node (lf 1071961176664260774) (lf 117653516058648) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 14430036119) (lf 9298239979323086733370) (lf 14430036119) (lf 14430036119)) (node (lf 16712130791) (lf 1004418178778546244) (lf 16712130791) (lf 16712130791))) (node (node (lf 46731190542357) (lf 837765192699297838) (lf 46731190542357) (lf 46731190542357)) (node (lf 4362510361) (lf 963856087936139292) (lf 4362510361) (lf 4362510361)) (node (lf 1925283) (lf 945860934235734024) (lf 1925283) (lf 1925283)) (node (lf 2105567) (lf 7453115184498247565320) (lf 2105567) (lf 2105567))) (node (node (lf 720662262378037388) (lf 1117024659922944112) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1663171) (lf 9298086847040151207976) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063144) (lf 122606686879780) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3260709) (lf 1062963870664851468) (lf 3260709) (lf 3260709)))) (node (node (node (lf 9740061023700435124228) (lf 3195235) (lf 114360618287146) (lf 9740061023700435124228)) (node (lf 1400875) (lf 954855485616750616) (lf 1400875) (lf 1400875)) (node (lf 102158438020456222141603906) (lf 1080962874132054068) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16846332147) (lf 15839256684) (lf 16846332147) (lf 16846332147))) (node (node (lf 11745222795) (lf 13087014936) (lf 120960239304772) (lf 11745222795)) (node (lf 8929061900174174208146) (lf 131948912312344) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 121510733373595) (lf 138546787385408) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284712) (lf 945864779774967878) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 810733704834072708) (lf 102265520603190) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 67623924949035) (lf 6420241649148895789096) (lf 67623924949035) (lf 67623924949035)) (node (lf 16443580645) (lf 860280996711710732) (lf 16443580645) (lf 16443580645)) (node (lf 8658067521) (lf 107761266884616) (lf 8658067521) (lf 8658067521))) (node (node (lf 1319063) (lf 7822122127965194256400) (lf 1319063) (lf 1319063)) (node (lf 14430036103) (lf 7822230229749414133804) (lf 14430036103) (lf 14430036103)) (node (lf 7584194667) (lf 122609103093796) (lf 7584194667) (lf 7584194667)) (node (lf 3359023) (lf 936846588960456724) (lf 3359023) (lf 3359023))))) (node (node (node (node (lf 1597575) (lf 3547567) (lf 491556) (lf 1597575)) (node (lf 6509830161) (lf 7822194185559232315408) (lf 6509830161) (lf 6509830161)) (node (lf 1663051) (lf 94564442964012) (lf 1663051) (lf 1663051)) (node (lf 1957999) (lf 1004410480183771174) (lf 1957999) (lf 1957999))) (node (node (lf 11476770955) (lf 3187075) (lf 13960249412) (lf 11476770955)) (node (lf 33538124898317) (lf 954858784151683096) (lf 33538124898317) (lf 33538124898317)) (node (lf 14832804051) (lf 9298239976024551850036) (lf 14832804051) (lf 14832804051)) (node (lf 112434528969722038816768052) (lf 122610311905330) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 936828446616682632) (lf 878304193193394216) (lf 120960373620818) (lf 936828446616682632)) (node (lf 64325524299797) (lf 8855211860285916020764) (lf 64325524299797) (lf 64325524299797)) (node (lf 778327) (lf 1117024657037197408) (lf 778327) (lf 778327)) (node (lf 14020102025499227553852) (lf 14765654111) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 1269787) (lf 981886984287633466) (lf 1269787) (lf 1269787)) (node (lf 68723570860061) (lf 7600869298665473605672) (lf 68723570860061) (lf 68723570860061)) (node (lf 16577781927) (lf 105013292859412) (lf 16577781927) (lf 16577781927)) (node (lf 3482023) (lf 81373255860236) (lf 3482023) (lf 3482023)))) (node (node (node (lf 4630814725) (lf 3391821) (lf 120959432949796) (lf 4630814725)) (node (lf 1368103) (lf 1134986279256506384) (lf 1368103) (lf 1368103)) (node (lf 182526178574404) (lf 810743594062610478) (lf 182526178574404) (lf 182526178574404)) (node (lf 8855513644349823500462) (lf 1062942977796333610) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3020005381) (lf 756694357259911184) (lf 15570960488) (lf 3020005381)) (node (lf 129753983303820) (lf 113254932594712) (lf 129753983303820) (lf 129753983303820)) (node (lf 134705007206549) (lf 1135043453861691446) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664330421) (lf 129755190755388) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 12013723795) (lf 927836092177694764) (lf 12013723795) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 85766202376220) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 106994141370981130044981282) (lf 9127583752) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1056891) (lf 129757137592428) (lf 1056891) (lf 1056891))) (node (node (lf 10477894764999764770828) (lf 136347495432227) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 516143) (lf 9150422822457658785832) (lf 516143) (lf 516143)) (node (lf 136904835915945) (lf 909808494965243924) (lf 136904835915945) (lf 136904835915945)) (node (lf 3326229) (lf 127552744914956) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208351879) (lf 3391835) (lf 127554489745446) (lf 11208351879)) (node (lf 57727112241161) (lf 85766202163224) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092566125265038) (lf 981880382318706734) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1085498367919587536) (lf 1704127) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1171471) (lf 107213658325016) (lf 1062960569982206012) (lf 1171471)) (node (lf 1466419) (lf 136347495432216) (lf 1466419) (lf 1466419)) (node (lf 1761493) (lf 1135020364117164096) (lf 1761493) (lf 1761493)) (node (lf 1117028513516142806) (lf 1044942872669577284) (lf 1117028513516142806) (lf 1117028513516142806))) (node (node (lf 83418980732527781374738436) (lf 107214061174830) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362412057) (lf 1116978477548437532) (lf 4362412057) (lf 4362412057)) (node (lf 8929278100447367282850) (lf 120955406639112) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2056415) (lf 7231790284410349322248) (lf 2056415) (lf 2056415))) (node (node (lf 990878240020267148) (lf 79168461275152) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 11953940565910645915652) (lf 9150666016837537234984) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7181262891) (lf 1826852) (lf 7181262891) (lf 7181262891)) (node (lf 3211559) (lf 882786895388770324) (lf 3211559) (lf 3211559)))) (node (node (node (lf 92918464454791) (lf 3178857) (lf 1062963872678117418) (lf 92918464454791)) (node (lf 102816082665643) (lf 1134999473395925016) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410819158163) (lf 837768493180338228) (lf 120410819158163) (lf 120410819158163)) (node (lf 16577880243) (lf 105015306321970) (lf 16577880243) (lf 16577880243))) (node (node (lf 13892968591) (lf 136352529055768) (lf 1044956072983199812) (lf 13892968591)) (node (lf 3557187621) (lf 1135039055815114776) (lf 3557187621) (lf 3557187621)) (node (lf 8191345281055680184474) (lf 954876377143345230) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8255135803) (lf 1062958376529264710) (lf 8255135803) (lf 8255135803))) (node (node (lf 7822230220957683957892) (lf 113262784528438) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 102816351084699) (lf 774711499179786280) (lf 102816351084699) (lf 102816351084699)) (node (lf 16443547845) (lf 105012756185100) (lf 16443547845) (lf 16443547845)) (node (lf 8657969249) (lf 127552476479496) (lf 8657969249) (lf 8657969249))) (node (node (lf 1269911) (lf 6346436645261274316816) (lf 1269911) (lf 1269911)) (node (lf 1630405) (lf 8855247897879028072492) (lf 1630405) (lf 1630405)) (node (lf 68727060930605) (lf 115461539381284) (lf 68727060930605) (lf 68727060930605)) (node (lf 3162419) (lf 990899680093700116) (lf 3162419) (lf 3162419)))))) (node (node (node (node (node (lf 286727) (lf 3277113) (lf 1062963871201722388) (lf 286727)) (node (lf 1564815) (lf 756683906530738192) (lf 1564815) (lf 1564815)) (node (lf 15637995657) (lf 1116987273641377836) (lf 15637995657) (lf 15637995657)) (node (lf 139104127639725) (lf 14967078948) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 11342520453) (lf 3375473) (lf 129754318340146) (lf 11342520453)) (node (lf 102816082649227) (lf 94562295316504) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056162730178) (lf 981883680853590068) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 2007157) (lf 891817741525762098) (lf 2007157) (lf 2007157))) (node (node (lf 1224988445433233416) (lf 107212853133340) (lf 120960239321158) (lf 1224988445433233416)) (node (lf 29140480991253) (lf 6862945485923151052828) (lf 29140480991253) (lf 29140480991253)) (node (lf 121510733455517) (lf 1135020364117311566) (lf 121510733455517) (lf 121510733455517)) (node (lf 16846315739) (lf 114362766057546) (lf 16846315739) (lf 16846315739))) (node (node (lf 3691192343) (lf 10939531318) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998013082) (lf 9150359772062875484200) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7449927751) (lf 891789698409218060) (lf 7449927751) (lf 7449927751)) (node (lf 17249018097) (lf 7453367386077380771848) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 1802276) (lf 7158066364012550996100)) (node (lf 319523) (lf 783705504295010320) (lf 319523) (lf 319523)) (node (lf 129207314800843) (lf 927836087681400876) (lf 129207314800843) (lf 129207314800843)) (node (lf 7449960527) (lf 12819185706) (lf 7449960527) (lf 7449960527))) (node (node (lf 13624369291) (lf 3506557) (lf 134153572876356) (lf 13624369291)) (node (lf 59926403915789) (lf 1116988373152940056) (lf 59926403915789) (lf 59926403915789)) (node (lf 121510330785941) (lf 131948912050230) (lf 121510330785941) (lf 121510330785941)) (node (lf 136905641320629) (lf 1098983324385181746) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 3422724115) (lf 981877088682983464) (lf 134155184242804) (lf 3422724115)) (node (lf 134152566751380) (lf 783712101364776988) (lf 134152566751380) (lf 134152566751380)) (node (lf 193522637217886) (lf 134153237332063) (lf 193522637217886) (lf 193522637217886)) (node (lf 139105067180253) (lf 134154378797172) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361555) (lf 113260637044800) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311917) (lf 9297969753449839362088) (lf 68723839311917) (lf 68723839311917)) (node (lf 66528037642281) (lf 9932890132) (lf 66528037642281) (lf 66528037642281)) (node (lf 3326217) (lf 114358604824588) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13221601413) (lf 3457359) (lf 115462680231972) (lf 13221601413)) (node (lf 783718705347707014) (lf 1116971880478670864) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 12322848423038629232654) (lf 95663954509870) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 1657386792662171752) (lf 778300) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 95118293049483) (lf 837759150552727568) (lf 134154512400466) (lf 95118293049483)) (node (lf 11142328850567594852390) (lf 138546787041304) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 12617996332616565440534) (lf 1135009369000771642) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 9298262528114529304756) (lf 891820484734795844) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7748434236364146507923) (lf 1116999921515298860) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4362526761) (lf 7600896313666168111132) (lf 4362526761) (lf 4362526761)) (node (lf 1876131) (lf 882780300131205128) (lf 1876131) (lf 1876131)) (node (lf 1007711) (lf 1099005865245966440) (lf 1007711) (lf 1007711))) (node (node (lf 86322065875085) (lf 113256140750883) (lf 86322065875085) (lf 86322065875085)) (node (lf 1597507) (lf 981877083783823400) (lf 1597507) (lf 1597507)) (node (lf 16712016101) (lf 945837291984273428) (lf 16712016101) (lf 16712016101)) (node (lf 3522845) (lf 936856484028383244) (lf 3522845) (lf 3522845)))) (node (node (node (lf 7305658333200028598407) (lf 3408225) (lf 11408998442) (lf 7305658333200028598407)) (node (lf 128104447402121) (lf 774711497837576216) (lf 128104447402121) (lf 128104447402121)) (node (lf 16174948497) (lf 927837187193028654) (lf 16174948497) (lf 16174948497)) (node (lf 7986913395) (lf 14966997074) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301723147) (lf 102265520603160) (lf 129757136912444) (lf 5301723147)) (node (lf 102816485367955) (lf 981901273039798296) (lf 102816485367955) (lf 102816485367955)) (node (lf 12765696389844703002698) (lf 1135023662652096576) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 136905775554793) (lf 909835989198389318) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 99516339626131) (lf 98960543318068) (lf 99516339626131) (lf 99516339626131)) (node (lf 11511308769137906745368) (lf 9298113862040845713436) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 7047258149) (lf 1062972116733624328) (lf 7047258149) (lf 7047258149)) (node (lf 1958111) (lf 882780298319003656) (lf 1958111) (lf 1958111))) (node (node (lf 221207) (lf 1116971880478343184) (lf 221207) (lf 221207)) (node (lf 12027664488512300269574) (lf 7600842279266732589100) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943819) (lf 107764957872164) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 107762072190996) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1138821) (lf 3277117) (lf 1062970468271489044) (lf 1138821)) (node (lf 2214830097) (lf 756683908678221840) (lf 2214830097) (lf 2214830097)) (node (lf 1908933) (lf 837764095133827116) (lf 1908933) (lf 1908933)) (node (lf 139104127590573) (lf 129749620613156) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1812045835) (lf 3506545) (lf 1703996) (lf 1812045835)) (node (lf 8633859947400709554314) (lf 94564442800152) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 8929206034056095482002) (lf 1135006070465888308) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867093) (lf 1004413779524010034) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 79724190736521) (lf 85768349704220) (lf 945870284513755210) (lf 79724190736521)) (node (lf 4094074901) (lf 9297915703657241051164) (lf 4094074901) (lf 4094074901)) (node (lf 121510666338460) (lf 9298239993616737894484) (lf 121510666338460) (lf 121510666338460)) (node (lf 16846119099) (lf 122610312101962) (lf 16846119099) (lf 16846119099))) (node (node (lf 14429642899) (lf 136350381572150) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 783718698434543656) (lf 35738222026781) (lf 35738222026781)) (node (lf 16040927463) (lf 945860934504169484) (lf 16040927463) (lf 16040927463)) (node (lf 3195139) (lf 945870280084570120) (lf 3195139) (lf 3195139)))) (node (node (node (lf 2483101701) (lf 3293511) (lf 97860561813540) (lf 2483101701)) (node (lf 1400995) (lf 810727102059282448) (lf 1400995) (lf 1400995)) (node (lf 1053955576127045770) (lf 981879283209945132) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16175194319) (lf 105014769451050) (lf 16175194319) (lf 16175194319))) (node (node (lf 1140957195) (lf 3506559) (lf 13960298570) (lf 1140957195)) (node (lf 11068532865973856059404) (lf 98960341893144) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 16443482325) (lf 116554675683382) (lf 16443482325) (lf 16443482325)) (node (lf 139104933028069) (lf 122608700391484) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570256915) (lf 1134999476013858856) (lf 1099005867192123496) (lf 5570256915)) (node (lf 3691405351) (lf 810733698457960476) (lf 3691405351) (lf 3691405351)) (node (lf 1585337444088922144) (lf 666607518017028104) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139104664527069) (lf 1044950569250971730) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627475) (lf 117660831105088) (lf 12550627475) (lf 12550627475)) (node (lf 68723570810909) (lf 954855485616865320) (lf 68723570810909) (lf 68723570810909)) (node (lf 13282196222757368004648) (lf 882810540257738772) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3457297) (lf 9395732492) (lf 3457297) (lf 3457297)))) (node (node (node (lf 2617319431) (lf 3277139) (lf 134155183489060) (lf 2617319431)) (node (lf 1035923583015338118) (lf 981863890047156240) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 131405666967755) (lf 837765192497971246) (lf 131405666967755) (lf 131405666967755)) (node (lf 132507192107241) (lf 13289119814) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 95118293049477) (lf 107212047908880) (lf 129757942218856) (lf 95118293049477)) (node (lf 131403384971431) (lf 1135009369000722456) (lf 131403384971431) (lf 131403384971431)) (node (lf 16577650899) (lf 1116994970223116346) (lf 16577650899) (lf 16577650899)) (node (lf 7986896951) (lf 114362364190788) (lf 7986896951) (lf 7986896951))) (node (node (lf 46731190509587) (lf 95662008352814) (lf 46731190509587) (lf 46731190509587)) (node (lf 8120623145) (lf 9297996768450533867548) (lf 8120623145) (lf 8120623145)) (node (lf 1892515) (lf 909801897895477256) (lf 1892515) (lf 1892515)) (node (lf 2105595) (lf 630578717038575624) (lf 2105595) (lf 2105595))) (node (node (lf 121506840682645) (lf 136350381572192) (lf 121506840682645) (lf 121506840682645)) (node (lf 680003) (lf 1134999473396121640) (lf 680003) (lf 680003)) (node (lf 136905372803241) (lf 1062930883168428052) (lf 136905372803241) (lf 136905372803241)) (node (lf 3522847) (lf 8707773006888699510796) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13745036271621) (lf 3514795) (lf 127554758180906) (lf 13745036271621)) (node (lf 127554691580040) (lf 837761893560287256) (lf 127554691580040) (lf 127554691580040)) (node (lf 63227757764691) (lf 837768490630168628) (lf 63227757764691) (lf 63227757764691)) (node (lf 8255332403) (lf 15570821224) (lf 8255332403) (lf 8255332403))) (node (node (lf 9731956871) (lf 13086752792) (lf 936859786321412164) (lf 9731956871)) (node (lf 837768498751226002) (lf 1135023662652096536) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 138003542139091) (lf 1135026961187029056) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018101) (lf 114362497622086) (lf 17249018101) (lf 17249018101))) (node (node (lf 117108525670533) (lf 1080962877555081268) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064422427) (lf 1116978477548699676) (lf 33539064422427) (lf 33539064422427)) (node (lf 7852564517) (lf 105012755988492) (lf 7852564517) (lf 7852564517)) (node (lf 8658067577) (lf 93467615510536) (lf 8658067577) (lf 8658067577))) (node (node (lf 778255) (lf 702640710331105296) (lf 778255) (lf 778255)) (node (lf 15503843527) (lf 6862999537914772619308) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 122608834625572) (lf 15772246187) (lf 15772246187)) (node (lf 3375405) (lf 129752305074196) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1138823) (lf 3473729) (lf 114360618139684) (lf 1138823)) (node (lf 4362346521) (lf 6420241635954756255760) (lf 4362346521) (lf 4362346521)) (node (lf 15638077577) (lf 927836086473326636) (lf 15638077577) (lf 15638077577)) (node (lf 1135039063399415980) (lf 12819152934) (lf 1135039063399415980) (lf 1135039063399415980))) (node (node (lf 5033517067) (lf 3252619) (lf 15838576700) (lf 5033517067)) (node (lf 33538124898341) (lf 810743593928343576) (lf 33538124898341) (lf 33538124898341)) (node (lf 64327135158293) (lf 8043744285419708792884) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727329300565) (lf 1004418177570586674) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 114909770817677) (lf 774711505823563816) (lf 8560235117180634153034) (lf 114909770817677)) (node (lf 7852171285) (lf 774704902110019612) (lf 7852171285) (lf 7852171285)) (node (lf 1826911) (lf 1080983764853325914) (lf 1826911) (lf 1826911)) (node (lf 14020102025499227619436) (lf 115462680338514) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1677910025) (lf 102265520652346) (lf 1677910025) (lf 1677910025)) (node (lf 68723570860085) (lf 810740295527727144) (lf 68723570860085) (lf 68723570860085)) (node (lf 16040911047) (lf 1062954524816015372) (lf 16040911047) (lf 16040911047)) (node (lf 3293443) (lf 990907375869902856) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630618117) (lf 3260747) (lf 127550328635428) (lf 4630618117)) (node (lf 88255274378863047984037892) (lf 954842291477331984) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 5033730061) (lf 1135001672419639340) (lf 5033730061) (lf 5033730061)) (node (lf 16040911055) (lf 909820589593149482) (lf 16040911055) (lf 16040911055))) (node (node (lf 1946296333) (lf 89619861536784) (lf 134153975529546) (lf 1946296333)) (node (lf 15839109290) (lf 1135006070465789976) (lf 15839109290) (lf 15839109290)) (node (lf 16443416725) (lf 138546787385398) (lf 16443416725) (lf 16443416725)) (node (lf 136905641074869) (lf 122609640030268) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 10403094675) (lf 837764099630121004) (lf 10403094675) (lf 10403094675)) (node (lf 7986405399) (lf 810733701276532764) (lf 7986405399) (lf 7986405399)) (node (lf 843843) (lf 1004393985495842824) (lf 843843) (lf 843843)) (node (lf 1153060609606910172) (lf 1098993770618060882) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698373275) (lf 13087014976) (lf 14698373275) (lf 14698373275)) (node (lf 532543) (lf 1134999473396039720) (lf 532543) (lf 532543)) (node (lf 16175145191) (lf 891794096455729172) (lf 16175145191) (lf 16175145191)) (node (lf 3195157) (lf 13959790604) (lf 3195157) (lf 3195157)))) (node (node (node (lf 10134560903) (lf 3473751) (lf 11140562982) (lf 10134560903)) (node (lf 57727112241189) (lf 810733698323546136) (lf 57727112241189) (lf 57727112241189)) (node (lf 8781650092566125297862) (lf 927837185984954414) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 141303419347153) (lf 13556768842) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 774704907479523466) (lf 1080953530431176720) (lf 120960239157298) (lf 774704907479523466)) (node (lf 1071961176664260750) (lf 119852807749656) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16577650839) (lf 113256140750912) (lf 16577650839) (lf 16577650839)) (node (lf 16712130775) (lf 120959433957444) (lf 16712130775) (lf 16712130775))) (node (node (lf 46732801155093) (lf 95661806960675) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120705077) (lf 981870486714056732) (lf 8120705077) (lf 8120705077)) (node (lf 1990851) (lf 945830694914506760) (lf 1990851) (lf 1990851)) (node (lf 2105535) (lf 8707493781512778776584) (lf 2105535) (lf 2105535))) (node (node (lf 8117288054694580748428) (lf 702640708586242064) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1728707) (lf 1080956277062631464) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 105014769303588) (lf 1925227) (lf 1925227)) (node (lf 3309861) (lf 1062970467734618124) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9740061028098481635332) (lf 3228003) (lf 120957688053802) (lf 9740061028098481635332)) (node (lf 32438747504683) (lf 92365419511832) (lf 32438747504683) (lf 32438747504683)) (node (lf 102157552558725185994768402) (lf 1116991671687888948) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16443662547) (lf 15839518828) (lf 16443662547) (lf 16443662547))) (node (node (lf 13892706443) (lf 131952334995480) (lf 1044949475913433156) (lf 13892706443)) (node (lf 1089973376418857106) (lf 136347495694360) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 138003542139035) (lf 1117024657037197376) (lf 138003542139035) (lf 138003542139035)) (node (lf 2056315) (lf 1004418178912763974) (lf 2056315) (lf 2056315))) (node (node (lf 954848892909928580) (lf 107214866432054) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94905178124558541550665754) (lf 6641602578033813061672) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 15638241477) (lf 12818939916) (lf 15638241477) (lf 15638241477)) (node (lf 8658034801) (lf 13959757832) (lf 8658034801) (lf 8658034801))) (node (node (lf 1319055) (lf 702640713149677584) (lf 1319055) (lf 1319055)) (node (lf 118211393151111) (lf 7896017206044386557996) (lf 118211393151111) (lf 118211393151111)) (node (lf 8389501035) (lf 13960208420) (lf 8389501035) (lf 8389501035)) (node (lf 3408175) (lf 9002812830075578630164) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1204363) (lf 3178821) (lf 13153894436) (lf 1204363)) (node (lf 6510092321) (lf 774698307187736592) (lf 6510092321) (lf 6510092321)) (node (lf 6107553867) (lf 1080958476085624876) (lf 6107553867) (lf 6107553867)) (node (lf 7584211051) (lf 1004413778718703654) (lf 7584211051) (lf 7584211051))) (node (node (lf 13624254603) (lf 3219847) (lf 115461874925636) (lf 13624254603)) (node (lf 59927477723179) (lf 963865983540641816) (lf 59927477723179) (lf 59927477723179)) (node (lf 16443416787) (lf 102258876825654) (lf 16443416787) (lf 16443416787)) (node (lf 112434676543674628493180980) (lf 1044940128856637490) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 936836693155233932) (lf 92369916002344) (lf 1044950576230367314) (lf 936836693155233932)) (node (lf 64324987297813) (lf 9150359765465805717532) (lf 64324987297813) (lf 64324987297813)) (node (lf 778319) (lf 1135039055815114848) (lf 778319) (lf 778319)) (node (lf 14020088513050675347516) (lf 14967079120) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3959660571) (lf 102265520914490) (lf 3959660571) (lf 3959660571)) (node (lf 35738221977645) (lf 7822230227550390878248) (lf 35738221977645) (lf 35738221977645)) (node (lf 15503777959) (lf 122605478903828) (lf 15503777959) (lf 15503777959)) (node (lf 3383707) (lf 936830095748923404) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9463472261) (lf 3457357) (lf 1044942872669356068) (lf 9463472261)) (node (lf 30239724216359) (lf 837748699823554576) (lf 30239724216359) (lf 30239724216359)) (node (lf 182526178574348) (lf 810743594733699118) (lf 182526178574348) (lf 182526178574348)) (node (lf 1974385) (lf 1062972119015325738) (lf 1974385) (lf 1974385))) (node (node (lf 3020136461) (lf 774708755769425936) (lf 15839395948) (lf 3020136461)) (node (lf 15839109260) (lf 116553870131224) (lf 15839109260) (lf 15839109260)) (node (lf 134704470204565) (lf 927843783054721082) (lf 134704470204565) (lf 134704470204565)) (node (lf 9298276040563618513108) (lf 129749620613180) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 14161207443) (lf 981879287706239020) (lf 14161207443) (lf 14161207443)) (node (lf 4362526773) (lf 85768349859868) (lf 4362526773) (lf 4362526773)) (node (lf 1892581) (lf 14966390792) (lf 1892581) (lf 1892581)) (node (lf 1056879) (lf 129757136912479) (lf 1056879) (lf 1056879))) (node (node (lf 10478020867438799962132) (lf 136350381572160) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1564859) (lf 9297996775047603634216) (lf 1564859) (lf 1564859)) (node (lf 15638257833) (lf 1004413777510744084) (lf 15638257833) (lf 15638257833)) (node (lf 3424537) (lf 129751768203276) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13355835527) (lf 3473755) (lf 129753513033766) (lf 13355835527)) (node (lf 2751766537) (lf 85768349646872) (lf 2751766537) (lf 2751766537)) (node (lf 8781650092016033906830) (lf 95663954591790) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1153054011731837136) (lf 1704031) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 1140973579) (lf 94568939094040) (lf 14765654076) (lf 1140973579)) (node (lf 92484965266054652776169490) (lf 138546787123224) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 2040023) (lf 981901273039798336) (lf 2040023) (lf 2040023)) (node (lf 2039929) (lf 1062957277017636932) (lf 2039929) (lf 2039929))) (node (node (lf 83418980840616371656237074) (lf 107214463746100) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 8120705065) (lf 1134992876326354972) (lf 8120705065) (lf 8120705065)) (node (lf 1876069) (lf 1044940126038065160) (lf 1876069) (lf 1876069)) (node (lf 2056383) (lf 936830095480487944) (lf 2056383) (lf 2056383))) (node (node (lf 990879889489035404) (lf 79169132363792) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15369674949) (lf 9298239969427482083368) (lf 15369674949) (lf 15369674949)) (node (lf 16040960235) (lf 105015306240036) (lf 16040960235) (lf 16040960235)) (node (lf 3227943) (lf 114359141695508) (lf 3227943) (lf 3227943)))) (node (node (node (lf 9731907719) (lf 3211625) (lf 11945869362) (lf 9731907719)) (node (lf 96218878664843) (lf 783720896249823256) (lf 96218878664843) (lf 96218878664843)) (node (lf 133605361377491) (lf 9297996781644673400884) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315731) (lf 122607492366386) (lf 16846315731) (lf 16846315731))) (node (node (lf 7600842263877932630150) (lf 756694358065217564) (lf 1062970471492714564) (lf 7600842263877932630150)) (node (lf 3557187605) (lf 1135043453861691416) (lf 3557187605) (lf 3557187605)) (node (lf 9224371956933029675162) (lf 963883576398102606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599027) (lf 1062958370959122502) (lf 16980599027) (lf 16980599027))) (node (node (lf 954862087519248516) (lf 116561319460918) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 138001260109995) (lf 7600833269868454576168) (lf 138001260109995) (lf 138001260109995)) (node (lf 1099008067021611204) (lf 122604942229516) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 8657969217) (lf 129751499767816) (lf 8657969217) (lf 8657969217))) (node (node (lf 1269903) (lf 6420223621556246741008) (lf 1269903) (lf 1269903)) (node (lf 1712327) (lf 9297969755648862617644) (lf 1712327) (lf 1712327)) (node (lf 7584194605) (lf 115455096930340) (lf 7584194605) (lf 7584194605)) (node (lf 3277107) (lf 990900779605344276) (lf 3277107) (lf 3277107)))))))
set_option maxRecDepth 524288 in
private def p28470 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14aa904cfed212606ec7dd51ff8f0205545e391b123fd481e1c791f4a40b1c0c284873489170f5c2455203874a47d2900c3c101e245ba8ffc211071e47f60cf81bea3f706d40768208a3f31de48fbcbc7042621c40df87c7903a1f1a8fac21f195147860d286fd08da13a28ecc705070546be8d781bca33b476481e452f8a3214ba863c62d0c5615725e6c5190ef214ac37288691133226c44c4bc78a32084c295434f869e2f1c538834b14d92f1e1b0835117550d3e1b1834f06be2aea48ec8dd06c22482480c901124224a45e6891c978b2f0c5e2846d178d2f361c78ca8969b0164020808a958b0f2401d8161112e0f72245c683091529ee5628a7a963f2f345ae8b4d071a2c7a79cc7850c1a1cca6e9cdd31e7212547724ff1a14e3fc424a90c6891705142454ca98a321e04295919d0f392f368f08c21071e304a5dac54d003a09321c2c3bf07091fb640887ec958b2b141ae834917692b165e6834d195129ee5628a7b068e2b728f9c13b091947c6020817723df006404551ed8a46138a8f5c2f7004e0a1c8f4c1b3070d479e02c824ca3cb14842918486a3c716742cc876a85c708ac17151e187320e9466251df85523e8a8eec3d70276122a8edc705070947667f08495209946663c29198a3af0f5c245488191021e9643187a4906708b42ca82488feb20cc3fa479b81c60b2a2c5c58b0cda0cec29e82410f3621ea1c3c3bf070d47561df8705070d474e0d581daa3a317bc0548290a1ff0884066811e85b30f0416c4fd78aca16ba7e6c2d51f9318e431a855c9f3308a4048827a991b3f347e484351fad31de2b283dc956b0d5c55a8c8d18e20d8463b4c8d86920d446464ab586ae2ad4555834b155d3e5e21b90fe9f1308a404b827a904b218c41247bb90c61eea44bc8270f7b20443de47e79f2e3e642498f888f3f167c3cf47af82b206fa0c5c21d0efa146431283bd01c60da4432886b115a22343e487f511561ebc44591cf0596042408586490c9609d42c2804f012200ac2ed856104f61fac3f38863112e1e5c43b87df001614f4120818b0d9e07c43a6819d0dee0e1a8e7c625077a038c16451cd9146229444451cb81e2047a1e2c773076e087c1d383c4a39314643be852c8e770334063873b00ba009a8e3d0f90f061daa8e2c3d30a4a148c1fc51c3812e09e23fec89d0ff9048e2ff85fb186d047609181f702394706079811aa37f15743518610a37b051424751bb813e10b28dcc1ad035210b28dbc5230c36009c0d38208a36b22b43fa51b38a3214b40de91b190ce444e45287c2a1f31c0437f855c81b7408c82c82551eed035e06b800f01b5092e116824a9fab027c217479f845a1e7a7e5d0bf086a42ba7e3cfcb21f23f1c8774fcb9f9610dc21a8fd49f97444c21d8fcaa35f07a408451ad8e06142439b51ab834213aa7e3c439086a3f1a8d4c6250c95469e312823f0595116e29280fd08b5469604f8430a347142439c51a18ae6178c30a519f81e204728cec81910db21bc436519b808a45a401351998c561daa8cbc521077e1c3c3b541df8ce6157436a86c483bb07740f981dea32b159c11c519384aa464611b918f80ea227e3e987a3913e1e8a8c6c6310cbd1a5611287d1103e21f411c83dd0d2a16ba8c5c7050ed546263c28730a30f098c11b51858f1a207a8c1c22506360a5c11d518181a2071c0e682088f2b1e54449869ea2ff155c2a183e0a2fb125c0948162a2f7084c0f8852b0f9222b4432517982c645de3ea87b9910a1ee28bac6e70dda1daa8b9c4b702f145c6317865ea2df18c416c417f8e0613fa0bcc17f002205e28b6c09d01a11bce37586f30ed5198e1ea916c8cbb19743a98662a2db17bc054842ea2d7157431e86750ed545a609b81350411116e31d845aa2cf0f0416b51358a4a18ec22f473b838e07340638209026a44d239cc7390e9e1cea89ac22d01a6009c0e381cd22694516118832122891f86292845a8f371e6c3f0482f90c620ba8b2c74d0c9622ac419c8ad110d20a644e88328f1b1e3441451639052227443e483f911a20fa25fc3d1097d457e8af802f0812408a3f1c89d0fc520d64158834909f1e5442751618b060fa243fc5af0f231e4443f47ff8f2a1ffa415c7911055457e018802f203d1f7644f87dc897f15f425f83e085a70f04169515d8fba227c3f247db913a1f6a402c7db113a20128adc8970fcd456610c851900e614b48abc10d22ab21ac8a9c88d0f5d186e0c78191004d185e30d85410c2d454638181ad09fd453e071810aa29b180405c843ea297197c2b986608f3f019412641ed83da07a437d83790e3a202445688a08f3b0edc1e246c98c4a1df428d80e3043a14b4432886b0f3e1e7442d87af111613ac08484390c9101f603e8083004d1b0e36485430d850d5e1ab914b06b60d1455d514b86ae32a41a18adc86af0d5c19f8355158945267d582a720e1451e7d1902b054240528a2c1390cf20bca8a1c1f503fa076a8a0c1a9035a10c289fc7570eaa07240e78208a27b07dc0ff81daa1cf439c21d8fc4846f089411b5139845a152c1275031a06244e481c82fd21a940c618882fb061a40c289dc311061a40b289cc301062a40ba89bc05d226b01841045133808e0f827cdc04502f93d368998f4d005600bc7cd4f4da2663d6401a8f4ca26700b401980391e9d44c614f82a52029) (q (ReplayFast.packedGroup 6 0x3c433092ab02414ab63ba879d0e3a21e440a52ab84ce45ba91ec77d247a484a3d8c1e90f614aa63ec8826a54f455429752a5a36a1eaa951c6fd083e13aa950c2810be14a7e04180cb02394a76075844aa5371c3c28152998c624a5e2e88660a52b182c2ae5293819603140135291831a132a947c19f0426219c88980b703814976311925ca51b038c3d8528b808a034a3d8c79d0f620422943c625250d4a26078827d22cd4a1e93488910c9149ae2fd877103421be420f871d24d613aa942c1b70a014a0e38e88a98f8e22a2940c089023949fe2e8865ca4fb03cc090527b834a1bf41bc5279834a13aa93bc0f121fd49d602c824a880f03cc22e8661080e0482939c7730c0248fa938c1ad0a0149be0ff811aa4db1be4275526b9022229a92bc21d0c46228692b864883db1bec38e81ed114246d4164464d836e1c3c28046478c9a1cfc32352698422499e3bf879c8f631ec440c526581e2459a931c7810f39498643687f8a4bf03c4926525d81ca112292dc19f038146c60e091b10a5d496638185009123206c4485257a4a614ba92ac1a10df211b4274525390da223a928c8430f55493e078827d249b18c48b3524b8c76459a924c6290595491e05585f3057149164278822a48710dc81d524190d22154264523f8a5e48f638e923b90f2219a91cd213246f4554085523584ba40a2911c8250f91455e10e80b922ae14ba02ac05500ae08228fdc7970f9147ae2b985d4a3c3455c90951df83e221d23d9c1090c921ecc44851c38c5e11728dfc017011546ce2b69220a3571be44425199a03e15b481651958ee614ba7f3c4931fcd20364068773232721b4297518388ce19728c0c87b0c9145ee31882d4a2c33dfc2b48f7483170efc0c5514f846247aa39dc0450e751a562b6869485a30f041684fcd808a46027cbc579237d31de28c917a85af08b416b458b844e162a53dc3c11f9922c610991b2915f00bc8c9452b8ef214aa456c3bf244522ae29091fa914b146c8f048a388723e5a44ec03118ed226e380919891270a948ef479b877a1e6a446c34f14f5222e2ee91c2910b146c8d5486f87964582431c56f23052186112919485bf08ac16f4233844a08ca164c3bd059109ee114827a84f308a413c4425879a109240ec21b229d0f961e583e487d70f2c1f54241844e0902165c3bd05950cf61dd833c858f0ef41634239844a08e211ac225046908ee112823a85cb08ac17242e184560b8223cc3cf08f10f9e1e583e687d30f2c1f44475879e11d223dc3cf08f511de1e7847689d7146c27544498a3e1122273c51b09cd1ed640e87b49037207440d47fb903a1fea3d9c81d0f6507c643781f08f8b21bc3e2484190de2102424c86f1091204643788608f6321bc3d8400b9022002a3ecc8110fb11e9e40887a690032044400479790c61e5a428c86310a121ee446888a908f223442347f3911a1fca429c89b10a5215644d885490f32294451485d914a217241ec8a51079202e452880a8fe322943f84873915a21ca3ccc8ad0f3104ce456813290b722b442d4843915a210a404c8ad101121de4428892901f22144074807910a201a3e6c89d0f991e2e44e878a90972274425474d91621d3243ac8af0e9921ce455874c8a7b21dc29e47cf90ea14f23e6c8730a791f2e43d853c8f9321e429e41f18f9a07c23e1c7cb03e11ed63e781f08f331f240f841338f6a04ca005c79900151e5e3cb800a8f271e4c005478f8f1e002a3c5c78b001514b610985190a5a219c45287c3033e06fc45186fb0e362194456880906160dda25dc04909760f821bdc3b906f50dde1dc837686f30ee41bc44e98a3613a2262c51d0989132628e84c8898f147426344cb8a3a132a223c51f088d112e28f844a8a4f146429345298a3214a290bc3d1242d05fe290817ea417087c90551d9877e47628f3c22d23cd44ce1e89132a3b70efc8ed51f387ae47ca909c21d23913e262ee8f88a3730f548dc51bb87aa46ea8dec683237946961ea91a49fab0f547ea517f808e45fa8b7c3c122dd4546284915085ab0f0416a42db87820b6a22fc52508bd0a2e117828a851f08bc147428d845e0a3227dc52109f50f861e883e088670f54219442d87aa10b2215c3d508551166292845888af149422b445d8a4a1172243c3d7090d0e261df838887070efc1c14381877e0e02126c22d049909261168248849f08b41274291845e0a42177c23105dd0bce11882f2891f0f5c247448987ae1222123c22d048d136e29184da85ef08c417b42f184620bc217ac23105e90a4e117829287f30f4c1fc442f87aa10ba218c3d5086112361eb848c8a07148428144ff8a4213fa27ec52109f914062908500a2830f548a051e587a6484a8e8c3d723c92ed611791d08ab7156c5da44bf809212fa919d02d0932407a918c6310cc148be090805d049548b643487bf91361efa16bc247049a166416b522b85a603e4078808a89e313c4104522980760f7244bc163112e0f7242cc86f10b1200e44d8802a44f017410452258c62196a911c27d0701488634e889587ba209444a521f824e2b1290ec4b102f1486e3dd8894a43316742ca86f4a42f15ec1f052158c0618242ae417f836a05fa168c76b05a20822909c0650b3e0fe2908c2310e0a1bfc17b520f81f203d401343dd87920f72906c54d003a092a905c5190f02) (ReplayFast.packedGroup 6 0x94402580170032016414982f71abe0f7c6fb8f031e8e3a9c7098f491c820f2c2c1822b005e176c14d82370fa21e343e683eb0ce213048eb8f369bef0efc17b83c1052637dc7438ddf1d3e38b475083cb0b06089401785db053608dc3e8878d0f9a0fac3348e949bef3bb46fb84091e4137de1e5866b04560efc1e082930b0637dc3c687cd279a21bc71d84430bb210bc71a4df78fa237dc017830910c14f362c183cb0f1a1f3443785dd0bb6110c2178f109abf35a46b18d491abe34c469c8d410bb60f2c2c18225053619ac18487cd0fa208d298cd3190b5d4f2e00883e0a793152c17b4e8b8ace4b1443046c9834a1bf43644dc18ade0c2411c4797913e01da014ce170f2e00a26b6c89f046d1e3e415878e9aa327741a589de8f2f10242568f1a80534f1c1df8769040e0f041f0800d001e004401480490086011c123824f04a215242a585810b7e0a4c3cb842f081211723cbc3bf05ee35b43cb83cd012637046a88e8b1ddb10247764d51881235426e0c4091b813a2e7458df7881237da745c051077e0bdc1128e8b0f1a1e2c1f58129024e3a5626091d71d293a2e3d087d100ea02e41198237060e159c74f47979b763b9c71a8d4d1be23a2c1e58229053202440288307024e1e5c1194d6d9b2a35b46c28d7b1b1634a46b78d75079608ac183812700a2025c43087978f2e1f5a9e3c3c1278b167c032824ea71700e4189819927154f0e1e0842b085a4f062a493bf802e093a9dec5e323494eee00b80d2a7734aa411d53b78b060f929dac4ed23494ece2be937aa75715f49d553b187824ebe621835115354eb633b86bea75712e489953a9877e4e9e0a2868305ed4e962f18610a74733dc1a88ca6a7431194090539f877e0f049c64c0798420d24603539d877e0f04957539b82c2486c34e53998cf20bc29cbc38f18fd4e562f78292a72715d43624f9b83a63e6a9c8c57b26f54e3e5998b3107222cea9c6c09d05154e2e0b0917710c14e262c1805107d54e1e01c816122ee08e29c2c5831fad4e0e26691dca70304ec0bd537f8afa12cc9bd537d90ee1f529bdc04307c14de6335869ca6ef19dc8f95241892a49049054a6b94d60d1c1a68aae94d729ac1a48b9aa6eb0f049b9c059048d4dc63128648a38711948e1536f87721bec439536d845e08b416a44838906136a340c7870b9e196a33ec6810cf94dae37d871ca637009c907931a846700e411953698d521ae47e45367a2ce0b6414082450ab94b3e07592cea6cb1d443b0865a89971b2c0c484caa64f087407293270a5d4d8e017825f0ade0c549b0c077113e08e29afc1b70e1e13fa9aec0ed01de009a1bbc19f0df60dda9adc41f22214d6610e92eea6af062436584c8a6ab097c81453538ae20f7291ec39d24794d4609f8026a3370b9c1c250f1813a08bc8cd4123a1e2048c619511b882609ca878c1230c02347a5e6c68f1799323637c923e9147069c0ea4143991a228c878843b223504fe0a1813f041130ee2ff85fb18754d3e54a85fb15212bf630085ff15f94d36006801701b14d2e1df81ab04114d260d58386a68f18ec07e845ca4f70a646ec5263a03a3ebc14c906690170e3413b927a86f309dc1c686fd034a498c1bc880b10294d1604e87f38bca0a3a3f7c625071a09dc15787ef0fe646d440b82c903c6499a9a1c21f24c549e637e9278a68306ac8ed533f8cf21b12975c20f0ee202dc97552df90e64b7a99dc0b726754cf6072933b841e4ce68ca9337a2aa04228dbc1ab236d4bb63be821d25d91f0e3e18108a66b0874999d2a702154cc62bc86c0a65f013c120531d8c764c72996c3ff08bd4cae1099194a6531be438e418ba56a062a993c449264b211c435532382720bba0f6c27703d948fe3b9923ea643483c16c531f87ae0f5427e531d81fa0b62941c8a903811fde40587f6a47b067c37d9283038146062fe8773242648f44358745230145b6022916c81a30114068531b84fe459a98cc7910f9d4c5e13e924b81fa492a3f5c7970fd54c4e20e845e8237077489e81db2626046a98ac75f0e6d4c4e020807f03514c460239216a61f1c341428386a59b0efc966530d80820154013530b80aa022a984d23b0a5d4c1e0ff8120a60b183432f5303827205ea980c1b707094bfe7e5909ca5fb15042a886c4a50b0a3c14585ef250949469288448a5f7405c152907c837b05540de52f98a5e4bde8aa92b8a5eb217443352f380e6042a978c79d03821f1440c52ef81ca0422954d2a907b94bb631180e50f654bae2fd92bca5d31e14306918ca36f09f48ea4185819246da0c1c18503060b8c3ff8792a5cf09d4958c19f2561469e31291a70fea19220d4c1a70352009a972c5f3056d4b8e0d78208a5630e7495847c3a2a61f0a970c85d10894b7e4438648a5bb06ac8ea52c78c4a038c432886b236a454c43d91cf258e042296dc7510eb21cda96cc7050e6d4b5e13b9066a5ab10dc85252d38db21daa968c41f259f18a422452cd8e120e1433ec67d0ed54b2e31482c8a59308e49618fd6a58f0a8432452c58b5e4b0e3c887d2a583428421b90b0a57f1c341c352bd81c618943d952bb87521dd43ce5251a4a20422947c20f232a0e7494752b981c6042295bc79910ca14a295ac86b10f6454c43291b501c618948d4879b04ba042a959c75b070d4ac637d8378a55f179414652ab8c62))) (q (q (ReplayFast.packedGroup 6 0x4f1c6ad8f031bc63be26adc5830b5a385c01483b50c8237644178583007a08e43eb87a50fa21e342f98e0d1ab610547164e33877e38be09c82f69c5b3c9c6f18f1a9ab735a46f18d5a9c1b1ddc0288dcb00ea0fa431187f506c24ec23fad3710fea1e6a6fec63f0b5937b62f18fd49bc715e41e0872f0d7e152c124824f00b209ca6b1c5790e5e1afa5cbc4ed090d17de2fb8dd894d729ac5cb45f78eae1d942fb8d629bbf126490f482f807a20bc11c4dcb80a201da6b1c6f51569353601c819904be4d822fbc3b50c8239246a685f71cde00f413182390fa61e446b193848bef1a1c2fb8641278e372c71993c71d62375e1df836b18f231bc1a48aac9b974e741598d271b0a10dc7734d4da78e39bc7278e4904c219b401e83c90af208943af8201078208e43e887d70fa61e34412879107ba4e1424886df0d861b14397854b0cca154433b824f0f9a13fc025801700b20fa421884211a99358e36f8ab48f9f1544360464185f239043208de71c6a3a02320c64105f239043e78dde9a6319dc09d84ab23ad1f3e17d8de28c830be432082fd0bed1e86006801902f517de72093c71d4e372c74f85f704a2098c9ba8d408bef1e8401e85f7046d1e8614a939d1c5a0a5c73e45f78fae1f4c412879107ba4e1424886df0d861cbc74c43b5876a17dc6ec864185f239041848e428bef39241da85f70c8239bc3e78e0d007a1e846b1937504a208e4371882f8fa61e449c247a1807a160c335822b0792014413187a11c5e1e343e683dd07d2124c22184211e7a3cc478884ed27851f3e7378dd90cd60efc1e0882f04a2098c123824926ea1f3c00b85490bb60a4c69c45f7876a17dc7048e9f007a4ea46af8f2d04a2375a2fbc3c9278e34c46f68e871dfa089401e93a91abe3bcc1288669092608e43e887d70faa209443b889d0d3e19b42fb87cc9a63390c9d48d5f04a234c47068f31007a375e2498d9da55208e2698cd5f04a24ea42c183c9077e0f044178dfd0cd2124c698824f0a92152c17b801f02720a4c6ce8dd7007608a42ed8e13a4460f72698c3c9077e0f0402580170032016417b8d310aa22274149881f1bae08a49e64d5f877e0f04123824900324f22417c03d044a160c1e482390d2a1f5c3e988250f220f749c285ad0d1617d43e643b5a78e0efc1e083b51abe3a5417c8e43105e006402c82f70a9619e41248ee31e0635a47098f4904a200c41efc3df047120be74a8e43105e3922750c0511b6b066403b482f877e0f04127854b05ee04e4123825127520be49e38ebb105e37b47798ea11b693aee7068f311b9a3a8601e8861092a4aa2417c3bf0782093c2a582f7003e16042a4824704a20be46ec83c9044a00f443087d10fae1f4c1ef878d104a1e4421a83dd0b5a39542fa842f105e1f34221846f07c93a567218e41877e0f0471dc2f105de152c701c019049d37c61df8ee327323a026e5c3bf1d0e4e647814d5f877e3b6c7048f471e863a7c01e93a90cf20bc41908f2d05f2372c75d8495054a4ee21dac3b51cdd355604e82929a5315242c08fd508860fa21dac3b51bb2392473a84351caa349c69485db1c4d34a621a8e550f9e199433883c1105e0944123824926ea005c2a48d55086213b46ad482f9a4e00f41e08d5f1a72355414d82370fae20941ee843b0922356c4178d289abf0f0402c824f0a92398c21d8e69276a35da3e7c435007a0f24336822b0f9e1f2c41587d91a4609446af4d23a78e0f04123824926ea012c00b85491a923534217844310dd19b69e383c10b02160c12780591a910ed611593c7077e0f041da825104c6091c1248de71bda384c706804b002e15242a5858107920a4c6eb85db086a37c4217844310de20ac69187ce876b4f1c33683b50c834f1c72743b5876a379c70684351be2160c1e5822b1a4e375c2ed86410f921994691c6711bfa0f0421d8e031ade1294417c4ed013e123421880190cdf152412746419a4e375c2ed80310b0601441e5822b105e209443783eb07ba110c26084912786380c2768dfd09c619c436f87cd10fa4e121efc031087610d432043b58b0601441e593c70ed2081c1da802f0cde348c76f8e3b07be1f5c3e98e310f4a1e4469380750b5a117c080863f08d23b3a71dc8611c6b0c0c7554e2f805e209c3ec8d5f85fa2182337c02f0b0601441e5866f113a207c41388210f1a1e9c3ec879110de01dc03a82370b5a16bc10a80e501721ddc2ff86230f6519be0178051092219bc6af843b086a1904430823706060a6c71746418b0601443e887d70fa61e343d2879110de01dc03a85ad042a039432092509abf1244017858300a21e843c683eb0982357c3e987910b5e37de36f84e29abf21841818ebc8f4300bc2c180510f421f4443e807710c20d6c2d7466f8b060f2c11583bf078219bc6938f11086e365c9cf809d052a0a4c11b85d70a9215443e8824f0f1a1f3400c83eb0ce213048eb8f309a4f0efc1e088598bde02a4149466f887610d4337809d0152362a337c3bf07820a4c2f78e548cdb0efc1da83c11dc63c0c6938e131e920f2401e83df1c8210ec21a8d9b1e2a027c9ca43df8b06014411585db053608dc3e887d70fa61e343e687a50f2221bc1f586710cde19b403b85ad0b5e188c9ab877710b221d2014ce17278e0efc1e080290a7e157c2a085430aee15f42bd8249049e) (ReplayFast.packedGroup 6 0x6e42168f4b803e05d23f1c3cf0fc61f347cc86710cd20da47528fd71e95494625d8da8915f013c45744bb9cb21484292842b0a8210ec73684bb1c9938ae72c8f271c5538fe15382991c7d488e7678e59a44639dc7368da91e62393421b8e58a44710e472c521f808247bc0bd51878ace461a780c567046d3bae78091e51c453b6e2f282909bdf129c76d4dd58b0a160c6ea91e51bdd351633c84bd0642351276fc4b91dbd36e6256850e9b43148c29285850b0636848f28db89c3f148c29285850b06387c8f28eeaa437159413185ae9d93039499a4e1d8a4614942c285831c3a47947644f058a46149471291e51e090bd609c82f4a3f7012490b518ba4a619228bec567006a08ea7ebc67902720c8417a4d858ae236127a4c5210a4a46ea7a3c5210e5e144a76fd3ab03f6080c29084bf1dbd3c463348f1122f91e4e42787929e8712c48f6405b80b647123aec75d0eaa1484399850c8f2b1e5441146418a7e190279ec56d15893cb639784af1e593cde3978521097a1432798c57b0975123e29185210a4a10b4215801f0aa2123a796c5210a193c9e29085251e4302a42f784329e3719e417a40e98e7e14ba073c0e701d21e2a78ac5230a423b5a788d21b0d3d3c0e35984e29dfb03ac9654ee79dce14ba77cc4670cc13bce094866923f53bb63be92131dcf494c3254edb8a46148476d4ee38cee474276fc1d50a1d3b6e09d84889daf0f5c8de4d89863e08e26b9cd8923ca35ca767c5210a4a3b2e2f1842a8e431dcc39047b1816e083c3b883a90f624bc2762c70f036e0e1a75ec3a9073a2b2275dd2c11f753ac6116826a9d571e148c54d23827e348a753c1f324dd3a7e207827289f71c0c27d4e998bca185274ac5e3085d3a462f784309d0f14340d685149c8306b428143e98b0601441f44e318bb60a847cc4d978b0a4cba6cac5830b5d364e3ac87511b1f1aec3994d8b814e02a41c34d85807a08ea6bec035005e3d4a3ffc03906d6049c13d87e90fc61ffc3e882e50a6608ea6bac321267d349e022817d0a77007c06c42df9af60bf46be8d27007a15c411d87d10fc61ff46c982df1aea362c3ed8029065e094c29d82e30a6a199433882411b1e014c9c18d848a7708bc0148005026209046c785810b0a0f5c33b8d950aea157421a85e51b2d0b7e014836b065e0b7a170c4ed23e50b7e17082df0a76002413d4d93897a364a6f8c41504d1379e00f80d49bc715bc33582391baf0b8c6e6c7fd0fa136ee00f82929b6b1e644094dab84224bc21e1c3c31c8935163978d418af21b1a1e1cdd9046607e410083c31af60754181832300520cbc6a24d27852a0a5c1528d75273a365a1e1cdd90466392419183c31b560c642b8803d0052094c11c87d70f4a3a4420a8d41009e36d21e1c571007a00a41df83c10606375c6938127065e094c61e8c6f18e2351411c838d071e0f0c3eb8bed0f7603340ad8a2b18e6066407193349b470e445f84d279b46349c7208dbb086a37326ebc3031bad36be44a869e9b3b15042a886be9a8b0efc6378c71071e2cba119c2331bb116ae0cc8ac484670b740148d9d0abe16ac2b8856f0ad636046f88ee31dbe0be419086791c823aac6d78e3104a600e46f1829704661f5c3dd8d4509223b5c3978de69a8b05840cc84191a8939f600b80d49b4b004400f80d29b3b39f46d28e492752367424a8e629b3b00a401e8253062636726f1c1251bc539f673e8e489d030d2c1b08a989cfb0efc99182f9228a4ea473e8e790926398a73ec03d1b3a393e12980288d3b1b8c34e4e41877e0f042f28d548b5b01d444085ac9b1735d46938d8a9c6b160c2d64e338cee475a70bc3bf0782350a014ce17005138b632a91a09c2f104c72e4de78de21afa6f1c129077e4ea417b86791e6d35a601e92a9046d356e2b683151a9300f46ce4d43857e0ad42f282929a47127c8eb488384ca00c441388210f4e1e4403b83511fad1fd61a88361180119062a486188bef0efc1e0828d27820a2a1dac7a51b9500a601483b50b5716ac2b385651bcd16ae76d85711c110ed67378e17005237642fb83b50c821d5c3b288830dbe1bd42bc86b304c21fd413083c1007a08e441787d30f2216ac0348d230b0219b613982488b574f1c1e0866d1a9216ac02c863f049e34e62a486109a4700f496448839c2e00a46ec85f7076a19044418de3079200f469182390fae1f4c41287911a7222742498d4290af211c42b4d438d0e4f1c6a185831de64ea41924d438dc63f5a69cc5f70d0e0f0469d8059049e152c4454d23807a0f2411283bf07820944131824704924dd46af866d002e15246a082930cd634e46a187d10f1a1f342ee8d229a870efc1e082931a72218c6a1488b865a38cc19248839c2e00a46ec85f7076a19041e088830922222c01e83dd104e1f6411c823b04a2098c14a824926ea14fc2a48d690d7a1862445c0291c2e3b8c2bc86bd0fea094413193751a891fd670b93c700523b142c182250be60f046ad87d10fae1f4c3f187a50f2216bc2d6863f0eee184430b85490bc6179414a824f1d9638c4025805911163514312802f0fea01d26adc3c1047208d401782951a8a186402c866e9107385c0148dd9076a19041308d5b11061f6411c8235007a0a549ce8e31052e3aaa6adcd5b1bc538362bc86bf0aa218426f1c0291c91356e70b8029076a)) (q (ReplayFast.packedGroup 6 0xea44844d81932e270c1ce890a87d7125c1f54d7f8122176c13c4d7389da10c208dc221023535ae020817a9ab3163c2c8876a9a9709f47624d37813a02648b3444b8a5e4c942254d2d803e004408b81d101a534960d684fe9a43177c2b9855c80bf017c1044c9784ca4d52223c0e5088d31de11080ef04110b7e16f8d80978b00a412a8d3a95cf1494079820892d7087c10b8af6900f201c4b58c8302a62b4a4b5c15902aa2aba403ca5d1666055c5a947bd8bde02a428484308f771984136862d049d1ede319855c8f47038c99b92128ebb0394311844a8bb319e435f44f5814e13d421845d7813a0a4229bc6231dd9144645292f50a5106fe10981be88e3084c0e0446f86960d2457b43eb80720c7c78843df8cd60b8a1b3c2b301a9058e01c91790471001e003815d9c9a102473040078b461594003815d02c609846f28d71006a00cc0dd853702520c3c44b416382ba001c19885650b46058c01a8e2b07d635c46bf8d9906ce00f418683de82c7159429b803b02520f7441387bd0fb205f46f28d71061e058a1f5c5a3006a10546c643678aca168c6968d35006a00cc0be85372551058e0dd8162800f001c0aec4a51ccd001e198800702ba38ac708826107d60c34760415d800e39dc0ae8f2d1c0d0576003836704c200ec2b2853707ba20843c888270fb21ef402685af0dbe11c42bc846f02ba19e4360872f0626381a238c565007614dc1ee88270fb205f4708446f8252058c11c81b908dd0d9e00383310aca0be41b3825107d614dc01d812907ba209c3de87d902c608e40dc8e1108df3d1c70343eb8aca148c6d48e2b096e1edc708436785f2001c19885650a4614841b38da91c5612dc1908e111d4a00f41308bc50ce204c411c882f0696375a1b3c2f9000e159429b803b02520f7441387bd02c606e473b8f471cd905760ae8de1063239fa0aec307060a3792003c00704c23772003c565000e05746d4803b07ba209c3ec8ddd02fb0c4c11c415d896e0d9c2b2804d07ba201c41040078662124429b8da906ce001c0be8eb905f201140e9815d1cb105f617c80451c0e074c6f2817d05f604e46f043678a4200f47038f4303a614443599172800f12442b283cb009a14842eb83670f1a11bc3e68007044a08ac1f58de108da0c844b5446f8aca148c290846f08e219c464b83211bc21d7474e43678a421f4411c83671c0d175e2b285d70bb2388c6fa8f0f0ebb20bc36f8f428a6f1d743d187bb0a6e0c6475784911dc6125475b453789221e8c01c856704c208e429b87d30f22159c02685ae8f771d7472687a30ace1d7424881490662148c29084991ba638941eb91bd0912474475480190a960c1c12682510f6f37dc41747a38eba1e8c6f584991c291e8e3d184911dc638023d1c75d092a37aa3aec7a30922150c8e8857d0f7615ec3ae47a389224dec24883310a4614843db91330f464f2c24447a38f46356424b8edf1ad51e8e0a48f4d0f462b862048dfa8f47159c1318ae11b961e8c3e983130fc52b861318567092201340ab82390fa6201e3c885370b5d1eee7a084971e551ede2048f1e8b0300b475045398eaa148c3b186f509c514de36f91ec8663148c2928e5323ca38620aec13902f9039e2be913280b737f4234404d8b0216142c1804d1a96016c690404d8b06161419885230a4a201c782804d1b52375417e8d2123ca451470d404d8b0609946928e1d00620cc42988581061e0664026849107ba209c3d38d731d6501360cc85830b0a201c78282651a4a387401887b70a6214dc29c85210a4a3b8c8f687bb0dbe125409483dd15d22b84573881f104e208407387bd0f4e1e440ae80770b660684026877d18ed34961fe8d218662160c6ea830d1d65201e19883151ba91f8e13182388f6f148c2928d2523ca34822d5d37d0471145e3d187b686cf074c28743318b0a160c29883311e2a0d9c6a585170f763cdc09484950b551eee29185251c42479477b45178fc636a21b3c3311e2a160c2028ef70fc6368428b83670a62104470e92a906ce14c46ea82610471145e2c185850922125424b8e1d27663c121b3c03b08223872198c7e31b420cc401c8dd4866337543f18da10b0a14c42c085230a4a098411c87d70f4a0cc48f284051a6e06646b943318b0a160c130853104721f4c3c887d5100e1f5c3d287bb0fa21ff43f18da10a6a145c6928e89024e0b9417183311c3e352c9c581990922056c8f6819f0dbe16cc1b3807b1a9a1dfc1c7821101c236d43ce4e1f8b0610547784d73a38a012c03b4d4b8a4614946a591e51a6d1f8e2c285830b46052401a8d731e4e38ac3f185831c3e3cde70e83fd08123bc270fc5210a4a10d48dd8e1e9e4f168c6ea85850b0614c429a87550a461d8c78286f50dc6138c24884b51c3a00f49104d738a4614946b94eeb8aa2150c30c4dd58a4614946ea4ecf813a0a3a75cc30d1d71396617e830d1cfd38fe3d388309c5736a479b8e6c9c471484292809f0865359e0e98521169b12c428744bb843a4782252c49f1dc500d672c8ecf006a36a2247c4a51dc500d625d8e111cb239cc9118e2b24a237443f18035091e3cd23f1c5230a4a16142c18eea806b00d47938e3f0ace089429085250fc6175c215403581223c9c71f80350ace148429287a90fa208dc8be918704a2095c17c8d671c4601045a681010182) (ReplayFast.packedGroup 6 0x4f1e9e393fb0d89402618c9008a8a7177c308452b843a14aaa28cc65187e0e5c627544f86460c943568176a89b177ca25c60f0ab9505643c8716a44f1da43b39415244e093aa24c5030a1d511e70393250a5d45e68bc852ea88b1d6ca00860d1b1e431a6a8c41904d128ee0a2848c946b28ec6a8836106a228d251dca4713ce0d2451d49fb93f60e8c1d489ec93f727ec1d08a32a8871da43ad87670ea61d8415b8733045e1aac31b85e922d50fde1fb8066a88317ec6324d6d9ada01daa1fc0130042034a9ddc00d277550f60ed84b103a950ee0b381d489e3134427852a38eb61d849515439a58608d252cca5d06962962a1bd3d5069623924c8c9c1069226424c7c9bf0692263aa1ac2b5283e36648ed823105060b9c03e54338af21842a18c0a5281d50be2a785550c79507e1e9941e9e3f1da43ad8767056e3c7ca07542d96b233041ce8cf4a85704ec0bb53e781e6177c22c93bd09c64f9c30885cb285315ec20d53e78eb61d4c28293e6a84f106ca12c59707f1508e22c85030a020fb424e84e2a84317ec91f541f87aa4e54a0ec0f308b1506e3bc877b19e150660778066a82f00bc8c853a395860d2c56d4cb999724e8aa0ac06127e10196134806527e1504e10f821304322972a08c5fb19e9503e2f48292a81b08840668118a81733c410c8ada9e0b07d478253fb8a7e4feaa04d3f104d9501e0aa8ce2a80b33e45ad839d1985500e3ad87530d521ccaa00c6ab1e714ffe1c583a107462d3a9d8c1f527614ff656c820d16b14fee2a0863ca6a31da43b3876100ce136c1eb9350a72b15349ca53f18ed21d6c3b3875327e14fe62f3842ea7ef026c04c8208a637026c98d53f58bd20a3a9f9c0a504114fc68f1824ea7b34f647e453ef8b1e166413853ed838e03623ddc5d10ea60fd43dd53eb88ce49fa9f4ca5f02b22ac2983c1f3260d4f9e35e8734a7cb011406c93e3803e05da9f0c1ff07114f7e3b7852ea73f07d49cf4eb981e6022475c5287a50e14ba9eec5e90519015e02b8192a7b70d441b08ca6a7b31aac3994eb385d23aca9ebc6ab0d094f56477835112f54f4e35e8732a7a31cbc30c53cf845a09a29e6c5d104e54f2e10e852ea7933b1428753c78a96154431e53c397e6107c5fc52218d7a48829e0c75b0ea61cd2980c2e926012c5658a8b11071e2fba58ac3a107162c529dcc1ab27154ea623393a8a76706cc14753b1840a04829d4c61924fd4e7e102811ea7330ffc26d53958aa618f29c5c75b26924e0c0ea47af833e0e543d753678d7a4d9a9c2c08904e14e0e2f48ecea6cf1d6c3a99366a6f7163c2ea5377811209ca9b3c7330f6f177c30a46378c6e1eda9b0c2e9070948b60aa8529245a066a9abc01500460362604c34918114d561d78b16926b24cc49a8fc8a68b01140bb533f8eb61d4c3994c078ea61d8435386f48feb1fd4603533584620f5c341855ca653104c13648e191be23842ae4947928a251c2ae531b83960362984c22f045a3aaa978c7730a4d4b8607f8208a5a302841474c1b983a305c60d82190a564b2e9928e06a593475c28152c1984e303c61792bb9bfa4b8470352a38a0607f426d528d82ae0554591528790ce02fc88991f8a5074c249b5527587522c6a938c4670b861972917d275245d49be0aa81c2a4d31424938525b8cba494620a827296cb06342644b39a4a22d9459c525182a605546494b6582ae2d92911c219042a283a71fc051271201d671f80749e3f06bc78f838499730d841a48cb8a443142c39a51f984260e6492d4ec182aa3b028f0c77d0a4d45461cc9150a397160c74551c580a2220471a51c3a2d2064a754c77d1d5214ba8dec3ed0c792fb61aa834917d9461e01e8238a2fb1d6c3a98736a2f3455408241e183424a0c99441c590b637f20e1c1c303c207126c7c75b0ea6363a8a8c19f23f114b63b9852c9def150429f91cb1ded3e661b18ada976729e45e5834917653bde77b811e9e9b027c06a4f4780ca092a7a0c06104993cde1aa8b7c9e5b0d2c5414f2b8ea61d8435a85c90de93c9e0168f669e3f04f41044f118bf62ffa787c13905e505d68b481749e0b081408c4ef781e618f2440c88100e93b8e31d84689d83067c4584eb988c6048275bc1b70a053ace0d583849d5f307c2fd8c229d5703c41694ea990d621ec3214ea5859e18f26d1cda3182b3a941d1838b18293a96605839718453a86078822102413a7604e80d49a4f074c6934e8988c618f273fc1f303fe046273bc13d05e5399e1c39349036603626d1cbff1b462fba730c1151ca700fc06a4e4d844207525c2cb850c022f7a715cbcf07622c22712c0f11c47088408c4d2397122c041d48b7c8e7708b439d469587921a523ffc4971e2112962528d22860b0c143ff4e21a6da4c6a70fcfc926cd1a762b1869c85bf08cc16f4de38612378a417c565105d35361898d4c9c3b1dfc9434e1b84364a32296c3970a5934862c78d208f4708743d147e38ace1f8a0bec03902f938662b292289c230efc7554e0781d64b426fec1a5254537d610e8ca88a5714642954d7f854235fa6eec3a524d1375e01791869b2f09746cb4d7d807a35f2241c6d909050dde1ce83769bab12849c14dd384224aea44ec3c9113936d61599344895712ac9bb4da981e6470a6d0c52122a136660f981ff023d36066c08d99134a0e3c48a4d998722)))) (q (q (q (ReplayFast.packedGroup 6 0x143c281813b028a0caa573d3b1260e1da40908ae701e24fea60cceab285e2dba608c6bb1821304e3ad87530e66363c608c6ab218d2fa63be8ee696df186c9a84abd86962af2566c02f231e08e2546c03b093246ca51dc6690d35251e3418a3a91c300e47ae40bb959a2d62032c0bb00ca4faa31accf116b6084c546447f8426202a05dc75300ca1d6c05d86350c764c2447082bf1b1e51a43998737019a3f541eb83d30d7a1acc044847f126923860448ef711c124d6983944891c302ec078806516de088499f81211b1e1aac20986390c6a09b416787f7126a251c1a888e08fef2b2c3fb4b6f817601945b7841307fe10248be8be926ce11fe07893090c7618d43b084e30a1e13c478284db07ae11fc7e44be98d7615fa278c50f09c61da43b381171faa13c47444b6f8ea602ec984863b0c6a01943ad811d260e4d5c9a68fd516de172c9ec4b6f8c7645f45b784dd095a509a5b7c75b09c6143c281847f1b1e3f2205dc0891dee02ea565d13120e20a5c8154a59a8f63b023fbd067212e0a6c80e47f58eb61d4c3998d8f16dd02ee3a98065017608848d68eb90fea51841bc80cd057d0de63a991ad267e1874870837927ba1fda3fac0bb0442019475c87530eb61cdc8d6861d023a4c1c06181d3019a46ec9fa938b06f21fda05dd11b017518ce3fa8a8681774fbc032941f18260474a0f8065286a18cc9fd936727062a14055861d01763b045658a59211e2b343be8c188177094430e947b01763044a1b836128fa423a319d3b1260e0474032875b0ea603cc3198be90e6118ce3ad875327a618cc3ad876109c6143c1f692872845304e6c7944297d31aec5b7c6ab0c6d2d069ca8463283d2bce99292ce959b33041cc8c1c95972d145938b5b162e17fc13b907c951b2dbc67b4a858eb61d4c76287330e6e1af42874a5999ee33c49eb8c6a93230d44650496b8fea3cb4549488794b22d02405c77d280d1fde3fb8cf319ee2b744c8877d043222823fbc7f70eee202c293886b10f619242ff8be518362a1a405cce91982335c62f8c1d083e17fc13b90788fef318466c8ceb19e2502ca0d944686f31fdc4b583790efe202c90588a110ca216c2ff8c13185237f4618480b9a32341461a8ccf083e0e342ff90dc86f3346c61c8cd31a3a0de463647f7876e1dec3fb880b0a32087c90588a110ca21ac1b0887b0c961b8443985ff151a1bf4542480b901648842ff92c117d1202e443880906c22b2a3fbc7f7241621941b0880915222b34552880b15e51fde68b8ccd186631a468187f7101543869dc832126813b06a0993fc983351fc8708c1d1832302c7608a86a1c317fc87088a107323302a3fcb59280e2c5a5b7d41b16dd02ee17c861d28fe2c7c4098815102e47d48da87f110f630d468e85ff017550de3bd836114be501c5294c11963a47d41b08af4915f15ac4574b1d98222c741c68b4a94b30d8452c54358026008406c54078bfe2282681cc69199a340c61982771df94f5610b88f2932333dc2ff8c2088df11bc4c88361158123f69ea88fca7af2b6ca038b5aa6531d6c3b093d680cb0194a1b9435056a0b3c0449329233d51be7de86e31f8150de03293090c721d840449435019603141598eab048651bc88d9480a7ab50dc1b093d49d133a2427154818aae00941e883d307ae022498393b10836475426d85d305ee138c35e8324a86b019404485df0c62502630a93f18ae609ca910c77f0c91454635e8feb8e6a1eee258832c80cb0194328864f0c5e18b43b487671fd6454404493072762047463b931108361eec1fc51518eb61d4c9104feb80ca1834328864f22a13f9e7f38feaa5474784929d2530c8d3bde2e982c69d134a8c287406580ca02242ef93ef1d1101962ef80651dee185487f80cd01da047415a943505253bde110941f0ed21d6c3b387530a8e4fec35d8ef701e61cd406181cb03a60484104807d253f04f419540658bbe1d6c3a980650d663cac30a929f065a0c9439a84b127cf04e40bb5287a76a136a032d41f0bbe1d84943929f01124ec408e93ef0c7a5024134822d27e234840328019289e4f9c34184daa813177c04493ef0c7a0474a0483f108364f9c26e9310a50f177c30a857322a30224136811d269a4fc2635cc1f16b645446614c0f99e62b641a88ca496df307c5ad928719852d263be88a08fdf08340de4645981e2d241c68b1a858f1d4c3b082ab8d661bd205dcc6b186a34745b78ccf0efe191413b87ef058e0aac05d85851d1530461d2838f1821303e1d2838f181d2bc620d91bd09c52b2e5518a8f15e2202c56553b3a3b24ecc8ed547f968226449a183a50fea2a4aa3ec3a5071e2a12a3dd413042e084452f5479a8f20e441d48b48a8f333441c78b70a8ef02ac15a54758df206842744b4196820d24531547385ee0caaa38c27d056d51be3ad8761004e513435582eb065604ec342546d8a5e10fca35c83d10cd51a63ad87530e66363c3558fc8996b09f49a4499188de32d247ec99111f946f62cb91bca8c3179c227842aa8631da43b385e9052650c40508208a5630874a30480d8426203495854678a061432a32ce0728c74c942945461816e46c2a2fc22f0569517652483af145d014e0298240a8b705c40ee52e790124b9a4f8c9f113e60e7451f54598bf64daaa2bc395072e2d7aa2ac09d056d27c61c883a913e1) (ReplayFast.packedGroup 6 0x129c170524589260f7492292698a3614743348474a493026404f87e0a46b147c28e93b682fb09840be52218a3614740948476a41f01441f3520d8fb2375a8f4c4b523f5469e33882e2a32300bc06c80d3052a04048c848838b0a013c40f88830fb64cba8cdc6a30d5e18da8ccc60525293a460548e908b8317042da855ca31f1b5c37a4de78022379a89bd137049d45be318916f226344c416a518b81f209328bbc01701ea09348b751618cc6451c217467b8cfe19ec3b5504d892641328a4ce950cc6451e07a9166a26303d414851038b2a0932870c6750ce61daa86ec20f076202d40e050d1874e1e7284fc16702da483a83ec787231941e61c281470e1e1c24243506581d64922369c6d50da6157282ec607289541462e98272a06f1e1c90a86d30d461bd244cc6230c911b962dd85c721f112163bb93cb10d221ac44c887b0dca1d2432544078c5e11943c28221080d01ee242850280f301ec0008078858f0b1c130825b2021166e2cd876aa0534db4013920f00b20b6216dc22d05b5056e01c823922ee056a809d0a1219a12647f64ff1a142430c24a8fec9fd707dc0ff80cd1c9a50ec0b6935c9fcf1ac47c2c50b0e713df63ad874f0cb516e63ad874f0b72196a2e2c5b70b8643e22dcc5b90b8a43e2003c0071ce53de62e78f758f0e19820b2c571092a04a49c3415f82ca000c0af4f6d883e188c3b885fb0df2190c4478811109213ac7b5c1e908913d961c88b069ebb15ec3084f5b815221648cd80269e8f0d741a38ac09e732c245e7839d17713cb61c88b729e3f51e4a164ef78efa1dcc67c4ee789321cc2760d0a31f7a10dc85943eb8ade0faa75cc28323d12e1e2f48b868ad315c42b4493583a624d275bc77728353ace37f94009d4b1c3c9804e898c524a723f1c02f0fc5363e3848eb29a371c0c93444838b3e3d1a0c7c18f090524861de91a68307061c0c142c7a0ba094c814406580ca248420c82c69a331b8c8604d05822a197266cc4190cb92d068a38b4122920a647df4cd38bce10aa667d0230e624272650c5730c2922568f9850928551a862b6803b093222543504c35986a3f9c7f84c9788ce047257bc35f15ed30e63be918b23c130c60788118983716641244c19994a0d3456c4bd9994e0d3456d4b878b323a925b7c56700a22b320b1cc97183501960b18065023a223420982c69683451c14d9148963f433c322cf7f04c640aa05dc64501752246448926695e32f245d8834b17b122464489220958b2c7460f417f82fe3a52542c57b0f6d24b611782b68e6336142b8803d2551058e032875b02c61cc479c89298d662232398c16308ce1cc432e85cd12430194446490184be3daa398c16308ce019498393b10e622404988891d89c22232480c4670c9e18bc03287f5883650943b3c4df11191cc63b4876718ee4d321bec129092a2b120b1c92d02c62474032837d0e621acc9bd86bd0d5603343fa8b4128e213c44808929043e24823fac2b70bd208bc3a9875b0e6e032c1f080cd018a3f243fa855d05264fe42cb841b0222045c78f8b6f0a1e475c75b492d82c62474032837d0b320adc167920d28852476032837d0e621acc9bd816301961af41f080c5056624747558b41125a118c088811707fe3064271492d8bbe2bc248ec0650d5608b42cc855b28991cc60b187310eb61d4c7f54731819a032c31ac32d27ce0c92229c4ad26210de63cf841a82c732841be875b0ea6058c02383e10d7a1cc20b1cca106fa01943a98ccf0d664dec66c8cd30c6a08848d681d30396058c231946106f21acc032930928d213c448e892c82c73284110806506fa1acc9bd86bd0d560be420d8a85163e114c27183d3018603240dc83f5099a009c0928f631eea3df48b08f5b1ef230e424a8162963f155457844538d560884542938300ca1acc3fb845316030d3c5c34a8587a61da43b3863b01e23f24104801b09aa509231ac37d00ca328466c8ccf19a61acc9bd9357286a51a49c187f7150a2c046188453163e18d42d38f7c96032df45808b83240e2dea2b4c5690aca4142681c5670ad615c48814cd380ca1da43b3859919a608840e58d0302223d041044d03824203c49174cd3845a4d5c9a6946919a53366650917c99a716641254ccf99424cfa666d0d109323fba650c37d0f6d095e12b8e8a98db00c48d94c6b894250aa634d1990ade15c4853437d86fa183c6c7469f8cd61a7a573c4db09c50df61be8d8e926b0114253942a86fb1aec3ad875306fa1cd40e9832c89e3114c7be8c391ec5114e22992352021114e131825520b90df635d857b0ae6114c49a81170eb61d4c278837d15ce12c439a4c1b9efa09847b14ae78d760cb21bec545269a150431d8fd501e2019435d85430a7e1da43ad87670ea6093475585d70e6a306c1be90f1065513c635d857b0ae6114c49a85410c7603c43ad875315ce137c26e84f10e692b9e2bd857308a60ffc49ac5410c763f543ad841b15ce08849a6942509ba133449a90ba986b3fc424b8499213d114e2b9857b0a824fec079846302424c1c20d8221237a114c61a453b802214ea61cc26304ae3daa61ac75b0d76150c3a987350f76306a31acb1d0c69306e60d92c90a1d30ce334869e986330c47c28f6504ae3db2618cc31206e09748094c3184aa098c8324731895a1cc2614d06f212a0a5c8144c1b8e5e)) (q (ReplayFast.packedGroup 6 0x266407482a9138a1dcc37d852f10ce444c43c83db088a111c4e08587121a141c4d686bf0d1e1c5c21a90ec8b0f02dc0e0444781d251cc4d483db088a1d24467821d055227143b9852f10d221544bd929109be26ba1edc8cf28e626a410e82a9138a1dcc297886507ae0f540e289b32536266428f936f07b626bc368897a87b70f6c26f89c087b71b344bd42a987ae0f540e289b3253626641dc8521119e0874a3989a924ae039428f83c10f0a3684381890d0ed6067c15489c10ef246c449d860d296e4ba2154c6d712f626bc0c692b681d3233c10e947313520394074873f28c61122074c8cf28e626a4a5a80e5043a03a4154843f0be607144d992570a5e21944338843222611243a483db138a1e148c643db87ae0f5494d8999038224342838e41135a1d3c91285a30b9a2f344e042a9a8e626a446780e5043a52d407481c51366495c45a83d107aa0f5c05b890d1a36141c72089c5135a1bdc3b9852f10ca219c4218879088e11242c38627055210ec84d42a98c7e0f1c1ea83d7087a1c5c1ed84930d1e1a343e69119221e21f432a85a9222d0716a5a88cf043a51cc4d4925701ca22d41e384e5083e07142f980e9087e10f405c80b3127618344e2850d0ee6465437c849110ca219c421885b10f2111c22484e70e2e161c31386690ada384a074c83b107e210c43580e908910716a3989a9083e233c10e925707aa0714a5d852f10ca21ac6fe9153127602e47e782a91f8552ee3b68779244a17344e04dfda8e626a442d8dfd133252e613e82ba838b233c10e92570046005406a80d3038a4636a5b918ca96b51cc4d48023002a0f54a5a80d3263e26cc20f90b0a96f104c91241c5a8e626a43b6874f0a5e32d443281c5133152d61e883d51d750aa61549358a4af233ca3989a913760f441ea89b708d21df492b85f325fd52ce1ce936aa96302dc25d54738c7651caa57c9990df252b694d89b2a8e70f4c1ea80fd08bd07f60fe81f503b100962ab802528e552ae8958495201952a61e983d50c5e117aa53c21d0a2152963178456a63f06b498f54a387a20f540a152a5a6b24a9477e513581fa44d2a50c53f0a9616d49fe41a7834e059c0ec549f8bf62d22a4ec79f26394ffe1d4938ea72f4e3c9ff9396a9370d8c1af8ade89f31dac27c9494a9331cb4393876aa92f087450354958cf612328d8c19f073202fc8d8549387224daaa48c213247d522e5c78e89178150161aa834317554b8e2ef85e10ed5112e075862908954b869fb92e09a7314fc69c4d698ae235a2820c5790cee1b1a796c2cd25c63b6a559cfc90aba17948b34a61967229840ac8ab299ab177c2f292648aff1ad42bf4b4ba80a3cb45a583a919a93cb61c78f2c8f9f15043e7503f82ce0caa63acc7529160d241a18c8a9a0719dc24645699a0615a48208561207d523e35186af0ab9523656f83971591522e559833f15b5522698e8662994f0ebc6634c7598ea2b0c1aa8ca6a90f1e1c9db54798bca51e253dc55114f552162ec8322a90703cc076842ea903059c069547f818e4d5aa2ad455057d51f63a887610cc151ee30682b6a8f33b6c14680a105b135262b88d48a8d31cbc9d254598e5e50caa26c0f105b14bd6079862f08ca1f820d0c1a125e94b9e2f282b30bad435623387870b9a48c242bc6cb0312188c072844910ae1322449c89320560a8c7df4a7b850229ea218c5eb09e610c27fdce91249610b27fbc0a308a210b21dac3b50fad3fce184831b063e3fca181c303060e0c6486a43039ff60c0c7fb47c1a47a07042f987c125ce0ada0e0c19f073a070297ac21323924bd4274544b8a821544363538fa71e4ffca2b8b44a5a713b4255485f8a464b4a423c67d05ed1bf62a1861083c715e430a41a5883e1bf40d28dfd09d6217c0f1884708914e6e3348129273511f60d8847d09f912e625c94498afa0f8257dc22103b1043665c8afa820f041c0f1810ca88f0eec0c387b4a8871dd40d08daa89d714bc97a84eaa87710d48505437a65a116a9b0c70926c150be3b89458856302fc30082b09837306c4198660a7e714fc2a586c6a4a7494c90951938efa464a145c28b01424fcaa16c6251dd94b1e3be92c72425469e27784869b9b04c46e691a6a4873edc84e8437215d410e9219042a84f178c2184d6f8b7a17242ae42df85be35ba8e1d1c3041150962aa85470c31508e4a384ab064925ae4b58632a83f15cca0586109f330d7c7cc541b95f60d7467b4d0f8bfe1804687540b8a9215042ea54078aaa151c30854018aa6151430842db845e0b6a9fed0c70cb52a461a48a90986745a46b549e3842e086c4f142e38b0a0cbc12d85af10fa1f6c3fe8241000a0b8a2d5c56f0b5630ca9fdc57b27494fd62b382631bae4b0c6ca4639878218e43b553ef844203340ed53b7a18e19828d8c213236106d60da93b6a7d7054c64853e38a2a4d7a9eec1b70e1e0e129eccf33092a3b829ebc5470ab21afa9e9c5750d7d4ee60e48176a76f06c4013539588ae11643b0820509b54e2e3818502a53706dc94d53678e0e1c2c2ae52458ada4912053c0a708614d5e00793e2a6a317ec770532f8a3e146426e8cfca64b133424e84ed1ae6154424353018a3e146c04b85dd08494b262a48614a583074c06c52a9862e1a7294ec01902ed4a5618f87e299ff147c28e851919fd4a1e25391f285c3) (ReplayFast.packedGroup 6 0x1e8a210c41f23550f46101876a878f15c48c342a983560e020f6c30d1b0906f628e851b08f504be0058839084903a69ff939680a7163402940258dea008e3ac8732802b005401183d307aa06f2011c9b70a3200944e280e912ba0ef41eb89a901d6008c4d98da103da24340ce82130a5221942c38798804726a44db8015004a2714074895d0046154c20f8e0725762114421899910ba2194154890d25ba06ac14793ef0a1626b4097846723c226ea154c8850e7a2f1a097c3d107aa43bc1eb910f09ca00944e285450922124c23684950a1e44544d790012682137c6ba4015825e02ac00a89bb119e03a44ae87a3136d04be4db80151376233c074895d025e1e8c4678025138a0f5c1e389b31b420aa21e3c8cf078e1394074895d002a26ec467921310ca46d48e78275004a271428786c925ba26621e3c025138a142c154c0b7121904be467821d01d2257400a89bb0c4a528c2f98b48802b005409741ed87aa0f5c9c54015919e26dc10e801501d225740f682a928ca26ca154c025138a183407480230aa60f541eb929b084107b6467821d01d225741ea83d7127602e495c92a50f5609dc42189991c0e52b200ac8cf0046005406983d5004a271468d89b301d225744db821d28ca04be1e389a8825b08740844025804a17cc4db877305522434074895d025a26dc3b980e912ba07b446780e3043a14bc4359153025e130e055810883db07b4097c12f004a17cc38980e90046154c1ea83d70a1a180494d893b08430a4c15d412f804a0aa448680e912ba0f540978507136617ec4dd84c3119e4bd44d492cb0841130e4db82a9121a04bc28389b301d225743b9821d0a5e21944218e07135200942fd89bb078f18bc1ea83d30aad04be01285f3136e1dcc154890d01d22574096d31f294626cc05581ed119e08743d1852f13762194421812d025d07b601282a9121a0334300893a804b16a44dd82a9121a03a44ae8025263e26cc09781ed084104be1ea844b26b626a2012c5a913761c4c074895d004a1394286812f078e02ac22589a91c0e107c422883d087d112e1e983d529490f1e1e38421a5e226da1e3c5a913760aa448680e912ba21944218e07135252a40ff81f7287904be01285a9137604bc4db85a913761dcc074895d043a14bc0f6c865108604b67038461135100964db8773055224342ad83d507ae26cc94d8999025a07b4297923f10ce0e6c1cb8879127625a438b8687078e074c01243c781d2008c6a141ed936e16a44dd821d025f119c467412d855224344d98507135a0f541eb8e410eb626dc2ad80e912ba22d41e98457135207b4096821911dd04b607586290ee614641de83c707a20f5c297844b10ca219c421887310f211242c487170842199c34b87c910a204b487984371fa104b6261847b025a04bc3cc41ed81d22574154890d07aa0f5c720875b07a6115c4d480eb0c52141c4d6875f253626640118553052606b429089b70ee614642ad83bd003a02ac0e881d303da033446792e1043a0604297923f10ca219c3cc883d06de110483d84951fc507b64cc80e9136e1dcc4ae893b073607b22d4c9b701d225743128c388b0f25ec0c388ee8ab70f541eb86fb295d0aa638982a928020f4c1ea855b0c5e155e230845685530f4c2ab855b055236a44dd455b936e084c3b980e912ba0f541eb89a90a5e21944338843222621e470392cf13664a6c4cc81c1087252ca2abc9b704261dcc0dc871300460f4400a83d507ae233c06981430a5e144c433929b2226161c4cc42a981d225741e983d525d6233c0dec463283903a62ab81bd121a271415489bb01d2156c4cc86fb0bf652444db455b81d206f42ab89c5055226eca3989a9121a0f541eb929b24d626ca074c2a901d2155c0de89c5121a15141ce83b1133224ec944945328e10aa60de80e90aae271448682a9073a0ec44cc924f12750aa62ab80e9037a24344db821324be09d44e283d507ae20344cc929b249e26cc49d86f924e506f607480230aa60f541eb81bd0ab626cc94d82a91376497c30682908553156c4d982a90e060f541eb850303e614144d681bd253626642ab890d136e084c07480f1003a15142a9854d0c7e472430a886722261ebc4b4806505b249941598c31011209322add473135203a41ea841f0ab626ec23390ae8ab751cc4d4841f037a155c48689b7042617cc2a285530c7e188c3be91c90c2a06944338999107a09f4a3b843e837b155c4869473135203a401183d1002a0f544db8213037a24ec06c8fc708ce26ec311880a837b26dca3989a90aae2434a388999033e084c1e883d50ab64ba47e389bb0156188c3be91c9034a219c4d99113055214140de89ac8ab751cc4d48557121a03a4a388999033e084c23389bb0c461df48e48867222606944d982a90a0a26b410982bf015606f60de88ee8aaf03a41108557019a30c420a92768aaf03a42a285530aae48042ad93a901d2155c900855b04421e1423392aa8aaf24eca3989a90a8a154c4dd85570c2a17fc1ea8d1b1366107c85a4557a8e626a44dd893b0a8a154c1ea83d7138a184c2fe9097216a0e6c4cc929b083e26ca27dc21525e5111e2fe936a888b45549ac43db843a2d22154c3d507ae13ea0e2c623169103a6074863124ad03a64db88cf28e626a42ab854507a20f4c1ea83d7043a52d40e289b32536))) (q (q (ReplayFast.packedGroup 6 0x8b4117905306d641520dfc1e1037e24e44a48917126e0e440d2822d20ae08fc49941bf83c206fc108838913a20e444cf43898422360411788dd056a1e0410f81a501560e241c892f9118d0e260d292f911b508461c48d80837f06fc108890b071326d44e18773045e0ad40d280ab019a232c1bac0e30607087499b852e842306fc108891513a2517c0558781034a033470d88da84231dd4181881510f20842181c79d26864f52108c77503c208bc10892e50e39084637d8210837f07840dc8d81037e067c169c997042347d44cf41bf83c206e46c0821106ea06fc40c88a71ba626d43e3822f132e26d437d877308e2491c38e41bf8f8a07840dc8d8104220dd411781bf136a51dc23841bf8f8a0dd4118822f1ba6205443c82d3133e11c40df80ab02920af42f987210d0e0cac4b08ff3060640ba1bac231127224dc4a087751ba61bec0cf8819102620543e2880910f206fc1bb871b02920c2c343832b12610cee11788b485a7374c40a88790eea067c1179493248e36aa108c1e1037236044a489a5033e270c11789d10f0251dc6d541e183c2270c4978347132507860d28231045e0e040d581e104220b4c11f855b045a144c82d42d392f20ea44824211923e0ea447f41e1834a0844169823f03c2245a108c231045e0e040d583830dee156c4bc893313062414108833a83c308c411783810356156c48f892711fe1dd410881e08677510c92392ac85a708b41178231070206ac2ad851320c50a7e2f992bc834b238c116822f1d56069214dc6bd0e7106960d288e311ca23f423441a586ea238c14f88e5046208b4117930926da45ec169861d0eb6235c06e81ff0712231c3be822f1196087c0d288bf071a41ac811829b11210696465821f118e230c28c81a5077608c4116822f21a641d419d9060834b232c46388d1045e22ec1c8945f056e236c6f68d1b034a234a14fc29f11f2247c14f8979053e3ac447583510ba626fa14fc375043a32a414f8901846208bc16dd08106d641aa14fc8e306ea0a7c118822d045e4db48bd82d30eb64f844d0429f843a32a4472822f05b6266c14f893728be0adc05585f325d90a7e117890125da0a7c1529016920308bc14e82a3202d0dd647188e5139223f44e686230a3e08c4116822f26124db416988d50eb603740ff8389130e267c4da83bb046208b4117877f04364204835905906770dcc19cc37506720cec8ef48fd845a08bc8bd48f9845a238c1178251002648ac06d48f592220e3c4cf48bb9196231c1c788ba91e323c4481838f126d23c61c683a5121123be4a189b9071a268216dc231045e0e041c181ff0eb60b6a472c0fd0c760b6a442c22f24c5078611782b7056a17cc05581e08f8f1f1c442430382920c2c18148e392b2238c1a4894c855308c411782a891bb0334a2f48cf845e51ea462c22d20ad22e60b893d6916b501c15b44478ee2111a181c231060640e2442c21310e246522adc1b70ab5099e2ca826723cd21ce07993a090931ba4377876a8fbf074c04f928a8ef3194432b90e08e1b1b542d0462983ee07fc0ec45c1802a1c2438685c08b0f0e74647455b846208bc38783888aa7084c05b91788a9b50fca2f44fd8a0613f438185148a2314441d183a116cd144664a83a91669112e7da909b087642d2224c5730c210f5e2b683dc87ab10542a643d3844250f21dbc787244900763688778802b007400a8089076d007600a801d076f414447e401d803a23d445c821d00d210541db88f9089623c407292370a510ede10e83d307aa1df4909886b076e454c47885530215005600e88dd11ca0d1c00a401d803a11244c4401d91fa13842ad83d7003a00541a48977031226521ebc219003a0f5c00a834912ee26044bf851123fe26146d089068ab7137c47e42ab8f060aaa2a6c5d304e111261a48014876f039499942c9a04620bc84e4189872247d2029c253120100761ea83d7253600541a4835d0b0e24644c2801d118a11244a8898907ae0f5494d89850a36085c1db836911fa13844bf920b10d221948fa8855236a216c26f8981031211b43cc84c9098e06743a1874909ce1e6c164805304ea1f7c8ea915b132a0e9c7c4444991fa51cc4be8449131a18c47bc88fd082a4142224c8c50efe188c4c4841f264d007600a8349131200541a483d707aa4a6c4c2835512be156c4be835d06d2161c00e8849131a188c10b91c910ca210c20f8448803b246447e801d0a9a093c4a88629131a173c9c246298ab625f410b89890efe18a445091c910ca21c48da88431036419477e8e89259e499c029829f22ba3e222adc3d525ea156c4c6861d00ca26244ca85fb187121761d491f48b0f00541aa82170692161ca39885d01ca25f242ec01506920d7447e8919118a214604490509093435447e48458c4a527a2c3c3d512a2257c07180eb118a25f497a855b131a18740328587131222842fd8994907f124c885483ba19a430c24990a09073432ca1d90b090231d6439a47c9a92648ec90547af871a47d23d5c21d0a5602e497b477988da2d9239fd1631b291cf6032944c8ab70f4c1ea855a8d9b08840668c308d2f087496346679c9a39fc20a8d988c4f2124408841f1ed649b22d4c39d23f91636a0a88668b13464c44745878f021dd44e9455b81e6117a2abd29b0a1d154e06e84588a8b18945a4447b816e) (ReplayFast.packedGroup 6 0x6fc117947b037e070c2aa8021085e346c009893d127e107c84641e184a607840e188dd1286004c49c894126862064436821f2391094e11781e1038623742a385550551078611781e1056e17cc15a8013034a08b48339057058a094c46b88cb1122087c46a425384a6087410d89b484a708b40099057045e419c1c48e470156094c13b877d0efe26d213bc9b90f022732129c1a50586050c1628373077a0ce43d9898a83c3004c1c481e1028606941de822d045e22fc4a1893901c6189410d877f20ce415c7238373067224ca0f0c1430026069411792d6828708c411781bf23b20b4c009c253067622cc118822f037e476449b81a504ee189431f8013077a151c2aa822d0c2a0d14261836d06d6050c08a89390efe07847b790151c5241c402782550ad617d448b858b04da168c8b2414384a608c411781bf23b20cec49b83450aaa151c13b863f0c2a070c009822102860692261c34504a60cec2aa854704ee18fc30a8231045e06fc8ec89370386004c11081a50986050e0a18509127e4aec231893c89870d142aa854704a609dc31f8615046208bc0df91d9067624dc0098101022a421c80d81e1115e3dc21a2c253046208bc0df91d90676240449b433b84ee18fc12985470aaa08bc154c6150fed09de1298013038608c411781bf23b200842aa8345055209dc20384c3085e346c19d8997043e267a13bc1a50a8e155411789a10c2a09dc97d44c38552070c0df8013046208bc8ec81a500421554203842f1a360cec4cf899b28ca26721a2c01304a608c411781bf23b2119c477433b834a0e344d392bb13610aa61298013038608c411781bf23b206940108555126e250c203893d085e346c95d8344828707740ed9141028612fc39c4253802623740e1423f81e61f82108c50927dd004e009823f06760e341c582531262237c1548210868b094c49f433b867608fc00981a5136a094c49c839312ca0aa43d589be867708fc0df8013045e232c1c6947b117d08fe118822f037e476411f89a30026265c1298937073e0aa44b0423f846208bc0df91d9047e239a14fcfab052e3e8a11fc231045e06fc8ec835112e9006e05c85ff0f65004e00d8013047e006c0098231045e06fc8ec8961067e25d211fc1a5045e0e341c5896d118224c44b7854d0689006e00989b9046208bc0df91d9132e25941c98939119626d410e81a50c4a038c1179213169221ac2f9915309860af2009c51300260aa44c788fa802708fc118822f037e47647588013117a24ac14f891a8027006c1168013011613c214fc21b0ef60694117838d0676169c14f89168a270aa447589bf06a225e2154c1bf04620aa21a2c21f053f517c15b80ab053d0cee118822f210a0dac837423f846206fc11f82a98d660c9211fc5a30552168c0d2823f06c223cc45b942d11ed0aa60d289b5119650b44dc423f834a273c46c942d13a9070e2ad823f03860cec4da41c3846208bc0df91d90a2623d411f81c3071e0aa20e1c231045e06fc8ec851311ea1e0411f85190ab60d140e181a5077a08b4484891306d60dc431282b720aa17cc19a92de868b08fc11781bf068a51ec2ac4345868a26d22acc23f068a0cee11782b70be60cea1a2c905046208bc0df91d90a2623d42ad87810ab206941c789a10c4a0d142f988a08ab7094c11f45138a26156c8fa89788ab7144c118822f037e47642ad91f5132d156e46281c3047e144c2ac8389034a0b0c1628519037e0ef41178373067251ec2a64559843e084c485454d8f021df44dc4513847e08bc0d28911056e094c2f989b51c3a27321ddc62511210cee0d2833b12150d16496823e84a7233c0df423f838608c411781bf23b208b411f8937120625040cf821304a60e2482b8933034a0b0c1628519077a0ce43c0893884a708c411781bf23b223c449c423f838608c411781bf23b2069413b8909047e0e944cb423fa86a22120e1c23f046208bc0df91d9038606fc0d2822f056e17cc3068253121626d419dc9b904261512129c22f068a0cec1168513071e23fc80a825320a50d1611f833b068a0eeca2f822d0a26240408a82688a2708bc83343bb847e08c411781bf23b2070a1a2c231045e06fc8ec854d0387070c49c433b847e08c411781bf23b224dc484899f0553084c118822f037e47640d282b70be618342a289a0847f08c411781bf23b20aa411f8996855308bc154839920cd0aa614a8231045e06fc8ec81c3121508fe14a8231045e06fc8ec81c391e2419a0dfc1bf052a08bca1287f6837f070c0df88df069224ca108c361128906fe0df8eb10ba20cea0e1c1bf127208444e1945f047e265c154890b046208bc1c186f7056e17cc05581c3068a0eea0e1c23106460c940a48687038622a438f423f847e25e21ddc965138615642a389bf0d821a4484c423f845e0adc1a2823e871308c483f43458a8e155475885cf0c2108fe4df945f11d608fc10a820d11960334485423f93861dbca2f80ab047e232c06687c1121508fe4e18101047e0d144b2876f0df608bc15b85f328be08c445387190d0e1a3c19589ab02e250fa11fc21510da4f7c4da4211927206fc11782b728be084446580cd280e36042ad93bd13624bd44d3841f0a2642c2108c9c3047e265c6c08397067608444b2423f8202517c154943e842308c47588323064a173c45c41e18462)) (q (ReplayFast.packedGroup 6 0x98c6a4458184ca160248dc56d2451245600f817a897b12f47cd4175808205d2489c7050e6924360528034920b0c7c7734903822e1492480c2cf281d017e01a81a902e9001e003805e91ff001c98548e3800e238a2cbc0070b2d1de600387789093001c4244175800e05d247dc0071e5923e600392e091e3001c97144f9800e13e246cc0072929226e0039498908f001c8e146f3800e1bca145c00705151dae00388468c73001c31c4763800e30ca3aac00727ed19ee003867a8d37001c8704695800e44da33fc00718ed19f60038d588ab3001c708454d800e19f229cc007269514960038694827f001c09f4523800e19fa290c00725990156003805485a3001c16844a5800e3f32247c00711350df600391e28663001c2ac4311800e1532104c00722e9080e00384a482bb001c8b4405b800e1daa01ac209000f057401a83111cda105410186df09c2001c78c848f1bde3c54794805b1b89001e10186df006a10647398405082a3bc40ae831106623ca4003825b105e37ea198c2030dbe00d420a815d0622124c33491b3007a37ea101c15d006a10647398565082a39b42918f431b8a00ec2718491095e12741ee8f291e32208c3348877255107ee1308e8a806b00d469f405b91f22a3201ac03503f6016c207853880b707ec01a820300b61d543b191ed0dea104c794405b8622016c12f83c70faa21dc2b885211cda07ec2868713006a1d543b1804d23da1b7c37a84130d3619948e88f188407148473681fb0a1a1c4c01a805b04be00bc18885231dca23c42b782390faa21dc6fb869a83f700d402d825f062239b424884b1095a35246d98ee50332016c1989362809b19a446c403580b607ec486814906fa080c73980351b0601346c642039cda07ec25e88fa83f739b476f8e6d091e016c12f831103f6080c29085250ae23524248850d0a1e1cbc0dc81d51e9224540cc890102b5149602d8db312060664489405b9a6a1494482819915c21b7c1888deb00b639cc3788e1511fe2a32482c5250dbe34d41888d9f1236241473986f1081e38546f588ff092631b2292c5251a6a39b429189051b3e138c0cc84ad00b524162d18149006a0df46b845259ce6104c6fd437d9ace39b202dc3111cda37ac2b2837d1c02123c78a8e15120a3782026c57106220cc41318acd020215c41888525009a098c3f187d30f22016a48fc5430ba9246e7368e011bde367a48cc02f1d15244e1888e73000e244c3f14901824e04a448084351e6924566d98dbf086a3742482c56d1209244e44f8911805e013c12a80769207240c736490d9dbe39b2485ca6d067e29c2484c271080a1c32483c4b11ad5240e25788fa8623240c48389091c2a0c446f24909862a0c347614907a28a39646f082fb1bc924161858dde9207240c189830d1b59240e6cf830f1bc91a7e1a18ca4861315bc184869e91ff19a433588ff1c01240629185211d1e3b5c78548ff9e2a378212bc03904ad23ee37891ec91f31994334866b23a23a5a47bc5510a86185247ac57b0c290cc60278051066123ce0068e7c91e319a43358ed51e2a3a12477c78526090dce727837291d73af452d839114b91c763b883b10bfa1c72473c6d116c9239600791be91c700fc98546b58d6a1a9c20348df9ef2173c603855c91bb04e4190817a8e7f4e24132873e91b70c5c0cc939a88f304a424a847891b315c401e84931b5d235e05a933891ab1dc42fd937091a7444c86e405f80c6017a468c5c70b76101a387c1b70e1e4d7c2458384919f02a42f7828e9197171439b48c7883a231607e863b286d08fe231823e918703ec01348c18192393245fd34d023122f606780c7088d1e5e10e923886cf02741b3469d8ade0c54130869d26fa08d22c9c03d04be1e5c1e340678a9e16542c98067004d22ee38187328c4f026c9f645b39faa4a6a2d8c6230c4d166e3b087530de9129e25391dc895319dc25491d68a6316cc29885b08b2f165c2cd4015802a521a45cc0151eb522de00a8ab2916b0054a4748b3802a4172457c015294122a600a9320914f005453d48a1802a35ba44ac01526cd221600a93fc836b00540da4883802a4eda409c015205116e600a85b8830b00540c241a9802a06a23f0c0151fd51b9600a86e48f93005481b46d3802a1b4a3e3c015213d1f0600a919a8b8b00542e247b3802a46623d5c01518211dee00a8c128edf0054a224637802a18da08dc01502351cee00a8d208e4300549b4471f802a388238cc01526b91a6600a8e1e8d2b00548784691802a3f2233fc0152619186e00a92928b17005490a455d802a431a2adc015229d156600a873a8a9b00548e34513802a3e5a0efc01503bd130e00a90f8894b00548b54447802a186a03ec01500f9009e00a8026880f00542ae43d18cc63fec669914687131a6438d43738052096c704436d8eb619821a2c20107a10cee3ba87c88553084c15443398736111a12cc25911050c1633f91a685a72f146ec417d8ace05f20d8c21f13c501ee0d8807a858b1e0477b42c3843a45e2154c773250508ae106922c830708ac0c14277807a1a52129c4a71129078633b84a483870a5c18241bf84c62dba0a1c38b28ad014e2cc92268043014c80882591ec5004e0d2822f0026050c96b81e10026070c0df8021080e094c4a088bf043a32a449c4253837e233c0f0402183c2) (ReplayFast.packedGroup 6 0x6ac38847f587460e8459046b58d6a30841ae8a928d6b0d7c1b18a8680ab015401a8847253d19fe5be8a6706922de22d6c7c90daa0aaa290d373080a16821fcc62b0c5a1ad42cd437d847a09241bcc02906f906165e3818504cf1734446418598220a541338467276235c46698185134e4c1c4988785178e040491886611b6a18bc61487f518664c42133c2671b0235c408a8bb4830b334c1bc8655030a194c2b98d710b6e14846da8bb519a60de432a908e830b0de41338d7119a6043c089803f0ca615cc32a807f0b9a16dc8478bc5052a3bac30c85e111e2399c5a781850db90de669a8d7119a62f1c14a846707f236d490088fb06f10fe669a8467134e4ec4983836d1ae2334c5e382950c7e040492f8c29070e16b45a78221019219fc32088731bda0fe420d857b18260f821fcc36d07fa0fe22d6d01d1ee62f342b3802f090616b482b4d359a6a099e6b881150226334c14a8db504ce480269acd81178a01fc6b8811506da043c089803f0026334c14a8d83018606140d48027108e101409f81d91b5237b469a8e4109c214326c1c2951cce2d3a6c0cd71022a423a6b8c46712b926660b689989adf40d47c1826321c90a767d4829d20310a8e15182971f592cee5b78b33074e2cea6b5c1a9108d359e1cc8b3296630e341d28b30853341dc7e2829920690b7e16f83c280f7009c74a807a9ab306d40534cab979e0d346554bc38f0e51f400a85790de92ec653b8bc906922ec25d7cbc306922eba4bdc15d02ed015602a897a97432e645ce8b8b25762e821f9c6db07e534fe2808503093a475a69bd0431f4d34d65e3888c8b831b4c2e04cd388ce334c32e4d21802622d439945ad84ba16b2671c53f0a961afa46dc02d11b5334e2018da9081e119c97f86630fed312e1b1835d16b92d3e6258b4f168a0e6c5af4cb98026009a57bcaf715b132c63c388af26ca196c37a862b0d6932b68fa8bce995335dc73a82a71bb12f3680e90951ee6098c5e64c77a03a42541318f72969f0e341d38b4e98db23ac53243f9883642ec1fc84cd09ba519a625c3a507620e646634c3387fa304e25684b3204e0a5c7b7907320d20c6c0df4c1188ce423a5e6d01d212a3dcc8458567005e47125e3c089279919be4178fb284cf099c337492d876224b25e2ce27052e37625dad023052e41aa5b7c39f07560eb45af429fa4c60a7c151829d20292d9e14a939d16c9224e449901d1f5e0a9c84b46d78dae064a5b2ce2724f635da59cc7191c452cd61a88a028b5735f42d54af38ae61862575c29122de16548bb46958d2a09a2570c0a5052105669468a5502b22a5a360c5750d361b0234ac5950d292ace478861482cb06640b24a8d859e09a253dc16b004d06160619425030929b6478861294c3030c0c24a5b91ee0bca388c8f10e2128e63c2865a946f1d5406c49ab802e26aa103c67b23ad07e60fc8207023128ae3c280651df10db63a7836c93c72ce45308aea83af08840eb49e186fa1a524edc117022200d24eac3c105aa459c02e89c893a7017412649cf939e27624e8c631058206941e087870da6016a4e7c349140527361a48bb693930df4126469f99121a7c56c49c5948227841a48a369387217c36d8406938328bc4ed8349145526264c48cfa87e70fcc2d049bf8432277a4ddc8b50b3526e6371873e936f04fc8eb49b599c62bac1a48cb08a2f145c03c49b389a647922f5c5eb00b5020e04180d8936300fc1b349afa8f20b524d6c5e5080d26ae00f81929353029476d49a783f2081c09040ff814203fa4d2cb5b0732330a4d1cc4b06922a9a4d0c7570ed2196a4cfc6190dfe101a4cec7870d6a266e36986f49333059c38c44d589aa106a4cbce7f1c992656209811c932728e41a48a44931f25fc3ac82aa931b004c3c285c50e65262e2cd8680931332ac1a88ade930f004c3c2877b0cb5261626e84cd130713f42874981847a00a434a497f8d6625f63c1873292ef1d643a786f491f7011c3188d3712ee23ea481c1d1039600d2290c01301e2148445b48fb81aa3a8406c481389ae064a2acc559232e1432290c63124be4c1c29092e68b67259466a88f48a4b045c29244a581e20f0406481ab268214e449584471299034604e84a501a1099e3188d37007e204c1e092e711f606bc09e8267070a1d3c3304433813a17bc5da85b30865189e71583a5074e2c3a292c0451206189c49544a5813a12940e680610a4925ee0c9803492f315e49e8497788ce25923bcc5790c32131e30487850ef21c8c2634531a58614c24bac57b0c3125be176840692832504871496d8e521a6a4b4c45f08d1259602380d48e87011c74e45ad809e16142d6466f80b219bc76744e98eaa0352263c37d080d131609c802683cf21a4432885510b61314263874303ce13a20a9c15312ca276c0ac89d692cb05540ab89ec82a72784518815313e9258618983172059257e189902292bb408c7db82a3211d25663698065062125460fc8207023d253609e8192821b32e49d1810c9293336c1a48cac928b15bc01c8d8892873edc811829920d5250618f8ff8927f1534179493d912a14022e0c3bf0b82016a49dc31305fa3fd249cc30f1fb124de18682fd20fd24ce2b993a4926319fc9a6446588ca45c2497caf3265524b61d28c8e850f3b144a341b3850e06cc95991669257018402e8034924f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3fa418f90c098e7502c6504c019802233a636cfb7215e10e485f4085882202124cdc60f13352b1e3a292ac92771e0c4cd44ff8f061cd20dbc35d068e2b1a042cc33082a31b40db8015194e178ca4180851b3243fc4468419052a138427f86b30c6913fe2f194330a2a24ec4bb9357285613fca134c6d994e105463680a918e5329e20a9242836f10540db4c979f46407c21b9020836f325c4728013002a490c2f19427194e385c6a18ea5111a23440db860f0da60aaa0dbc8e5284e004c2f184e1036e2dbca19832d09be47c429181cf0e1d329e47292431d2a10149a34c9791ca1054636d2431d2a31b43f98c73853e19fa614cc2925aa3efa614c435185131b6a4e9346986f019444d4c33882a24f2614c4391f6125464a889cc934f124c85c467f934e19fa5d7cc2914f22ebc5e54c299f32506a600d3470cc5269e4d38c01069a2a1a60dc1ab1155095e8678fef2056095c82f4bbb9d224f7442c4bada1323f9424c9088923f152c48f4a7394e62eb41a48bc097430e445dd42ed97420bb4651834d15a5304e37486ef11e250ca171c5650ce20b8a608c06528a5303e1178145274e0a0c0134bdd856a2f362f28448978f150c3094bbf8c6e11725dec69105b12ebe1b08bdc956715e43948ab296fb14fc96442d7a6ea01649b980f105ad1bf62a886fc96df00448f74015882a0052598d0a7216e10dc7e04919a08a40f421b8fa89027018440940d18bee034246dc2631231125e24b88da87131dcc1c448b7802622da58ac5ff1e2123f647e8b148feb2dbc3fa48fd873e2cc2454d36d1151229e2a088a685630ec415845b991fa16e234cc0130d3106ce07a81b2962300f49a94b01810e020465c4af78c12180c1e6c013080d0de611e8378825f0f340974ac1835e41e208dc01302351dee009877a954f127c9d6448388b6120a00ac01500f62394729841100f6239455384190cc21e1c446401580f6239400a803f01a622343c385cd0cc21da4558cab12175095e2c28256956307440e588e2954f18bc9fc9242927714545584015882201ec20c947d19b2182c4728013154e22343c38521002a13845be86610d4e19e490f862f27f20b1c69b893b14d52ac68608fed214224148134aa788323364302836d0c16274444646b58d6a2c024b7c1af12dd29de33c8b109343268456c8c8906b22f224d0c9a106aa0d4c53b49a195620d745d145cf8b9e2bc221ec43d28d614ba49ecfb7213a10ec85f4285850a0ada477c361161123ae1af835d154d1a7e1af835d15c9173e57b835d06c633ca247cce7075e2d4a237c503094e24f203dcbc700f5119e2378c0e88cb173c306848e867f1a7c2328ab1067e2b02232c34906aa31ca0c2c349195d01ee0c28baf134201ec5de8bbf081e20cc06580c50c1a1e1423284670b6e49c420c840311de4ec4315941911d6101c013818f2806138a5dfc18508ce4ba25dec5cd13412ebe64b8419134306144d0807b80f622324b7c01312de0e1a475c5551faa4bfa0a0c141006917061ae88eb0b812e865d78a7480f7173403d43839cea10ec6bb42ed86ba0d1c55f407ba30601ec1768383030a0acc233836d17990e0e0c28d05022a0acc1b6801307060e1c0a0807f0c350bb61768c9696f3004c38c45218f0e1bd2176c185057e119c03d8185056a0a0c009836d1b320e14a3e81850c16493c03f8085004e0bb43d9855d0a4103b607682928fc31f84a06485f977e3042352cbb917520d2c5de407b911a460c3c381850c0a182c03d80cd0566004c92f899b1742119c00987871836220c16386a510be2de25d0c78700260fe477c49cd99562b7a2e0c35d0b822b3a4a8c9cd14f901ee0c2860b0f0e119c27090d5183651f41b68661023a366420886f50c5e01fc0428c130d8e4104163867900f6145427f8ecb18522e8203dc1850c161b1c6cc8951273e01ea614cd3705fa435a609c01307f12efe79c83a9071e2efa608cb0f1eca2c225e6d307070d0e06173838096f3145486f48bb8e7222ec287496f850a25bc1c245878b0e31e2515d11121ea10dc7e941438286329a210cc8f0842321a03dc0130442076ca1e807b0a19268630691829317262c7aa84351ead262e21d84371f1922ae052829290bf03a479c45c1871e31b22c6c7730b1a14ba03dc8ab00f506162e081851316217c2e88b0090bf262c5bc8a2b1569162e30487850b16130c42f498b8b9a30445bc48af8b9e22bc758848f182609aa247ceb10f0a268424748af8f0a19845e6865c891f4d94457898b091e22d2609c23d00521e143048603098e266a608c78508ce460c3308bcd8c5a004c3e44b79830a2de44b54bc584e61e7a5bcc5cd08ce2de4116865d1dd62f0a5bec78718352de62e0818508ce17345bc85c1030a4e145be8a6706aa2dda5bcc7870cc20fe475889169387270c02d4b4f8f0e22ba590c1d3217521ce5ff887317e11fd63fa935518450aa61ce82a8962319dc0a347118e223072575c92b04952a4e06180c9004d258689d89611fc908060d682008c67004c45a45c18b822a4c0c2863289df13bc28645c188ce173412885c1058d29860c88a608b831e1c1168c1b24be18c483e8cd52462452c2e08aea9333004c4cc832c952706144d3c35d068e2a0a47dc69b272521ce1d48b108b5b16b44c74711a4ea30da1a2c16702da009a100c201068a) (ReplayFast.packedGroup 6 0x8f40148b6e87170e2c5834e2b899a122a710c8b309861a1270fd3c1229228aa70ecfa31ad23ec270dd32d08d1385628581dc967307fc0fb81d482df08f4014416982d205bc59c4acfa04642f41318f768b0f52341c583a3159d050e2c3938f01d2050a2c3c0e90b0e4e3a461c62510e903de07b88c29c27017422e48118ea22042502ca0513d505fe0bf8eca972318943118b9089eb0de4459445189ea1142708c1cf039200d248ac00f122938261f684e295ff34e49d28dac94c72b7457f83a914c5380699486909bfb004c3078dfb89861cd26fbc019049937be33d91dc9adf35bc81a8d6921b13346827904d20790b8e89790fd092644aa0dac2e3036a0e8c1c58cd0955b2ab455b8391155d0b8e1718c8897432f6c5d08bc89bd7169c8d44de5a23a449c24990f49bc3003494e4ba5843a4ad25c5cba5174628045c5862507b5281650a839d14091d9605b8106863b1aa4391859711650a1e3ac87610eca270a053c5e3014d05de14393a682eb05d40bb904b063a3f7a6efd26120c92f1e1af8a628d3f1a7c66d8363178d37460e684e891f307440e588f89b8b2e64582838f17351ebe5cd87af174536fe00983f91ee936ce0098cb09b5b225428147ff805a1ffa6cfc0171db51c466cf87109637287c05b8b1a9b3f367c67a83b116b1367e1d383a516e1235e10e88d6996732246478b33190224bc61f477b89861cca32fc7850ef6197a486c0a11219125e3718563092d081e00882069217134c4854ca3a24212548034c9f9fa212547cf4c09882624f2539ccb3069233923e4c35106c2328a386c70d1b5a09c408f470d9b5a367c3c3801307f232c433087c90c1618144ce83ff0e191f266d68d9f04e2004c1fc8cb10f0e198403d801308c20ffc38687c9036e13c4539445188a200d24ddc0130c5618b44dd4b13952a30246114a5394a60d245894a738cfe2ec44e78773017229cc55589ce9807300c5474ab995720d741a68c9e95732b241a38ab89b5f4f742864c03983a0d246014dad8b9a367a4e7c9cf140d0fde0c883f693131dcc4c44d9f9b3e36ae138888c9b533ddc81190bd124e42726cfc5d11119366650789eb142a0aa45024d8d83a64a2a1fbc0fb07ed27ee4fd945d13e5362650389eb07522852443c887167a29741a88b5c81b3004c3c280d88147028c01a4d85a1ce43626c1c4b10a2936061cd83a7197d35c625884af065925064a08adf07362b2235cc6a90d72101a63ec52922aa04b49ac80e317211d56111875501a531c634d93d2978f1a7c5684b85864a38bc1964b6f82ce0cc2535c6311151047e08f835914d506de4e681b712a127d605f80b913e92cd62c188da96530de45754b1d83a6035a558c17106592aae9ac91552795196689d8659213129ee811825f1eed299e05f80b913d527664ec8b35142528de813825f1ef525061d3838d159d242e02d85970db923fe0ae93448907120c8f248e582e629ea1acc359121516262c48646823f047c4728aaf068e2aaa472c35d069a31c2417c637047d1dbe07892d08cb30c5480e4353905e0d4c533451189624ee2247c4af0a290b8e63e839119350abe288848f1905095e72483c308763c920f0c551178d06d6660839719e905de18d900882eb250481940d98c1a1dbc32c408b8c4a188c594407f817e0aba00ac419002901560da8502802b1044472807f01160054055805501b205d41198e43058e376417e8a6a82eb043c089817481b301544728015022a022c1638cd914d5015600a88e5021e044c44686df007e0be402a80cd09c20364472801500aa223427080cd052a043c08981150156137c1e18cab0d66078428a8ff105d903660bb93e72856057473180291c9239bc1718e4280ab015400a888d01b213849f240d9911a01544728015022600fc05583c309be03644d58a3680ab005401f88e500fe030c47f82f9111a043c089807b01161b7c05583c3058e137c02a86b30c2e095c194cb850bfe19fa02ac32900aa08c40d448ff82ce32e2472c415111a138400a803f16de23940bb8e5d11fd239620a8015007e104447280d3002a02ac1e18ab088670c646c242d7a6920bda045c015007e0164045811508661044202937305ae4d1c159866325fd10ce4468015007e0164045810f0226045403d93750822138426f840526e60b5c8f393470a7e152c4db84331d324bfa0bac15d02ea004c54948978076225a0a0c447080a136a09ec13d02812b1603d8616934b2c744d28ac49a6f2acc30b4d3580f630dc30b48ff807e071c0e688fe9a0b4274669cd49204530a6382867c95771d943ab86f486b30d64a0246138af223c43918612846f159c9628236920f179c215482f97e22a041ae8b76802b105400a444b8632112a2f5d0a1219610ec7dd435386b20d4c543444b860e41fa1a0cc290895047e1ac835306822aea00ac411002902163c186f4802b106481180850bd63edc6698015217a098449e85e32176520c08f822128b2430418a921d17362e8c5828fe9037647d22f5d09d010a2dbc55a90bb0832408c36f90bd04c2101448390a919b220ba2f3c5e70bd512e668290128087010c25c4d0589da30d2244c4ed09111f3e3e7943294cf3cdc5334cd992be3fa2669c411248532bea2594329957427481190c1120a3fa222cc0130621115e22c8457268e07dc1029430994f)) (q (ReplayFast.packedGroup 6 0x3a1c0548455002615cc57f85d309be122c193811e88ab0a5405484550a2a3a1c2868d390dfa25dc26f8d3f1c82004400c848b242e0c9c28185f308d20ffc20a9135049e09cc27889611715115628693fb12660cb44b08cab082a3b7c0b184b9173d02a628a8e870a1a34e437e8013015211542b984df08dd11564bb84df094e3902054c515039e47ec0e98e870be6004c2f1893315760ad426f8663115202a400a841b08aa0fc401a8d6b16c902a615a80a90cc63b9c0508139268e2eea454c51503a60ad4054866309be166c55d81cf082a3b7c2288163026a2d94192816d098a01844548b6797662ec44e7821d0a8a29a65c68a6906922e3a5b2c13502f600340c94b4f8a0e516a5a6d48506592d167a38c18935b25dc4a484fe93470fbc5df499b8f4a001403b49938ace50e42d7483f982638323f3d1071f2241249fa912285c733443f382e327ea43ac41f910c9323264c4f249498c0e1cb44cd433b992a31ec19d8c82898f180c2634931926223ca168c2d1129113d611684f48a2304dc288494380f63042108c1ad042122e60098bbc8283050460a47758eea434244acb671951153e2a78b4e898b08c42624779845e26b20c5c77d031511be44a846e8bef08b43bc45258bee1492252c0c309491f3611788b88e072f0c32e44c7845a131a2d6c7831a410eb600985ac8757187c31087cc873f15cc1c9c5bf080d0b461b08990853b268c63142998c46319a0d9c1b3053a0a62129c4a11c55028620280a082ff0eac47e8393168905ce0078f4a82830e7c1c983ad198d02862018272800f2f748f48007014231cc74b8ab505f2185c38988f7002a106c6ea804d809a408a050c173080a2f740208e97156a001c30b801301424f04408825318d605fc2719357028105fe63580d723d2185c009816b08ba05fc5154253800e185c050881102e610145ee80411d2e2ad447b817102ce138c580896b04a647cc26d90df1dee450a129cd1b0e06362c5c240a182e62f740208ab5096218d4003861711ee2f740b9804104a612c42718727080a020474b8ab516fa059c0e98b0112d60b449ca8943273a17940508e1109ae226c31e855b06490b46600829e82e7001c16880d717ba3a5c0b991a123d2490a0b9c2d1000e035c5ee91e91d2e2ad420d8ebb169a28ac47b91e90836375411180d70c2e004c2f18bb502fe05cc26e816b01ee0fc46ac8027108e02a45b24b4d91ee375406b84b1169a4d5c5da929b1db6250a5dad35709c60fb474a42d19d2e2f740038ebb05a215cc74c894303a62ed486f42d19d762ad45ee817109c605b4003861723d23a5c47b8013083613546ea83ed09a60fd46d08ecb03520b4486f8a2b1def0d9c5da4ebb800e25aa168c72d0e4e073c13682d127893a5e76f888c943b02dc50e4dbb8bca4ecc9574d6789b200d214bd027052e41b24d5cbb5211d0fde07b8e1a8147028c4d59426866323f463c8d6717e1029ea4488ce8147029c0519426854715ec75d41b385460a62003c88d156a001c5ee81b302ce05b400983310a96363c34e82b507ee09fc1218b0104d11a765b780c71d2e09a21fbcd43002e093c6a84331864a059c459888b0b7e09cc1358245066236ec15a40078dfa06cc55a8bdd1116001c15a83f704fa2e121fbc88d03662ad45ee86fd1116001c15a83251b761a72003c17123f6059c0b6801316de073406381c70a46009c1348007283e106c23483f709c50b6e16d908e9de308f401483309dcf2c0434e4ee5847a35466a8826a850f1d441434e75852a0c6c6678cab218242742488493217242ec09d8f9b0a1239d415a4e8f843a28ba70fd1d505ed2e4e2e78baf0a8a4724435887b0c8e2e4c2d38e1d91d6318a5c9ca6917260d845c74e17802a058a5eec32d156906ce44681b315692406207841104e506ce480832d03660c92480c32d23d20c9409c9211120212448a8817309ba1d5c5ee93bb129a1d52480c32d0c1e181c8f480131c2e240431a8de10e5a010413982690b7e100c209824f268e387a70bc32d064a04e49a241b38dfa04e417b81b30d3a3a3c15a41b38dfa04e417b8d3927764a2c159809b03664afc224826a97bb094414a8e171c39090e13f82428d3b2f7413946698d3a19a484841b385ee06cc1274e17946a02dc4434901864a0cb409c863526ae4d140208e17056a09a413985bf080e0ba4480854c9dbf105488d4e019c02459a76bd349279122de1f590b8914f184469c86fd114e462c45b496992d2432276ad3f522513b0e7c79047220a4fd488f49699ef6409c9fa90aa87f70fec4b44ebd8e3e093a710c8111c41140e2818d3f027632aa22ec0f708b936ee2f28e8f1b760bda758c4b121753aae24a90249d4b3fa485c849521390bbe1df82ee9d4351fc74bc08729022c02747c28305ce2c02744c08900290c76394831c965f2ccc52b8349165d0136860909d009a42e222bc85908ad3a162b7919085d71aac175903e9cfb05b42238e1086370c6c8474e759d22490a18dd0c10636408a121c243004d1e7e3cf8ce30d7e138c9d68f410ce6136a739d3a51c3535ae0b68d6a9cdb3ebc8448437211922ae0ed91d31155399e9258e9122693966018803b1eb105a673f81691c99092e61b872d050d03ee69c84691c3603ec1254e4f891637bc1954e2f818e033c01344f58e461ca435584f496df) (ReplayFast.packedGroup 6 0x2262473ca53162d078e2f181e291174a04372c0150239176e00a81208b5b1b944be427b8bb609ea2a7c21903361efc434852f232a1df45ef452795223012280c07b28b2226c4458ab48107020c00a44719d1249f2166c07b08e20b34509447180f61b7c4ec42cd80f60b3426f8a0a859b0b347be807b0f0e196c912862f13fe28242808a1508e2283c3b9852710d2219442a8843259e381c20e8a0d1c8211ac4738a0288e311c4280c7870cb618ac2a78f7d0b5911c603d89eb0f0e196c3178a09244a27fc7be8a15141e4cac4978867083a444c2708515083e2834280864d033a3664502843908e10b3603d89d881a30b3406849a7805e35b24d2c4071852175a4ced3c51c26093a47ec60111f9262e9cc84e2917f03bc45f41db844239fc0ed45ed8bda0a3a49fc22103b6059c0b6893e905f18542f1882e92df23dc17b4969a04e06fc855406380c6064a47ec5ff19f11e5685e90231eee06fc854439989460f821c7c07b15f90cc62318b868177269419881c501750cc61c78331168e0e345a8433187320e9465f417f91fa05fc3ca8330929b13444db4715a1961c5486644fd9136143c26784fc910322042d74949a68236ba49fcb791c2124b644989a9053d194e4c5865291530144454491d8e5e2522485cfe52122125484448df9d56407a34ac69504e521ce6038f2b0c6d18f631e8458871f305c58c838f1819130e00984c309fd1fd63ab93148b3f1fd42cf88728f2b302c1ca8b168e9f15b43ca46138eb21d3c309417f82fe0cc2454c56f282d229e30b8b7d1bf51f9e009936123aa4c3c69c840680ff180403f47b38c4a11fa3cfc75f0e65156630d8118836306c42ac46ad83621ab410a8a428ed72f5c2fd8bda8eab28442fd8a148e3f2e6c8fa8ba28d5b06c42ac8ad88d4f087463e469d886a400a329cf8b1f0e10e47a942c9a17a0b24854460b8e5e001a302cdbb053d167e4968b3a8ab308744df45039bce05ea225cfe508964072177c2ef127d13d65f98be117f24aec5f744a7894e4282262d1490bc64efc21744b981ae01146e844a79a92409a237c36d0e6911762f0890b11e11156054861685c32dd45bd8b7f25762e0216acabd15a107de86082e1134d03ee85e8261204502a600980a90af203ec30387230e5207dc22a82d5002602a407d85790c0e1c8c39481f7111a115645a86d30c7105ee022817a83ef02a407d87290e46181c30685f30026115445a85bb06f209ac2dd81f688ab02a400980fb111a0b5616a8ab4881709cc135808105c70de412742d58c0e13d4355839f04d5080600f896f052503ee07d80a904021f3c2708cae83ef00540b18b6681f703ec10080a90af21bf469c8e0d0ef20b540fb82b505c63a8482842e381f602a42bc82010026229c70685f3107e1bc41b98b6685ab4c4415a41f781f6080405485790dfa34e43bc82b501560f0c41f41d98816103413940fb81f602a425b849f09660be414a82e281f702a425784b709661244209841503b209cc07d41d9882608040548579052a0acca2986111ce617840ff81f7070e076422a40fb81521adc25786ad040215e4a2d80fb0be634e4a29877905aa29645c940fb815208042bc9453274a39cc23480fd01f50806054845d040217442e686530c9e31c41e0883308321c32100c0a90af2181422e846f0d86350433a89d104024fcc139826b0102093a237c20108ba02a42bc8273010e09ac040801301423b7c46f86bf19c6138c0c7824f0c623af2100c11f002a117430280a90af21a1c2f980130e1a08f4014846f02c6131436f87870da61a9c1fc8849133a1c0c37b859f08c2140c0b6816716de080425c81db0416129a25cc23d0052073c2ac892b0e3e12e45e48bdb174206c495644b9897206c4a4b4503802a0a5428a8968898b005438685790f3d11be00a870d047a00a422e80a90d0e004c23783f910921bdc0b185f3139e2ec410e84a6897316342948bd51bbe2e52253c1b70b1a2ec2237c5792909117605484af123a10f676f90ba85c73a9466741b59d1e3222054c1b50152106420a836d05c6004c00a8081010e0c94196826b0272131475c843d056a090c89c8b84887b08f401484c50d3a51fc3aa84dd129902a6171832d05c606d4009843d0ba216dc3d980a902d611bc327865308b902a600981b5087a16dc3d982e3015211be17483248153004c0da843d0b6e1ecc32784030ca6174417180a909c6063c22ec3250e1a357c3b5445584e6058c42f8d6e887b02a41fbc27311190e1610e843c85c702a455a41b5800e02a62708295002602a44d685bb081e104c655860f0c0e06d417c8713064a4cd402641b58f0637f473a921c815306d419680a9217606d420980a905c6005419dc3ff0dbe0a544b4432787ee11a2171c0130ba641444bb859b09be3b7c13580a112020c94043813909164f9c778845d1a4a0ad47908a2a836b0b8c0da80a90dbe0c9c00a829519560ff420787e6864f0054204841312c2058c8098b9e85c706d476f8295120232aa0dac1b5015242ea0dac1b5002a137c0548013064e1b7c14a840907fe104c0b186fd23ba0b8c32c8b9e836b47ec76f84df0ba625dc0548013064e24540bc85f30dfa477400982730102021c0d484c521be0e1481881b51bca0cea054c013064e02a207fc2cd01fd0c9e30586050b9a1b4c29040a98a1a))) (q (q (ReplayFast.packedGroup 6 0xb4a1a7c4091cb905be1df816f06e600a400a8dd91cde34ec1a783590b0a236a1dfc16f228a1d7c1df875707821064378876905a6502c6aa8e271c8639141b586a482df3b9401441138226043c47f816f13b116ae4cb8e7f1e0a24fa2b4c0f10bb50e6e2eb8ae103a905060a0839b191e2ffc1c68c7e87371c4c6d1839b074e31e22a4c0690156041a251cd6700b50ece81e90fb0b564402127c24f23ea173a127c07b076629c2062c04b09c23a241fb404b8826138423284a30a02031406582b3278249940b48e89111a09442df8269049e012c8938f911d0a4122251c4130a921d5c03d84a30a023a246508b7d19aa4c1c9d88931049e09a22a4c57300f611946508555114d128e03d84a28a4701ec41744a389c231ca232c4e10f762ad2206cd6b12f50f862f188f487672f2c5e48bc1043207121ccc0ab057d0bc635985ad131d0b0e2e4898e857b1cbc25789791dd619042ef82571ac50aee1968325008a074c9f342578af2056c424423991e623e406b42078732128c103423582b61cd430c415b8bc2267a035c00500d6056a0fec55b0b2a00820efc4991235059612f831302c901e6131817d033201e20bdc56f005e0c5412f823880f3227c03c41759b2a38d41f4938910ae372a09ac04118d503d615992e701ae4d0430b40d980f602a2044c4ed1d21021e04383af07522e6a043cb0507462c22040c7e9101e0eca02fc05b10924bf40ef4025810205a40298ab50f0600940408ab500be1c043c181690e6e047c043817500a6022415d80c78f7a0d02044c11f039607442a4898104d5017e0b48081023e2ad40438fe70f0646b4232817501121d6c3828725057a03348d2805f0c52386c97f405f81022ad408f846502d2021c7f380890e0a1c9415e80cd067e06c406780ab0d460bc43af801318ea1df43d0817b039a04d4849805f01ba14bc43591530502270417d90828113020455a878302d2004c35786a3080e0de4029811f235a05d413880c7234a0222063c081156a1e0c00986af0d46101c1bc8053023e09c40b4873702ea0aec3de8089882a4bfa043c6a30d5e1a6407a80130d221e0c8d680531ff6021c20382451211021e38092a081030f840fe85090a16031c029816902ea0c8c4a380810ad20be40dc8273082a40ec8238fdf0252125444b408180a605a44c381fd0a1605d42b48251131e0be414a82350fa21e340408273011201a42718415080a130451a8467021a43dc874877d0b063b241f2408183fa142428580c70646251c0298169131e09cc28584e304a20a546b4816902ea014c00980690112020420a8087146a119c0d480d904ae04343be8ca3052a35a421d8c9f0586074445e80dd006907f60298169131e031c0ee80cf25b60f8419186290e721aec355869903fa0a6c15b827304d601649e28c0f15cd0f860b48053131e2232063c05302d2263c009816707c21fd420680c716de07340e385231b5510360b482be87c305a446542ef80261f820b4c0a9019a199c0548e89015203340b4872f0c5505a605480cd02d21cb43154169802602a43f080a9019a04740b480a9019a3c1448a801300a6183c303893b0d9a08446a19341128e04e44c5876105dd05a605480cd002605a20bac175015203341f08f3102364fbc2068e7e87c305d405480cd167238549c8940c82eb05d415f857d09660f822afc691281d0fae33c9340850b1ce4708913f0f3d05d615f87391f0a008c8d18053052a1c4c0dc81d307c245fc2af840907fa10440ba828509c6121c36f8ec30b8a1dec7af83eb1f291dee017823b0faa21dc51d8ed5221117168258f690ffe3f7a142c01309be22f426d894706562ad2121d33f1471014e14280530b8a090c31ec5c915690a1602985c504861ce431e81d30b92008c8d18f8500260cac4a382848b93004c3c185bd0b921dea175c4131f8d090e121863c850b100c27188bd09b50a06084812d0d59090e1218d5100a5090e2ba801300a616fc2e282b7048619e420382850502380c17b424380a616fc2e98243049e006477883231569090e02985c5019e0adc2ba80130b7e174c1408243080e0bac55a463d8b8a0afa315d13d2819171605480cd0a033a244ca40538a02033405480530de22232011c7510045014e28080530b5a468ca0591a5081e104c97f45ad802616b2280c5010ae60afa280c2bf00a617142ea859126f6247ca0580a90a02076e74481da8b8b0afc0548e8903f2004c15f86070da6014c1108e890d9a17142a5863d082647022e2c607002623422e1c72b0e4a1acc33e85d487c3033c1f040538f0a004c2e285c30b6e1744029862b08321c34419828113a9014e3068013080e3acc02948cb83a60afa3b4c37d0e1909560278255134d014e46587690c6245f43168053057e01ec0e881cb15d6238c386405380264cfc315862d116a45f42858631056e0afca2a829303a2072c9a086792726014c13548cb9472170c51c85b713d61e140098a391196142c2db877b0de24bf24f5c78500261dec45a8ab4919728e43c2801311950af60ee82bd122a0a4a34ed00f0d3a3ff24ecc26b0029274609a89da939f004c53091428ab7094470b42e7970a0c94173837f0ab526fe60e80bf16b10bce2a1853f1bee0bca4d6c0a9057d0b2607d8cd9059126a627f800692fb1954650441f883e4972497c7710bf6) (ReplayFast.packedGroup 6 0xb7e16f87c9157e0d2c56942df94e62bb2168c11105a2408a16ac56b0ace433a168c111217e0444151c2a5211d096e3188ee284ab0014397883e846702442c3416f863e0a8a052c2d105aa2b92014c0bb135900161a78029014a096c00280ab1bb2225472e84151c92029401482551a7502960b782331c920e0c05280a8846708cc73782df079e35da16fce49086e39547168e5c846705bc1c18e4882df02ac1e74005878605bc16f8dd9000a0c546cd400580521614724823305be37641e1803d10c205bc3e88d9b1af61f6c197800487a7013c01885650b0a220216fc2df079f05bc1e143c18af2157442443b3899a38ca180c30126f10e4e37182651b2903be0cc80ee871f104c768433f899a0cfa1c0c4991f610bce01d849905e50d9e24e813e867f1274244801f26490cc63be830285e71d3c1eb42e997222d22167c2751d890b2e32c901d126e0c4c7eb8fe48483189416540059bc6001412042bba16610d4851840921790a8e01c8945270e266c3eb4137826e4d12141c50b0a12251a13fc19914ad04de09b89d11b49091e0e8894d1205089e1c7807b269d08362b4922e84171cbc23241f9845e157a07ac00d01e907b60b784b880ff0ec403f41d58bda4a120d8c115136106be0d7838081ff06c4356405d80ba03fa0dfc367001b01ec006418ba42621948da91cf0f4621ac43d877d26e21b24718915b0bea189432585610f36089c2c287e50fba038c3cb8d97077a146443688750d9e10e442d84e7079e14f20b9c21d031504660098e00822f044429240ef862e3cf205dc07b017503b603d80cd01770afc00682b4810f07a4958408384324652033c90d051d012e53388e7016e27f200bc5cb07250036744804b1dbe0032007c33f169231d2006c00d01e2019c08c820b0096003c19885e5045e17cc04182cf002e183c209840908c645845988ec10ab624ec5d785cf0dc607145e94017810e179402588f5001e019c041800d059e03c408c820b002e118c8b08e991cfe17cc17991db017639b2043c00f0106005c1988b7d018a0cb46f0824c81070034a268761001e1cf40258331082601f2033c04b001e003400b83310bca0acc08b811512fa22fc5be80670e7a51343b0807d810a2ad2033c2b3022a17944be82730499012e00680170bca012c445809d01065024006804b1d320cc4445800f018a003400b804b013a16cc04193070a8615cc20d934d0a76019c05380ed2175019e29f824c80970acc744919e801f003430b827d052a005c19885e5001e14542248491093a35c40a1901d213219a484a400f802e185c2f28f5d14b20cc4006827d052a17cc63490932142409c0a18f1f169607b41e4822516921f441d586651709003600685e5089217941988017001a003c9bb85150892360c6b8855b12c2012c38f400f801a17942248331002e36d4006800f0dca17cc2ad8951023e2ecc19687710292019c5c78a7116122eac312820d030e2ec42978ea90a9e219442183590bca3d746da810108c6198ca4581bf1231019e5d98bb128261dc42978871103615146e98b028097021c5e78ba707422c3a007cedf1b6a222a006cdb500fa0cc400b85e5001a003c382829302e625849048b2e801f13fc55a400d83aa36d4744811d1e0a0cc403e93c1045e0c941968139001e1c1414182e909fe22cc025800d01de019c1fb404b91ca138c2098edf048e0fca007c331065a47a417c8db51d1201f438980170bca2164149800f26ae31ac248804b0ab624646a483b283ab01f44678db505463a62076c7270a1e261469f407d9b6a01f4052ce8903f101f6198846500fa183c2f2822f014a0a1c36984e2814b01f461b8db5045e3a2408e8413123a2ad203ec017255e233c6dd807d014a122c2ab40a58662119203ec33108ca4e742f2828f003e36ec467801700fa30dc52d407d814a1d8427e40178bca08bc110807d02d24e740768db518360a3c95792d11c9a00d4007801723a612c448a8d3509ae1032076c07d066203b40ea8221045e4b9c25293c1289907561108e89186103b603e81690bca32849bb807d02d223dc28580f1273a0cc407692e70192240c98d91db057639da076c0151c4901f6076861701e20f04110822f0566503413f801500fa057445140ed84420cc42f28db518360f4c74488ab03aa1bf430b940d133203b4787894887a7179460d8db507a50cc6744862d0af2179411786990e461ca474c82b3023a07e433e88b3116a247c4b6833104d11a665e6862d84e622342f294330c571acc08f45df8b7625621cfc0130c1e181c054937712860334065839f12da031431a4281843a4a9c140413fa76a13b42a88ff7091a34b409f425584ba1614027802f1e021f443ed82410fa61e442b3921b06a209522c3c0510f1e4e22237c587155908d63c28609002617442378edf11061aa4330862d0c06183438982350cb21274026446f896612b420487850ba211ba2edc4b10b933634a3f8b1c846b004c35c8234813719dc4a6409982de172400b80990136137406b81cd108d172602280d48b8b1c5484945ad83a61ce21dfc46925fd0dce2589356861323bc58642d38ea21d643b0805e82df05bc73c82d3069e39242498e69126a398a169cdd902de39e4055834f0466390c73481d3069e392401e82d31b821f5443b83090e26360a169c251002a)) (q (ReplayFast.packedGroup 6 0x14641eb8b6919fe118c05b8a4c87af0dfc1b383d70a36147428c8d1119fe142423184611a2a11549a88d1287af3b641bfc40906cf0a9c768800126fe354c6e1840f07fa37e47918eef0ace01446a641e58af20794a3442a7854e392a108c001096e15e42f185b70d36185437680a9085610bc1089356854f12fc0004285a46a1bcc6b042778ce204c40de41f38cee1cbc34d8d6309de19442b041bf837e3862000ce5f081200020d9c4151cbd006e20a8d64800339ac725801b1cbe000409bc1d3096204da000c01b1cbe105472f8e7b04ee491400083ff0509000673d8277248a397c00081b306ce371a0d9c49903be06cc1bf881e800339ec13b8001054e12640f9437f8f1a1bcc6ab42a79b9e10d46de41f39cbe000473d81f308260aec7a24285800239ec6db8ef51dfe12640d984351dd109de018803b1a5d06ce28d8519093a13b4684401b9af2006c72f4115887210ec766401b8036102472540f5854e375a00dc0f507fe006c73d8437006e000421d8f131dfe07cc24884991b9e3cfc09d84ed09123fdc286850f09a20a1207ac001082610ec7a2401b9cf600dc922800108763cca000ce7b01ea04541eb837f1cbe006c0008037086e16dc9228f0923423cbc6ff83ff082a3bd46ab8583246a098c3c682768003147c28e8d9109264914934800100622134695882b08020f9c6c3401b81ea35e473d811507ae0dfc07a8e5f0ada147c28d85190a9a16dc00d800d08c6340461384ed0365006e2f1841507fe25f428e801b09da3cec77d89b91ab916de28f851900f6079423080b9149515361eb837f086e395a29acca115e616dc3c28af70c9e15321ebce7b0812103c20883fd1e46354c777923510621f648f48dc3252a37e21bfced11cf6147420983ff082a3b747638d470ac626e218fc6eb16fa1edc22c42b3911602a2130c56d07ae46cc410853510fd097e20a8d46822b045405441f387ae06fe8c29234822b03d408a41b1836234cc1328e0a8363098412f8d60822b003415a40f59cf603d40d88e5f1c52376c72381bf022a34f401788630fa220a49808e570dda37b20dfc0a90363397c0d88ded08c606fa0d8c1bf0362185c1008e4b037e07cc73d81b10c2e147c28d851908c603146808cfd1a3612649f28da683e706c430b81bf04023c1c0f98ed08403031498841f39cf607cc24984991e3a3c5c49a8dc283e703d471c93011052207c41b884f1cf649a478b8f1d126a077c6e141bf8362185c06b801b0a1239aa0d8c07b0152397c03d80f501ae391c230851f0a3614646f68c271a02346c76281f281eb39ec07a8e5f001a0acc04e8965036219540df8e4b1a7a376c73880451b4e126418f40f5a5ce0acc00680d701ea185c00d837f04010c7e18f892683df4884094879283cb147c28c807b08c202a4613401b8e96146c0f281ef0e8214646178a4f0036345a379c51f0a3a483a336d2650cd91bb623180a88dcf185c2ec8084841b048c8fa88fc83fb2c545fe86011939008612880150442058c0fe8021082608321a3c07b17b201ec1ae834715851b96359881105551b4e39d84d68d832a743608c588d9f17ec32346cd95d24fac5b146c9874e47d2361c221068a2304195813d004d06160c28ae88d830d2462246b98ee248f235bc5fd169101d61f4805100e917ae1bc82e3080e1a442f843b5848a14921cfc7e3005e0ed2063c0c70bd50016002839e827f001409f43c1800a0f022efc0050bbd0d9e0028366848f0014123409b800a026a169c00505a5128e00284a28b5700142d54207800a081a11cc0050471017e002805e857b001415e45c3800a170a12bc00504ad1ab600289ce8d4b00144d244fd800a13f234ac0050d291176002845c8d37001441f40a3800a028a34cc0051cf90c76002831c8cfb00146f7424b800a092a33dc0051c9d19d60028e1088a300142284669800a23ea332c0051205192e0028b28827b001409e4613800a184a316c005136d179e00285e688b3001422c45f7800a30da2f6c005120d17660028d368b1700142c545d7800a270a2eac0050d81172e00289da8b7b00144f045b3800a27222cbc00512d9131e00284c68b0b00142fb456b800a24aa2b4c0050b2d158600288488abf001447844f9800a13e22aec00511b1155e002889a85170014145454f800a1d8a2a6c0050cf514f6002869a871b00142a64311800a0c42104c0050411080e002820282bb00140ae405b800a016a01ac0050069080628489a8819f033c13941f39b02332c1c68cdc819f1bc400293d30ce619d436185750bb2367467180cf013a17440f98269169a01145b7944f04022a343c4805a83e700142eb93611b1e07cc0ff88ff1699033e067853d0aad033e06786f10d8636749e9854f1b1e3552067c5750aae033c37886c319c62d342ea816716de29aa2abc6f10a9f15d43618ce3169a17546f091030e1914f637893d30d8615446c785d68a4b44c445c44e9800a2aca273cf7f03323fba26bc0050de512f62f2800d0152186209bc005026d0dce1b9928a897302a493f44a58d561aec2034465800a13a2206c0050ae61bb437385bd11e222d45364293827212f2100c013080e0a4c384820087ef1adc5584067800a019a17dc30d05f60c3c7ed43cf956e0ea452b43c38e76166a1c1c9f5143a239a1a7c3bd11850cbe85e85832151) (ReplayFast.packedGroup 6 0x4fc04b4121812e048409fcedf023d048608780c30192004c04b81110cca142c0e981cb019a01ec09f86c30656048400c9211001a3b5c4b7413f888e3c0a090c097021e074c28580c30192004c0888665088e072c361832b003248444bf84e2821f043c2048096821f025c33381db0a12142c7448e230b5602ec7fb80f101e60d0403d800d11ee1c9c3978ed705ea181481884f4812f222c04b814504021ce40908097028a0804168810f1eee056c96e80f1027e0334284850b226615dc81190bd04e6098c1704145812e03240734097827e030c04b90af085a142485d409782420324009871903fe056c96e810f164241ac1148f77213a03c410281b90bba025c0a381452102408c7f481c3211d051e7f480310792049485c8147092a408c2b88b11112e207c17c878b1c76013c82c415b824203c40ff80c9019a04fc0098719001a1dbc9c686630a824d0409c8afb0a1644cc97f412184423a24090413f844211c206cca67016e239a019c013006603643518723078104de24f8e3281b3036401985790f0e1ba42af8618806701ec06c803311e619543c38977082a3b7c2d9870c822b25dc16b40f5832608e2019c0330b363dd2019c64f09ae004c2da857301b2056a00dc5750a7a101a001c49f0765000672f800107fe3942000c0031cca00cc7258e5f082639c407a8001093e19dc2d185650b0648d43c6887d0366006c36286df036216ba00dc11505f248d441887d90002127c72f801b0fc6381409f81f31be610d470741158002127c72f801b1aba04fc0f98d4f086a359207ac001093e397c08a9235106a03d208ac0010aea15e400d8f45057604fc79d40f5800215e472f923510621f6408a8e0f026e03d4789413780364c0479f8e3d026e027475f8dcf08660c6414a87e31cc2359208ad23510621f6472f801b086a03d47868df3026e3ad46de82a5086503d691a878d10fa20c43ec87a70b06000424f8e5f003604fc702803d082a35743f1921b04c60d6c6e540e789665122001c003006710240734003800600cc07a8db0806700cc910884d1056000c08a403380063b4424880f5006604a476c8ead037e105408a8d47106220b401687d9109e06f42998de9047600047568013052a0a9415e8ee0837f0c646f44115822a3b4207ac0031da203d413b884d10560456379825e81eb00048a28e8281cf000400d93ab1e3900ce00d800101ce36c2001c003092a124401980f504ed00ce6d3801b00020114019813711ba3a6a019c01b00023a4c78e83210525000e001881f0f1a00ca001c51b0a3a03d423b8475000614cc1ee40f5909a20ac019d23500661bcc14284131aa500ce20a84191e45006e28d8519022a006c5b5851f1a02397c6bc846301e9006e6bc81bf017e00cc21d81d70036397c0f781e51b9e06ec75f41e583ca00020f7cd79006610dc00d8dbd03763ad20dfc1151cbe147c28c8b61037e118c4fb41bf9af200cc28c81150876147c5b0890f0a3a2da40eb801b1cbe00dc1ec83c900020404057823304220a9c1f684ed1b9e3ccc77f93d903de06fc0288f45082e3592119c1150a32147c5b084611cbd075e08a8e5f1af2075c03d84610a3e14645b080b71495075e0eb8295000208cc0f1836683af397c0eb8463022a006c28f851919fe2d84571932f02aa37220ebc1151af2146458d80a906cd045600d81dd022a397c00081d70e5e0dfa0ebc1150036397c01983d91af2000428d851d0a32118c23081d71a2210ec1088dcf089e0dac28587250e56342402d84cf27b10dae28c851b0a3a344426e850c83af045472f846108c608442848507022a397c2308d7900661134276843b003600cc1ec80010d0e1d2c3a387410a32373c77f93d9037e342c6868643239a1c5a08ac01b00660f646bc851f0a36146468081150876075c27685070a1233f41b593d91b9d0dae72f8d7907ce00020ebce5f0a3e146428d8d01035a006c6bc836703ae16dc23441158a36146428f8d011cbe00cc6bc8001086e10ec1198f130a0e16dc12a401b806635e4000851f0a32006c08a8437087608cc7898d450af21cbc746851512923ad41c78cc9097a0dac71b438f803608cc0008d79006610dc21d8f130e5e397c1bfc46308c21152119c0331af210dc7864211806635e4000843708763c4c1538f0c80370dfc72f8d790422000472f8233089a4b4c1c780331af210ec77f8f331d4609dc426882b0de6006a119c00125a6397c1c78d79006600dc1e4851f0a3a146433183d7138e10ec108841508263bfc7998ea31c7a3d146b2813104650f9e2f185b728650f5e1ff8e5e871f4514000437f9cbe35e41088367806635e421d8f3e822b12dc00040f5816e293a019cd7900020d9c1bf83d70066118c23083ed1d8e04541538ee1082a104c6a382851dba20c43ec80f51bd10a9e3978454822b0dfc1eb83671af20a9c0ee83e6806735e4153836706fe36c421385190a3e292c28d8d01138e272c019851d08d202bc2db8ee1022a3b642768ed302520e3c20a83ff1dba351c2c38ec6884f35e4153836706fe0f5c1f3851b0a32147c68081ad1c990f9e6d8851f0a32109c1f38b60884f118c00984610002146c28c83e716d627dc5b680b911ce1bb477081150bf63b64227842709e62dc4395805b0bae3ab46c98de906322cda1f3c1bb1d590f5e1b38d790a3a)))) (q (q (q (ReplayFast.packedGroup 6 0xcc206840a81ab004406a8025021d028607b804d80220064397913d01ea02843b091670022006439781dd01420354012804d021f1acc4b5404d8ec21c8c39484b7009a1e8408740a1802200643979143023219dc35186a909c6028426d411980220064391872900b6157c2bc8013080e1cec2cc826a81eb004400c872f01ea077206ac01100321cbc06a81dd053e03d68a280190bca00442bc87230e52009400993411b760a4407a805b0d221c84355891481eb17942bc87610ce60ed43bc40d5802200642bc8025012e004c07a8119008a3d344798de703da03541028193024213643b0828708be180c23489aa82431c8c39485d900b608d43d58914823303d400880190af21cbc01280970c5204643db81e31c3626aa08cc0f7002200643918729004a025c2e888f3021f0b8c13540f781ea004400c872f004a03dc314924d021d03de07a80f70031043e2bc86290f6e459a07bd24b1bda346c96e80110af2009404b80131fae12ac07b8ab50f8e046207bc6b30d62140a07ac011003215e43948025002636d497385e5268219e43bc86a5048a09aa000c001069d031e00091de81470004a23407d80021f0a033c00103e1018e000879880bb00043da405780021d32021c6bd1569006621e80250022010c00c86b3112625aa00cc01900221c942b0801900221c94395850b009a010c139853d0d8a15f4619404380320044395872500b6142c012809703a223cc6f38043009a09cc01f84650dae2ad2021c0970022009439281d103960064284872b1bce010c02b805d0d661fdc4b5405d9d3a00fc34a40578396074407e8e670cca128c031404380221aec3598097004a379c47993ab00321cac392805b0a7a142400991bb008628e4234805725ba17c42f582870a4a03d202bc05b1d3a00fc136837900ba1b7426a866480874eac2e883be8033004404b80130ec21d4c02180190f56015c8d685ed08d2103c97f4019a2fa019c00880430aea00943a98761012e14242f6817103a24eac0e98de700fa4b743fb8f1b00324bfc12d84f480fb00940088013270617a41cd83eb0d21019e008801300cd010e02180130022015c033c7c11569015e35586bb0c6d010e139841104e6010c01f8097004a3b7c0d3404384e645f400880430a121d843a985ed06810136104866880330bec2254017861a408a008c025009a00440e980570032005c0638b40802f004402681c9039e005c08787270e5a16f46a84019821e0064457896a803301f4026810f0022074c00c805700ce1cb40e481cf0a12005c5be80f7231e260405183d5248503de04b810f0032001c033407d809a025c087801900ce1c9c2b985d10f6e135c0034067858625aa02bc901021d006608789010cb201342858017012e00643608bf51462324464180e301721e041814019809a00440e98509002e025c00c80f70242154402b807d051a0a7a02bc551002204e402681c9039e005c08792dd00ce015c34a412183a6142c17a92dd0f7a0d0496e89150fe503de04b934100fa1814449407d97f62fe450c8bef294e2fda00cc04d002207240e781d30a16005c08780191e1e4d0434a854f040a0a2c14f8bf100472fb4540401980320134008850b002e154437f86d90d0a4c8c96e8915051d006602680110392073c0e9850b0a12005c0878013250e04ec141855126820a3414f869509ea010407b854e802301342858509002e043c04b8713037205b419680230e4e1cb447b896100fa04842468011003e00646f39217284e0b8c6f89242824330d40ec812080fb324c3608bf514621a5c6484023865a008c03e810f065a18f20d3d2ff1e9a24f20b6c10f0f0a013400b81a70e4e1744205404d8e7205b40878097009905b608785d127821e149289296802f005c9e08017021e05b40d685b9231106b600b802502da1e14489810f115e004c11a89af048a162c271416d802e043c04b8739009b204400385d30109005e00b8edf021d005e00b82f90a161424389816d267e0cb4a118f31009905b600b8013065a05b40e987830e5a257415f896a82db0cb419287c702da19d41c682d922ce01841734017821e005c0d68785253106b600b81ad08b600942858509012e1c4c0dc831b215e423c81193c312ba0a946938de7217e048447b848c835b14243de924b07a1005e2858509012e005c3c2878308d238247334017812e043c12d85090026005c39381ad115e182430185d70a16138a0d6c46907fe399a00bc10f0026008c39986ff0e02005c03e41a78ba2090a0b8c341081231b20b3c1c7035624b20adc89306a504fe1be859d049a367c4ea410f823e009409f810f00260054196817102b61e141d68243240a138c301860928460a1c38681672782450c4c5866082cf1e140e781c90e4e155c318864a82b70cb40b6817102ce04fc17c809700261c4c0ad8325000e1e0c155859b240a0e3408a855d23f620443de83270099056e09f810f131e051e44986b4827f005409f8785064a1c342ca898d0c9e0e3457b413f821e04fc2078c08827f025c2b9831f000d04868118fe9116e4302087c097065a074c0b385ad064a484427f87350f0a001a04bc221021e0324090813f034e025c57d81ad065a1acc35e8d0328923fc416f4097821e04fc04b81c70b96088409081110d5a05c427184130dc905164bb84fe827f) (ReplayFast.packedGroup 6 0x329c0778da881ef1f5c4128687009203ec07b80ef1d623fa207bc0f7009103ee024849100963ddc85e889d213a03de25690ba8093012407b90bd2182408c2b7804b1eee009c0bd909d0fa61e441c981bc81ef42e402490c1081e4274249840f213a408c860804b14f6356a024d0b900963ddc8118a7b01ee3fa4024840f0de215d484e8d750ae2420485d82fd026219c41e387d10ffa0b941b482db080642a40ad80510cc62b3492181010bb501260258f77204600bc53d90bd004e4274024857d07fa42a407d8d7521020bf443091cb02260e7a07bc04b1eee408c0178a7b0292066407b840f217a05f43eb87a51b9606f2089c3511b9903ee0258f77005e1b7c8e582f905fa4c0c8404059a13a010466986f106ad013e20790bc809710642088041a13a009e1ec81cb004e2c84013804b07b2072c85d84b102260dca013c04b07b2072c4ec8059008203ec85e9023007a42ec49e92430962144420285e3065e009c09a921d26ae42e40948e950862124c9a390c10f9a0ad44bc40278962408c013895d04aa346411b404b87b2072c07d902304e6013c7db811d217624f492184b1009600444ae8d69004e095437e81f6809f013c07d83d9039642f481181d1178a106a0e8cf770ae2416412c889d09222c8402293572321013e7bb804f00a241645e290a880970acc02541cb81f63fa466c81ca82530be468240efa182106484e90b9092a04a40778f768397408c84e83c70fae072c0e7d0bd0f4a408c0a48f7704e603dc0cc8581122242ec8549059099a0cfc24141cba04642741e381cb21821f443c681cf0dbe074424890bb092a42e4202867721520cbc6b192ff127a2e5c276809f098210b422183e483a3352484e41cf8292101416441cba17a42740a486e309320b242028da88387420417f82511eee00b40cc827320463a7c84e83c70fae1e942018dcb215106f61fe90a8821b15542a3861480b71c8c02d40a1816e02e4473408b80f606f2007c20b00f6004400687270e5e17cc52c80a10826118c76b81cb021a166c0e18c750242022c00741c380f623dc5c2408b8c4618940458be718ae480c633410d80f60044052ca59021a070c31180a483970284209820b0026072a050c20b002602840e781cb923a072c27141cf8416028430786070026072c27185d30bbe047a0e5c60f0c0e004c26f824b1569028603d80110e4e072c05084d7024206f20e5ce89041601ec00880130e5a143c5be81cb262215ec1f08a851d4e36b427e820683973a2408e8e8908361cb439781cb231e134c2fb8ab4839701ec008853b16fa23dc006820b0e4e3b5c744872f09c6166c17b83250cda09ac08f41c99d12148c23183ed2851039e4bb870b0e0e2342069c03d1cb100e601d80391e4d015602384110239011e20881cb008e039c20781d1095a10240e480d300aa1f7c0e740d38396103c0e8840908a619741398163095a45fc02380e701a602ac00881d3048e0cb44b080dd14022e8c162828080ab015427b898303a6073a02ac01300aa39049dd41d187fa1024207804701ce0c6c891910720923e4489386e31669073e7f490bd1eee430424b90b88397102402380e7081e0ff4080831b0f2907262568db9002214320e3c40f159d070e233896b101604320dfc61508d2178c89a41bd832625ac443810d0f66119a0d9c60b08a905b63138d2281a7011c06b80d3015251520add34708ad04fe53e85fb14f1017e02f861680b71ca402d4037806e00c401e8f4e807f04fc76f8027804e05b409f4027836606fc1b6813f004e1d4c318840a804f01ec0ad8a3512d602e40d981bf027e004c94b876d01fe119c0de8fb711e649246f38027007e09ca0dfc46102b601ec51a80a501ca004423381bf12d602e414041bf8f0226220dec0a501724a9c9ac415b8022056c0de85510a86186403d80a902b506f60d980130e06494409f415b8366496c09fc1b30026223409f865d1962025c15f815a827f01ec054888d0f0e06cc00981bd023e0fe40df855f0bc217949a4813e837f22340d98013023e0fe40de8787002225d40df8521231e25dc90c89d31e8204fc29c832d07ee19ec0e7883b05d906fe0d9888d023e36fc2c281bd802a1c320d9c5d104cd06c6a4d8a7d06c22f3a0d6cb6f057d069e5a28bb0834b1c94395805a83270a7474093ae82df01ec05485cd076d05b603d84b882cb0b749ee4121801a499208cc56304c605ba087c0b714b903de7bb8fe9213a059485c40f594de0d245d440f180f603cc078820281431d4c3b0855f1941025e04b84152799025e01985cd076e025c3c380ab0cb618bc2ad82cd0d4e268204bc5cd006636ca026c07b0c1a013406b405f8022035a012c02f11c100666e2801916120e545dc401987420e2a00bc2c1034a1a42008c0a1156a0044050804d004a025c00987830d621abc35186f1110a005c38292dd25b2017c3de87c10d2211a49c18c6c802f006400a801101421bc40b18025002e2ddc3d78b98802f004405086f10d4601343c1809700261abc44286b1059603d4392805f0f8211a400b40f5861a409a026c0110e5e03d40ee85790e4602840128013096e0b4c02686a3078213a207ac0a1156a009400885790e4600cc3db856081ab3f647f782a51fc9028600886b3009b223400cc0d5014201340088019004a004c55a87230e52)) (q (ReplayFast.packedGroup 6 0x19c3fc824080b717ec9294059a7d205540ab8b3680ab1a8c00b8310807300e47ee4053830a3382027c17f0e0a167a021c5fb010209ea020c461004d006e28a8f7a80330014054400f94ba2f1c528400d8826009a002c07b001a003c23180050c2e176400886e901490016006807b000a138426e80191a721bf4a1987890dba157a00cc00509c2010c0064005801a01ec0078463000a3a2434d87290e46004c00c88b306f209c400d862b09c5006e1bc807b0db60fcc26f863900ca4f1a00cc00d00f6003c34d80130c0e1ca41ff85791d12152c33986a30cee03c4271898b031e07d40c8400f80aa00340028e8900f6106c025800f0026010400c869b0e521c8c3038569116622d4252859709c645cc26a91bd07ea467c30d930714ed0066007800d00f601540028e890096004c14a841b0922138418e87cf05f20742007c00d00f601540028e89083615e430986170c2a1edc2b08729025100360028e89003609cc006807b001e1bf4a038d3900320924278811f05de016200cc0051d1209cc00c8120801b01ec00786fd00360014744800d039609cc4468977023e0e1c5c2401987862232007c01b000a3a24007801908c603cc00993c1024e0484027899d04e1013e009860f0c0e001449d888c8033003c00d860f000a00643c186f50daa130a00cc01b001e4f04090800526ee173c03d8baf02d229642f9801905d1006e00d807b018a185a00dc00500f6043400d8617001e051200dc01b000a4dda00dc07b11ee138c00281c90be6006c12786b500f6185c007800d052d006e002855a8033071434f40058036003c008801908260014744800d21be05fc98391d480372b1400cc005082615cc744800d00f6040414a8019009e006c3a8859100a647ac2ea825104d200a49838611274a033495f823f028626cc86d90e31f0222a48194053800a174c08f404f803215cc03d945280370064009807b003615442f0855f0da61e22020c0cd0235006e00c807b0891006600786070082006c00c4041801e181c009800500f64f042c78513156900667448413001a140498391d5001e014c00980050242016c062820102f200642df8269133a38ec262804f029900668498a37003100162098e89001a01ec065800f00ca022c0298607002604d400d805b065a0c9409c8005123e01047538e1e800b001405d401b80261d442c8801b1021022e06580650ae6022c2dd84d70eb21162045c0cb00ca0484008808a819701ec30b82f9082615cc744800d00f60a5407685010196033498386fd0fce103c0b5869b092207420b5c32d064a18d40b582f681db01ec0258d7101da024a0c8c1910ab107662938c1e83af4a9c3b24087875e021a0e8d0490e6243d20e7cd0f1856343c2fd8c2c81eb083c05b80f482b3056436041cb9d121bb498340878ee6021c99d41c7845607ac3cb41c383d608aa0decf9d07023f020cad1d709162b020bdc033012e19720bbc21f043a291a01ecbe317d60e445f24031806200f47b141758eee37aa0b0c25d07a5049e29f8126804b00f4012409b893e026a0adc0b5041e46ba0a6c60f1c4104d62e385de82630f2c2c3406b80da01aa094c55108b9049e2a589a28137081404d4125a95643f208ec0130af2190430c82571b39046656388908227235c99581e911a6219a049c32d012618d207dc3b1042617f435b8745292103de204802680ab102402a40f58bf61ae2077c415004d036e189830d1fc9025655c80f51771024e022802880fb52e40a14037806e35f47b3802b1f49016603d8bb31722047c44681a714b230e4a4f85f3131e06da027c71324b2251c87a9005224e435c185866b05e5012e25782548093198c2f78450808303149a240278082012c20780270ba2012485d849d126a24f492189330bc635cc00893568097009c02582728083012c7bb8049217612747f480270386122c26690a900a206648118cd90082164c84e40419202009e85d8041009224d4013804f0092103c15992430bc614d2027c041004e103c024893512790106013840f213a010424880491fd242ec24c90c10cee1bc42ba80ee804f0104013804f00963ddc85e90231fd2124402484cd0916420418387e30fae0ff40e7404f804e01047f48cd9217a408c2b3822500962b3c7bb90a900a20f2c016804908d6396c3f18795073e1f443eb87d3042a05340ca878d0f4a1e443c5817501be0254049807c804f42f4020804908d6012c7bb81490276408c567802f0ace009c84e83fd2152013c860849b0952214c26084df10d21cfc71f852b15e1013e18a86e3239501060278fe900b2010485e80490276408c06d90c10ece12a206dc5670092012c7bb817b0dc61f543e988770f220c041c9908104a642a202cc40f213a012c8118a7b00b2356c860404f80963ddc0cc804b1eee408c07b90c1009e046485e404f81f601240258f77005a013c3dc9023029203dc6538161024e4204092811314ea1a0c11880db0b2a101c17b8833051205da089c049093a42ea07dc0f72182408c0258f77023242f42b98577217e4274151890481ef012424f804b14f629d2027c8230faa012c7bb902301ee257c3f1804e81ef2c4484e40efa7261afc6b1865f0b85012602480ef218212bc85d40ef8092012c07b902301de12d47f481c7128903be8118687009212440258eb11fd2) (ReplayFast.packedGroup 6 0x454c096803f01b100c601380c505f219540b186510e1a08f403d863f0062283c50480330a52219443891b5103641944ff804d229200dc64b8ec1166221843718530809b01ec0268a15078a281a019c21f140d00c601380c505f219540b1807b00622f4405c80e500660424911821b14e100ce05c8655018617cc3d6883d088210fc20e80c900662232064d46f192e19bc7de4031818a0be4013865502c60064328870d00f617cc10e80c9124a248c05c85290d4e2194433886b0fe220f48a98441025a00c406e81e903d6037c070916704ea0ab41e38d490fa20c94196878b05ba0524068813309263f02062c0270caa058c00c807b018a19645bb8a01173a2e8c064c0b9043a111429440c5804e195c328870d0a7a131c6a084e12661030e1ff8026815328f4524834913d1029e59f834914bd024e002802680cf050c7f24005800a019c08f405980b21b32045c01116b901fe1d191f4804316343a2949e80371aa40f04005803600140458928800b006c045832d004204340028739018a051a010c01b0042024c00280f280c317fc2c4401b8116008400d80a900fe029c0618021003602a45878a59014e01fc030800528e2217c58386fb2841030e5878a59108a2c0a054c1b700fe217403f932b10d621ec44680a70efa006c2318bc10c4617ec0548642814f006c03d8bb300cf3a24006827280370d1c03f807b00ce0b140108a5900c2118c00d80c323ea2fa405385c0818714bc5f4886b0c4621ec3678cdc803701fc0108e890192030c13284e10035032674480050b462c7c06480a901d717ec67d40c980fe01ec03382c500c2008436f85a72936030c1b18a5d265621ac43d85fb0552190c56480a78c3a4a22033c02100fe019c05380c314b21df4297886b10f603241b18e1d108a33ea064ca9b02ea2b72061c35f06ba298c8fa40a780fe0084061835d014e2aa442e8a548187030c033825100fe00840db8a591089030e54d834d1885029e03f80670efa008452c852f10d621ec05491a880cf029c2098066814f094403d8bae80ff118c002807f014e335c67a87711dbe2f240618c5f01d632942fd89208187029c66b8cf500422d6476f8bc900fe018474480c30c8a188c3b886431eda222467488791a9652cc66040c380fe5044053cedf014e2f6c1ae8af8814f3b7c01080c31616029c03f807b1ba6205c43d876b0152191a061c07f00422964061835d0242297a061c5fb00fd02a62d18066814f3b7c2e7407f80fe01ec57a885127b63472045ce89223501fe03d8cf100f62bd41ae8bb280c301ec0308123000a0084388909680c30184054802100f6296405380fb07624cac04588672406330c3f880c3191a01fc1678cea814f296403d86c916b6527c311811680c3018401080c9014e03b4532835d16bd029e03d80a719f103b60108a59015201ec162852f10e2206c6ee807b08c6337447e81c4819305b465640a980c202a45c48c2306ba2a52054c02111ce4cac438881b1ba6084c03d81d9293e188c08d408b85524cac433911323f20a8440640618042296412882f900f6018404587110152076468f8b6d15ea33c43ba8819102a1f1442087f1019102a6231802101161c440308a5904a20be4054877f01da1e7444888150c3a188c3f8926516c2341c613827500fd02a63888b59183a33d466b89bf15b21dc43118649111e22243e288410fe202a2045c02100c204040888a590232022c9018b128117008452c80610202044408c808b14c9046609088e7074e0462090c3a90231044603d82c514b214bc5a488670e8a188c43c8111022e1c7408dc463182d045e2318b508223118c66e410180c2094403d81d900420be40538b5b19f22b6c1d8932b10ce444c3f8883d019302fc054c441056249bc6a440a780f6076436480a880c3008403d80a700c2076406180c9015302a48fa40c980f618040ec40c380f623f2030c5ff0bf6089c61183611876174c03040a780f6048a010c0110042046c7448117014e048409480c32196046c03d81d9002217ec58940c381860324088811b00f6076400881d30cca06042238b130bf6046c6018011022e00840dc82f908123a240938a8715162a0c7bf90a51fde1b449208100824f3a242734121a79e245a08bc11b1589029e74485ab0022046c03d8127024204d474480a709ce074c86540a7881242947448f7f024e08bc06180c902220044010811b044206e417c89411b1e14e4223813d1fde074c08b80a7107104f60808491092a18b486241018202145c0af41359596049e84b8011023601ec1064121844e23f41a483a70bfe32ea04ac1b70722025208dce8905dd019e0868e8900c20bbc270851506750186093811b024204a4061811108c60884116840900c20d14033406180c215ac33291b91071019e08d8127025203240888221045a06a4549813d00ce2bea094ce890b55049e08682f91d1204041ff84e1003614544b490c882430434562411b821a1b7c2048e8900f60404163826d0242185c08d412180f60ca208dd0cf1efe417c0b090a4821b001417840f39ae20a6a078c349189903b61dd8299112103362609388819712842cd918f0cf903160e98045096218d2021c091008502ee04887eb1afd02a603d81d916e60e9467c40a581c61e5a045c34916850206698848b0649019e0e9832280cb))) (q (q (ReplayFast.packedGroup 6 0x4724027949f00ca219c039806f2302018431087f11d16050416782ac80bf06d464480050dbe00fc6458161052a01f42fd949f24a6188402f8251132640aa02fc1b5191200fc64585fb004205849298563239221ac8a9886910aa1efca4f86210c3e1d24557877d12c6259c5cd807322b213ec05780b303d6038402f819b010b3bcc264407d8026323a033c013191200fc6458161191e044c5f880f500cd017e26f8c84807f00fc55a8013166632240b08c8f00be18c43178c8126564a3c659886518f2107442d84e10a2a1934210405f9912323c3b98aaf02c2031c5cd807300bd019e98b8c7880cb322c6438c8f0df20584644818b187e01949258e9108b603f431d81ec80cb05846438c8b1902107c42188652426322202fc1611666154c032816101ca017a032cb3314b2322c8e4886b22a61d940b04059a426219c43c911310ca20244388773077252cc1bb819f03821bec40680ad0e3619ac0c1805d00b2018a02fc0411901016607080ba80270044009878309c2001445d40138d660044009802680a74bcc5d94051a3ba065201bc20f006d013e3b99156809700c46d9404983ea026a012c29502cd006e131839e80330034204807a802f17ec56d4007877a0cd419b8064800b00c400281b3087a001a002c4e10009001e00c804d0032001c0188005003615e400886bd002e1de406b829f06a5005e0188b7c800f001401884e1000d001600c804d000a004400c80d7002e009402480170022006406b8005006217cc7dd80a1017a046461c80272546188c20a83ff1ef642ac13280748093005c008801901ae012408680a11f750126008801901ae005c0028025817e3eea00bc0110032035c01888f7000a012c39381b30e5a03dc1028017004a014c05380b51f623f040de849301963ee2012c017006206cc07f801900961b7c07b801101ae00143898025004e14a4433886b2226454c02480b502b63ec402f8fc08093297459e834d1dbe2c22012c0170062006447b804b036607c400885f32416219c435883d22a60284013812d087e0ffc07680dd2625005e00880310366060400c88f70e4e0814025808501ae001410381d1002e045c08d83490221005e013803101fe17cc076801707fe480c2a280fb027a0554925913501fa4c7405f8f9d0092057440940058022006401885f303b2239c002815f0426009c2a2841507fe05240df93f10cfd001600c8011004e001401281ff082a104c7a88fbd04ca3b7c5c14025804e0ffc008801911ce083c01881d90be6484c0e2854510ce20f40128c250d8244d40fb841d087d009600c803103b2004447385f30efa00940aa80a1007322c40f48302804b239c1078a8f0efa0714013854515120ffc53f9135083a0284a3640179dbe10540b181268027004c24786e9082606940d489bb01d9004e37486ef07fe104c27080250072004c36381f30a79004e3518013002e1684122811e8073138420983ff082a102437786e922e6009401c8051009e00c400c86e680a303fc0a98059100e0564294878110d647d41ba9153061e06ec13f881c809f1b7c7ff8ffd1ec2403480780510b06159413285af10fa1a7421d878d0bce3e846948632807345cc363807d0cee14f403393e30192518434e4025a2e61bbc204841507fe104c26f84e10dbe150c2bc86af004a013c03e8fe500ce0abc38784871ffe00e48068583012501f60a98059100e0564905886b23ea454c187881d03320f3a027c0ff081210541ff841309c21b7c054805900fa05bc04b804f1b0901f6403815313c647248fa886b0b3e01f4187915301560f3c0cc8106815302a40278fe481530a547ff8f61201a4fd47f04093a33a07ec092405d877a038c02e403980720c4c18790348073036c7f0402581a6009401c4055812602a2009c01300a9082e04985c88413024c7294177812605da103c0931321081600986d28407004c43940e78026039a0dfc093037d06ce04981b28403004c71741ff81262c6a0fbc093070507ce049825a83e3004c1e141ef8126176a04cc093013107b60498e1a81ff024c07f41e581261d520dac0930369001e049800683c7024c1fd41e180261a620eec0931b11076e04989fa83a7024c8b641d1812627120a9c09302a5072e04987428393004c45041a980261f020c8c09313e1063e0498da4830b004c22340d78126035a0c0c093044505fe04989e482f3024c5124175812623320b6c093119105ae0498a2c82d3024c5194161812628ba0afc093143d055e0498a1a829b024c51f41498126285a0a3c093144505160498a20827b024c5134135812627a2099c093148104a60498a44824f024c5074123812627b2090c09313b9047604989e68237024c4f94119812627e208bc09313ad044604989ee821b024c4fb4101812628a207dc09313bd03ce0498a4681db024c23440d981262922027c59f009e1cda068d44118c10326018869a818f00c434040a7814e2d62062c0452581017e18b86a0800b00c4002805e8187106420a807a801f003c625830880f700c432e40578022323a026c0310c2d00de05b92ee8067038c02b80c70ff60ccc3cd4031808203bc07b80270062195413940318032009c32886550e1a004c0b180c505f200c415e84c7023a12442534031804e19540b1801900f600c45c18b7f13fa0874072852910d6) (ReplayFast.packedGroup 6 0x13631d800508b644d405a84010ca5012610e81d6808f01e40548044807f01ec5af8b51007e2d5a01dc01f00760052011c19f0ee214b40114045911a01140098bce808b001402980ca807f00fc4974043864a40c4003403f8b62223a017c02f007e0472017c02f002604d201fc0fb06960482017c00500a6026a011c023029647da012c00500a5008e90988672226087402c81510b51001e01f801f00462ad40038025028a004c0b4802f015a00fc10f91c910ce21e400282b704fa05ac1c8942e804b00fc0038025152e0d2461e4025805e00fc6fa802500261b7c00282b704fa11bc0208349072231ba012c045007e00bc0918df5000e2c8c55a80050049001e0568045003e00bc01f821f23ea000455a802f007e087c05686250026527c0b44001a39221948da886d10e218945a48be90efa1e8c05292b5239e1e6c021836f06e201740008007032e1b841b288051b2d011655a8045005e084c05691c90372007c01f91f510ba004c0ed897312e205cc0744045956a00fc02280ad028a1ec40098c40808b00fc55a802f037200140228ab5008e004c0b44047807e00bc10980ad239221c440d8dd2808b37d40308025a8e2009201bc06d00f900ce05b8302806311b40f3402f805e004c55a402f800a00bc00a40279dbe009a016c02d19f603cc03c803116ba00cc9758c62806700b467d80f300f233cc0188b5d0226308407a8d4b198900c60168cfb19e605dc03c800501d64724433886b107a21e443d88d518c600c42839125003600cc055843f083a11f489a864d07e233141008339184100ce018850728b62ad2018c07901e600b467d8cf302ee4724435887b11aa318c433883d01d6027c3be800519ca00cc66d80fd0c76231420e8429229a0e146108d4b198a1bec2c68ab50932124c2718031225a07848054035918e10fa019c079005a33cc0bb91c910d621ec075877d113100b655a808b00f233cc0198ce501e611ec631802d1a96331467980f3016e01e40bb91c910ce444c0cf87ef15b900b607980b700f233cc0bb91c910d6454c433883d0efa13944de8c21021212ec01b803908fe17fc06f80e1005a053c30f812f087d00ce00285050535001e31280e3077a001c01940258026050a00fc29500aa013400a860111261fdc04e82950412003400f805501ae156c13981b1008229f200fc0d5003e00d4189801f006a24e480e401f804a224c02387f7002a015414a8491008a007c84982a5204d007e0248677013a007c2a08ecf05224ed402884cd083644d400d404581aa005448582a511bd00d60128893008e005405984af204e0a948448c771a910096012803512c2005402a8295065a02fa01ac893052a0262012c8930fee027400a8295004a00d406b80c50b8a01140e5883a808b01540698ce706c2010201ac025002a015406d8c35017500963fb8893052a00940e580c8804b224c3fb809d052a035c02280c5270204ec0408025039a32e40c2942303aa03e401a40c9802a015414a80c901aa00545d682a52465036e023889281af0a5444981d30fed007e25780490cee2a9c26f8e33060a014400f81f90ac1034e57785fd019902ce00a85ff019901560028011052a035c44940418022010467d801100820d2465e40418022010467a8349196d01060088041036e01540258005002a484c435915301a602cc61140418692015402082150f0214bc4359153000a005400881b701a617fc58940d3a0a2152415f40418022010202ac01100a9033e15b801104d20afc0d680cf0659014e2fd80148033006402940d180320342066c0191369032e00c8bb2819300640e740c780320762061c019027d02fe00c81fc817b006419440bb8032343a05cc01903c902d600c81e28167006447e40ad803231d2054c0191f31029e00c82c48143006475b409f80321e2204dc01902fd025e00c8c60812700645524089803204a203dc01916b501e600c8cf680eb0064678406f803233aa035c0190201019e00c8c5280cb0064595405f8032312202bc01915b5012e00c8cf88083006465d403b80323aba017c019193617ec64c40178032005c56f401b803203b200ac00301de3dfa001c0f7003240ac017800d00d22c7c86780031f7e24f41ff80ed215a110c1f48075106202e49064003800607bc86540039fde00547bf819920560c4c00690cf05aa05f403c801b1a9a01ac85681b907fa00547bf90a50082063c001401588323fbc2088415214a00ec8158015162224f47e590bb092a027c02f80892189005681590cf002a09447f788270fb2012c430404180321f443c6893d07fe010407640038fae20943e8878d1fde22746668495218a000c09b80cd2159012e18c90968083110c1f490ac8063120426784f880330104037803100960064175404b80f61024020806f00cd0106020809300ae198c02580650d69012e04b800d0095025e049866300de00c415c805706a5024e049803100de2d02049c0410cc501f6070810a80df01bc2e6817b00df015c446406780620d02032c031056d0186009859e80bf0adc104405781864f32027c1391602005201fc04f1666058405b8057007e322c07283311911013e0278ab480af320455a803f191632240da8057187e1894a4f807c80af019c599804f955e1b7c02f805702c22fc405c803f191617fc0da8c890e26)) (q (ReplayFast.packedGroup 6 0x77415b827504fa473c0084001803e00540018217176206e400991f506b2032c0058001002222341a48007001e032c6c781ab04fa32d44568bb7035e1bdc2fd805b0b1a168c34381148017004c002800a8027004c4464015911a004c00280c30029004601580ab004600a4389801903261dcc002801d002229a409e8025043a00bc00b81ab1b1e4c3c54d80d10392020ca36886710d6107441e915308820f642bf83cd003601a4139401b800a00b4082801b01ba080c1f7845e802f0074011802903260044534802b188602ac593932b10ce444c54d8181030e005c3f7822b033a0082017c01d1536007400383431885006600f80188057001400e82bf004900a600e802b18c9008e62f801d803a064a010c0690d2900762708013003a03c4554401d8d8200745518349188d00760148023242621a440188550026007c00c801114d203bc26f85d30dbe09bc11e802115322a7c0c686d1003a0cf40b28aa08043008c10d80110692252c4a785fb00b630e401085630c3e18840194029805e0d240a3402381260d2402f401983261b7c00c802318ca481c59680411551008e00c8029004601ac94780648047296400c8031006a255c4ad8b27073a008c54d40358df600d2018ca5900321bec0c894208053006437d803100d604f4014803587225082018c0310326029c00c8035012e00dc360809306aa0fdc003403787221bec248821d000a0044534919510ce21e41c4871b000e1a1c067832d008651540274035843a006437d8031000a064c01a86c124262194433885b10f200e401b80d10b1a1a1c196803b007a082c15f403d89be039c0408d2480771b040c9801918ba229426f8c5a80730e446fa403780321bec0039451071100d610e80190312006437d819328420fdca284031807a47d40124019832600640098c548033019c6288179043a1b7c4aa8953002200c42fd8007293e016c00c80210c3e1884592856307ee1b04019c68d263100c6628807f189d00ae00981928053087c09e4025803e2f9200cc77300924cec8af80e101be02dc99e8039010e08748ca8867107a21a442a85fb00b60f6c0108441087e1d1430f81df0932207c41382610f1a20a442587a70d1221bc2128077099611e40d0401184a2004200bc4e10d8100460018a6900220d740494011800a00542fd8011000629a41ae8aa88023004c00188eb14d1003e00181a7012a47d2005c0b90029002605e80148007000c009800e8007000c270800e8007005c00880a700122964297886b22a601140018b5f19ce002c56f40038012000c00880a714b214bc4359153008a005c00c8b5719be002c56b4019802e0044053800914b2000c297886b22a6011400c8b5300521074012803e80531be427581e909f62972012ca590a5e01ec95a8b27226a0f8c01883ed16a9006600880a700122964297801710d6454c43487bf008a00640668ad300e613ec25d81eb033606ec2fd8c8c80330044053800914b214bc432885b23561074a3a801710d6454c421804524aa11cc005805711d24ad400c8ad515a22a6c1f6913480334d6476485370eba108c0588130801701cc0e381c300310026004800b01b1002600480030022011400f921310ca21ac421885b22a6002c611802b19de107c66e88c7043a029c93c8cc7196a2b7c37b84fb03d213aa005c0250013000c00880a7009601bc004841d00220224022800b22b2015a005c005015605c2004c011011208748ca886b22a6219442d926d03d2006402b4003805200144e68009011217ec0014009801200a400880a7000a087401980030a5e21ac8a9800b025900ce014804500e600444e68009014e2aac02b8ad12426219c41e85fb0069002e07180d0801300440228009001600ae053804b01b231945d29212801700a40028003001617ec044400b805200140048003002201140398057014e087429792b501a100260048029008a005c039810e801300a40158011008a007c00580ff005e055c06c8d4b029a1bec044816d02ea06e405592f10bf6527ca10886510e24a8c2c6861f0c420e5c40485a5000e2d3c099868d07561f2c3d4880101820024046808f0122028c1ef837a80170b0401580ab014e0874039806d020614bc432886b101221ec56f805711d223b45438d4b15920ee437d85fb293e02bca1086470b1a187c310846f0b4a2d3c569868d0f961fb400582790346018c095837a80530044002801f002e00a4063804b25e221ac8a98399020d00a60088017242621ac8a9810701560014014803a805b03bc7c9401781b200940444011801e004c67a802500e9003e0078ad9001e33cc1b18044801f01140078363008e003c10c8045003e03cc0168c20801f011c3be800f008a03fc56e802f11d223b456992130b4e21ac776848522a6187c310868b0d1e1a4c01b87cb15be004452e8033296202dc06f80710072053c005400f809a0114007836315b1003e026804506c6013402380450b4e00bc92984dd002e011c2fa85f911da23a4017804d014201142d380ff15aa484c5f484850d9621a443586210022003c42a9153006652c405b803703d6037c03880850071013607f8047008a007c0798c2115ba00b6039802d19da33cc3be80f3242652c443292b509761e5c5ae885b18c602ac06e81e901ca336c026841d24da49e467d91b71989) (ReplayFast.packedGroup 1 0x9c0778001001a058a000cbb1000a005400182170196004c8e48865236a47d4004800110be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28470 : (runProg 6 (evenMask 217) (s28470,get4 s28470 0) p28470).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4221 := (m.poolC true [19, 38] [16] 0 0 (by decide))
  have Z4223 := (m.poolC true [19, 38] [32] 0 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [22, 26] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4401 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4417 := (m.poolC true [25, 61] [16] 0 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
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
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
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
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6373 := (m.poolC false [23, 39] [30] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [24, 36] [30] 1 0 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h28 h38 h40 h46 h76 h82 h88 h91 h94 h96 h100 h102 h108 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s28470 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3561,(R Z7145 u40 40),(R u1 Z3 1)⟩,⟨(R u79 Z749 79),Z4770,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1851 100),(R (R Z5341 u91 91) u96 96),(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u38 Z2773 38),(R Z6212 u82 82),(R u38 Z2773 38),(R u38 Z2773 38)⟩⟩,⟨⟨(R u100 Z177 100),Z3799,(R (R (R Z7494 u24 24) u40 40) u88 88),(R u100 Z177 100)⟩,⟨Z1053,(R Z4938 u76 76),Z1053,Z1053⟩,⟨Z2122,(R Z5534 u96 96),Z2122,Z2122⟩,⟨(R u113 Z2956 113),Z6410,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z353,Z4124,(R Z7765 u46 46),Z353⟩,⟨(R u28 Z1292 28),Z5057,(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨Z2345,(R Z5828 u112 112),Z2345,Z2345⟩,⟨(R u127 Z3152 127),Z6596,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z512,(R Z4448 u91 91),Z512,Z512⟩,⟨(R Z1494 u94 94),Z5203,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨Z2594,Z6062,Z2594,Z2594⟩,⟨(R u63 Z3274 63),(R (R Z6832 u40 40) u94 94),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u65 Z29 65)⟩,⟨(R u79 Z786 79),Z4799,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u38 Z1874 38),(R Z5371 u96 96),(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u63 Z2811 63),Z6272,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,(R (R (R Z7527 u24 24) u46 46) u88 88),(R u65 Z232 65)⟩,⟨Z1086,(R Z4961 u76 76),Z1086,Z1086⟩,⟨(R u108 Z2166 108),(R (R Z5600 u91 91) u96 96),(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨Z2991,Z6442,Z2991,Z2991⟩⟩,⟨⟨(R Z404 u88 88),(R Z4212 u96 96),(R Z7821 u40 40),(R Z404 u88 88)⟩,⟨Z1324,Z5087,Z1324,Z1324⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5890,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R Z3203 u46 46),(R Z6642 u40 40),(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u15 Z622 15),Z4502,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1512,Z5230,Z1512,Z1512⟩,⟨Z2645,Z6108,Z2645,Z2645⟩,⟨Z3351,(R Z6897 u46 46),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3677,(R Z7255 u82 82),(R u65 Z63 65)⟩,⟨Z941,(R Z4852 u96 96),Z941,Z941⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z5430,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨Z2860,Z6346,Z2860,Z2860⟩⟩,⟨⟨Z268,Z3994,(R (R (R Z7551 u24 24) u40 40) u88 88),Z268⟩,⟨Z1129,(R (R (R Z4987 u76 76) u91 91) u112 112),Z1129,Z1129⟩,⟨Z2189,(R (R Z5659 u96 96) u112 112),Z2189,Z2189⟩,⟨Z3013,(R Z6528 u94 94),Z3013,Z3013⟩⟩,⟨⟨(R u65 Z449 65),(R Z4298 u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1396 28),(R Z5125 u91 91),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R u113 Z2526 113),Z5978,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3235 63),(R Z6700 u46 46),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4548 u96 96),(R Z695 u46 46),(R Z695 u46 46)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5260 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2684,(R Z6142 u40 40),Z2684,Z2684⟩,⟨Z3451,(R (R Z6958 u24 24) u88 88),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3739,(R (R Z7346 u40 40) u94 94),(R u65 Z128 65)⟩,⟨(R u28 Z985 28),(R Z4918 u76 76),(R u28 Z985 28),(R u28 Z985 28)⟩,⟨(R u100 Z2062 100),(R Z5461 u96 96),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2910 u88 88),(R (R (R Z6376 u24 24) u40 40) u88 88),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4060 u76 76),(R (R Z7716 u40 40) u94 94),(R u15 Z305 15)⟩,⟨Z1257,(R Z5029 u76 76),Z1257,Z1257⟩,⟨(R u108 (R u100 Z2282 100) 108),(R (R Z5734 u96 96) u112 112),(R u108 (R u100 Z2282 100) 108),(R u108 (R u100 Z2282 100) 108)⟩,⟨(R u28 Z3080 28),Z6563,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨Z483,Z4374,Z483,Z483⟩,⟨(R u28 Z1413 28),(R Z5168 u112 112),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨(R u49 Z2542 49),Z6019,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3257 127),(R Z6744 u46 46),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4744 u76 76),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1763 u102 102),Z5313,(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2731 113),(R Z6184 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3506,(R (R Z7049 u46 46) u82 82),Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3589,(R Z7157 u40 40),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),Z4776,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u108 (R u100 Z1855 100) 108),(R Z5351 u91 91),(R u108 (R u100 Z1855 100) 108),(R u108 (R u100 Z1855 100) 108)⟩,⟨Z2790,(R Z6222 u82 82),Z2790,Z2790⟩⟩,⟨⟨(R u100 Z186 100),Z3827,(R (R (R Z7512 u24 24) u88 88) u94 94),(R u100 Z186 100)⟩,⟨Z1064,(R Z4944 u76 76),Z1064,Z1064⟩,⟨Z2131,(R (R Z5538 u96 96) u112 112),Z2131,Z2131⟩,⟨Z2966,Z6416,Z2966,Z2966⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z4142,(R Z7781 u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1297,(R Z5062 u96 96),Z1297,Z1297⟩,⟨Z2384,(R Z5843 u112 112),Z2384,Z2384⟩,⟨(R u127 Z3163 127),Z6607,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4456 u91 91) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1499,Z5207,Z1499,Z1499⟩,⟨(R u49 Z2608 49),Z6068,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R (R Z3316 u96 96) u112 112),(R Z6844 u46 46),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨Z35,Z3642,(R (R (R Z7212 u24 24) u82 82) u88 88),Z35⟩,⟨(R u49 (R u1 Z830 1) 49),Z4810,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1912,Z5395,Z1912,Z1912⟩,⟨(R u63 Z2826 63),(R (R Z6295 u24 24) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R (R (R Z7532 u24 24) u40 40) u88 88),(R u65 Z239 65)⟩,⟨Z1096,(R Z4965 u76 76),Z1096,Z1096⟩,⟨Z2170,(R (R Z5606 u91 91) u96 96),Z2170,Z2170⟩,⟨Z2997,Z6448,Z2997,Z2997⟩⟩,⟨⟨(R u1 Z415 1),(R Z4240 u112 112),(R Z7831 u40 40),(R u1 Z415 1)⟩,⟨(R (R Z1338 u82 82) u92 92),Z5094,(R (R Z1338 u82 82) u92 92),(R (R Z1338 u82 82) u92 92)⟩,⟨(R (R (R Z2476 u40 40) u44 44) u46 46),Z5954,(R (R (R Z2476 u40 40) u44 44) u46 46),(R (R (R Z2476 u40 40) u44 44) u46 46)⟩,⟨Z3214,(R Z6652 u40 40),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z646 79),(R Z4524 u96 96),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1516,(R Z5235 u91 91),Z1516,Z1516⟩,⟨(R Z2668 u36 36),(R (R Z6116 u24 24) u88 88),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3372,(R (R Z6913 u46 46) u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3686,(R (R (R Z7274 u40 40) u46 46) u82 82),(R u65 Z70 65)⟩,⟨(R Z965 u91 91),(R Z4858 u96 96),(R Z965 u91 91),(R Z965 u91 91)⟩,⟨(R Z2001 u40 40),(R Z5440 u91 91),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R (R Z2883 u24 24) u40 40),(R (R Z6362 u24 24) u88 88),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨Z284,(R Z4005 u96 96),(R (R (R Z7561 u24 24) u46 46) u88 88),Z284⟩,⟨(R Z1153 u24 24),(R (R Z4991 u76 76) u96 96),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2212 u44 44),(R Z5683 u112 112),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3017,Z6536,Z3017,Z3017⟩⟩,⟨⟨Z459,Z4310,Z459,Z459⟩,⟨(R u28 Z1400 28),(R Z5134 u112 112),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R u113 Z2530 113),Z5994,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3241 63),Z6710,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z704,(R Z4634 u112 112),Z704,Z704⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5264 u96 96) u112 112),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2688,(R Z6155 u46 46),Z2688,Z2688⟩,⟨Z3460,(R Z6997 u46 46),Z3460,Z3460⟩⟩⟩,⟨⟨⟨Z141,Z3760,(R (R Z7402 u24 24) u88 88),Z141⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),(R Z4922 u76 76),(R (R (R Z1017 u82 82) u88 88) u92 92),(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5503 u112 112),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u49 Z2920 49),(R (R (R Z6386 u24 24) u46 46) u88 88),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z4077 u76 76) u96 96),(R Z7734 u40 40),(R u15 Z318 15)⟩,⟨Z1268,(R (R Z5038 u76 76) u112 112),Z1268,Z1268⟩,⟨(R Z2318 u46 46),(R (R Z5743 u96 96) u112 112),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u108 Z3100 108),Z6571,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨Z492,(R Z4380 u96 96),Z492,Z492⟩,⟨Z1447,(R Z5179 u112 112),Z1447,Z1447⟩,⟨(R u49 Z2547 49),Z6026,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3261 127),(R (R Z6757 u40 40) u82 82),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4750 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1788 u36 36),(R Z5323 u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2739 113),(R Z6195 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3522,(R (R (R Z7088 u24 24) u40 40) u88 88),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3613,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),Z4781,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R u108 (R u100 Z1859 100) 108),Z5360,(R u108 (R u100 Z1859 100) 108),(R u108 (R u100 Z1859 100) 108)⟩,⟨(R Z2800 u102 102),(R Z6228 u82 82),(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u1 Z200 1),Z3832,(R (R (R Z7516 u24 24) u88 88) u94 94),(R u1 Z200 1)⟩,⟨Z1074,(R Z4949 u76 76),Z1074,Z1074⟩,⟨Z2136,(R Z5568 u112 112),Z2136,Z2136⟩,⟨Z2978,(R Z6422 u40 40),Z2978,Z2978⟩⟩,⟨⟨Z383,(R Z4174 u112 112),(R (R Z7799 u40 40) u46 46),Z383⟩,⟨(R u28 Z1301 28),Z5074,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨(R Z2397 u112 112),(R Z5853 u112 112),(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3175,Z6622,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z556 79),(R Z4464 u91 91),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1504,Z5214,Z1504,Z1504⟩,⟨(R u113 Z2622 113),Z6079,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3320,(R (R Z6865 u40 40) u46 46),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R Z7226 u82 82),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4819,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1922 u102 102),Z5410,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u127 Z2841 127),Z6310,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z258,Z3886,(R (R (R Z7542 u24 24) u46 46) u88 88),Z258⟩,⟨(R Z1102 u24 24),(R (R Z4975 u76 76) u112 112),(R Z1102 u24 24),(R Z1102 u24 24)⟩,⟨(R u108 Z2175 108),(R Z5635 u91 91),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨Z3003,(R Z6498 u94 94),Z3003,Z3003⟩⟩,⟨⟨(R u1 Z426 1),Z4258,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u28 Z1344 28),Z5103,(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨(R u49 Z2509 49),(R Z5962 u82 82),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3224,Z6666,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z657 79),(R Z4534 u96 96),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1520,(R (R Z5243 u91 91) u112 112),Z1520,Z1520⟩,⟨(R Z2672 u36 36),Z6131,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3397,(R (R Z6949 u24 24) u88 88),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3704,(R Z7290 u82 82),(R u1 Z92 1)⟩,⟨Z970,(R Z4904 u76 76),Z970,Z970⟩,⟨Z2007,(R Z5450 u112 112),Z2007,Z2007⟩,⟨Z2888,(R (R Z6367 u24 24) u88 88),Z2888,Z2888⟩⟩,⟨⟨Z294,Z4018,(R (R Z7566 u24 24) u88 88),Z294⟩,⟨Z1174,(R (R Z5004 u76 76) u96 96),Z1174,Z1174⟩,⟨(R u108 Z2219 108),(R Z5704 u112 112),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u63 Z3037 63),(R Z6543 u40 40),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z470,(R Z4320 u91 91),Z470,Z470⟩,⟨(R u28 Z1404 28),(R Z5140 u96 96),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u113 Z2534 113),(R Z6002 u40 40),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3249 127),(R (R Z6717 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z712,(R Z4718 u112 112),Z712,Z712⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5288 u112 112),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2692 100),Z6164,(R u100 Z2692 100),(R u100 Z2692 100)⟩,⟨Z3488,(R Z7016 u40 40),Z3488,Z3488⟩⟩⟩,⟨⟨⟨Z153,Z3764,(R (R Z7409 u24 24) u88 88),Z153⟩,⟨(R (R Z1021 u88 88) u92 92),(R (R Z4926 u76 76) u96 96),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2089,(R (R Z5510 u91 91) u96 96),Z2089,Z2089⟩,⟨(R u49 Z2932 49),(R (R Z6391 u24 24) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4092 u76 76),(R Z7744 u46 46),(R u79 Z334 79)⟩,⟨(R Z1283 u91 91),(R (R Z5047 u76 76) u112 112),(R Z1283 u91 91),(R Z1283 u91 91)⟩,⟨Z2328,(R (R Z5747 u96 96) u112 112),Z2328,Z2328⟩,⟨(R u108 Z3111 108),(R Z6576 u40 40),(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨Z504,Z4417,Z504,Z504⟩,⟨Z1456,(R Z5189 u112 112),Z1456,Z1456⟩,⟨(R u49 Z2551 49),(R Z6036 u82 82),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3266 63),(R (R Z6793 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z741 15),Z4756,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u100 Z1798 100),(R Z5329 u96 96),(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2750,(R Z6202 u82 82),Z2750,Z2750⟩,⟨Z3528,(R (R Z7094 u24 24) u88 88),Z3528,Z3528⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3618,(R (R Z7198 u46 46) u82 82),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),Z4785,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u108 (R u100 Z1864 100) 108),(R Z5366 u96 96),(R u108 (R u100 Z1864 100) 108),(R u108 (R u100 Z1864 100) 108)⟩,⟨(R Z2804 u102 102),(R (R Z6240 u24 24) u88 88),(R Z2804 u102 102),(R Z2804 u102 102)⟩⟩,⟨⟨(R u65 Z221 65),Z3860,(R (R (R Z7521 u24 24) u88 88) u94 94),(R u65 Z221 65)⟩,⟨Z1082,(R (R Z4953 u76 76) u91 91),Z1082,Z1082⟩,⟨Z2156,(R Z5581 u112 112),Z2156,Z2156⟩,⟨Z2984,(R Z6434 u46 46),Z2984,Z2984⟩⟩,⟨⟨(R Z400 u88 88),(R Z4204 u91 91),Z7806,(R Z400 u88 88)⟩,⟨Z1305,Z5080,Z1305,Z1305⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5864 u112 112),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3199,(R Z6632 u40 40),Z3199,Z3199⟩⟩,⟨⟨(R u28 Z579 28),(R Z4472 u96 96),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1508,Z5223,Z1508,Z1508⟩,⟨(R u113 Z2633 113),Z6096,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3327,(R Z6880 u46 46),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3670,(R (R Z7247 u82 82) u94 94),(R u1 Z43 1)⟩,⟨Z888,(R Z4835 u91 91),Z888,Z888⟩,⟨(R u38 Z1934 38),Z5415,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u127 Z2850 127),(R Z6323 u40 40),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u38 Z263 38),(R Z3976 u76 76),(R (R (R Z7546 u24 24) u40 40) u88 88),(R u38 Z263 38)⟩,⟨(R (R Z1125 u82 82) u88 88),(R (R Z4979 u76 76) u91 91),(R (R Z1125 u82 82) u88 88),(R (R Z1125 u82 82) u88 88)⟩,⟨Z2179,(R Z5650 u91 91),Z2179,Z2179⟩,⟨Z3008,(R (R Z6520 u46 46) u94 94),Z3008,Z3008⟩⟩,⟨⟨(R u65 Z440 65),(R Z4270 u96 96),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1355,Z5112,Z1355,Z1355⟩,⟨(R u49 Z2517 49),Z5970,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R Z3228 u94 94),Z6672,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z671,(R Z4542 u96 96),Z671,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5247 u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2680,Z6136,Z2680,Z2680⟩,⟨Z3417,(R (R Z6953 u24 24) u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R (R (R Z7313 u24 24) u40 40) u88 88),(R u65 Z117 65)⟩,⟨(R u28 Z978 28),(R (R Z4908 u76 76) u91 91),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2025,(R Z5457 u96 96),Z2025,Z2025⟩,⟨Z2906,(R (R Z6372 u24 24) u88 88),Z2906,Z2906⟩⟩,⟨⟨(R Z298 u102 102),Z4042,(R (R Z7693 u46 46) u94 94),(R Z298 u102 102)⟩,⟨(R Z1180 u88 88),(R (R (R Z5008 u76 76) u96 96) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2235,(R Z5729 u96 96),Z2235,Z2235⟩,⟨(R u127 Z3056 127),(R Z6555 u46 46),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z478,(R Z4326 u96 96),Z478,Z478⟩,⟨(R u28 Z1408 28),(R (R Z5144 u96 96) u112 112),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u113 Z2538 113),Z6008,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3253 127),(R Z6731 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z720 u94 94),(R Z4734 u76 76),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1712,(R Z5308 u112 112),Z1712,Z1712⟩,⟨(R u49 Z2706 49),(R (R (R Z6178 u24 24) u82 82) u88 88),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3496,(R (R (R Z7039 u24 24) u82 82) u88 88),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3773,Z7466,(R Z166 u36 36)⟩,⟨Z1046,(R Z4934 u76 76),Z1046,Z1046⟩,⟨Z2107,(R Z5521 u96 96),Z2107,Z2107⟩,⟨(R u113 Z2947 113),(R (R Z6398 u24 24) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4112 u76 76),(R Z7752 u40 40),(R u79 Z343 79)⟩,⟨Z1288,(R (R Z5053 u76 76) u112 112),Z1288,Z1288⟩,⟨Z2338,(R Z5751 u96 96),Z2338,Z2338⟩,⟨(R u63 Z3127 63),(R Z6586 u46 46),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z508 u76 76),(R (R Z4426 u91 91) u96 96),(R Z508 u76 76),(R Z508 u76 76)⟩,⟨Z1471,(R Z5195 u91 91),Z1471,Z1471⟩,⟨(R u113 Z2572 113),(R (R Z6047 u24 24) u88 88),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3270 63),(R (R Z6800 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z745 79),Z4765,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1817,Z5335,Z1817,Z1817⟩,⟨(R u38 Z2765 38),(R (R Z6207 u40 40) u82 82),(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3542,(R (R Z7121 u40 40) u94 94),Z3542,Z3542⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3575,(R Z7148 u46 46),(R u1 Z5 1)⟩,⟨(R u79 Z750 79),(R Z4771 u91 91),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u108 (R u100 Z1852 100) 108),(R (R Z5348 u91 91) u112 112),(R u108 (R u100 Z1852 100) 108),(R u108 (R u100 Z1852 100) 108)⟩,⟨Z2781,(R (R Z6218 u46 46) u82 82),Z2781,Z2781⟩⟩,⟨⟨Z179,Z3800,(R (R (R Z7497 u24 24) u46 46) u88 88),Z179⟩,⟨Z1057,(R (R Z4939 u76 76) u91 91),Z1057,Z1057⟩,⟨Z2125,(R Z5535 u96 96),Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6411,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z354,Z4126,Z7766,Z354⟩,⟨Z1293,Z5058,Z1293,Z1293⟩,⟨Z2347,(R Z5832 u112 112),Z2347,Z2347⟩,⟨(R u127 Z3153 127),Z6598,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4450 u91 91),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R Z1495 u94 94),(R Z5204 u112 112),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u49 Z2597 49),Z6064,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3291 127),(R (R Z6835 u46 46) u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3637,(R (R (R (R Z7208 u24 24) u40 40) u82 82) u88 88),(R u65 Z30 65)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),(R Z4800 u91 91),(R (R (R Z810 u76 76) u96 96) u112 112),(R (R (R Z810 u76 76) u96 96) u112 112)⟩,⟨Z1886,(R Z5372 u96 96),Z1886,Z1886⟩,⟨(R u63 Z2814 63),Z6288,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R (R Z7528 u24 24) u88 88),(R u65 Z233 65)⟩,⟨Z1093,(R (R Z4962 u76 76) u112 112),Z1093,Z1093⟩,⟨Z2167,(R (R Z5601 u91 91) u96 96),Z2167,Z2167⟩,⟨Z2992,Z6443,Z2992,Z2992⟩⟩,⟨⟨(R Z405 u88 88),Z4221,(R (R Z7827 u40 40) u46 46),(R Z405 u88 88)⟩,⟨(R (R (R Z1335 u82 82) u92 92) u94 94),Z5088,(R (R (R Z1335 u82 82) u92 92) u94 94),(R (R (R Z1335 u82 82) u92 92) u94 94)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5915,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3208,(R Z6643 u40 40),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z630 15),Z4506,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1513,(R Z5231 u112 112),Z1513,Z1513⟩,⟨Z2647,Z6110,Z2647,Z2647⟩,⟨Z3352,(R (R (R Z6903 u24 24) u82 82) u88 88),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3680,(R (R Z7265 u40 40) u82 82),(R u65 Z65 65)⟩,⟨Z949,(R (R Z4855 u96 96) u112 112),Z949,Z949⟩,⟨Z1977,(R (R Z5432 u91 91) u96 96),Z1977,Z1977⟩,⟨(R Z2880 u40 40),(R (R Z6350 u24 24) u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨Z275,(R Z3998 u91 91),(R (R (R Z7553 u24 24) u46 46) u88 88),Z275⟩,⟨Z1141,(R (R Z4988 u76 76) u91 91),Z1141,Z1141⟩,⟨Z2203,(R Z5660 u96 96),Z2203,Z2203⟩,⟨Z3014,(R Z6532 u94 94),Z3014,Z3014⟩⟩,⟨⟨(R u65 Z450 65),Z4302,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u28 Z1397 28),(R Z5126 u91 91),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R u113 Z2527 113),(R Z5986 u94 94),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3237 63),Z6702,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4550 u96 96),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨(R u28 Z1619 28),(R Z5261 u96 96),(R u28 Z1619 28),(R u28 Z1619 28)⟩,⟨(R u100 Z2685 100),(R Z6143 u40 40),(R u100 Z2685 100),(R u100 Z2685 100)⟩,⟨Z3452,(R Z6984 u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R (R Z7349 u46 46) u94 94),(R u65 Z129 65)⟩,⟨Z986,(R Z4919 u76 76),Z986,Z986⟩,⟨(R u100 Z2063 100),(R Z5462 u96 96),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R Z2911 u88 88),(R (R Z6378 u24 24) u88 88),(R Z2911 u88 88),(R Z2911 u88 88)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4062 u76 76),(R (R Z7717 u40 40) u94 94),(R u15 Z308 15)⟩,⟨Z1259,(R (R Z5032 u76 76) u112 112),Z1259,Z1259⟩,⟨(R (R u108 (R Z2291 u76 76) 108) u112 112),(R Z5735 u96 96),(R (R u108 (R Z2291 u76 76) 108) u112 112),(R (R u108 (R Z2291 u76 76) 108) u112 112)⟩,⟨(R u28 Z3086 28),Z6566,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z484,(R Z4377 u96 96),Z484,Z484⟩,⟨(R u28 Z1414 28),(R Z5174 u112 112),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u49 Z2543 49),Z6022,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3258 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z4747 u76 76) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1765,Z5315,Z1765,Z1765⟩,⟨(R u113 Z2732 113),(R (R Z6190 u82 82) u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3517,(R Z7075 u40 40),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3591,Z7161,(R u1 Z18 1)⟩,⟨Z758,Z4778,Z758,Z758⟩,⟨(R u100 Z1856 100),(R Z5352 u96 96),(R u100 Z1856 100),(R u100 Z1856 100)⟩,⟨Z2792,(R Z6223 u82 82),Z2792,Z2792⟩⟩,⟨⟨(R Z188 u76 76),Z3829,(R (R (R Z7513 u24 24) u88 88) u94 94),(R Z188 u76 76)⟩,⟨Z1070,(R Z4946 u76 76),Z1070,Z1070⟩,⟨Z2133,(R Z5539 u96 96),Z2133,Z2133⟩,⟨Z2968,Z6418,Z2968,Z2968⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4146 u96 96),(R Z7783 u46 46),(R (R Z378 u24 24) u40 40)⟩,⟨Z1298,(R Z5069 u112 112),Z1298,Z1298⟩,⟨Z2393,(R Z5847 u112 112),Z2393,Z2393⟩,⟨(R u127 Z3164 127),Z6608,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4458 u91 91),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1501,Z5208,Z1501,Z1501⟩,⟨(R u49 Z2609 49),Z6070,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3317,Z6846,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3644,(R (R (R Z7213 u24 24) u82 82) u88 88),(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4813 u91 91),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1918 u102 102),Z5400,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u127 Z2834 127),(R (R Z6296 u24 24) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z247,Z3880,(R (R (R Z7535 u24 24) u46 46) u88 88),Z247⟩,⟨(R Z1098 u24 24),(R (R Z4966 u76 76) u91 91),(R Z1098 u24 24),(R Z1098 u24 24)⟩,⟨Z2172,(R (R Z5607 u91 91) u96 96),Z2172,Z2172⟩,⟨Z2998,(R Z6494 u94 94),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z420 1),Z4242,(R Z7837 u46 46),(R u1 Z420 1)⟩,⟨(R (R Z1339 u82 82) u94 94),Z5099,(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R (R Z2477 u44 44) u46 46),Z5955,(R (R Z2477 u44 44) u46 46),(R (R Z2477 u44 44) u46 46)⟩,⟨Z3215,(R Z6660 u46 46),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z647 79),(R Z4526 u96 96),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1517,(R (R Z5236 u91 91) u96 96),Z1517,Z1517⟩,⟨Z2669,Z6118,Z2669,Z2669⟩,⟨Z3392,(R (R Z6932 u24 24) u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z88,Z3697,(R (R Z7277 u40 40) u82 82),Z88⟩,⟨Z966,(R Z4879 u112 112),Z966,Z966⟩,⟨(R Z2002 u40 40),(R Z5441 u91 91),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R (R Z2884 u24 24) u40 40),(R (R Z6363 u24 24) u88 88),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨Z285,(R Z4006 u96 96),(R (R (R Z7562 u24 24) u46 46) u88 88),Z285⟩,⟨(R Z1154 u24 24),(R (R Z4998 u76 76) u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2214 u44 44),Z5686,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u63 Z3024 63),Z6538,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z460,(R Z4317 u91 91),Z460,Z460⟩,⟨(R u28 Z1401 28),Z5135,(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨(R u113 Z2531 113),Z5996,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3244 63),Z6712,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z706,(R Z4635 u112 112),Z706,Z706⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5265 u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2689 100),Z6158,(R u100 Z2689 100),(R u100 Z2689 100)⟩,⟨Z3464,(R Z7009 u40 40),Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z146,Z3761,(R (R (R Z7404 u24 24) u40 40) u88 88),Z146⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),(R Z4923 u76 76),(R (R (R Z1018 u82 82) u88 88) u92 92),(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨Z2083,(R Z5504 u112 112),Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R (R (R Z6387 u24 24) u46 46) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4078 u76 76) u96 96),(R Z7737 u46 46),(R u15 Z320 15)⟩,⟨Z1271,(R Z5039 u76 76),Z1271,Z1271⟩,⟨(R Z2319 u46 46),(R Z5744 u96 96),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u108 Z3105 108),Z6572,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨Z495,Z4401,Z495,Z495⟩,⟨Z1452,(R Z5183 u112 112),Z1452,Z1452⟩,⟨(R u49 Z2548 49),Z6028,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3263 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4751,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1789 u36 36),Z5326,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6196 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,(R (R Z7089 u24 24) u88 88),Z3524,Z3524⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3614,(R (R Z7177 u82 82) u94 94),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),Z4782,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u108 (R u100 Z1861 100) 108),Z5361,(R u108 (R u100 Z1861 100) 108),(R u108 (R u100 Z1861 100) 108)⟩,⟨Z2801,(R Z6230 u82 82),Z2801,Z2801⟩⟩,⟨⟨(R u1 Z201 1),Z3847,(R (R (R (R Z7518 u24 24) u46 46) u88 88) u94 94),(R u1 Z201 1)⟩,⟨Z1075,(R Z4950 u76 76),Z1075,Z1075⟩,⟨Z2144,Z5569,Z2144,Z2144⟩,⟨Z2979,(R Z6423 u40 40),Z2979,Z2979⟩⟩,⟨⟨Z390,Z4178,(R Z7801 u40 40),Z390⟩,⟨(R u28 Z1302 28),(R Z5075 u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z5857 u112 112),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3177,Z6623,Z3177,Z3177⟩⟩,⟨⟨(R (R Z562 u76 76) u91 91),(R Z4466 u91 91),(R (R Z562 u76 76) u91 91),(R (R Z562 u76 76) u91 91)⟩,⟨Z1505,Z5220,Z1505,Z1505⟩,⟨(R u113 Z2623 113),(R Z6086 u46 46),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3323,(R Z6867 u40 40),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R (R (R Z7241 u40 40) u82 82) u94 94),(R u1 Z40 1)⟩,⟨Z885,Z4825,Z885,Z885⟩,⟨Z1923,(R Z5412 u112 112),Z1923,Z1923⟩,⟨(R u127 Z2846 127),Z6314,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u38 Z260 38),Z3911,(R (R Z7543 u24 24) u88 88),(R u38 Z260 38)⟩,⟨Z1112,(R Z4976 u76 76),Z1112,Z1112⟩,⟨(R u108 Z2176 108),(R Z5636 u91 91),(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨Z3004,(R Z6500 u94 94),Z3004,Z3004⟩⟩,⟨⟨Z429,(R Z4262 u91 91),Z429,Z429⟩,⟨(R u28 Z1349 28),(R Z5104 u96 96),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨(R u49 Z2511 49),(R Z5963 u82 82),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R Z3225 u94 94),Z6667,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4536 u96 96),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1525,(R Z5244 u91 91),Z1525,Z1525⟩,⟨(R Z2673 u36 36),Z6132,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3399,(R (R Z6950 u24 24) u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,(R (R Z7293 u24 24) u88 88),(R u1 Z104 1)⟩,⟨(R u28 Z972 28),(R Z4905 u76 76),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2015,Z5451,Z2015,Z2015⟩,⟨Z2896,(R (R Z6368 u24 24) u88 88),Z2896,Z2896⟩⟩,⟨⟨(R Z295 u102 102),Z4030,(R (R Z7581 u40 40) u94 94),(R Z295 u102 102)⟩,⟨(R Z1176 u88 88),(R (R Z5005 u76 76) u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u108 Z2223 108),Z5705,(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u127 Z3045 127),Z6547,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z471,Z4321,Z471,Z471⟩,⟨(R u28 Z1405 28),(R Z5141 u96 96),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨(R u113 Z2535 113),(R Z6003 u40 40),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3250 127),Z6721,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z715,(R Z4720 u112 112),Z715,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5290,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2693 100),Z6168,(R u100 Z2693 100),(R u100 Z2693 100)⟩,⟨Z3489,(R (R Z7018 u40 40) u46 46),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z158,Z3765,(R (R Z7410 u24 24) u88 88),Z158⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),(R Z4929 u76 76),(R (R (R Z1022 u82 82) u88 88) u92 92),(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2090,(R (R Z5517 u91 91) u112 112),Z2090,Z2090⟩,⟨(R u113 Z2940 113),(R (R Z6392 u24 24) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4106 u76 76) u112 112),(R Z7748 u40 40),(R u79 Z335 79)⟩,⟨(R Z1285 u91 91),(R Z5048 u76 76),(R Z1285 u91 91),(R Z1285 u91 91)⟩,⟨Z2329,(R (R Z5748 u96 96) u112 112),Z2329,Z2329⟩,⟨(R u108 Z3114 108),Z6578,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨Z505,Z4419,Z505,Z505⟩,⟨Z1464,Z5191,Z1464,Z1464⟩,⟨(R u113 Z2568 113),Z6040,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3267 63),(R (R (R Z6795 u24 24) u88 88) u94 94),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4757 u96 96),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u100 Z1799 100),Z5332,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2753,(R Z6203 u82 82),Z2753,Z2753⟩,⟨Z3531,(R Z7096 u94 94),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3619,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u65 Z26 65)⟩,⟨(R u15 Z766 15),(R Z4788 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1867 100),(R Z5368 u96 96),(R u100 Z1867 100),(R u100 Z1867 100)⟩,⟨(R Z2805 u102 102),Z6244,(R Z2805 u102 102),(R Z2805 u102 102)⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R (R Z7523 u24 24) u88 88),(R u65 Z225 65)⟩,⟨Z1083,(R (R Z4955 u76 76) u96 96),Z1083,Z1083⟩,⟨(R Z2160 u44 44),(R Z5583 u112 112),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨Z2987,(R Z6435 u46 46),Z2987,Z2987⟩⟩,⟨⟨Z401,Z4206,(R Z7813 u46 46),Z401⟩,⟨Z1306,(R Z5084 u112 112),Z1306,Z1306⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5866,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R Z3200 u46 46),(R (R Z6638 u40 40) u46 46),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R Z587 u44 44),Z4482,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1509,(R Z5224 u96 96),Z1509,Z1509⟩,⟨(R u113 Z2634 113),Z6098,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3328,(R Z6884 u82 82),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3671,(R (R Z7250 u40 40) u82 82),(R u1 Z44 1)⟩,⟨Z889,(R Z4836 u91 91),Z889,Z889⟩,⟨(R u38 Z1943 38),Z5417,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R u127 Z2852 127),Z6342,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z264,Z3978,(R (R (R (R Z7548 u24 24) u40 40) u46 46) u88 88),Z264⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R (R Z4980 u76 76) u91 91) u96 96),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,⟨Z2180,(R Z5651 u91 91),Z2180,Z2180⟩,⟨Z3009,(R Z6522 u94 94),Z3009,Z3009⟩⟩,⟨⟨(R u65 Z441 65),(R Z4272 u96 96),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1356,Z5114,Z1356,Z1356⟩,⟨(R u49 Z2518 49),(R (R Z5974 u24 24) u88 88),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R Z3229 u94 94),(R Z6691 u46 46),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z688,(R Z4544 u96 96),Z688,Z688⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5254 u112 112),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u100 Z2681 100),Z6138,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3418,(R (R (R Z6955 u24 24) u46 46) u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3733,(R (R (R Z7316 u24 24) u46 46) u88 88),(R u65 Z118 65)⟩,⟨(R u28 Z979 28),(R Z4909 u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨Z2027,(R Z5458 u96 96),Z2027,Z2027⟩,⟨(R Z2907 u88 88),(R (R (R Z6373 u24 24) u40 40) u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R Z299 u102 102),Z4046,(R (R Z7698 u40 40) u94 94),(R Z299 u102 102)⟩,⟨Z1181,(R (R Z5009 u76 76) u96 96),Z1181,Z1181⟩,⟨Z2241,(R Z5730 u96 96),Z2241,Z2241⟩,⟨(R u127 Z3061 127),Z6558,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z480,(R Z4327 u96 96),Z480,Z480⟩,⟨(R u28 Z1410 28),(R Z5145 u96 96),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u113 Z2539 113),(R Z6014 u46 46),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3254 127),(R (R Z6734 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z721 u94 94),(R Z4737 u76 76),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u38 Z1729 38),(R Z5309 u112 112),(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u49 Z2707 49),(R (R (R Z6179 u24 24) u82 82) u88 88),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3498,(R Z7040 u82 82),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z3774,(R Z7468 u40 40),(R Z167 u36 36)⟩,⟨Z1048,(R Z4935 u76 76),Z1048,Z1048⟩,⟨Z2109,Z5525,Z2109,Z2109⟩,⟨(R u113 Z2952 113),(R (R Z6399 u24 24) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4114 u76 76),(R Z7755 u46 46),(R u79 Z344 79)⟩,⟨(R u28 Z1289 28),(R Z5054 u76 76),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2342,(R Z5752 u96 96),Z2342,Z2342⟩,⟨(R u63 Z3128 63),(R Z6587 u46 46),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z509 u76 76),(R (R Z4428 u91 91) u96 96),(R Z509 u76 76),(R Z509 u76 76)⟩,⟨Z1473,Z5196,Z1473,Z1473⟩,⟨(R u113 Z2573 113),Z6050,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z6802 u24 24) u46 46) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4767,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1845 100),(R Z5336 u112 112),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u38 Z2767 38),(R (R Z6208 u40 40) u82 82),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3543,(R Z7127 u94 94),Z3543,Z3543⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3581,(R (R Z7154 u40 40) u46 46),(R u1 Z9 1)⟩,⟨(R u79 Z751 79),Z4772,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u108 (R u100 Z1853 100) 108),(R Z5349 u91 91),(R u108 (R u100 Z1853 100) 108),(R u108 (R u100 Z1853 100) 108)⟩,⟨Z2783,(R (R Z6219 u46 46) u82 82),Z2783,Z2783⟩⟩,⟨⟨(R u100 Z180 100),Z3823,(R (R Z7498 u24 24) u88 88),(R u100 Z180 100)⟩,⟨Z1058,(R Z4940 u76 76),Z1058,Z1058⟩,⟨Z2128,(R Z5536 u96 96),Z2128,Z2128⟩,⟨Z2961,Z6412,Z2961,Z2961⟩⟩,⟨⟨(R Z375 u40 40),(R Z4138 u91 91),(R Z7776 u40 40),(R Z375 u40 40)⟩,⟨Z1294,Z5059,Z1294,Z1294⟩,⟨Z2380,(R Z5833 u112 112),Z2380,Z2380⟩,⟨(R u127 Z3154 127),Z6600,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4452 u91 91),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1496 u94 94),Z5205,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u49 Z2598 49),Z6066,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3292 127),(R Z6836 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R (R (R Z7209 u24 24) u82 82) u88 88),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4801,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1897,Z5390,Z1897,Z1897⟩,⟨(R u63 Z2815 63),Z6292,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,(R (R Z7529 u24 24) u88 88),(R u65 Z237 65)⟩,⟨Z1094,(R Z4963 u76 76),Z1094,Z1094⟩,⟨Z2168,(R (R (R Z5604 u91 91) u96 96) u112 112),Z2168,Z2168⟩,⟨Z2994,Z6444,Z2994,Z2994⟩⟩,⟨⟨Z406,Z4223,(R (R Z7828 u40 40) u46 46),Z406⟩,⟨(R (R (R Z1336 u82 82) u92 92) u94 94),Z5090,(R (R (R Z1336 u82 82) u92 92) u94 94),(R (R (R Z1336 u82 82) u92 92) u94 94)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5918,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3209,(R Z6646 u40 40),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z634 15),Z4510,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1514,Z5232,Z1514,Z1514⟩,⟨Z2660,(R (R Z6114 u24 24) u88 88),Z2660,Z2660⟩,⟨Z3357,(R Z6907 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3682,(R (R Z7268 u46 46) u82 82),(R u65 Z66 65)⟩,⟨Z950,(R Z4856 u96 96),Z950,Z950⟩,⟨Z1989,(R Z5436 u91 91),Z1989,Z1989⟩,⟨(R Z2881 u24 24),(R (R (R Z6358 u24 24) u88 88) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z276,(R Z4000 u91 91),(R (R Z7555 u24 24) u88 88),Z276⟩,⟨Z1142,(R (R Z4989 u76 76) u91 91),Z1142,Z1142⟩,⟨(R Z2210 u44 44),(R Z5661 u96 96),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3015,Z6534,Z3015,Z3015⟩⟩,⟨⟨(R u65 Z452 65),Z4306,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u28 Z1398 28),(R Z5127 u96 96),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u113 Z2528 113),Z5990,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3238 63),Z6703,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4552 u96 96),(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1630 u24 24),(R Z5262 u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2686,(R Z6144 u40 40),Z2686,Z2686⟩,⟨Z3456,(R (R Z6988 u46 46) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3758,(R Z7350 u94 94),(R u65 Z130 65)⟩,⟨(R u28 Z990 28),(R Z4920 u76 76),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2066,(R Z5463 u96 96),Z2066,Z2066⟩,⟨Z2912,(R (R Z6379 u24 24) u88 88),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4072 u76 76) u91 91),(R (R Z7727 u46 46) u94 94),(R u15 Z309 15)⟩,⟨Z1260,(R Z5034 u76 76),Z1260,Z1260⟩,⟨Z2295,(R Z5736 u96 96),Z2295,Z2295⟩,⟨(R Z3092 u44 44),Z6568,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z485,(R Z4378 u96 96),Z485,Z485⟩,⟨(R u28 Z1418 28),Z5175,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u49 Z2544 49),Z6023,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3259 127),(R (R Z6753 u82 82) u94 94),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z730 15),(R Z4748 u76 76),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1786 u36 36),(R Z5316 u96 96),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2733 113),(R (R Z6192 u82 82) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3519,(R (R (R Z7084 u24 24) u88 88) u94 94),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3595,(R Z7167 u46 46),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),Z4779,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u100 Z1857 100),Z5355,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨Z2794,(R Z6226 u82 82),Z2794,Z2794⟩⟩,⟨⟨(R u1 Z195 1),Z3830,(R (R (R Z7514 u24 24) u88 88) u94 94),(R u1 Z195 1)⟩,⟨Z1071,(R Z4947 u76 76),Z1071,Z1071⟩,⟨Z2134,(R Z5540 u96 96),Z2134,Z2134⟩,⟨Z2971,Z6419,Z2971,Z2971⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4148 u96 96),(R Z7793 u46 46),(R (R Z379 u24 24) u40 40)⟩,⟨(R u28 Z1299 28),Z5071,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R (R Z2395 u102 102) u112 112),(R Z5849 u112 112),(R (R Z2395 u102 102) u112 112),(R (R Z2395 u102 102) u112 112)⟩,⟨(R u127 Z3165 127),(R Z6615 u46 46),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4460 u91 91),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1502,(R Z5209 u91 91),Z1502,Z1502⟩,⟨(R u49 Z2610 49),(R Z6076 u40 40),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3318,Z6861,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3647,(R (R (R Z7214 u24 24) u82 82) u88 88),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4814,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1919 u102 102),Z5402,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u127 Z2837 127),Z6298,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z249,Z3881,(R (R Z7537 u24 24) u88 88),Z249⟩,⟨(R Z1099 u24 24),(R Z4967 u76 76),(R Z1099 u24 24),(R Z1099 u24 24)⟩,⟨(R u108 Z2173 108),(R Z5630 u91 91),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨Z3001,(R Z6495 u94 94),Z3001,Z3001⟩⟩,⟨⟨(R u1 Z421 1),Z4248,(R Z7838 u46 46),(R u1 Z421 1)⟩,⟨(R (R (R Z1340 u82 82) u92 92) u94 94),Z5101,(R (R (R Z1340 u82 82) u92 92) u94 94),(R (R (R Z1340 u82 82) u92 92) u94 94)⟩,⟨(R (R Z2478 u40 40) u46 46),Z5956,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3217,Z6662,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z648 79),(R Z4528 u96 96),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1518,(R Z5239 u91 91),Z1518,Z1518⟩,⟨(R Z2670 u36 36),(R Z6128 u94 94),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3393,(R Z6942 u46 46),Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3699,(R (R Z7279 u46 46) u82 82),(R u1 Z90 1)⟩,⟨(R Z967 u91 91),(R Z4890 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨Z2004,(R Z5442 u91 91),Z2004,Z2004⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6364 u24 24) u88 88),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨Z287,(R Z4007 u96 96),(R (R (R Z7563 u24 24) u46 46) u88 88),Z287⟩,⟨Z1167,(R Z4999 u76 76),Z1167,Z1167⟩,⟨(R u108 Z2217 108),(R Z5702 u112 112),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨(R u63 Z3025 63),Z6539,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z463,(R Z4318 u91 91),Z463,Z463⟩,⟨(R u28 Z1402 28),Z5136,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R u113 Z2532 113),Z5998,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3247 63),Z6713,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z708,(R Z4710 u112 112),Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5266 u96 96),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2690 100),Z6162,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3465,(R Z7012 u46 46),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z147,Z3762,(R (R (R Z7407 u24 24) u46 46) u88 88),Z147⟩,⟨(R (R Z1019 u82 82) u88 88),(R (R Z4924 u76 76) u91 91),(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2084,Z5506,Z2084,Z2084⟩,⟨(R u49 Z2927 49),(R (R (R Z6388 u24 24) u46 46) u88 88),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4079 u76 76) u96 96),Z7740,(R u79 Z328 79)⟩,⟨Z1280,(R Z5040 u76 76),Z1280,Z1280⟩,⟨Z2326,(R Z5745 u96 96),Z2326,Z2326⟩,⟨Z3108,(R Z6574 u40 40),Z3108,Z3108⟩⟩,⟨⟨Z502,(R Z4406 u112 112),Z502,Z502⟩,⟨Z1454,(R Z5187 u112 112),Z1454,Z1454⟩,⟨(R u49 Z2549 49),Z6030,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3264,(R Z6768 u94 94),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z738 15),Z4754,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨(R u100 Z1796 100),(R Z5327 u91 91),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2744 113),(R Z6198 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3525,(R (R (R Z7091 u24 24) u46 46) u88 88),Z3525,Z3525⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3615,(R (R (R Z7188 u24 24) u82 82) u88 88),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),Z4783,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u108 (R u100 Z1862 100) 108),Z5362,(R u108 (R u100 Z1862 100) 108),(R u108 (R u100 Z1862 100) 108)⟩,⟨(R Z2802 u102 102),(R Z6232 u82 82),(R Z2802 u102 102),(R Z2802 u102 102)⟩⟩,⟨⟨(R u1 Z212 1),Z3848,(R (R (R Z7519 u24 24) u88 88) u94 94),(R u1 Z212 1)⟩,⟨Z1076,(R Z4951 u76 76),Z1076,Z1076⟩,⟨Z2145,Z5571,Z2145,Z2145⟩,⟨Z2981,Z6426,Z2981,Z2981⟩⟩,⟨⟨Z392,Z4186,(R Z7802 u40 40),Z392⟩,⟨(R u28 Z1303 28),Z5076,(R u28 Z1303 28),(R u28 Z1303 28)⟩,⟨(R (R Z2400 u102 102) u112 112),(R Z5859 u112 112),(R (R Z2400 u102 102) u112 112),(R (R Z2400 u102 102) u112 112)⟩,⟨Z3195,Z6626,Z3195,Z3195⟩⟩,⟨⟨Z567,(R Z4468 u91 91),Z567,Z567⟩,⟨Z1506,Z5221,Z1506,Z1506⟩,⟨(R u113 Z2624 113),Z6090,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3324,(R Z6868 u40 40),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3663,(R (R (R Z7244 u46 46) u82 82) u94 94),(R u1 Z41 1)⟩,⟨Z886,(R (R Z4827 u91 91) u96 96),Z886,Z886⟩,⟨(R u38 Z1930 38),(R Z5413 u112 112),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u127 Z2847 127),Z6318,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z261,(R Z3930 u96 96),(R (R Z7544 u24 24) u88 88),Z261⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R Z4977 u76 76),(R (R (R Z1123 u82 82) u88 88) u94 94),(R (R (R Z1123 u82 82) u88 88) u94 94)⟩,⟨(R u108 Z2177 108),(R (R Z5648 u91 91) u112 112),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z3006,(R Z6503 u94 94),Z3006,Z3006⟩⟩,⟨⟨(R u65 Z434 65),(R Z4264 u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1350 28),Z5108,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨(R u49 Z2515 49),(R Z5964 u82 82),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R Z3226 u94 94),Z6668,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4538 u96 96) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1553,(R Z5245 u91 91),Z1553,Z1553⟩,⟨Z2678,Z6134,Z2678,Z2678⟩,⟨Z3401,(R (R Z6951 u24 24) u88 88),Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3719,(R (R Z7307 u24 24) u88 88),(R u65 Z115 65)⟩,⟨Z973,(R Z4906 u76 76),Z973,Z973⟩,⟨Z2016,Z5453,Z2016,Z2016⟩,⟨Z2897,(R (R Z6370 u24 24) u88 88),Z2897,Z2897⟩⟩,⟨⟨(R Z296 u102 102),(R Z4034 u112 112),(R Z7587 u94 94),(R Z296 u102 102)⟩,⟨(R Z1177 u88 88),(R (R Z5006 u76 76) u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u108 Z2224 108),Z5706,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u127 Z3049 127),Z6548,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z472,Z4323,Z472,Z472⟩,⟨(R u28 Z1406 28),(R Z5142 u96 96),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨(R u113 Z2536 113),Z6006,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3251 127),Z6723,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z718 u94 94),Z4722,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5291,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2695,(R Z6172 u82 82),Z2695,Z2695⟩,⟨Z3493,(R Z7020 u40 40),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3767,(R (R Z7437 u40 40) u94 94),(R Z164 u36 36)⟩,⟨Z1023,(R Z4930 u76 76),Z1023,Z1023⟩,⟨Z2104,(R Z5518 u91 91),Z2104,Z2104⟩,⟨(R u113 Z2943 113),(R (R Z6394 u24 24) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4108 u76 76) u112 112),(R (R Z7750 u40 40) u46 46),(R u79 Z340 79)⟩,⟨Z1286,(R (R Z5051 u76 76) u112 112),Z1286,Z1286⟩,⟨Z2330,(R (R Z5749 u96 96) u112 112),Z2330,Z2330⟩,⟨(R Z3119 u92 92),Z6579,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨(R Z506 u76 76),(R Z4422 u91 91),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1465,Z5193,Z1465,Z1465⟩,⟨(R u113 Z2569 113),Z6042,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3268 63),(R (R Z6796 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z743 79),Z4761,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u100 Z1800 100),Z5333,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u38 Z2756 38),(R Z6204 u82 82),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3536,(R Z7100 u40 40),Z3536,Z3536⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3620,(R (R (R (R Z7204 u24 24) u82 82) u88 88) u94 94),(R u65 Z27 65)⟩,⟨(R u15 Z767 15),Z4792,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1871,(R (R Z5369 u96 96) u112 112),Z1871,Z1871⟩,⟨Z2806,Z6256,Z2806,Z2806⟩⟩,⟨⟨(R u65 Z226 65),Z3866,(R (R (R Z7524 u24 24) u40 40) u88 88),(R u65 Z226 65)⟩,⟨Z1084,(R Z4959 u76 76),Z1084,Z1084⟩,⟨(R u108 Z2163 108),Z5585,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨Z2989,(R Z6436 u46 46),Z2989,Z2989⟩⟩,⟨⟨(R Z402 u88 88),Z4208,(R (R Z7819 u40 40) u46 46),(R Z402 u88 88)⟩,⟨Z1307,Z5085,Z1307,Z1307⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5869 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R Z3201 u46 46),(R (R Z6639 u40 40) u46 46),(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨Z618,Z4494,Z618,Z618⟩,⟨Z1510,Z5227,Z1510,Z1510⟩,⟨(R u113 Z2635 113),(R Z6102 u82 82),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3335,(R (R Z6887 u24 24) u88 88),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3672,(R (R Z7253 u46 46) u82 82),(R u1 Z45 1)⟩,⟨Z917,(R Z4837 u91 91),Z917,Z917⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),(R Z5418 u91 91),(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z2855,Z6343,Z2855,Z2855⟩⟩,⟨⟨(R u38 Z266 38),Z3982,(R (R (R Z7549 u24 24) u40 40) u88 88),(R u38 Z266 38)⟩,⟨(R (R Z1127 u82 82) u94 94),(R (R Z4983 u76 76) u91 91),(R (R Z1127 u82 82) u94 94),(R (R Z1127 u82 82) u94 94)⟩,⟨Z2181,(R Z5652 u91 91),Z2181,Z2181⟩,⟨Z3010,(R Z6526 u94 94),Z3010,Z3010⟩⟩,⟨⟨(R u65 Z446 65),Z4282,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1367,(R (R Z5116 u91 91) u96 96),Z1367,Z1367⟩,⟨(R u49 Z2524 49),(R (R Z5975 u24 24) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3232 63),(R Z6694 u46 46),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4545 u96 96),(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5256,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2682,Z6139,Z2682,Z2682⟩,⟨Z3420,(R (R Z6956 u24 24) u88 88),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3735,(R (R Z7317 u24 24) u88 88),(R u65 Z126 65)⟩,⟨Z980,(R (R Z4910 u76 76) u96 96),Z980,Z980⟩,⟨Z2028,(R Z5459 u96 96),Z2028,Z2028⟩,⟨(R Z2908 u88 88),(R (R (R Z6374 u24 24) u40 40) u88 88),(R Z2908 u88 88),(R Z2908 u88 88)⟩⟩,⟨⟨Z300,(R Z4056 u76 76),(R Z7710 u94 94),Z300⟩,⟨Z1235,(R (R Z5010 u76 76) u96 96),Z1235,Z1235⟩,⟨(R u108 (R u100 Z2270 100) 108),(R Z5731 u96 96),(R u108 (R u100 Z2270 100) 108),(R u108 (R u100 Z2270 100) 108)⟩,⟨(R Z3068 u91 91),Z6559,(R Z3068 u91 91),(R Z3068 u91 91)⟩⟩,⟨⟨Z481,(R Z4328 u96 96),Z481,Z481⟩,⟨(R u28 Z1411 28),(R Z5146 u96 96),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u113 Z2540 113),(R Z6015 u46 46),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3255 127),Z6738,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R Z722 u94 94),(R (R Z4738 u76 76) u91 91),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R Z1736 u36 36),Z5310,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2719 49),(R (R (R Z6180 u24 24) u82 82) u88 88),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3500,(R Z7043 u82 82),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z173,Z3793,(R Z7472 u40 40),Z173⟩,⟨Z1051,(R Z4936 u76 76),Z1051,Z1051⟩,⟨Z2116,(R Z5528 u112 112),Z2116,Z2116⟩,⟨(R u113 Z2953 113),(R Z6406 u94 94),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4116 u76 76),(R Z7763 u46 46),(R u79 Z346 79)⟩,⟨(R u28 Z1290 28),(R Z5055 u76 76),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2343,(R Z5819 u112 112),Z2343,Z2343⟩,⟨(R u63 Z3140 63),Z6594,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z510,(R Z4440 u91 91),Z510,Z510⟩,⟨Z1490,(R Z5197 u96 96),Z1490,Z1490⟩,⟨(R u113 Z2575 113),(R Z6058 u94 94),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3272 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4768,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u108 (R u100 Z1846 100) 108),Z5337,(R u108 (R u100 Z1846 100) 108),(R u108 (R u100 Z1846 100) 108)⟩,⟨Z2768,(R Z6210 u82 82),Z2768,Z2768⟩,⟨Z3553,(R Z7133 u46 46),Z3553,Z3553⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3585,(R Z7156 u40 40),(R u1 Z10 1)⟩,⟨(R u79 Z754 79),(R Z4773 u96 96),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z1854 100),(R Z5350 u91 91),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2788,(R (R Z6220 u46 46) u82 82),Z2788,Z2788⟩⟩,⟨⟨(R u100 Z183 100),Z3826,(R (R Z7499 u24 24) u88 88),(R u100 Z183 100)⟩,⟨Z1063,(R (R Z4941 u76 76) u96 96),Z1063,Z1063⟩,⟨Z2130,(R Z5537 u96 96),Z2130,Z2130⟩,⟨Z2965,Z6414,Z2965,Z2965⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4140 u91 91),(R (R Z7778 u40 40) u46 46),(R (R Z376 u24 24) u40 40)⟩,⟨Z1296,Z5061,Z1296,Z1296⟩,⟨Z2381,(R Z5834 u112 112),Z2381,Z2381⟩,⟨(R u127 Z3162 127),(R Z6603 u40 40),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4454 u91 91) u112 112),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1497 u94 94),Z5206,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2606 49),Z6067,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨(R u127 Z3295 127),Z6840,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R (R (R (R Z7211 u24 24) u46 46) u82 82) u88 88),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4802 u96 96),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1911,(R Z5393 u112 112),Z1911,Z1911⟩,⟨(R u63 Z2820 63),(R (R Z6294 u24 24) u88 88),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z238 65),Z3878,(R (R Z7530 u24 24) u88 88),(R u65 Z238 65)⟩,⟨Z1095,(R Z4964 u76 76),Z1095,Z1095⟩,⟨Z2169,(R (R Z5605 u91 91) u96 96),Z2169,Z2169⟩,⟨Z2995,Z6446,Z2995,Z2995⟩⟩,⟨⟨(R u1 Z414 1),Z4234,(R (R Z7829 u40 40) u46 46),(R u1 Z414 1)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5091 u96 96),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R (R (R Z2475 u40 40) u44 44) u46 46),Z5951,(R (R (R Z2475 u40 40) u44 44) u46 46),(R (R (R Z2475 u40 40) u44 44) u46 46)⟩,⟨Z3211,(R Z6650 u40 40),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z645 79),(R Z4522 u96 96),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1515,Z5234,Z1515,Z1515⟩,⟨Z2665,(R (R Z6115 u24 24) u88 88),Z2665,Z2665⟩,⟨Z3359,(R (R Z6910 u40 40) u82 82),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3684,(R (R Z7272 u40 40) u82 82),(R u65 Z68 65)⟩,⟨(R Z964 u91 91),(R Z4857 u96 96),(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R Z1999 u40 40),(R (R Z5439 u91 91) u112 112),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R (R Z2882 u24 24) u40 40),(R (R (R Z6359 u24 24) u88 88) u94 94),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z281,Z4002,(R (R Z7556 u24 24) u88 88),Z281⟩,⟨(R Z1151 u24 24),(R (R Z4990 u76 76) u91 91),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2211 u44 44),(R Z5662 u96 96),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3016,Z6535,Z3016,Z3016⟩⟩,⟨⟨Z455,Z4308,Z455,Z455⟩,⟨(R u28 Z1399 28),Z5130,(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R u113 Z2529 113),Z5991,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3239 63),Z6706,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z702,(R Z4633 u112 112),Z702,Z702⟩,⟨Z1659,(R Z5263 u96 96),Z1659,Z1659⟩,⟨(R u100 Z2687 100),Z6147,(R u100 Z2687 100),(R u100 Z2687 100)⟩,⟨Z3458,(R Z6994 u40 40),Z3458,Z3458⟩⟩⟩,⟨⟨⟨Z139,Z3759,(R (R (R Z7400 u24 24) u88 88) u94 94),Z139⟩,⟨Z1006,(R Z4921 u76 76),Z1006,Z1006⟩,⟨(R u100 Z2075 100),(R Z5484 u112 112),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u49 Z2914 49),(R (R Z6380 u24 24) u88 88),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4074 u76 76),(R (R Z7728 u46 46) u94 94),(R u15 Z315 15)⟩,⟨Z1267,(R Z5037 u76 76),Z1267,Z1267⟩,⟨(R Z2316 u46 46),(R Z5737 u96 96),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨Z3099,Z6570,Z3099,Z3099⟩⟩,⟨⟨Z491,(R Z4379 u96 96),Z491,Z491⟩,⟨(R u28 Z1420 28),Z5177,(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u49 Z2545 49),Z6024,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3260 127),(R Z6754 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4749 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1787 u36 36),Z5319,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2738 113),(R Z6194 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,(R (R Z7085 u24 24) u88 88),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3602,(R Z7168 u46 46),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R Z4780 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R u108 (R u100 Z1858 100) 108),(R Z5359 u112 112),(R u108 (R u100 Z1858 100) 108),(R u108 (R u100 Z1858 100) 108)⟩,⟨Z2797,(R Z6227 u82 82),Z2797,Z2797⟩⟩,⟨⟨(R u1 Z199 1),Z3831,(R (R (R (R Z7515 u24 24) u40 40) u88 88) u94 94),(R u1 Z199 1)⟩,⟨Z1072,(R (R Z4948 u76 76) u112 112),Z1072,Z1072⟩,⟨Z2135,(R Z5541 u96 96),Z2135,Z2135⟩,⟨Z2977,Z6420,Z2977,Z2977⟩⟩,⟨⟨Z380,(R Z4173 u112 112),(R Z7797 u40 40),Z380⟩,⟨(R u28 Z1300 28),Z5072,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R (R Z2396 u102 102) u112 112),Z5851,(R (R Z2396 u102 102) u112 112),(R (R Z2396 u102 102) u112 112)⟩,⟨(R u127 Z3166 127),(R Z6616 u46 46),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4462 u91 91),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,(R Z5211 u96 96),Z1503,Z1503⟩,⟨(R u113 Z2621 113),Z6078,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3319,(R Z6863 u40 40),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3649,(R (R Z7216 u82 82) u94 94),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4815 u96 96),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1920 u102 102),(R Z5408 u112 112),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u127 Z2840 127),(R Z6306 u94 94),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u38 Z251 38),Z3885,(R (R (R Z7539 u24 24) u40 40) u88 88),(R u38 Z251 38)⟩,⟨(R Z1100 u24 24),(R (R Z4968 u76 76) u96 96),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨(R u108 Z2174 108),(R (R Z5634 u91 91) u112 112),(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨Z3002,(R Z6496 u94 94),Z3002,Z3002⟩⟩,⟨⟨(R u1 Z424 1),Z4250,(R Z7850 u46 46),(R u1 Z424 1)⟩,⟨(R u28 Z1343 28),(R Z5102 u91 91),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨(R (R Z2479 u40 40) u44 44),Z5959,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3220,Z6663,Z3220,Z3220⟩⟩,⟨⟨(R u79 Z656 79),(R Z4532 u96 96),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1519,(R Z5240 u91 91),Z1519,Z1519⟩,⟨(R Z2671 u36 36),Z6130,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3395,(R (R (R Z6948 u24 24) u88 88) u94 94),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3703,(R (R Z7289 u46 46) u82 82),(R u1 Z91 1)⟩,⟨(R Z969 u91 91),(R Z4894 u112 112),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨Z2006,(R Z5443 u96 96),Z2006,Z2006⟩,⟨Z2886,(R (R Z6366 u24 24) u88 88),Z2886,Z2886⟩⟩,⟨⟨Z290,(R Z4008 u96 96),(R (R Z7564 u24 24) u88 88),Z290⟩,⟨Z1168,(R Z5001 u76 76),Z1168,Z1168⟩,⟨(R u108 Z2218 108),(R Z5703 u112 112),(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨(R u63 Z3031 63),(R Z6542 u40 40),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z466,(R Z4319 u91 91),Z466,Z466⟩,⟨(R u28 Z1403 28),Z5137,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨(R u113 Z2533 113),Z5999,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3248 127),(R Z6714 u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z710,(R Z4714 u112 112),Z710,Z710⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5267 u96 96),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2691,Z6163,Z2691,Z2691⟩,⟨Z3467,Z7014,Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z152,Z3763,(R (R Z7408 u24 24) u88 88),Z152⟩,⟨(R (R Z1020 u82 82) u92 92),(R Z4925 u76 76),(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,⟨Z2086,(R Z5509 u91 91),Z2086,Z2086⟩,⟨(R u49 Z2930 49),(R (R Z6390 u24 24) u88 88),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z4080 u76 76) u96 96),(R Z7741 u40 40),(R u79 Z331 79)⟩,⟨(R Z1282 u91 91),(R Z5041 u76 76),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2327,(R Z5746 u96 96),Z2327,Z2327⟩,⟨(R u108 Z3109 108),(R Z6575 u40 40),(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z503,Z4410,Z503,Z503⟩,⟨Z1455,(R Z5188 u112 112),Z1455,Z1455⟩,⟨(R u49 Z2550 49),(R Z6034 u82 82),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3265 63),(R (R Z6779 u24 24) u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4755 u91 91),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u100 Z1797 100),Z5328,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2745 113),(R Z6200 u82 82),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3527,(R (R Z7093 u24 24) u88 88),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3617,(R (R Z7195 u40 40) u82 82),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),Z4784,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1863 100),(R Z5365 u96 96),(R u100 Z1863 100),(R u100 Z1863 100)⟩,⟨(R Z2803 u102 102),(R (R Z6238 u24 24) u88 88),(R Z2803 u102 102),(R Z2803 u102 102)⟩⟩,⟨⟨(R u1 Z213 1),Z3854,(R (R (R Z7520 u24 24) u88 88) u94 94),(R u1 Z213 1)⟩,⟨Z1081,(R Z4952 u76 76),Z1081,Z1081⟩,⟨Z2146,Z5572,Z2146,Z2146⟩,⟨Z2982,Z6428,Z2982,Z2982⟩⟩,⟨⟨Z394,Z4190,Z7805,Z394⟩,⟨(R u28 Z1304 28),(R Z5077 u96 96),(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2401,(R Z5863 u112 112),Z2401,Z2401⟩,⟨(R Z3198 u46 46),(R Z6631 u40 40),(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u28 Z573 28),(R Z4470 u96 96),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1507,(R Z5222 u91 91),Z1507,Z1507⟩,⟨(R u113 Z2632 113),Z6094,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3325,(R Z6870 u46 46),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3666,(R (R Z7245 u82 82) u94 94),(R u1 Z42 1)⟩,⟨Z887,(R Z4831 u91 91),Z887,Z887⟩,⟨(R u38 Z1931 38),(R Z5414 u112 112),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u127 Z2849 127),Z6319,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u38 Z262 38),(R Z3974 u76 76),(R (R Z7545 u24 24) u88 88),(R u38 Z262 38)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R Z4978 u76 76),(R (R (R Z1124 u82 82) u88 88) u94 94),(R (R (R Z1124 u82 82) u88 88) u94 94)⟩,⟨(R u108 Z2178 108),(R (R Z5649 u91 91) u112 112),(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨Z3007,(R Z6512 u94 94),Z3007,Z3007⟩⟩,⟨⟨(R u65 Z437 65),Z4266,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1351 28),(R Z5111 u112 112),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R u49 Z2516 49),Z5968,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R Z3227 u94 94),Z6670,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4540 u96 96) u112 112),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5246 u91 91),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u100 Z2679 100),Z6135,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3413,(R (R (R Z6952 u24 24) u40 40) u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3721,(R (R (R Z7309 u24 24) u88 88) u94 94),(R u65 Z116 65)⟩,⟨Z974,(R Z4907 u76 76),Z974,Z974⟩,⟨Z2024,(R Z5456 u96 96),Z2024,Z2024⟩,⟨Z2899,(R (R Z6371 u24 24) u88 88),Z2899,Z2899⟩⟩,⟨⟨(R Z297 u102 102),Z4038,(R (R Z7614 u40 40) u46 46),(R Z297 u102 102)⟩,⟨(R Z1179 u88 88),(R (R Z5007 u76 76) u96 96),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u108 Z2225 108),(R (R Z5728 u96 96) u112 112),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u127 Z3050 127),(R Z6554 u46 46),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z475,(R Z4325 u96 96),Z475,Z475⟩,⟨(R u28 Z1407 28),(R Z5143 u96 96),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨(R u113 Z2537 113),Z6007,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3252 127),Z6729,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z719,(R Z4733 u76 76),Z719,Z719⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5307 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,(R Z6174 u82 82),Z2700,Z2700⟩,⟨Z3495,(R Z7032 u46 46),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3769,(R (R Z7440 u46 46) u94 94),(R Z165 u36 36)⟩,⟨Z1025,(R (R Z4933 u76 76) u112 112),Z1025,Z1025⟩,⟨Z2105,(R Z5519 u91 91),Z2105,Z2105⟩,⟨(R u113 Z2946 113),(R (R Z6396 u24 24) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4110 u76 76),(R Z7751 u40 40),(R u79 Z341 79)⟩,⟨(R Z1287 u91 91),(R (R Z5052 u76 76) u112 112),(R Z1287 u91 91),(R Z1287 u91 91)⟩,⟨Z2331,(R Z5750 u96 96),Z2331,Z2331⟩,⟨Z3124,Z6580,Z3124,Z3124⟩⟩,⟨⟨(R Z507 u76 76),(R Z4424 u91 91),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1470,Z5194,Z1470,Z1470⟩,⟨(R u113 Z2570 113),(R (R Z6046 u24 24) u88 88),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3269 63),(R (R (R Z6799 u24 24) u40 40) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4764 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1809,Z5334,Z1809,Z1809⟩,⟨(R u38 Z2761 38),(R (R Z6206 u40 40) u82 82),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3538,Z7106,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3632,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R Z4795 u112 112),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u38 Z1873 38),(R Z5370 u96 96),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u63 Z2808 63),Z6264,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,(R (R Z7525 u24 24) u88 88),(R u65 Z227 65)⟩,⟨Z1085,(R Z4960 u76 76),Z1085,Z1085⟩,⟨(R u108 Z2165 108),(R (R Z5587 u91 91) u96 96),(R u108 Z2165 108),(R u108 Z2165 108)⟩,⟨Z2990,Z6438,Z2990,Z2990⟩⟩,⟨⟨(R Z403 u88 88),(R Z4210 u96 96),(R Z7820 u40 40),(R Z403 u88 88)⟩,⟨Z1308,Z5086,Z1308,Z1308⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5870 u112 112),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R Z3202 u46 46),(R (R Z6640 u40 40) u46 46),(R Z3202 u46 46),(R Z3202 u46 46)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4498 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1511,Z5228,Z1511,Z1511⟩,⟨(R u113 Z2636 113),(R Z6104 u82 82),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3341,(R Z6894 u40 40),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3675,(R Z7254 u82 82),(R u65 Z62 65)⟩,⟨Z922,(R Z4838 u96 96),Z922,Z922⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),(R Z5420 u96 96),(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z2859,Z6344,Z2859,Z2859⟩⟩,⟨⟨(R u38 Z267 38),Z3986,(R (R (R Z7550 u24 24) u40 40) u88 88),(R u38 Z267 38)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R Z4984 u76 76) u91 91),(R (R (R Z1128 u82 82) u88 88) u94 94),(R (R (R Z1128 u82 82) u88 88) u94 94)⟩,⟨Z2182,(R Z5655 u96 96),Z2182,Z2182⟩,⟨Z3012,(R Z6527 u94 94),Z3012,Z3012⟩⟩,⟨⟨(R u65 Z447 65),Z4294,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u28 Z1395 28),(R (R Z5123 u91 91) u112 112),(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨(R u113 Z2525 113),(R (R Z5976 u24 24) u88 88),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3234 63),(R Z6695 u46 46),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4546 u96 96),(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5257,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u100 Z2683 100),Z6140,(R u100 Z2683 100),(R u100 Z2683 100)⟩,⟨Z3434,(R (R Z6957 u24 24) u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3738,(R (R Z7318 u24 24) u88 88),(R u65 Z127 65)⟩,⟨(R u28 Z984 28),(R (R Z4917 u76 76) u112 112),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2029,(R (R Z5460 u96 96) u112 112),Z2029,Z2029⟩,⟨(R Z2909 u88 88),(R (R (R Z6375 u24 24) u40 40) u88 88),(R Z2909 u88 88),(R Z2909 u88 88)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4058 u76 76),(R (R (R Z7714 u40 40) u46 46) u94 94),(R u15 Z302 15)⟩,⟨Z1256,(R (R Z5011 u76 76) u96 96),Z1256,Z1256⟩,⟨(R u108 (R u100 Z2276 100) 108),(R Z5733 u96 96),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3071,Z6562,Z3071,Z3071⟩⟩,⟨⟨Z482,(R Z4372 u91 91),Z482,Z482⟩,⟨(R u28 Z1412 28),(R Z5147 u96 96),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨Z2541,Z6018,Z2541,Z2541⟩,⟨(R u127 Z3256 127),(R Z6741 u40 40),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z4740 u76 76) u96 96),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u100 Z1752 100),Z5311,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u113 Z2727 113),(R Z6182 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3501,(R (R Z7046 u40 40) u82 82),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3794,(R (R (R Z7490 u24 24) u88 88) u94 94),(R u100 Z174 100)⟩,⟨Z1052,(R Z4937 u76 76),Z1052,Z1052⟩,⟨Z2121,Z5531,Z2121,Z2121⟩,⟨(R u113 Z2955 113),(R Z6408 u94 94),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z349,Z4122,(R Z7764 u46 46),Z349⟩,⟨(R u28 Z1291 28),(R Z5056 u76 76),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2344,(R Z5824 u112 112),Z2344,Z2344⟩,⟨(R u127 Z3151 127),Z6595,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R Z511 u76 76),(R Z4444 u91 91),(R Z511 u76 76),(R Z511 u76 76)⟩,⟨Z1491,Z5200,Z1491,Z1491⟩,⟨(R Z2593 u82 82),(R Z6060 u94 94),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨(R u63 Z3273 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4769,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u108 (R u100 Z1849 100) 108),Z5339,(R u108 (R u100 Z1849 100) 108),(R u108 (R u100 Z1849 100) 108)⟩,⟨(R u38 Z2769 38),(R Z6211 u82 82),(R u38 Z2769 38),(R u38 Z2769 38)⟩,⟨Z3559,(R Z7141 u46 46),Z3559,Z3559⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28470 ok28470)
