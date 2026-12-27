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
private def s12880 : Store4 := (node (node (node (node (node (lf 155659) (lf 8388976669) (lf 3293449) (lf 92368640933904)) (node (lf 12013707411) (lf 1558312547386998810) (lf 3375457) (lf 1134992876326354972)) (node (lf 87971266216078) (lf 1957999) (lf 10939269144) (lf 954862082686713908)) (node (lf 96218677297294) (lf 16712130805) (lf 1116999921649516590) (lf 96218677297294))) (node (node (lf 2162704) (lf 1053955576127045770) (lf 3227941) (lf 837755296490422296)) (node (lf 99516339626117) (lf 1876163) (lf 3506545) (lf 11275075648)) (node (lf 1466531) (lf 1657395039200723052) (lf 89620667170844) (lf 1135009369000771642)) (node (lf 1482805) (lf 16846250203) (lf 131954482479158) (lf 1482805))) (node (node (lf 95117487743115) (lf 1974417) (lf 3522871) (lf 1080966172666970136)) (node (lf 1261025489527685140) (lf 2949232) (lf 3383707) (lf 8043591158634331406380)) (node (lf 1384614) (lf 2007157) (lf 116561320149076) (lf 1146892)) (node (lf 16711590057) (lf 1056891) (lf 116561319460928) (lf 16711590057))) (node (node (lf 9731956871) (lf 7852433491) (lf 3260743) (lf 7822230220953321111580)) (node (lf 10477894764999764770828) (lf 68727060930605) (lf 963877532305375248) (lf 954858784151830574)) (node (lf 7315234859) (lf 9298276040563618513076) (lf 94568939520044) (lf 129753781469226)) (node (lf 4362559533) (lf 8658034753) (lf 1080983770423492698) (lf 4362559533)))) (node (node (node (lf 1204357) (lf 175930450911264) (lf 3522833) (lf 783705503623921680)) (node (lf 12013756563) (lf 137453652033690) (lf 3490145) (lf 9298275991627431346204)) (node (lf 4362346525) (lf 16175194347) (lf 10939531288) (lf 1135006070465888308)) (node (lf 1071952929991475342) (lf 2040053) (lf 98966985769012) (lf 1071952929991475342))) (node (node (lf 10403029131) (lf 7315480589) (lf 3211559) (lf 1134992876326060056)) (node (lf 954848892909928580) (lf 1892547) (lf 3309941) (lf 116559507619924)) (node (lf 19596214316) (lf 7852679251) (lf 89620667432988) (lf 116554675683392)) (node (lf 64324987412501) (lf 2072701) (lf 927848738104918074) (lf 64324987412501))) (node (node (lf 95118293082253) (lf 47834460741651) (lf 3350935) (lf 138546787123224)) (node (lf 6107127819) (lf 16040960235) (lf 107212047581200) (lf 7822257251347178405932)) (node (lf 102816082665643) (lf 139104933028083) (lf 131952670957680) (lf 115458116829196)) (node (lf 16644473000) (lf 2105595) (lf 131952334995520) (lf 16644473000))) (node (node (lf 11745222791) (lf 14295916693) (lf 3408207) (lf 85766202376220)) (node (lf 87971467575436) (lf 132507057873069) (lf 1116982327450206224) (lf 1135002771931004974)) (node (lf 11611226252) (lf 8121147479) (lf 1116987276527599660) (lf 1720402)) (node (lf 3959857181) (lf 17249050873) (lf 138549404860512) (lf 3959857181)))) (node (node (node (lf 1204363) (lf 2670670) (lf 3490073) (lf 8855220860888101011472)) (node (lf 15944596496403) (lf 23623114784) (lf 3309923) (lf 837768498012176436)) (node (lf 6509830169) (lf 16040943823) (lf 138551552344088) (lf 1135006070466150452)) (node (lf 11289920815357093109778) (lf 8389615675) (lf 1135014320561684532) (lf 11289920815357093109778))) (node (node (lf 13624270987) (lf 1504262753983479822) (lf 3244331) (lf 810742494416699416)) (node (lf 1237015) (lf 1925283) (lf 3449251) (lf 138549740404832)) (node (lf 96218610196615) (lf 16846332147) (lf 1134996726765027356) (lf 1117024657037197376)) (node (lf 12148170901) (lf 139105067245805) (lf 107214866743354) (lf 12148170901))) (node (node (lf 774704907479523466) (lf 133605361377491) (lf 3506497) (lf 92369446240284)) (node (lf 12550643867) (lf 16040943819) (lf 774708755769425936) (lf 1116987273641721900)) (node (lf 129205167055019) (lf 139104933028069) (lf 810742501865848876) (lf 115458653700116)) (node (lf 8254873643) (lf 2056431) (lf 138551552344128) (lf 8254873643))) (node (node (lf 1224996691971784716) (lf 16577650899) (lf 3408215) (lf 837755299040804892)) (node (lf 188431) (lf 139104396091565) (lf 13087604760) (lf 1116988373153349678)) (node (lf 129753983303820) (lf 16712130803) (lf 107214061174830) (lf 9002920932959310135346)) (node (lf 8389091357) (lf 3162371) (lf 1135039060579942512) (lf 8389091357)))) (node (node (node (lf 10000375941) (lf 5302214667) (lf 3490079) (lf 79169132609552)) (node (lf 10182981059645553156114) (lf 23757471850) (lf 3285391) (lf 102265856196666)) (node (lf 10805813393) (lf 16040714415) (lf 878297595318222876) (lf 954865381221597242)) (node (lf 1089973376486105250) (lf 16980599003) (lf 113262784528438) (lf 1089973376486105250))) (node (node (lf 1155085) (lf 130855776895118) (lf 3195187) (lf 95661806960664)) (node (lf 5838921751) (lf 16376496357) (lf 3219847) (lf 810742494550982700)) (node (lf 783718705347707014) (lf 16846315731) (lf 102265857007674) (lf 1135023662652194900)) (node (lf 134152566751380) (lf 140754468946164) (lf 1116999922454822970) (lf 134152566751380))) (node (node (lf 3154255887) (lf 8929188018558074372242) (lf 3195205) (lf 783712101364776988)) (node (lf 12550627467) (lf 15772246187) (lf 107212047826960) (lf 95663954509870)) (node (lf 8633913990596238000266) (lf 136905641205941) (lf 107213926957100) (lf 9002812830075578630164)) (node (lf 137451504287914) (lf 8658067569) (lf 1135020368882270286) (lf 137451504287914))) (node (node (lf 5570207763) (lf 2040023) (lf 3391835) (lf 954848888547180572)) (node (lf 1319055) (lf 1080994218402152620) (lf 107214061027352) (lf 7822257255745224917044)) (node (lf 1360147563759878158) (lf 1117028513516142806) (lf 95668451147822) (lf 1360147563759878158)) (node (lf 4362444829) (lf 3293443) (lf 79171279847440) (lf 4362444829))))) (node (node (node (node (lf 17314234378) (lf 11658630516849915559964) (lf 3375377) (lf 774698305040252944)) (node (lf 14161191059) (lf 138003407855819) (lf 3408225) (lf 954848889352650780)) (node (lf 1318945) (lf 7584211023) (lf 13086752792) (lf 963869282075672628)) (node (lf 130853629149350) (lf 2040055) (lf 1135002774548742190) (lf 130853629149350))) (node (node (lf 2162712) (lf 1053962173196812426) (lf 3260709) (lf 85766202163224)) (node (lf 117110136348821) (lf 1876131) (lf 3539313) (lf 131952670539840)) (node (lf 19596214316) (lf 16175194349) (lf 107212853215260) (lf 9298113878533520130106)) (node (lf 434227) (lf 16846250171) (lf 138551552344118) (lf 434227))) (node (node (lf 95118293049483) (lf 16107815056) (lf 3244349) (lf 1135009369000722456)) (node (lf 1269787) (lf 2949240) (lf 3408255) (lf 810742497369554988)) (node (lf 1400875) (lf 68727597867093) (lf 117660831776854) (lf 129751768203276)) (node (lf 1474728) (lf 1007727) (lf 119859854393408) (lf 1474728))) (node (node (lf 11745239183) (lf 5704933397) (lf 3293511) (lf 810733701276532764)) (node (lf 86322065875085) (lf 7584194605) (lf 981891930814890000) (lf 95663954591790)) (node (lf 368653) (lf 9150688575524852891828) (lf 107213927219244) (lf 1458226)) (node (lf 4362559517) (lf 8657969249) (lf 1135026965952036954) (lf 4362559517)))) (node (node (node (lf 1597573) (lf 1663171) (lf 3178773) (lf 783705504295010320)) (node (lf 14161240211) (lf 137453651968154) (lf 3514795) (lf 94569274802220)) (node (lf 6509830173) (lf 16175194343) (lf 13087014936) (lf 954862083492184116)) (node (lf 1466419) (lf 2105593) (lf 98966986031156) (lf 1466419))) (node (node (lf 11476770955) (lf 892941) (lf 3227943) (lf 11274813464)) (node (lf 954862087519248530) (lf 1892515) (lf 3252619) (lf 1135023665605214292)) (node (lf 1368103) (lf 7852679219) (lf 107212853477404) (lf 1135023662652096576)) (node (lf 434197) (lf 8389615725) (lf 963877535123947578) (lf 434197))) (node (node (lf 95118293049477) (lf 63228026216531) (lf 3375425) (lf 116554675683352)) (node (lf 6107389979) (lf 16846266603) (lf 878287698908119056) (lf 954857684640202796)) (node (lf 96218878664843) (lf 136905641320661) (lf 131954482937968) (lf 129751768203276)) (node (lf 1531963) (lf 2105591) (lf 131954482479168) (lf 1531963))) (node (node (lf 13892706439) (lf 16443416725) (lf 3457359) (lf 954848888547098652)) (node (lf 86321998758028) (lf 139104127639725) (lf 1116999919636250640) (lf 954858784957300782)) (node (lf 15839109290) (lf 8121147447) (lf 107214061092910) (lf 134154512400466)) (node (lf 8389091381) (lf 17249050865) (lf 138551552344160) (lf 8389091381)))) (node (node (node (lf 1597579) (lf 2670678) (lf 3391773) (lf 9150368766067990708240)) (node (lf 29139004497941) (lf 193522637217824) (lf 3342691) (lf 98967321313332)) (node (lf 4362346513) (lf 16040943791) (lf 92369916755996) (lf 116553870213174)) (node (lf 102816485367955) (lf 8255135803) (lf 102265520603190) (lf 102816485367955))) (node (node (lf 11476885643) (lf 16040714443) (lf 3309867) (lf 94562295316504)) (node (lf 3691192343) (lf 1990851) (lf 3506553) (lf 1135039058768003184)) (node (lf 127005338443943) (lf 16443662515) (lf 1135014318951071772) (lf 1135039055815114816)) (node (lf 16443154611) (lf 141304224719085) (lf 1080966176089964602) (lf 16443154611))) (node (node (lf 774704907278172292) (lf 133605092909203) (lf 3522881) (lf 1134999475544096796)) (node (lf 14698127515) (lf 16040943787) (lf 783715955024183312) (lf 810743594733699118)) (node (lf 6862972516324592599178) (lf 139104933028053) (lf 94568939175980) (lf 1212436)) (node (lf 102816351084699) (lf 2023663) (lf 981897981551394894) (lf 102816351084699))) (node (node (lf 9731956877) (lf 14430134423) (lf 3424599) (lf 8855274910680699322396)) (node (lf 1288047087359016974) (lf 139104127590573) (lf 94568939094040) (lf 1135002771931267118)) (node (lf 15839109260) (lf 16712130791) (lf 927848737299611694) (lf 129755928952906)) (node (lf 4362510381) (lf 3187075) (lf 1135043458626453624) (lf 4362510381)))) (node (node (node (lf 9933258885) (lf 120410416439435) (lf 3522847) (lf 837748701971038224)) (node (lf 99516339626131) (lf 1892581) (lf 3375473) (lf 954865386858905658)) (node (lf 10805805200) (lf 8855513644349823500462) (lf 107212853133340) (lf 102261024358458)) (node (lf 1089970077883973778) (lf 16980598971) (lf 119859854393398) (lf 1089970077883973778))) (node (node (lf 1946296333) (lf 1974479) (lf 3359031) (lf 95663954444312)) (node (lf 14429642899) (lf 16040911015) (lf 3391869) (lf 6862999537914772619308)) (node (lf 1035923583082487970) (lf 16846315699) (lf 107214867333178) (lf 1117024657037197408)) (node (lf 1396146124410372118) (lf 140754468946156) (lf 1135009371618508858) (lf 1396146124410372118))) (node (node (lf 5301739535) (lf 8929206032956583854226) (lf 3293509) (lf 783712103512260636)) (node (lf 14698111115) (lf 1941613) (lf 837759150552727568) (lf 837765192497971246)) (node (lf 8633913991695749628042) (lf 139104664461493) (lf 927848737165393964) (lf 7748542319452104507412)) (node (lf 137451504287898) (lf 8658067553) (lf 116561319559252) (lf 137451504287898))) (node (node (lf 5570453523) (lf 2040021) (lf 3473755) (lf 85768349941788)) (node (lf 1269911) (lf 1135039063399415980) (lf 107214463729688) (lf 837768493180338228)) (node (lf 1360147563759845390) (lf 2039929) (lf 107214061436974) (lf 1360147563759845390)) (node (lf 8389140525) (lf 3482023) (lf 1080943082922508304) (lf 8389140525))))) (node (node (node (node (lf 1106053) (lf 11658900736126495391788) (lf 3457297) (lf 774698307187736592)) (node (lf 12013723795) (lf 137453652033738) (lf 3440993) (lf 9298113862040845713436)) (node (lf 2214830105) (lf 7584210991) (lf 113262784528408) (lf 98962489475124)) (node (lf 130853629149326) (lf 17249018101) (lf 1135014320159031342) (lf 130853629149326))) (node (node (lf 2885787659) (lf 893003) (lf 3309861) (lf 85768349646872)) (node (lf 117110136283269) (lf 1925351) (lf 3178869) (lf 136350717116480)) (node (lf 2392108) (lf 17248952557) (lf 927848736091652124) (lf 1135009369001033786)) (node (lf 7852171315) (lf 16846119099) (lf 102265520652346) (lf 7852171315))) (node (node (lf 86321394720901) (lf 50033618231379) (lf 3277117) (lf 6442975256)) (node (lf 6107144219) (lf 24160174192) (lf 3473791) (lf 94562295398444)) (node (lf 32438747504683) (lf 68727597867061) (lf 119859855032410) (lf 9002812825677532119052)) (node (lf 2031796) (lf 974959) (lf 10939531328) (lf 2031796))) (node (node (lf 11745222795) (lf 64327135158293) (lf 3391821) (lf 8855247889082935050268)) (node (lf 88521223348365) (lf 8389500973) (lf 107212048171024) (lf 1080959575597252654)) (node (lf 892973) (lf 9298262528114529304756) (lf 1080958479508570156) (lf 1654858)) (node (lf 8389140539) (lf 8657969217) (lf 131954482479200) (lf 8389140539)))) (node (node (node (lf 1138823) (lf 1728707) (lf 3326229) (lf 7895990169053459496976)) (node (lf 14161436819) (lf 1126020317460381850) (lf 3539297) (lf 95668786429998)) (node (lf 2214797329) (lf 16175194319) (lf 131954482479128) (lf 8855392017465150701620)) (node (lf 32439150206995) (lf 2056315) (lf 107214464090164) (lf 32439150206995))) (node (node (lf 13624254603) (lf 182526178574348) (lf 3309863) (lf 11275075608)) (node (lf 954862087049461892) (lf 1990891) (lf 3408249) (lf 131952670539872)) (node (lf 19730382887) (lf 7718199347) (lf 1080953531236483100) (lf 131948912312384)) (node (lf 958517) (lf 8389566573) (lf 981891933633462330) (lf 958517))) (node (node (lf 702640716170477700) (lf 50033618214931) (lf 3440961) (lf 810740302372831260)) (node (lf 10537361555) (lf 15906726091) (lf 92369916657680) (lf 94564442964012)) (node (lf 129204361732267) (lf 139104664576181) (lf 138549740724348) (lf 134149814779916)) (node (lf 3959840811) (lf 2105583) (lf 136350381572160) (lf 3959840811))) (node (node (lf 13892968591) (lf 134154714497172) (lf 3162451) (lf 837755296893321244)) (node (lf 87971467526284) (lf 139104396091621) (lf 1134996725959720976) (lf 963865984212058158)) (node (lf 129753983303820) (lf 7986896951) (lf 837765199141748782) (lf 1933420)) (node (lf 3959791645) (lf 17249018097) (lf 1117024659922944112) (lf 3959791645)))) (node (node (node (lf 1597587) (lf 6107553867) (lf 3359007) (lf 9297942718657935556624)) (node (lf 46731190542357) (lf 193522637217824) (lf 3211625) (lf 11274813494)) (node (lf 6509830161) (lf 16040911055) (lf 774708756574732316) (lf 131948912050230)) (node (lf 133603213615283) (lf 16980599027) (lf 10939269174) (lf 133603213615283))) (node (node (lf 13624369291) (lf 13893197967) (lf 3359023) (lf 94564442800152)) (node (lf 5838675991) (lf 8929278100447367282850) (lf 3539321) (lf 783720897457799212)) (node (lf 127004935774343) (lf 16577880275) (lf 94569275613228) (lf 1135043453861691456)) (node (lf 134702322573461) (lf 1153060609606975724) (lf 1080971125435793466) (lf 134702322573461))) (node (node (lf 774704907479523460) (lf 8929206034056162730178) (lf 3547567) (lf 6641602571436743295004)) (node (lf 12550627475) (lf 16846250187) (lf 878297594512916496) (lf 7822230230848925761582)) (node (lf 8633913991695816810658) (lf 139104933028021) (lf 837764099630121004) (lf 134150351650836)) (node (lf 138001260044443) (lf 140754267586798) (lf 113262784675918) (lf 138001260044443))) (node (node (lf 10805715085) (lf 135254360342678) (lf 3490135) (lf 9150422815860589019164)) (node (lf 1319067) (lf 1135039063399416036) (lf 107213926793240) (lf 9150666020136072118318)) (node (lf 1433647) (lf 16577880279) (lf 963877534318641198) (lf 1433647)) (node (lf 4362510365) (lf 3219847) (lf 702640708586242064) (lf 4362510365)))) (node (node (node (lf 11208351879) (lf 1053962173398212802) (lf 3178789) (lf 79171280175120)) (node (lf 117108525670547) (lf 1925349) (lf 3457393) (lf 1135009371954053178)) (node (lf 1368227) (lf 1974385) (lf 837759151358033948) (lf 1080966172667019322)) (node (lf 8929061900174174208146) (lf 16846315739) (lf 10939531318) (lf 8929061900174174208146))) (node (node (lf 3020038157) (lf 1695889) (lf 3424567) (lf 98960341893144)) (node (lf 14429642887) (lf 16577781927) (lf 3416479) (lf 7822230229749414133804)) (node (lf 1035920284480454790) (lf 16309182643) (lf 11275624512) (lf 1135039055815114848)) (node (lf 1396180759362289686) (lf 139105000128748) (lf 1135014320964337722) (lf 1396180759362289686))) (node (node (lf 5301723147) (lf 8929206034056095482002) (lf 3342661) (lf 6862999529118679597084)) (node (lf 14698373275) (lf 8389501035) (lf 89619861864464) (lf 837765194645454894)) (node (lf 1417261) (lf 139104664330421) (lf 981879287706239020) (lf 9002920916466635718676)) (node (lf 137451504222362) (lf 8658034801) (lf 117660831187030) (lf 137451504222362))) (node (node (lf 10134659219) (lf 16644751572) (lf 3490139) (lf 1080949679992602652)) (node (lf 1269903) (lf 1135037413930598572) (lf 102265520603160) (lf 8855274923874838855732)) (node (lf 96218744414351) (lf 1693423836756623476) (lf 1080959579020197934) (lf 96218744414351)) (node (lf 8389140509) (lf 3383707) (lf 1134986279256260624) (lf 8389140509))))) (node (node (node (node (lf 1138821) (lf 11658900732827557789724) (lf 3490065) (lf 9150359758868735950864)) (node (lf 14161207443) (lf 120410617757850) (lf 3473761) (lf 1134992876326617116)) (node (lf 2214830097) (lf 7449731119) (lf 119859854393368) (lf 1080962874132135988)) (node (lf 130853629116558) (lf 17249018101) (lf 837768497676632116) (lf 130853629116558))) (node (node (lf 9597722763) (lf 614413) (lf 3326245) (lf 1080949679992307736)) (node (lf 810733704834072708) (lf 1990887) (lf 3277173) (lf 138549740404800)) (node (lf 2392116) (lf 140753663541484) (lf 981891931620196380) (lf 9298276008120105762874)) (node (lf 7852171315) (lf 9298289549712696230074) (lf 107214866481210) (lf 7852171315))) (node (node (lf 95117487743109) (lf 63227757764691) (lf 3309885) (lf 131948912050200)) (node (lf 6107127827) (lf 7315742763) (lf 3506559) (lf 94564442882092)) (node (lf 10994736881380184383498) (lf 13724936101522781667380) (lf 13087604832) (lf 111060070252556)) (node (lf 2031784) (lf 1720445434587955310) (lf 13087014976) (lf 2031784))) (node (node (lf 13892706443) (lf 7852433429) (lf 3359055) (lf 9297969746852769595420)) (node (lf 87971467575444) (lf 139104396091627) (lf 1080971122617221136) (lf 1116988373153087534)) (node (lf 130303739125901) (lf 2023543) (lf 1080971124496269356) (lf 129755928952906)) (node (lf 3959857197) (lf 8657838145) (lf 136352529055840) (lf 3959857197)))) (node (node (node (lf 1204359) (lf 2654292) (lf 3424537) (lf 783705506442493968)) (node (lf 1220629) (lf 23623368801) (lf 3228003) (lf 95668786692142)) (node (lf 4362346521) (lf 16175194287) (lf 136350381572120) (lf 9298113875234985246772)) (node (lf 63225878454323) (lf 8389615707) (lf 1080962877555081268) (lf 63225878454323))) (node (node (lf 11476787339) (lf 1695823) (lf 3162411) (lf 138549740404760)) (node (lf 954862087519248516) (lf 1925315) (lf 3424633) (lf 136350717116512)) (node (lf 19730448423) (lf 16577896691) (lf 1116999920441557020) (lf 138546787385408)) (node (lf 7852171285) (lf 14020102025499227619436) (lf 102265520914490) (lf 7852171285))) (node (node (lf 774698310208405636) (lf 12470512453668838203410) (lf 3473729) (lf 837761900137103388)) (node (lf 10537361547) (lf 15906726059) (lf 107213659176976) (lf 1116987273641459756)) (node (lf 102815948431499) (lf 134706483601589) (lf 783720904101576748) (lf 97866467393556)) (node (lf 3959840795) (lf 2056439) (lf 138549404860480) (lf 3959840795))) (node (node (lf 1187857) (lf 1540295949585891350) (lf 3359063) (lf 7822257242551085383708)) (node (lf 270351) (lf 132507057823917) (lf 107212852920344) (lf 1080959575597514798)) (node (lf 129753983303820) (lf 7986667575) (lf 95668450885678) (lf 1998964)) (node (lf 8389091373) (lf 141304157634800) (lf 1117024662070427760) (lf 8389091373)))) (node (node (node (lf 7158066364012550996100) (lf 7181295691) (lf 3440927) (lf 7822230214356251344912)) (node (lf 46732801155093) (lf 193522637217824) (lf 3342697) (lf 11275075638)) (node (lf 6510092321) (lf 16040911023) (lf 783715955829489692) (lf 1135023662652096566)) (node (lf 837768498751226002) (lf 16980599019) (lf 13086752822) (lf 837768498751226002))) (node (node (lf 13624500363) (lf 16040714383) (lf 3162419) (lf 837765192095219736)) (node (lf 3691175955) (lf 16443613413) (lf 3187075) (lf 783720899605282860)) (node (lf 127005338427527) (lf 16577880243) (lf 13087604790) (lf 1080980466318442580)) (node (lf 16443154581) (lf 1153060609606975724) (lf 1116994973108994106) (lf 16443154581))) (node (node (lf 1171471) (lf 8043744303020015894674) (lf 3178821) (lf 7822194192156302082076)) (node (lf 14698111123) (lf 16846250155) (lf 810737552788455440) (lf 95661807026222)) (node (lf 8633859947400709554314) (lf 136905641205973) (lf 94568939257900) (lf 7748434233061047418900)) (node (lf 102816283967642) (lf 8658067577) (lf 1080977173353726030) (lf 102816283967642))) (node (node (lf 87970662170764) (lf 1761493) (lf 3359067) (lf 9297996768450533867548)) (node (lf 1319063) (lf 9298240007368016167084) (lf 95668450738200) (lf 837768491032854580)) (node (lf 1360112928808026126) (lf 16577781975) (lf 981891932828155950) (lf 1360112928808026126)) (node (lf 8389140533) (lf 3285391) (lf 79169132363792) (lf 8389140533)))) (node (node (node (lf 11208417415) (lf 981897982089117834) (lf 3195173) (lf 783712100156669976)) (node (lf 117110136283283) (lf 1990885) (lf 3482023) (lf 116559507521600)) (node (lf 1400995) (lf 7584211053) (lf 878304192388087836) (lf 1116994970222854202)) (node (lf 1089973376418857106) (lf 16846315707) (lf 13087014966) (lf 1089973376418857106))) (node (node (lf 86321394720907) (lf 16174932113) (lf 3506487) (lf 102258876825624)) (node (lf 117657878806662) (lf 135255904018598) (lf 3359103) (lf 7896017206044386557996)) (node (lf 1035923583015338118) (lf 9224480056519836713138) (lf 113262785265742) (lf 93467883945996)) (node (lf 1396180759362191382) (lf 140754468897004) (lf 113262784528448) (lf 1396180759362191382))) (node (node (lf 5301985295) (lf 1744981) (lf 3162439) (lf 810733699129049116)) (node (lf 1286173) (lf 8389533805) (lf 107212047908880) (lf 9297996778346138517550)) (node (lf 368683) (lf 9298276040563618513108) (lf 981891932693938220) (lf 1392682)) (node (lf 4362559541) (lf 8658034785) (lf 119859854442586) (lf 4362559541))) (node (node (lf 10403094675) (lf 1558312547387064346) (lf 3318163) (lf 1116978477548437532)) (node (lf 1237135) (lf 1135039063399366828) (lf 107214866432024) (lf 9297996781644673400884)) (node (lf 131403384971431) (lf 16712130805) (lf 1080971124630487086) (lf 131403384971431)) (node (lf 8389042205) (lf 3211529) (lf 6420169578360718196752) (lf 8389042205))))))
set_option maxRecDepth 524288 in
private def p12880 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb6401b815a887710ec3f348118586049a1fdc0cb07260fea253c4a70249203e006813e8f2b0b343ca480d801a0132405c43f08220302404c08d067a067a403c2cd05e91bfe0f186fe8ccf0e240e2465f84f6071232ec65f0cba079433348058056054a401c3050641200608f811d0305094e129827486770fb4193433786760cda3ecc01700d21f620a6c185030e053409982b48fff0f2c1e983268ffb04443fdc0c1081e121414b47f981ba0e9414447cd822a1f320dfc36f017206fa3fbc0b506d209ba3fac18b068206e2220c2970ee6110424647f38326076a3b9c0b306d606fa1d3c36906f9022e1d3822704561dca043c08b010e04023f8c005001a014a3f7c0d103b91de63bc819a8fb702e43ed47ed859e055a3f5c0d108651fa619983628fcf112c10447cb820e0f6401d87ca8f0f1e1c0384361856e0d823eec3190fb91f9612187e3853201b418c831704711f8623584868fbf083410582868fbb01b40c347db86de06f23ecc14b03090a6603682988faf113410447d5810202b2245c48b0461038604a80e08fa70a5c3e8c7870f651f3e23c84828f9b016c038445d88ba083a3e5c2df08111e76022879c8f93023c06040cf819a033c00b47c788f211a23e2c0d108191f0e1cd83ba8f8305240b447bf87ce1e4a3dec37507a91eee10a830704610cde19b83d482f30c1c0bc42c385861ee61fa841e897f034425f47b7844e1d923dac2d702b50e8e1d181dc8813016418284088917122c03847b380b201c225fc149097e0f440ee4155859e055222ec42708b91ec62098402898f0e4c10a8280898b0e94146404785de0ad2020c0470082005a261c0190099130603184bf8292061225ec0cb050112ee069828a895712ac19044b781ba0e9414544b180c60612251c453094512ae24f829689431044228449f89121282245c467080510660318149061f0c3c0c2429986320612097c12f053105b601c82db02d909fe1c7827e8007000c20c440980e20c8420484a288ff0f6c14b447d861e060a22ac08d067a06721dfc019077d0a4e1ef8292882f115420b445388aa114a220c4550881102622a840881e7122c0794449891611f2203c48b080d10462458410884f1124213400388fe000a24ec49f093911ae24f846a88e712c42394499897a12ea23cc4bd08f1119625e84648837130420d43f989820fe223bc4c108ed11be260846e88cf1304233443b898210ea222c4990889110e255844287e312dc1f8446d896e11b21e3c4c5078d124e26183c68923131c1e3441b897e0f1a14cc49305311066248829881e710640794417883603ca20ac41701e50fe620a80f280070fe400143f187e2000a3d4c1170f51116e08f845a8f5f045414a478f87ce1e3a3cfc20b0f3d1e8610587a088b30cf422c479584161e523cdc20b0f35054e08f815282af047c0ab4155823e055210fc20b043d0876105821c8f0704843c14255841a095209ec11d027904ee08e813a827f047409f4159823e05620cbc121032d066e090819a84bb083412e4257841a095a09cc11d0271067e090819e833304840cc419d824206720adc11f02b5088610582208447082c111425b841a096a3bec20b0ef90c5e08f831681db048407647ad81821214207c4b1081d11d62458474887b12c421e47ab861e0c9a1cac12107360e540cf406980d2019400b47a987ce0a4a3d3c3990771096610682588f4b032c1c9824504fd0c2e1cd81d886130c2c18482b48ed71214257c4b1095d1d2e08582928e8f01240754259867a0962247c75504c61daa12cc08d04b1116e10582d9056910e615e82bb07a910d6106808304b110ce1cd81da8863083412c440188fe1002215c439086905ee02c817a881b0e6c0ee440581a203a218bc2d9006e0562189c31706260ad21d3c747044a1d2a1b6c47f08b504be224840c816f0a9415383a6804b04541f1830500b2072c24084870982127c20a8435097e101424e87a502f601c41908143004a0b1c0a38433086211fc25583f9091e10ac0018299025e02dc1b680f3078e030c1c681dc8f4b0c1402c8178852b0f8c14a43bf8092010c1df801d002d1e8e02a83e907a910de25b843688b3023412e43ff87fe11623d0c02d043d1e7e06980cf043d1e7617f8017019a0402209c4c108690e5e25e841280ab0e5c1ca82b480a3014400380548f3700b4110479987320eea3cbc0c505011e5601682228f27045c3c782950f231144244c48b09111e3e08b82088f1b0e8c18483d48f170e941ea40ed867a02340cd40eb81d603d40764789824a12e601084a7883e0ffe25c83fe87ef0e6c1ea426587ee129c1a3407984ca01e404c4775821603cc149841509821202057c411091612ca055c0af001202aa24dc20b05b200dc110449587460762231c07f00fa040222fc31904710efe07180e50086040403e845e877b0ef41e483be88bf0474026801701c603943ba442d885a11fc23144398982126a1f9c3f308bd10be25b842e87eb0fd424a4429885212e421c4787890e1e1624f840485ff02ec05e801685f70bfc14e82fa87fb0e64069828887f70c141f18059022a0a54240848707fa0fec23b8405093a0a04038822906411e0e0d8808103351e060f387188eff03dc07d80e88efb033c06982228ef703e407e80e88ef30474153813e8eef00743bac01f0201) (ReplayFast.packedGroup 6 0xa0c13642c985920b2c1ea43598536206a168c3590571060e3ee82d10936060a390c34906a20ad2336c1ff0e411976021877488f721c40b9414785e205aa000c1cd0002051a0b2c16502c61d0a20ac1ab03461d621b2c0b3082a211214ec29d055a0d92235c65d0cee1a0433642f5866e067a118c29f05e903be10a83930196131c140847b01de11ac11848858232039a20bc0b3082d1f3e10a8281852e1f3c14047ad873e1eb2441c2cd0445213e427810085fb0ac415182fc91030abc15082f48313047c0c4479186120c9a194c10f022617e2127c329049d0b0e161812488e31ebc3c883e4880b1fac068840501ce00643ea435788f211c21a5c35706960ad206dc119009203a206bc0db01ad21fe06e83a503b5131610582b710fd035e06b8016851b0e6414643a181ba13121cec39d07420ad201ac03504451dd6003877490ff0b3415a42a5854a0be21f9c00f0151084e1f98212884f109c092482b80de1e22023c2e9008d1fa601b87e88013002441548318eee04fa19ac33703310cc619c833507a90196418849b00ca0612197c331065e0f52034c09b014201a21b8c37306e20ad2434c2eb10d1128625083e490fb0bc43d54189823a06223c0c1eb03ee1c62364c78110fa1af40ef86c890fb07cc43dc1e10df11e0636587810e0121e63b782670ea5098e3b482630ea50f261e883c9064d219e0f2864e8fe700dc3f387f3002d1a1e32886a703e21a6233ec6870cf920f61f183db0e65200616988008ec30f744334751873e20f2129c399097502ee05d8252891f1d843a8848e893f0854122875a85770f8c24f885080c7018c03b413b857604ea320c1e30c81128e25183e490030aec40044a3894621da25cc1a100de12e2417c27b038d1d86133848e8843002441743cd86520d1a1dbc3d1079a0edc210834d061112e625c8126894f0cf4253467382ca057c3b046258c4a19ca255c3e30955218e08783e48ce7218c33944ab85c612aa284c117021e14221f2c3e5041121de1f283208ea309843a8476b87c612aa25ac3e106d612d206cc30b01b210ca312c863021e042431246878d0e07940fe86708d0f1c940f186868e4f00e40b44689829205aa33ac68903ca07f433a46898d12078c393434587be0d121d3c3df0ed60e9a383c2d302b61c1c01781008fc316ec3f0829090eb047c0b44873853e21ba340c1e903d61a02438c02b02d521be16482f490db0454149486b8dd21b4c0f586da90d30bcc15a480d89320eba253c08d04b5008e25380228e3b00144064089856e0bd2042c08501111c1e01986fc8cfb19ec38d81f10e5d199633287070e3a07a433e486787be0f843964865803e2182431c1170216044431146fd85a6056a33bc1df03ea07dc33b46738c8a041433d46658ce619940f186fc8ce707d40ef867290c30f441e6885c85a30b44110485f8052009c080485d887204fa029c0e300a51e6e168879a8eeb004405440c5818a1dd241ec195107906a6059836b0351215e1ed885684a3094419f485b822a0a5a18dc2a7055a0c6a3e3c4c707261f1a42cc3d1079a0ee206cc0d902ad215e08880970ff5029e00c80a690930b4c41b47c788f2124a188c31506211eb60ca81da885300640544191885206422b1c121041a0cf415a44f589e613d415a45618ac2158c15a465587b60a3a137c4c70f8e16ea05cc111016602e2057c0af06f902e63d68290812b02e413740938126212432a40938126025435e485581260302429c08f04d92116059884488830f7c088844090a30f8c147484f88c602fa044c0890201035606e80d504b50eee1e883cd077510861e883cd084120d6016804e868b0d1441a41a9881e10f42578845018206a41be484d87be044414b405d80ba1292425c31904850976043825c9093025c32b48478466126a41ec0d103b506060318180900305fc18d40f581ea03f403b413d853e0a6c09e800f033d0efe08e83be8fb320043ec414d862605320bdc30502f51eee08a883c8b77017c3dd44c78196131a1bac1130f65094e1ba82528a63211c42485bb03c614c2424c1e503fa1472423c5a50b9e07c42904333866606cc1b1484586d606f2421c3d307a20cfc1844061823201840804841838204ea41fc10f0181198e0ef81e30cc50c4618882b4907b01643c387ae907700ac0ac43a787be0e9a41cc2ad053e0bf241bc02b02ad20a604080a6893f127c190481d866620a21f8c29b1039017602e83f082f3017c0bc445984da083422c421d859a08720eec3a501ba077231fc1fd03e218fa3dbc7b70e811dae3b58296906b0a4c3b5837c87ef0fac1fb483387320a12418c2cd04411fa616c82228887034c146442186b60eda103c129040e110c21041b5836a1fa2417c01100a520b60db866690570044027400180020642414c38906c5209e0878208896b0df425a8453041120961f0820888170fc42054823801a013a410c0090022013240fc2ad02b5117622e812487ff083c1ff802088c305cc0b482cf02b509961328460903b0a9417e4415887a105240dc2a505e9206615b835f055a0bd2215c0b5074e02be05780c082f7200c215817a902f0b343cd481588ba049a0cbc199032e0a9c409c00f027d122e015815a884b0a9409f431f8456089420e8425083e0fcc20083f50422008c01082c1021a016c18f848a8fcf)) (q (ReplayFast.packedGroup 6 0xea412f83df020a02d43fd83a70122093c23684a507990086010840f089a017c1f088268043008403c812f016a032402e805f01320d741f0883f011e0b7202ec4b9025d008603c80af06d20ea412f83df022201740378293090a11cc25787f706fa092c1a384a90802008202ec0c9015e01e408880b505260174242843d0902132c06283f900b6016429287dd0a31031606180cb0a3e10cc0c588450a3501760888293090a11cc3fb824d04960f7c05a80c50752044412f83a7035e01741a341af84ca0842097c0af025d03260578079019213ec03c80c9025f163405a820d07be04441d387fb0682214a064c20d06ba206a057c0af0a16031e3df805e815f02d41b4805f07c2043c3eb840f095e03040d7837c8133041408684ca80f3026403c85910be6144402f810f050217ac1498485081e12bc06081af04d5026604c805e8117022c107409983ee017c03c87bf0b1901e604c827f0a5601e43e685de80f309fc04c852b014617ac2f3850b04be02bc295805f0a1601e43a385eb05660a8415782a903f6158203cc12f068217ac44381a109ca094c0dc818b0b3e21141b2843f018e032420884490182102c03c42dd8372062c2cf843b108902be1c7830d07ae0df42568499075e0b74057812f821e017a057c30d06fa12cc23a88870342097c057812f04ee1772097c7f7049a092c097430d86d6167a13fc099078217aa129c05b00b2094a07dc20b041a222204cc30d078203ec1068099103613ba04cc0fb041a026440d852e8133026420784851099026607d836680f3026403c80c704fd04be097809886cf0444106826d011e028c06080b30a350c3628885f302220f7c14b82e1891a114c3c7805e850302cc2d140fb868203ec28885f302220f7c14b8485095e09ae1ef837d047f0dac2d140fb81f608fc1e084ee847f0d041ed8111052e121425783c10a5e0df41b5851a81f709ac1a080fb080608fa07dc7cd011e0f6c0758747007203ec28384c9071e045414b8483090e12643c283af0502039c07c805f06ea079427c84bf09fd03ee1ed8111052e121c3c28485095e023c07580390e8e0b8407380fb01f2017c275837503ca160425f85b885c30f6c0888297090612643e680d1061a0b8207dc11101d600e43a380fb07b6083407380f900be0e9c1be81e506ce09d42d584e1097e0dd42ba430d82220a0606887cd050208b42d6428181860f6c1d580d101fa0b7c3e78281045a16d2140c30d045a16a211fc7cd011e0f6c15982a100260abc154800b09ea157c088838f052e120c24c80eb075e0b7c0278567047e04642ad80e7042a030c1404419901a120a201c1fb00bd09ae1358752878307f402f439180c613e2170c3af07220e3c2d6428d86060c14129c5d50fba15ea116c1e500bd07be182876a82af1dc41138744828b03440eb40db8dfe19da045c21308ad017e0a2823d0b8e022c2e880630ae208342df805f01b6170c1fe816f0a46030c0858291090207bc1fc40db8b7e171c0a2808b0ba2018c2b88013055e08542dd826f08d2119c2d38479090208b429187c501a2036c0ab422d8f2e0f043a54145845a00e40a285cb09be018c2b887bb0b8d08b62e384df022a018c2b881450b960c143d882db0ed505160a2822c82df082c106828c828b137c2e3811504a6018c2b8814502de1f842e1416f81161744178806300260abc105820d074205ba0a2c4df022a018c2b8820b041a156401e87b30f22100c0a284670b4e16ec3ef425389be004c005804d0416022c2e882530b86018c2b885c7022a1f841164201822a01c2045c20105b6171c1ed808b0a46018c170857085ef00e4038416f82b605ba170c7cd0f62170c01c82f709be04543dd829705c2172a17bc2010116148c02482e50ab1080610085cb0116148c03185710f9a170c17086550b8d0b8624084670b7608b611d85be8403171c0318571060a0aea0f7c5970166140a045c3a90116220411d82008117022c10081ef047e172a100c5c702160f6c0318571041608342df82970902119c2dd85c3074207c42d3408b81be004c005820b009a022a0f7c0630ae21f2c11e84de80c708b4438806303de174429182a103e208042d38559098221bc344422d83de21c403185d10a4607c410085a7083215620f7c1ef10e208b412085ca845b1f742df821505c2018c29185c702160b6c15082af063a0c0c1f1829505f203bc24185a708ca0524393822c85c3018c29187dd0b7e21c42e3810b05c2156412085cb060612aa170c5c70fba16fc43886890b4e09042e5830307c603bc0f7c8330b85018e438811903de012403141ef90e209042ac87dd0b7e0a8415785cb03de0be4171820b04a6170c10a876683df1f742df85cb0ab20a84157820b041a174417b82e10ece07bc2d383a1042a170a444c507074213fa443c0b30b3d17be44385e707c617ba443c3dd07be17920d3c763034e1dba419c20b041a20ca438c7dd0b7e004c005820b10e201343e685c3042a1d92438c20b0f6d206e051826c8fbb0c643ee47df8742170a3eec20b00da08e207dc0fb01ee039a186c20b061a08e23e6c0d30fbd1ec6105808a8f231f343d8817888bf01b422f45c18b821efc2ed475985360a9c3c84255867209523a1c2df0ed51bfe0fe846a8cef11ac33b86fe882b06b420a428387aa0a0c198825a8597) (q (ReplayFast.packedGroup 6 0x16240f3855709ba171408a80c7060a016408f87af0ed6121c16d878505ee05c2084c109030214f2084c121023e034418580c7021206240e0850f09d217b42db810d060a07842b4816d82da0f920c4c121023e034418580c7099a152429c8113060a07840c685348213048408f80d10616062426685490a72044c1f080c7023e07840848534830307040c085c50a0217340b78595036b21340608484831f045c084c87502d600e4084418d82d60b6c251416f87ce0f8c2e440e181c20342085c18d0242047c068830b02de0344063811f02d60b6c178818f0a4217142e4810b03dd063e068811f02d60bc416d818f018e06d40c781e30a5106d608b81e30a5a06be18284a282df05bc2ab418f831a048408f80d10616155428e85af0216048408f80d10616031c0b582db05e207bc2d9418d8242047c068830b031e06342d2418f83da0574090811f01a20c2c0b78520831b0574090811f01a20c2c0b740d181a2057408f82fd0ce505b6227849d08a2101c063811f10ee05b41ba40d181a2062608e8140830314242e281110a01034629a80d1030206242f481e50b5d06260c08531023e03ec0b483e7022e031c01c818903ca1f4c26d4189818e1f4c27641818a6217142e783db023e05a406380390092137402c8179822a1e1c14b40d18a9a048408f81d701a214f40fe851282130b6c20440c7818e047408f8181018e0424121811d023e11f20b7c16f0a2a078c2aa416f83c207e428e41458aca17240f085b2821301b418c8188820f0d5c3d240c7820e153c2b781e103f615b40638582820f15bc0848517020e07f42c1410781c2041a084c1090ada041c2b7811f02d60bc40f28582820f15bc083858303fa079428b856d0213048408f8144820f15f42b78121023e0c2c2b681e30a2e13dc2b7810f01f6134c238857881f7012443a40e1823e051a063c121023e0c2a060c36b0166103c21e84af018221141be808f0fe9030e0ed81d705ae20da04cc37f070a0f52048c02d0985022e1918325065d017e1b982be80b703e407e80e6804307c4384401582160424083861c8027004c0fb81f50d09004e38781fd0cc1000e0638013000616340e085468017043c250883e8007031c02d8013004209ec2ee85db0a1602d404b800309ca0434060840f089a0f9402f4003802609ec2ed800b002a0684056850b012e024401085dd0566082c106823d0baa022c2ef83a1033a16c410b821901321d5c0c7818d000502660488219042e091c12480028123004c105820d0eb609841c4875c8117082c106849e80c70fb43d5405b8026016c0e0801304f6031c0058015015a004c10685db0712123a02dc01304f60084105820d09e2152c29b85430a82151c12080b306de0444267823b0a7e016c1488485090211cc21e83f9012206f42a283a1039e14ea02ec36f0121008613c80138026082c3b240138132018c010820b041a004c1d085b107be0a3c241839700ba0ff40b7851f0186042c11380e109fd01760108063041a082c00983a10b620f7c04c805d0b7a0e341a1808a81df0dac1be40138026018c11d80ef0a0a085407d40ef802608ec0bc80ef0b3608542cc41798bbe08542ea40ef80420dac04c83df051e02e424284af04ce0df2009c01300c6017c3df85b08027026400982b3054203bc1af817881df082c3db809900260a84157820d02f203bc13182f902ce06d41854179841a04be3b782610ed103be10580c98eda08943b240c5879e0ee204cc0130b81022e11284190ca9018e116808b0bd600841ef808b013214cc062823f019217641478481091a106c22983070b0a1e3c03140c98116026429980210bd60f7c062823f0fba16141478481083608ec18285f0818b082c106838d0726110c2f1408b8132022c10683fd004214ac1ef82e1051d02660f1805e8117022c04c82410bbe008402f83df09c602bc42d40998116031404c805e807b0454436803d0fa102663d4848108ee131c11d839307d600842cc836b01320bc40f0855a818b022c02f823b07d60acc15082af05521754137857b03c221f42b0409987be1ea4240841b06020c9a048c2450129022e04880210132022c3ee80c50bca17842bf84e70196016408a886d091a168420b850c818b026404587dd0bde0084062839301920c342bd828d09ca0f1c24980590f0a127423c8321097a08a4038810d0a15032606583930fba17bc010820b051e123424480c909220c04182823909aa015c08a856b082e13e2064c36b0ad60fec26c40c58bbe15dc2718305022a1eec115876a813308bc1214091847a022c048809906060c1c2bf40998bde008404c85df0bc215dc42884810912104c062849103a205e2062c36b0b350246031823d011617bc04880990f26177a057c48d08a61e3a04cc0ef00420c343e3409187860c0c2f285e1022e032c3e7408b8bde00842ea85d70ba60e4c2cc828f06d6122424883050ae61efc03140798e9209843a6405d8416083414240138026008606385e68027004c12f808a802702bc064802109f6142c25c84ef099200ec26484ef00ba121c3c2810b05660a8400982af0552002c026807909ea017c1ba81e309f21f0427f40798f6607e41c8405d87be1d2a010c0c900f220cc0108527020a017424088330526177a02ec079106603240108527015e11bc3fb88330bbe) (ReplayFast.packedGroup 6 0x21620efc7bf05760d3a0ecc63d03f61c0a0e8c1df0c9d0696009802103b2123a09dc0eb10f2004a02ac1d100aa0cfa06dc2390485032e0d283608043008423580db019504e609c813b003a08e2010c0db004211aa101c0670471079e3df8203041e0db4223406780ce079a162c62505890c161ae865e858b199416287bf0ed60c1436986db03d21962197c459037103161e580c4835f09f440c82b705d60d341d98243065e06ba1b3c2b705d60ec41a682430302094a10cc43903a1001e003821886cb06c400d42bf86ae1efc1b241af83a2060415f41138c2e1c0436a870d022606ba1a7c72d0c8e02e438a428385ee09e412ac39904a901e6047834f007601e42318282869f0d3c3df81e30c350d3e30e834f0bed0cc6198843486331e0439581df0e4507760ee831903ee077c392433987960cba0ffc7290d0607f439c41dd83fe1c120ecc1dd094e07640eb833901a90d9631580b90d290d5e34b862d0d5a1a84059800a869f02e430c434b800a0fca1a3c1b10687087c2474337894e077422a40ed81da1052197c3cf07a6094a01ac2cd006909161228362856b090c15a845e843f087c40442b5859a08d415a423f81ca08fa196c6910c9a078c349432983ba126c25b42e190120e94253428384e20a0a160c03705c1084619482c0820f041c1084293852620ea195c6030f7e1812018c031020107ae349869903d61a9a194c427092d0c8608d885f00990a3e04d812083e707cc147864903c6190a0f8c67503e10c4e042819a85030294140419d810a0672124c81901120d6413b834f04910c4617a8873033d08261f282090ec21cea0ffc6fb03ca1c420f8c3110e3e07c439a4013802607fc38042ad86260ab439581f10e310c36441830d100d0c6638d81eb0e5d0c4e15681fd03c61c8a188c6750cfd0c3614f81ee8613010404281b8860f1a7c3df86a88607021400b42ff850a0bea17ec46301590be623081d302d108ae3b6822b0e810b5e38587bf0e010a7614e808885a70b5c1698098834b0e1c0d242f787d20ee2170c18305a90b6616c815b10fe1fa216ec1d3103e067a16ac7e910fe1f9a0c2c0fd03090ab6337868503ca19e2142c2b707660a1205bc0b708710a9612c848e84630a6c15241bd855a08c20d2c381059206f2000c1a500010b1e08781ae81df0f84077414d807a053206bc03d01f5000e16c80d7000507fe39581ff0cf10ad606b810085670ad415942c5858a0b1c38281e90e350b1e33181f50df50b1633d86630ce10ad634381fd03c61a72159c65310ce194213fc27f0371008601086f68197032c33642b18fce1eb422d42af8066056a129c25307a9073e1f681ce84bb09740cf418f807e011400b40bd817a063a154c7bf0da10a8e04d80a1002d0a860ca81c281af035c01a42978d361a7c0f286aa85270b5c1ea428f83e618a20b7c32f066e06e20b1c16302dd0a361398260851302cc4058772850b0b2417c40538032014a12ec3d50f1a0972140c09f002d063e01f818e84ff2024136426f87d60c9a126c00d049909ae198843084cf10e441842659026066a130c07500e6040212ec39f01f5094e3de837701f5094608885f6835306a4128424f810e10c20acc159055a067a126c011017d092e0e2815387060e2c1ea40c38056030c0a9424986f20b220c4c03d07d6062419342478326005a0c6c7b90589042e0c6810a848b0ecc197423f90be013a116c055076908a63fc87e6844f0cdc0cd4225835606b43aa421f83ba129a10cc0110159085e110821f05aa0a2210ac17f0df90836198825c8417107c1fa82c083f702d43fe41f9855a0a7c17c4191800a208a096c7db012a0cb40c8812c83e718fc31081e50c4502561b7809480030cac1d682c7068e12942178437000107be0ee819e83db0f6416f880283cf01ac00b41e18096010c08440538052014a083c42d02590176083805c8007000c3f941db80061c820e8c00310d1073e0018758837b000c1a541a980060e7206bc00301ad063e001879c819f000c067418d80060dc2034c00300d1011e00180468313000c1db418180060c420b8c003108505b600187d8829b000c0a6414780060c4a020c0030081051600183088243000c1df410b80061e8a02ac00300a9042600182fe802f000c00b40fb80060ad2079c11708e1038608b832881a30f9c41e40cb83be1a0201ec0cb105600f2065c0d1063a032c15182b1023e0be433940d1807a032c090811f01a20c2c1208144819700f407d810a807b04240b68147007a07840ef81710196038408980c700b214d42a881c109e615a41f0820908a203cc059855282e305b401e81df03c2051c08980d102120fac0b887990f4e0bc41a085350aa207042b487bf096a16720b8c0e10ab900f60a3816d0212031c29e85c501c2155c0f38589038200f42e6414782da0344084811f09ba07840a384d082db048408f80d1061605b42db81090b4a03842aa81f30b0e070429c416d8242047c068830b02da13f20b7c15f0e7d05b6090811f01a20c2c0b683e10b4905b6090811f01a20c2c2c98121023e034418584db021a1694104844d035203042c3410982e204240b781710212048408f80d10616031c26d85b30b0e044c18281f302da15520b7c0c7023e07840ef858b09ae15442c7816f031d05c608485c90242047c068830b0b4a)))) (q (q (ReplayFast.packedGroup 6 0x19ac38981fd0e2d006e01e8169029e006a04fc07f026e00dc0dc8809091e0ab203fc0ed026e09f40a080370372040c17482ef00fe0b842b18325087101fe07582ef05d200f4089405f83c209d201bc137006e028c02f84c30052009c38e811b04ee213a02fc037026e028c04f8269014a017c3fc80a680bf05a408d8103007a20bc174814100fe0abc3f38831050e0c9405b403781da071c0818137028208ec02f803702d1027604e8120826f03b40e2410381da00c207ec2f1000503e6099846081db0dec0ae82c281bb00cc16e400182c2000206cc2ab039d006e0dc801b048d024e35a87bf0d6d00c601881c681130b3c06c81548063090c049800305f600f401880090032216441a82028063000c0e28243012608c407c8141036204ac02a813f001a0d2c3f681630061015602a887f0fc500c6312811b0126023c0e2800305f60b6c01e80a504ee027c0338859047200c443f87e301ba0cac0768289011103e600181c50486024c04782fb03621fac0a087e302aa058c118812b01ba1edc166877d1062040c07682890c661efc31a40ed8d8a1efc36340b982be1d7a049c1c5034221e440a403180620934441408d8c621b0c35c8093017100d6046848e806300d4018888281bb0374303405d8d761afc35e86c100ba1ae206ec0dd0d9e03cc36840dd8e761efc39840a7814e1eda03fc14b00fd03460a0817f10c1032e0d887d4811302241ee817b0c7218dc0f1861e818b097c0cf40bb835a068c0ab40a78fd205a2044c6270c82191a03fc131002d01f608881b480f303b4247405585321fa422f401d823e04cc0bf810a800700740b38003047a00de24d87b6801f097c0ae845c8007000c01b805500f209e413d800f06020b6c0e1830707120afc04782a5014d003e13d838905b605040e08861000a003c0de80ad033601fa03cc079105e00dc00e81670282200411987b680f3071c02a8037003a000c0b38141100208cc0de807907a609f44308865001e09d425b825a80f30504230800d10c10156425803780060074167815d05b6015401b8359037a02243f480790fce0b640e580dd074a054c1f7878b038e1e0c12583790282068413b8831023621e406f81e70c961ca437582c70e6d01e600e805500060b3c0448037100e05240c18079027a01f40ee87bf03d501f60dc808f057d01e600e8055006e060c3f48003059e02240de8359023e04c403c827b04ee197c14083ef06f20b2c1ea4079803a015401b8183026204ac0a48243046a000c1678089037a059c03c8199038a09e409d81dd011e03443df81a703b101e60e083ef04fa01f4156811b10f207c433e81f300f21efc220866880fb01f407540a184b20cc40dc4003803a000c02a88470fd20e641254055803a059c3db4003803a047c0018389032e00be0a081c68007090c02a82f3003a0b3c0b3802f108e1fa410d82350732054c0e381530fd2047c0a0827d04a60f2c05087e705b2074c0d882b1003604d400140a1826204cc0a680bb03520d940b6402f84860bcc167816705b6117c0508307005e036c1808315014e06c42b1848e814f06e404781df06ad00be08f80fd005e118421981930362006c03340a18282070413e885908be059c11c80fd01f203fc017883108c20af41cd843304ea0a2c253407d813602840b64055803a0c1432f8055028220ba02ac24305e6059c08f8055003603ac0dc811b105e01f406280a7005e019c0c98460814f090c04280db072a029a062c11f030221940ca8706814f047c3f4821b00060be43bb407d823e05f4098814b06050156179811f0362029404f826900ce2164062823900aa1fa410d8017026e0b6202fc019051e1974026401d803a12e403e401d814e00740a0805f00fa00f41ac81bd01960adc0d98089098a21bc24a80db00b60aca065c82f033e0c1a053c01d011e050415f401d80be01f40b480a706b2090c14c884107de092409f81b9001a003c00e871d061a0c4406d83d10fdd029e0b4807d051e029a02fc07d0972032c03e8139028200f402f882f060e067c1c481ae80bf0bcc01e81b70362028c0e38859018a017c1418054827305a441080cb028201f401e8139105e0c1c0cf83b3069a0d9c2188262833f0d0c0dc41398486208401e8019036e0244033885901b5032e0ae882b02d201f406587c5007a065c12182990271065e1d883b3069a086209cc28f05d60bcc01e81b910120ff43ca8139038209b413e811383c20ce413a40cb80fa05a438e8821014e00f4121829901960e241d9835d06ce09f2065c1b9027e2184153819f03de10343ca80fd01b5029e410871d003210a41908277017d01f61078169014e01240cb835900fa0b6c1ac81bd007a032c12182990cbe099403fc415022501f6024804b007a0484072807f00fa003c15a8830832f05a405381a50f8a01241218299032e199c024841505b6197c089c879022506960b480a700920484072808300fa027423182f3048608dc0d28389048906960ae80c504ea09f41bd82c2814f05a40e4803d01960084053865f0349029e00c80a7105201fc0eb40cb837a0d64065829c839307ec0a081c904f605040e4838901560aec19b82c5891e0c1a15dc30b082a0cb20fdc1fb057607141c4819707360bda15dc1fb06160b6c16241fb853207ec121420f8282070a0fdc4b10cce) (q (ReplayFast.packedGroup 6 0x20c017405f807a017a035c0f700d50046024801080cb03fc032406b81fe01d2032c0f70159018e35787bf0d49012e025809d051e039417e401184820042012c0250f5d017605a800a806b00d40dc4011802e0bea006c10510a9002612080650012018c13d805d00a20cec1e4801103822124006838910f21fbc05d405d80ba0024032833b01a205aa02ec24101da0642020c79f042d00260e1800902ba06841bd831d031a048a004c241001201440c8806507da08ec1c4838304f209ec05f807f01b20c9c1e4879b0976095c03282d107da00f411681c1091e01040b88326808301041508296808300f40a2825c8047126c0b58834803b0cb400e865103d21a6200ec1f503a1006e0ba80c7028d005e00d8011802e0c141dd826f002e199c00b835506b60ccc02e801d00d601041a080110752037c01187e51009008e011808b00f901ae00b81b30fd5017600b835b06aa0eec008801d066606dc3f5867300b60c5c06d4041802e06dc0754031835600c200ec01701fa00740b587e907760e6404c81c5036e06cc02d82d5016e071a00ec017003a06dc0e28389002d007607e8085008605ac02083e9003a1f0c00b82d306920d4402e848b00b6061a00ec017007a0b4c0ed835107d203f421c87c30f6a0074050404181fa05ac0428043002e0044017806b038a06cc3f581c70486010403680b6808308540448041047101ae07e81890389010603582428037004400340178022001c1de40118972004400b801106a60712008c04100e6012408c824100ee101400881f9033a02f417f83810035004600883bc817b105443c86bd10f61c02008c04100920464202807300ee07141a4801101a6033412d82630d9100460208073023201dc073400d801a0042041c0190106130c090804e81770c6438086f903ca1c3a05cc6e10f7e1baa055c4b9015502de1ad834d029902ae0e28389004d01de17e801900ed02a642287f501dd02861aa81c2801f090400787fe80fb06ac103404d809a11ec028405d823e01f201bc05d006d027e09681be811b1e3c1044029822211fa013c0130385000e00182fa8047008c092878905860844086841d07ba10ac109400d811a0034013802904ee0144072884e811b00640274001825e0002045c763039a1d7a044c42502b5005e13d8016810f0194001408581fa05ca03ec1470df901c60388201006d01e6056810080eb00f405e877e80df0f4c42c828507750196120800680a70f7c03e402185ca0082022c6a30f7e1ab200bc1c70027004c00b8041823203d4074401380820704009827b0155010625c81c4802f004c039807508c600f400c81410082014c3bb8017031e213c13b8774808301cc03a8463003201bc02480a904be0ffa019c29b053e0992010c2e30e65004e25c80210026090417d81c505ee09ec13c80888043004c1208002803f0aa43674013803e004c0e081a1011a01d403981b9102a097c062848f04fa00cc146401f811a004c03a80730282047400f81310611007e009808d00ea01cc0a0811d02d606e40428065003e0102009c1c50716023403a80730282004c022811d048208f413c827b004204c406788848043022c20a8815010e123a009c1c5002602340a084210fe20e2c1c18241047a01e413c8673017e027c1304013811a07141c1838b02d6012403a80730282090411e827904f620041de802100261e2c106848e811b0594415407984f6023403c80a0815b09cc12740a78eda0eb43b740a584c6205204fc801013d0286365865703ea1af204fc3d503aa0a4a043c087049e0c6c1354033806602140e9815881170214189831b044d0196080808501b901760708064806f038401b810d0c39011e35682df0d6100063b7876d0ec600043af403781c20194322403183461d3a00dc2b7006d001e0038389008e0712003c01b0062011c02e838301160fa4164827b001e21643d380ab000e088c008877b01b5022e13c827b001e0bdc044c39b04aa123c364403180ba00c2023c01b011206dc02e8047069a0ec41d982b7001e00f404f82cf059a090c14c808b01d6064442e8140813f03ec21c81408113011c02e81c10061006e02e801a80cb0454128405d801e011c04f806505da0b9c1c1838904f200f413d83ed0476070419183f702820f54085833507320954099821d01120294008816301760172008c00900210196007883907e2027c1c48279008e09ec1f6823b03820c8c0a080650f6e002400880a0814b123c20a88148143089c218848f082a0b5a04fc1c5063a06841058126811701443db406580ca0b34407822080ff014400c823e808f071c1c481c3038e01fc1f48047001e0dec1dc839b011606c412187e3011202e4161408b838e09e41f4827b10b20284162407f8036011e0e181c704f20fb413d830706460284097403783f20d8a00dc00f05f5004600c80ac801f03f400180110712004400782b701160d7a008c0ed00220bc40184011802220bc00d4011826e00dc0a0801b04ee06e4081807f04760044194832e802300f4192832302de0bd40238011104203e203fc1370282040c177803d04fe1d440238145057a0c943c5832e803703b40e38137006e06e40c5810305d20bbc076803d028204ac13e833900fe189404f8195008e04d400d8167043e0d1c13a80b103fe0a44242843d0376) (ReplayFast.packedGroup 5 0x7e01180270106007c14a848507b6012400a80c100cd009e0fb805e8047009c37380f30045009e01d87bf004d00ee08a802b01060d141e2874280571efc015402d84f602e2012c68f0f7e0076350862b004a007400b8650804b002c117802d000201ac3d78487093a1a9c0f6810708821a5200ec02501be0074016869500a618aa012c003007605ac01d815d00d600040a480250d1900ee007868a805b018c016807f0d4d00b60018045000100ae373863900a61b5a00ac02b007600fc00a802d008602bc14a403b8076005c02a403b800601140164021807605e2007c0030eda0b94007876d009a0082007c04d00a21efc007404d8006005c0ae804c80a30b8c3b6404d80a20592025c09700b9011616f876c800300040224047800201ca020c001008d00e6000808c80430004010402f80020fba016c00100d9009e00086e48047000437a401f800200ba00cc0010ddd003e000873c801700040134009810e0064001801f019200b4038800903060394071816b00460b04007823504d20cf403c4009805a01d40388041046a012a000c087063a0004028815d0421000600180870012000411d805b007201f402684bb09360214339830f00150136043823b00060222000c00100320132044c7a10191021e001822a810b000c0b54083838a0dec408407f8712000c1de401387a6004a03ec0030791008e40b802280f701bc080407782fa053200fc0ab003d0136055804c801702ac00540238156008a03ac0ab010501ce05587e4806f02ac01b40718156024200ac0ab002900f601e818080a302ac028406f8156046a036c0ab0bf501ae055860080d302ac2ff406781561822030c0ab0c29017e055860a80b302ac3074055815617f2027c0ab0c1901260558612808702ac2fc403f815617d2017c0ab0c2100ae05585f6804f02ac121401f906a0322009c3cb04e209aa003c10f01661f240544003800e000c25c80268007021c333800307620904037809905fe06840db835d04fa09c405240038482000a008c7db012a01ec04f400f84521fa2005c0370656007c049805900e21e14243844f10da209436640018002003c005800904f9002e007800104fa00ac039802b0712004c0718011077a039404781010162029c31786b300161a9a015c0ed00020064027824d00fd00460088006801f028c32f400184ee20b401e80e3000201ac01f80610546009a000c00f0032032c0158007105a038c061807f04e60002015c0190196003c01e80e301ca09e40e28069020204240158055061e090a007c04901ca038c01e81e10202006413c802f00be071404d800f00ce090a017c0490086))) (q (ReplayFast.packedGroup 4 0x1de2005c00f08b9001e0008003036606840078129084611140a082b9002220540e0800f036206cc0d0848f006a087c19e806510120b8406a80130286072c0038017005e002c01e83d4800f00dc095800700de01ec1338057005e05dc1d4800d0409004612f8814801b104c22580388003003400e810f0022000414a848d08a60f9400e401180060044020876c802301fc0e3400d803a1efc3164007801a004400f80250382001c31c80070106007c36b80b310ae00b2008c00d000e0084374400d8dc6001e00a8011001a00640138863089a12bc21e840f0046001c36c402380520044006865b0022020c0fb8022805307d40414027801a1bc2011c01700761bca00ac0110c760036006803a802309ec05c8019002209e40118083002a18ec02586ec80470704012401581e60062008c07f00c2016401181cb04f200540278029090a11cc21e81f70022019a00cc7bf0031008e013802303ca00ec01281c110d5008e011802b00761b72015c023001a1b72011c02300fe1b7a011c02500460704041402383ee1b6a010c07f001b00ac04187bf004600fc1ef8639109a121420780170cb200340788020807f1efc373403b803e009e3df86e88047008c041805f004e07d40344027803e005c03040238092019c0298014803f008c00f811700bd) (q (ReplayFast.packedGroup 2 0x1db400081a1063e049a000c083001200c400086670002001c0414001800200140a08003036604cc15c800b032a035c00d8151030a0e8a005c005008e00140d98003057205040e081b108f605ac10a807702de0ef40174005800a0002003c00904490016003800b0282097c0418033103a089404087d5000a) (ReplayFast.packedGroup 0 0x6)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12880 : (runProg 6 (evenMask 217) (s12880,get4 s12880 0) p12880).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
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
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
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
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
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
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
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
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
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
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z6385 := (m.poolC false [23, 45] [30] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  intro h24 h28 h38 h40 h46 h76 h82 h88 h91 h94 h96 h100 h102 h108 h110 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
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
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R (R (R (R Z6385 u24 24) u46 46) u88 88) u110 110)
  have u95 := (R (R (R (R Z6386 u24 24) u46 46) u88 88) u110 110)
  have u47 := (R (R (R (R Z6387 u24 24) u46 46) u88 88) u110 110)
  have u111 := (R (R (R (R Z6388 u24 24) u46 46) u88 88) u110 110)
  have u18 := (R (R (R (R (R Z7211 u24 24) u46 46) u82 82) u88 88) u110 110)
  have u92 := (R (R (R (R (R Z7508 u24 24) u28 28) u46 46) u88 88) u110 110)
  have u30 := (R (R (R (R (R Z7518 u24 24) u46 46) u88 88) u94 94) u110 110)
  have u104 := (R (R (R (R (R Z7548 u24 24) u40 40) u46 46) u88 88) u110 110)
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u4 := (R (R (R (R (R Z6802 u24 24) u46 46) u68 68) u88 88) u110 110)
  have u34 := (R (R (R (R (R Z7527 u24 24) u46 46) u88 88) u98 98) u110 110)
  have u35 := (R (R (R (R (R Z7535 u24 24) u46 46) u88 88) u99 99) u110 110)
  have u52 := (R (R (R (R (R Z7561 u24 24) u46 46) u88 88) u110 110) u116 116)
  have u2 := (R u18 (R u4 (R u1 Z38 1) 4) 18)
  have u3 := (R u35 (R u4 (R u1 Z92 1) 4) 35)
  have u20 := (R u52 (R u18 (R u4 Z986 4) 18) 52)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u50 := (R u52 (R u49 (R u34 Z2544 34) 49) 52)
  have u51 := (R u52 (R u49 (R u35 Z2597 35) 49) 52)
  have good : Claims4 f s12880 := ⟨⟨⟨⟨⟨(R u1 Z12 1),(R u30 Z1520 30),Z3357,(R (R Z4773 u20 20) u96 96)⟩,⟨(R u65 Z440 65),(R (R Z2319 u46 46) u47 47),Z3758,(R Z5147 u96 96)⟩,⟨(R (R (R u79 Z757 79) u95 95) u111 111),Z2806,(R (R Z4078 u76 76) u96 96),(R Z5535 u96 96)⟩,⟨(R (R Z1176 u88 88) u95 95),(R u92 Z3101 92),Z4364,(R (R Z1176 u88 88) u95 95)⟩⟩,⟨⟨(R (R (R u4 (R (R Z164 u2 2) u3 3) 4) u20 20) u36 36),(R Z1920 u102 102),Z3491,(R Z4909 u76 76)⟩,⟨Z502,(R u113 Z2528 113),Z3831,(R (R (R Z5264 u20 20) u96 96) u112 112)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z2883 u24 24) u40 40),(R Z4146 u96 96),(R Z5662 u96 96)⟩,⟨Z1288,(R u127 Z3164 127),(R Z4460 u91 91),Z1288⟩⟩,⟨⟨Z276,(R u104 (R u100 Z2075 100) 104),Z3579,(R Z4999 u76 76)⟩,⟨(R (R Z588 u28 28) u44 44),(R u52 (R (R (R (R Z2670 u20 20) u36 36) u50 50) u51 51) 52),Z3881,Z5335⟩,⟨(R (R (R (R Z1019 u68 68) u82 82) u88 88) u116 116),Z2965,(R Z4228 u20 20),(R (R (R (R Z6955 u24 24) u46 46) u88 88) u110 110)⟩,⟨(R u92 Z1435 92),(R u63 Z3232 63),(R Z4528 u96 96),(R u92 Z1435 92)⟩⟩,⟨⟨(R u79 Z331 79),(R u34 Z2144 34),Z3647,Z5108⟩,⟨(R Z693 u46 46),Z2768,Z4028,(R Z5457 u96 96)⟩,⟨(R u30 Z1085 30),Z3013,(R Z4298 u112 112),(R (R Z7409 u24 24) u88 88)⟩,⟨(R u30 Z1502 30),(R u63 Z3271 63),Z4700,(R u30 Z1502 30)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R (R (R Z1631 u24 24) u28 28) u31 31),Z3399,(R Z4800 u91 91)⟩,⟨(R u65 Z449 65),(R (R Z2344 u110 110) u111 111),Z3762,Z5192⟩,⟨(R u15 Z761 15),(R u127 Z2834 127),(R (R Z4106 u76 76) u112 112),(R Z5541 u96 96)⟩,⟨(R Z1181 u95 95),(R u108 (R u92 Z3113 92) 108),(R Z4378 u96 96),(R Z1181 u95 95)⟩⟩,⟨⟨(R u65 Z225 65),(R u38 Z1934 38),Z3500,(R Z4920 u76 76)⟩,⟨(R Z507 u76 76),(R u113 Z2532 113),Z3848,(R (R Z5294 u20 20) u112 112)⟩,⟨(R (R u18 (R (R Z889 u2 2) u17 17) 18) u50 50),(R u49 Z2920 49),(R Z4174 u112 112),(R (R Z5734 u96 96) u112 112)⟩,⟨Z1298,Z3177,Z4484,Z1298⟩⟩,⟨⟨Z287,Z2087,Z3613,(R (R Z5011 u76 76) u96 96)⟩,⟨(R u15 Z633 15),(R u113 Z2727 113),(R Z3976 u76 76),Z5356⟩,⟨Z1051,Z2992,(R Z4242 u20 20),(R (R Z7023 u46 46) u110 110)⟩,⟨(R (R u92 (R Z1446 u76 76) 92) u96 96),(R u127 Z3248 127),(R Z4542 u96 96),(R (R u92 (R Z1446 u76 76) 92) u96 96)⟩⟩,⟨⟨(R u79 Z343 79),(R u108 Z2166 108),Z3682,(R (R Z5116 u91 91) u96 96)⟩,⟨(R (R Z721 u94 94) u110 110),Z2783,Z4042,(R Z5463 u96 96)⟩,⟨(R (R (R Z1123 u82 82) u88 88) u94 94),(R u63 Z3024 63),Z4306,(R (R (R (R Z7553 u24 24) u46 46) u88 88) u110 110)⟩,⟨(R u30 Z1506 30),(R u127 Z3291 127),(R Z4718 u112 112),(R u30 Z1506 30)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R u35 (R (R Z1788 u3 3) u33 33) 35) u36 36) u51 51),Z3437,Z4810⟩,⟨Z460,(R (R (R (R Z2476 u40 40) u44 44) u46 46) u47 47),Z3773,(R Z5223 u20 20)⟩,⟨(R u15 Z765 15),(R u127 Z2846 127),(R Z4120 u76 76),(R Z5583 u112 112)⟩,⟨(R Z1260 u17 17),(R u63 Z3128 63),Z4420,(R Z1260 u17 17)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z2001 u40 40) u47 47),Z3521,(R Z4938 u76 76)⟩,⟨Z512,(R u113 Z2536 113),Z3861,(R (R Z5309 u20 20) u112 112)⟩,⟨Z949,(R u113 Z2943 113),Z4186,(R Z5750 u96 96)⟩,⟨(R u92 Z1317 92),Z3208,(R Z4500 u112 112),(R u92 Z1317 92)⟩⟩,⟨⟨(R Z297 u102 102),Z2121,Z3618,(R (R Z5062 u20 20) u96 96)⟩,⟨(R u79 Z647 79),(R u113 Z2738 113),Z3986,(R Z5413 u112 112)⟩,⟨Z1064,Z3002,Z4258,(R (R Z7089 u24 24) u88 88)⟩,⟨(R u30 Z1456 30),(R u127 Z3254 127),(R Z4552 u96 96),(R u30 Z1456 30)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R u108 Z2218 108),Z3718,(R Z5134 u112 112)⟩,⟨(R u15 Z735 15),Z2794,(R (R Z4056 u20 20) u76 76),(R Z5504 u112 112)⟩,⟨(R (R Z1127 u82 82) u94 94),(R u127 Z3045 127),(R Z4328 u96 96),Z7611⟩,⟨(R u30 Z1510 30),Z3317,Z4728,(R u30 Z1510 30)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u38 Z1875 38),Z3465,(R (R Z4827 u91 91) u96 96)⟩,⟨(R Z484 u2 2),(R (R (R u49 (R (R Z2524 u17 17) u33 33) 49) u50 50) u51 51),Z3823,(R (R Z5247 u20 20) u96 96)⟩,⟨(R u79 Z786 79),(R u127 Z2852 127),Z4132,(R Z5656 u96 96)⟩,⟨(R Z1283 u91 91),(R u127 Z3153 127),(R Z4440 u91 91),(R Z1283 u91 91)⟩⟩,⟨⟨Z247,(R (R Z2029 u99 99) u111 111),Z3555,(R (R Z4955 u76 76) u96 96)⟩,⟨(R u15 Z531 15),(R (R (R Z2593 u82 82) u98 98) u116 116),Z3868,(R Z5327 u91 91)⟩,⟨(R Z964 u91 91),(R u113 Z2955 113),(R Z4206 u20 20),(R Z5849 u112 112)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z3226 u94 94) u110 110),Z4508,(R (R Z1339 u82 82) u94 94)⟩⟩,⟨⟨(R u15 Z308 15),Z2133,Z3633,(R Z5091 u96 96)⟩,⟨(R u79 Z658 79),(R u113 Z2745 113),(R Z4000 u91 91),(R (R Z5439 u91 91) u112 112)⟩,⟨Z1074,Z3006,(R Z4272 u96 96),Z7106⟩,⟨(R (R Z1495 u94 94) u95 95),(R u63 Z3266 63),Z4648,(R (R Z1495 u94 94) u95 95)⟩⟩,⟨⟨(R u1 Z415 1),(R u108 (R u100 Z2276 100) 108),Z3735,(R Z5141 u96 96)⟩,⟨(R u79 Z744 79),(R Z2802 u102 102),(R Z4064 u76 76),Z5525⟩,⟨(R (R Z1153 u24 24) u31 31),(R Z3068 u91 91),(R Z4354 u112 112),(R (R Z1153 u24 24) u31 31)⟩,⟨(R u30 Z1514 30),Z3325,(R (R Z4747 u76 76) u112 112),(R u30 Z1514 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u17 17) u33 33),(R u30 Z1521 30),Z3392,(R Z4788 u96 96)⟩,⟨(R u65 Z441 65),Z2338,Z3759,(R Z5174 u112 112)⟩,⟨Z758,(R u63 Z2814 63),(R (R Z4080 u76 76) u96 96),(R Z5536 u96 96)⟩,⟨(R (R Z1177 u88 88) u95 95),(R u108 (R u92 Z3107 92) 108),Z4366,(R (R Z1177 u88 88) u95 95)⟩⟩,⟨⟨(R (R (R u4 (R (R Z165 u2 2) u3 3) 4) u20 20) u36 36),(R Z1922 u102 102),Z3493,(R (R Z4910 u76 76) u96 96)⟩,⟨Z504,(R u113 Z2529 113),Z3832,(R (R Z5265 u20 20) u96 96)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u20 20) u50 50),(R u104 Z2888 104),(R Z4148 u96 96),Z5692⟩,⟨(R u30 (R u18 Z1293 18) 30),(R u127 Z3165 127),(R Z4468 u91 91),(R u30 (R u18 Z1293 18) 30)⟩⟩,⟨⟨Z281,(R (R u104 (R Z2080 u102 102) 104) u112 112),Z3601,(R Z5001 u76 76)⟩,⟨Z618,(R u52 (R (R (R (R Z2671 u20 20) u36 36) u50 50) u51 51) 52),Z3882,(R Z5336 u112 112)⟩,⟨Z1023,Z2977,(R Z4232 u20 20),(R (R Z6957 u24 24) u88 88)⟩,⟨(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96),(R u63 Z3238 63),(R Z4536 u96 96),(R (R u92 (R (R Z1441 u76 76) u91 91) 92) u96 96)⟩⟩,⟨⟨(R u79 Z334 79),(R u34 Z2145 34),Z3649,(R Z5111 u112 112)⟩,⟨Z702,(R u38 Z2769 38),Z4032,(R (R Z5460 u96 96) u112 112)⟩,⟨(R u30 (R u18 Z1093 18) 30),Z3015,(R Z4300 u112 112),(R (R (R (R Z7497 u24 24) u46 46) u88 88) u110 110)⟩,⟨(R u30 Z1503 30),(R u63 Z3272 63),Z4708,(R u30 Z1503 30)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u113 (R u65 Z1704 65) 113),Z3412,(R Z4802 u96 96)⟩,⟨(R u65 Z450 65),(R (R Z2345 u110 110) u111 111),Z3763,(R (R Z5197 u20 20) u96 96)⟩,⟨(R u15 Z762 15),(R u127 Z2837 127),(R (R Z4108 u76 76) u112 112),(R Z5568 u112 112)⟩,⟨Z1235,(R u108 (R u92 Z3116 92) 108),(R Z4406 u112 112),Z1235⟩⟩,⟨⟨(R u65 Z226 65),(R u38 (R u34 Z1943 34) 38),Z3501,(R (R (R Z4926 u20 20) u76 76) u96 96)⟩,⟨(R Z508 u76 76),(R u113 Z2533 113),Z3854,(R Z5297 u20 20)⟩,⟨Z917,(R u49 Z2921 49),(R Z4176 u112 112),(R Z5737 u96 96)⟩,⟨(R u30 (R u18 Z1305 18) 30),(R u30 Z3186 30),Z4492,(R u30 (R u18 Z1305 18) 30)⟩⟩,⟨⟨Z290,Z2095,Z3614,(R (R Z5038 u76 76) u112 112)⟩,⟨(R u15 Z634 15),(R u113 Z2731 113),Z3980,(R Z5366 u96 96)⟩,⟨Z1052,Z2994,(R Z4244 u20 20),(R (R Z7032 u46 46) u110 110)⟩,⟨Z1447,(R u127 Z3249 127),(R Z4544 u96 96),Z1447⟩⟩,⟨⟨(R u79 Z344 79),(R u108 Z2178 108),Z3684,(R Z5120 u91 91)⟩,⟨(R (R Z722 u94 94) u110 110),Z2788,Z4044,(R Z5490 u112 112)⟩,⟨(R (R (R Z1124 u82 82) u88 88) u94 94),(R u63 Z3025 63),(R Z4320 u91 91),(R (R Z7556 u24 24) u88 88)⟩,⟨(R u30 Z1507 30),(R u127 Z3292 127),(R Z4720 u112 112),(R u30 Z1507 30)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R u35 (R (R Z1789 u3 3) u33 33) 35) u36 36) u51 51),Z3452,Z4811⟩,⟨Z471,(R (R (R Z2477 u44 44) u46 46) u47 47),Z3774,(R (R Z5224 u20 20) u96 96)⟩,⟨(R u15 Z766 15),(R u127 Z2847 127),(R Z4122 u20 20),(R (R Z5601 u91 91) u96 96)⟩,⟨Z1267,(R u63 Z3140 63),(R Z4422 u91 91),Z1267⟩⟩,⟨⟨(R u65 Z237 65),(R u104 Z2006 104),Z3524,(R (R Z4941 u76 76) u96 96)⟩,⟨(R u15 Z518 15),(R u113 Z2537 113),Z3863,(R Z5311 u20 20)⟩,⟨Z950,(R u113 Z2947 113),Z4188,(R Z5751 u96 96)⟩,⟨(R u92 Z1318 92),Z3214,Z4502,(R u92 Z1318 92)⟩⟩,⟨⟨(R Z298 u102 102),Z2125,Z3619,(R Z5072 u20 20)⟩,⟨(R u79 Z648 79),(R u113 Z2739 113),Z3990,(R Z5420 u96 96)⟩,⟨Z1070,Z3003,(R Z4262 u91 91),(R (R (R (R Z7091 u24 24) u46 46) u88 88) u110 110)⟩,⟨Z1490,(R u127 Z3257 127),Z4632,Z1490⟩⟩,⟨⟨(R u104 Z383 104),(R u108 Z2219 108),Z3719,Z5135⟩,⟨(R (R (R u15 Z741 15) u31 31) u47 47),Z2797,(R Z4058 u76 76),(R Z5505 u112 112)⟩,⟨(R (R (R Z1128 u82 82) u88 88) u94 94),(R u127 Z3049 127),Z4340,(R (R Z7813 u46 46) u110 110)⟩,⟨(R u30 Z1511 30),Z3318,Z4732,(R u30 Z1511 30)⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u82 82) u98 98),Z1912,Z3467,(R Z4845 u112 112)⟩,⟨Z491,(R u113 Z2525 113),Z3826,(R Z5251 u20 20)⟩,⟨(R (R (R Z810 u76 76) u96 96) u112 112),Z2855,(R Z4140 u91 91),(R (R Z5659 u96 96) u112 112)⟩,⟨(R Z1285 u91 91),(R u127 Z3154 127),(R Z4452 u91 91),(R Z1285 u91 91)⟩⟩,⟨⟨(R u38 Z262 38),(R u104 (R u100 Z2062 100) 104),Z3572,(R (R Z4962 u76 76) u112 112)⟩,⟨(R u79 Z551 79),(R u113 Z2633 113),Z3874,Z5328⟩,⟨(R Z965 u91 91),(R u113 Z2956 113),(R Z4208 u20 20),(R Z5869 u112 112)⟩,⟨(R (R Z1362 u28 28) u31 31),(R (R Z3227 u94 94) u110 110),Z4510,(R (R Z1362 u28 28) u31 31)⟩⟩,⟨⟨(R u15 Z309 15),Z2134,Z3639,(R Z5098 u112 112)⟩,⟨(R u79 Z659 79),Z2753,Z4002,(R Z5443 u96 96)⟩,⟨Z1075,Z3009,Z4284,Z7146⟩,⟨(R (R Z1496 u94 94) u95 95),(R u63 Z3267 63),(R Z4660 u112 112),(R (R Z1496 u94 94) u95 95)⟩⟩,⟨⟨(R u1 Z426 1),(R u108 (R u100 Z2282 100) 108),Z3738,(R (R Z5144 u96 96) u112 112)⟩,⟨(R u79 Z747 79),(R Z2803 u102 102),(R Z4068 u76 76),(R Z5528 u112 112)⟩,⟨(R (R Z1154 u24 24) u31 31),Z3071,(R Z4356 u112 112),(R (R Z1154 u24 24) u31 31)⟩,⟨(R u30 Z1515 30),Z3335,(R Z4748 u76 76),(R u30 Z1515 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u30 Z1522 30),Z3395,(R Z4795 u112 112)⟩,⟨(R u65 Z446 65),(R (R Z2342 u110 110) u111 111),Z3760,Z5177⟩,⟨(R u15 Z759 15),(R u63 Z2815 63),(R Z4092 u76 76),(R (R Z5538 u96 96) u112 112)⟩,⟨(R (R Z1179 u88 88) u95 95),(R u108 Z3109 108),Z4368,(R (R Z1179 u88 88) u95 95)⟩⟩,⟨⟨(R u1 Z200 1),(R u38 (R u34 Z1930 34) 38),Z3495,(R (R Z4917 u76 76) u112 112)⟩,⟨Z505,(R u113 Z2530 113),Z3842,(R (R Z5266 u20 20) u96 96)⟩,⟨(R (R (R u18 (R (R Z887 u2 2) u17 17) 18) u20 20) u50 50),(R u104 Z2899 104),Z4160,(R Z5704 u112 112)⟩,⟨(R u30 Z1295 30),(R u127 Z3166 127),(R Z4470 u96 96),(R u30 Z1295 30)⟩⟩,⟨⟨Z284,Z2084,Z3602,(R (R (R Z5008 u76 76) u96 96) u112 112)⟩,⟨(R u15 Z622 15),(R u52 (R (R (R Z2673 u20 20) u36 36) u50 50) 52),Z3884,(R (R Z5341 u91 91) u96 96)⟩,⟨Z1025,Z2978,(R Z4236 u20 20),Z6970⟩,⟨(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96),(R u63 Z3241 63),(R (R Z4538 u96 96) u112 112),(R (R u92 (R (R Z1443 u76 76) u91 91) 92) u96 96)⟩⟩,⟨⟨(R u79 Z340 79),Z2146,Z3672,Z5112⟩,⟨Z708,(R u38 Z2773 38),(R Z4036 u112 112),(R Z5461 u96 96)⟩,⟨(R u30 (R u18 Z1094 18) 30),Z3016,Z4302,(R (R (R (R Z7542 u24 24) u46 46) u88 88) u110 110)⟩,⟨(R u30 Z1504 30),(R u63 Z3273 63),(R Z4712 u112 112),(R u30 Z1504 30)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R u113 (R u65 Z1705 65) 113),Z3420,Z4807⟩,⟨(R u65 Z452 65),(R Z2347 u111 111),Z3764,(R (R Z5211 u20 20) u96 96)⟩,⟨(R u15 Z763 15),(R u127 Z2840 127),(R Z4112 u76 76),Z5569⟩,⟨Z1241,Z3124,(R Z4408 u112 112),Z1241⟩⟩,⟨⟨(R u65 Z227 65),(R (R (R u38 Z1948 38) u40 40) u46 46),Z3505,(R (R (R Z4933 u20 20) u76 76) u112 112)⟩,⟨(R Z509 u76 76),(R u113 Z2534 113),Z3859,(R (R Z5307 u20 20) u112 112)⟩,⟨(R (R (R (R Z940 u3 3) u17 17) u20 20) u51 51),(R u49 Z2932 49),Z4178,(R (R Z5747 u96 96) u112 112)⟩,⟨(R u30 (R u18 Z1306 18) 30),(R u30 Z3195 30),Z4496,(R u30 (R u18 Z1306 18) 30)⟩⟩,⟨⟨(R Z295 u102 102),Z2096,Z3616,(R Z5059 u20 20)⟩,⟨(R u79 Z645 79),(R u113 Z2732 113),(R Z3982 u20 20),(R (R Z5369 u96 96) u112 112)⟩,⟨Z1053,Z2998,(R Z4250 u20 20),(R (R Z7033 u46 46) u110 110)⟩,⟨(R u30 Z1452 30),(R u127 Z3250 127),(R Z4546 u96 96),(R u30 Z1452 30)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z2187 u98 98) u110 110),Z3697,(R Z5127 u96 96)⟩,⟨(R (R Z723 u94 94) u110 110),Z2790,Z4046,(R Z5495 u112 112)⟩,⟨(R (R Z1125 u82 82) u88 88),(R u63 Z3031 63),Z4322,(R (R (R (R Z7562 u24 24) u46 46) u88 88) u110 110)⟩,⟨(R u30 Z1508 30),(R u127 Z3295 127),Z4722,(R u30 Z1508 30)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u38 Z1873 38),Z3460,Z4812⟩,⟨Z472,(R (R (R Z2478 u40 40) u46 46) u47 47),Z3794,(R (R (R Z5236 u20 20) u91 91) u96 96)⟩,⟨(R u15 Z767 15),(R u127 Z2849 127),Z4126,(R (R Z5605 u91 91) u96 96)⟩,⟨Z1268,(R u127 Z3151 127),(R (R Z4426 u91 91) u96 96),Z1268⟩⟩,⟨⟨(R u65 Z238 65),(R u104 Z2007 104),Z3536,(R (R Z4948 u76 76) u112 112)⟩,⟨(R u15 Z519 15),(R u113 Z2540 113),Z3864,(R Z5316 u96 96)⟩,⟨Z953,(R u113 Z2952 113),(R Z4190 u20 20),(R Z5752 u96 96)⟩,⟨Z1324,(R Z3224 u110 110),Z4504,Z1324⟩⟩,⟨⟨(R Z299 u102 102),Z2130,Z3620,Z5074⟩,⟨(R u79 Z656 79),(R u113 Z2743 113),Z3992,Z5424⟩,⟨Z1071,Z3004,Z4266,(R (R Z7094 u24 24) u88 88)⟩,⟨Z1493,(R u127 (R (R Z3263 u95 95) u111 111) 127),(R Z4636 u112 112),Z1493⟩⟩,⟨⟨(R u104 Z394 104),(R (R Z2241 u99 99) u111 111),Z3722,Z5136⟩,⟨(R u79 Z742 79),(R Z2800 u102 102),(R Z4060 u76 76),Z5506⟩,⟨Z1129,(R u127 Z3056 127),Z4348,Z1129⟩,⟨(R u30 Z1512 30),Z3320,(R Z4733 u76 76),(R u30 Z1512 30)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z1918 u102 102),Z3488,(R (R Z4855 u96 96) u112 112)⟩,⟨Z492,(R u113 Z2526 113),Z3829,(R Z5257 u20 20)⟩,⟨(R u113 (R u65 Z853 65) 113),Z2859,Z4142,(R Z5660 u96 96)⟩,⟨Z1286,(R u127 Z3162 127),(R (R Z4454 u91 91) u112 112),Z1286⟩⟩,⟨⟨(R u38 Z263 38),(R u104 (R u100 Z2063 100) 104),Z3575,(R (R Z4968 u76 76) u96 96)⟩,⟨(R u79 Z556 79),(R u113 Z2635 113),Z3875,Z5333⟩,⟨(R Z967 u91 91),(R u113 Z2958 113),(R (R Z4210 u20 20) u96 96),(R Z5870 u112 112)⟩,⟨(R (R Z1364 u28 28) u31 31),(R (R Z3228 u94 94) u110 110),Z4512,(R (R Z1364 u28 28) u31 31)⟩⟩,⟨⟨(R u15 Z315 15),Z2135,Z3641,Z5103⟩,⟨(R u79 Z660 79),(R u38 Z2761 38),(R Z4006 u96 96),(R Z5450 u112 112)⟩,⟨Z1076,Z3010,Z4294,Z7151⟩,⟨(R (R Z1497 u94 94) u95 95),(R u63 Z3269 63),(R Z4680 u112 112),(R (R Z1497 u94 94) u95 95)⟩⟩,⟨⟨(R u65 Z434 65),(R (R u108 (R Z2291 u76 76) 108) u112 112),Z3739,(R Z5145 u96 96)⟩,⟨(R u79 Z748 79),(R Z2804 u102 102),(R Z4074 u76 76),Z5529⟩,⟨Z1167,(R (R Z3094 u28 28) u44 44),Z4358,Z1167⟩,⟨(R u30 Z1516 30),Z3341,(R Z4750 u76 76),(R u30 Z1516 30)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u30 Z1525 30),Z3397,Z4797⟩,⟨(R u65 Z447 65),(R (R Z2343 u110 110) u111 111),Z3761,(R Z5189 u112 112)⟩,⟨(R u15 Z760 15),(R u63 Z2826 63),(R Z4104 u76 76),(R Z5539 u96 96)⟩,⟨(R (R Z1180 u88 88) u95 95),(R u92 Z3110 92),Z4374,(R (R Z1180 u88 88) u95 95)⟩⟩,⟨⟨(R u65 Z221 65),(R u38 (R u34 Z1931 34) 38),Z3496,(R Z4918 u76 76)⟩,⟨(R Z506 u76 76),(R u113 Z2531 113),Z3847,(R (R Z5267 u20 20) u96 96)⟩,⟨(R (R (R u18 (R (R Z888 u2 2) u17 17) 18) u20 20) u50 50),(R (R Z2907 u88 88) u116 116),Z4172,Z5707⟩,⟨(R u18 Z1297 18),Z3175,(R Z4472 u96 96),(R u18 Z1297 18)⟩⟩,⟨⟨Z285,Z2086,Z3603,(R (R Z5009 u76 76) u96 96)⟩,⟨(R u15 Z631 15),(R u49 Z2707 49),Z3885,(R (R Z5348 u91 91) u112 112)⟩,⟨(R Z1048 u17 17),(R Z2990 u50 50),(R (R Z4240 u20 20) u112 112),(R (R Z7012 u46 46) u110 110)⟩,⟨(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96),(R u63 (R (R Z3247 u31 31) u47 47) 63),(R (R Z4540 u96 96) u112 112),(R (R u92 (R (R Z1445 u76 76) u91 91) 92) u96 96)⟩⟩,⟨⟨(R u79 Z341 79),(R u34 Z2156 34),Z3680,Z5114⟩,⟨(R (R Z720 u94 94) u110 110),Z2781,Z4040,(R Z5462 u96 96)⟩,⟨Z1112,Z3018,Z4304,(R (R Z7544 u24 24) u88 88)⟩,⟨(R u30 Z1505 30),(R u63 Z3274 63),(R Z4716 u112 112),(R u30 Z1505 30)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R u34 (R (R Z1736 u2 2) u33 33) 34) u36 36) u50 50),Z3434,(R Z4809 u112 112)⟩,⟨Z459,(R (R (R (R Z2475 u40 40) u44 44) u46 46) u47 47),Z3769,(R (R Z5218 u20 20) u112 112)⟩,⟨(R u15 Z764 15),(R u127 Z2841 127),(R Z4114 u76 76),Z5571⟩,⟨Z1242,(R u63 Z3127 63),Z4410,Z1242⟩⟩,⟨⟨(R u65 Z232 65),Z1977,Z3517,(R (R Z4936 u20 20) u76 76)⟩,⟨(R Z511 u76 76),(R u113 Z2535 113),Z3860,(R (R Z5308 u20 20) u112 112)⟩,⟨(R (R (R (R Z941 u3 3) u17 17) u20 20) u51 51),(R u113 Z2940 113),Z4184,(R (R Z5749 u96 96) u112 112)⟩,⟨(R u30 Z1307 30),(R Z3198 u46 46),(R Z4498 u112 112),(R u30 Z1307 30)⟩⟩,⟨⟨(R Z296 u102 102),(R Z2108 u33 33),Z3617,(R Z5061 u20 20)⟩,⟨(R u79 Z646 79),(R u113 Z2733 113),(R Z3984 u20 20),(R Z5371 u96 96)⟩,⟨Z1057,Z3001,Z4254,(R (R Z7082 u24 24) u88 88)⟩,⟨(R u30 Z1453 30),(R u127 Z3253 127),(R Z4550 u96 96),(R u30 Z1453 30)⟩⟩,⟨⟨Z353,(R (R Z2212 u44 44) u47 47),Z3716,Z5131⟩,⟨(R u15 Z728 15),Z2792,(R Z4052 u76 76),(R Z5503 u112 112)⟩,⟨(R (R Z1126 u88 88) u94 94),(R u63 Z3037 63),(R Z4326 u96 96),(R (R (R (R Z7563 u24 24) u46 46) u88 88) u110 110)⟩,⟨(R u30 Z1509 30),(R (R Z3316 u96 96) u112 112),Z4724,(R u30 Z1509 30)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u38 Z1874 38),Z3463,Z4819⟩,⟨Z475,(R (R (R Z2479 u40 40) u44 44) u47 47),Z3800,(R (R (R Z5243 u20 20) u91 91) u112 112)⟩,⟨(R u15 Z768 15),(R u127 Z2850 127),Z4130,(R Z5637 u91 91)⟩,⟨(R Z1282 u91 91),(R u127 Z3152 127),(R (R Z4428 u91 91) u96 96),(R Z1282 u91 91)⟩⟩,⟨⟨(R u65 Z239 65),(R u104 Z2013 104),Z3553,(R Z4954 u76 76)⟩,⟨(R u15 Z524 15),(R u113 Z2572 113),Z3866,(R Z5323 u112 112)⟩,⟨Z962,(R u113 Z2953 113),(R (R Z4204 u20 20) u91 91),(R Z5847 u112 112)⟩,⟨(R u92 Z1330 92),(R Z3225 u94 94),Z4506,(R u92 Z1330 92)⟩⟩,⟨⟨Z300,Z2131,Z3632,Z5081⟩,⟨(R u79 Z657 79),(R u113 Z2744 113),Z3994,(R (R Z5432 u91 91) u96 96)⟩,⟨Z1072,Z3005,(R Z4270 u96 96),Z7101⟩,⟨(R (R Z1494 u94 94) u95 95),(R u63 Z3265 63),Z4640,(R (R Z1494 u94 94) u95 95)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R u108 (R u100 Z2270 100) 108),Z3733,Z5137⟩,⟨(R u79 Z743 79),Z2801,(R Z4062 u76 76),(R Z5521 u96 96)⟩,⟨(R (R Z1150 u24 24) u31 31),(R u127 Z3061 127),Z4352,(R (R Z1150 u24 24) u31 31)⟩,⟨(R u30 Z1513 30),Z3324,(R (R Z4740 u76 76) u96 96),(R u30 Z1513 30)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z1919 u102 102),Z3489,(R Z4906 u76 76)⟩,⟨Z495,(R u113 Z2527 113),Z3830,(R (R Z5261 u20 20) u96 96)⟩,⟨(R u113 (R u65 Z856 65) 113),(R u52 Z2860 52),Z4144,(R Z5661 u96 96)⟩,⟨(R Z1287 u91 91),(R u127 Z3163 127),(R (R Z4456 u91 91) u112 112),(R Z1287 u91 91)⟩⟩,⟨⟨Z275,(R u104 Z2066 104),Z3578,(R (R Z4991 u76 76) u96 96)⟩,⟨(R (R Z562 u76 76) u91 91),(R (R Z2645 u99 99) u116 116),Z3880,Z5334⟩,⟨(R Z969 u91 91),Z2961,(R Z4224 u20 20),(R (R Z6932 u24 24) u88 88)⟩,⟨(R (R Z1366 u28 28) u31 31),(R (R Z3229 u94 94) u110 110),(R Z4524 u96 96),(R (R Z1366 u28 28) u31 31)⟩⟩,⟨⟨(R u15 Z320 15),Z2136,Z3642,(R Z5104 u96 96)⟩,⟨Z671,(R u38 Z2767 38),(R Z4008 u96 96),Z5453⟩,⟨(R u30 (R u18 Z1081 18) 30),Z3012,Z4296,(R (R (R (R Z7407 u24 24) u46 46) u88 88) u110 110)⟩,⟨(R u30 Z1501 30),(R u63 Z3270 63),(R Z4696 u112 112),(R u30 Z1501 30)⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z2318 u46 46) u47 47),Z3756,(R Z5146 u96 96)⟩,⟨(R u79 Z751 79),(R Z2805 u102 102),(R Z4076 u76 76),Z5531⟩,⟨Z1168,(R u108 Z3100 108),Z4360,Z1168⟩,⟨(R u30 Z1519 30),Z3352,Z4753,(R u30 Z1519 30)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p12880 ok12880)
