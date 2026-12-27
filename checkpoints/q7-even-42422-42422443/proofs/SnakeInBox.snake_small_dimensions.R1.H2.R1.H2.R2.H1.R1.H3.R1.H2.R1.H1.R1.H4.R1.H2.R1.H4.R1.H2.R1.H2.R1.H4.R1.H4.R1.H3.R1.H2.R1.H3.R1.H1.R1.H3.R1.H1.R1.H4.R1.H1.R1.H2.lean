import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1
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
private def s29421 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 138549404860440) (lf 1098987168514834502) (lf 90117)) (node (lf 1237135) (lf 100067638165544) (lf 1237135) (lf 1237135)) (node (lf 8634058123378647646346) (lf 122606686879780) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846315739) (lf 1062926485121794060) (lf 16846315739) (lf 16846315739))) (node (node (lf 9731907717) (lf 1008911880586788928) (lf 9731907717) (lf 9731907717)) (node (lf 12550791339) (lf 1008901981559586862) (lf 12550791339) (lf 12550791339)) (node (lf 15101272279) (lf 1004410480989077554) (lf 15101272279) (lf 15101272279)) (node (lf 3219847) (lf 1098969576328445988) (lf 3219847) (lf 3219847))) (node (node (lf 10035389073414974177288) (lf 8264979093723850162192) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 134152768102548) (lf 1008908578629353530) (lf 134152768102548) (lf 134152768102548)) (node (lf 843877) (lf 1004423677276291154) (lf 843877) (lf 843877)) (node (lf 3326259) (lf 8707691956389057855526) (lf 3326259) (lf 3326259))) (node (node (lf 84628054252196339615170568) (lf 13691125784) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1564855) (lf 107764958093380) (lf 1564855) (lf 1564855)) (node (lf 1657395039200723052) (lf 74772159889416) (lf 1657395039200723052) (lf 1657395039200723052)) (node (lf 3309933) (lf 101160438956088) (lf 3309933) (lf 3309933)))) (node (node (node (lf 1204363) (lf 102265520603176) (lf 9003002018643323879512) (lf 1204363)) (node (lf 6510092321) (lf 1008908577555300392) (lf 6510092321) (lf 6510092321)) (node (lf 1062970472097415308) (lf 14965932068) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 114852675792889672658288700) (lf 765693305882492948) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 7453250302387237781643) (lf 1135020366734786638) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 11142328850567594852390) (lf 105565196779584) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 9224371956933029675162) (lf 122607895183416) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3326221) (lf 1062950674377408548) (lf 3326221) (lf 3326221))) (node (node (lf 5570256915) (lf 9664593936) (lf 5570256915) (lf 5570256915)) (node (lf 100617327796375) (lf 138551351017536) (lf 100617327796375) (lf 100617327796375)) (node (lf 7315693605) (lf 630578718649188360) (lf 7315693605) (lf 7315693605)) (node (lf 3547567) (lf 972868784883367974) (lf 3547567) (lf 3547567))) (node (node (lf 12550627475) (lf 10469310492) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 909832137216704520) (lf 680003) (lf 680003)) (node (lf 16577880243) (lf 1062924286098538504) (lf 16577880243) (lf 16577880243)) (node (lf 3252619) (lf 8707755016679445807160) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4630814725) (lf 102266662314042) (lf 4630814725) (lf 4630814725)) (node (lf 55528088969221) (lf 113257214492712) (lf 55528088969221) (lf 55528088969221)) (node (lf 62128917192721) (lf 105014501015590) (lf 62128917192721) (lf 62128917192721)) (node (lf 974959) (lf 882786895388966932) (lf 974959) (lf 974959))) (node (node (lf 9731940485) (lf 1135030262339436640) (lf 9731940485) (lf 9731940485)) (node (lf 1466419) (lf 1135024765922148438) (lf 1466419) (lf 1466419)) (node (lf 139103322218701) (lf 1004411581708681284) (lf 139103322218701) (lf 139103322218701)) (node (lf 3375389) (lf 972886377069330468) (lf 3375389) (lf 3375389))) (node (node (lf 1243008891927830546) (lf 123151745089560) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 12416639157) (lf 117661435297878) (lf 12416639157) (lf 12416639157)) (node (lf 16040943819) (lf 972852292208590856) (lf 16040943819) (lf 16040943819)) (node (lf 3342667) (lf 93463857561642) (lf 3342667) (lf 3342667))) (node (node (lf 85837127663781805736280084) (lf 1135006072613863452) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027664488512300269574) (lf 122604942032908) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 138554908754100) (lf 972854491231846412) (lf 138554908754100) (lf 138554908754100)) (node (lf 10939293736) (lf 972885277557686332) (lf 10939293736) (lf 10939293736)))) (node (node (node (lf 11208351879) (lf 864793393975787578) (lf 11208351879) (lf 11208351879)) (node (lf 95668720124038) (lf 7084387489496965791790) (lf 95668720124038) (lf 95668720124038)) (node (lf 1761367) (lf 1099000915765919782) (lf 1761367) (lf 1761367)) (node (lf 9445859000902036996286) (lf 1062930883168305172) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 9731956875) (lf 927820693310341136) (lf 9731956875) (lf 9731956875)) (node (lf 133602945163411) (lf 12214730806) (lf 133602945163411) (lf 133602945163411)) (node (lf 1827035) (lf 1004418178912763974) (lf 1827035) (lf 1827035)) (node (lf 3309863) (lf 8117333095634495160358) (lf 3309863) (lf 3309863))) (node (node (lf 5838921751) (lf 100063074762776) (lf 5838921751) (lf 5838921751)) (node (lf 1126004372998013082) (lf 1135020364117442638) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 138554371817676) (lf 7231925392399170682888) (lf 138554371817676) (lf 138554371817676)) (node (lf 3539291) (lf 882803388868755506) (lf 3539291) (lf 3539291))) (node (node (lf 990879889489035404) (lf 113260167282716) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1777801) (lf 105013292859412) (lf 1777801) (lf 1777801)) (node (lf 2105589) (lf 828739302619283468) (lf 2105589) (lf 2105589)) (node (lf 89619862257680) (lf 7969885260326791331908) (lf 89619862257680) (lf 89619862257680))))) (node (node (node (node (lf 155655) (lf 98966516031516) (lf 1062960569982255178) (lf 155655)) (node (lf 1826959) (lf 113261777895464) (lf 1826959) (lf 1826959)) (node (lf 112713566560397) (lf 122607492284452) (lf 112713566560397) (lf 112713566560397)) (node (lf 16846119099) (lf 828743699055018004) (lf 16846119099) (lf 16846119099))) (node (node (lf 2885787659) (lf 113263389466702) (lf 2885787659) (lf 2885787659)) (node (lf 15772115115) (lf 12215287862) (lf 15772115115) (lf 15772115115)) (node (lf 51133398278219) (lf 1004418177570586674) (lf 51133398278219) (lf 51133398278219)) (node (lf 3318163) (lf 97860561813540) (lf 3318163) (lf 3318163))) (node (node (lf 79724190736521) (lf 8265006115321614434320) (lf 79724190736521) (lf 79724190736521)) (node (lf 31339772698647) (lf 13691781184) (lf 31339772698647) (lf 31339772698647)) (node (lf 876647) (lf 990910678095855704) (lf 876647) (lf 876647)) (node (lf 3277113) (lf 91264834306086) (lf 3277113) (lf 3277113))) (node (node (lf 1946378259) (lf 14630469656) (lf 1946378259) (lf 1946378259)) (node (lf 11806208975238779568160) (lf 105012487553032) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1657395039200706640) (lf 1062924286098374664) (lf 1657395039200706640) (lf 1657395039200706640)) (node (lf 3408241) (lf 1062950674377441336) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1597587) (lf 113262784528424) (lf 1597587) (lf 1597587)) (node (lf 12953329809) (lf 927847081589604392) (lf 12953329809) (lf 12953329809)) (node (lf 100949364644900102929465358) (lf 122610042732580) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139105067180253) (lf 801722102901522452) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 9887580933094851559428) (lf 15033720928) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 11745452175) (lf 117661435854934) (lf 11745452175) (lf 11745452175)) (node (lf 68725987057755) (lf 1062954527768805432) (lf 68725987057755) (lf 68725987057755)) (node (lf 3490065) (lf 111055640952868) (lf 3490065) (lf 3490065))) (node (node (lf 12013707411) (lf 9298167898639304491024) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 1008911877164236864) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6912794663) (lf 666607514057605128) (lf 6912794663) (lf 6912794663)) (node (lf 3260741) (lf 8117540261217354580006) (lf 3260741) (lf 3260741))) (node (node (lf 14698373275) (lf 6862972507520915324956) (lf 14698373275) (lf 14698373275)) (node (lf 1728707) (lf 945860934235734024) (lf 1728707) (lf 1728707)) (node (lf 9224480056519836713138) (lf 666609713080860684) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3375485) (lf 990893079265935416) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000375941) (lf 123157383241824) (lf 10000375941) (lf 10000375941)) (node (lf 1315106069256880132) (lf 15033172008) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 63228026183699) (lf 909832139229970470) (lf 63228026183699) (lf 63228026183699)) (node (lf 2105583) (lf 972858889278554132) (lf 2105583) (lf 2105583))) (node (node (lf 10537246853) (lf 864770297587499024) (lf 10537246853) (lf 10537246853)) (node (lf 11289920815357227327522) (lf 8264979114614571089974) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1135030266232520908) (lf 945863686705791044) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 3359007) (lf 118753162035236) (lf 3359007) (lf 3359007))) (node (node (lf 99516339626131) (lf 1008901980485435416) (lf 99516339626131) (lf 99516339626131)) (node (lf 1531963) (lf 1135030265090900064) (lf 1531963) (lf 1531963)) (node (lf 15772246187) (lf 6272640657369000624136) (lf 15772246187) (lf 15772246187)) (node (lf 3211601) (lf 7969876238833885413418) (lf 3211601) (lf 3211601))) (node (node (lf 86322065875085) (lf 102265050841116) (lf 86322065875085) (lf 86322065875085)) (node (lf 13893165191) (lf 860288693293219852) (lf 13893165191) (lf 13893165191)) (node (lf 7986798647) (lf 6567788564747913576460) (lf 7986798647) (lf 7986798647)) (node (lf 107212047581200) (lf 108857020432444) (lf 107212047581200) (lf 107212047581200)))) (node (node (node (lf 13356032135) (lf 981886984287633466) (lf 13356032135) (lf 13356032135)) (node (lf 31338833174537) (lf 927853685101936686) (lf 31338833174537) (lf 31338833174537)) (node (lf 103367511432038939215151126) (lf 882810541734133802) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8658067521) (lf 9002983966861419020308) (lf 8658067521) (lf 8658067521))) (node (node (lf 11745222795) (lf 1134986279256391696) (lf 11745222795) (lf 11745222795)) (node (lf 8929043885775664726162) (lf 1008906379606097974) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 53332555800657) (lf 1004418179181199434) (lf 53332555800657) (lf 53332555800657)) (node (lf 3244331) (lf 7453286337776762372134) (lf 3244331) (lf 3244331))) (node (node (lf 14429642887) (lf 1008908577555300376) (lf 14429642887) (lf 14429642887)) (node (lf 68723570860061) (lf 138552827412566) (lf 68723570860061) (lf 68723570860061)) (node (lf 7584211023) (lf 828737102253850632) (lf 7584211023) (lf 7584211023)) (node (lf 3375457) (lf 9002902918560800620594) (lf 3375457) (lf 3375457))) (node (node (lf 221199) (lf 123155772080156) (lf 221199) (lf 221199)) (node (lf 12175328519691862294538) (lf 1004403881905946644) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 2105529) (lf 882782497342455820) (lf 2105529) (lf 2105529)) (node (lf 12080930840) (lf 972885277557784644) (lf 12080930840) (lf 12080930840))))) (node (node (node (node (lf 1138821) (lf 112161126055964) (lf 990907372917112912) (lf 1138821)) (node (lf 2214830097) (lf 12080513064) (lf 2214830097) (lf 2214830097)) (node (lf 130306960629957) (lf 14965768228) (lf 130306960629957) (lf 130306960629957)) (node (lf 70926889558077) (lf 1098959680723779604) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 9597722763) (lf 13691543664) (lf 9597722763) (lf 9597722763)) (node (lf 1400973) (lf 12483723322) (lf 1400973) (lf 1400973)) (node (lf 121510733439179) (lf 1098983324385181746) (lf 121510733439179) (lf 121510733439179)) (node (lf 3227913) (lf 101159096746020) (lf 3227913) (lf 3227913))) (node (node (lf 10805715085) (lf 13691387920) (lf 10805715085) (lf 10805715085)) (node (lf 65424633258007) (lf 113262583201856) (lf 65424633258007) (lf 65424633258007)) (node (lf 1990891) (lf 1098997069152944216) (lf 1990891) (lf 1990891)) (node (lf 3277117) (lf 1098969576328626214) (lf 3277117) (lf 3277117))) (node (node (lf 6107127827) (lf 1008923970718318616) (lf 6107127827) (lf 6107127827)) (node (lf 11806492703664705568800) (lf 1004400582565707784) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7986896947) (lf 8707745983091911983112) (lf 7986896947) (lf 7986896947)) (node (lf 3506545) (lf 7748515317645549535288) (lf 3506545) (lf 3506545)))) (node (node (node (lf 1409359877) (lf 123156241842216) (lf 1409359877) (lf 1409359877)) (node (lf 1335331) (lf 113263388508200) (lf 1335331) (lf 1335331)) (node (lf 1071978770998051014) (lf 129757338239012) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 9445872513900345131228) (lf 7305739396888977145876) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1206980094371930116) (lf 1335408) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 16040452239) (lf 13825900622) (lf 16040452239) (lf 16040452239)) (node (lf 1567320846489067610) (lf 107764957872188) (lf 1567320846489067610) (lf 1567320846489067610)) (node (lf 3277077) (lf 120952453562404) (lf 3277077) (lf 3277077))) (node (node (lf 12013756563) (lf 10469212184) (lf 12013756563) (lf 12013756563)) (node (lf 1515577) (lf 963883583645859918) (lf 1515577) (lf 1515577)) (node (lf 7315742763) (lf 666607517010395144) (lf 7315742763) (lf 7315742763)) (node (lf 3211591) (lf 801734197529428010) (lf 3211591) (lf 3211591))) (node (node (lf 33537319477269) (lf 837768497206870044) (lf 33537319477269) (lf 33537319477269)) (node (lf 1459221259480481796) (lf 990896930509520904) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 204517485224050) (lf 7231790286609372577804) (lf 204517485224050) (lf 204517485224050)) (node (lf 3539325) (lf 8117540271112959230008) (lf 3539325) (lf 3539325)))) (node (node (node (lf 1105927) (lf 837769597188259894) (lf 1105927) (lf 1105927)) (node (lf 56628003282983) (lf 123152819290152) (lf 56628003282983) (lf 56628003282983)) (node (lf 133605361377491) (lf 945860936248999974) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056431) (lf 882786896194338836) (lf 2056431) (lf 2056431))) (node (node (lf 1171471) (lf 810733704497561616) (lf 1171471) (lf 1171471)) (node (lf 102816619602099) (lf 8265006136212335362102) (lf 102816619602099) (lf 102816619602099)) (node (lf 1135028616763637916) (lf 990899682979577924) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 3522847) (lf 990910671452045348) (lf 3522847) (lf 3522847))) (node (node (lf 98966516703378) (lf 13691682840) (lf 98966516703378) (lf 98966516703378)) (node (lf 67623924883483) (lf 13825343566) (lf 67623924883483) (lf 67623924883483)) (node (lf 68727060930661) (lf 8117315064743311228936) (lf 68727060930661) (lf 68727060930661)) (node (lf 3293523) (lf 8117540263416377835562) (lf 3293523) (lf 3293523))) (node (node (lf 121506840682645) (lf 105563585773596) (lf 121506840682645) (lf 121506840682645)) (node (lf 1630405) (lf 1004410478438940684) (lf 1630405) (lf 1630405)) (node (lf 2023607) (lf 7453232280287582666764) (lf 2023607) (lf 2023607)) (node (lf 819744752043212816) (lf 115454224498748) (lf 819744752043212816) (lf 819744752043212816)))) (node (node (node (lf 22541666164741) (lf 112163072270400) (lf 22541666164741) (lf 22541666164741)) (node (lf 1333096278779002888) (lf 113261375242286) (lf 1333096278779002888) (lf 1333096278779002888)) (node (lf 8191327264458147414166) (lf 1004421475568648234) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2105597) (lf 828753594659684388) (lf 2105597) (lf 2105597))) (node (node (lf 13892968591) (lf 927840488949137424) (lf 13892968591) (lf 13892968591)) (node (lf 134702591025331) (lf 864793390553235514) (lf 134702591025331) (lf 134702591025331)) (node (lf 106390194929471084095537184) (lf 1099000918181838922) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 3440943) (lf 9002812839971183280166) (lf 3440943) (lf 3440943))) (node (node (lf 48929945346057) (lf 12885426200) (lf 48929945346057) (lf 48929945346057)) (node (lf 1423205656064114716) (lf 15033303136) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7449927727) (lf 828737103596027912) (lf 7449927727) (lf 7449927727)) (node (lf 3490145) (lf 1098976173398556722) (lf 3490145) (lf 3490145))) (node (node (lf 1319063) (lf 1008892085954936860) (lf 1319063) (lf 1319063)) (node (lf 129207314784459) (lf 1004418175557320724) (lf 129207314784459) (lf 129207314784459)) (node (lf 8389615707) (lf 882782498147827724) (lf 8389615707) (lf 8389615707)) (node (lf 13691543576) (lf 7969939303522319876164) (lf 13691543576) (lf 13691543576))))) (node (node (node (node (lf 1138823) (lf 1008895937198424092) (lf 1098999263142838352) (lf 1138823)) (node (lf 4362346521) (lf 12214255656) (lf 4362346521) (lf 4362346521)) (node (lf 1062970472097464516) (lf 122608834625572) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 68727329235005) (lf 8707610881700160389140) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 11476787339) (lf 1008919572671742019) (lf 11476787339) (lf 11476787339)) (node (lf 1433647) (lf 112163072409664) (lf 1433647) (lf 1433647)) (node (lf 121510733373595) (lf 1004410481391730744) (lf 121510733373595) (lf 121510733373595)) (node (lf 3178765) (lf 101160438923300) (lf 3178765) (lf 3178765))) (node (node (lf 1543675923) (lf 9298086833846011674640) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 117660629778496) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990819) (lf 1099008066416705644) (lf 1990819) (lf 1990819)) (node (lf 3440961) (lf 8707745999584586399782) (lf 3440961) (lf 3440961))) (node (node (lf 10537361555) (lf 819740897712603164) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 882810539452432392) (lf 1597507) (lf 1597507)) (node (lf 16846332147) (lf 8117477194329896861704) (lf 16846332147) (lf 16846332147)) (node (lf 3228021) (lf 9002893914660080746552) (lf 3228021) (lf 3228021)))) (node (node (node (lf 2483134469) (lf 11678277678) (lf 2483134469) (lf 2483134469)) (node (lf 417827) (lf 13691125800) (lf 417827) (lf 417827)) (node (lf 8781650092016033906830) (lf 860285396503117862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1139548161054703836) (lf 7969822183543728963604) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 10537246859) (lf 1008923975214694486) (lf 10537246859) (lf 10537246859)) (node (lf 1433745) (lf 14631207002) (lf 1433745) (lf 1433745)) (node (lf 123709890977949) (lf 129755190755388) (lf 123709890977949) (lf 123709890977949)) (node (lf 3473689) (lf 972885277557686308) (lf 3473689) (lf 3473689))) (node (node (lf 1220629) (lf 102258474024984) (lf 1220629) (lf 1220629)) (node (lf 35737953443865) (lf 15034056800) (lf 35737953443865) (lf 35737953443865)) (node (lf 16040960235) (lf 828737101985251336) (lf 16040960235) (lf 16040960235)) (node (lf 3162443) (lf 828755795293700138) (lf 3162443) (lf 3162443))) (node (node (lf 51131384569877) (lf 12080873500) (lf 51131384569877) (lf 51131384569877)) (node (lf 112163408068740) (lf 1098983321566609416) (lf 112163408068740) (lf 112163408068740)) (node (lf 16980549875) (lf 828739301008506892) (lf 16980549875) (lf 16980549875)) (node (lf 3506559) (lf 9003074058645175894072) (lf 3506559) (lf 3506559)))) (node (node (node (lf 9597689991) (lf 981884785264377910) (lf 9597689991) (lf 9597689991)) (node (lf 88859811120682653817520134) (lf 112162267054126) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 981902380672499858) (lf 990896932522786854) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 2023647) (lf 9002902902068126203924) (lf 2023647) (lf 2023647))) (node (node (lf 5301739535) (lf 8264843985735028801552) (lf 5301739535) (lf 5301739535)) (node (lf 133603213615283) (lf 8265069186607118663734) (lf 133603213615283) (lf 133603213615283)) (node (lf 778331) (lf 1098986074036666436) (lf 778331) (lf 778331)) (node (lf 3260709) (lf 765703200144965670) (lf 3260709) (lf 3260709))) (node (node (lf 1237015) (lf 837769590141796376) (lf 1237015) (lf 1237015)) (node (lf 138001260109995) (lf 9298122896727891165262) (lf 138001260109995) (lf 138001260109995)) (node (lf 139104127639757) (lf 765686708812726280) (lf 139104127639757) (lf 139104127639757)) (node (lf 3359067) (lf 9002839868166017318962) (lf 3359067) (lf 3359067))) (node (node (lf 8117288054694580748428) (lf 13691486236) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1630345) (lf 1004421473555382284) (lf 1630345) (lf 1630345)) (node (lf 2023669) (lf 801717704855011340) (lf 2023669) (lf 2023669)) (node (lf 927831143100301328) (lf 134148203872316) (lf 927831143100301328) (lf 927831143100301328)))) (node (node (node (lf 9740061023700435124228) (lf 12886237248) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 10994520702000933650442) (lf 123156980039726) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 1777753) (lf 1004403883919212594) (lf 1777753) (lf 1777753)) (node (lf 2105537) (lf 91264834125860) (lf 2105537) (lf 2105537))) (node (node (lf 44531361898509) (lf 1135006071808557072) (lf 44531361898509) (lf 44531361898509)) (node (lf 134152768102578) (lf 117660227125306) (lf 134152768102578) (lf 134152768102578)) (node (lf 1013431976714764448) (lf 122610311200848) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3162419) (lf 828753596270444582) (lf 3162419) (lf 3162419))) (node (node (lf 48932092846089) (lf 1135012667535654936) (lf 48932092846089) (lf 48932092846089)) (node (lf 516151) (lf 1008926170815397978) (lf 516151) (lf 516151)) (node (lf 16040714415) (lf 8707691939896383438856) (lf 16040714415) (lf 16040714415)) (node (lf 3342691) (lf 9003074055346641010738) (lf 3342691) (lf 3342691))) (node (node (lf 1269911) (lf 864786790262095912) (lf 1269911) (lf 1269911)) (node (lf 120410416439435) (lf 1098983322371915796) (lf 120410416439435) (lf 120410416439435)) (node (lf 16980599027) (lf 909804095912099852) (lf 16980599027) (lf 16980599027)) (node (lf 123156241842200) (lf 9002983993249698086980) (lf 123156241842200) (lf 123156241842200)))))) (node (node (node (node (node (lf 155653) (lf 89620666974236) (lf 8117540278809540624454) (lf 155653)) (node (lf 1564823) (lf 102266661453864) (lf 1564823) (lf 1564823)) (node (lf 8634058124478159274122) (lf 105014769303588) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315707) (lf 1098955282677628940) (lf 16846315707) (lf 16846315707))) (node (node (lf 79174032212100) (lf 105564055928896) (lf 79174032212100) (lf 79174032212100)) (node (lf 11745452171) (lf 837769598329110582) (lf 11745452171) (lf 11745452171)) (node (lf 1777879) (lf 1004411580500721714) (lf 1777879) (lf 1777879)) (node (lf 3227907) (lf 828755793682972708) (lf 3227907) (lf 3227907))) (node (node (lf 10035389081661512728588) (lf 7600923328666862616592) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 1499191) (lf 9298167921729048674362) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 1062972121699680338) (lf 876645) (lf 876645)) (node (lf 3359031) (lf 882796790993616934) (lf 3359031) (lf 3359031))) (node (node (lf 84628054252200188107210760) (lf 13825064984) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564847) (lf 1004379691844468744) (lf 1564847) (lf 1564847)) (node (lf 1657386792662171728) (lf 945830694041911304) (lf 1657386792662171728) (lf 1657386792662171728)) (node (lf 3342701) (lf 945857082320977976) (lf 3342701) (lf 3342701)))) (node (node (node (lf 1335435) (lf 105564055535656) (lf 1335435) (lf 1335435)) (node (lf 10805813393) (lf 102262098051112) (lf 10805813393) (lf 10805813393)) (node (lf 1695823) (lf 115461539381284) (lf 1695823) (lf 1695823)) (node (lf 114852675792889672121417788) (lf 9002776801278559600660) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1155085) (lf 14362894422) (lf 1155085) (lf 1155085)) (node (lf 11142328850567594852366) (lf 1135012671294242880) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 9224371956933029609626) (lf 1004418177973239864) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3375377) (lf 1098979471933243428) (lf 3375377) (lf 3375377))) (node (node (lf 5570453523) (lf 138548129792016) (lf 5570453523) (lf 5570453523)) (node (lf 135801968418983) (lf 8265105220901695832128) (lf 135801968418983) (lf 135801968418983)) (node (lf 7852564549) (lf 7231754255613330292744) (lf 7852564549) (lf 7852564549)) (node (lf 3178821) (lf 990883183661285414) (lf 3178821) (lf 3178821))) (node (node (lf 14698111123) (lf 1008892084880736284) (lf 14698111123) (lf 14698111123)) (node (lf 1614019) (lf 1004413776705437704) (lf 1614019) (lf 1614019)) (node (lf 16846315731) (lf 1098953083654373384) (lf 16846315731) (lf 16846315731)) (node (lf 3449251) (lf 7969903268128231079992) (lf 3449251) (lf 3449251)))) (node (node (node (lf 9463472261) (lf 105565197197376) (lf 9463472261) (lf 9463472261)) (node (lf 1315073083908046852) (lf 1135020364117164072) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 1513262256791076880) (lf 882810541465698342) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 115457138689183988937637950) (lf 891794094777925652) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10537279629) (lf 138549404860528) (lf 10537279629) (lf 10537279629)) (node (lf 32439284424723) (lf 123157382824032) (lf 32439284424723) (lf 32439284424723)) (node (lf 123709890863261) (lf 909834889686761540) (lf 123709890863261) (lf 123709890863261)) (node (lf 3391773) (lf 111056043720740) (lf 3391773) (lf 3391773))) (node (node (lf 1243006692703223812) (lf 138546786926616) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953526455) (lf 1008926176989413466) (lf 12953526455) (lf 12953526455)) (node (lf 16040943787) (lf 990866690986508296) (lf 16040943787) (lf 16040943787)) (node (lf 3359055) (lf 990885382684377130) (lf 3359055) (lf 3359055))) (node (node (lf 85837127663781805736280076) (lf 6863008536317934354460) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027736546106338197510) (lf 860278797688422412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 2023543) (lf 990868890009763852) (lf 2023543) (lf 2023543)) (node (lf 105564055560256) (lf 990899676335603772) (lf 105564055560256) (lf 105564055560256)))) (node (node (node (lf 13355835527) (lf 112162669617210) (lf 13355835527) (lf 13355835527)) (node (lf 100066766635142) (lf 102266258800686) (lf 100066766635142) (lf 100066766635142)) (node (lf 48934106587207) (lf 1004400584847409194) (lf 48934106587207) (lf 48934106587207)) (node (lf 2105473) (lf 1098959680724140052) (lf 2105473) (lf 2105473))) (node (node (lf 9731956871) (lf 9664004112) (lf 9731956871) (lf 9731956871)) (node (lf 133603213598867) (lf 138550679928886) (lf 133603213598867) (lf 133603213598867)) (node (lf 1827031) (lf 1004421477447696454) (lf 1827031) (lf 1827031)) (node (lf 3424553) (lf 8707628905994274553894) (lf 3424553) (lf 3424553))) (node (node (lf 12282159251) (lf 1135007169977434136) (lf 12282159251) (lf 12282159251)) (node (lf 9224227823600260169882) (lf 119861129461846) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1957999) (lf 801715505831755784) (lf 1957999) (lf 1957999)) (node (lf 3293533) (lf 7969876243231931924530) (lf 3293533) (lf 3293533))) (node (node (lf 270363) (lf 9298086840443081441308) (lf 270363) (lf 270363)) (node (lf 118760544960648) (lf 122605478903828) (lf 118760544960648) (lf 118760544960648)) (node (lf 2007257) (lf 7969822179145682452492) (lf 2007257) (lf 2007257)) (node (lf 1134996725959720976) (lf 909834882237677636) (lf 1134996725959720976) (lf 1134996725959720976))))) (node (node (node (node (lf 155659) (lf 819744752848519196) (lf 1098989367538090058) (lf 155659)) (node (lf 8191210140627507527822) (lf 1474600) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 130306960629963) (lf 105015708942372) (lf 130306960629963) (lf 130306960629963)) (node (lf 9298289549712696230074) (lf 81367887282196) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5033271307) (lf 1671331) (lf 5033271307) (lf 5033271307)) (node (lf 15771984011) (lf 1135007173736103990) (lf 15771984011) (lf 15771984011)) (node (lf 104575551798932480008470554) (lf 972882534818578482) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 3326211) (lf 882803388063301668) (lf 3326211) (lf 3326211))) (node (node (lf 9731956877) (lf 864770300809052176) (lf 9731956877) (lf 9731956877)) (node (lf 65424767508519) (lf 963882483328925760) (lf 65424767508519) (lf 65424767508519)) (node (lf 942183) (lf 1004423677678944344) (lf 942183) (lf 942183)) (node (lf 3359035) (lf 972868784883204134) (lf 3359035) (lf 3359035))) (node (node (lf 3959660571) (lf 15033171992) (lf 3959660571) (lf 3959660571)) (node (lf 11806492703664705601592) (lf 122604673597448) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990771) (lf 1098953083654209544) (lf 1990771) (lf 1990771)) (node (lf 3441009) (lf 7305793459875714990136) (lf 3441009) (lf 3441009)))) (node (node (node (lf 7158066364012550996100) (lf 1597480) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 12885426216) (lf 15100813457) (lf 15100813457)) (node (lf 100949364644900102929432590) (lf 120959097602084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141304224719069) (lf 9002812830075578630164) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1206973497100812292) (lf 15033172035) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16040452267) (lf 123158993993824) (lf 16040452267) (lf 16040452267)) (node (lf 53332555816989) (lf 1062972119954849848) (lf 53332555816989) (lf 53332555816989)) (node (lf 3522833) (lf 5369200676) (lf 3522833) (lf 3522833))) (node (node (lf 14161191059) (lf 1134986279256981520) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 9298167925027583557696) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 13208400242012120989734) (lf 6789068426640514777096) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3293509) (lf 8707854085975643488294) (lf 3293509) (lf 3293509))) (node (node (lf 8043618171440365453450) (lf 7084333436405832597532) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1613893) (lf 1004418174752014344) (lf 1613893) (lf 1613893)) (node (lf 2007157) (lf 6124985642184786214924) (lf 2007157) (lf 2007157)) (node (lf 3391869) (lf 1062950674377605176) (lf 3391869) (lf 3391869)))) (node (node (node (lf 13221601413) (lf 12080930928) (lf 13221601413) (lf 13221601413)) (node (lf 1368103) (lf 917544) (lf 1368103) (lf 1368103)) (node (lf 12470404365078690807826) (lf 1004413778718703654) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 2105567) (lf 990873288056471572) (lf 2105567) (lf 2105567))) (node (node (lf 13758472325) (lf 9663873040) (lf 13758472325) (lf 13758472325)) (node (lf 11289920813158002606098) (lf 9297996782744185028662) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1008927827197264028) (lf 1004418178778546244) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 3440927) (lf 120952453726244) (lf 3440927) (lf 3440927))) (node (node (lf 99516339626117) (lf 95665028186136) (lf 99516339626117) (lf 99516339626117)) (node (lf 33539064487979) (lf 117661569302606) (lf 33539064487979) (lf 33539064487979)) (node (lf 9224444023324234301610) (lf 747672308961034248) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293521) (lf 972870983906623530) (lf 3293521) (lf 3293521))) (node (node (lf 121506572230805) (lf 8264979100320919928860) (lf 121506572230805) (lf 121506572230805)) (node (lf 14430036103) (lf 1004403881369075724) (lf 14430036103) (lf 14430036103)) (node (lf 7986667575) (lf 6789149493632830849036) (lf 7986667575) (lf 7986667575)) (node (lf 734172510832263184) (lf 990900775847247932) (lf 734172510832263184) (lf 734172510832263184)))) (node (node (node (lf 7305658333200028598407) (lf 1008908582051905594) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 31338833158153) (lf 13691633710) (lf 31338833158153) (lf 31338833158153)) (node (lf 103367511432038939215052822) (lf 1004410480452206634) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8657969249) (lf 9003074038853966594068) (lf 8657969249) (lf 8657969249))) (node (node (lf 13892706443) (lf 95667175669776) (lf 13892706443) (lf 13892706443)) (node (lf 8929061900174174208146) (lf 7600923351756606799930) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53332555800609) (lf 972888583004946506) (lf 53332555800609) (lf 53332555800609)) (node (lf 3260715) (lf 801731998506172454) (lf 3260715) (lf 3260715))) (node (node (lf 14429905047) (lf 1135009369000722456) (lf 14429905047) (lf 14429905047)) (node (lf 68723839311901) (lf 123159932829786) (lf 68723839311901) (lf 68723839311901)) (node (lf 7584210991) (lf 7231952413996934955016) (lf 7584210991) (lf 7584210991)) (node (lf 3408225) (lf 9002920932959310135346) (lf 3408225) (lf 3408225))) (node (node (lf 188431) (lf 10469900316) (lf 188431) (lf 188431)) (node (lf 120410416455883) (lf 882810540257738772) (lf 120410416455883) (lf 120410416455883)) (node (lf 1777849) (lf 76971183144972) (lf 1777849) (lf 1777849)) (node (lf 100066497314840) (lf 990899676335702084) (lf 100066497314840) (lf 100066497314840))))) (node (node (node (node (lf 1204357) (lf 927831143905607708) (lf 990910671452045392) (lf 1204357)) (node (lf 4362346525) (lf 138550545711144) (lf 4362346525) (lf 4362346525)) (node (lf 121509793800333) (lf 107764957872164) (lf 121509793800333) (lf 121509793800333)) (node (lf 70926889492541) (lf 747678906030800916) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10403029131) (lf 138552156643452) (lf 10403029131) (lf 10403029131)) (node (lf 1941675) (lf 1008908583192756282) (lf 1941675) (lf 1941675)) (node (lf 138003542139091) (lf 1099000916571226162) (lf 138003542139091) (lf 138003542139091)) (node (lf 3260681) (lf 882806686598234148) (lf 3260681) (lf 3260681))) (node (node (lf 10805715081) (lf 113259361976336) (lf 10805715081) (lf 10805715081)) (node (lf 93694038668630720082395158) (lf 8265069192104676802624) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1925315) (lf 1099000919121363032) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 882796791798988838) (lf 3350935) (lf 3350935))) (node (node (lf 6107127819) (lf 123152819290136) (lf 6107127819) (lf 6107127819)) (node (lf 12953526433) (lf 860288693024784392) (lf 12953526433) (lf 12953526433)) (node (lf 8255332403) (lf 9002893888271801679880) (lf 8255332403) (lf 8255332403)) (node (lf 3539313) (lf 7969876246530466807864) (lf 3539313) (lf 3539313)))) (node (node (node (lf 2483101701) (lf 10939662376) (lf 2483101701) (lf 2483101701)) (node (lf 303139) (lf 1671208) (lf 303139) (lf 303139)) (node (lf 999912930287337614) (lf 134153237332004) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1153060609606975724) (lf 7453313349478921994260) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 86321394720907) (lf 917571) (lf 86321394720907) (lf 86321394720907)) (node (lf 131403384971431) (lf 1008919578309034062) (lf 131403384971431) (lf 131403384971431)) (node (lf 1567320846489067548) (lf 122608700391484) (lf 1567320846489067548) (lf 1567320846489067548)) (node (lf 3293461) (lf 129749620326436) (lf 3293461) (lf 3293461))) (node (node (lf 14161240211) (lf 1008892084880637976) (lf 14161240211) (lf 14161240211)) (node (lf 35737953558569) (lf 1008919579919646798) (lf 35737953558569) (lf 35737953558569)) (node (lf 7449960491) (lf 8117233999950018412552) (lf 7449960491) (lf 7449960491)) (node (lf 3227975) (lf 9002812842170206535722) (lf 3227975) (lf 3227975))) (node (node (lf 33537319477261) (lf 864790094971142172) (lf 33537319477261) (lf 33537319477261)) (node (lf 1459221259480481796) (lf 1004423672310235144) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 204517015437412) (lf 666609716033650700) (lf 204517015437412) (lf 204517015437412)) (node (lf 3359103) (lf 8707836081472738623544) (lf 3359103) (lf 3359103)))) (node (node (node (lf 2617319431) (lf 864791194952532022) (lf 2617319431) (lf 2617319431)) (node (lf 30239724199943) (lf 1135030259721961512) (lf 30239724199943) (lf 30239724199943)) (node (lf 133605092909203) (lf 1004418176765280294) (lf 133605092909203) (lf 133605092909203)) (node (lf 2056415) (lf 7969876226739257507860) (lf 2056415) (lf 2056415))) (node (node (lf 1140973579) (lf 6862891436130552741904) (lf 1140973579) (lf 1140973579)) (node (lf 100617462112403) (lf 9298023804341949300790) (lf 100617462112403) (lf 100617462112403)) (node (lf 1135030266232406172) (lf 1004423676336767044) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 3178789) (lf 1098999263142838308) (lf 3178789) (lf 3178789))) (node (node (lf 98966046916740) (lf 1474584) (lf 98966046916740) (lf 98966046916740)) (node (lf 94905178124558541550665754) (lf 138552290541646) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 13429788193594314408036) (lf 6789167505832317108232) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3342675) (lf 828760191998033970) (lf 3342675) (lf 3342675))) (node (node (lf 121506840682637) (lf 8043645193033766928412) (lf 121506840682637) (lf 121506840682637)) (node (lf 13356277897) (lf 945860934504169484) (lf 13356277897) (lf 13356277897)) (node (lf 16577880279) (lf 8117315066942334484492) (lf 16577880279) (lf 16577880279)) (node (lf 837759150552727568) (lf 118753162035260) (lf 837759150552727568) (lf 837759150552727568)))) (node (node (node (lf 22541666230281) (lf 927847087293972544) (lf 22541666230281) (lf 22541666230281)) (node (lf 1400875) (lf 8265069182209072152622) (lf 1400875) (lf 1400875)) (node (lf 9076798002144061571222) (lf 1004423674591936554) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 17249050849) (lf 91263491948580) (lf 17249050849) (lf 17249050849))) (node (node (lf 7600842263877932630150) (lf 12080775184) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 134702322573461) (lf 9298023806540972556346) (lf 134702322573461) (lf 134702322573461)) (node (lf 106390194929471084095471648) (lf 122609640030288) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3457327) (lf 828753594928267302) (lf 3457327) (lf 3457327))) (node (node (lf 31337759285257) (lf 981890277923356696) (lf 31337759285257) (lf 31337759285257)) (node (lf 1564735) (lf 138553498501216) (lf 1564735) (lf 1564735)) (node (lf 7449731119) (lf 7748461248061741924360) (lf 7449731119) (lf 7449731119)) (node (lf 3514795) (lf 8117540267814424346674) (lf 3514795) (lf 3514795))) (node (node (lf 1319055) (lf 9298167905236374257692) (lf 1319055) (lf 1319055)) (node (lf 120410282221707) (lf 972882532805312532) (lf 120410282221707) (lf 120410282221707)) (node (lf 8389615675) (lf 7969876222341210996748) (lf 8389615675) (lf 8389615675)) (node (lf 113262784528408) (lf 9002956971651933814852) (lf 113262784528408) (lf 113262784528408))))) (node (node (node (node (lf 1204359) (lf 89620667564060) (lf 1099008059235991632) (lf 1204359)) (node (lf 6509830169) (lf 1135007169977434152) (lf 6509830169) (lf 6509830169)) (node (lf 990904631520952460) (lf 111063492804644) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 68726792364093) (lf 9002758786880050085908) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 11476885643) (lf 1008919579315667022) (lf 11476885643) (lf 11476885643)) (node (lf 25841409253391) (lf 927847088434823232) (lf 25841409253391) (lf 25841409253391)) (node (lf 138003407855819) (lf 1004411580903374904) (lf 138003407855819) (lf 138003407855819)) (node (lf 3195149) (lf 945857082320945188) (lf 3195149) (lf 3195149))) (node (node (lf 3422724115) (lf 117657408552976) (lf 3422724115) (lf 3422724115)) (node (lf 101717107957911) (lf 119859653066816) (lf 101717107957911) (lf 101717107957911)) (node (lf 133056612024482) (lf 5460866824533992112136) (lf 133056612024482) (lf 133056612024482)) (node (lf 3473729) (lf 9002893904764476096550) (lf 3473729) (lf 3473729))) (node (node (lf 10537361547) (lf 837755296490520604) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 1004410478170505224) (lf 565315) (lf 565315)) (node (lf 16443662547) (lf 945830694042075144) (lf 16443662547) (lf 16443662547)) (node (lf 3277173) (lf 891813886658396216) (lf 3277173) (lf 3277173)))) (node (node (node (lf 4630618117) (lf 11677491246) (lf 4630618117) (lf 4630618117)) (node (lf 1368227) (lf 13825065000) (lf 1368227) (lf 1368227)) (node (lf 62128917192783) (lf 1004400584578973734) (lf 62128917192783) (lf 62128917192783)) (node (lf 1153060609204256988) (lf 8117396136133673811988) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 112710479093899) (lf 1135024764781297750) (lf 112710479093899) (lf 112710479093899)) (node (lf 12953444497) (lf 15033860192) (lf 12953444497) (lf 12953444497)) (node (lf 139103053766861) (lf 134153237332028) (lf 139103053766861) (lf 139103053766861)) (node (lf 3490073) (lf 1062957271447273508) (lf 3490073) (lf 3490073))) (node (node (lf 15944596496403) (lf 13690535960) (lf 15944596496403) (lf 15944596496403)) (node (lf 1405158271937331240) (lf 1671280) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 16846266603) (lf 74770817515528) (lf 16846266603) (lf 16846266603)) (node (lf 3195211) (lf 7969822195638356869162) (lf 3195211) (lf 3195211))) (node (node (lf 51131384569869) (lf 981883685282988060) (lf 51131384569869) (lf 51131384569869)) (node (lf 1630279) (lf 1099000913752653832) (lf 1630279) (lf 1630279)) (node (lf 16443662517) (lf 76969840771084) (lf 16443662517) (lf 16443662517)) (node (lf 3539327) (lf 891820483057057852) (lf 3539327) (lf 3539327)))) (node (node (node (lf 10134560903) (lf 1008906383028650038) (lf 10134560903) (lf 10134560903)) (node (lf 100617059360903) (lf 12081020974) (lf 100617059360903) (lf 100617059360903)) (node (lf 1089988771729391762) (lf 1004423674323501094) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 2023615) (lf 9002920916466635718676) (lf 2023615) (lf 2023615))) (node (node (lf 3154239499) (lf 98965710503952) (lf 3154239499) (lf 3154239499)) (node (lf 133602810945683) (lf 117659958689846) (lf 133602810945683) (lf 133602810945683)) (node (lf 778327) (lf 1099000917779185732) (lf 778327) (lf 778327)) (node (lf 3309861) (lf 7231889380094826070054) (lf 3309861) (lf 3309861))) (node (node (lf 3691192343) (lf 864791188308672536) (lf 3691192343) (lf 3691192343)) (node (lf 855786745484361882) (lf 8265123242996786741326) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 16980484331) (lf 8117333079141820743688) (lf 16980484331) (lf 16980484331)) (node (lf 3391835) (lf 97861904072754) (lf 3391835) (lf 3391835))) (node (node (lf 990879889489084564) (lf 981896879422521372) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1777861) (lf 1004423672578670604) (lf 1777861) (lf 1777861)) (node (lf 16577896633) (lf 9002812825677532119052) (lf 16577896633) (lf 16577896633)) (node (lf 10939924496) (lf 990910671452045372) (lf 10939924496) (lf 10939924496)))) (node (node (node (lf 9740061028098481635332) (lf 13087801408) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 10994736881380318601250) (lf 11677859886) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 53332287348761) (lf 105015306321970) (lf 53332287348761) (lf 53332287348761)) (node (lf 17248821441) (lf 972868784883023908) (lf 17248821441) (lf 17248821441))) (node (node (lf 44531361898505) (lf 100065222246416) (lf 44531361898505) (lf 44531361898505)) (node (lf 1098979476296319124) (lf 123157785346106) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 9445746397716005191840) (lf 134155384815696) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3227955) (lf 7748461264554416341030) (lf 3227955) (lf 3227955))) (node (node (lf 84626873552489231146975240) (lf 113263388508184) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516143) (lf 1135026961187209306) (lf 516143) (lf 516143)) (node (lf 131407344681134) (lf 9002839845076273135624) (lf 131407344681134) (lf 131407344681134)) (node (lf 3539303) (lf 882806686598266936) (lf 3539303) (lf 3539303))) (node (node (lf 1269903) (lf 112161863352360) (lf 1269903) (lf 1269903)) (node (lf 8634058124478226456770) (lf 1098959680724262932) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16980599019) (lf 945832893065330700) (lf 16980599019) (lf 16980599019)) (node (lf 123158389325848) (lf 8707854102468317904964) (lf 123158389325848) (lf 123158389325848)))))) (node (node (node (node (node (lf 286725) (lf 98966515769372) (lf 972888576092667978) (lf 286725)) (node (lf 1826967) (lf 105565196386344) (lf 1826967) (lf 1826967)) (node (lf 121509793849541) (lf 122606955348004) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846250203) (lf 8117540246923703418892) (lf 16846250203) (lf 16846250203))) (node (node (lf 1138699) (lf 1135012670153392192) (lf 1138699) (lf 1138699)) (node (lf 15772016811) (lf 864791196093382710) (lf 15772016811) (lf 15772016811)) (node (lf 1843417) (lf 1004413779524010034) (lf 1843417) (lf 1843417)) (node (lf 3285391) (lf 93462515236900) (lf 3285391) (lf 3285391))) (node (node (lf 10035389081661512728584) (lf 105562780467216) (lf 10035389081661512728584) (lf 10035389081661512728584)) (node (lf 31339772796967) (lf 1135009369001164858) (lf 31339772796967) (lf 31339772796967)) (node (lf 942181) (lf 1098993770618060882) (lf 942181) (lf 942181)) (node (lf 3424567) (lf 891803990382575654) (lf 3424567) (lf 3424567))) (node (node (lf 84628054252200188107194376) (lf 1008919572671741976) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1581121) (lf 860268901815189512) (lf 1581121) (lf 1581121)) (node (lf 13577380161132323242064) (lf 972852292208787464) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3285391) (lf 972878680487854136) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1597579) (lf 13691543592) (lf 1597579) (lf 1597579)) (node (lf 12953329821) (lf 1135009369000722472) (lf 12953329821) (lf 12953329821)) (node (lf 44535523139655) (lf 122609640030244) (lf 44535523139655) (lf 44535523139655)) (node (lf 114852675792886373586534460) (lf 6789203541226405904404) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15944059559947) (lf 14631067738) (lf 15944059559947) (lf 15944059559947)) (node (lf 11142328850567594819598) (lf 113263389343822) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 9224371956382669815962) (lf 972882535221231672) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3440913) (lf 107756703416356) (lf 3440913) (lf 3440913))) (node (node (lf 10134659219) (lf 963849492611383312) (lf 10134659219) (lf 10134659219)) (node (lf 135801968320663) (lf 8265123235300205346880) (lf 135801968320663) (lf 135801968320663)) (node (lf 7852564517) (lf 630578719991365640) (lf 7852564517) (lf 7852564517)) (node (lf 3195205) (lf 1062940778772955174) (lf 3195205) (lf 3195205))) (node (node (lf 12550627467) (lf 1134992876326158364) (lf 12550627467) (lf 12550627467)) (node (lf 1630403) (lf 105012487913480) (lf 1630403) (lf 1630403)) (node (lf 16846315699) (lf 8117513223126915891208) (lf 16846315699) (lf 16846315699)) (node (lf 3187075) (lf 945857082321141816) (lf 3187075) (lf 3187075)))) (node (node (node (lf 10000343173) (lf 13691682979) (lf 10000343173) (lf 10000343173)) (node (lf 1315106069458231330) (lf 14362001448) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 1728595) (lf 1004410480183771174) (lf 1728595) (lf 1728595)) (node (lf 2105595) (lf 909808493555843092) (lf 2105595) (lf 2105595))) (node (node (lf 112710479126669) (lf 702640708586242064) (lf 112710479126669) (lf 112710479126669)) (node (lf 63225878470707) (lf 1135030263480287328) (lf 63225878470707) (lf 63225878470707)) (node (lf 139103322218653) (lf 1004413780731969604) (lf 139103322218653) (lf 139103322218653)) (node (lf 3490077) (lf 972888576092618788) (lf 3490077) (lf 3490077))) (node (node (lf 1243008891726479364) (lf 864786790262095896) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 12953526453) (lf 1135026966556016730) (lf 12953526453) (lf 12953526453)) (node (lf 16846250187) (lf 1062924286098178056) (lf 16846250187) (lf 16846250187)) (node (lf 3457359) (lf 1098971775351881770) (lf 3457359) (lf 3457359))) (node (node (lf 85837127663780156267462668) (lf 8264961085922410414108) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736550504384708614) (lf 860280996711710732) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7986896951) (lf 1098955282677268492) (lf 7986896951) (lf 7986896951)) (node (lf 13691543619) (lf 1062957271447273532) (lf 13691543619) (lf 13691543619)))) (node (node (node (lf 11208417415) (lf 927843788759089210) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 105564793733166) (lf 31338833174565) (lf 31338833174565)) (node (lf 65426915254343) (lf 105014769451050) (lf 65426915254343) (lf 65426915254343)) (node (lf 8658067569) (lf 9002956945263654748180) (lf 8658067569) (lf 8658067569))) (node (node (lf 11745239183) (lf 1008885487810969616) (lf 11745239183) (lf 11745239183)) (node (lf 6863008549520194945170) (lf 8265105215404137693238) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1827023) (lf 1004423676470984774) (lf 1827023) (lf 1827023)) (node (lf 3457321) (lf 801731997163995174) (lf 3457321) (lf 3457321))) (node (node (lf 14429642899) (lf 864793387331960856) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026781) (lf 123159664394326) (lf 35738222026781) (lf 35738222026781)) (node (lf 7584211051) (lf 8117369107938839773192) (lf 7584211051) (lf 7584211051)) (node (lf 3342685) (lf 9002893911361545863218) (lf 3342685) (lf 3342685))) (node (node (lf 270359) (lf 117658213859356) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 860278798225293332) (lf 1663051) (lf 1663051)) (node (lf 2007225) (lf 8117396131735627300876) (lf 2007225) (lf 2007225)) (node (lf 89620666875928) (lf 7969903274725300846660) (lf 89620666875928) (lf 89620666875928))))) (node (node (node (node (lf 77978150488493595035746308) (lf 837759151358033948) (lf 8117540281008563880010) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 117659824472104) (lf 1318945) (lf 1318945)) (node (lf 121509793849485) (lf 122607894986788) (lf 121509793849485) (lf 121509793849485)) (node (lf 2072701) (lf 81369229459476) (lf 2072701) (lf 2072701))) (node (node (lf 2885902347) (lf 1671363) (lf 2885902347) (lf 2885902347)) (node (lf 129205167055019) (lf 864793395116638266) (lf 129205167055019) (lf 129205167055019)) (node (lf 104576584825608357357961242) (lf 1004423675128807474) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3178761) (lf 97861903990820) (lf 3178761) (lf 3178761))) (node (node (lf 9731956873) (lf 9298023783451228373008) (lf 9731956873) (lf 9731956873)) (node (lf 30239992635415) (lf 1008918479602712640) (lf 30239992635415) (lf 30239992635415)) (node (lf 942187) (lf 1062968272133914712) (lf 942187) (lf 942187)) (node (lf 3391803) (lf 990883183661121574) (lf 3391803) (lf 3391803))) (node (node (lf 6107144219) (lf 917528) (lf 6107144219) (lf 6107144219)) (node (lf 96718788228421268288241696) (lf 860278797419986952) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 7852679251) (lf 882780299124572168) (lf 7852679251) (lf 7852679251)) (node (lf 3457393) (lf 7453367412465659838520) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1089541) (lf 119857706909736) (lf 1089541) (lf 1089541)) (node (lf 15101075617) (lf 1008911876090232872) (lf 15101075617) (lf 15101075617)) (node (lf 131405532717255) (lf 122610311200804) (lf 131405532717255) (lf 131405532717255)) (node (lf 141304224653533) (lf 828743699323617300) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1206980094371930122) (lf 15033983072) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 11745419407) (lf 13691682928) (lf 11745419407) (lf 11745419407)) (node (lf 68725718605853) (lf 1098983324787834936) (lf 68725718605853) (lf 68725718605853)) (node (lf 3178773) (lf 115454224334884) (lf 3178773) (lf 3178773))) (node (node (lf 12013723795) (lf 837755296490422296) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 1135012667536048192) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1925227) (lf 666607515668217864) (lf 1925227) (lf 1925227)) (node (lf 3342661) (lf 9003001991155533185062) (lf 3342661) (lf 3342661))) (node (node (lf 1286173) (lf 95667980976156) (lf 1286173) (lf 1286173)) (node (lf 178127595151426) (lf 972882532000006152) (lf 178127595151426) (lf 178127595151426)) (node (lf 1675407238955417700) (lf 6789068428839538032652) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3416479) (lf 1098979471933440056) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221666949) (lf 138550546030716) (lf 13221666949) (lf 13221666949)) (node (lf 30239724216359) (lf 16912449576) (lf 30239724216359) (lf 30239724216359)) (node (lf 12470512451469747699730) (lf 105014501179430) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 2105535) (lf 1062930883168141332) (lf 2105535) (lf 2105535))) (node (node (lf 13758603405) (lf 1008885487810838544) (lf 13758603405) (lf 13758603405)) (node (lf 11289920815357025861650) (lf 918839889314185270) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1135030266232520860) (lf 972885284470063172) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 3473695) (lf 129749620490276) (lf 3473695) (lf 3473695))) (node (node (lf 810733704834072708) (lf 100067638165528) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 32439015923739) (lf 119860592590926) (lf 32439015923739) (lf 32439015923739)) (node (lf 1941613) (lf 747672310303211528) (lf 1941613) (lf 1941613)) (node (lf 3162451) (lf 990885382684540970) (lf 3162451) (lf 3162451))) (node (node (lf 121506572230797) (lf 837755300114546716) (lf 121506572230797) (lf 121506572230797)) (node (lf 963883583311200390) (lf 105012756185100) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 2023667) (lf 747674507984289804) (lf 2023667) (lf 2023667)) (node (lf 89619861667856) (lf 111056043720764) (lf 89619861667856) (lf 89619861667856)))) (node (node (node (lf 1122313) (lf 102265521045562) (lf 1122313) (lf 1122313)) (node (lf 1333096278779019300) (lf 1008918478394753070) (lf 1333096278779019300) (lf 1333096278779019300)) (node (lf 119311441748167) (lf 1004418177033715754) (lf 119311441748167) (lf 119311441748167)) (node (lf 8657969217) (lf 765703198936973348) (lf 8657969217) (lf 8657969217))) (node (node (lf 11745222791) (lf 837768496401563664) (lf 11745222791) (lf 11745222791)) (node (lf 8929061901273685835922) (lf 105565599039546) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 53332287299617) (lf 1004421477716131914) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309867) (lf 8117369124431514189862) (lf 3309867) (lf 3309867))) (node (node (lf 963870385950048390) (lf 112163071459352) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1423172670715281436) (lf 14630649946) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 7449960495) (lf 7305739390291907379208) (lf 7449960495) (lf 7449960495)) (node (lf 3440993) (lf 972875381953134642) (lf 3440993) (lf 3440993))) (node (node (lf 86441664369572614215221262) (lf 138548935098396) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 129206509478091) (lf 1004410478975811604) (lf 129206509478091) (lf 129206509478091)) (node (lf 1153056760913395896) (lf 972854491232043020) (lf 1153056760913395896) (lf 1153056760913395896)) (node (lf 102265520603160) (lf 1062957271447371844) (lf 102265520603160) (lf 102265520603160))))) (node (node (node (node (lf 1335429) (lf 10940022812) (lf 1098997064119550032) (lf 1335429)) (node (lf 6509830173) (lf 837769590141796392) (lf 6509830173) (lf 6509830173)) (node (lf 130305886822541) (lf 122608700391460) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329366109) (lf 747678907372978196) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11476770955) (lf 1008919572671741987) (lf 11476770955) (lf 11476770955)) (node (lf 1941645) (lf 102266661896250) (lf 1941645) (lf 1941645)) (node (lf 121510733439131) (lf 105015708975160) (lf 121510733439131) (lf 121510733439131)) (node (lf 3293449) (lf 891813885987192868) (lf 3293449) (lf 3293449))) (node (node (lf 720655664502898824) (lf 7896134284241535614992) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 93696104730989123407855638) (lf 927847083871420480) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1925283) (lf 1062972122370768988) (lf 1925283) (lf 1925283)) (node (lf 3375425) (lf 7969876236634862157862) (lf 3375425) (lf 3375425))) (node (node (lf 6107389979) (lf 1135030259721961496) (lf 6107389979) (lf 6107389979)) (node (lf 17248559289) (lf 1004403881100640264) (lf 17248559289) (lf 17248559289)) (node (lf 7718199347) (lf 891787498379329544) (lf 7718199347) (lf 7718199347)) (node (lf 3178869) (lf 8117450199120411656248) (lf 3178869) (lf 3178869)))) (node (node (node (lf 4630585349) (lf 138549404860456) (lf 4630585349) (lf 4630585349)) (node (lf 319523) (lf 117661435084840) (lf 319523) (lf 319523)) (node (lf 1071978770998050958) (lf 134155384815652) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1153060609606975708) (lf 828743700665794580) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 9731940491) (lf 1597552) (lf 9731940491) (lf 9731940491)) (node (lf 8781505959233624260750) (lf 113261778174030) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 123709890977997) (lf 122609640030268) (lf 123709890977997) (lf 123709890977997)) (node (lf 3326229) (lf 134148203708452) (lf 3326229) (lf 3326229))) (node (node (lf 14161436819) (lf 1134992876326060056) (lf 14161436819) (lf 14161436819)) (node (lf 35737953558553) (lf 14362968150) (lf 35737953558553) (lf 35737953558553)) (node (lf 8255266859) (lf 9002677715489687502856) (lf 8255266859) (lf 8255266859)) (node (lf 3260743) (lf 828755793951522858) (lf 3260743) (lf 3260743))) (node (node (lf 33537050976269) (lf 112162266906652) (lf 33537050976269) (lf 33537050976269)) (node (lf 1459221259480481796) (lf 1062954524547579912) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1675407238955417700) (lf 9002677717688710758412) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3383707) (lf 9002983986652628320312) (lf 3383707) (lf 3383707)))) (node (node (node (lf 4764803079) (lf 112162401181750) (lf 4764803079) (lf 4764803079)) (node (lf 56628540203047) (lf 837768498414829614) (lf 56628540203047) (lf 56628540203047)) (node (lf 133605361344659) (lf 972882534013272102) (lf 133605361344659) (lf 133605361344659)) (node (lf 2056383) (lf 9002893894868871446548) (lf 2056383) (lf 2056383))) (node (node (lf 1140973575) (lf 7084252365015470014480) (lf 1140973575) (lf 1140973575)) (node (lf 133602945179827) (lf 927853685638807606) (lf 133602945179827) (lf 133602945179827)) (node (lf 1826911) (lf 1062957277017636932) (lf 1826911) (lf 1826911)) (node (lf 3195173) (lf 1099008059235991588) (lf 3195173) (lf 3195173))) (node (node (lf 810733704834072708) (lf 123157382692888) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 94905178124558541550600218) (lf 8265105228598277226574) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1639371844329750628) (lf 765686707470549000) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3424599) (lf 7231952437086679138354) (lf 3424599) (lf 3424599))) (node (node (lf 121506572181645) (lf 8265006121918684200988) (lf 121506572181645) (lf 121506572181645)) (node (lf 1777863) (lf 1004418175020449804) (lf 1777863) (lf 1777863)) (node (lf 16577880247) (lf 9002758782482003574796) (lf 16577880247) (lf 16577880247)) (node (lf 864780748316999696) (lf 120952453726268) (lf 864780748316999696) (lf 864780748316999696)))) (node (node (node (lf 79790579942186610048679940) (lf 927848738507571264) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 32438747488267) (lf 117659421818926) (lf 32438747488267) (lf 32438747488267)) (node (lf 9076798002144061472918) (lf 1099000916034355242) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17249050817) (lf 882796790993436708) (lf 17249050817) (lf 17249050817))) (node (node (lf 1187857) (lf 1008905282241953808) (lf 1187857) (lf 1187857)) (node (lf 134702591025301) (lf 13691732026) (lf 134702591025301) (lf 134702591025301)) (node (lf 106390194929471083827036192) (lf 118760074313808) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 3506479) (lf 7231952430489609371686) (lf 3506479) (lf 3506479))) (node (node (lf 48929945329673) (lf 1008911876090232856) (lf 48929945329673) (lf 48929945329673)) (node (lf 532543) (lf 16912449648) (lf 532543) (lf 532543)) (node (lf 16040943823) (lf 7969822176946659196936) (lf 16040943823) (lf 16040943823)) (node (lf 3539297) (lf 9002983983354093436978) (lf 3539297) (lf 3539297))) (node (node (lf 1564833) (lf 1134992876326748188) (lf 1564833) (lf 1564833)) (node (lf 129206375243915) (lf 1004423673115541524) (lf 129206375243915) (lf 129206375243915)) (node (lf 8255332411) (lf 8117450174931155845132) (lf 8255332411) (lf 8255332411)) (node (lf 1597464) (lf 8117540277710028996676) (lf 1597464) (lf 1597464))))) (node (node (node (node (lf 1335431) (lf 1134996726765027356) (lf 8117540285406610391122) (lf 1335431)) (node (lf 4362346513) (lf 864793387331960872) (lf 4362346513) (lf 4362346513)) (node (lf 1062962225558880396) (lf 122609103093796) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 114852675792889672658419804) (lf 6789167512429386874900) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 13624369291) (lf 113260637323342) (lf 13624369291) (lf 13624369291)) (node (lf 61026049810471) (lf 12886376512) (lf 61026049810471) (lf 61026049810471)) (node (lf 9224371956933029675210) (lf 909832140437930040) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3244301) (lf 972878680487821348) (lf 3244301) (lf 3244301))) (node (node (lf 5570207763) (lf 119856431841296) (lf 5570207763) (lf 5570207763)) (node (lf 135802102669491) (lf 123158187999296) (lf 135802102669491) (lf 135802102669491)) (node (lf 7852630117) (lf 630578717038575624) (lf 7852630117) (lf 7852630117)) (node (lf 3506497) (lf 891803991053746214) (lf 3506497) (lf 3506497))) (node (node (lf 12550643867) (lf 864776894657396764) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 891817738707189768) (lf 581699) (lf 581699)) (node (lf 16443662515) (lf 972852292208951304) (lf 16443662515) (lf 16443662515)) (node (lf 3309941) (lf 7748524324844804292664) (lf 3309941) (lf 3309941)))) (node (node (node (lf 2483200005) (lf 1008913530592428078) (lf 2483200005) (lf 2483200005)) (node (lf 1400995) (lf 981897974504865832) (lf 1400995) (lf 1400995)) (node (lf 53331750412305) (lf 860288695038050342) (lf 53331750412305) (lf 53331750412305)) (node (lf 1056879) (lf 8707691946493453205524) (lf 1056879) (lf 1056879))) (node (node (lf 13758472331) (lf 1135026963804553306) (lf 13758472331) (lf 13758472331)) (node (lf 1581201) (lf 1474672) (lf 1581201) (lf 1581201)) (node (lf 121510733389981) (lf 134155384815676) (lf 121510733389981) (lf 121510733389981)) (node (lf 3522841) (lf 1098986069003108388) (lf 3522841) (lf 3522841))) (node (node (lf 15944596496389) (lf 113254932480024) (lf 15944596496389) (lf 15944596496389)) (node (lf 1405154423445192728) (lf 16913105020) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 15906726091) (lf 882780298319003656) (lf 15906726091) (lf 15906726091)) (node (lf 3244363) (lf 882798990016872490) (lf 3244363) (lf 3244363))) (node (node (lf 85835946946058649289785356) (lf 1008905283047260188) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 56630687883271) (lf 860268902083624972) (lf 56630687883271) (lf 56630687883271)) (node (lf 139104664576181) (lf 882782497342259212) (lf 139104664576181) (lf 139104664576181)) (node (lf 89619861889040) (lf 909834881834975292) (lf 89619861889040) (lf 89619861889040)))) (node (node (node (lf 11208302727) (lf 100066497790006) (lf 11208302727) (lf 11208302727)) (node (lf 819750800901554310) (lf 1135006073821823022) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 1089990970752647314) (lf 1062954526560845862) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 1958111) (lf 972858889278717972) (lf 1958111) (lf 1958111))) (node (node (lf 3154239495) (lf 837748699420753936) (lf 3154239495) (lf 3154239495)) (node (lf 102816619585683) (lf 119858981978166) (lf 102816619585683) (lf 102816619585683)) (node (lf 778319) (lf 1004413780866187334) (lf 778319) (lf 778319)) (node (lf 3326245) (lf 7453250308979743342630) (lf 3326245) (lf 3326245))) (node (node (lf 5838675991) (lf 12214255640) (lf 5838675991) (lf 5838675991)) (node (lf 1126004372998078634) (lf 1008919573745631310) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 15906726093) (lf 6789203534629336137736) (lf 15906726093) (lf 15906726093)) (node (lf 3473755) (lf 1062947375842558002) (lf 3473755) (lf 3473755))) (node (node (lf 990879889489084556) (lf 1008918477186793500) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14564237449) (lf 1098983321835044876) (lf 14564237449) (lf 14564237449)) (node (lf 2023641) (lf 828739301277106188) (lf 2023641) (lf 2023641)) (node (lf 13087408144) (lf 1098997064119550012) (lf 13087408144) (lf 13087408144)))) (node (node (node (lf 9740061028098951421956) (lf 963875884313002048) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 10994736874783047434250) (lf 138550143057966) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 189121973370904) (lf 122607492366386) (lf 189121973370904) (lf 189121973370904)) (node (lf 3162371) (lf 990883183660941348) (lf 3162371) (lf 3162371))) (node (node (lf 44531361882121) (lf 7084387473004291375120) (lf 44531361882121) (lf 44531361882121)) (node (lf 1098979476296319124) (lf 12483166266) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1153045214564941984) (lf 972892981051457618) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3277107) (lf 7969822193439333613606) (lf 3277107) (lf 3277107))) (node (node (lf 84628054144109948558278664) (lf 1671192) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1581247) (lf 1135030259722092640) (lf 1581247) (lf 1581247)) (node (lf 62129856946257) (lf 882780298319200264) (lf 62129856946257) (lf 62129856946257)) (node (lf 3178861) (lf 891813885987225656) (lf 3178861) (lf 3178861))) (node (node (lf 1564827) (lf 11677319208) (lf 1564827) (lf 1564827)) (node (lf 8043708269824413548682) (lf 1099000914557960212) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16980599003) (lf 972854491232206860) (lf 16980599003) (lf 16980599003)) (node (lf 10939662360) (lf 9003074065242245660740) (lf 10939662360) (lf 10939662360)))))) (node (node (node (node (node (lf 90119) (lf 98966986522652) (lf 990902974870585418) (lf 90119)) (node (lf 1564815) (lf 13691682856) (lf 1564815) (lf 1564815)) (node (lf 130305886871749) (lf 105015306240036) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846250171) (lf 747678904554389524) (lf 16846250171) (lf 16846250171))) (node (node (lf 1812045835) (lf 113263389204558) (lf 1812045835) (lf 1812045835)) (node (lf 12550758539) (lf 112162401321014) (lf 12550758539) (lf 12550758539)) (node (lf 1794139) (lf 122607492530226) (lf 1794139) (lf 1794139)) (node (lf 3293443) (lf 93463857414180) (lf 3293443) (lf 3293443))) (node (node (lf 10035389081661512712200) (lf 8043645186436697161744) (lf 10035389081661512712200) (lf 10035389081661512712200)) (node (lf 65424767508531) (lf 927853686309896256) (lf 65424767508531) (lf 65424767508531)) (node (lf 827459) (lf 1099000918718709842) (lf 827459) (lf 827459)) (node (lf 3506487) (lf 909818389160493094) (lf 3506487) (lf 3506487))) (node (node (lf 1269787) (lf 14362001432) (lf 1269787) (lf 1269787)) (node (lf 70922862567481) (lf 1004384089891045384) (lf 70922862567481) (lf 70922862567481)) (node (lf 1657395039200723024) (lf 990866690986704904) (lf 1657395039200723024) (lf 1657395039200723024)) (node (lf 3375473) (lf 990893079265771576) (lf 3375473) (lf 3375473)))) (node (node (node (lf 1335443) (lf 113260637044776) (lf 1335443) (lf 1335443)) (node (lf 15100813469) (lf 112163071459368) (lf 15100813469) (lf 15100813469)) (node (lf 100949364644900102929465414) (lf 118760074313764) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 139105067245789) (lf 801722101559345172) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 15944059559941) (lf 15033172003) (lf 15944059559941) (lf 15944059559941)) (node (lf 11745452199) (lf 1671348) (lf 11745452199) (lf 11745452199)) (node (lf 1810525) (lf 1004421476508172344) (lf 1810525) (lf 1810525)) (node (lf 3457297) (lf 108856349261860) (lf 3457297) (lf 3457297))) (node (node (lf 10403094675) (lf 8265123208911926280208) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 981890279399964736) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6778560549) (lf 8117197971152999383048) (lf 6778560549) (lf 6778560549)) (node (lf 3227973) (lf 1098969576328790054) (lf 3227973) (lf 3227973))) (node (node (lf 14698111115) (lf 810743600907665436) (lf 14698111115) (lf 14698111115)) (node (lf 1663171) (lf 122604673957896) (lf 1663171) (lf 1663171)) (node (lf 16309182643) (lf 8117540244724680163336) (lf 16309182643) (lf 16309182643)) (node (lf 3219847) (lf 972878680488017976) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 1597620) (lf 13221568645) (lf 13221568645)) (node (lf 10773348921001831055364) (lf 14630469672) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 63228026216531) (lf 891817740720455718) (lf 63228026216531) (lf 63228026216531)) (node (lf 2105591) (lf 81369229656084) (lf 2105591) (lf 2105591))) (node (node (lf 13758505101) (lf 79167521751056) (lf 13758505101) (lf 13758505101)) (node (lf 11289668611578869858322) (lf 7084387493895012302902) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 139103053652125) (lf 122608700489796) (lf 139103053652125) (lf 139103053652125)) (node (lf 3522845) (lf 115454224498724) (lf 3522845) (lf 3522845))) (node (node (lf 1243008891927830532) (lf 11677319192) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 105565532897460) (lf 123158993436768) (lf 105565532897460) (lf 105565532897460)) (node (lf 16846250155) (lf 1098953083654012936) (lf 16846250155) (lf 16846250155)) (node (lf 3490127) (lf 882798990822244394) (lf 3490127) (lf 3490127))) (node (node (lf 85837127663781805736230924) (lf 7600896313666168111132) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 14430101703) (lf 860285394758287372) (lf 14430101703) (lf 14430101703)) (node (lf 7986798679) (lf 6272640659568023879692) (lf 7986798679) (lf 7986798679)) (node (lf 123156241842243) (lf 1098986069003108412) (lf 123156241842243) (lf 123156241842243)))) (node (node (node (lf 13355901063) (lf 12483584058) (lf 13355901063) (lf 13355901063)) (node (lf 22542605918217) (lf 8265006131814288850990) (lf 22542605918217) (lf 22542605918217)) (node (lf 48934106488855) (lf 93464864194602) (lf 48934106488855) (lf 48934106488855)) (node (lf 8658067553) (lf 8117540251321749930004) (lf 8658067553) (lf 8658067553))) (node (node (lf 13892722831) (lf 79172353720336) (lf 13892722831) (lf 13892722831)) (node (lf 8929061901273753084066) (lf 963870383332311094) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1843297) (lf 1099000917913403462) (lf 1843297) (lf 1843297)) (node (lf 3162411) (lf 7231925408891845099558) (lf 3162411) (lf 3162411))) (node (node (lf 12282159239) (lf 12482723864) (lf 12282159239) (lf 12282159239)) (node (lf 68723839311931) (lf 14362214486) (lf 68723839311931) (lf 68723839311931)) (node (lf 7584211047) (lf 9002812823478508863496) (lf 7584211047) (lf 7584211047)) (node (lf 3318163) (lf 891810588123512882) (lf 3318163) (lf 3318163))) (node (node (lf 270351) (lf 119857237147676) (lf 270351) (lf 270351)) (node (lf 12175328513094792527882) (lf 1004400583371014164) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 2105561) (lf 8707691942095406694412) (lf 2105561) (lf 2105561)) (node (lf 107214061027352) (lf 945863679390908484) (lf 107214061027352) (lf 107214061027352))))) (node (node (node (node (lf 1106053) (lf 864780749122306076) (lf 972892974139195472) (lf 1106053)) (node (lf 2214830105) (lf 123157382692904) (lf 2214830105) (lf 2214830105)) (node (lf 130305886871693) (lf 12818284580) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727732019261) (lf 990873288056274964) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 5033517067) (lf 123158993854560) (lf 5033517067) (lf 5033517067)) (node (lf 8633913991695749628042) (lf 112162669756474) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 104576584825608357357895706) (lf 1062972119552196658) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211529) (lf 1098976173398310948) (lf 3211529) (lf 3211529))) (node (node (lf 9731940489) (lf 927853683088670736) (lf 9731940489) (lf 9731940489)) (node (lf 65424633258023) (lf 112163071852608) (lf 65424633258023) (lf 65424633258023)) (node (lf 106994141370981130044981282) (lf 1062972122102333528) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3506491) (lf 1062940778772791334) (lf 3506491) (lf 3506491))) (node (node (lf 3959644179) (lf 16912449560) (lf 3959644179) (lf 3959644179)) (node (lf 11806492703664705601568) (lf 1004393985495842824) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852679219) (lf 8117450172732132589576) (lf 7852679219) (lf 7852679219)) (node (lf 3482023) (lf 882806687403638840) (lf 3482023) (lf 3482023)))) (node (node (node (lf 872488965) (lf 119859854393384) (lf 872488965) (lf 872488965)) (node (lf 1008911880453062800) (lf 1135012667535654952) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 131405532684431) (lf 129755190755364) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104664527069) (lf 7231952420594004721684) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1206980094170578948) (lf 917539) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 16040452263) (lf 138552156782716) (lf 16040452263) (lf 16040452263)) (node (lf 68725987057693) (lf 1099000916973879352) (lf 68725987057693) (lf 68725987057693)) (node (lf 3195157) (lf 118753161871396) (lf 3195157) (lf 3195157))) (node (node (lf 14161207443) (lf 864776894657298456) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 13826097230) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7315742795) (lf 7231790284410349322248) (lf 7315742795) (lf 7315742795)) (node (lf 3162439) (lf 801734196187250730) (lf 3162439) (lf 3162439))) (node (node (lf 15944730714125) (lf 819754098697355292) (lf 15944730714125) (lf 15944730714125)) (node (lf 178125514752004) (lf 1004421473286946824) (lf 178125514752004) (lf 178125514752004)) (node (lf 1675407238955417700) (lf 666609714691473420) (lf 1675407238955417700) (lf 1675407238955417700)) (node (lf 3506557) (lf 8707809059874974351416) (lf 3506557) (lf 3506557)))) (node (node (node (lf 882786900221427845) (lf 138550545711171) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 25841275035655) (lf 1135026961187029032) (lf 25841275035655) (lf 25841275035655)) (node (lf 12470512453668770955282) (lf 122606687223846) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 2056439) (lf 1098959680723976212) (lf 2056439) (lf 2056439))) (node (node (lf 7526974222789667537028) (lf 702640709391581200) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 92487031319406406267060242) (lf 105565330604086) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 9298167940976811278492) (lf 1004421477313478724) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 3490079) (lf 134148203872292) (lf 3490079) (lf 3490079))) (node (node (lf 85771907383428) (lf 105565196386328) (lf 85771907383428) (lf 85771907383428)) (node (lf 67623924949035) (lf 123159127523406) (lf 67623924949035) (lf 67623924949035)) (node (lf 68727060930667) (lf 7969741112153366380552) (lf 68727060930667) (lf 68727060930667)) (node (lf 3277139) (lf 1098971775352045610) (lf 3277139) (lf 3277139))) (node (node (lf 88521223348365) (lf 7600923335263932383260) (lf 88521223348365) (lf 88521223348365)) (node (lf 14564253893) (lf 882810539720867852) (lf 14564253893) (lf 14564253893)) (node (lf 2023639) (lf 7231871351402665394188) (lf 2023639) (lf 2023639)) (node (lf 98966986424336) (lf 990902974870536252) (lf 98966986424336) (lf 98966986424336)))) (node (node (node (lf 13745036271623) (lf 1135009371618508858) (lf 13745036271623) (lf 13745036271623)) (node (lf 1333096278779019272) (lf 112161863893038) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 9076798002144061571270) (lf 972882534281707562) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8657838145) (lf 801731996492808228) (lf 8657838145) (lf 8657838145))) (node (node (lf 13892706439) (lf 112162266808336) (lf 13892706439) (lf 13892706439)) (node (lf 101716973740181) (lf 8265006138411358617658) (lf 101716973740181) (lf 101716973740181)) (node (lf 106390194929471084095537232) (lf 1004423676739420234) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 3359023) (lf 8707664934791293583398) (lf 3359023) (lf 3359023))) (node (node (lf 13745439023113) (lf 927847081589604376) (lf 13745439023113) (lf 13745439023113)) (node (lf 1423205656265465914) (lf 138553095848026) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7449927759) (lf 7453313342881852227592) (lf 7449927759) (lf 7449927759)) (node (lf 3473761) (lf 1062947375842721842) (lf 3473761) (lf 3473761))) (node (node (lf 1319067) (lf 981870488190664732) (lf 1319067) (lf 1319067)) (node (lf 113813212455051) (lf 122605479264276) (lf 113813212455051) (lf 113813212455051)) (node (lf 2056315) (lf 990868890009960460) (lf 2056315) (lf 2056315)) (node (lf 105564055535640) (lf 1098986069003206724) (lf 105564055535640) (lf 105564055535640))))) (node (node (node (node (lf 1597573) (lf 981874339434151964) (lf 1062970465587003472) (lf 1597573)) (node (lf 2214797329) (lf 112162400288808) (lf 2214797329) (lf 2214797329)) (node (lf 130306960629901) (lf 108864469516324) (lf 130306960629901) (lf 130306960629901)) (node (lf 68727329366077) (lf 8117315071340380995604) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13624254603) (lf 1008919577168183374) (lf 13624254603) (lf 13624254603)) (node (lf 15839084684) (lf 1135009372759359546) (lf 15839084684) (lf 15839084684)) (node (lf 138003542139083) (lf 882810542673657912) (lf 138003542139083) (lf 138003542139083)) (node (lf 3326217) (lf 909828284765110308) (lf 3326217) (lf 3326217))) (node (node (lf 1204243) (lf 8265069165716397735952) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123407757334) (lf 9298086860234290741312) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1990851) (lf 1099000919389798492) (lf 1990851) (lf 1990851)) (node (lf 3408193) (lf 8117450189224807006246) (lf 3408193) (lf 3408193))) (node (node (lf 85232590957988797898440714) (lf 98966515810332) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1153027620231119008) (lf 105012487749640) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 16577896691) (lf 909801896888844296) (lf 16577896691) (lf 16577896691)) (node (lf 3195253) (lf 8707746009480191049784) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1409392645) (lf 11677319203) (lf 1409392645) (lf 1409392645)) (node (lf 352291) (lf 123158993305640) (lf 352291) (lf 352291)) (node (lf 1071978770998018190) (lf 860280998456541222) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 1153060609606910172) (lf 7748461254658811691028) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 112709673787531) (lf 16912769148) (lf 112709673787531) (lf 112709673787531)) (node (lf 1581231) (lf 14362771542) (lf 1581231) (lf 1581231)) (node (lf 139103322218715) (lf 118760074313788) (lf 139103322218715) (lf 139103322218715)) (node (lf 3424537) (lf 107757508788260) (lf 3424537) (lf 3424537))) (node (node (lf 7748434236364146507923) (lf 12079923224) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 31339772715033) (lf 14631403610) (lf 31339772715033) (lf 31339772715033)) (node (lf 7181262891) (lf 765686706262540296) (lf 7181262891) (lf 7181262891)) (node (lf 3293511) (lf 7231952432688632627242) (lf 3293511) (lf 3293511))) (node (node (lf 51129237020685) (lf 927840489754443804) (lf 51129237020685) (lf 51129237020685)) (node (lf 13758931077) (lf 1062972116733624328) (lf 13758931077) (lf 13758931077)) (node (lf 204517485224036) (lf 747674506507878412) (lf 204517485224036) (lf 204517485224036)) (node (lf 3473791) (lf 8707854095871248138296) (lf 3473791) (lf 3473791)))) (node (node (node (lf 4765048839) (lf 13087719478) (lf 4765048839) (lf 4765048839)) (node (lf 88859811084653856798556166) (lf 864790096179101742) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1089990970954113218) (lf 1004421475300212774) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023663) (lf 891794095449096212) (lf 2023663) (lf 2023663))) (node (node (lf 3154255887) (lf 85771570872336) (lf 3154255887) (lf 3154255887)) (node (lf 102816485367955) (lf 1008918478931623990) (lf 102816485367955) (lf 102816485367955)) (node (lf 794719) (lf 1062972120760156228) (lf 794719) (lf 794719)) (node (lf 3227941) (lf 6567806593440074252326) (lf 3227941) (lf 3227941))) (node (node (lf 98966516703364) (lf 138550545711128) (lf 98966516703364) (lf 98966516703364)) (node (lf 102816351084699) (lf 963883577471844430) (lf 102816351084699) (lf 102816351084699)) (node (lf 1639378441399517284) (lf 7231889363602151653384) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211609) (lf 7305739413381651562546) (lf 3211609) (lf 3211609))) (node (node (lf 720662262378037388) (lf 864776897878818844) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 14564253833) (lf 972882532268441612) (lf 14564253833) (lf 14564253833)) (node (lf 16577650871) (lf 765688906493804556) (lf 16577650871) (lf 16577650871)) (node (lf 112161125957648) (lf 129749620490300) (lf 112161125957648) (lf 112161125957648)))) (node (node (node (lf 9739988966106397196292) (lf 12885426211) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 58827831894059) (lf 119858445107246) (lf 58827831894059) (lf 58827831894059)) (node (lf 9076798001593970114710) (lf 860288695843356722) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2105569) (lf 909818389160312868) (lf 2105569) (lf 2105569))) (node (node (lf 9346855575561) (lf 98965711093776) (lf 9346855575561) (lf 9346855575561)) (node (lf 101167217918100) (lf 9298086856935755857978) (lf 101167217918100) (lf 101167217918100)) (node (lf 1153045214564942040) (lf 122610042732624) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3522863) (lf 7305739406784581795878) (lf 3522863) (lf 3522863))) (node (node (lf 48932092846101) (lf 105560632983576) (lf 48932092846101) (lf 48932092846101)) (node (lf 516155) (lf 1008923971792142422) (lf 516155) (lf 516155)) (node (lf 16040943791) (lf 8117396129536604045320) (lf 16040943791) (lf 16040943791)) (node (lf 3162467) (lf 9003001997752602951730) (lf 3162467) (lf 3162467))) (node (node (lf 1826977) (lf 98967723819048) (lf 1826977) (lf 1826977)) (node (lf 129207314800843) (lf 1098959680724000788) (lf 129207314800843) (lf 129207314800843)) (node (lf 8255135803) (lf 9002893890470824935436) (lf 8255135803) (lf 8255135803)) (node (lf 119857706909720) (lf 8707836088069808390212) (lf 119857706909720) (lf 119857706909720))))) (node (node (node (node (lf 1597575) (lf 12080930856) (lf 8707854113463434182744) (lf 1597575)) (node (lf 6509830161) (lf 12482723880) (lf 6509830161) (lf 6509830161)) (node (lf 1062970472097464460) (lf 12818448420) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 114852675792889672658419772) (lf 765693304540315668) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 13624500363) (lf 113262784806990) (lf 13624500363) (lf 13624500363)) (node (lf 61026049810447) (lf 1008911881727639616) (lf 61026049810447) (lf 61026049810447)) (node (lf 8191345281055680184474) (lf 1004413779926663224) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3293453) (lf 990893079265738788) (lf 3293453) (lf 3293453))) (node (node (lf 3422773267) (lf 123154966773776) (lf 3422773267) (lf 3422773267)) (node (lf 101717107859607) (lf 12885819456) (lf 101717107859607) (lf 101717107859607)) (node (lf 7315693637) (lf 6789032397843495747592) (lf 7315693637) (lf 7315693637)) (node (lf 3522881) (lf 8707773021182350671910) (lf 3522881) (lf 3522881))) (node (node (lf 14698127515) (lf 927827290380107804) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 1004411577682149384) (lf 614467) (lf 614467)) (node (lf 16577880275) (lf 990866690986868744) (lf 16577880275) (lf 16577880275)) (node (lf 3342709) (lf 7969885253729721565240) (lf 3342709) (lf 3342709)))) (node (node (node (lf 4630683653) (lf 100067639058486) (lf 4630683653) (lf 4630683653)) (node (lf 1466531) (lf 1008919572671741992) (lf 1466531) (lf 1466531)) (node (lf 62127843434513) (lf 1004403883113906214) (lf 62127843434513) (lf 62127843434513)) (node (lf 1007727) (lf 9002839851673342902292) (lf 1007727) (lf 1007727))) (node (node (lf 86321394720901) (lf 123156241973344) (lf 86321394720901) (lf 86321394720901)) (node (lf 12886327440) (lf 16912908412) (lf 12886327440) (lf 12886327440)) (node (lf 139103053766813) (lf 891820491177246788) (lf 139103053766813) (lf 139103053766813)) (node (lf 3277083) (lf 108857020432420) (lf 3277083) (lf 3277083))) (node (node (lf 10182728842672787832836) (lf 327704) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 106115288719541) (lf 1008923977966157910) (lf 106115288719541) (lf 106115288719541)) (node (lf 15906726059) (lf 74772159692808) (lf 15906726059) (lf 15906726059)) (node (lf 3293515) (lf 909820588183748650) (lf 3293515) (lf 3293515))) (node (node (lf 85837127537679366701088780) (lf 98966516400156) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736550504854511682) (lf 105012755988492) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16980549813) (lf 76971182948364) (lf 16980549813) (lf 16980549813)) (node (lf 89620667195420) (lf 107757508788284) (lf 89620667195420) (lf 89620667195420)))) (node (node (node (lf 13355786375) (lf 1135007172595253302) (lf 13355786375) (lf 13355786375)) (node (lf 100067236438178) (lf 100067235512366) (lf 100067236438178) (lf 100067236438178)) (node (lf 8929206034056095482002) (lf 1098983323579875366) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1958079) (lf 990873288056635412) (lf 1958079) (lf 1958079))) (node (node (lf 5301985295) (lf 112159850037264) (lf 5301985295) (lf 5301985295)) (node (lf 133603213631667) (lf 123157516910646) (lf 133603213631667) (lf 133603213631667)) (node (lf 1843423) (lf 122608834707526) (lf 1843423) (lf 1843423)) (node (lf 3162407) (lf 7748398214159633039398) (lf 3162407) (lf 3162407))) (node (node (lf 3691175955) (lf 1008906378532012056) (lf 3691175955) (lf 3691175955)) (node (lf 1126004372998078618) (lf 9298167932724164952142) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 16980484301) (lf 801715504489578504) (lf 16980484301) (lf 16980484301)) (node (lf 3490139) (lf 1098976173398392882) (lf 3490139) (lf 3490139))) (node (node (lf 990878240020267148) (lf 1135019266753396764) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 1613961) (lf 1099000914021089292) (lf 1613961) (lf 1613961)) (node (lf 2023609) (lf 7231952416195958210572) (lf 2023609) (lf 2023609)) (node (lf 1008895936393117712) (lf 1062970465587003452) (lf 1008895936393117712) (lf 1008895936393117712)))) (node (node (node (lf 9731907719) (lf 981890282822516800) (lf 9731907719) (lf 9731907719)) (node (lf 10994736881380117200906) (lf 8265105211006091182126) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15101272279) (lf 882810542271004722) (lf 15101272279) (lf 15101272279)) (node (lf 3187075) (lf 1062940778772611108) (lf 3187075) (lf 3187075))) (node (node (lf 10035172900632860393480) (lf 102264245534736) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 134152566751380) (lf 138550948364346) (lf 134152566751380) (lf 134152566751380)) (node (lf 1153045214564909216) (lf 1004421478253002834) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3309875) (lf 8117396146029278461990) (lf 3309875) (lf 3309875))) (node (node (lf 84628054252200188107210772) (lf 123158993305624) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1564859) (lf 105014501302310) (lf 1564859) (lf 1564859)) (node (lf 70926084186193) (lf 909801896486076424) (lf 70926084186193) (lf 70926084186193)) (node (lf 3244397) (lf 909828284765143096) (lf 3244397) (lf 3244397))) (node (node (lf 1826971) (lf 1135002771930857512) (lf 1826971) (lf 1826971)) (node (lf 8634004080183119200394) (lf 105014500835364) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16980598971) (lf 990868890010124300) (lf 16980598971) (lf 16980598971)) (node (lf 13087146008) (lf 1062958370958999622) (lf 13087146008) (lf 13087146008)))))))
set_option maxRecDepth 524288 in
private def p29421 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb9611f82e485d308fc174445f8752117a22cc3a908b1097611d825c88ef138c23b447589c611d2239c4e308e50c9e1c0832686570e0419542ed847e0bb2173c23f05cd0bae11f82ea851f08f414743cd874a0f321ffc3a707fd10061d3840088bb0ea422e446f89c611ba238c4e308e113ee26f84fa894b138425244a189c2128224fc4e1093d128e27084a2a0570e9c81544f989be13e227bc4df09ed13f626f84fca28b0e948a2511f8752447a837c4e320dd078611f81e0a0fb0e0483e431f84760c7a8adc04d20a145660bf91578eda1ade3d186b6a2ab05148a9d10107651b8e3d186e28e0b1e8c3825151833a075a8a7c5b3229b0ecc8a5c72b0f39452608d9132a28f1acc3ce514580d20f322fcc23f0bfe17e4176514381da03a401543b387360eca8a0c01f216d44fe26b866f09e1116e1d4845aa27b084c1b2913b83160702363c7210d8d44e62ff835c89eb135c27a512f8426287c5248365225d349e89c8d1b9a4e06e40dd8d1a9a4f34cc0da8d26a27334b469081b71b0d44de02e9135808a020a899c39b007e050c88083b288b7169c22d5131833602e40eb445b826a116a897c4d70cde13c4852838ea25b0e9c2a4851aa257385c6e981b51e1941de025907686bf0dfc1af43b9880a0ee2894c12b08b9449e00b801f01054496022814f2247006c041512180ba098a88fc4e109c6115a165c239059544761d4812b08b5446e2ff835e872f19d41cb48758752116a34ac7670d2920a641487f3067221d212fc23b04bd446606b83790ad619ac22090ab20a7161c377d0530ddd445e06b82a486c30dfc1b0511586fe17fc1b05113833a0772888c5770a35443e231847ca21b08dc044827ea21714c411b8089209a09fc884d04f0d31441e33286208d130e7c29b868922050ec601d83b0a20b0dfc2cc859d06b9440e11b808f04fd1cae3b3872aa0d3047401e907120d2050a359c7670d65440639686b58e261ad2116c37d0cf608b41cb50ff8cea18da87ec4410cd643ee2b590f98ede43de3c7878d0b0d43d62b5837b01ae0a8a3c4c7ab0f5a1e22879c669071943c626b866b088213ca31dc0cd018602e431d8061005543be1cd83b18a3e0ec2876c51d006641ea826c089211d1dfe28e86170aad1b9e290877d0efe1e943d086e70dae413483d50eb8a4214c411b8089049209f4874d04f0da5439e2c7811b02860b2c37c86aca1cb42ec338866089ff19ec27f50e38bbe17a433050e182ea050a86fc08f04f91be63d286f889ff137c11684fea1bb039c08a4ffd9ffa09ac1348e749ffb3bd41338e929d773aec29285211ff93aee75d851d1d79436e86d8fed0a46406a86dc51d0a3e3fba86cc51b0b72158286bc13508bd0c561bc8314a1ab1a3c39250d388f625f2850c3752141434601a83b0a19f0e9403180f10799098611d8069055e0982866c47b131d432e04b83fca193067c0cd83fca18f1c54862c7b50ddd430e0fa8207022943063b586c38f5a1b0a85fc587217b414c3a150bb8bf617e428d50b98a8215ea85bc23b04c140de11d9036a16b15141ff83fb0046180428d50b384ce3b32858c37d072d42be0f48102a15b063424750ab8ad60934152443589ca03c421a50a9812e1002853c4d70442428427990a58e3a1dc63b98770a1470de419990a184420e4284fc379049a15ac15281eb062d4276270837f0c1219820f0c5a7026a0ba20efc1df03de0782844c50f2112155a84dc11b02892b3619c833715990f162948057078942661339097848e425603c90938daa1a3e3d3868ea123420c36b508f805e03f4055508d8cfe1c8a845c50f21131df43d28776848b08cc1224249846600e412450878a5e1552842c3b10aae1c9c841c7a10efd420630b85b4a0ff06b40a746858d0a1e6c2da507d8bae05ac195507b8466092239cc7390f4a1c8a83cc1d5029d0ed6291803f076941de20983b8a0eb169430482eaa0e704740a250718a4a0922837c5d702d611ca836c21503da13c436487b50ed141ae0a290698db21ac63c286b0a0cf1ce43d28698a0cb17642f0866082af06dc058415182ae004c0a8506389be13fa830c5dd0bce198282dc3a720b50c7e18f806504c5417e82b814ca0bb14bc2ab505b8a92027c1ff50598a3615ec2cc8660a0af049c092820a886b15e421a502789ca15e421c463b8392073c05c820b024a409a31cc6390c8a18ea813c23b019e00ac0e481cf204d40be11f82f3205d415627284348e6f1d9c39b50538f6a1e1a397c7a50e7119fe33f872e8e6304a40a94005800a000c398505187460ee2827c7a50dcd1cee01081548d031a0439d504d800a0004298827c8e9f1a143a7504b88220ee2398c34b0b1e0b3237ec6850df91a0634087308d130f9c34486eca093155c823c7390f4a1df2822c6650b0d1cfe09481548d131a2439f46df8f4a1b7a821c6fb0dd31e843745041820e40fe3b786a78f1e1a9a81ec16502d200aa81dc16702c600aa81cc5fd033e128281bc06904c540d638587b50f510e3e1ba838ea0670264154828ea0630bbc09482e8a05f04a42ce82e8a05b07c40fc81dca057066c0cf8400a05307cc0fd81dc848f08cc123502780ca082a812c04b204936a60248154875f0e6c1d74d29a04e34a401780331b5134a68138d290072346a813c031006e00f468e502588120ee2811c2210719) (ReplayFast.packedGroup 6 0x1924914c4a303f64152913c6c50e1d46e60c585f32372070a912c6b70d7d488e0fd84a2a44302ac90fc6a10e5948760ef902903ba0454022807f23e9486e303828906c1479e1bf91e6a4330114868802aa42f011490ad0d10105484e8a784f0a423361c78682671d61483e35b87190721467e2fe919ea41b0f24219520b9b123c3c1338eb2a413415c0a95207833e12e40ee52058eb61daa901d18922bd480610b91ff80e604128fec38f038647ee362871ca3f3036408151758ce645d28fbc3e50869476e0c591daa3eb06640cd802aa3b70da48ed51f3833e07728f8c59b22391b2e35386caa3df067488a51ed8c8e193c31b51eb8d421e0a889c0cd0abe444c0ee8637033617ec8f4c28f052d479e301835f0b43168433051e58c0e0d828f1c67d23c31b4c83d50ad81ae15ac85651df83160d940e151ab86d646aa8dfc369237d4776257866709e5471e1b591c6a3b717cc1aa51d98cd2475e1c791d58c46474e3bd8716a30b08848c25177a2ee16128abc4f522ae060a8b0c66b22c243c28e8c6dd0e59473e81f84f4a39b431435151cb850a152a8e4d03b0659471e10984af2379471630484a4a387030405a802aa383134c251446b8b96058423551bf8be6062c1bb84af0cce085426b87690ed61c2c361877b06aa0d4c0e081c30c46188483680890a62163c08d85550efa413c37c850f04fa0b2c2e485710d9d46f6220918481ab1e5406a867ca30715a48c151bb871e462408151b98c4646de36387b0a36b065424751b380ba42da8d8d16109e542be85781c2a35f46241c751ad82ba060a8d5c669071d46a60cf84a2a34f15a421451a583f604528d1c18d095a46862f8848ea33f0fac251519d8a42466e8ae90910aad430610a90c0a3330fbc050519787d610d28cac3bb07c5464e11384c309f946461f5918f83521824251463d878e10dc32b84748b131af43b045838b1218f42c1518d8426462e336838ea3131aa438e5175898a45d28c3c66f071d430687890c103854616337838f214a13ca8c1c0d908514606335917f8ad245dc2c351718cde45c28bec71f0f2545ee11584fca2f30ce41c45177a2de13d28bac22709f945ce35d871ca2e30ce43af516f8ee21e428b6c573054945ae08291698d56161a8b3c74f0e5145962f8848ca2c713c48b0c623229f1dec3b55117a1e243ce81f8104a1cf03140ec50e1844e418a86fc421083a0fac26650d180b2016c10550418882410487850b583da1b42856c1030b0a1aae3558792a14f148c8a750a3878e11d23d0c5f10f41426e06c8104a133199c25784f0a10b04d42d382eaa0e3003c00d8154a0db188428e86228c77012431d506989ae41b2811c39b210908e611c90e68f7700cc84c47b9806243820abc03702ad1ede29290808f6b0dd48534689811e1a221dcc3a707711ece1bd91168f5b08ec85d47ab86ea43ca3d3c23320d11e961cd90d08f4714dc86f47a189b242b23cdc03d20e11e3e292907a8f1b19bc8514773874e42d23b3c03f21350b1e11c82c6848708cc121439186ea0e42151c37b054509ee11b827a84ff08dc13f427d846e09f2279c4d709e50efe1ce83be862f0de418b4259846a096212bc23504ad0a961bd82a487cf0e7c1f3431386f20c4a150c37b054109e611b8278859f08e416742cd84720b32164c23905911d7e1ba9022871b0dd41c6438b86ea0e2a1c4c37507111c8601f83ae875b0e6c1d6444d874211321e0c39d07810f0e1ce83c288970e84225448b89b2122a247c4d9091d10a626e84288d931c84364471f8e421c7a37bc7210ded1af639086bc8d571c8435541ed8ee607b2362c7730d891d1e3b987468e271dcc3af46a98ee61aa235dc7730d750036389800c8dbb1c4c36e46a18e261a8234bc7130d2d1c0638987008d0f1d9c34347638ece1d8a3a5c7670e951a7e3b3869e8ea31d9c3a847858f1e1e323a2c78f0e891bce3c786f28dcb1e3c37247558f461d523bdc7ad0f551d6e3d6875a8e1b1eb438646cf8f6a1b3a345c7b50d151d663da87588e871ed43a1470b8f6a1c2a381c7b50e05065e3c281968ef31e143cd47118f0a1c42384c7850e111cf63d0873c8d3b1e8434e47578f4e1d5a3a4c7a70e91143e3d2850e8cfb1e9433e474d8f4a1d32321c7b70c851dde3dd86428da31ee432146cf8f66190a295c77b0a55143e3bb850e8d9b1de428741ed8d9e07b2365c6cd03d91b2636881ec8d7f1b2c0f6468b8d9207b20cbc6bf032d0036345800c8d0f1a1c00646838d06003233ec67d00190d4e1bb835286ab0ddc1aa448d89b21232234c4db08d111ae26d846a884f1374213442b89ba10aa1f4c39f07d1113e1d0844e89e3135c27844ef89ae13ba825c3a3209544fe110913ea2730dfc89c439786fa0e5a890c23b224141de1d19076a25b08f4896511b86fe446a894c3a9225143c610f90f0a2bf19bc85051038a6e440a864c3a72191432e1d390caa1af169c86b50a9874e42a21dac39b076945762908248a0eb08fc83a43c5873a0f1281cc4bf20710ad61c182b48873139421c5025874e409224ec4e10939100e1d3840287fb0e9c1fe43fb874e0fea818c23f206110ce272843288631394218443789ca10da194c38106510cb61c0832c865f0e0419744578752115a1b1c37f06c50d761bf835c86b70dfc1ad42638476098a819c23d2065)) (q (ReplayFast.packedGroup 6 0x310c8ad92ad18862ffc95b80391786105462e85212542310482492ad18862ffc95b80391786105462e92a1081231240198b8d000231341f3842507a6311a95bd2ad18864adc62e8415255a310c1c1837d057e0f7c86152b7a55a310c5ff92bd178610246248c4118b3148483d909120b9310695b8c4118b14af69508bff0a424adc62c915d0dae420c2ab8c418c36310295dc019019d4ae6949872ca56f2ffc95b8c5f18854ade0ec8be522b631340ec8be517fe4ab4621804d209610142098c5d18922f0c29092a10072457404592b18da61b6c36b872f0d3e420c1f380ab087e1552956cbff18bf149c020907b25561b6a62ac17900f531460458c3d8db61a7c0574777811e14dc1f44307811602ba0eccc51187a1b643bc8bff007a1b6c359814518aa1ddc62f81d918ba4a8436b9083060e31041b585568eef0c1c3bb85b506d631020eccbff007a31440ec8c59187a1b6c3598145060e0dfc3178c4125130d941b58afe98ab2ffc01e8c51187a1b6c35981430a4e310c1ef8b8d07b605d462a4c3d97fe00f4119907b0f36149c62f8c4307be30f20eccbff0466076462f879b17fe314401e928883b331445ff803d03b230f4944c6db0d664a240a24c3d971a2ffc93d826b0bca30f20eccbff007a07646218527255a1b6c83d52ad97fe149c01e92ab8e560eca0ecc047094e04e432f82070c9a07d40fe905107ba0f4c62a84fb188e313421b84e9169e10946248409178607640db89e8987310548284307860e2ffc09c837d1872149c62192ab255a27440fa81fd03b54ab60fa81fd06fa41dc0eb89d0a5572ffc61c852118ba149c621830706fa4a2462c841116114a260dc8c40987330e462f92ab25120df42df8b20a5572ffc183803d20f61b6c3598c51028a0dfc1be8aed06d2310261cc77717fe0c1c01e92968eef163c3bb8c3898a3047408d8c51187230de1bf838116ff04d42d382ec94c3012c828477786fe0e042c5858d05da04d4628430797ca2ffc944837f07020c1c61c82f30252317c17685250b164a5c5ff803300822e341ef8c428d0b1a1436c430798822ffc9448b7f06fe0dcc1c0838306fa4aac62e852125622f0c01c915d0da61b5c82790832542155c94f85550efe183c3098c3718be0afc17a80f5187a4ab45638a61060e1dda950c531254230da958cc4125564a241bf838106fa0a4461b834b158e287495882f5187a0cdc4b252b198ba310432a837f0c9a0df462f86330c2e2bca955c29318824aac5ff8c3706964ac41ef8c430a4e010483d86d30db2413c388910306de3124306840f256b14f42b052b38002000c13f904305994ac661b8bff07060df45e1803901120afc07a92b1221a140c83d92afa55e1b6a958c08917fe00e437692af8d3e02aa955cbff171a00cc62092ab05220a5461b8c5d06961484298907b0da61b6482786f90e22440c13f836d06de312400581ad0c1a186c1668c590b2a1034628849109a14aae5c68c4117fe4a245bf837f06e60e041c1837d17864abc5638a612562317414b915d254209cc36c86d725561c44841836f0efe183c3098c5f0eee0bd41838c3ca5630e0c1bf837d14c22f0c5c6854d15e215ac86188fd01fa1ecc3778582a55f2ffc0198c41069630dc95480f5255a0a4c62e52ad97fe14848ae92a10db61b5c34f908301620da42ab52ab97fe457436b90830a421552954c38306fa0afa3bbc56b05421bdc3bb52a78286451c2d952a58b3a0b9a951c365152d4a861bf83830a5a14bc147809f18914a7e1a58531221936a634e86d6936707546d449b1936626c41b389c0a5331654091844ca52304ac0a9528986fe0e041be929117fe4a6461c82e703c248c42ce8c5117ca2a145008c5f0f4e0ce4944529d8b664a6e3bc86d8a5334a44620838106fa2a141bf8a830caa19341a5836706ca30dc54589af052618dc2638a86a5230e041be834725214a5e2d992958f3e4a4e36e907aa5230df49468c3ca51f166c894528da51a0ccc19b894ea51b24dc19a8a04a5170e041be8346a5130d1c61e52878ad61612942c3770be61b3a919c1f303f648ca381c7030e294a0e33691bb843a46ea940c04123a30eb48e88246a4ff114c23b45a18b4a168293ec5f30c4549ee01e8242a4f301cc50e4429843e036421484f4a4ef031411181dca4eb00cc135852524e701ec938d093048d49be0d48609094149b633b85eca4d70384071802aa4d319dc92f5189a3120e42933c18b24cb17cc1a952638abe18da930c667095213ca92fc22709f549761159062a3f3087c21e91f8a4b7172c0b08316a4b312bc0e152578dba1b3292ac4af1499494e29383b2a3730da48dc5251a07600ac169832aa49f12b45b9524d82d611da8abc21b22ad46c62f891b0a497086c0c14133826604bc1055249808a053a923c19d06c149160cf83f10945490e2bc80f1086d49061d985ada29616b28ccc0eb23310c560b08314a47f05b4105523d809a054a386c70d0e2d48ee86382a2a30f08848c352398bee46d291bc19d223542be10886a90d8a42ba81fd03f020548d614083608d971b2c08146bf8d7e1adc0bd47078be2188a35dc6bb0e0d489e91381c08e8b0bac83a85a7094110a621487450edd48ce06681d6a46304a4172522f82d611d28d8c66723610c562e58314a4570fac915522d82c2172c85a522b8c8a) (ReplayFast.packedGroup 6 0x1c0633784f28df7149c020907a8d9b1be43694613a3561a2c38a41b1842647f209fc6e900ea04fc6588bcd0082149c83d86db0e5606c48778cb8836301042938c7b20f61b4c1cd92d118ca184c0ec823506fe0e041c18a891522296c1629078827f1ba403a81f503fa04fc5e78bc7177a075c020852720f61b4c36e81b10c270bdc2f282fe832f076411a837f0706065a0d8c11b0736141c4dc8613069606c45e2461383b20dfc38041b183b208d41bf838306fa0b141b28a57032f095412986cd0cfa14b4042828e827f1ba403a8c5f027e01d463f81d906fe0e041c182910df631a209fcbeb007a31fc5c082f7052a3354290907b0da61b6c36c86d7209e1be4359908325aa1c44198811b03b20dcc1a5853103620b34163827b04fe184c3078591061a093414e829b011a1b4409f81ed041e065a2c9c17500f506c608d81d906e60d2c298827b04fe0b341b78371058e154c14e829b011a16442c9866d03620c3485a440f80160b320cbc34b0e220db410c866907221c7438a81ed0d9e047c04685f1032d04fe1bf837d081e04fa3a8c5310aad1bee1a58a550df62a0a374c37f181e01d46038c13177e2b2c374829118060d2c1c08a8303b21c061c18a550df7093450146e9981e302c603870117c20bd461985230b1e1ba460192d1189a30bc29687988dd3302c17a8c330a460124607865506fe19341a586e9022e1bec0a781d50c6a2bfa37dc37f06fa186461581d513920dac57646e98696163c16686ff0df61be43a886e90f2a16d430b8619185e30ac8818c1b07a6121c248844f18451c063808c069387270c126899a8e03046c380850d0a0a2f746688c0e8e03303c08d8d0518060d2c01f82cd0e022ee2682d2d1189a30bc296851f19a12ee639690ef17b92b2e5df8d05180e0764182833106fe0e046078bb905ee0a44601834b15962e140ea8c2b052a186c6174d05980e0cc46078ba917730764182837f07022a0c1a5829118052ea62df82f8970b0dfc1c0837d158e2b2c1b589c28a0f0dfc1c0837d15062a141b289ae80eb01d42838c13177e2ea45c28c3305e62f845dc829517c2303c1488c03185e14c4668c03f06fe0df41d9872d0e4e1ad484181450aae0dac620c36915d92e1603a8bbf17ba01d461b8c230a0e2efc6098c4125422f845c287b7181d31065ee8511189a300c2988c371846163460787998c2e16d43cc8bd3a1061dfa5d4cc3706fe0e04172923105ce045c2ce8c331846304c5f08c0f17a62ea45eec295185d2f4e32a864d175b0a543194ba9807e0dfc1be86170f6e2a5c551879d06ca31025c2cb850f39095e36f82568a0f01d428385231825141e03a8c3706fe0e046098c330b3a0bb417382f3022e308c5f0803f0a3e141428381d9046a4b5c5df8c2f18164b446018ba90d5a1d34227848707a6306c047867d00a6015c5c483d9182d2ea60a181770bc6309a03ac2c103b201d4293852518ba336417882f3192e2fac132803d177249ec36d86b3028605dc2f18ccc80eb01d49544b858e560ed2207c36b143901d62078075177a03d40ec810f170a1eee02987ba80eb0764969826501ea334402082470db61b6434a877900ea2f4c5d48bb903b2010407a8265048e1b6c34a80750d662eb40a14bb9822e34125d6c10f02ee2ee42f18bac975330dc08792d917512f4e0ec804104ca091c36d86d90ef21acc61b8bd3023a050c0bb8bd70bc62f7496cc58d0b654b4e668840f25a64a02522ca45149211ec49f52d383b2099c9698bbd021e2e12969c1d9186e08d49698bd317924b5c5ee929d0f354b5e1bf838125b14b4e0ec826725a6043c96b52d98b3a0bc417352d7972617945dc52d383b2099c0208c3720f6043c94e8ba899a3103c61b81d9179e33245f5803d19a24b5c94e824704ce4b4a94ec58d25394b5e07a82c1007a076462e8cd905e2325c13282470db61a5403a92d3821e2e6203ac05302e601d2668c29519aa32c401e8c3719920dfc1c0907b0da61b6c36c86d7209e1acc3bc90830f6e33642ce82ed0026008483981ad0372033c668840d19864b4c96ac29118d14b4e298855706d2440a3dbc58d2101103e0ec837f070240bc95092310b160bbc2078bcf192e099412286d90ef232c466c82950f6e33528e8c3670b5d41e612a82770a1d103e0209295081d31361bf83831899103e02081d9081e09948e84c77809241e2207c38106fe48c417792a10b160b042d98c7687a7103c1e952d186fe0e0c29f8c4ca12312241f44555a1221552967c08f0a6e10941f352cd82ee050a965c0c7057d414e04486d30db61b5c827869f210609f4055908f0aaa155c2b5866520a61eca964c34b25651a0634083e6a58f0e0c962c37d21860afa961c59b10e94b0608e8142a4eb05e493a4cad8c36316263bc381195a40bc63b52bf8b36146a95ec511051d341608e837f070230dc176859d1a094ade044808b18d2311c66150d5806a0ecc86a8078a55b118443a52a58dba0912950c37f07024a1e09482ec8ddf4a1c37787b2a51b4a3450050a980aa01ea824c00f0036054a62ec37f070233649528c7e989b02541474c49811202aa623c37f0706310e2a4809f051d07665c681d898831acc0a24bff8a6e0f9a5f2c00f20a11d3e8a387b88e6b1d3c39a4bc38d0e1b6a5c6c3810706097a1e9c53d215107660ec8be5255a))) (q (q (ReplayFast.packedGroup 6 0x15ea9e2c1f108e54f0e195832902ce42da9e0c5130af54efe242925ca77b0f1c23753bb847608fc19453b98cbe19740e5814b24d6082a913d26706d2062c91353b785b20d7a8bdc4c322f54ed632f865d20ae053a9d9c049029d4ec61d483a508dd4ebe11f83a90b4e146a234c3ab083905862e581610ca2195c3aa870508d14eb681e847488d311a418a8445058216a29d5c4bb09454ea625281f908ed46de8db81c0a427484c93e51a9897e46a2971d2e3015d03ce010801b01e54e9e168907ca74b05ac19753a384464d4a9d0c4af06d64e129cfc21b22ed4e760fc832ea73719ac27a53998cd613ba9cbc705062d4e5623d8b66a727415c0b653918cbe197432b832f06ae082a8bbc66b22ed01f6019807ca71f0f1c2bd5225a44a05fa9c6c13104152b0e0d481a108b92ad60b5832c84af095c36948f783e211d23d5c21306d61eaa3adc75b0e2d071e01c81c71891079601c80ad038f36a412341c5838a078c0e34185830a07940c048e7956a23dc21e8ac291c3239c470938b887623929c4c06504c54e1e842832e95cf01a485b473782ba056c57346e18dc21cdc1e25159a2b213d29c2d13f214a1d7a058c47909e902b6058800101594e0e17781d6a70306741af537f8446075a9bec03f26f7163c8535379828a002c057463b847618ea366c5950d99408e28f9022a6d3174c9b44d05807234125e3c51d178d46c625491b0885310f421446ef8ad61bba92cc21524b140fe10f903e924b12ac49253778072091a9bac03d048d348e01b8d22a6e700ec1d953718a3e4172927c4ab249d46f610f91bca2f3085c8bc50ab86f642aa565c041159549fe2e9927ea4cf0da49335245897a49128d5c2132355481e1139206a3bb08548ee519f8976467a1d8c39b07611e8e11b87a28ebf19bc3af503989c240e29b7d36f26e221bc1b2881ca6e30d9c1b5880ca6df21844428369101d4db6044853104f94dae2488400a6d3146428b903d00560f2c23a521d844648721f7c3ef01d610ca917c5d7245d45862579160a6cf0a049595365833e12829b1c601033e114425e84a0a6c31504201535f8a72146a031c06304154d7611180e304154d6e1a0825ea0a714c482953599ab234946d090eb1a7d4d5e62f8bcea6ab1684175535389ca039c1055351843205fa462c213043a0864462534f8ad243da9a6c5750a3548ae25a83eb245613f40f781f30946194482a503f81ae110481f90f08f6b19bc3da442b81b210fc2b4842aa697088c06290dca693089485853458ad24b9a492c18d2689245648a843b12494d1e10a81c0a68b08540e151df8426477a9a1c7750e3e457a63accf1260a31d29a0c58f05954cfe2319298a67b4b444f44c9b8086326a926cb5116e210f4490509189124934848479b84661e6c87487a2a643138c2729320a637138c272931aa59b04749664c9b80ba4cda5cfc01b04c5050e01e8142971f138c2728b9f228a2e3a61fc4e309ca326c8a28c3ea6770bbc398533985de04a40248152a66f043c04150cb80a649ca5f8c4e109ca10248654be797e2435c5f353358cfe0f12820c21f20812dee5bd89f4a66712b4998c4af16d54cbe1b09314a65b1cb4995c6a118912dee5bd84ab16f94ca60518296a64f1094987521fa43e02ba992c6f905914c8e022912302a54bfe0d692fea64330048a28c18a63f08843378391214a44fa224c67d0892143a98ec43d01b2087c8e78104a63731148a28cc0a633138c2728c57228a338a98bcc5b228a33928b7d16f0b094c562ce812905e60baa989c40b25a9133e26f84e1082e18bc26752dda0ee137c0fb81ff09c2456c96e4a1994560cd450c5311881a432a987c0570a520f0a61cc04b18711cf639e8bdca61b057410d847b0cce4564278530b882a456a984c41122b52ee65dc872ca60f137c27089ed16de12ac5b9530589c21394981c09f0a92100a980c59d05d54bf620292fca5ff183426652fd89c213941fe801120a1260621d8980a5f7137c27292f993164bde4c1843b13194bd627184e121ad4bce329864b25e316fc31a51478286451c2da52ef842a4bb687c84f2a4771d5c39250a18cde428406f857324754bae3368569043a10fc974d0f707214b9e335844121f243c2972c0ab25c71a7434152718cda0e2a87bd0f70e35474e8e9862080fb49c403e52e189c6138496d52df8b36447a96ec1d709954b6e0958458a1af0ea486b52d589c21394969c53d07f518963338624a4bf19cc262925ea5a327b44f3c4a913cd4ace30481a906c14ac61b5836912c9475e33485f123ad46960f791a4a54319dc8bd509181164242926c50d089d47f6045852f256141ce8398144a0f310944895073889e1d34356506b83be27b2691c1b520e534160da906b20f5334629e83fe9973173c2374c7b84661e6a632c5490801313615390b69857022c055412187420484043867c984713240cf84d2980f067c2524bdd81162f3629783e6978f1edc0da879d0d6641ca5e2c31904c52ef62ff863297731ad40a147a782ea1e9a57fc09d013e0d82576c5d724992b2e01c80331a452a0e14381a506b51b3609182cd0d9a41ea3ccca830a0a0914369904f0df21e62541c2c925661bf436c824294af00f41a5811b04fe1bac82786fd0da60b34282907a9407149c02082468f330b24163850d001609fa395c04124a5) (ReplayFast.packedGroup 6 0x4e423784450b7a060435e931f16022de44c98195091616249a846bd96522c9c5788977229a060a0c0c6bd129225d45928aef030245360ca8589091525264e2941f03ce08643c3894912be431485546bda63e19ac4b6858104361af40c145bda7d629444a08a2d043227121fcc62f02c20204a20855f02c2020403f83f90b7944c61e3922e9e17192432892f092bb25745b84bad843225fa5bbd3350e4529fe2428a7e9647298c532836513592b3679e8fbd0f36390253fc5bf02c2044c08683d7010201fc32886490abe0ae431a93e514fe0bbc9fe9131159a2c2e21983f987f2132a566c6510526058415c93e50102044c03f810d0c9218d453f93fd15924fc49e3834105d92b260d2836094ff197c32e82ff20ae4ed42418341039648fa51ac03f008238324f8c523007e45342db416182c2192492e848502c1268e335916f2731264610d946282c3058451a4703857215ea0b0c65702c211e4a1d8341066219442af85390a9a268c15e8bad0ac625a48d282b927720a4c1b0857b13e6428c4c88b1d138a2ba45408b0116ee27c4126836524b61c0c1c449c5a8b650aa4c8c99112da11ec58549918ac6457c38d8785283e25769ca898c82c316fc2af89a3057a0ae49f2816106620be411f935f27e60c560bf8acd12d905fe19c833312b9058615c93e50526194432485bf0c6a129c2af853913460af45d6865702fe50ec1a0825f0af643744b491a5277208348518361062a1aec586854d0ac6508c0b0935e8d773c2c6c282671d5d0c5632886490b7e18d4253945482ff0ae49f282930ca219242df8635094e157c4d182bd175a120c2f5830105f246949dc8139047e0b049af836113e64fcc12f94551266058456889751646056c0bf86bb062924ce7798d6904ce3a420b0c9c5285250ac33687190e3a1adc382893302720bfc160816114fe26441268312938b27141b28ac8926724cc0bf8ae582b605745725455a63e2c224d1c9a3146944bea2b942a9347157c2a689a30ca2192414985bf287618d424184a7225d28d6324865128c1268e19882bd175a194432485630cae179431986350a9a14e42af84a70bd60a4c15c857b12d246949dc90a306c227cc4d18a3527d5268e51689a314a144be15e8bad277227cc32891a506c2158c8978a4b146a51524d1c9a32831518e335916f09e551862df8632a25f0af45d68651234a4ee41b0912ea7d74c7c5134a17a7d628e249dc93b144e0cd450b545f82ea424a859cf2521663682a2eca270f6a28da9f5ca37087628c29e0d04d22124db29dcc22312d2469408a90dd26fe077407293c127d64ee2a2dd17d283d51668c59457a2fa509a5ffc08f17fd51564d194191459514e1148396a8a309a4740544f96762ce421d8b2e946b28d423d893a975b16fc5d6544d823a44ca5d6c6510c922eb29bdc03526f5512e180942505f15126180831905fd424e0198077212641eaa23c2af216d511601a90a6a25f26848978a2aa887163c2da5441804e08fc0a782fea87f35d474e82671df9268e51689a306ca2882976c66b25d950f66ce8ec904ce3c8277ccef91a9b50f46a68d3ea87b09a41358e789df33be474c82671ae135361328d4ca877192432b941ca17310b485c53fd847e4ff2a1cc52f233550de01f90a6a86b16342d741358b4e04d2697c03d1a5d4f5e28f8eba9e3b01540298f1c93e727cc9eb50f78cda43dc8c653df89562cda9dcc14927714f5e9ef93d6a86704cc22c54318a421eeaa17c2210ff308643fc542d831a12ac9a3542b8cda0e42a14c9f106ca2c02940c5272501509e3368584a84b04a40a75423903221ac45f836528315086110866f09ea42948c3541f8cda1602a0ec5bf0bd9506e1f58432a83319b42c0917d231525a60f88201022924ce3b886c509e225a489e8932a82f0e941d183e293e74f7c10c82131265272e4f9836706d6272a4f9cb0306ca27caa0ac0c70839504e1409246a36f17cc0c591b6a82317c40c684ad091946de8db8622a81f4fc4176540d85da0bfa2dec6510cae00ac9af85bd05b60bfc09585a8a817234c48653dd8cbe19742a1828f27ba026410554098e2e1dec93e425980ae096247ec6510c92131c93148d391a623541b488fca06b40d48ed48d386ce0dac46954078432083c46a54058a7215824e9c4a913a5500e0a782f6a803088427a53ff8abe43fa9fed3f1005504d609a845ca7ab0b449ea835e91ef23dc83153fb8ca2192431953f9802a008c06752bb801e4aea9fbc53120454f6e6ce93db1f4d4fd60a481d6a753194432b93a8a42712bc90946bd8d7a1e4a9c1c19d27060d7a9f9c5bd05aa0be29f8c65f0cba04b49c653ef850e02829f6c66d07194f7604d93dc9ca7010401e8e52a7d714542bd53e5874a4f92595c9d515de0da45954af786ca2bda9f4c12b029d0c4e0ad8312a7cf167417453e5874e4f049f1c0e708654f8602a90978066425a84ac033212a090a9efc221042a086c49753dd8a860a3a9edc1731cb92ca6594821b12ed4f6659689d706d22bc29d6d3b127594f5e4ba820f13a92c3e290807c960f2c3c586843b160d435628f90d4812715041ff40918126024410553d583f20caa9e9c16b275e0cba9e8c021029d4f3e9d782fea79b056c5675035a06a49f2834c4ab031a41a29c0c2d927014f2e126925aa79311442d453c78a22)) (q (ReplayFast.packedGroup 6 0x2fc4677842509ca110406389129667317c66981c719f22fc46778425191a316c26f84e507b62ccc685844108f6424a62dcc5f19a6071c2908c391a292fd600c9422838f071c62f8cd2838f071c5d9c3df17652f6e2208a3e838f2f6c5fa8d170a4a34046778c5b260a31cca4281c698b74c1463985250072099c62d931719a64b542038d1520a6457296ad30518e6138427292d507fa345400c90b705324f0467c5317a60a31cc044852500725222910d2210f4934065fa8d170a4a2f6c27184e51a02099c62d914519ca01b45ed820903ee1394a428cf9022a41e2680c08b0072091c36d869f290d2fd65fa8c8d89c613940298055262d2fd65ed865303fe4cbc677930518e6022496f8d010742523ca418123191a2fd2997cbdb0ca607fc1cf808b2916334c96f8d01291e520c0918bf5291a32369978c8ca91f00e411986830d3a521aa46c3e517ea456c149841ea91700e429394898f4a1cb435094878156521607e8cf8a907047408d8c8d25ea3402a40c4090096033a12bc257048d429627a90a5285512e60cf82270972076aa3fc22301860772a3dc0cd084112de33984b709ed1ec60d3947e8c3f1ec430f546f845613e2a03c343269122360d491c508b622329ebc1a9111b18241af47b18f621c7c1c744d58b9e120c851446d881649fa1fbd48128de11b4a3d906303ea07cc0f893d709ee12d4a0384d5111a222c1fb8657269a114423943f7a8e2198482a85d307ed5206a3793d708da51ec27b84b509ba2cba99ac6490c8e4cd2a3dc67728dd501ea37867728de4f5c23684f7096a501aa3cc3d1086551bea3784db09ae5204a3d946f08da136c26b9478a8f751bc9eb84db09ae0ea4a3d946f09b6135ca40547b96ca1144454947aa8f351e45b25481878e2d92a3fc1a3005529ce15c8a72a8fb07e4a35547ba69a10c41fbc3f70a3551e6238846f0402195c21b5477844643729e2c1470b9e4f128ead1d5071951d68fd838ca4ff49fc28d546b8b9e11ca9ebd46b08da4f5c26e84d928ea0f1c5a65475828e07c4922546983e6051a911c4310866194491153a9a3fa45728e2c1a9238911b6a34947528ee137426c84d7169e22a45b588ad078e11b49d48451269951dea3a84db09ae2d92a3ac4dd09b61204a3a8b4b24562cd2a3ac48128d511b6218905508da07ec25294718c02181428d5469a8e2120426b9469167151ce2928619286951c6a3484db09ae121459f546989b61374a3483eb16961204a3483eb28df137426b8b4ea8db039c21b5469a8d251ae26c84db16c551a626c84d709022daaa33c015004e053a9e8c01127a151962e9851aa8c30a9c573545d85722b9a3cbc67709ed1d5e3ab8796a8b700e43c754578ce64972a2ac01b029d1cfe026873ea8831df482e5429822e053aa11c0110105501e26d8b34a7e7017462644b18c2a12c29f5c3a30a354f9633b9192a7af136426b8b6aa7a701342039050a197099c940418f84ce00cc865408da09e023413f818f0cf94efe2638b28a77314bc1f453b58cd613ca992c265060a090c3cc86d30a1a4c92559c441087e2aca94bc3810ba21982632c09f18c9167e29292968b33168c2cf86608b2f16642cb8660a2db05240a59142994f037c8b64ca5994e3294105539983821b0c38b8388a72b173428d524b8672492a9c3c679068a4d229c1c569087e1612977c21d25dd45ae10e80d90cda15a421f916aa703173c99ac3c72146080421b532d9856419c5ee52f1843a01cc977d1890209492e039924b22e6457a27ac66b09e918c63388630a5070f1c92144f5843e110427a527f80461002922c5cf08e948fe1b581b0a35f115425251a98cee121427b516f8a7a100a8a6c23b0569444e10e94589e17130c9344c23843a0e3a5e3d18902052f0e10e91af01fd2cae21f92829653157c31c4b1783e607ec061937f27ea052c9354b018a8a0fea578c16b245e41bc573938695df16fc31c41478cee418a0a0c14700060502575cabd153a23cc9758ab095d314ec8714ad18466099c0298bc304852b2633592ee93370d9c4cd4ab598464dfc2694a818822158253fc3a50a35257e19c833312bd299e4e78aeb06d22c5a4fac99d145e0da450e49cb8952291a4c9c36713e926464e58b2a92c319ac3338b2c8f6f14743db495b806e2f1a143c2871591252e2a693d69293085ca0349458a424dda3c5c677277d1c0e30193808dcb17f48d446bd8bae2ad232ec16524fd13b6302924488930e842244181898e444a0b0c18109da05822decf1504ca3ae22c4d32d076513b61f0943a83031944324818128c1122e371871887f34f4c8374181857a06040b086490cba0d041ec8f0b094e157c53f925d0a721534198806d0cbe158c245857901ce4f8c9f283f90446030c815820b26fe056409c84ed28ba16245b887b5163d16262c1878b0f0e1adc37190c504de16242de899102f6299c56881e7215516f64ad824d128916263da894889db16242de8b1f09da2a045748993049a08640bd826f0dca1ae2276c4ed22be1c6435b86e302f609bc4a5824d12c116f658489c509da25222c4ca4b144e271427682191281122e29c8702830319440b086490cba0d041ec8f0b094e157c03f8a7f24ba14e42a6833100da197c2b1865705724f942bd80e727c60f941fc822301864e0c25f902b04164fd49bf815902da) (ReplayFast.packedGroup 6 0xe0c98489b31a1a18cc5eb8617152e00e43c78bbf109e2a2c52e82c30da61b740cb8c6e92b734443ce8381179e01d40ec86550c9a0e0c4ad8d09261234343198617157d256e29284a70c3251cc31a8a8b14ba1e7c12692a48f3b0764101820703ea07f44d48c8b186e33f44ad8d09196e1e745f982ef05e6309c6528d1104ca51cc29292a50f3d1e7661389a9191630dc67e895b1a1232dc0dc811d03b2080c10381f503fa00f40a286b10d661b643ce94731a224b5c652826524f5256e65b8beb1a2226a46458c3719fa2f3c03a895b17e2343430b8c5d17e6309c2c68b8497e3256c5e78c3900e9256e5f58d111352322c61b8cfd179e01d45eb895b1a1a4c245f980371a461ac436c878f184d256e5f58d111352322c61b8cfd179e01d430b851d12b62fcc0268c27077250e46754beb9352322c5e7807506fe0e0483b859d17ae0bb4613801320960ee46868bf119d52e16292803d16074a542da49a9984e32dc1608bcf00ea304c63789a916062fcc17f803d20ee2f5c0448beb0a06295a581cbcf00ea4c24579d077052d26a64d48c6915e600e45eb49a99a1207d465b8c1318de0d2c1bf81fd07062fcc0ed81b913512bce65b8c1318de0d2c5e7807503b2080c32a82070c9a07d40fe8af326160bd48ad8637194a03345c24af398d200cc09c8d0903ea193427d8cb7182631bc1a582c10caa0dfc1be8d1105f218d430c833115e62c0c4b5866f06dd31a668481f5196e304c637834b03b2080c10381fd264a329417a8d110b1e1e3c29286190d09304e609803905222f5a62ec41322b5304e1c1837f188633ac1498d0d0a5e32dc2908cad20f6342436d86d70d3e420c609877f1a21304e2908bcf00ea41dc5eb808b18b62ecc5f94bf185a633d24e1c0f5057d26a64e189a897d741ec36986f9209e02241a5827f0d9a440c2868cfd19d60b342cd8491022e11725e7cc5f184d2efe94f904f0da645725d9c08b0a5e45748cd86d30db61cbc34f83e9015e121c1b4928f0d9a33f25c2c30517092e662d082ec970310fca2c4b2b8b1a04749534ad1855a42da511d23706be180c2e0498181ce18f41e3896907c610249f14107823a34142829072820304040f381068d930de40ad86c892ff25fc4c0897a943b19a40c684ad036127e606c8b2a8da313cc902848e8d7f263435f8a1513151afe15e88cb08821afc498821113f24ed433586d093f319e435f8931095e27e44c74a15890a13fa500c48520c527e625384ab131225f42fe92628f33180c9db4711878e4f8a368d0fb056e251a35fd38712a51a1e33c93488c2319e4a034535898e18e2299c24d01ae15ac3d991cd02090e1e2b583738cd613d422090f885a7148416943718a220bac9e1436f830a0864907436da6ae2efa19dd39304150c2e11e82968613106c8b7842085cf04d494782f8815300e483d8da901510b4e01c93a8859314542b042c7847a453213cd06f206d094e1138146846b48bc57386bc83670e040b1938d02bf1744195412185a60c9a08fd1f503ad01d665882e7182607641bf838300ea31a462182930522330c66a8bcf0a5e14848ae92b70072466c36d860d0c2e1a7c66c8c5b015e2fac0d6836905ea0bcc5c28bb3192d01d660981d9046a0dfc1c0811f069631fc5bf807519924adc01c83a10242336496b9315192e2fac132811d04862b4436986db173219f43598057259a32fc1eb8ccc8243047c1a58c7f00ea304c01c838106fe2dfc66482e703b214943c7858d0db61b6435987790e12348c5f582ef192e099409091d106750486609811f069631fc03a838106fe2dfc66480390f1e1b6c3598d2317d60b9c1778c9703b2099436c87790da6413c2c6852507424adc11a91d10242143c12a827c82430e0c1be827713f1047e1738c1306fe0e0408f8c7f16fe01d4664803902420bbc0af8beb0db61acc691412187020dfc08f8c7f16fe33241d08c1300ea00e495b81d9046a2e041b98c9704ca090c36986db0db2413c34f871104f209fc14e829b0a6a0b1c129830b06121a1c090811705da167466c82c9036607b436883870c220dba164c37101520db4308821d21690b1e60981d9192e09941bf83811429047e60981d9023e0b1c64b8265060a09142818798858f047c609838306fa057c01c8033179e2e6408782be82bf304c3c785e519b1047e60981d90da6413c37c82c7192e057c08f850d059a0b24005824d04f10b1e182932500060b1a08fc6d302be140c08f415f8df2413c173910d04fe04fc00582f517e20b3208fc3310da61be48278b8103b20dfc1b9837d0a1a14cc29a82cd0592002c0af811b023e0c3c13c829b143a280449c82190d7d28061be837f143a304c5c081d906e6288c33686d103da08640c742e785ce304c0ec83812516325c132830514010b9e609837f070231fc62e807505ce00e4639c58b0b3d270e0ec837f0702270a62dc037036a02ba616c37f07020bbc1724bf18b1e33625d9c30518fd1bfe08d934125561bfa5abc219043a23325aac9d9167a12bc59c4b3382ea01da0e3c1c71859245611b80890cf9071e62f8cd307a233945d98c5f19a6071c67c8bf119de137c27184e5084a2ccc5aa8b3116ae110406389149667071c62f8cd317e233bc67c842509ca2d440e38c5f19a62fc46778cf9084a137c2728b4f1666317c66981c719f2)))) (q (q (q (ReplayFast.packedGroup 6 0x15e4049487b844210ec42bc569005120ae23d8dc08fff2aec22088f2871719a48e9838a8ff719bc97747f3806a408a3eec36915451f266f58fd5036e391a1d3c23f047a18241b143a3842608443ea4241895e188a0c1cabf06d626e2083c1b5020d00a633692e8804b46940eb4017804a060c43d82210fe640d4012818310f622d400b802907460e9c98f87c9094e10ec1208888804b00a401284851159060e0148025090a22b41c28029004a121445a897115da20ac15e87dd00e611040c147f59d2a3a5c2128e988fe722d400b8029214a1f7235cc5230765060e45a80170052085c0c186b90d6e1a9c3b6810527361fd23f3c44121591f2600b8029003f19bc7294017803e005c3e4848517ae505a3e4cb8110ae00a43fd87c90ffe13d4220866b0ede43ec3c287e719f21fcc2b4858697031e2c5c0903510ae00a43fd87f30ffe19bc110843b22fd08a633c82292161215e19888571a1221ec19c882a9a130e1433c8d091e913d8e0f890b090af20ac19b88568c270dd40c686129e9342c40f891411e2b17441964ec58cce13c2760ccc3229e44fa75cc2192855394e9a194009be7086c8ac4d01887634026e0c15d26a1335610f90f28feb036406b87f499a70da489d4b81857a21ea451c0cd03bd227e2b48b8091370dac50e42cd8b2a0b32423d23b075d20f613982968feb226c67c883c805300a43fa482f842a348a014c4790f1600a2414c0730a651fd645688a30fe91ce6109818d03811c362f886690c411b7e045853704fd16f638692668a2f0cc4289c5d106510b36091834b059a410c8814503887e421a224c42526e61ce45ee43a9833a0d6a119c2330072022c8f143a5a4ae41ea1ccccd519a50bc633390688483031c20d4025908e009462f83a51d820e9c7628ec9084a009401480f5206a22240638dc10076022c05586990d421cbc396850307cd00a68939416804b0e8c8bb8eb9282e009401486d3048241ec01c8df3021e449a120c0290d320e8c75c83a71fca0e947f09417003e005c29082410a4a3fdc7fc82951be617940458f930b7a3fa45eb9141084a33e4055889f113500a61d183a71fca455475c904f005214842928ff71ff20a541498df31e921794045827d1f260a648a085bc80530e8c1d38fe522aa3ae411983a91fe20e947f083990052450478a85bd0a523e4c287858d0b2a3fe41788f6280531cbc827915504660a643d18f49054e0a4478a8df300ae14a401c808b08920fa2012d417004a0ae489340258746450478a88291f263f040128f4900521b4c12182451ca6149417a8ff880530e8c1d38fe5074a3f8428b8029209e1b7c881825906920d2c18182ed1ec500961d183a51fc2450478a852900ae0e9c7f2915504660ea47f880250a260a4c148828f1fee37cc8e28521128a00e4045882f08921b4a8aac52f0a6e3fdc1498f489053505c89383a3074e3f941d28fe1206a45544145177a82e0af48935155884a3fa22aac0330a421554123515389524c328a6c64f0c8a17b287cc671283942a610c8339285509662948258a0e7193c319505383f2054c9bf5035874a0e9c9f15027843e040a691c5690876518a68bc15d1a2b11ec8ab4d1183de42c2686c21f22ed0e5e11283969a1740a415a4d09856e21ea44fc43d0882227a682c345045934062b4917699fb12146094cf98af20e941d380f1087133d60fc81f103b5228e23d8cf50b9e228a576c3a50752056c0ae8aec99eb11e423d93b1114533be078902699d70b440af4aed90ae2bb44514ce5868617441c0832b065208140b394470cc133662e893c299ab0dac4d84cd3a54626c2666c341274d126e330849b135118b631686290cc133260d293ee99870d9c93e4cbf874a4afca354cb78a7214ec33043f98bae0fe2658c59b0b81325e2ae851a991b27ac58f8b7127422dd2645d0151cba4014764879b1e9531fe24884cc960b199c2579034939b10d413c4993a7b2264c4e6836b1609264e1b2899294a307549344a41948210f45284c6f82ca51aa634c59b08b931562dc851a986f05942394bbd8cea2ef2613c5d1065d114e1d2816508e6114c28d4c138ce6130427b49718d7e25c2207c34b081e09fa5f9c40b2569140e28183b297e300fc8aa4beb8c5e15825ebc78b01052f3e30b93f6977f085425584f28f133aac1358d808c3b18742c0c7890b012ece8a98140970b175c9d24b0182f242a252ec05314b909e613c9144952f0e4c15f4a5d84d231524d9c29926d9125e2a28497080126a62cc845c8743125c580400d87420154231800d0ea611324adc59b109f124422e44dd81b2137438c871d0d6e1aa40f6817b035f06bc07f479d86ca46320cbc5110b8104ae65b8bcf00ea07d40fe812b17e6141c0cb81b503722f5c83b8d088a0f076c83b81d6832f1e7428381d90706269c1268996825704ac6134155819a0772095c37f0f3a0e049188c8b179e01d4026812b02aa34249849077077234345eb8ceb0a4200e45d94155979e01d4095915b0f3a19540fa81fd094e05542e08abf0b36186c67e84a11a1a4c2c2038bd703ba33ac0dd8489137505565e7807522b61954326926282571e745e78075009a195432681f503fa34444ad8cfd025605540cb8d090c6a077430c80cd155d065e5e7807512b633f40958d110a4a0dfc3ce83812462322c2c786550c9a) (ReplayFast.packedGroup 6 0x1872364c23b047a371c8818dd08d8f0b1c14c823b047a0afc07a8c490156022c76e446d802e146428a846c8adb08f41b583a710fe12b4163823f06b6067443d87e5114a09341a4823b1dc239f46e9808900721b1c36986db209e1a7c36f910d0f4215b43ae86f30f6602aa363c23b1cfa07ec0f782c705321bec78b83df022a0afa246c29507470e9c1a4823f047608f473f8eef1dc63cac2468f1f0a6e023c8818a57209e38643698c5d0df63c620dfc3a70fc60dac43f84ad0fca08fc11e835b033a22942a682970a0606fc1d180c710e1140e1d383490a3208fc013823b047a39b476b8ee10a4241dc76d80410d9a117476f41bf8fc608f42a68297074e0d2411d81bf1cfa41dc73a851f091a39dc88188710d12413ca0a877d1cf2140c3ea448d802e146428a848c837f005c298823d0a9a0a5c05183a70692146411f8515047614840df8eed20ee3b9c37d86d3209e440c774848d881a49fa0dfc3a70fc621fc26c823f047a0d6c0c3835d0bde0d241638595091a1d8436381bf14ae036c36487ee8b2b165496486cc914b214c1b5880a90f7208c1b5880290031f8c163887b10020934452487b847e08f41ad819d06ba17bc3f283a710a6216443d880a914b08fc11e835b033a0d742f783a7104620b4401887b842612b450e887d23b1200611f823d06b6067440a823b1ce608f476c823f06ba17bc1a487e310023c3c43d8f0d113a21c420584111e0e3c0c88190e90df5227610991d890f70e9c43d4801874e200443dc4ad114920063f183a7047e08f41ad854d052e028c0c3880110fe19a491f480184763c343f183a7047e08f41ad819d0a9a0a5c40080a3030e070c1d180c709a120060518a1d047a08fc1ad81fb06ba194416386c1218a1d6465387a110e60f9482a47e3857a1f8a3f2c23f047608f41ae835b0c9e4e723f1c2c7047e08ec50a882710f61f943f188c3043e110433590fb09ea2004039847b0a6622ec5c2885e8fcb1f94383c7ed109516062c087068fcb2854413887b0fca1f6a3fbc0cd110d1f96163856b0cce035c10f844121f643c48ee9261094e1f94051916902051f9616380d70ad608f414b854d0b0a1e4435492010fee1f94443c22523e521ee50a8827058e08f43e68833106a087c2b5844110f620844438803044a225c81f887d28c5225e25384a9105a20940cf8154910f17cc11e8369095e062c8b090c110fb1534994487b88820b1c11f823d075243f48ee8802909308ec11e8ed904ce3a1241cc515047a15849fc8296904f1fb442447fb84d239ea3f6d387047e0d14a3382f6898b0d0411f823b0a250c2e198823f17510b1e41c830b098a0b1c7f28827087620ca1bbc379047e08ec11e8f5b1e820ddc78442c7858e0c2c41c82b710450b1e262830b10723f943378833058e461c9a78826858f0b1c41c830b06ca0d9c41a8803104a08ec11e84c711fa033468542c790720c2c1638820898b0c2c262883086ef0d34186c34f061a0c3c85a430b86160ddc26288391fca1f864478887087622421bbc8390572007411d801506ee020c77c47d98ac600a2365c0d925dd0dde1988839061613147f282b706ee1f8444e88bf11061ff406c866f1fe10dde26288391fca223c443887b10e10c2e41c82b7206a131441c8fe50fb20ddc3f0889d117e220c40d843d01b219bc16387fb10da157c1b2830b014646ea1bbc7d9206a131441c8fe5058e225c9b7855f0616028c45083771102119e40c836510d50dde9b784d70882087c3f68873101e218406c91f903160ddc35186a70d961d0c3b78159085643c427a83bb08ce129c23c887d23da11d23f6c4410cd61fb41b2881301b23fc43f247ed888219ac43280d91fe21fb2450c7d50fa60d943e5489790723f9444b90ad0882410a44bc4c510723f94440889710321f7c21f856921ed1f6681a84c510723f9411e80cd1ca60a5c2a6855f0ff61f64440889710d623043ef843f0ad20d9c88947d991421f643ea87d30fc615a421d822106ce5162450c01d04760054220821f21e622840418d4c9143449c43c912f06ce15a4450512790ca21842b4912ea1e71104856c01d047600547558f0904ce020c6c047fb898a20e47f2823b0fc2227445f888310da230c21e80d906ce3aac784826704ca1fea821c43b0fb140d615c8838a047507c8be92709ff322a440a84ab1149304e10e942a97af130c81444c58cee1312163c23f047a0d6c1ae81fb0ca20b1a262c4c51072145411e8bd707b6304c27b8a8108260a5a5ebcfe50a32009c00e8015090a2f5c27b83e3096a0f3422e93c49fc312d42014b819b9636e41338d1e913f087444f47f186ce308a262c83905721f5c41c84c527f2224440887f1112620e47f28887087e15a4108823d056e2e04438886306ca51642a682968fe320e47f28887087e036415b8871104a46ac38e86a924021fc2262c7d71fca221c7f084c51126224421f86650fe23f9444380d9056e21c44128ff186724bc27f2c0f10af20b1a7f0c48524d13d262b4843b284d3c462f991d88e1b12b43864e53847e08f41d44dc18abe03341854d11868608fc11d8329064e191c7b14d09842e01cc0bd4cf99e223ad41338d8a874f06a41d34b81847e08f489c45778aee0ad2576c20f24ce12bc38792270ee205dc76248b58c9e191c688835e915b4694036826e9113)) (q (ReplayFast.packedGroup 6 0xb1c2478803106220cc15e856b0cd61f3422090f50dea43143b8878721e22efc2c284a7105a15342fe90fe891f093c15e801d002a020c163823b047a123c6a48d37049a09946a983430b031fb441f448f8fda1f3c03987e8849f093c1d1c3a310e1093e127848f06ca140e1d18810891f08f4742823f1e5e08ec76c82c705320afc1d18825109209946aa8f35021e17946eb8f4507bb00e41ebc58f0b3d0e8e0df8004849f08fc11e80052272218c0dfc55f0a0506c6163824d10450016312888b036200143f1824f035a4dbc1d185030a9a06fc43088830cca0f5c24384ad0d8d0f5e07a878b110212bc10a8b05236e46e43bb803726561d020dfc5030a9a22c410981bf058d0e8e3f18005049e06b49b7888b058e221410983a30a05093e45b888b0c4a06c41f280050fc60f749b783d70a0615342478881049e123416388830ad6518c21d887326960f649f1448f86ce219a1eec88b0c4a031c0d883e5000a1f8c281854d07ba0e9c1eb848f10c221a443585f10442188c8ec448f874e140c2a6848f094e1b1c33494090b011b1e163888310fe15ac2b6448fa8fe106c1ef91a4891b50bc440821b0fdd0f763f185030a9a0b1c407881b0f1615ac40c8221283106c624681b087af089c0118515047a030c14b92070ac245ec2618bd70c9249a408a83d707b912363c5862487bb0f74a368308836300140d8848d091e23041b3886a891f12343f1936f058e0a6424784a7057e51fc0cf862306ce22da311c86f095221a2247c48d0c461f8c1638299057e1f8c9b78515047a030c14b8561074e219c1b388bd091e2132311c83506ce2082247c3670bee46d43b0871f0f1a131442f448d8fc621e21d3c19f097a51fa0d8c1b1000a1f8c1d38885101e2184440848d049f0b1c14c84a7095221fc438819f049d12363f188850cce17cc1638299047a123414b854d24fa1ebc38991b510fe067c247947f057d123e3f184bd10e112360668870874f06c4246881d1182123c11082c7047a0e9a247c0cd112512360d8848d091e2052246c1b1102a1f8c0d886690b021c5c3bd848d0c46129c38c86e3047e08ec816862528fe309c0cf82c70d8e1b2412688ac8d93216c25488588d8f0ce419987ea8c4b1f8c30e4623858e0a644018831112e088c15f4581871e461c3fc448d8cd206c400287e3091a188c11e854d052e160430e80c7102118761638299057d160611e854d052e123e066888a891b1f8c16382990be217cc434880d033e218c25e824fa4ee0afa0e2c0cd10c506c600287e3058e06b49b788b7091a06c40f4818b10c2208443591ab095e1c7438a87170d8a43143bd81c50c7e0a94126824190a2131442041c58cd208fc11e889d0c4215342d582970146071409c848e83631f8c00281ad26de22dc246823d03621c743d791ab1046218444085f30cce12bc120854d052e210c163823b098a214c1268f071e1a103443841b18fc600140d6936f116e123436281b10e161c543d491ab047a218444085f30cce496443e824083631c4c36287710fc600140d6936f116e123416382990a2a08c411d823d03621f0c41188611102499c8ed84af23ba496413a93470f42028c01b811b10fe0a5c15f8561110603d421d8c4910e61a641f5867d049e3c1a0d8c6c5047e08f48d587170ef606c443584af24b24d1c0518139052e153431285ab091f0bfc42041b1836212bc454448d916e1f8c002848d058e0a6495082be891b1f8c0d6936f091a17cc25381ad0fc60b1c11d823d091e12d4281854d17e622747838f3f110621fc14e856d8cca1602281c2c7053208f49658296891f1e2c41c448d894e1f8c0d6936f10c221b48c6871d0e261e8443484b510c506c68d587170ef619a40c5823d198621f40d843a7852e0e8e2a688c3037f15aca0c40058fc608fc11e83a706ba0d6c3f285ef0c8a061c0f7819d037e221441a885f117a20741998213000a0e8c363848e87471d8438f942b1185001616381bf106a1f9442f824d047e08f41ad819d103a0e9c45e81ef06ba19141a4823b07ca001414b861d0d8e0e8c2818e7d091a413c3be937120ee39d2281c3a3069215b4281446d88da440a363c4a7095613f4460461d847608f476c8e731e1e15b6881852108db413ca204005869206fc41a87e510be08f41f282c7049a1f8c11d8295000a3b647398dcd2206442430e4005837e20d43f2885f047e08f41ad819d103a0a541f282c7049a1f8c11d80051cda371c0dd861d1dc21a7c23686db0df63b6a002c1bf0fc6221411f823d06b6067440e884d069220d43f2885f052a0f94163824d066608ec8818537011e1bb434f80050ada18746e48dcb1baa295c17a8daa8c3b00e4363456d847636dc7388e81036a0bd470340058692440c82786d30dd61bf4376869f037e1f8c11f88350fca217c14a83e5058e093411d856d1cde36dc00286c68adb08fc11d878f000a00e46e441bf847e08f41ad819d037e2052246c23b047a39b48818e7688db005482541bf858e1f8c11f823d06b60674400887b0fca2294126835d0bde0e9c1a4823b06d621fc25681bf091a0a5c2b6846d0c3a39b473b8db7220621c437684110d3e39d401d86c68c3b08fc11d823d0c3a37246e38dd10d9214dc047904f14ae1b4c6d586fb2612373a30ec36b058e00e436388830d3e15ac33286db0f1e) (ReplayFast.packedGroup 6 0xe66013801502a5036e06d841c86ef1284184435180760eba1a7c6691d81066610a8198869b19a43f8431186d61c32187c66919850c3628f844886170e141cc43058cf23392161c22121490a962419380853f0d04675429d8bfa4eaa13bc22116ad09d604b94808243058c090424189024f12118c4072569068e0d191ae83cf19bc4b041c5825230b20d8c01705320b1c8a141998cce484a0c3c19927e9036e21084bd0805001606d82410186061c0e2800510a9061e06d823f004e08ec00a85d10a260cbc1a09052800b06c4163800504ea090407a818701b606b411d801501860714118824d1ce63734054852703cd08c60e28824800b08c412081b1030e036c00282c706f608fc11d823d1db23cbc633824d061e0c14411883324e209dc2b5866d0e2a1b9436785f71059090630e8231838a1fb442241c581b6370400241b1847a08fc002913901b6071411f823d000a44e40d88296830f0a7c12080db030e030c002823d052e157c2a680f5058e0a74448856b225e08c4422429f830e09dc002823d01b6030c14b855f22ea21140b087e10537039c82a4277802e001411e80db01860a5c2af85190a2a40ac93f824f897e51fa120c0db030e001415e9175091908c61858004837f01cc07f41878c3a061c163823f047a001489c80db044a19d414c818110c5061e30e87ed058e1f3c06b884b000a036c30e83970662207c6888187107d036e06d81bf0fb5036e3c580da837f036c50a8240830f42ac3788705058e207c12680f5003a005404187e9030e0d2c1894187858e08ec11e824d00e6352206dc187104e061c15e81bf01b6110411841bf8e0e061a06dc187057a08f416380db052e028c0df903f04631fb43e741bf830e0af411e829727f20014253862327fd036e33582c70ad614ac0c3838501b600142a6855f28c60a7440881bb0fcd061e43c80db047e08f40029139030e0a5c2af881106ca218a0c3c23f047a001489c80db08ce0b1c051818706ca21b442081bf11420a5481f84a715dd06fe11f823d000a44e40638862830f08fc11e80052272036c2338187049e203440d81bf06960b1c11f823b100609347754187830e08c41d14241858e0a644e142319a2216020dfc4411022031c45041b18abe218a0c3c187101613144034187847a001406d823f22720d9412040db830e123c06d81b1000a06fc42a41b1800a202c29582c7057a1f4442e84410cd643ec2798bbf094e216442a80dd8bfa4ffa06dc48f0a56093c11f823d000a44e416381b1101a08c406d8861057a1f4c43691191041036e11f823d000a44e416380db049a208206dc23f047a001489c82c7230e095438e886303d2035c06e80db0d8a1892118c23f047a001489c82c70ad621b20d8c48f0a56135c12782c706f608fc11d81b11dca0d34118856b053e140c8c3871d03da056c3fe4231847e08ec0d88ee5049e0d3c1a682c704ee123c29584d706f608c414d82a50a2e1bd437981ed0622190a14dc005058e035c14d855f053b21c415e87d6853708ec163824f01be39cc002860d004608f414b8f0f0a42155c3be87830e5e1b745ff86fb20f63c1c78180332902043c6a54231847e08ec0d88ee505860b14127834f069a0b1c13a8277091e135c1bd866f230e095438e871501ae037436286cf0b920a6c787823b1ce61484247852b049e0014306823121121efc31287c4853708ec73980050462157c14a8dcd00721f149724255a30e431c15241b1849e0b1c13b848f0a56135c002860d06f608fc118829d053609541868e8906ee06c433791870e2a154c2c2818b06a2157c3df86cf1eba171429090888aa7461c38a870b058e0954126800506a617d42a9855f1049154e11f8e89000a18341188f5d0a421f048444377858e093429584d7057a20cc3e6866b08820dda186c2c705360a7426b837b069a145c186452b8442087c10a880f057a1f2a28bc66f0cd6140e3838882891f061c42d824f058e08fc11e8005227221ac13a848f0a0609dc3e3860d003a08ec00a8295106209347728e731e1e0b141618517266e352a28bc521058e0934118803320f61b4c36b867d0a1e420c06e80550ae217242a990ab0dee14aa281c2c7047637341268830891f001411e80a3052e157c44741e7a0a23c0a0c3cd11030e220440c888f047e08ec5c288b909b6084c11e8005227221ac0c582c70abe0a5c05180c70fbe035c0f3871d0a2e0e220f3c005058e0dec11f823b0d8a07b40e18159091d061e688823f047a001489c81e7030e140c2c2855f052e028c06391870e3a1aa4341880d0f9606548fc8817233e204a341c187047e08f40029139031606343e9886923f2467c4324585847e08f4002913910c6062c408450390c2062c40741e79a220e8c6888503058e093c2c291870e3a1b1438a866f0536036c06e80d703ce135c312823b049e0b1c14d823f1dca0a7c11e800522720dec14c8863069e1b3c2e193c306822112312c23b1ce608fc77280050c1a08c411e855f052e3c3c05180c70a6214840de87bd0aae046c01e90830d05188e2fe8ff88b0b135c688823f04760014163837b0b0a157c4388221230e1c740f68159184d161626b8d11000a0b1c1bd823f047608f414b80a30a26174424685e5065e18e40ac84a70d161b0438a81c3230e203a247c32f094e47b2127c24f000a))) (q (q (ReplayFast.packedGroup 6 0x1f840aa81c701fa1ef420b8bd08fc3425c3dd805526351ef603d86af04d64a0435880330412336c29282470dae420c36d869f19ae1ef41fe8cc50a5e1dfc65947bd97a21f8420e46b187b61a4e32c807b0662192c10485ec8a0f16343de420984121abc0aa81c70a0e41dc96e8411080a178c6878ced17b20b4c67b450780f61abc13592810412178c6674209841211e4357807b02f20cc40fb8155038e4b7c135803309be07fc32c84e112a643e426692810a0e332c3fc8bed0d261ac496642098d5e01ec0bc826b04111fe652e8b012635082603d833103ee11e44a98155038e138426f865921f213340ea820909ca04545258941127a4d1446346af80f60cc432981ff0cb22e2c3fc8c2902f21abc5f1882112a6304487c82f306be20b64b8898f06ce259a410c7f900f60cc441f46af971600c43fc8c2900f605e419884e3108a309496686af0d1e297441089868ff32e2c2f183db186a30543fc94448fc34c14635904d198d0ff60aa81c709c21394988428d8e461cbc5ff8291180901ee14685eb00f50a3614687e1199e33dc5d78c29006605540e384e109ca20b45ec80fd106633b4989840507fa343c04280ab1b524572419c155038e0b4c687841125b920b63f08ccf02aa41dc0e347e1975e30a41d583e30776432c98c428d80f60a343f085e517751f865c587e1170e00f4419858f0b1a20b2419c59f17151f865c585250b564b845d5858d0b661e7c36e8637171605540e3907726122e0c8ae8bb68c6f2e2c5cd804110650a36146807a88bf0a9c14b428d8ca607fc22b83410c6e1f84282858b0ff2163c2c68843109205d40c7845f1912314c11f8bc526b6123400d828d05d9117e27184e125ea117c5cf8c3a9093138c2708be690874b841778c888c6f115c0aa81c71096210c17a8c350c6e4bf49848c5d1091212e0ba85e525f633ea424ccfb19e22f7c1698d18908717945fe47e18fc2210a411cc2525c22f8a3f0c84918421f844118be302ea4bea3f0c155038e317420987e117c52126019859e9087511460a80330a4a16cc3cf86dd048e099c8ca931a908332d497a8c7c8c6f317c66d445789be138c55d8ab708f6254a03dc1f7040a210c5ca8c0d0412138c0ff84e100f618dc65283db1932178c22b8cae80f700cc4208c9900f61a4c35883db108a4b0465148458c96196496f85ec80f700cc0aa81c700f630fc02a8077194203f483b8bca9083149ca268ca325be4bd4657884118f1210e5f48c0d1086317c64c484382aa071c97e930920ee327c6558bcb05a63282420c5232291115ea1b858b0b1a115c651483f8c9619642f648398b1a50da41ac55f099920ce5cd90a7177520c697a8c6287370e6c1ce8cc0905b138c2708b9121ae2eaa413c05d178901ee019805304ce01ea412d2f51925208e5c58bc102aa071c10481f709ca456c20283d11842045460e8c1901fa41e2146c28d06c1208661284632641207e397874d212120760bb91328e6b118c40987352531206e86b8ce08b2b0d2c2ca4819836e2fc240bc03f1765205608e803f028a44041d7481388c60f12408cc011862306460a8bc1184a30a41d8880f88c62dda406c0390b3d202e07e9220900f1494a2147f98b1a163c3fc8c249007138c2708c8521ae33a2400c4e309c2323c86b8d028ffb16d4286877e8ff34bd460447e789d226421dac3b5007e2ee231bc17502ee2e520aac155094e194c32587e70c6d1fc66428c87084a320a3f3c7e70abe05560aa930702aa137c27087f113ce27a23f8c4df09c24cca3f7c43d16211fb62c5858d0b1e447c64441558fce129c0fb81ff02a91fa621f8b4e8fcf2a9c3f484df09c21f9c59c47eba1a62cd23f4c4a725e51f963f28b49168612b44ee47e58fca277c25489da8fcf2cf42548b368fcb12ac2578b448fc74f7c4ec423982ea08e23f0c4df09ca05d44bf47df8b1a163c66592f519011f6e32b86490aea1f1c2f647d7a56224b41b3892e8c8b0cfc45a93d5065619147b147d58cf23d8c0af47d38abe2bba3e8c5590d051f3e23d843b16951f361a294528f97010c90a47c78b7612323e2c12905e6054a3e1c58f0a3a185c29885b50f2a413c37c840e8f8305cc59547bf823a11323dec527008249022d6c5230c2a16b487747b1a5660bb2379c6f302ca11c23d7d06d17ba411c84347ad87d6107a3d4c66b0b0d1bf625686fc84b3056c0ae82588f4315ac01444558c0211549b2478d897a067c3c6406380ce018a304c1a90c1249bc22d835e8f1b088c87347878e0a0c4a3bbc0ef00551d8605f937e8ebb158c21b470d819202e42474707818a4dfa37ec18d22ca1d6c3d546f78882087c88b46f5887e4e2a379c46f245e174c17446ed8bfa18ca05bc0b702291b86026929084b31b8412c46eb8476178483285970a8e12322c9c0310b25005e00b8c548dcb005c64b46df802e51c2366c01728c91b2600b87b0823f005c08f46c7802e47d2360c017162d1a0e00b93948c87005c8b6463b802e4722312c01727f9188e00b934c8c3b005c90e45f7802e4d7a2fac01724d5171600b92508b0b005c8884581802e48622b8c0172385154e00b863a8a57005c3d6451b802e439228bc01721b1140e00b90ba89af005c82c44c5802e40ea247c017207900ae00b802a891b005c28d446788164b4a224c15d0cde34521d1c03d07ad) (ReplayFast.packedGroup 6 0x1b241f980a0901736e474f81b71c11200e1f9849e834b0694400c1a100551fe625084028fe3027420047ed9f1e05dc72847e18bea04523efd2b30269122e137848b22bd1f2e36693ac8c8b0b44322453fa25a14fc20e47bf8b0a1ef60d882b48ecf0194030820a8e7b07ec864902b0aea10da399c05d0e43313414b46eb818e25fa35ec03510151ae629391488d6b1af422d46b18ece440435c46af8042054a349c47302ca054a272c04509c9198604d820a8cb314ac2b0407b8a420912031c07b00c5194e03d92148c9701ec3e5463780f61baa316c07b196d126e03d849a8c4301ec4d445af80f618b219dc07b0675168603d92088b3301ec830459780f62e620d9c07b0365160603d94328aa701ec9aa409180f6024228dc07b0b31142e03d85968a1301ec574450780f64a5a272c07b20bd138e03d935c89c301ec2d0413380f604ca26fc07b0b01135e03d9216899f01ec8f3446780f6434222bc07b0aa5105e03d90e287fb01ec28d43e780f641921dfc07b09ad0b2e03d9056851b01ec330420b80f6082a102c21306ca51d489e41ff8d0617b20fbc043266d071e03d81c920bd05560058003015501ee03d8205075607dc0ff828d014600ec1ec845702aa15345f18c1925c2141c18690ef183a204439193052366413c4d98c0482ab115c618850708ae139403d81ff051a0f6410281f7007605540e384e108ce30646148823183a0ebc231808b084a1c8c33f872f077e14241f3428d8596115c0ff8205051a147c2918be302aa071c0ea8155038e30c42678c34851b01ec1ec83fd03ee081460c8c1d075a109414642cb88ae2f020ffc20518be105c2f1820503fe00fc16583af0e46413c1fe8155038e4c4c982844500f60f641d58c05102230c45e0936d053246ca20bc205007e0b2c1d7872d0dba0ff41f284df082e2f7c8ae8c348597137c03d83d9059633c467384e307c2344a165c5e3040a07fc03d83d9007e0ebc391872d0cfe1d3435a82cb19da33749668813267e327c625882719090b2e102803f075e1cb436e807b07b20b2c27186fb1831138e10281ff007e0ebc391874d0e5e19fc0fb8463084a142c3df42cb840a00fc1d787230e5e19fc2f1807b07b207dc6718425264e2ffc62b93f318e107fe26f807b07b2081401f81f709c6147c87787230cfe1cbc2d782cb25be33846748425264e14bc28583e718a6192c00591210bc6322418c81ff103a328a165c5af040a00fc27190ef0e46137c6788d07059620922d7c205007e138c877872d0d42137c1f283fd0b5e31d45ef808918b632f22d7c3fd260a081401f84e321de1cb435092df18da2f540448c5b1969138e26f8155038e138c20b85af25be4c4c68144e389be08142718d0725ea324c16587230e410b2e08d81f709be01ec1ec8ce7084a19fc37c872f264e142c63086210595138e03d83d903ee4b7c67084250ca61c8c33f872f0a16138c3258c888a17143428586368ca74b7c102872b1849192e08d807b07b233840fb867f0df24c9c1658c530c430c0c89045af882e4b7c67444df8c4216bc1028523007e0ecc391872f0cfe139403d83d903ee05540e384e109c6192c4008c8308ce200c329932709be4fcc61d44e38e5e19fc272807b07b207dc0aa81c709c6138416090d71002338423388030ca64c9c26f93f318a5194e0fb84e309c2200c5ff87f1084a206a325d37d040918de1f380070785188641c82048b5f08144f894370c2e163c2c6884089bf20c4636445798be081220bc155038e13842728d1908ce33c20ffcd1325be33fa0fbc1f70a0e33da0fbc1ff03ee118c679820525be4b8497a8cfb190e4df45f741ff80f60f6466f41f7882e11e403d864b09be138c32c8457166a261c5b2821b03ee17b41a091210b5d07de27184df16ca05540e3865303ee07fc27085ab0b7e13345b4938724c2199c2f88b190ed61dec310836715f203348a882f306bd16be1028cfb189e148c1e2908d0759105e27184e116c5081620b8205199e141e1f0807a8737457401c92ae840b331c03d83d919820e6c1028cdb0fbe05540e38507084a3314982931318d6335c11b85310a3a16bc22b83410b6644843ca8c450a52143a2d7c20508f220fa283c4df09c613945a58b4f08f6260a102c4170bc6141c5f68417199e4b7c665807b07b2330423185e51932179432581f7216208142718659156e2c644c382f3066a0cac56d4507882e178c66792df199601ec27183d91982118c2f28c9902ee261a20bc3df00f5082699384250e7a1cca03dc155038e082403d8b9b0b5e41dc5c1407b882e01ec198864b0cb217b43578041041201ec2838265171e105c5d792df1756494c391872d0e9a1ad499f92cd17222e1c17984568a0f08243578507170616bc9408b9a8b5f08243578155038e4b742088bb7174e0b4c2028ba28a0f08240aa81c70a0e41dc5cd4507a5021aba20bc5e304122eec1ed8b9b082e4b8497a8b870fda50da20bc20917762eac2c6863684131a4c1ed8417041201ec357826b0d62141c26f84e5142e33ea283c07b0d5e09ac50186d90ef2149c27084df082e05540e384c90c1a139428385af142e162c88f8cf28d63138426f841702aa071c264860d041201ec357826b0066336c3ef85250d0a091a20bc07b0d5e09ac94086b1198e1abc03d826b25021ac41048cdb0a4a)) (q (ReplayFast.packedGroup 6 0x22ec6124c7d8b8231e69e3850a90e315044384c7593d6235c22089e898e3236c5088441141d31b65248a4b0882238a635cabb263e2a72559c43511cd23c65528aad08762aaa473c8e7156623c421d88f498cf23cc558843f1579318e74c8c5f1f1d318611191509413283c504843b1421315e5588abb08762af2283c50704c520be4cb8a09142220bc5074c558ad62712629c00507f9313e7068ecf286e3ada625c4330862490c0f9820127b9311635b8d08922711044894c3f870217443164c218082308261ec63f23b130ee3388634915b0e044564c359faa37fc0da8e5e92c70ce4199896298630584a02449782c216ba049c093092e0a32616c4bf03bd228645089f486af0d5c95e82ec985325f46148a328b8b17442e24c2986722c22613c7c7117530961ec946c984300e401e8db08bf317e443448578432215a567ce5d1bfa06d47e94a21a11a4c3a43fc41d10fe108250cc367144124e649c8367128505fe50c817f159e0cdc4b84c1d943e28ac1b38a4c92773c5418ac315127527b659c891108822cea4f2c9910f9e20b24e4c9c913da0d9c4e8493193d2279423d89309833493460c87e988821fa260cc905263e247a5edc1f503ad29069b486e491c33fa462f8ec88deb238452088e10dea2f6a60ac623086d237e51c88df088228da2c4c03b0b113046439863a981b14442b04c098026448a554ca9915522aac2248950980b07c40eb48bd89ce22f226cc21309b1047e002811e8d6300fc35846598a761962600c5210ea103862ce87b0816f038405b4bc18c062f02401c2152131069e0d388028fab0d0c3ea4bfd887e460a0d1c6010345137610b84dc97df0ce49cc4bed89b648b2309ccbf248908ce1cf823289b313643094a23833a288a046c2370119041e01e810695e3175c57845098a72142230ec0050c3917169dd85c486ef102c412837697d33d448018f29202614dc80642e383420b8a5f3cb39165e10f448847e79fee3f147fd87e71fd92f8e7f0841c826f167409b4bdf958a2a7c1b589bc86570cac9dd84c49187230c11d832684f30f5413c4bd99d324a047c7463ba77618ea5ebc51b08e52f5619a8ade97a3005c2f642e3800a0b8c1b04bcb8262082a5e0c2d906b92b4e7c98f9f1bc63ecc7d3830d1f45286650c893e944b30ac8f59086933b00142fa499b933a266a4facad312f122864508942933b27d41b583651449266e4d2899b13392efe16b835a97772d0c1ae4bb984262ede33491d497672dcc57d836716391bb631c86ed09950b8e14482e306bd1f763ee8a8c975f123c239496d843625b25d5c09b051d114e01384529753139c5aa4621826618825d3c2c124cd06661b4819897474fc41724b9f9e123aac1338d80826f166c09b4b9b8b360bfa5ccc6171b452e567578c5f1f812e460a4814b00552e3e11180c502292e2e93b80c523492e1e69d8b8398be35f25bdcb7b04d609a47394b7b9a7609946a54b779a5a384c1338e0a916f193c45b4b5783b22e5c1338c0e908b07e4422833b05fd2d2e0ec8b4b04d209945c44b4b83b22e4c1338c0a96933ff46b54b4584d609946a74b4385b20b7c1a34b378456045259ac6c9093d2c5e92a89a0960b07e405084c4960302744314ae987021314015820b02620cba3f8c6c90fe11156205845522dd2b4e517833715a5295e3339162944f493c9d08b6e931f2c6458e89711642454c58d49899312262c254898e943b18b43e348b1a34a430c86e88b093f70b2c0a7486388ce218a4f7c24d194d1f8e3f18b3893cf133418447c185964eca340c0310f8114de29b808f084a1a0499349df80a6099c86a49dd80aa014c78249db800a00aa4e9caab263e2a624e1c58f1d9d26ce5138a37146242844fd49a99b4209ac7664987813600aa4b0c4cb0dda134a49ac7d71269252e28584e105fd24b62d282f8922b2ce43da8b0891fb0f6c20d48c390e60caa460c421096a4c0a44bc873065d19769b484530cb9181e303889683a71d9c0e948bf8a46149c4a58ed4917b2dec25784a913dd22ee32b86490bd922e632d820308e922de2a586cc86c7180c1b148b5895e274a458c063079922b6439828c9153018413148a58fd62ce2450c33514351bce0f086f2913b14ec44bc6030919224e25789b4912325c458c847b1639223e48e84a91245221610d88c89107244c21d891e91031b7c9e4487f89224c0a43ac13310e921ee2698c7f083921e658f898d066a2b82439c5d50919128e36f86c9094521c62a2828c90df1384818486d800a140c434486b82f221aa0a2cdeb1faa3f3472381451fa121ae0b98e4890d316fc433c6710c65074e13186c7098a082a0e6c1d3039a082a432c7ff1579218e0b6820a85c70b8c24648618d060ff242fcea9084a3a9a42ed3c70bed216e094802a82230444085820a904b1b7c41248598d92128242ac68310a705841fe4851814200aa426c6df0939212e32885a90b09212601b86b30d3e4de2422c12d02d9090e61e82429087186c30c901a908314949ba483f8a4214947354839891e11c2419c039185520c632d864d0bd91a6662489150d310ba627082e8904b151420148239f523e0430d8faa90433b34765861b1d55122e199824d0915207e36f84a28d5b14bc1cf851d0b1a422c8434145823a06dc01b881f0d5a051240ec08b0735206e212932c9023) (q (ReplayFast.packedGroup 6 0x2d1619c833715091fee5a287fa9683188c14d47678ece42da1b8d0b700360dc257bd03727124912533c5e10bb2299a56dc9c50c7e2eda238d06f206e4e242384acd9aee099c77f4a6787fa142c2e049e5846a097a3fdc7fb1a8127263118430930f50142cb492b93d22c741b28afa92032a4c1b38ac48b13181c1ae430d83062a7204ec5e5013a24040878589052e311c1ef83d900ea317c3748c1f182e30bc1868c1a92030e0c15f4589813a0e0c15f80f505260f7c03a8c5f0b12148c619458980ea317c374858918052306157832e9093490c18447e78fce27246208b2088b32cb42548b26889306dc42443ff91821072083c9910fce261a04ec5e5013a302408383470ba20afc2248677090a051c0f8890107be07cc10683d9248611645fa833100da0ffc64d82b50ac6319c55e802915390ffe2428797066224ac2a08be307fd24ae20e86ca92030a0415582a70aa60cba22cc3d9020e0d1c4f3809d18122fd415f82930532490c1ef83e108921e5c99184590816334222ccaa70f2e12d422c8c6715991126036809d020e0d1c1ec89e7066211222a2c8e70a89234e0218c9b0f79041e083809d18122fd400283d90682120c2e78cb9275a0afc02280430bd2234c14b8bcb05fd234e28493ce8fcf4a244e445f992520d9c48044c19be23fbc4068eb687ff15041ff410787b2027408382bf24860cc403686ca883318b42b04107813a30245fa83d9020e12141298797098212d489282ff068212140a381f303de094c33b82bf07be490c14c800522422f2c15a865126c216141b0858b083215163cd8c4e88332bdc4e4899306ee10fc5748a6686ef234c4914107813a3024083855f06ee157c5a08aee86ef0d042fc410787be041a084c99113261104469410786ee0bbc2a28341013a30245fa83d906620afc451924313e608bc65281070842106464d82910c96042415a85630a82100c0d4940f07c2162c65a8c5f0fce24ac7f48029112124ae48987371931041e22d8331052a0a4c18486090f62162c0838c21196915161ef84a706ee0bbc1a0809d181200141ec833100da17a489082bf08b60a649218adb17960a5c066840d099a24ac65293670a8a279457b4bcb97960aac2704adb800a102c14986e5159a2f0439b8af6959b1e6c7638ecf0b1a313a3cdcc5f0f3524ae14c84a700da08bc26693670b2e0bb415582b10b16218c24c892b1956317c566492b9322079c98f8a67263a502a3f7c9050fde2c721bbc2ff195e0d041f0837692333fac62f8eca922724ac4898929087e2d7a489c43b0882246239bcbb3122649321bbc09d224a325c89a813907be0dda2d3c15b15b50dde1ec809d057e490c5fa800506621084184841b0bd215342ae82932566067c1bb8c3108ce158c10685a7172a01b45d98c1d105a079c39b836f273e11044824caf813a2d0617f91250ca701140e881cb0ca52cc657d923916d5214e2e78852908b21145a349e7890648ba4c3cb1108762c7a422c47b16821f3e21d8b30849f25743e792f6823f120c922409d810201fc089810d000a047c42283470ba2261c127820b098a027c422834701020014089810d00fe047c2e88987013a093e0fc93f3065d02760868113108a0d1c1ec84330f160274087833100da082c0b5824f13cd211615c88449863146c246484587b201fc089810d023e02040028cb30056026c1058341108a120c65c809f08660a2c61849c393863a32618c5e9091a15ec28d424f87be107208fc10f052e0276149808100fe0014089810d021e027408f82cb0056187436383d9049e0282585c67f261d093e205853d0ac2093c0a992d3186251b204ec29301392c067df8c5f1d552bde57b8c5f1f763ef478185371e792bde7538e851ce614dc7544ae986d62bda04ec3df01392aa66e682331e0d027615c809c8b4f25744e28890813b1e2c002808100fe044c086810f07b20f8428485e90bbe46cc24685a7160202741a3856115d2140c6298635161621722d3ccb9245e4fa42d382ff068d02762af8aa9083646cc2f48509000a15341988b01068e2ba41f7809d10ba133c5dc4b01800a0d046598b010056053c2198cc905fe15ec2cb4b01800a0d046598b0100552aa6002840b099a1b24050820b00561314659834693cf23c45544107995e279c2438cb518be167c7e38e551fe6041c6fb4cb59956313c4c88993122710ec4894caf96aa32ba659c2cb025a0bfa5dcca9d15222afc55d89b9061617cc2578bb8995f513c48a4cab9c163a94a1b8eb496d32dcc8668b68994f19ac3328b72994b257464646cb8d962cbc488843f16752b365668fc6930f0c6c096898704151e6e7f78fe31e8e1e6c7284ca39d96397c8038f4d0f364062650c3ed09192d8e5b484a916c530160fc8c04993f09949404bcb891a0a241764b7d86623c540bf410983f604243254ae98ba22ba2224cab71576219454e844912a51cde5b88921163e1cdc92549cd939a2b9a5b0c2eb278e154a495c92b16fa10f45b0412d825a2f2a64ccfc70c2a3f0a3fcc2ed16fe14443fc4c97808607240e7865299274dac288884e991f0ce44a9495192a20ce454c4c8990e210022a2c8910f6a257448f8545169d1b2e4888b3b16122cbc2a2c66d0d9515062a08545082d321e2ff84cc990b12d49504c83953a32064a98339141531fe00b84cc984b) (ReplayFast.packedGroup 6 0x2dd45a9889f124502a605485eb0f2d13ee0f784fa8d971b2c488807312f920ae6dd80fd1d551efe28d911c8aa736946b28d871ab60b346cc452b8b9e114431685f717ad069e66f82be81530a4c14a8a110bd602a40d3852b141e1efc0ef81390252154c55d893106620d1c4c4906f105524c683a93648aa70a540ef81c502520a4c2a94881957e12a455c452b85261efc1d48295205a069c0548a1119b60d1c2e8832f0a562aec54e8a0b12a62a4455f84a906ce2ae455383a711e601cc5c3452b8a5630ea3dfc1a701521e1e55d89b9095e2a9c2af8abe8d770ad415f45538ce230ec8f786510aa513065a78a7907d6337a1b7ccf12855069e05485eb1422336c0028293052a0cc41b782c105de013c0ef84c116aa15741a086830fbe17f435d81a70f0e24c42578b688f0f2e543f392b3144e24ea0d3c1df16aa0014a358baf034e26244b489f68d77077c58e8b71131634444f48adf1d723374693871904ce1e1a2fecb171491130617781df0bf90dbe05485eb14220a4c2a6833105fe04e451688810292052c1d4834106de13045b4889112ba291427584e919e2457a275c66913162d9456f8afb1d72136c2e587190e2a1c14862928524b6427c2b1824b0f7a29e2260c295205240b405485eb1422336c002854d0b9e1aec27484eb09821efc4e28a4d236230bc52349c5800a30bc5c78989170e01cc44747bf94662d5c2f48418898313a414a9029000a20b460e87bf0dca30bc5c7858b111e13040398c5f1a7d1efe59e8b0906ce2bd235dc0050a9a0cc458e8b7114922ecc5ab85090bd22f5c2b1902286df336c19889c506de079c5ca882d19f620ac0cf947f057e1efc8cb873686df29241b786bb0572097a4e2c12b052a40b466d82930662173c23a90370d76079c5ca882d19f633fc2f48b8b08311aee5248bb30d7520ae4c78b6322be45cc415488185fe04e4149854d06622d542ae834118d622044988b69095e2712440c005066227142748b1719921f9c681868311021232681c989127622f467891709993168ca3e835a938b27cc58e8b711492262c56f942b02b61c6435b89c51a1215ac681891e98d700145ca85890fcd02a62f58a11066202a4102834695ff3f6c57ccd871d623c341338a44840b2a746358abb12a61ed423d8c5722622ada054c5eb1422336c14982950662342c10281ad03be0bbc1d48a2d105a2ecc054847b06822bfc4488b6906ce2be257fcd0b205a491481b861d19fe2462102ccdb0bd6342c5088293052a0cc410282ef009e28b43f385a31a22343c57f8d0d11212bfe002946b0b9e2ebc1008cc9113a2bfa688cb1d13d20dac5b94d0f9c0a4c7c73381b513a108164f9829306620bfc51681390fce081495985a306ba0d6c32781f908e6263c98f8d0d96d20dac4984d0b9d62317c7e14a2d800a25962818c3a840b2c745b889e9285619b438e82050d8a2bec959913916d62dcc1b587389203240454f40a99b4e38147a88ff51da24c7c7b980890a4e0d2c054927912c928665298a191459341e6a180fd1b852b0e62f8f1704ce363a2d1d2b3026a0d741ad85a3158517f62af87e30bfa30ea67bc19f093d1efe67b8b3885af0b5c3df4d03857229e267fc2bf18661cda67dcdf3003e4f32513ca2725a133de59d8b09058624421b7cb1d16e6247c4c5866900e60dba679ca49003e28aa45ac8b5164128461a28a1098e33af46c982671e35283e507813494230adc15e854d06861bbe5448abb14b6282c4328abd11e6093433586ee941f4acc84249f783be33140398d272679236e6388a11141e236c4fb856b1a1933c68be858299db2a744dc8abf1572084c0c191d699d704d49b3908499b7027466d84ff090a336a674d3c71295339e1a2809c99cb14242b04ce3807636fa670d243206e30ca66fcc33206e33ba3efc7df16fd33767588e0b036e36ea5cdc1351736117266dc09d057a0d14991837d000a1794284848d0b160a5462782bd10c9335e53e8b6912462dcc1c38b74989f313c62f84c0999f1b7c2524ccb921a12bc46a4c2f89da4d8c24646618a0618ca04cc0990cc1133e2678c2e958f04a42a949598b3a144a49dc9d1163612b4590492d83e224ea30fca2f003e294a305c6690c3d0cce1998339066e2b1a199c965066625621acc3590c15239610f8ec491bb24b465745f98bf22422467c8e5119e23a40cc88dc998f317c69c4b0584022c12662c88f123d233610888cc99873a547418e991ce214dc74b4cc1850e0d7416b8361005607e40fd806a986f0bb45bf8c36997f032405c863a997b144c4a64cb79e6a3dfc7798f810a6e3df265ac9d916120d9457a4bd7891a1b345eb4cb385121232657c2f9250e0c02655c14908ad27d6034863a929b2534946496b8dbe133249acf9325023a723ebc7d7126a25e41b2896a92c735c40ba8e34914327d44b188a08c17151c3054ca5847a2edc64cc7c714cd0f2e1e5806a992f15ec1464c67a37e200a620ce9d18be3e4a61ecf3921d637823fdc7fb287d21ce439832c986715e407882b4985f47942464c21801e5152423d4511a8d11f6423847c98373c541764be397c6350a60bd3c304bd300e5f18d4304ca35425f1c26b04d239f25e5c48d176f150c2a383e695ef279c57b4b4583f60ad22dbcae707c516c661e94188a0b16dc28285b0929b2d144a783331299)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37bc07e8d868127024c02382930ac202840548093181a0d040934145a19e451415a4127a0a2004c026940c821310443cb41078cda0e447f8871903d63112050d2b323ca13440f784f88127011c24280a90abe414400880470ab60cc425b8401057e10d436540478bd602840548411020e228c023809304620a4c3c382bf05322acc6514107815202841db80470e6202a400280a10aba1a0c1db8411008e024c1188293052a15341988107205a40a415f8383086a054c370849505961a4c10685e9091a239c1b74107808e0542050caa7008f17ac1a0829301420bfc3ef80a9012608c40d382bf07060a6414a80050a9a0cc402384110aba228c0938109020e2f0424641078662041c2f4848d07a2252c65c85631122408c4ae4109922630640a281091a224acc2c0888e828b39246f681b718e9049e65187c9028a27dc4f589e10ad22052023c0a904620a4c14a8561181a2f9c828853b0026068c3d881df008d028605483db015200148ad855d0d060bbc02693090526024c1188341034e0afc67382950a9a049c0a4902907520284520879b19ee212c00283310bd2123411786f512260b34448895d049e13aa166c737099108be166836f04ee2242093c0050d060bbc15f83830682069c673833113e608bc0a793e911da049c165835b093e0ab415885e9091a0dbc48981090c522bfa1b7c2cd11220dbc4ae45af9f963f3c7a185371e1913266c28fdb1bda0fe607e8cc48143066c05042cd825640147a58fd31eda146c166900e808f414422e87e3008e397c80c90132022367c3d38eca8347134c26487df180d024e15f800512ca17ac45e80a9000a156c34183830b5e15e415785630ce20a642af82930662068c1fc8092917b02a42ad80050d060e0c2d7857926120a64149833105fe4ebc2f5855f0ab6001434185af0ac619c41e88cb901272f9c984854d2096004404988bd191524c68ad80a88c5324ec314893093131e1c4738fd48fe307ec3f884328fbb10d457387dc9183188c82a47c991821f223cdd2db033e1e6a45ec95d117a22422d4c1290b5123e6075843685cb0dfc17246c98d92333a476d3d127d22eba342c685048923460f9906290930f5442444fd83e613f20ccc8f511f223440cc88ec924f310c625491d8c0e0d7a460c1b9037636ca45ec277225d22c64de88d1088226fa358cf171e5a3bb470b912b0d611efe22d87bf05fd227e1708c2090a302e4064802a9053092c0ec8caa8fbb10cc07790b68f37207c96d477783f607cc0eb46af969a247458d889f16d919662958153098a04a4197430b86161f744d84629895e12b45bc8b2516b6227c4934581888222f2075c0eb0eed15b678182671af9132e6d182671e4d12fe7f592811d95125e51b89a3147102a62f280a8892b0d1c46082be84c30af41a34205842e20a2054c205092e02a40d1c2b7068d02a610284970bd602a427f8346815317ac10284970152336c0028293052a0f8c2f485df258a142424681a304c2339424a898909c216949199247171e2a5c5d14495815217ac66d83e3052a4b140028509091a068c24b82050bd2177c1308ce5097a153424a8651271e217421785a928ee2a5c2c04495800a4b142f483e30dde088c4b48bd71161098614a92c5000a2184130938f28ee2a5c25f41a38bbe081424b80a919b6001414982950996134c2668bf325661b7c0d1841705ca21742d483c9092a46642b6802a899702a42ef85e9092e336c14a84cb0adb054402744bf8c5a00141498629097e16bc13091ef14fe10bc5d185810b51132e316800505260a542af85af04c2132c217842d0c460f240d186c910a10b860e881cb041509862bd85ae840b0e0424b80a9094e336c00282930a9a0cc417082b7057217ac1f185090bd215b4867826118660ad42b1820520c64384106865919ca0c3425a893116062a7232cc55f154d098686782af228a098482a840b0cb115b61c0800520de1abc1578c3085c30e0424b8cdb000a0a4c14a85eb0686174415f856d07c646944b485090bd2123457388b1065e2d0c27082e103e6088c5b08151079210b402788508d5f2e142d8ca0f20dd15b657885a320dd14ae00886ae892f0d1424b44c39ac23b9c1338e8a892f02a424b840b0abe17ac2538cdb000a0a4c14a854d06620f8c3728bc1068217a481b852b057e0a641c184350ada130c25e879b19fe244c92687ef04ee16c23cdc1ad094e0014580879b176604e44e287b5131d15b625387e7160224c456d84b5028e08340f982b50ac62c0c58f856d16352c0ea0c91d716d92b6e4f9924d15b61fba295c005081615742af854d16c625a486191a50f1613343f38ccf13e62e54618852b0ac62244a0c895c892f2c0c15f838319ca2c0c24b85eb0152129c198925f13da2452581c49719b6001414a8b16892f17ac0548cdb05260a5419883e30682177c2f490371606125c15f8c330d971b2c519481593d6274410e912e8f370bfc3cd81351c1a3adc40a8ec693ef2414491836b11ad27160e5814b138a123c4fb4b638d822e3a58bc2230d820452247c0a1091d2c0e20c84d30706497415f4a2784ce355a508c5251605125e861849687170d9c1c549f783a2072c4e2820a84c340dc13088ac938b1b0432182be8c6b00142818634931348c481885a5248d24ee4f589d111ae227c4f049319642) (ReplayFast.packedGroup 6 0x43c2119243086e0fbc8d9865f0aea0f84040807f110622141d780270596276a1d7c0050f8d009e31289db0cae18ec32f80f5004e04cc9d68881111e1d2435c83af006e00fc6ef46b99dee1ae477d47499c4a382471b8e311c5e1c9699f91670e550ebe1d78f8b1f221ae62318ab6875f0ebc39187250cfe1d343a4930f1f363d5c7ce8e9508861ae423d9298911f378c7c98e391dfa3e7c01b8a21075d22161f08c2491070af404e45bd8b7a46aa440c2bd129908861108bad16190886110896c8fa319c43e8855917a11a162928684903b2f246058ca9188e207464e485b8d0e0afa425c03324e51ad635a87de902b131c0ef4801902a255410c8a9e83bb088c0ee81490296200220ac415082618e2424c0c5004b088c012484780ce05b240ac21b0442253a1acc4e106b20a32400c99d05c11f5e15c87d68c13182462147e39f5637841cd8e988faf2eac14b47c981164ee23d8c08907351e6e2b881148f27420c3a84745917e3aea1b7c00506dd1bce2bd8c528ddf0d2498a44778d9a11da364c7b71b351ac6557889315551a4e29290968c533d447ed8f73203e3b4480e85310b29186600285b78f3216be90d848c85d3082c096809a84ef09dc174458184ee160410b89088b53083c46645a5a36616da2d1d09d063a4f5a2c0c27705d225d22b3c907121212a44864545a45e1bca29fca9d0f6a2aea27dc4a91635133e10c821d11950ba610f888485cb0b941744497801e006c2d8448f918a24ba200c48f24890fe62d78fd4877f08748c480fe86670d6c541880084d31e9c18a42438d921332117c3cd07c5011e3eb807306ed00b60168047056e0d141a18a150a9a1bba023c0470bca00b20ccc175127d049e2009372808f011c01640a18ab62182016c1990aba157c0508295052615340028683091a1f1c2c58bc106020be49d782d50b4a0d3c09382b7270e19e4858825f0b02512c89285ed03de00b423c84830a8a12841178ef904862d2462f90a707f1090e5bd84970486186466b424395862f8a117c8cf0bfa1e6c25f4127800a06642ae868301421f1c1a7848d05f20b549d782931782157c14a854d057e08bc1ed83d10822101c2c0924308de159c0d682430ce6049c134889112ba09dc2c187930e3e50ac4508367066509a60bf869284871bd45228242845f0afc00281990aba1a0c05087c7069e123417c82d5052633840bf867318c50666050800503320df433c822f033219e485881f103de08b40509387056e0df4149854d000a0c0417c9125184204a485b8f1504d2156c43086350ac650ec2538479077e27b477c449798e2317c42343bf91be125a134d405099e261a0ccc0a1000a0afc1c181990bc208be2ec8a1c83330afc1c180a10a9a00140cc855b0ce2218431a856328760abc2bc84a708f212141f08be71df2125a0ccc0a106020be4094915b057e0e0c1498005256a50142b0853b0b32066421a8be71852318a0ccc5610cee30fc4c392b323ca18a426884fa814308bc11682b706fa2a9c2ae855f000a19e43418687216207bc0f980a10bda32c41df8545033208c4a3c4199845a1e1c29f40a1845e1a1c0028aa70aba19e40a890b103e607bc11682b706fa157c14a82930a9a11e41f083d50bc60f6c246878711b616a42d18a0f0a36066466c885d04be10cc77c840b116202843588ac31a3609a440545a9800a14fc2a2c40b08ab333c266422f800a2a9c15f83830abe08bc2e08a670b3a0abc2bc8513129a2baa117c005154e1574341822f069f1214936422f800a2a9c2ae834f091a162c34182bf0abe0a541498455045e077c3c3830d10ca2a748c28aba845f162c22a914d045e013437085a902a508be20d822f07d61abc29fc865123111562058411086a08bc4738c4e845f22ec99183e3028a08bc29f434f954e0afc2ae855f052a0a4c002847907aa0f6c2469243069e11540ef830d1311115647e83d52486001424683db02a214ac816862908aa21240cf8745118614fe473894d18c50d3e2c582bf0532102c2a284a70a9a00140a88629069e14fa3d3cb051e291e6e3cd92811a0d1e6e6c780fd1be914fe47a8955042e2b1454f8a9312023c421a7cabf15220d3c54e43578a2214fa0e3c1fd038d026e04d83568b8b0d042e240ef81de483239dc0c318c11cde11f885a83a708ec0e9473184262fba365c657116d180e3018bba838f07bc0e3437986f22fb2309c4830c25115601084548acf463c46e849c8acb15942b3850e8d5f220455d42db939210cc16d80ea8d2719cc7d34243a00a3b241218dfc8ce749343f488828487022c1214629913a491a2eac0cd276516c61e488f88b030edca25448f83f208042474537836e06ec0dc8dac85af0b6416b43f99a8e3b4c1fc8dc4848700e412144fd9f7e4a0475544f980221cea275c7c9186906de7168f87036e3772264c17702f234c224fcef51e6e3e3429b8f8a892b17549e144578496076422b44018076487a1d4ce9118be3dea1b7c89d06c10b3654d8d23154108be2d8907c834f01cc8ab4093a71e11ba023c0470126068e24282528127011c054809308220f6c3cb40938346158404980470cee30fc1a341a3808e19cc2ad8093000a0cc428182bf068e22b42bc86ca8127011c2428092824f3f547e68fd109121aba084c4310866192427e40938152011c08480928143)) (q (ReplayFast.packedGroup 6 0x179498a828f197a20745db430990ce17fc2fd903302290b261cb82b7270e17942958867177a17ec14742bba5520a5c00282c8851700140cd81fd004616fc99141fda2ea20540ef8c2d0eee07f4253828b0576008c1ec802d052e31941d085e506110e869fd843906a32ab45558aa5268a23ba15dc1df102a0d442ad8beb05750d4633881fd000a0a5c1a8937f0e761f5c5db866086a30d4414b81fd06110d4633880050bca1982184c005072e0b2615f828505562182145c28b0b7e0c04054886c83fb07f45ed42bb8ce2001415d428b849e0f7c1648397000a45d41ed83d105160a5c9638309057e0a1415382ab0506490c1a8881503be2f9c77c83a10602282a1d0c62b0a1612321a8c24f000a456c02684c7277e107c3e5930323e240e2184c61d004a131c8ad42c9800a19c42f293bf07be093c8ad82bb8a0600940168632851700b42af915b0049093e06680c920a103fe10e80fe844300e46289376822707a407c81c2821b043408941e583f208941be81e503ae043c32541e583f208941be82bd09ad06ce23788b9051a124c31041a986720e42097c3430469044e23f83c7266a234421b410d878e192432b847f11ed02063f0802387b2093c011807f86860272011c07f0102093c2e883e1245e008c0028113028e06a409783df021a043c03680f5036600ac04287e3051630942f68a170cc619e41108b0707221c64371826f049622940f2428b821e01fc011824f022603d40d4812f07c248bc0a383df0bc222940f28ad323660abc28392430ee507967d98efd1bc63e4c7cf8ad30a3e00ec9b987230e5a19fc350930f1892108c0f2424fa242008c002811307c2051c0d4812f07be0434087824f19ce08a413482b9052e09cc82d89b318c60a2c15d87f51ce2093456a42bb98be377c7cb82d31f190a2e5378a6d087629a2134c7db086d093e08983e1028e008c0368aab140e2a1c15e8a9909160ae452c41e5a0b63cea0d4c1a907c20f7c00286710152156c3418bd08353044c1f0814700460a4c09783df021e0b2495a8081015210044528c40825f008c0878331025e0a4c0d482c9256a020415e82b9236609a20d4c2bd00460f840d485d1062906a619890f9004d061e4bf8339160d04be011812f0ba206a2097c2b923660cc41f0812f004617b433c8315004e044c00283e1106204340d98f1503f20ca416a81e50602137c145848c825f0ae48d98023000a0cc41f08113021a17642f0812f030e04ac127843727c6305432885750b3605b4040807f19721fc442c886300423222127c3e1030e04ac2f0800518f22f2c0f2c10f052d061e08983e1028e008c15e8186825f044c1f081470662008c0978229030f0cc418a8235114904be0c385e1000a0f840958c7917960f8409585d90bc2061c09783e70c4e008c1d08113028e46cc0028331021e0af418a87a7008a2ad2097c3e1025646cc01180050662043c328857b025e02042a187a703530af418a418787c2008c0028331021a10dc3ed82bd004d05b69dd83290b3a1232097c871192d009e4a88a0680470f840028113028e0f7c0878023083a04bc1a88187049e009c266855910c21f4442e82bb0139008e0978351030e093c01381130816008c0a3816d099a066e281886682db31fc2ec85e110e1008e28a8023080504be15e809d03ca0db41a884bb096a129c0c3824f0336009c184840b025e48bc2a68005248a32e40fc84510bee0f9c180894d0a8a0d7c5dc412f8a9a27cc04e8113021a22444ae812f041606a43f394190c7e15a48ec8b5f219a2d62097c113021a07e402d84a5025e21d422d816d05721252184c2bd013a07941b68351097612d40c3824f0336009c1ef810f083a21ec1f88cb91122291415c857b07ce0c041868c8f18ae3e020f2c24f022604341a883df021e009c0cd84b506da079420e849908ce0fc41f9800506124f5c096808100550c2608782b923d1079600283df021e03d405482b9236621740f283e706110db6300860506af001424641e59fd23e9c6fe8f211d922b3c293826503c90d460c3824f0336009c1ef810f08361084a37853d057a02741a880050572217464c8301061a1e1c62b8fd486a30f7c087855f08410c261808c5685e73e5462f8e9e830f0af4129819b004e043c04e818705e60ae48d942f383be30142538f15129a315c29f4187813a066c1278027021e044c8a882b9030e46cc60283010bc20bdc6748c1a849f066c089810f06fa07f404e82f303ae093a179c37d013a0f7c03a8381075d093e1bf865b06fa43e43f3838106fa05fc64a419b804e0f7c087830903360df432d837f00ea02741f088b9049e43e43f38c5f181d093e326925d025601d41c0837d01ea06b44488a4506da02b434f86db0df6302c60f824f12bd0b2e1658c5f1d3a3a546dc8e711d36203c1a842cb9f263d5477a8f8b0e6a3e420cdc2bd07c20c240cd8005021e0ae48d9809d07be011478a8513098a0b54179848d117645341fa83570aba152a0cdc4e5022604341658863000a01140cd807f0055066e022819b029d1396002810f013a0c24022802707be043427282970aba1f2c366801910220b9c23744e5852621fc20e809f10710c2601383df0226043408780050a560c241be8381251601d41d7c94d18be302a184c2cb09ca137c0cf81cb0611009e1ef8113021a) (ReplayFast.packedGroup 6 0x15c05584c71a6a0f4472c80551cc6003470d8e11011a20fc2058db480af02ac2638d3507a2396402a83db1cd238fc0bc8e1100ae20fc425405780ae0f4472c80ab098e34d470880551cc608de07e9094824700cc12387bb0da610fc58540fb97fe419c21c40ab898e34d40558e3f04d63842055c4c71a6a003470d82671c21015e14a8db4801b03ec12f831900ae00347358293015608dc71140fb97f20abc1538e2301560d2412c823700ad02ae0558e6b005a1e2c091823b0662097c9ad831906860a4c2c48a95151a200462a8a548157048c006c0ab0a9a384441f84c71a6a42dc0288ae71cb2097c1a182bf01ea425c2a684c71a6a00347318db504ae03ec7118c431cb502ae2a68e11107e131c69a825f063242dc0288ae71cb208ec13d8651060a0afc07a9097001a02aa13dcbf90476181c20b4123854e388c14c827b1b6a0a9c71184c71a6a0ae401681231cd509ee2638d351c2200cc14a8e6b107e14c483d90e904f5096618c8bc5003617a42cb4257898e34d407e87b11c2108de1a58e4e8247442c73140fb89ae00e473180fd1035003641f80330522388c83d86db1cc61a7c369872f04ce386c5fc8273209a36d40068541259e396a046ce6b107e01541ce803306622fec5fb87bb04ce14a40c7824704ae085c12c86d301ae0a44711853101f6023491240fb907e00cc73582470dae420c02a8531073a1b4c046867f212e212c0b8821717f62fdc73180fb0aaa1d442bf857d087e0f0472784650c1e42d2047c17904d6212a006c23b0bd2003412f935b06320d0c14a82bf0186393c33085890615003611d848d0b1617ac2f48e11098e34d40198e2317f20abc20b8c3109c21b7c7328057024600341e98e6b107e14c42ca8e4e801b39947348d35046e396c4e6808f001a396226bcd35098f38441ef8c5f1ca912062409244898b092c0ec92bb00c201940e644b78be212a452b44a58ca24d949b04315869609ea03ac0750caa0dfc326837d255203d4061810f018e0a543198315064f32d45ab431583b20dfc1be899b19762e5c60780530d2501d62f292a9004603d42f1812b03b2028c5a580c3018e456c03a86e90082280c36d8695064e0c545c943278a4e1eea18ac1d906fe0e041be894d14ba16fc4cd8b968577449401182bb005a0a5c0e781c905974aa432542bb85260a44343829705760f7c21080450046020c02f9137205a0afc9218281262a0c9c18a82cb240e2f9c63142cb85760f7c210902d004644dc14b82bf05024c541938315008a020c02f928f07c20b2a15dc02305751266011802c8203028c0804495855615ea249ca271db5122e0ba8b2a887300e4624431d8f1622920c3c187142d0b96323831d05c9100e0f88201016a0452200cc5f16910fee016886c87d316fc33886ec85fb2a644da8365151d06e6016819a815f457436d869f0da61cbc01c852f01160fa48ce80af090e4bfa0a0cc21216d044602a9094810314ec1f340798372050202bc05707f63da202bc0811de20bf46b380531d1e099c01980571ee204447b2840100f21a34347867f0daa4c9c7b593d3204a3de44a28dda880304447b2805705fa359c7b880fd1bb631747bb80811de23a3c1338033052a3de42908291048e3ccc7af86d70a62186c841855680af015c1fdc2fd1ace0fec1e88f6487f7020477890cb1d1d0bf61ef81111ec9015e0888f6508023da471583df1ace015c7ac82fd02e624da02bcf7101023bc402b8e2b1d1e32442f58f750b261a34347867f0daa4c9c98784031ed6108c29085411ef2101c11883fb096e285a201ce8f26ea38aa200c0811de23a3c13383df1acd044662f8e8e8103100c04082b9005a3de40888d670802376c7af8e8f0a421e947b283db07a2490c0cd90771ee23ddc3cb861b1225100e04082b9005a3de40888d671d1e00cc29092b888031004040411181020ae4088802d1ef1044604082b900ba0a9c799829901063a3c02190eb1bb5020608880811bb642dc00d82ff038f20a49d941119d1e02046ed82951ef2148485b806100ca014400791b31ace097c0af85eb06863dd415f8e8f192203d408881c728be38aa040d1b31ace020485b806504be05361a0815e81033a3c0a68f790a42100c85b808100a23d641358f71081703f484b4403829a3de4200c299054e3ccc9e08f7087871a7c847408181020afc1a1825e8103028c11d806d057242dc2f58f750102022c0448f6b1e66310c055d1a51239020600d8051001e03d40518e8f006602ac34d868f010201dc111817520e238aa0a6c0a300da00b48d28c911d1e0f0c1358f59005a10042f58f75063e00cc14982b91e6642dc624800f00a2006c271869b029a1a3c5998e2a87871004747803325023d941e88f6900aa100c03c85010d1a1a4433f869d078620cc05584231ed602142038cd08807425c747440181fa3dc21fad07100b2003c0e381cf08cd0fce4cb836b14090ebe2e88cbf205a3c521d0c473000a1c346024397a1b6049a081c103204e16020fec1fd052a07f4061819b255200142f285b9072e161442d4397800a17641fe430985221aea164c64720e5066e002819a85774aa4329428b804604520fec1fd005a008c963800503fa156c341822300460ae486e86f283fb07f4002829705160b2415d80f504460ae418485bf0b7241242958c4d1966))) (q (q (ReplayFast.packedGroup 6 0xb82270c07119c9073603881cc883301c420c44c980e2299a24dc071194904b6038812c88eb01c4429446780e21502217c07116c110b60388870882f01c462943fd80e2252a0e9c07103a50fce038863687cf01c431643dd80e2126a1c1c0710b410e06038859886ff01c42cb409180e202421bec0710a150d660388508868701c49a9433b80e21382099c07102650cae0388416863701c41fe42e980e20f9a146c0710519082e038820a80c701c40e48b91039e018a159c071056618da172c071047a2f2a0f0d33d249e4cc45b741c582720bfa075c071278e146a04cc07101320a3a04dc4c927b5024e30b895680ff01c409482ef0bd217ac11e832b00fe026c2a184950126013424680eb038a07c42d041c580e2150c0f081c505d1078603882ef03de0e4c15f8b43274613e4147409380e2026c17784950bd20cac04981ef03e20e4c15f93a302a1024e177809b092a17a4195807f0bd6024c21683e2813701c42f482ef082e2b1c2ff809a838b0c6c18c939127b9026e03882ef02520b940e28ac70b460d62049c07105de17a4195807f052204a417285eb047a150c24a90dd057e0d0c0f0809b01de03ac049833a865701c414082ab158d01fe0388023013a44d403f83930136119a075c42f01d601341f143278b560bfa167d3ed0ebe2d1a103c01305ba0caa101c07118f9076665088c0810301c4317808082470c9c72082071c8e0764722812304060f7c1ed83d11a5a392472184250fba0b3c2098e4b09d21e5c48b8a3f00e62612167c3271c8207640918e471c8a0f7c69687dd07a2390c21282031462243c039897a83b30c9c7209025040d048e1938e41040e391c0ec8e4d1c16148470983df1a5a2ddc1e88e430522387c29881230aa9081e1938e411b5e081c1ef8d2c840f382c0ec8e4d22ba01b40ec8e4d1c1600e41938e410a421b4c36d86f90d3e391c07e91fd211e41340aa8e45000e387c1ed909716ee081c153912d04be310c2c5830306320d241678e26864f317c7054207840638b4135886b118d080e0ec8e4d01ea080c720851f1c16010415c80231a5a081c72193e104d62ddc716825f0bca0c6400683d71c4d081e0118d2d0572382c0ec8e4d0406390407a8ae713be384a101c3d1004634b4721805503b2382c0fa82b91b5e393429080f50f76425c709826b04be38b418c85e51c4e0f7400641f58182031c82841d99c8e076414a8dae83b3076472082931c3e382c04485270d7a126469641d980e200141ef8c391c1634b41e883db1b5e34a47218e4903b2015400692751c5a1424639848c83b3391c1ef8d2d01fa028c1e88e4307b6382c0168293234a009470f81d9080e391407dc42501f50766038800503b2392c1f9808197d6501404041d9894e51bc13d87e5256a207a09fc9af150a0dac545412b809a01242104075804625a2038c13f0cbe081c0fa858100ea01c460f8be107062e241e883db086e04ac0ba86eb255101c62c8813f07be2e942c48bb507a22e742c0820307b604ac32d8475040e197c21b81f503b2092c1c0837d064e104c2048bb1174213a42128a4500e20c22193c13f07be16445d28581040e197c1e8843703ea0dfc1be8be7142e030c193459183b2099c09f820307b604ac32d83d108ea07d452245898b0230e409f448f8a42063a0fac64d03ea28021e9c3d31292123a291c4050a4504fe09f8581a58e0e0e1c1837d00460afa09fc0a300ea04fa2bfcb8d0ecd15f602e855b804644d228bc0eb086500c60ba80310a2d15666c384051afd155e297808b0efe47ac62d454b89ae1f9a2a2c9e306ce271a29fc15d0b4d086e10b821b11b1103e30b851d0ff9020e0118082876314742da914b07610e9607e802f0d2e1a8403b8007211d09be82786f904dd0c4e1a5846c84df163c2074103820638340188d3e83534e5c378407194e6261456c833702b62d7444a88990ad6093415e8b130cda06a438c87150dc61c14862826f04da0c4c18b82a100e214842c885c90a620e9229bc3411e2914a606180248a474144008801319251466290907a8007000c83d45178236163c8a34515823a1d3c3db45138c2e1412271d29b28e5137e28884e2838b071443744958a8612521fac07507e906a610c81a8803b007426f45078046260213dc55f04f50b9632b82e480c3018456841a183422efa13bc58109ce09da10ac2150b5104c60118b8e813704c404d40b7804602da280c00519810dc629186fe85af0dc412f423f847e0b5a16dc23f05b51396a3388ec87330e6432c44e38a32197226fc00f0b61135e002891c898f0014330446589062bda21cc0050b11102e25e87f6802f005c3184235868208d21f9c62f1c950f4e1078211042623221e0cb7b12650c161f98a12836f14dc0db8de5036a38ea13dc55b005a008c15e81fd004e02a41ed945720a230e400a82b9234a430c14991150bca32d442a834715e21234452858b1fba3abc4068dec804f00b415e827b004e001401682bd0ab619c43c586830a2e18d42f684a708f2274a13dc005005a0a54011855b258e215212cc02d0841095e08286ab0f5108de253841f0fc9040e019803d1a6102ae1a282be80af087c8e78102801b38442638d3500ae3954940826704d6386c0068e3e811b121c9dc4057898e34d41e88e631cb201540558057052a384411b8db480af) (ReplayFast.packedGroup 6 0x4bac4c1416b886208ec032831f04c60c94190834f05f60194131816b216e0a640ac8427034f2adc55d886512a62af450588f30cd611ec0d344318476019418f944704c60b2c19082f68477019485b8c4d024a08040f8823b057200b414b88510a350fbe40690a71d250b2e11d84c884eb300c566880a821f043c16541fb893a4d9413a403d807a32b20fac78b005901e60fa807883433bfc7db8e9f286235da05dcd871d6209ac7c34079a0ee02ec8d48078817730e45309025000a0f6c1e8804b245e02ec0d080950d9611bc9e887df05fd0686002804b05220fba05dc0bb0f9620e428884ed026a44a417f407994c2033483b9025000a012c21882910096512c5308415187241dc81283df07b6078403c82ff25b617546108553034207ec80f90210a3a18a20fdca45068a0d040238263242101e6025907703f60f7c1ed942508b619cc765810300f2404c6cf8e5f2022149424544438bbe4eb2218c4a3109a308422d82fe87df1b2c9d642dba0ee46a20fdc3d105b607ec1e8924301550b6e02582f9204a0b6a12bd243124d07ee1e8902527c506de3408ec682ab3f5c09bc6151fa901e661c901b001a3f6417f83011d9e148401e907b0db61acc1ef8da307a20f6c800901500aa05d403c848f2126406479380f5082613145e240ef843e095a03bc285057d009e2908220800f38d40038dad0b5238bc01390251c65009e2d48e2f000e36b402583e5004e38ec53083df07b634ac71c83d109d238c42128077235228fc4c280c700e6245a03bc0ef07de10c421980050056188c0fd8201026e22ea013c5a91c5e001c83b8dac800f001c69585a907be38ba003c0271c7a38242d88e330b5238bc07e802f01460a5c8ae86d30db61d3434a869f0e96423c0568155000e06dc29184051c6e416c63283db0846121c71c8077088611ec22545b1804e38f407e802f0b5238bc996842507a238c2013c2931c3a16a47178e0901fa0f4471880fb1c66101c01382308b53317c70445a7a75e230a18bc24d0f66190418b443b8bb210b421d403b807600d40208d1c878703f42909377212e1b6c00383c28b47405c30b9018835f01cc10787190e3a1adc35481ed035e34222d0c0e728da30542ce88ba8b3300b414b444f80b2016c28540038a4a1634a3984890f2a1e7c3a686dd0006113a2cbc01913e9164e16c82fe8b0b096c2e243158a620c522c0c0331a5d141e064804e815f3f5c7558deb015e3f3216ec02105ba0a3a191c32304c60dfe00d837e8a070a64163858487ef0fdc94241ed87ee07b226dc3f70d15111e1fb86ce88770df42464307a0ce0c1a146c525253906a60d487b28483057c4a6417b805a0a2414b41138c2a201a06eca9d15220d9c55f40d5843a2f1a053c947014e035406e8a5b084e0fea06ec679014e0cc49a48a7d0662251c4d689fd066e296c52f864514c608b453c8aed05821f5206aca65067227f2053c0d514f2165c0538a6501ba0d1452d40dd884e23ac4a3821701aa29e414680dd09e61dbc3538113135a27f453d8073240235c484d80d115920f643ae8a7081bb044c4d68a6b01aa29e40538a65094e12bc2558a7d01ba29da089c0d514f229ac0538a650226089433c81810816141a089c42711d6251c10b80d514f20a34279876f0d4e1db435b80a714ca184452f89fd02b601cc12080a31a2e29d40bd909b0272044a146c66b14f509064a3842711d627f403980d514f2410453d411394e2301426a40d5814e285453240a7851a109c4758947042e10ec1c4871d0e26121428189ad014e1e5c1208a6b096a111467e8a77282229f2053c28d084e23ac4a3821708760e2438b877b0e3a1b1438a837514ea044c05384a72351029e4a3815d0a0626b424287130d8a20dc41d842711d6136c05280a714d633f453e87970cd212d453b8739282217c418884d90276111c83680d50b65140e9f28a6a89b7121421388eb215e094c4d64113928e29d40ae84db090a109c475821704a61e5c4d684a702261a2c0c68a77096a29aa146ca79051a160453a428d928e109c4758a79042e10ec16385cf0b2e46142c98a7109aa0f1c1008a7b0b3229f433885030fb20a322ccc4a914d6506c53b45938cde109c475894701b2164a2cbc42711d6110453d4581884e251c475815d08f6492c4fe443b94b6160453c8485070a10ec33b82c720c616560f785b68b0329ec33685810e361e1438e8771084e23ac4a38217088243c4253802d15de29f41b392610c36298c53b8a6b2706464453845939fe227f22c0c9471d7229ea283ca7d095229da21dca6514c62c8c1b3917514f9109e15c8a5b0572109c3c58a78884f160415c8593128e0ce453d8eb90e361e1438e8747004629ac06389690b2a11e423d8a75248a141c1dd8a710ad210ec2138f490f6a0f942a684a7083d165615c85810b26251c19c8a7b1d721c743b882190b2a29f45358023018e46949d08ec5135a129ca3f4595857216042c9894706720b1c2df847514ea11ec98f84a71459164e15c89fc8b2315a451d412d84462e443b082ff025a00aa2c4cbd51315160615e82b914c90f762e7857921460f1c677816507ba32e22aac18b06a515064798abd153a27e4558407180e22152293c07113f5077603881dc8a3701c43e040a180e20282285c071113d14260388ce889f301c43df42e180e2)) (q (ReplayFast.packedGroup 6 0x204002803b06b201c401d83590102001427080a90822101c15c83d101424f8c2f4850909190206002803b004615341ac808109c2031c15e80a9234a2a0420381f524ee207c0f08cec810300ec0fe85df03ea105c2b18081157a153415e89f30111020601d8359000a12340fe8293057a157c30182fc807700ec13d8023057a0204149854d0ac6194429c9405018e0ae48d2857b06c243749a5830b041a2af4044d419153900ee0028081099209ec05d8bf305360ae40408023000a05042ae80c7082200ec105884903ea25ac1c0403b8102008c01d8969057a00140fa85a5091a02242c58c6314122d245c08c5f07de3a8a0a0c081154d02ee15c80050176144429d855d0a7a0a6c0a9802304ea020413d854d03ea0504166d0b717ca169213ac0c30c39050635888f11df220ba05dc27b0ac207d40118b8b04f60af4040854d02820f443c3946d105e02ec4008183059a2f7a0a0c2bd061a1e1c685408184f60a5400281410aba1f1c011808104ea07d430e82b9234a001415e829306020be461090b702421ad48a684a106de1f9c0bf81e11f0d050601180810c3a0ae48d289690ac2501460686190a760ba41808caf02823c52040c0810bc60bca040c005068602042ae87c6868707d40028bf300460a4c18082f926120ae42d28121052a25a48d281dd06de32bc5bf8c0d199e106a179c2f9000a2fcc1ea93e30bba179c20c86e505724f1c19d42758bc6008c8d2896903ba0ae415e830105f204a4179825f16fa09d2179cc21216e14da13ac3db05e6008c8d2896903ba0ae415e83d50526097c13a92b5068608ac1d492b303c10ea61ed87e707510d0e17c8293068602dc8b792b311ba1fe2105c151004646944b482230416039413d83db07aa0a4c15e947f0afe2fcc04482759986100413a439582ea2c3a1c5c12924790e0e2f9838a83b709ec31940f39d9a317c7f640eb81e603aa0cfc225033e221c03181da839f0e5404e41c9a3561d6c8d141a787d61c420aac1550ad210fc2c341558b1a147435690870ade1df4223874d0b8e11320a9c5f707010496608840310e5043e0398a4882172d0c26b409182aa3f62031c1cf0092018c9c38383021617ac948815318de4cec3ea8a5106621afc29f81a680c717ac0028063093e073c0e4810f0bd601240488201024a0e0c1a08079108e0f8a048c5df0092073c0e4820b092e073c0e4820b000a01240a486430bea0afa031c70d000a073c0249245012251ac0319290893f073c02482f50bb60e0c24bc34700c20e62240c07907c50f2e0548296804f406c8058ecf004e380a083c339020d0dc69f281508647191c191416982d20f2a190c5d309bd02560088094854b003c2cb404180821602103c021040d007600d801c851700fc1b841078432041a0eec1dd26fd09d66618bd92502127a0b2c02301ce18f40b28169064104b611180e701860a2a05fc0c91052073c1c140b38446008c07390dd092e02fc05986c7025908c60268526802b08c455383df07a20f6c436848120a2456c530800f002a09d4275897c84eb0a9415c8529216e27642698b5504ea28ca152cbe711be09a43ed8061054a22943fd413389e604cc4bf448184622a9c43683db07a246a433b8147034600140f781f10902456c82884d100261b7c2d0865711764b0c2b88c268b430ba41804571885a333a275c3df07b6026a245c1df091508c6016829505260af415c802304f64694a02856104620a6c1b7853b22b641449bf800f13b232d485b81f509a647043f284eb2422285a04ac021012a1ef22a9c5250a42406a0d4c24d0351151e87e90f0845f41bc11745438a86151c195451b85020a5a262c4c5008200e46f844c599c63ada015c5cf090600149d6805f0055128e2c68463089900ee01d8acb1a7a00bc6de441b883620d420e449d82a207f40cb448f80464372245c4eb13b111be24d85ec889f48d41408b44826744fc23d87cf108903ae075845c81e703cc099444b9e164142221d0b7112d017602e8082886f13fc04e43ed87da2722218c257052d0f0e94e8840873b113c04143339bba008c1ef8de91b76166464f93f31b990ace02687c481374f6c04d896282232af43ff88f3040a2a2207dc1f1040240b429340a1805a0a540548931000a008c11883b7234a0af414985eb07a249dca3782b918424f44a1293e906662cd485b844303c22fa43f38af881133c544a64033806635d404483df1f2502261d58c40806701b46208fa71d3a022414a8fb30a420a4479d8f851aea00cc83b8fb10c363004949878281133a746ba83d11f3e01541ce8de3014203f400280fb005a3ecc1e181110ff611940308269011104466ba8e9d00660f0c3fd85d902223cec15982e50b3a305a088c0fd2782442c34c82990692045c9808c1681f735d46f180fd01423a741e88f9f00aa22ec7da86930ff61194030802d086e3ecc044c39b05a602247d18f3b20b60a9c98184050c11028607d80a1126903ee6ba8e9d01ea02841e881111f3d02860118005057203ec050946d0ff6195c2d08c1681f72b9c3fd40a180460ae40028de31f4e03d47cf83e31d3a10c47d9829310ba028479d823101f63e8a218ce9d004635d46f1802f02ce3cec24a849b1f0a3ed4192c617233a143450841678a9a20f2090c53702ce0484190c57112d108ee465898d12e2) (ReplayFast.packedGroup 6 0xb043ea88fa81d7285448f8071070a25c415b80a70ad619e41a290b103e2037c46b80e3124612bc06784d50ce64bb2071c3fb11e5037e06f938711e5037e1c2897100e2037c15b80a701c603ac5268181005903ae016840b148e12a42a340e381ae1a1c30884410cd6085c039820521f61bdc25381fd033e2b8c9308adc81bf4e1c50a8aba80e301c455e40c9856e029a038c0e3163e0d140388b750b7e04ca038c98d01be2dc4038892101d619cc33380e3163e0d1433c80c913d622bc45982b72162029c0f8837b01ae13545b3895d02ba319c095906915fa22345b640eb81c62c7c06f8b71149601c449080c913d608448ee876f056e1a9c05381591319037e5258071131a03fc6828b1e8193263403880df01d605945b8867b019103ae0388921042e05945b8867b149601cc0a982b7014e035c08286a50d6e08b41988227030a46b409c8b67097211fc08685cf01d60e8206fc0df163d059601680711242085c0a980e3163e07f45ba840b16da49843b786a7056e029c525815981ae47fa0a9c07102a6056458f4153856e054c0d18b7082a7029c0fe8b7500e2139c339802d149603342058b6d131a054c23c895d0d0e0d142e784d5078e4ef460281e50dc20f8a0a9c071124207d43b490c50eda1c1403889210c221a1c570833102b60c5a098c2c1038904ae178802d07d62db2071c07102b1037e07f8a4a80e300b415e807116ea073c55e4071963e26345258339163e03d44c6807116da19a410c83910e3a1b1438987170ef6038c4f580df1579038e2f88669043206341b584ad0392226c0b081530381037e00286c1026101c658f8165074e038c03880de81c72af425d87d280e311e403884b528dd037e6428c8c80e3257415e8b1f01be263400280c7149601d419c81a700e204ac07181cd16e1069e25e84bb096a1244646847928d5037e21381a716a2037c2b98299131a00ec01182bd163e031c52591a5083e0ce414e84bd096a32345ba89eb16e211e41b58abd046a09541268ae081c704ac0718abc825711fca3740e3800a01c40dc8b51057a038c58f89eb16e244fc0df876916ea323438581ae81c72c7c4c689eb041e109c06f85730076008c002847928de2dc433785cf157a11d45ba836b03b6038c09584e483b72c7c0bb8175071a35dc38a8341218a292c4f78ae081c72c7c6998a4b1c1e099c12a40718076088c09880c50f1a13b405b820101c610840388b910dc20f3c23b41cd93d612bc5ba8abd037f001423a41b9878e0fac91141af866221e483e8ccd0582499c57e41599496263407fc02d124201cc19c821d070a03fc5b8915f0e3a1aa40e6820924960ce449080ff043a01cc5b8915f0e3a1aa40e68385041903fe9f289eb01fe028c19c8921043a0e1401681af0cd20dac3d5871d0e2e1c4c3bd808902b22d449158b6d039212b42f887af02c1056619c87ab00e60dd426e815902b605745708b670bae06fa07fc3391242087407f86a70e3646ac1c4839116ea0d943318afd157a16fc2ff81da81ff248410e81b9014e01cc07f80d916a2490c55e81ff079246a424284a7028e07c41058afd06ca477c8fd917884170a7c13180b283ff01cc19c8b710cde0efc0f580d701b2492c05381ff16a106be4908073163e0ce40168b75043a0dd467e8b7122be1c7435481cd041603e40d7820d82ba2d9c94182be8417007c104c2bf03ff4a0c4ae41cd92422d44339909a837f001423f8473088a1bf45b684b508a2107c21083f127d506e606b81be82cb292c19c898c82c30724a08848923ad04ce11481b8819f085410d40b3850230ca016c97d14662a9c05982bd056e244459d802d014e035c682807316721bdc9c38b5481672a9c4be8a331612086419c81cd1672457c38e86a90166244403980cf0266129c0b08b55167627b416181070fd604e467a84d482c30224577413392fa2c2410c8a3306722ce48af871d0ee219bc4f684f2816725f45198b090672073459c915f0e3a1dc4337821901122a9c44581650b7e2bbc0b083e908ea129c059813282cb2c240b281ff1229059659c888b289e07fc98f847902ca1faa0ffc4a704ea2d520e6c1cd0f1624420e6cb0901ea0afc519897d00e60ce410c8aa7167642a438c871d0dc61b140e641d7887e426a0e6c1cf2352068c0e641cf811221b20e6c4a713b22cf4268936715ea16f41c18cd3074609c2016cd05005a1f34488402d81ea4e1c01683e8819f24445978be72135016e33c81fe8087075c02183e1039e13fc0118c0917ea020c15f81b1019e016c0e6926883af008c5fa84990e66073c10481d703462762104c3d907c2073c27f8023057e490c444905b28d20ad20ebc1ad03ae0f840e784ff00460afc1ec8499041608341998f7d1efe3e047c482091de5083627f892d028d082e28d8cb483af0f8421b81cf804627b40e7808300b60f841ec9245114a082a0e7c1cf12fa01141ef8c6303ae1fb40bb8c5f1c19075e1f0820a839f179402280430932122c0eb81cf12c1075e24584a7013a0e4c1ec802303ae1ddc39e8433270e0d42105c3df11c1032623c90e08173032405c85c4830319d4112818083eb12a44724181856e06020a9c13d20da28920a0c21309561c0205dc00f0032096c31d40a98a220b7c14740a183c24842044c03b0059020625a84f680e30edc19093ea8077)))) (q (q (q (ReplayFast.packedGroup 6 0x12540f7848e812b004c2ec85e10bca178c9dd93c30b3a0b9424683e7085a025405082bf168202e490d81f91e2a0a5c06382cc817310bc16b8163065902862ec85e50bc202847b1832c814317642f085e505ae42c40f7921a812b179404a82290161025600985d90bca4f0c2f093bb0b3a12341f382e50bc60afc14b8023018e0b3409040138142038405e8a6105320b1c2f280a101720ba436f85e301be032c07085d9017607dc04a84c9002601245cd822e8173140c1578958812b028407085e50bc6176405d81f705320b1c06f82e90dbe032c26485c5017200849e88095173609e41f140cb81e2415205ec5e50bb20a6416380cb017a18ec2c282af0991038605080e101121674071c2e5052d03862f280890bb20ca415783f3052d037e14c82c70bb217842f2843b085a0abc0b640a185320b1c050860705d2140c155910481430adc05083d92486038c890804307be178c2f282b91812176414c82c701fe166406f88d30196033407085032806166c4a6830b023d038e2ec85e10bca178c24a846e81bf0ae46048bf50b3207dc066805903560442050c5e50572178405082af07e6098c1be801b05da0b2c2cc81c705ed02862ec8299058e03fc2f085e50bc6028410080f105520ac4174837d0876132436f80df08e630dc07140df8572166415b814501be0b6c83b824f03c21f9c1fc40a18bca178c15b85d905320b1c07f82b9025e13244a68651055600cc067810f0af2166405083cd209204ac00340a18bc6179401985c10b360f8c16d9077049e07ec522830b0141043e2ec8299058e03fc09785c10b36178c0b4810f197104be14c82c70b761f1c1728576821f17842f183dd01120adc2ec8299058e03fc15c84c9032e0aac30984530b3207e4428810e825705d411d411f80663e0c7a98f7b1efa1c9474841118bb2001415f8089248603fc087849b0569043e24a85030b3a16ec1b1830b052e028c2a040ff8b72140c18d40ef83e208040b1879a81d703642b490bf234d015e06c843d00ad038e94782f6819f00b406783d1198e35aa067c08901c635ac1ed80eb1aee35e469c852101de10240678d6e81df35e469c85211aee35a430d80331ae213a468f81bb04921b6c3b184b281d7038c6b58d6d011235e46b8840520ee35bc68f842517ba1d0436e90771a3e457469c40e38756037e2f183e2819f0a446b48d53007a186c189846d000e1bbc6ae40c9819207f406740c9819e032457d807101622c7448f8b7317660d3438e86a91316038c0f4819516d603bc01684bd011203ac06f40ef8cda028c0878bc281c7033c07180cd0059038e0648afb16e602c45d98b1d123e0d3438a870b24ca0b0455d87190d6e033c03880ef027203fc4c5902d029a2b7c2c4815b01c503fe57d85f3069a1c54385835524ca1c5c3bd90c50e3a1c4c33688a71156129c93e910720da00b42a7858f0b6612f43ca8b31209e15942878a490f4609443d940ef963a247c1a687150e16499416087170ef617cc03881df094e0c9c88340eb8f5a1fa2071cd091491037e9008a48819f2aec0588b1d00e2032457d891f13d21e7438a870b0e3a1b140c5892b043a00140678b7324ce00b416080df13f2226c0e181bd169e2dac253813907d60bfc2dd86230dbe48a206fc9e901922bec0588b1d00e2247c3ce87150e16033c5b99267058217cc38b877b12560874071830f0c16129c2d580df05f1038e05189e901922bec0588b1d00e21e7438a870b019e2dcc0b391da81bf27a43ce87150e162dcc8ed8273005a499c38b877b031608741a08ce701be292456f898b16d607843988073058a0c4409e859f1a85037e38a90c50e3a1aa438c870506620d045248adf1316056c039831703ae1302067c0b1163a01c40648afb13d21e7438a870b0e3a1b14495802d0b7e062c2af8b2910d2129c2f7913d02620d4a064c0b11576033c0648b730bfe022443440c9923e2c7403889e923561c6c3c287170ef61c54862871d0e261b141b5860d069219b410e8375114e03249598b6b03c213340e4941102c20c442f88f430e7204740aa8688819f2aec002819d0e0616ba064c273050243d405340b1819203bc50a80df01d627a4058834501c60e144b880cf0cf20014038837b0ad6035c0888ca716e642c452481f100e604ac57d836901fe2d9408f848307b23612095c679068a1654858411187f602c2077c0eb01620d140718a15070a25c40388479056e2924053856b01de43e433c847901620d141c28971142a038c0758a49056e029c038856b01de17b406b837b00e642c40f881ef01be27a40678005194e2dcc3e3921b15f603fc5b284d5046a19cc2998ade81ff17cc0c5815d06f207b456f870f174e1f52077c5c30ba2173c56f8ae5066e06a2075c0b1068a038c06f8a15070a25c403880eb0192173c220856b01ae0e1c23c90f925ce03bc03985fc81d7038c50a8071056e029c1c2897101d629141c340b1942a038c0588abb00e20e144b880ff08f62ada07fc2b7070e029a058ca1501622aea075c0d70ad6110403980ee81630adc05380e300e211043358a15070a25c406f80cf1416044487d80b1025d038e47980e3124601c450a891f0cd6037c46b838512e20adc47180a70ad603ac48d847b10061db43b4870501fe23fc32288fb066e4f2a07fc70b06d217cc1fb85550b96) (ReplayFast.packedGroup 6 0x179400d805d001a0224013806b0c36404c411861b104202bc1ef8d9e815f148412286d90e12186c0bc808f031e0cf40288f230606098a035c089004e0f7c6c08fd300d6208c4108521011e01541e88fc880d71794018c029026e3f62013cfd7002600a200dc05d001a032c984801b004e004c1e88fc90c2e4002013c3d11ffd006e984804d00360f7c62e83b91b42402401380132035009e02a8e011d9a1494035401ba612009c00983df0035009e0268c5d077200c40138fcd0c2e004c80540319bd6185c0098e02804f456c02683b918ba01549848013004e185c28e8eab015e08cc7859428804f3b3c01385210061032e1ed805c806300c4119406b84660884018c11720fd00a642185a2801b003402e8029006201ac00283d10bca0c7c1ed85e926b60d0457b924304c622a406582af09f1032e2f280790032022402690511842142c20f84a5104a0caa035c031011241240a880630e4100a6006805d006217941ef808921662e7c01480e30c2e2afc8ad853502a100a601882ef07be01d404485e500f22e7c002804d20a20f440cd802901f6107c14b809f00d630843f381a509ad01ae002902900d62e42014c04d00621794044819b07a20bbc06585df07be01d42f4807907b650f45cf8005066204e425383b901c203c40a481cb0a2e1f8426b827701560a5c0d882ab036622444ae87b5005217e42b48107130903c69f48c21048503860f781d10a95032e1ef807507b62e7c129814722b607bc67e854a80cb008c991403187be04441ef8ef90112043c03283db0c2e00c40658d3f1ab20a441538d2513ca00e40708a110b1a366a065c03107be019477c8089021e185c28e83db019609ac7648e8702f20a9ca3089e51d7e038476394350eae443a070c0bd0dc1032e30b851d1d323ce40b590ed05220a9c36c8de104be1de48ce94350a5a169c7d2403180260f7c0328ef90112043c30b806107b609cc14b8079017e3174370863908e21f0c560803101963a647d48fa509c643b2065c26b1d923b1c23183d11d7d00c639f8d62803736845cc8d80801b01741ef801b05320174081800d1df201941538089021e00c406580e11e7209ac6ac40e18a3a0a64298907b0da61b6c82786b30f4609f400580e104d640946cb40e1800e35c43dc83db0065032e087935904d630f2018c0650112004c706803105f63a6469f810f0a3a3be41e8846508b606da018c2b71c1a3a6469f8173191e253a006c01b00ba003407080cb1d8e34fc0448ecd00263b3c75586170a3a17ac7648ceb006103860658ec700263b3c0448ecd1c1a01e46df8eab036a155c30b8ec30a4618e483540cb8026022476684451d9e34fc07f8eaa812706d4755400d8112006c0098553001a42cc0818b9f20f61b6436b87792106024c133840f1e4d024e2078da2801b17ac15782a705320b1c2f4832b0c0e01ec0098089020600346b183d71b4500360068553020641ec36d86b30da6413c0498f6d1ede3cc43dc8531001609f2049c553020641ec369904f07ae3d3c7ec8315203500362a98e211cc200342988e2901be048a03dc31906fe2f12032c0130195006e002805d00f6019400d8093173e01d41e88291002602242a185e90336123415f8025234a042c12b85090615024e03a801b0522024c8d282be8127097c18c8c4d0032150c26b828e8037040c0028ef9189a004c044801900360c04065810f04be0c0c1ed809b0186305c07082c90125030e0548cb305d5019603d805d0186004c77c90b704be0194044810f01e204463c48f80821f26a47d540f181960c04081851d01e2356469f85310f1e037c36c8d630ef2283c36440f181960c0408180f101fe283c0af40ff9c1a3b1c28a83db1d9103c630b851d20f609ac36b87931e71032e7678da304d63eb2061c07b00ba022400980cb21662e7c061861701c5030e0448013018601e414b40c3973e030c009808915e618e2061c089052e01d40618183154500c670680311d19038e2658ece8197040c06540e19fb236047ad812304723f4a065c01304be512418c80890bd201d426382970872030c1858fd91eb60f5c75540c381860afa03dc3df00bb004c7f78eb700ba3d1c14982911f7e3fb46f884c50649017602e80891fd9017675b805d1f7e01ec29885210196413c13f800120f62f4c36b40df8b1e4b2413791e080f7004c7f7405d9d6e14841a480e10026038c02e807b1fce0c04842407b9d6e3fbc728929d18f5017606f8df10092038c7c78eb700f609ac1328d8d00ba3c4a03dceb700263fbc03d86d7210614c43bf8fbe81c7038406f8df1267239440098fef01c20d240718fe7210a0d045bf40e39d6e31ec36c87790f6e3efa070cf6106963efa06fc27310f9032e3be877e817b47c422d82f88083010483d407f80fe0a5a05cc2830f7902c600c8011010502862ba9054812b265403989288027004c03ac2bd0161004e00982bf012a028401680c7000a008c2f085e3011201d420e83e3217210ea03ac0c700ea097c05e817f017102f604485b901c502e62f283d10046469404480050bb2178405c85bb0f8e0774172842d0fce32da05cc431040502860028013057e008c07a809504be1794044878b0c0e0b8c17480a10b3a40bc9f382e50c461cec2df92b3052e078426680c7034229840c38d4d097d02861ae835f0522)) (q (ReplayFast.packedGroup 6 0x1434140ad800a190a054c009057d027e00488ca8133002447940918012240a047c00911c501fe004892280ab00244824053801223fa027c0091215012e00488e88047002446a401780122432007c907001300b400780232696031411180b70012022400b80db08ce107200bc02d076e0024007805500462e3c07280c5234a1c1c00b8261003317441cc4017801e088c2bf400f80a601fc15e8023000a00248d28969002e0f442f4800f068e0ae40188543091a042c12b828f092a006419d84428063022414b4017811e001400780230096013c15c8009006246944b48089068e17a42ef832f052e150c16e848d0bea030c085809f061610bc54e9415002d023e011945d07c501fe2f58008807728f44cf8a43113628a2012c049011d002615e8053016a008c15c807f006200ec3c5823d04e60244012800901ce04b44f990df153a2af41db942b03b2029c50587150a2215ac86282a104960934092813f1265002603f878b18ae0022012c023057225a401d894d04820264054941507160092054c023015a279c11e82b9234a00ec3c5845b0132115420f4099847a027c2a480a909190246553807f805a0156063800e806300ec0184053818e00b2025c00f02a100e669d8b83007202246c440398026362c01c8d810096456c0098d8b024631ec06086da8073012c6908d810a4200e4029812318f61b6c8fe80990ab1014e2a6804b1b02014c6b4807f0a9a34846af8055080a45746c380910db1012e0448d89009636040098d8b20a2148420984091b0e35fc30a905d0f021e0c3b186dd0b5631ec03c812307b61b846c28d8309d2122425840cb854e0afc19f825e8183048c69082d31afe02646c38405005902662248d2080a734ec6c08053009a0cc404c8013011d0266026905107b636146c08d8709d249a45c580c880a7013483b83b900a5003e0078099011202e614b80050a861232007c023000a003c0908099234a004c2d78cae801f008c15c8969234a077485b800f0026512a04cc0b9004646943cc851105720af44b481dd01ea001404482970132310c147822b103e107c042886d046e32d46f78eb107363f7a05cc023057214448d2879901120a5c1478969013208ac62181dd000a21b42dd93d105fe4ebc22a40b580760a5a056c5d1054a4eec011945d01de3c52049c09301123aca049c3d101263ac483b8eab1d4e0f6c75783df1a7636ec41580ad080a148c8ad8ead0246047400981751d6a0e943a984a2815b00bc754885f2659024e75583db1d5e0f7c69d84e9012620ac05684a70a9a16ac30a8639124651bc5b9409394c20f6c7578eab09d20f44204885f012602b60098eb48127102425385ab0c2a10545b9810916a502463bc811280fb05d409140559b12014e69082d31afd014610f9203213500a60148090804336fc62f8020804f01141ce40219be2009c6fe80511b66014c0ba802080a7022470080511b66004c701800d1b7e210436d86b30286046c6ec800b0db21de4369872f051a37ec6f885050c2a37fc2918df9011a04d2028c0131c0637ac00d800d0112380428e8dbf048a1a1436b850d17a5009e1ed8df080430f7c69240118042004405c4009804600ec0138da100120a446ac85311a7e14846c08005016a03040098da301be358c02883ab07b60f4403c8a0f001a367441c8d95141a118c6cd40518046009c0688d3e804f0024148802700ba00d401d801300a23b347678eab179e3a1a028c0d1004f0ae400480c7004e01447068009018e456a028c009018e009c1ed805102ea3b22028c009018e25f2013c3ab001a03d40139095075600341ed803b01ea014402a8053216e01f41ca8f20804f0eac006803b01ea009c3dd909700a242dc8ad8e1480fb3ffc5738f24804f14848ad8e608013008c01d80f50572009c04983ab001a02b40048e611a6214843dd90971c2a01545738e568013024c1e880ad01260eac0068023004e040c15c803b01ea00246d08d25128a1b6c34f8c2b02ae365c6cf85231b3601f40098da280fb008c01d8da10a420f0a004c03b01ea004c2a98247212e01f4369800900a2015478e81730df23e6c800825d06320c0c9a08f66815b024c01180271c1a34fc1d5800d07b6066476440938046009c081803b01ea017406583b30e5a1a840688dbf1c1a024c05640d198be0172013c0130076009c06584c500ba0ecc0798c5f0e521c9c76787792106103c755402780460ae415e8969234a00ec1d5800d00360a5c525802704e6034415980e103ba0bd407182892236230c4a18a2f13fe228410c87a081c70eac00682bd007621b44cd40e182a212742958a23051d03461d5801b001a01ac50983ab00d6006c006804d057a25a48d281dd133650944b491a503ba269452582b913fe15ac15e8a2f0cda250c10c82f927ae0cc452783910e3a1c543b890c502820a8c52980d1166d02861d5801321b5005e011801307c60eec002811504461e2c4be821912d2415405084d50fba194445d8331059e1c643aa831d002e2cfc2358ad70a6e2aaa00bd385094e005c5d440cb80261d12057c5d1002649b2047d44b02a101ae044819a804f022401380318026066a013cfd71d5614841ef8d8107b60f4403a8fd31f92015401380f5212d009e5178a4b11d20afc047924325d6290a00dc05d07b6006c04480270062) (ReplayFast.packedGroup 6 0x8e00680210142049c043808b0da1001e067800b000e035c05440078152001c5158073019e008c0f3800b00ae03aa011c0a9013200bc00380cf1456008c039892f12f225dc4b784af2689008e00580e1019e013c01180df012215a4564402f800e033c0058a2b005e035e072804f005a465c06e402f835a00bc24381e700e625dc06b80eb813225ba06bc21f0ad210a468083070f91001e06781e701d64c74054800701322c52003c0cf01ae03ac05480ef03ce4c7410f84f502221db40f586b7005a12f48cb896f000e05f2077c1e7263a02644e740eb8152013c067800b005a465c07280dd81c2460404840d7805a033c06b801710061dbc3c2804f001602a48cb80e1012215a43d440d7819e02a40f3802d263a465c58840d587aa00f2067c00b0191031e2b490448017002c03840bda3460f94061400b80aa28ac016897100e6002c08d848527ca051c0f781f3006602f404e83d901dd02f630c87e70071002e2428b1100160154588802d145600341d580bd019e0eec06340cf8ad2022433283e300da4114075879107ca1aa4080841c818f15a421590bd208902f608d8b2081770d5c28191ca814f0f1c01e40a5868200ca051c45f015102668cb802c81070be4019406f85fe00ca02fc301006501161b590f68067017c02280a5005a1c743548099157a00cc4a9821d090a0dc403781eb020a05bc0b88e5c80df320402280a5005a46a42538677090a020404c8abd00661c7438986a90e2a19b44a980a3043a0dd408d80831382201440489bb00de136c8d080d701b20f944d38435136d01be10e81e90322064c06a806f0209020e022802d0cee12140408ab9014a1c5404c821d06ea046c0c684db01ae036455f80a701062ac2052cabd0cda02644a980a3070a046c61190a90609028e0d18044810747dc0e440458132042415b8a9d00e2020c0198abb1416046c647895300e601440228ab0810701c455d90f10eea1c7c15b8a9d182646f408d808901ba020c0c140958026453201bc54f0aa243c43b5877b0d861da43ac8743285a24942f89411234600dc09d80a5220e4b642c687950e5e1d34287867d179a11341de842a81070cc4a098281129a193c10380bb01fe0a5a02fc0751539011655391970d5d00fe0018000806700cc04c8441019100ce04c8075153a00b40d1811b0066254c4dc8abf1572226c07c843f13722ae455884d9021a057455b4033896a46a2005c43f00a9001e09c88a2800701b40018c5f00da000c0198007007e0224750851f07661c8c33f800b1b7207dc64d805f1d3239c474a930f0086004c21187f50602315c20691a88017022403680030066001c750800b1d46011474f861513e101160368003018e001c28f803f07661c8c39487791d464b6474d872f0106213c022845c81073a8c003858b286d002e044806d0006031c0198007007e3a8428f83b30e461cbc00580831d3604745f881b51d21020e4ad804518d1002e05180071d42147c74f880b1032002c0934045890e1f2474b403387c200cc0368003008a025428f857d0106017c05e8e711d2a0eb439187290e4e19fc3bc908310260f1474d846123e23a8c2078e90817b01b462f8002812b0254036800307c20224750872b0e5a1b74391867f008a00cc7dc857d01063c0402f8fa1019e204c1e28faf08c202f2067c04501060fd4a2d8de680cb044c03240c3886a02a2046c2850aed00f692180a8803b264c4c8844101b500569b380a8800700040018015002600f41f0805d1176031400e81f6807b004c02e80890086108401383010185005600180011d26004c7cc8015052a0a447cb8f371ef608b4298877f01520a64373401580863a4c6ef808907c20f647cb84ff01520a6492183ff21d63cda001c3df000335c40678d7b198e35ac0448d79002a35bc29781211aee00e430d8d39007a1dfc003800318b21df46b980010e5e1b8404682e6802b00e46638d6b002a10240908d771a3e06ec6638d6b011235e430d83db019e00cc6bd84e909661d9436e945b1a71005666380151ad504866638d6b0242104c00a41219a72347c6638d6b011235e41698d6f080a0052037c02f00de4b8a08fc02313aa11044eb411b802601aa067c5e5019d045632b8322820714440814113818e4e1c92441118882335427a409381263a9205bd243016d043e525838f0e3a1c6c35487470f0a28ec047918523f22ff47a4802f149a022c25483072771042e00983d907be0174085808921b628d41d987230cfe317c7678e0d1d7e04440878461078a39e2088c3df00ba042c1f0808921b628d41d987290ef21c8c33f8ecf1c1a3b2475f810f1cf2204c763845b1d9e270c2d9410f87be017441391211d1a0c0c145410b87c20f7c02e8c5f07be01740858a351d9e38347648177076a045c08e90a708fa3b1c2c592ac82170f7c631410980ea02a2065c4210059002600480ca812b002415d40578012015a02dc00901290016002805a81930024064410780120962081c00507d901de004807681ff001442840fb801205ea07ac00907a503ce0028b908157002405540f180120c22077c00504d1039e00484ce81cb002413b40e38012159a023c009008d038600487ee81bf002466540db80120dda068c00918d9031e0048c08818b002433940c380122192060c0050c0d02de00486f4816b))) (q (q (ReplayFast.packedGroup 6 0x6c009800f0926005c26180110f8631c200fc013001a003c0198c5f0156000c14b845f050a00245658011002e146429085e506ae1b64638858b0ef24202009c0090025007603e8038802700cc0078013000202243a282ef00821b643bc8003021217a462f801d055e0cac060807a803b003c0088c710a26005a00dcc2104c50066140823e802f003c6c882671e3100462b6800f802e01b401f80750139000e03a80030cee003c8c9802c801f268408d800b0006023c0168a4d015219dc24280810022003c525859100890046525843f1476003e21a83e50392291a001c11b127e003c064800b00060cd4019808f0016292c2fe91bd1336001c0088a1b238e2662008c2d1053e07e41ad400380160864525942b0e3a1dc4001808e801f28cc044811b0022003c50c80cd000e0a5a007c0110236292c00c8a45149a023c60e800f002a272a00cc00b01a2005c00f4011949600445248441011d005e1988000802300446798011035a046c49f8a451496002c10c918b0e361e14053801714a6031c51f401794960864336810f011e014451d4011927e00cc008817702f2291409180390292052c058802a8023002ca1080c8800f0a0408440038bfa43c2000c0030012004400083e2800b2ba42a240018002001400980890012001c01280ca8003004403a80a90016046c002800300260224004801707c6490c0d18479000e51ec1d7944f00522284000861f003e016a00bc0750152001404482ad017e117a008c0130106005c03a80a9000a02240948019006601d400983d51176004400b80a9000a022400480ad01e203cc01680670a16108200cc45708bd005e1ea809500ea02a4002800300260224004800d02a2005c034845f206e012416a8737012e02ea00bc12911760254054844f002e01240d880f0802f046c044829700ee02d41a78017003a3be44cd40178782034427e400d8026020a002c01300bd000e001801307c222ec2ad80590afa010c0048065004e03c4083400380260f6402183e1000a000c006810a800b040c92180050151003603a80c5015e05fa004c01300120f6c8a6800d0212504c91a801903de08c402f400d80ea0f4401e83df001201d41ed83d100320034054800907b64534044879724da173405a80bb011a101408a915b00dd003606280e50016046c1d5800d1496008c04d801b002e012c5218a53114215a41b989e716d1008e525866d013e24f44a08943127245ac8e3810e8033002402f800900ea02a407680e9009a1cdc0414017801a292c00d806b14864bac025400980ea00242f2808907a20eac2f480a90016490c00c803300f2005c14b401982360034525833100660bfc00d894310ae290a004c075001200ca00bc543055600ba004c009004602242f480b90152022414b82ab07f9002603a800907a20064054400980460f6c0448017052e00241e884ff0152013415582812486112c08d83df07561e5c195915b080a0db40a781170062292c4cd80930072277484a843f01fa00ea018c7e7012600e4905826713ba148455440178046022402680750146005a011c3d10bca0f6c1ef84810065004600880a8800f17ac003402198be351c68e8d450c2e0ec2003c075090a008c03083d50112004c1ed803308f202a400380d5055e073c1c0836d099a06b40a581d10396075417081d302d6021401092f9067202da011c013010604a40118c770061008e011801301060f5412b849500ea179c03b802f86760d5a011c013010600cc16c8023009203ec1ab40238066004c04182d907aa009c011828906ad008e01892b30a020754643402180ba0e5c0104019a486031200bc019068d003e220800b0f6a46f41988c8302fe0d9c9d38a1f0672259a005ca2b0112033c08d81e700aa002c0388b21095217c4007802d13a20334220821f0045003e0678055000e046c00580710882087c59092610ed21d643a18479282211140078b1919720eec1e3842b1621003e0678055000e046c00580710882087c59092610ed21d648d183e528221d0c231842b01862c42005c071019e0154003800b011228ac220802d002e2c6c06684bd1122003c0dc86a316221d0c02b8bfc802f046c59080cf00aa005c3b786a7001d005e22091dd13a1003e00580071122033c02a84411456029c58880d9240225c2003c11b1642001c58d8055001e033c0f3800b005e27cc00388b509e21dbc3538a2b002e275c02783e5006e4d144e7404f8be21b440f49201125d00de4f984f113ae43ec21a89aa802f033c0f3800b005e27cc00388b509e21da43ac91a3073e0154007876f0d4e1db435b8a2b00e225c443b8073240241040f5817d036a00dc25b400f819e079c005802f13e6001c45a84f10ed21d64070811f009e110400b80bd001d013e00580e1005e047c06781e713e6001c45a84f10ed21d6459680bd164d00be067802f00aa1104038402f835a001c06781e700160224515802f002e003c07184ef0ed21d6401680cd009e015e1f284690019013e2f891a103c6008a017cb21000e033c27d8a2b009e033c27a876f0f0a00bc0d6800700ae00b4066808701a600340938020810f13d43b786a7240225ca02bc0cf03ce00b40678a2b011203342f8821f035a008a027c1ad000e033c0f380891456013c5968b2708b2087c2f8802d019a008a017c5510b05) (ReplayFast.packedGroup 3 0x17ac001811b01121d141ba833100e250ac38c871d0dc60094006824b0022011c0608015006200d4195828726c200da008ccf9002e007400986c50246004400b8033013e205c0c48119038603dc0f64033824644cc00b40198212006401940378176042201ac0b3021100c62c98032805f30cc084402d85de00ca015c283021100a60a58032801b00341384027801a34f2012c00d04d9008e0068e88803f003475a401d801a3aca00bc00d0125004e01a85ad0c2a14343f94011801a0074757400f905a42a4038400d81120034016400581b64bac002400d8026003400f80cd0522004c004800300660d0462f85e505fe)) (q (ReplayFast.packedGroup 2 0x4dec0114005800a264a00cc0030bca01ac0048089052e001c2a183570b16004c0238021004d004e01c801f288a005a008c0a5003500362f585e50012002c1ba80130006141c044874503fa0cc4037807101ce50ac38c871d0dc60034012824b003200444168073002b01fc1b380528027002c07a85e50012) (q (ReplayFast.packedGroup 1 0x17ac1ab858b02720cc401480a500260c84416800f0a7e1c6435b8d09002900162f2806b00160034198802d00220064148802f0872001401c801f002e) (ReplayFast.packedGroup 0 0x8075013a00242f2800d001600140fe806300060f2c00385430056)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29421 : (runProg 6 (evenMask 217) (s29421,get4 s29421 0) p29421).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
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
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3903 := (m.poolC true [13] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4133 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4135 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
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
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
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
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6307 := (m.poolC false [20, 29] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h26 h38 h42 h76 h82 h84 h86 h88 h94 h100 h104 h106 h116 h124
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u115 := (R u124 (R u116 (R u100 Z2681 100) 116) 124)
  have u114 := (R u124 (R u116 (R u100 Z2687 100) 116) 124)
  have u120 := (R u124 (R u116 (R u100 Z2690 100) 116) 124)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29421 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4118 u76 76),(R Z7781 u104 104),(R u1 Z4 1)⟩,⟨(R u79 Z751 79),(R (R Z5222 u26 26) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1922,(R Z6172 u82 82),Z1922,Z1922⟩,⟨(R u127 Z3162 127),(R Z7020 u104 104),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u100 Z180 100),Z4538,(R u100 Z180 100),(R u100 Z180 100)⟩,⟨(R u86 Z1051 86),(R Z5503 u120 120),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u124 Z2274 124),Z6412,(R u124 Z2274 124),(R u124 Z2274 124)⟩,⟨Z3320,(R Z7187 u82 82),Z3320,Z3320⟩⟩,⟨⟨(R Z376 u24 24),Z4845,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨(R (R Z1340 u82 82) u94 94),(R Z5702 u120 120),(R (R Z1340 u82 82) u94 94),(R (R Z1340 u82 82) u94 94)⟩,⟨(R u49 Z2509 49),Z6660,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3561,Z7341,Z3561,Z3561⟩⟩,⟨⟨Z589,(R (R (R Z5026 u38 38) u76 76) u120 120),Z589,Z589⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5915,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2881 u24 24) u52 52),(R (R Z6832 u94 94) u104 104),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩,⟨Z3816,(R (R Z7636 u94 94) u104 104),Z3816,Z3816⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4206 u84 84),Z7845,(R u65 Z28 65)⟩,⟨(R u15 Z768 15),(R Z5254 u84 84),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z1976 u104 104),(R (R Z6208 u82 82) u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨Z3200,(R Z7075 u104 104),Z3200,Z3200⟩⟩,⟨⟨Z244,Z4646,Z244,Z244⟩,⟨(R Z1151 u24 24),(R (R Z5539 u26 26) u120 120),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2344,(R Z6468 u104 104),Z2344,Z2344⟩,⟨Z3380,(R Z7236 u82 82),Z3380,Z3380⟩⟩,⟨⟨(R u1 Z424 1),(R (R (R Z4886 u42 42) u106 106) u120 120),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1381,(R (R Z5737 u42 42) u106 106),Z1381,Z1381⟩,⟨(R u49 Z2548 49),(R Z6720 u94 94),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3620,(R Z7378 u104 104),Z3620,Z3620⟩⟩,⟨⟨(R u79 Z656 79),(R (R (R Z5066 u42 42) u84 84) u106 106),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5998,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2953 113),(R Z6867 u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3854,Z7658,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4374 u26 26),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z880,(R (R Z5289 u84 84) u120 120),Z880,Z880⟩,⟨Z2050,(R Z6250 u94 94),Z2050,Z2050⟩,⟨(R u63 Z3241 63),(R Z7118 u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u86 Z285 86),Z4718,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1235,(R Z5576 u26 26),Z1235,Z1235⟩,⟨Z2388,Z6536,Z2388,Z2388⟩,⟨Z3451,(R Z7260 u82 82),Z3451,Z3451⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),(R (R Z4933 u76 76) u84 84),(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R u124 Z1424 124),(R (R Z5804 u38 38) u120 120),(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R u113 Z2738 113),(R Z6759 u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3670,(R (R Z7437 u94 94) u104 104),Z3670,Z3670⟩⟩,⟨⟨Z694,(R Z5114 u26 26),Z694,Z694⟩,⟨(R Z1787 u36 36),(R Z6036 u82 82),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z3016 u106 106) u114 114),(R Z6912 u82 82),(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩,⟨(R Z3907 u84 84),(R Z7692 u94 94),(R Z3907 u84 84),(R Z3907 u84 84)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4470,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z966 u84 84) u115 115),Z5443,(R (R Z966 u84 84) u115 115),(R (R Z966 u84 84) u115 115)⟩,⟨Z2189,Z6292,Z2189,Z2189⟩,⟨(R u127 Z3263 127),(R Z7156 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4776 u84 84),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1277,(R (R (R Z5635 u42 42) u106 106) u120 120),Z1277,Z1277⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6580,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3505,Z7303,Z3505,Z3505⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4988 u76 76) u120 120),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1497 u94 94),(R Z5836 u120 120),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2800 u114 114) u120 120),Z6808,(R (R Z2800 u114 114) u120 120),(R (R Z2800 u114 114) u120 120)⟩,⟨Z3741,(R Z7590 u104 104),Z3741,Z3741⟩⟩,⟨⟨(R Z723 u94 94),(R (R Z5165 u42 42) u106 106),(R Z723 u94 94),(R Z723 u94 94)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z6102 u82 82),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u124 (R u116 Z3108 116) 124),(R Z6975 u104 104),(R u124 (R u116 Z3108 116) 124),(R u124 (R u116 Z3108 116) 124)⟩,⟨(R Z4038 u120 120),Z7736,(R Z4038 u120 120),(R Z4038 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4135 u26 26),(R Z7801 u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z755 79),(R (R Z5227 u26 26) u84 84),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1957,(R Z6184 u82 82),Z1957,Z1957⟩,⟨(R u127 Z3166 127),(R Z7041 u82 82),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4592 u38 38),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u86 Z1058 86),(R (R (R Z5514 u26 26) u42 42) u106 106),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2300,Z6428,Z2300,Z2300⟩,⟨Z3326,(R (R Z7216 u82 82) u94 94),Z3326,Z3326⟩⟩,⟨⟨Z380,Z4855,Z380,Z380⟩,⟨Z1349,(R (R (R Z5718 u38 38) u42 42) u106 106),Z1349,Z1349⟩,⟨(R u49 Z2514 49),Z6674,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3585,(R (R Z7346 u94 94) u104 104),Z3585,Z3585⟩⟩,⟨⟨(R u15 Z619 15),(R (R (R Z5037 u42 42) u76 76) u106 106),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R Z1627 u24 24),(R Z5962 u82 82),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R (R Z2885 u24 24) u52 52),(R Z6837 u94 94),(R (R Z2885 u24 24) u52 52),(R (R Z2885 u24 24) u52 52)⟩,⟨Z3827,(R Z7641 u94 94),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4224 u84 84),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u79 Z792 79),(R Z5260 u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2001,(R Z6216 u82 82),Z2001,Z2001⟩,⟨Z3211,(R Z7100 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z4658 u42 42) u106 106),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u88 Z1158 88),(R (R Z5553 u26 26) u38 38),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2351,Z6486,Z2351,Z2351⟩,⟨Z3397,(R (R Z7240 u82 82) u94 94),Z3397,Z3397⟩⟩,⟨⟨(R u65 Z440 65),Z4900,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1389,(R Z5747 u120 120),Z1389,Z1389⟩,⟨(R u49 Z2610 49),(R Z6731 u82 82),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3637,Z7388,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z660 79),Z5090,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6006,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2961,(R Z6884 u82 82),Z2961,Z2961⟩,⟨Z3873,(R Z7669 u104 104),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4406 u26 26),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z889 u22 22) u26 26),(R (R (R Z5294 u42 42) u84 84) u106 106),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2102,Z6262,Z2102,Z2102⟩,⟨(R u127 Z3250 127),(R Z7123 u94 94),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u86 Z290 86),(R Z4740 u76 76),(R u86 Z290 86),(R u86 Z290 86)⟩,⟨(R Z1257 u26 26),Z5594,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2395 u106 106),Z6546,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3460,(R (R Z7273 u82 82) u104 104),Z3460,Z3460⟩⟩,⟨⟨Z491,(R Z4962 u76 76),Z491,Z491⟩,⟨Z1447,(R Z5813 u38 38),Z1447,Z1447⟩,⟨(R u113 Z2745 113),Z6764,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3690,Z7448,Z3690,Z3690⟩⟩,⟨⟨Z702,(R (R Z5131 u42 42) u106 106),Z702,Z702⟩,⟨(R u100 Z1798 100),Z6054,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z3036 63),Z6919,(R u63 Z3036 63),(R u63 Z3036 63)⟩,⟨(R Z3976 u76 76),(R (R Z7698 u94 94) u104 104),(R Z3976 u76 76),(R Z3976 u76 76)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4494,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z978,(R Z5473 u38 38),Z978,Z978⟩,⟨Z2212,Z6310,Z2212,Z2212⟩,⟨(R u63 Z3268 63),Z7166,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4783 u84 84),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1285,(R Z5647 u120 120),Z1285,Z1285⟩,⟨Z2465,Z6608,Z2465,Z2465⟩,⟨Z3521,Z7324,Z3521,Z3521⟩⟩,⟨⟨(R u79 Z556 79),(R Z4998 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1510,(R (R Z5842 u42 42) u106 106),Z1510,Z1510⟩,⟨(R u63 Z2814 63),(R Z6818 u94 94),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3758,Z7604,Z3758,Z3758⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5174 u42 42) u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1896 u38 38),Z6124,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u124 (R u116 Z3115 116) 124),(R Z6982 u94 94),(R u124 (R u116 Z3115 116) 124),(R u124 (R u116 Z3115 116) 124)⟩,⟨(R (R Z4066 u26 26) u76 76),(R Z7749 u104 104),(R (R Z4066 u26 26) u76 76),(R (R Z4066 u26 26) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4154 u38 38),(R Z7819 u104 104),(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R (R (R Z5232 u26 26) u84 84) u120 120),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1967,(R (R Z6192 u82 82) u94 94),Z1967,Z1967⟩,⟨Z3190,(R Z7052 u82 82),Z3190,Z3190⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z4610 u38 38) u120 120),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R (R (R Z5525 u26 26) u42 42) u106 106),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨Z2326,Z6446,Z2326,Z2326⟩,⟨Z3353,(R (R Z7227 u82 82) u94 94),Z3353,Z3353⟩⟩,⟨⟨(R u88 Z393 88),(R (R (R Z4869 u38 38) u42 42) u106 106),(R u88 Z393 88),(R u88 Z393 88)⟩,⟨Z1357,(R (R Z5725 u42 42) u106 106),Z1357,Z1357⟩,⟨(R u113 Z2534 113),Z6686,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3602,(R Z7352 u94 94),Z3602,Z3602⟩⟩,⟨⟨(R u15 Z631 15),(R Z5043 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R Z1631 u24 24),Z5980,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2927 49),Z6846,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3831,Z7646,Z3831,Z3831⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4238 u84 84),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z811,(R (R Z5277 u38 38) u84 84),Z811,Z811⟩,⟨(R Z2024 u104 104),(R Z6228 u82 82),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z3224,Z7109,Z3224,Z3224⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),(R (R (R Z4662 u42 42) u106 106) u120 120),(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u88 Z1165 88),(R (R (R Z5559 u26 26) u42 42) u106 106),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R (R Z2369 u38 38) u42 42),(R Z6494 u94 94),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,⟨Z3417,(R (R Z7244 u82 82) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u65 Z449 65),(R (R (R Z4914 u42 42) u76 76) u106 106),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1394,(R Z5790 u38 38),Z1394,Z1394⟩,⟨(R u49 Z2707 49),(R Z6741 u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3644,(R Z7416 u104 104),Z3644,Z3644⟩⟩,⟨⟨Z683,(R Z5103 u26 26),Z683,Z683⟩,⟨(R (R Z1735 u36 36) u38 38),Z6014,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R (R (R Z2988 u26 26) u42 42) u60 60),Z6891,(R (R (R Z2988 u26 26) u42 42) u60 60),(R (R (R Z2988 u26 26) u42 42) u60 60)⟩,⟨Z3879,Z7678,Z3879,Z3879⟩⟩⟩,⟨⟨⟨Z88,Z4422,Z88,Z88⟩,⟨Z924,(R (R Z5307 u84 84) u120 120),Z924,Z924⟩,⟨Z2121,Z6270,Z2121,Z2121⟩,⟨(R u127 Z3254 127),(R Z7130 u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z300,(R Z4754 u26 26),Z300,Z300⟩,⟨Z1262,Z5604,Z1262,Z1262⟩,⟨(R Z2399 u106 106),Z6554,(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨Z3467,(R Z7283 u82 82),Z3467,Z3467⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R (R Z4970 u26 26) u38 38) u76 76),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨Z1467,(R (R (R Z5820 u42 42) u106 106) u120 120),Z1467,Z1467⟩,⟨Z2764,Z6775,Z2764,Z2764⟩,⟨Z3704,Z7479,Z3704,Z3704⟩⟩,⟨⟨Z710,(R (R Z5141 u42 42) u106 106),Z710,Z710⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6064,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R u127 (R u124 Z3051 124) 127),Z6924,(R u127 (R u124 Z3051 124) 127),(R u127 (R u124 Z3051 124) 127)⟩,⟨Z3998,(R (R Z7712 u94 94) u104 104),Z3998,Z3998⟩⟩⟩,⟨⟨⟨Z155,(R Z4518 u38 38),Z155,Z155⟩,⟨(R (R Z996 u24 24) u52 52),(R (R Z5481 u42 42) u106 106),(R (R Z996 u24 24) u52 52),(R (R Z996 u24 24) u52 52)⟩,⟨Z2237,Z6332,Z2237,Z2237⟩,⟨(R u127 (R u124 Z3291 124) 127),(R Z7176 u82 82),(R u127 (R u124 Z3291 124) 127),(R u127 (R u124 Z3291 124) 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4818 u26 26),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1318,(R Z5660 u120 120),Z1318,Z1318⟩,⟨Z2477,Z6628,Z2477,Z2477⟩,⟨Z3539,Z7331,Z3539,Z3539⟩⟩,⟨⟨Z574,(R (R (R Z5005 u42 42) u76 76) u106 106),Z574,Z574⟩,⟨(R (R Z1525 u22 22) u26 26),(R (R (R Z5847 u42 42) u106 106) u120 120),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 Z2824 63),(R Z6822 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3762,(R Z7617 u104 104),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z743 79),(R Z5187 u120 120),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1905,Z6148,Z1905,Z1905⟩,⟨(R u63 Z3127 63),(R Z6994 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩,⟨(R (R Z4086 u38 38) u76 76),Z7754,(R (R Z4086 u38 38) u76 76),(R (R Z4086 u38 38) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4174,(R Z7829 u104 104),(R u65 Z24 65)⟩,⟨(R u15 Z764 15),(R (R (R Z5240 u42 42) u84 84) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1971 u104 104),(R Z6200 u82 82),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨Z3196,Z7066,Z3196,Z3196⟩⟩,⟨⟨(R u65 Z232 65),Z4635,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1129,(R (R Z5533 u26 26) u38 38),Z1129,Z1129⟩,⟨Z2330,Z6456,Z2330,Z2330⟩,⟨Z3372,(R (R Z7231 u82 82) u104 104),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z408 1),Z4882,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1369,(R (R Z5732 u42 42) u106 106),Z1369,Z1369⟩,⟨(R u113 Z2538 113),Z6712,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3616,Z7360,Z3616,Z3616⟩⟩,⟨⟨(R u79 Z645 79),(R Z5060 u84 84),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,Z5990,Z1659,Z1659⟩,⟨(R u113 Z2943 113),Z6859,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3845,Z7651,Z3845,Z3845⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4342 u42 42) u106 106),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R (R Z5282 u38 38) u84 84) u120 120),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2029,Z6242,Z2029,Z2029⟩,⟨(R Z3228 u94 94),Z7113,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u86 Z281 86),Z4678,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u88 (R u86 Z1211 86) 88),(R (R (R Z5567 u26 26) u42 42) u106 106),(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2378,(R Z6526 u94 94),Z2378,Z2378⟩,⟨Z3436,(R Z7252 u82 82),Z3436,Z3436⟩⟩,⟨⟨Z459,(R (R Z4925 u76 76) u84 84),Z459,Z459⟩,⟨Z1411,(R (R (R Z5798 u38 38) u42 42) u106 106),Z1411,Z1411⟩,⟨(R u113 Z2727 113),(R Z6752 u82 82),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3661,(R Z7427 u104 104),Z3661,Z3661⟩⟩,⟨⟨Z690,(R (R (R Z5108 u26 26) u42 42) u106 106),Z690,Z690⟩,⟨(R (R Z1763 u106 106) u114 114),Z6026,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u124 Z2992 124),(R Z6905 u82 82),(R u124 Z2992 124),(R u124 Z2992 124)⟩,⟨Z3885,Z7687,Z3885,Z3885⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4450,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z941,(R (R Z5422 u26 26) u38 38),Z941,Z941⟩,⟨(R Z2131 u106 106),Z6278,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3258 127),Z7144,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z309 15),Z4764,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1268,Z5628,Z1268,Z1268⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6566,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3493,(R Z7296 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z512,(R Z4979 u76 76),Z512,Z512⟩,⟨Z1491,Z5827,Z1491,Z1491⟩,⟨Z2787,(R Z6786 u104 104),Z2787,Z2787⟩,⟨Z3733,Z7577,Z3733,Z3733⟩⟩,⟨⟨Z719,(R (R (R Z5158 u38 38) u42 42) u106 106),Z719,Z719⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6084,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u124 (R u116 Z3099 116) 124),(R Z6964 u104 104),(R u124 (R u116 Z3099 116) 124),(R u124 (R u116 Z3099 116) 124)⟩,⟨Z4018,(R (R Z7717 u94 94) u104 104),Z4018,Z4018⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R (R Z4526 u42 42) u106 106),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R Z1044 u22 22),(R (R Z5490 u42 42) u106 106),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2242,Z6404,Z2242,Z2242⟩,⟨(R u127 (R u124 Z3297 124) 127),(R (R Z7181 u82 82) u104 104),(R u127 (R u124 Z3297 124) 127),(R u127 (R u124 Z3297 124) 127)⟩⟩,⟨⟨Z357,(R Z4825 u26 26),Z357,Z357⟩,⟨(R (R Z1336 u82 82) u94 94),(R (R Z5687 u42 42) u106 106),(R (R Z1336 u82 82) u94 94),(R (R Z1336 u82 82) u94 94)⟩,⟨(R Z2502 u104 104),(R Z6640 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3553,(R Z7336 u104 104),Z3553,Z3553⟩⟩,⟨⟨Z585,(R Z5011 u76 76),Z585,Z585⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5863 u120 120),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 Z2852 127),Z6827,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3774,Z7632,Z3774,Z3774⟩⟩,⟨⟨(R u79 Z747 79),(R Z5211 u84 84),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1912,Z6166,Z1912,Z1912⟩,⟨(R u127 Z3151 127),(R Z7009 u104 104),(R u127 Z3151 127),(R u127 Z3151 127)⟩,⟨(R Z4106 u76 76),Z7762,(R Z4106 u76 76),(R Z4106 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4122 u84 84),Z7787,(R u1 Z5 1)⟩,⟨(R u79 Z752 79),(R (R Z5223 u26 26) u84 84),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1923,(R Z6174 u82 82),Z1923,Z1923⟩,⟨(R u127 Z3163 127),(R Z7021 u104 104),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),(R Z4542 u120 120),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u86 Z1052 86),(R Z5509 u26 26),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R u124 (R u100 Z2276 100) 124),Z6416,(R u124 (R u100 Z2276 100) 124),(R u124 (R u100 Z2276 100) 124)⟩,⟨Z3321,(R Z7190 u82 82),Z3321,Z3321⟩⟩,⟨⟨(R Z377 u24 24),Z4851,(R Z377 u24 24),(R Z377 u24 24)⟩,⟨Z1341,Z5704,Z1341,Z1341⟩,⟨(R u49 Z2510 49),Z6668,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3572,(R Z7343 u94 94),Z3572,Z3572⟩⟩,⟨⟨Z590,(R (R (R Z5029 u42 42) u76 76) u106 106),Z590,Z590⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5956,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R (R Z2882 u24 24) u52 52),(R Z6833 u94 94),(R (R Z2882 u24 24) u52 52),(R (R Z2882 u24 24) u52 52)⟩,⟨Z3817,(R Z7637 u94 94),Z3817,Z3817⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4210 u84 84),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u79 Z786 79),(R (R Z5255 u84 84) u120 120),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1977,(R Z6210 u82 82),Z1977,Z1977⟩,⟨Z3201,Z7081,Z3201,Z3201⟩⟩,⟨⟨Z247,(R (R Z4652 u42 42) u106 106),Z247,Z247⟩,⟨(R Z1153 u24 24),(R Z5541 u26 26),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2345,Z6472,Z2345,Z2345⟩,⟨Z3392,(R Z7237 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4888 u42 42) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1382,Z5739,Z1382,Z1382⟩,⟨(R u49 Z2549 49),Z6721,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3632,(R Z7379 u104 104),Z3632,Z3632⟩⟩,⟨⟨(R u79 Z657 79),(R Z5069 u84 84),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6000,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2955 113),(R Z6868 u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3861,Z7662,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4378 u26 26),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z885 u22 22) u26 26),(R Z5291 u84 84),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨(R (R Z2052 u36 36) u38 38),Z6254,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u63 Z3247 63),(R Z7119 u94 94),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u86 Z287 86),(R Z4726 u120 120),(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1247,(R (R Z5581 u26 26) u120 120),Z1247,Z1247⟩,⟨Z2389,Z6538,Z2389,Z2389⟩,⟨Z3452,(R (R Z7265 u82 82) u104 104),Z3452,Z3452⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),(R (R Z4936 u76 76) u84 84),(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R u124 Z1427 124),(R Z5807 u38 38),(R u124 Z1427 124),(R u124 Z1427 124)⟩,⟨(R u113 Z2739 113),(R Z6760 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3680,(R Z7440 u94 94),Z3680,Z3680⟩⟩,⟨⟨Z695,Z5115,Z695,Z695⟩,⟨(R Z1788 u36 36),Z6038,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z3018,(R Z6913 u82 82),Z3018,Z3018⟩,⟨Z3931,(R Z7693 u94 94),Z3931,Z3931⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4478 u38 38),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z967 u84 84) u115 115),(R (R Z5447 u42 42) u106 106),(R (R Z967 u84 84) u115 115),(R (R Z967 u84 84) u115 115)⟩,⟨Z2191,Z6300,Z2191,Z2191⟩,⟨Z3264,(R Z7157 u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z331 79),(R (R (R Z4777 u42 42) u84 84) u106 106),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1280,(R (R Z5637 u42 42) u106 106),Z1280,Z1280⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6584,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3510,Z7305,Z3510,Z3510⟩⟩,⟨⟨(R u79 Z550 79),(R Z4990 u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1499,(R (R Z5838 u42 42) u106 106),Z1499,Z1499⟩,⟨Z2806,(R Z6811 u104 104),Z2806,Z2806⟩,⟨Z3747,Z7592,Z3747,Z3747⟩⟩,⟨⟨(R u15 Z726 15),Z5171,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R u100 Z1866 100) u104 104),(R Z6104 u82 82),(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨(R u124 (R u116 Z3111 116) 124),Z6977,(R u124 (R u116 Z3111 116) 124),(R u124 (R u116 Z3111 116) 124)⟩,⟨Z4046,(R Z7741 u104 104),Z4046,Z4046⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4138,(R Z7802 u104 104),(R u1 Z12 1)⟩,⟨(R u79 Z757 79),(R (R (R (R Z5228 u26 26) u42 42) u84 84) u106 106),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1958,(R Z6186 u82 82),Z1958,Z1958⟩,⟨Z3175,(R (R Z7042 u82 82) u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u1 Z201 1),(R (R (R Z4594 u38 38) u42 42) u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u86 Z1059 86),(R Z5520 u26 26),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2317,Z6430,Z2317,Z2317⟩,⟨Z3327,(R Z7217 u82 82),Z3327,Z3327⟩⟩,⟨⟨(R u88 Z382 88),(R Z4856 u120 120),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1350,(R Z5719 u38 38),Z1350,Z1350⟩,⟨(R u49 Z2515 49),Z6676,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3589,(R Z7348 u94 94),Z3589,Z3589⟩⟩,⟨⟨(R u15 Z621 15),(R (R (R Z5038 u42 42) u76 76) u106 106),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1628 u24 24),(R Z5964 u82 82),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2912,(R Z6838 u94 94),Z2912,Z2912⟩,⟨Z3828,Z7643,Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4228 u42 42) u84 84) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u79 Z793 79),(R (R (R Z5261 u42 42) u84 84) u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2002,(R Z6218 u82 82),Z2002,Z2002⟩,⟨Z3215,Z7106,Z3215,Z3215⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z4659 u42 42) u106 106),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u88 Z1159 88),(R (R Z5555 u26 26) u38 38),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2352,Z6488,Z2352,Z2352⟩,⟨Z3399,(R (R (R Z7241 u82 82) u94 94) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u65 Z441 65),(R Z4902 u120 120),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1390,Z5749,Z1390,Z1390⟩,⟨(R Z2619 u52 52),Z6736,(R Z2619 u52 52),(R Z2619 u52 52)⟩,⟨Z3639,Z7393,Z3639,Z3639⟩⟩,⟨⟨Z669,Z5091,Z669,Z669⟩,⟨Z1712,Z6008,Z1712,Z1712⟩,⟨Z2965,Z6885,Z2965,Z2965⟩,⟨Z3874,(R Z7671 u104 104),Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4410 u26 26) u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z917,(R (R (R (R Z5295 u42 42) u84 84) u106 106) u120 120),Z917,Z917⟩,⟨(R Z2105 u42 42),Z6264,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3251 127),(R Z7124 u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u86 Z292 86),(R (R (R Z4744 u42 42) u76 76) u106 106),(R u86 Z292 86),(R u86 Z292 86)⟩,⟨(R Z1259 u26 26),Z5597,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2396 u106 106),Z6548,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨Z3463,(R (R Z7274 u82 82) u104 104),Z3463,Z3463⟩⟩,⟨⟨Z502,(R (R Z4963 u76 76) u120 120),Z502,Z502⟩,⟨Z1452,(R (R Z5817 u42 42) u106 106),Z1452,Z1452⟩,⟨Z2750,(R Z6768 u94 94),Z2750,Z2750⟩,⟨Z3694,(R Z7469 u104 104),Z3694,Z3694⟩⟩,⟨⟨Z704,Z5134,Z704,Z704⟩,⟨(R u100 Z1800 100),Z6056,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z3037 63),Z6920,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3978,(R Z7701 u94 94),Z3978,Z3978⟩⟩⟩,⟨⟨⟨Z139,Z4498,Z139,Z139⟩,⟨Z984,(R (R (R Z5474 u38 38) u42 42) u106 106),Z984,Z984⟩,⟨Z2214,Z6312,Z2214,Z2214⟩,⟨(R u63 Z3272 63),Z7172,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4806 u42 42) u106 106),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1286,Z5655,Z1286,Z1286⟩,⟨Z2467,Z6610,Z2467,Z2467⟩,⟨Z3522,(R Z7325 u104 104),Z3522,Z3522⟩⟩,⟨⟨(R u79 Z557 79),(R Z5001 u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1516,(R (R Z5843 u42 42) u106 106),Z1516,Z1516⟩,⟨(R u63 Z2815 63),Z6819,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3759,Z7611,Z3759,Z3759⟩⟩,⟨⟨(R u15 Z735 15),(R (R (R Z5175 u42 42) u106 106) u120 120),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1899,Z6130,Z1899,Z1899⟩,⟨(R u124 (R u116 Z3117 116) 124),(R (R Z6985 u94 94) u104 104),(R u124 (R u116 Z3117 116) 124),(R u124 (R u116 Z3117 116) 124)⟩,⟨(R Z4070 u76 76),(R Z7750 u104 104),(R Z4070 u76 76),(R Z4070 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4158,(R Z7823 u104 104),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),(R (R Z5234 u26 26) u84 84),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1968,(R Z6194 u82 82),Z1968,Z1968⟩,⟨Z3192,(R Z7057 u94 94),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z225 65),(R Z4618 u38 38),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z5528 u26 26),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨Z2327,Z6448,Z2327,Z2327⟩,⟨Z3355,(R Z7228 u82 82),Z3355,Z3355⟩⟩,⟨⟨(R u88 Z396 88),(R (R Z4876 u42 42) u106 106),(R u88 Z396 88),(R u88 Z396 88)⟩,⟨Z1362,Z5728,Z1362,Z1362⟩,⟨(R u113 Z2535 113),Z6688,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3613,(R Z7355 u104 104),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z633 15),(R (R Z5051 u76 76) u120 120),(R u15 Z633 15),(R u15 Z633 15)⟩,⟨(R u88 Z1649 88),Z5982,(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u49 Z2930 49),Z6847,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3832,Z7647,Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4242 u84 84) u120 120),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z821 1) 49),(R (R (R (R Z5278 u38 38) u42 42) u84 84) u106 106),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z2025 u104 104),(R Z6230 u82 82),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R Z3225 u94 94),Z7110,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨Z275,(R (R (R Z4663 u42 42) u106 106) u120 120),Z275,Z275⟩,⟨Z1168,(R Z5562 u26 26),Z1168,Z1168⟩,⟨(R (R Z2374 u38 38) u42 42),(R Z6496 u94 94),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,⟨Z3418,(R (R Z7246 u82 82) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R u65 Z450 65),(R Z4917 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1399,(R Z5792 u38 38),Z1399,Z1399⟩,⟨(R u49 Z2713 49),Z6744,(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3645,Z7422,Z3645,Z3645⟩⟩,⟨⟨Z685,(R Z5104 u26 26),Z685,Z685⟩,⟨(R (R Z1736 u36 36) u42 42),Z6016,(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R (R (R Z2989 u26 26) u42 42) u60 60),(R Z6894 u104 104),(R (R (R Z2989 u26 26) u42 42) u60 60),(R (R (R Z2989 u26 26) u42 42) u60 60)⟩,⟨Z3880,Z7680,Z3880,Z3880⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4426,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z934,(R Z5309 u84 84),Z934,Z934⟩,⟨Z2125,Z6272,Z2125,Z2125⟩,⟨(R u127 Z3255 127),Z7132,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z302 15),Z4756,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1264,Z5607,Z1264,Z1264⟩,⟨(R Z2400 u106 106),Z6556,(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨Z3488,(R Z7289 u82 82),Z3488,Z3488⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R (R (R Z4972 u26 26) u42 42) u76 76) u106 106),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨Z1470,(R (R Z5822 u42 42) u106 106),Z1470,Z1470⟩,⟨(R Z2775 u22 22),Z6781,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3706,(R Z7567 u94 94),Z3706,Z3706⟩⟩,⟨⟨Z712,Z5143,Z712,Z712⟩,⟨(R u100 Z1848 100),Z6078,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u127 Z3056 127),Z6928,(R u127 Z3056 127),(R u127 Z3056 127)⟩,⟨Z4002,(R (R Z7713 u94 94) u104 104),Z4002,Z4002⟩⟩⟩,⟨⟨⟨Z158,Z4522,Z158,Z158⟩,⟨Z1023,Z5484,Z1023,Z1023⟩,⟨Z2238,Z6336,Z2238,Z2238⟩,⟨(R u127 Z3293 127),(R (R Z7177 u82 82) u94 94),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z349,(R (R (R Z4819 u26 26) u42 42) u106 106),Z349,Z349⟩,⟨Z1324,Z5662,Z1324,Z1324⟩,⟨Z2478,(R Z6632 u104 104),Z2478,Z2478⟩,⟨Z3540,(R Z7332 u94 94),Z3540,Z3540⟩⟩,⟨⟨Z579,(R Z5007 u76 76),Z579,Z579⟩,⟨Z1553,(R (R Z5849 u42 42) u106 106),Z1553,Z1553⟩,⟨(R u63 Z2826 63),Z6823,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3763,Z7623,Z3763,Z3763⟩⟩,⟨⟨(R u79 Z744 79),Z5189,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1906,Z6150,Z1906,Z1906⟩,⟨(R u63 Z3128 63),Z6996,(R u63 Z3128 63),(R u63 Z3128 63)⟩,⟨(R Z4092 u76 76),Z7758,(R Z4092 u76 76),(R Z4092 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4178 u120 120),(R Z7832 u104 104),(R u65 Z25 65)⟩,⟨(R u15 Z765 15),(R Z5246 u84 84),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R Z1972 u104 104),(R Z6202 u82 82),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨Z3197,Z7067,Z3197,Z3197⟩⟩,⟨⟨(R u65 Z237 65),Z4636,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1141,(R Z5534 u26 26),Z1141,Z1141⟩,⟨Z2338,Z6460,Z2338,Z2338⟩,⟨Z3373,(R Z7232 u82 82),Z3373,Z3373⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4883 u42 42) u106 106),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1370,(R (R Z5733 u42 42) u106 106),Z1370,Z1370⟩,⟨(R (R (R u113 Z2540 113) u114 114) u115 115),Z6713,(R (R (R u113 Z2540 113) u114 114) u115 115),(R (R (R u113 Z2540 113) u114 114) u115 115)⟩,⟨Z3617,Z7361,Z3617,Z3617⟩⟩,⟨⟨(R u79 Z646 79),(R Z5061 u84 84),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5992,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2946 113),(R Z6863 u104 104),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3847,(R Z7653 u104 104),Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4343 u42 42) u106 106),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z5285 u42 42) u84 84) u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2038,Z6244,Z2038,Z2038⟩,⟨(R Z3229 u94 94),Z7114,(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨Z282,Z4690,Z282,Z282⟩,⟨(R u88 Z1216 88),(R (R (R Z5568 u26 26) u42 42) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2382,(R Z6530 u94 94),Z2382,Z2382⟩,⟨Z3437,(R Z7255 u82 82),Z3437,Z3437⟩⟩,⟨⟨Z460,(R (R (R Z4928 u38 38) u76 76) u84 84),Z460,Z460⟩,⟨(R (R Z1416 u26 26) u60 60),(R (R (R (R Z5799 u38 38) u42 42) u106 106) u120 120),(R (R Z1416 u26 26) u60 60),(R (R Z1416 u26 26) u60 60)⟩,⟨(R u113 Z2731 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3663,Z7429,Z3663,Z3663⟩⟩,⟨⟨Z691,(R Z5110 u26 26),Z691,Z691⟩,⟨Z1765,Z6028,Z1765,Z1765⟩,⟨(R u124 Z2995 124),(R (R Z6906 u82 82) u94 94),(R u124 Z2995 124),(R u124 Z2995 124)⟩,⟨Z3886,(R Z7688 u94 94),Z3886,Z3886⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4454,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z960,(R (R (R Z5424 u26 26) u42 42) u106 106),Z960,Z960⟩,⟨(R Z2133 u106 106),Z6280,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3259 127),Z7151,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z314 15),(R (R Z4770 u26 26) u84 84),(R u15 Z314 15),(R u15 Z314 15)⟩,⟨Z1271,(R (R Z5632 u42 42) u106 106),Z1271,Z1271⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6568,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3495,Z7297,Z3495,Z3495⟩⟩,⟨⟨(R u15 Z518 15),(R Z4980 u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1494 u94 94),Z5828,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u86 Z2788 86),Z6789,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3735,(R (R Z7581 u94 94) u104 104),Z3735,Z3735⟩⟩,⟨⟨(R Z720 u94 94),(R Z5160 u38 38),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6088,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u124 Z3101 124),Z6970,(R u124 Z3101 124),(R u124 Z3101 124)⟩,⟨(R (R Z4022 u42 42) u106 106),(R Z7723 u94 94),(R (R Z4022 u42 42) u106 106),(R (R Z4022 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),(R (R Z4528 u42 42) u106 106),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1045 u22 22),(R (R (R Z5491 u42 42) u106 106) u120 120),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2249,(R Z6406 u94 94),Z2249,Z2249⟩,⟨(R u127 Z3300 127),(R Z7183 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z360,(R (R Z4831 u42 42) u106 106),Z360,Z360⟩,⟨(R Z1337 u94 94),(R (R Z5689 u42 42) u106 106),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2503,(R Z6652 u104 104),Z2503,Z2503⟩,⟨Z3557,Z7337,Z3557,Z3557⟩⟩,⟨⟨Z586,(R (R Z5021 u38 38) u76 76),Z586,Z586⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5867 u120 120),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2855 u115 115) u120 120),Z6828,(R (R Z2855 u115 115) u120 120),(R (R Z2855 u115 115) u120 120)⟩,⟨Z3792,(R Z7633 u94 94),Z3792,Z3792⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5213 u38 38) u84 84),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1918,Z6167,Z1918,Z1918⟩,⟨(R u127 Z3152 127),(R Z7016 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩,⟨(R Z4108 u76 76),Z7764,(R Z4108 u76 76),(R Z4108 u76 76)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4133 u26 26),(R Z7798 u104 104),(R u1 Z6 1)⟩,⟨(R u79 Z753 79),(R (R Z5224 u26 26) u84 84),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1955,(R Z6176 u82 82),Z1955,Z1955⟩,⟨(R u127 Z3164 127),Z7027,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z194,Z4550,Z194,Z194⟩,⟨(R u86 Z1053 86),(R Z5510 u26 26),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R u124 (R u100 Z2285 100) 124),Z6420,(R u124 (R u100 Z2285 100) 124),(R u124 (R u100 Z2285 100) 124)⟩,⟨Z3324,(R (R Z7191 u82 82) u94 94),Z3324,Z3324⟩⟩,⟨⟨(R Z378 u24 24),(R (R Z4852 u42 42) u106 106),(R Z378 u24 24),(R Z378 u24 24)⟩,⟨Z1343,(R Z5706 u120 120),Z1343,Z1343⟩,⟨(R u49 Z2511 49),Z6670,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3575,(R Z7344 u94 94),Z3575,Z3575⟩⟩,⟨⟨Z591,(R Z5032 u76 76),Z591,Z591⟩,⟨Z1606,Z5958,Z1606,Z1606⟩,⟨(R Z2883 u24 24),(R Z6834 u94 94),(R Z2883 u24 24),(R Z2883 u24 24)⟩,⟨Z3823,(R Z7638 u94 94),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4218 u38 38) u84 84),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u79 Z787 79),(R Z5257 u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1978,(R Z6212 u82 82),Z1978,Z1978⟩,⟨Z3203,Z7095,Z3203,Z3203⟩⟩,⟨⟨Z249,(R (R Z4654 u42 42) u106 106),Z249,Z249⟩,⟨(R Z1154 u24 24),(R (R Z5551 u26 26) u38 38),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2347,Z6474,Z2347,Z2347⟩,⟨Z3394,(R (R Z7238 u82 82) u94 94),Z3394,Z3394⟩⟩,⟨⟨(R u65 Z434 65),(R Z4891 u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,Z5743,Z1387,Z1387⟩,⟨(R u49 Z2550 49),(R Z6724 u104 104),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3633,(R Z7381 u104 104),Z3633,Z3633⟩⟩,⟨⟨(R u79 Z658 79),(R Z5072 u84 84),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6002 u104 104),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2956 113),Z6870,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3866,(R Z7667 u104 104),Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4386 u26 26) u38 38),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z886 u22 22) u26 26),(R (R (R Z5292 u42 42) u84 84) u106 106),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2083,Z6256,Z2083,Z2083⟩,⟨(R u127 Z3248 127),(R Z7120 u94 94),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z288,(R Z4733 u76 76),Z288,Z288⟩,⟨Z1248,(R Z5583 u26 26),Z1248,Z1248⟩,⟨Z2390,Z6540,Z2390,Z2390⟩,⟨Z3456,(R Z7267 u82 82),Z3456,Z3456⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z4955 u76 76),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R u124 Z1433 124),(R Z5810 u38 38),(R u124 Z1433 124),(R u124 Z1433 124)⟩,⟨(R u113 Z2743 113),(R Z6762 u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3684,(R Z7443 u94 94),Z3684,Z3684⟩⟩,⟨⟨Z696,Z5123,Z696,Z696⟩,⟨(R Z1789 u36 36),Z6042,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u63 Z3031 63),(R Z6916 u82 82),(R u63 Z3031 63),(R u63 Z3031 63)⟩,⟨(R Z3939 u38 38),(R Z7695 u94 94),(R Z3939 u38 38),(R Z3939 u38 38)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4482,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z972,(R (R Z5457 u42 42) u106 106),Z972,Z972⟩,⟨Z2197,(R Z6306 u94 94),Z2197,Z2197⟩,⟨(R u63 Z3266 63),Z7162,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4780 u84 84),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1282,Z5639,Z1282,Z1282⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6588,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3512,(R Z7321 u94 94),Z3512,Z3512⟩⟩,⟨⟨(R u79 Z551 79),(R Z4991 u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1503,(R (R Z5839 u42 42) u106 106),Z1503,Z1503⟩,⟨(R u63 Z2808 63),Z6814,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3749,Z7596,Z3749,Z3749⟩⟩,⟨⟨(R u15 Z727 15),(R (R Z5172 u42 42) u106 106),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,Z6106,Z1871,Z1871⟩,⟨(R u124 (R u116 Z3112 116) 124),Z6978,(R u124 (R u116 Z3112 116) 124),(R u124 (R u116 Z3112 116) 124)⟩,⟨(R Z4050 u76 76),Z7743,(R Z4050 u76 76),(R Z4050 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4142,Z7808,(R u1 Z18 1)⟩,⟨Z758,(R (R Z5229 u26 26) u84 84),Z758,Z758⟩,⟨Z1959,(R Z6188 u82 82),Z1959,Z1959⟩,⟨Z3177,(R (R Z7046 u82 82) u104 104),Z3177,Z3177⟩⟩,⟨⟨(R u1 Z211 1),(R (R (R Z4596 u38 38) u42 42) u106 106),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1064,(R Z5521 u26 26),Z1064,Z1064⟩,⟨Z2318,Z6436,Z2318,Z2318⟩,⟨Z3351,(R (R Z7220 u82 82) u104 104),Z3351,Z3351⟩⟩,⟨⟨(R u88 Z385 88),Z4858,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1355,(R Z5721 u38 38),Z1355,Z1355⟩,⟨(R u49 Z2518 49),Z6682,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3591,(R Z7349 u94 94),Z3591,Z3591⟩⟩,⟨⟨(R u15 Z622 15),(R (R (R (R Z5039 u42 42) u76 76) u106 106) u120 120),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1629,Z5966,Z1629,Z1629⟩,⟨(R u49 Z2920 49),(R Z6841 u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3829,Z7644,Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z35,(R Z4234 u84 84),Z35,Z35⟩,⟨(R u79 Z794 79),(R Z5264 u84 84),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2015,(R Z6220 u82 82),Z2015,Z2015⟩,⟨Z3217,(R Z7107 u94 94),Z3217,Z3217⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4660 u42 42) u106 106),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u88 Z1161 88),(R (R (R Z5556 u26 26) u38 38) u120 120),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2358,Z6490,Z2358,Z2358⟩,⟨Z3412,(R (R Z7242 u82 82) u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u65 Z446 65),(R Z4909 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1392,(R Z5751 u120 120),Z1392,Z1392⟩,⟨Z2700,(R Z6737 u94 94),Z2700,Z2700⟩,⟨Z3641,Z7394,Z3641,Z3641⟩⟩,⟨⟨Z671,(R (R Z5095 u42 42) u106 106),Z671,Z671⟩,⟨(R (R (R Z1733 u36 36) u38 38) u42 42),Z6010,(R (R (R Z1733 u36 36) u38 38) u42 42),(R (R (R Z1733 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2986 u42 42) u60 60),Z6889,(R (R Z2986 u42 42) u60 60),(R (R Z2986 u42 42) u60 60)⟩,⟨Z3875,(R Z7672 u104 104),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4418 u26 26),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,(R (R (R Z5297 u42 42) u84 84) u106 106),Z922,Z922⟩,⟨(R Z2107 u42 42),(R Z6266 u104 104),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3252 127),(R Z7126 u94 94),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u86 Z293 86),(R Z4747 u76 76),(R u86 Z293 86),(R u86 Z293 86)⟩,⟨(R Z1260 u26 26),(R Z5599 u38 38),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2397 u106 106),Z6550,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨Z3464,(R (R Z7276 u82 82) u104 104),Z3464,Z3464⟩⟩,⟨⟨(R Z506 u76 76),(R (R Z4966 u26 26) u76 76),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1464,(R (R Z5818 u42 42) u106 106),Z1464,Z1464⟩,⟨Z2753,(R Z6772 u104 104),Z2753,Z2753⟩,⟨Z3697,(R Z7470 u104 104),Z3697,Z3697⟩⟩,⟨⟨Z706,(R Z5135 u120 120),Z706,Z706⟩,⟨(R Z1817 u115 115),(R Z6058 u94 94),(R Z1817 u115 115),(R Z1817 u115 115)⟩,⟨(R u127 (R u124 Z3045 124) 127),(R Z6921 u94 94),(R u127 (R u124 Z3045 124) 127),(R u127 (R u124 Z3045 124) 127)⟩,⟨(R Z3982 u84 84),(R (R Z7705 u94 94) u104 104),(R Z3982 u84 84),(R Z3982 u84 84)⟩⟩⟩,⟨⟨⟨Z141,(R Z4502 u120 120),Z141,Z141⟩,⟨(R (R Z992 u24 24) u52 52),(R Z5477 u38 38),(R (R Z992 u24 24) u52 52),(R (R Z992 u24 24) u52 52)⟩,⟨Z2217,Z6328,Z2217,Z2217⟩,⟨(R u63 Z3273 63),(R Z7173 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4814 u26 26),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1287,(R (R Z5656 u42 42) u106 106),Z1287,Z1287⟩,⟨Z2472,Z6612,Z2472,Z2472⟩,⟨Z3524,Z7328,Z3524,Z3524⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z5003 u38 38) u76 76),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R Z1521 u22 22) u26 26),(R (R (R Z5844 u42 42) u106 106) u120 120),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u63 Z2821 63),Z6820,(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3760,(R Z7613 u104 104),Z3760,Z3760⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5177 u42 42) u106 106),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1900,Z6132,Z1900,Z1900⟩,⟨(R u124 Z3120 124),(R Z6987 u94 94),(R u124 Z3120 124),(R u124 Z3120 124)⟩,⟨(R Z4074 u76 76),(R Z7752 u104 104),(R Z4074 u76 76),(R Z4074 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4162 u42 42) u106 106),(R Z7826 u104 104),(R u65 Z22 65)⟩,⟨(R u15 Z762 15),(R Z5235 u84 84),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1969,(R Z6196 u82 82),Z1969,Z1969⟩,⟨Z3194,(R Z7061 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u65 Z226 65),Z4633,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R (R Z5529 u26 26) u120 120),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨Z2328,(R Z6450 u94 94),Z2328,Z2328⟩,⟨Z3357,(R Z7229 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R Z401 u104 104),Z4877,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1364,(R Z5729 u120 120),Z1364,Z1364⟩,⟨(R u113 Z2536 113),Z6696,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3614,Z7357,Z3614,Z3614⟩⟩,⟨⟨(R u15 Z634 15),(R Z5053 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u88 Z1650 88),Z5984,(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u49 Z2932 49),(R Z6849 u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3842,Z7648,Z3842,Z3842⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4250 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z5279 u38 38) u84 84),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z2027 u104 104),(R Z6232 u82 82),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R Z3226 u94 94),(R Z7111 u104 104),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u86 Z276 86),(R (R (R Z4664 u42 42) u106 106) u120 120),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1181,(R (R Z5563 u26 26) u120 120),Z1181,Z1181⟩,⟨Z2376,(R Z6512 u94 94),Z2376,Z2376⟩,⟨Z3420,(R (R Z7247 u82 82) u94 94),Z3420,Z3420⟩⟩,⟨⟨(R u65 Z452 65),(R Z4920 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1400,(R (R (R Z5796 u38 38) u42 42) u106 106),Z1400,Z1400⟩,⟨(R u49 Z2718 49),Z6747,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3647,(R Z7423 u94 94),Z3647,Z3647⟩⟩,⟨⟨Z688,(R (R Z5106 u26 26) u38 38),Z688,Z688⟩,⟨(R (R Z1737 u38 38) u42 42),Z6022,(R (R Z1737 u38 38) u42 42),(R (R Z1737 u38 38) u42 42)⟩,⟨(R (R Z2990 u26 26) u42 42),Z6900,(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩,⟨Z3881,Z7681,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4434 u38 38),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z935,(R Z5419 u26 26),Z935,Z935⟩,⟨Z2128,Z6274,Z2128,Z2128⟩,⟨(R u127 Z3256 127),Z7136,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4757,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1265,(R Z5617 u38 38),Z1265,Z1265⟩,⟨Z2401,Z6562,Z2401,Z2401⟩,⟨Z3489,(R Z7292 u82 82),Z3489,Z3489⟩⟩,⟨⟨(R Z510 u106 106),(R (R Z4975 u26 26) u76 76),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨Z1471,Z5824,Z1471,Z1471⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6782 u94 94),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3719,Z7568,Z3719,Z3719⟩⟩,⟨⟨Z715,Z5144,Z715,Z715⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6080,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u127 Z3057 127),Z6931,(R u127 Z3057 127),(R u127 Z3057 127)⟩,⟨Z4006,(R (R Z7714 u94 94) u104 104),Z4006,Z4006⟩⟩⟩,⟨⟨⟨Z162,Z4524,Z162,Z162⟩,⟨Z1037,(R (R Z5488 u42 42) u106 106),Z1037,Z1037⟩,⟨Z2240,Z6348,Z2240,Z2240⟩,⟨(R u127 Z3294 127),(R Z7178 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z353,(R Z4822 u26 26),Z353,Z353⟩,⟨Z1330,(R (R (R Z5673 u38 38) u42 42) u106 106),Z1330,Z1330⟩,⟨Z2479,(R Z6634 u104 104),Z2479,Z2479⟩,⟨Z3542,Z7333,Z3542,Z3542⟩⟩,⟨⟨Z580,(R Z5008 u76 76),Z580,Z580⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R (R Z5851 u42 42) u106 106) u120 120),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u127 Z2846 127),Z6824,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3764,Z7626,Z3764,Z3764⟩⟩,⟨⟨(R u79 Z745 79),(R Z5191 u120 120),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1907,Z6156,Z1907,Z1907⟩,⟨(R u63 Z3137 63),Z6997,(R u63 Z3137 63),(R u63 Z3137 63)⟩,⟨(R (R (R Z4096 u42 42) u76 76) u106 106),Z7759,(R (R (R Z4096 u42 42) u76 76) u106 106),(R (R (R Z4096 u42 42) u76 76) u106 106)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4186,Z7833,(R u65 Z26 65)⟩,⟨(R u15 Z766 15),(R Z5247 u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1973 u104 104),(R Z6204 u82 82),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨Z3198,Z7070,Z3198,Z3198⟩⟩,⟨⟨(R u65 Z238 65),(R Z4638 u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1142,(R (R (R Z5535 u26 26) u42 42) u106 106),Z1142,Z1142⟩,⟨Z2342,Z6462,Z2342,Z2342⟩,⟨Z3375,(R Z7233 u82 82),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z4884 u42 42) u106 106),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1371,(R (R Z5734 u42 42) u106 106),Z1371,Z1371⟩,⟨(R u49 Z2546 49),(R Z6714 u82 82),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3618,(R Z7363 u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u79 Z647 79),(R Z5062 u84 84),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5994,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2947 113),(R Z6864 u104 104),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3848,Z7654,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4356,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5287 u84 84),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2039,Z6246,Z2039,Z2039⟩,⟨(R u63 Z3234 63),Z7116,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u86 Z283 86),Z4706,(R u86 Z283 86),(R u86 Z283 86)⟩,⟨(R u88 (R u86 Z1222 86) 88),(R (R (R (R Z5569 u26 26) u42 42) u106 106) u120 120),(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨Z2383,(R Z6532 u94 94),Z2383,Z2383⟩,⟨Z3439,(R Z7256 u82 82),Z3439,Z3439⟩⟩,⟨⟨Z470,(R (R Z4929 u76 76) u84 84),Z470,Z470⟩,⟨(R (R Z1418 u26 26) u60 60),(R (R (R Z5801 u38 38) u42 42) u106 106),(R (R Z1418 u26 26) u60 60),(R (R Z1418 u26 26) u60 60)⟩,⟨(R u113 Z2732 113),(R Z6754 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3665,(R Z7434 u94 94),Z3665,Z3665⟩⟩,⟨⟨Z692,(R Z5111 u26 26),Z692,Z692⟩,⟨Z1785,Z6030,Z1785,Z1785⟩,⟨Z2998,(R Z6907 u82 82),Z2998,Z2998⟩,⟨Z3895,(R Z7689 u94 94),Z3895,Z3895⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4458 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z964 u84 84),(R Z5430 u26 26),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z2134 u106 106),Z6286,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3260 127),(R Z7153 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z317 15),(R Z4772 u84 84),(R u15 Z317 15),(R u15 Z317 15)⟩,⟨Z1273,(R (R Z5633 u42 42) u106 106),Z1273,Z1273⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6572,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3496,Z7299,Z3496,Z3496⟩⟩,⟨⟨(R u15 Z519 15),(R (R (R Z4984 u42 42) u76 76) u106 106),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1495 u94 94),(R Z5832 u120 120),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u86 Z2789 86),Z6806,(R u86 Z2789 86),(R u86 Z2789 86)⟩,⟨Z3738,(R Z7586 u94 94),Z3738,Z3738⟩⟩,⟨⟨(R Z721 u94 94),(R Z5161 u38 38),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨(R u100 Z1859 100),Z6098,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u124 (R u116 Z3105 116) 124),(R Z6971 u94 94),(R u124 (R u116 Z3105 116) 124),(R u124 (R u116 Z3105 116) 124)⟩,⟨(R (R Z4024 u42 42) u106 106),(R Z7726 u94 94),(R (R Z4024 u42 42) u106 106),(R (R Z4024 u42 42) u106 106)⟩⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4530,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R Z1046 u22 22),(R (R Z5493 u42 42) u106 106),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R (R Z2266 u36 36) u42 42) u60 60),(R Z6408 u94 94),(R (R (R Z2266 u36 36) u42 42) u60 60),(R (R (R Z2266 u36 36) u42 42) u60 60)⟩,⟨Z3317,(R Z7184 u82 82),Z3317,Z3317⟩⟩,⟨⟨Z366,Z4838,Z366,Z366⟩,⟨(R Z1338 u82 82),(R (R (R Z5690 u42 42) u106 106) u120 120),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R Z2504 u104 104),Z6654,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3559,Z7338,Z3559,Z3559⟩⟩,⟨⟨Z587,(R (R (R (R Z5022 u38 38) u42 42) u76 76) u106 106),Z587,Z587⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5870 u120 120),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2862,(R Z6829 u94 94),Z2862,Z2862⟩,⟨Z3810,(R Z7634 u94 94),Z3810,Z3810⟩⟩,⟨⟨(R u79 Z749 79),(R (R (R Z5215 u42 42) u84 84) u106 106),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1919,Z6168,Z1919,Z1919⟩,⟨(R u127 Z3153 127),(R Z7017 u104 104),(R u127 Z3153 127),(R u127 Z3153 127)⟩,⟨(R (R Z4110 u76 76) u120 120),Z7768,(R (R Z4110 u76 76) u120 120),(R (R Z4110 u76 76) u120 120)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4134 u26 26),(R Z7799 u104 104),(R u1 Z8 1)⟩,⟨(R u79 Z754 79),(R (R (R Z5226 u26 26) u38 38) u84 84),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1956,(R Z6182 u82 82),Z1956,Z1956⟩,⟨(R u127 Z3165 127),(R Z7037 u82 82),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u1 Z199 1),(R Z4590 u38 38),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u86 Z1057 86),(R (R Z5512 u26 26) u38 38),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2295,(R Z6424 u104 104),Z2295,Z2295⟩,⟨Z3325,(R (R Z7195 u82 82) u104 104),Z3325,Z3325⟩⟩,⟨⟨(R Z379 u24 24),Z4854,(R Z379 u24 24),(R Z379 u24 24)⟩,⟨Z1345,(R Z5717 u38 38),Z1345,Z1345⟩,⟨(R u49 Z2512 49),Z6672,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨Z3578,(R Z7345 u94 94),Z3578,Z3578⟩⟩,⟨⟨Z618,(R (R (R Z5036 u42 42) u76 76) u106 106),Z618,Z618⟩,⟨Z1619,Z5960,Z1619,Z1619⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6835 u94 94),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩,⟨Z3826,(R Z7639 u94 94),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4222 u84 84),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u79 Z788 79),(R (R Z5259 u38 38) u84 84),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1998,(R Z6214 u82 82),Z1998,Z1998⟩,⟨Z3209,(R Z7096 u94 94),Z3209,Z3209⟩⟩,⟨⟨Z258,(R (R Z4657 u42 42) u106 106),Z258,Z258⟩,⟨(R u88 Z1156 88),(R (R (R (R Z5552 u26 26) u38 38) u42 42) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2348,Z6476,Z2348,Z2348⟩,⟨Z3395,(R (R Z7239 u82 82) u94 94),Z3395,Z3395⟩⟩,⟨⟨(R u65 Z437 65),Z4894,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1388,(R Z5744 u120 120),Z1388,Z1388⟩,⟨(R u49 Z2551 49),Z6727,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3635,(R Z7382 u104 104),Z3635,Z3635⟩⟩,⟨⟨(R u79 Z659 79),(R Z5088 u26 26),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6004 u104 104),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2958 113),Z6874,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3868,(R Z7668 u104 104),Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4396 u26 26) u42 42) u106 106),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z887 u22 22),(R (R (R Z5293 u42 42) u84 84) u106 106),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2095,Z6258,Z2095,Z2095⟩,⟨(R u127 Z3249 127),(R (R Z7121 u94 94) u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u86 Z289 86),(R (R Z4734 u76 76) u84 84),(R u86 Z289 86),(R u86 Z289 86)⟩,⟨(R Z1256 u26 26),Z5587,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2394,(R Z6544 u104 104),Z2394,Z2394⟩,⟨Z3458,(R (R Z7272 u82 82) u104 104),Z3458,Z3458⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),(R (R (R Z4959 u42 42) u76 76) u106 106),(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R (R Z1441 u76 76) u84 84),(R (R Z5811 u38 38) u120 120),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u113 Z2744 113),(R Z6763 u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3686,(R Z7446 u104 104),Z3686,Z3686⟩⟩,⟨⟨Z697,Z5130,Z697,Z697⟩,⟨(R u100 Z1796 100),Z6050,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z3035 63),Z6917,(R u63 Z3035 63),(R u63 Z3035 63)⟩,⟨Z3959,(R Z7696 u94 94),Z3959,Z3959⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4486 u42 42) u106 106),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z973,Z5460,Z973,Z973⟩,⟨Z2198,(R Z6307 u94 94),Z2198,Z2198⟩,⟨(R u63 Z3267 63),Z7163,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4781 u84 84) u120 120),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1283,(R Z5640 u120 120),Z1283,Z1283⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,⟨Z3517,Z7322,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4995 u42 42) u76 76) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1504,(R (R (R Z5840 u42 42) u106 106) u120 120),Z1504,Z1504⟩,⟨(R u63 Z2811 63),Z6817,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3756,(R Z7598 u104 104),Z3756,Z3756⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5173 u42 42) u106 106),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1894 u38 38),Z6120,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u124 (R u116 Z3114 116) 124),Z6980,(R u124 (R u116 Z3114 116) 124),(R u124 (R u116 Z3114 116) 124)⟩,⟨(R Z4064 u76 76),(R Z7748 u104 104),(R Z4064 u76 76),(R Z4064 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4146,(R Z7818 u104 104),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),(R (R Z5231 u26 26) u84 84),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1960,(R (R Z6190 u82 82) u94 94),Z1960,Z1960⟩,⟨Z3186,(R Z7049 u82 82),Z3186,Z3186⟩⟩,⟨⟨(R u1 Z213 1),(R Z4606 u38 38),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1075,(R (R Z5523 u26 26) u38 38),Z1075,Z1075⟩,⟨Z2319,Z6444,Z2319,Z2319⟩,⟨Z3352,(R Z7226 u82 82),Z3352,Z3352⟩⟩,⟨⟨(R u88 Z391 88),(R Z4868 u38 38),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1356,(R (R Z5722 u38 38) u120 120),Z1356,Z1356⟩,⟨(R u49 Z2524 49),Z6684,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3595,(R Z7351 u94 94),Z3595,Z3595⟩⟩,⟨⟨(R u15 Z630 15),(R (R (R Z5041 u42 42) u76 76) u106 106),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R Z1630 u24 24),Z5968,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2921 49),Z6844,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3830,(R Z7645 u104 104),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4236 u84 84),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z810 u76 76),(R Z5267 u84 84),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2022,(R Z6226 u82 82),Z2022,Z2022⟩,⟨Z3220,Z7108,Z3220,Z3220⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R (R Z4661 u42 42) u106 106) u120 120),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u88 Z1162 88),(R (R Z5558 u26 26) u38 38),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2364,Z6492,Z2364,Z2364⟩,⟨Z3413,(R (R Z7243 u82 82) u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u65 Z447 65),(R Z4910 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1393,(R (R (R Z5789 u38 38) u42 42) u106 106),Z1393,Z1393⟩,⟨(R u49 Z2706 49),Z6738,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3642,(R Z7412 u94 94),Z3642,Z3642⟩⟩,⟨⟨Z676,(R Z5102 u26 26),Z676,Z676⟩,⟨(R (R (R Z1734 u36 36) u38 38) u42 42),Z6012,(R (R (R Z1734 u36 36) u38 38) u42 42),(R (R (R Z1734 u36 36) u38 38) u42 42)⟩,⟨(R (R Z2987 u26 26) u60 60),(R Z6890 u94 94),(R (R Z2987 u26 26) u60 60),(R (R Z2987 u26 26) u60 60)⟩,⟨Z3878,Z7676,Z3878,Z3878⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),(R Z4419 u26 26),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨Z923,(R Z5306 u84 84),Z923,Z923⟩,⟨(R Z2108 u42 42),(R Z6268 u104 104),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3253 127),(R Z7127 u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z295,(R Z4751 u84 84),Z295,Z295⟩,⟨Z1261,(R (R Z5601 u42 42) u106 106),Z1261,Z1261⟩,⟨Z2398,Z6552,Z2398,Z2398⟩,⟨Z3465,(R (R Z7277 u82 82) u104 104),Z3465,Z3465⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R (R Z4968 u26 26) u76 76),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨Z1465,(R (R Z5819 u42 42) u106 106),Z1465,Z1465⟩,⟨Z2755,Z6774,Z2755,Z2755⟩,⟨Z3703,(R Z7473 u104 104),Z3703,Z3703⟩⟩,⟨⟨Z708,Z5140,Z708,Z708⟩,⟨(R u100 Z1846 100),Z6062,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R u127 (R u124 Z3050 124) 127),Z6922,(R u127 (R u124 Z3050 124) 127),(R u127 (R u124 Z3050 124) 127)⟩,⟨(R Z3994 u26 26),(R Z7708 u94 94),(R Z3994 u26 26),(R Z3994 u26 26)⟩⟩⟩,⟨⟨⟨Z146,Z4510,Z146,Z146⟩,⟨(R (R Z995 u24 24) u52 52),(R (R Z5478 u38 38) u120 120),(R (R Z995 u24 24) u52 52),(R (R Z995 u24 24) u52 52)⟩,⟨Z2236,Z6330,Z2236,Z2236⟩,⟨(R u63 Z3274 63),(R Z7175 u82 82),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4817 u26 26) u38 38),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1317,Z5659,Z1317,Z1317⟩,⟨Z2475,Z6616,Z2475,Z2475⟩,⟨Z3536,Z7330,Z3536,Z3536⟩⟩,⟨⟨Z567,(R Z5004 u76 76),Z567,Z567⟩,⟨(R (R Z1522 u22 22) u26 26),(R (R Z5846 u42 42) u106 106),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u63 Z2823 63),Z6821,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3761,(R Z7616 u104 104),Z3761,Z3761⟩⟩,⟨⟨(R u79 Z742 79),(R Z5184 u120 120),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1901,(R Z6144 u104 104),Z1901,Z1901⟩,⟨Z3124,(R Z6988 u94 94),Z3124,Z3124⟩,⟨(R Z4078 u76 76),(R Z7753 u104 104),(R Z4078 u76 76),(R Z4078 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4170,(R Z7828 u104 104),(R u65 Z23 65)⟩,⟨(R u15 Z763 15),(R (R Z5238 u38 38) u84 84),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1970,(R Z6198 u82 82),Z1970,Z1970⟩,⟨Z3195,Z7064,Z3195,Z3195⟩⟩,⟨⟨(R u65 Z227 65),Z4634,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u94 94),(R Z5531 u26 26),(R (R u86 (R Z1127 u82 82) 86) u94 94),(R (R u86 (R Z1127 u82 82) 86) u94 94)⟩,⟨Z2329,Z6454,Z2329,Z2329⟩,⟨Z3359,(R Z7230 u82 82),Z3359,Z3359⟩⟩,⟨⟨Z406,Z4879,Z406,Z406⟩,⟨Z1366,Z5731,Z1366,Z1366⟩,⟨(R u113 Z2537 113),Z6700,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3615,Z7358,Z3615,Z3615⟩⟩,⟨⟨Z643,(R (R Z5059 u26 26) u84 84),Z643,Z643⟩,⟨(R Z1655 u94 94),(R Z5986 u94 94),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2940 113),(R Z6856 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3843,Z7650,Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4341 u42 42) u106 106),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z5281 u38 38) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z2028 u104 104),Z6234,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R Z3227 u94 94),Z7112,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨Z277,(R (R Z4670 u42 42) u106 106),Z277,Z277⟩,⟨(R u88 (R u86 Z1210 86) 88),(R (R (R Z5566 u26 26) u42 42) u106 106),(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2377,(R Z6514 u94 94),Z2377,Z2377⟩,⟨Z3434,(R (R Z7250 u82 82) u104 104),Z3434,Z3434⟩⟩,⟨⟨Z455,(R (R (R Z4923 u26 26) u76 76) u84 84),Z455,Z455⟩,⟨Z1402,(R (R (R Z5797 u38 38) u42 42) u106 106),Z1402,Z1402⟩,⟨(R u49 Z2719 49),(R Z6749 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3649,Z7424,Z3649,Z3649⟩⟩,⟨⟨Z689,(R Z5107 u26 26),Z689,Z689⟩,⟨(R u100 Z1751 100),Z6024,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R (R (R Z2991 u26 26) u42 42) u60 60),(R Z6901 u82 82),(R (R (R Z2991 u26 26) u42 42) u60 60),(R (R (R Z2991 u26 26) u42 42) u60 60)⟩,⟨Z3884,Z7683,Z3884,Z3884⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z4444 u42 42) u106 106),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z940,(R Z5420 u26 26),Z940,Z940⟩,⟨(R Z2130 u106 106),Z6276,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3257 127),(R Z7138 u104 104),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z4761 u42 42) u106 106),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1267,(R Z5621 u38 38),Z1267,Z1267⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6564,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3491,Z7294,Z3491,Z3491⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R Z4978 u26 26) u76 76),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨Z1490,(R Z5825 u120 120),Z1490,Z1490⟩,⟨(R (R Z2778 u22 22) u38 38),Z6783,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3726,Z7569,Z3726,Z3726⟩⟩,⟨⟨(R Z718 u94 94),(R Z5145 u120 120),(R Z718 u94 94),(R Z718 u94 94)⟩,⟨(R u100 Z1853 100),Z6082,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u127 Z3063 127),(R Z6935 u94 94),(R u127 Z3063 127),(R u127 Z3063 127)⟩,⟨(R Z4014 u38 38),(R (R Z7716 u94 94) u104 104),(R Z4014 u38 38),(R Z4014 u38 38)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R Z4525 u42 42) u106 106),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z1038,(R (R Z5489 u42 42) u106 106),Z1038,Z1038⟩,⟨Z2241,Z6402,Z2241,Z2241⟩,⟨(R u127 (R u124 Z3296 124) 127),(R Z7180 u82 82),(R u127 (R u124 Z3296 124) 127),(R u127 (R u124 Z3296 124) 127)⟩⟩,⟨⟨Z354,(R (R Z4823 u26 26) u120 120),Z354,Z354⟩,⟨(R (R Z1335 u82 82) u94 94),Z5686,(R (R Z1335 u82 82) u94 94),(R (R Z1335 u82 82) u94 94)⟩,⟨(R Z2501 u104 104),(R Z6636 u104 104),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3543,Z7334,Z3543,Z3543⟩⟩,⟨⟨Z581,(R (R Z5009 u76 76) u120 120),Z581,Z581⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5857 u120 120),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u127 Z2847 127),Z6825,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3765,Z7629,Z3765,Z3765⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z5208 u26 26) u84 84),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1911,Z6165,Z1911,Z1911⟩,⟨(R u63 Z3140 63),Z7000,(R u63 Z3140 63),(R u63 Z3140 63)⟩,⟨(R Z4102 u76 76),Z7761,(R Z4102 u76 76),(R Z4102 u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4198 u26 26) u84 84),Z7844,(R u65 Z27 65)⟩,⟨(R u15 Z767 15),(R (R (R Z5251 u42 42) u84 84) u106 106),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z1974 u104 104),(R (R Z6206 u82 82) u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨Z3199,(R Z7071 u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u65 Z239 65),(R Z4640 u120 120),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1145,(R Z5538 u26 26),Z1145,Z1145⟩,⟨Z2343,Z6464,Z2343,Z2343⟩,⟨Z3378,(R Z7234 u82 82),Z3378,Z3378⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z4885 u42 42) u106 106),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1375,(R (R (R Z5735 u42 42) u106 106) u120 120),Z1375,Z1375⟩,⟨(R u49 Z2547 49),Z6719,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3619,Z7375,Z3619,Z3619⟩⟩,⟨⟨(R u79 Z648 79),(R Z5065 u84 84),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5996,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2952 113),(R Z6865 u104 104),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3849,Z7655,Z3849,Z3849⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4370 u26 26),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z5288 u84 84),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2040,Z6248,Z2040,Z2040⟩,⟨(R u63 Z3238 63),Z7117,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z284,(R Z4710 u120 120),Z284,Z284⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R (R Z5571 u26 26) u42 42) u106 106),(R (R u88 (R Z1233 u84 84) 88) u120 120),(R (R u88 (R Z1233 u84 84) 88) u120 120)⟩,⟨Z2384,Z6534,Z2384,Z2384⟩,⟨Z3446,(R (R Z7258 u82 82) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R Z480 u26 26),(R (R (R (R Z4930 u42 42) u76 76) u84 84) u106 106),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1421,(R Z5803 u38 38),Z1421,Z1421⟩,⟨(R u113 Z2733 113),(R (R Z6757 u82 82) u104 104),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3668,(R Z7436 u94 94),Z3668,Z3668⟩⟩,⟨⟨Z693,(R (R Z5112 u26 26) u120 120),Z693,Z693⟩,⟨(R Z1786 u36 36),(R Z6034 u82 82),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u124 Z3004 124),(R (R Z6910 u82 82) u104 104),(R u124 Z3004 124),(R u124 Z3004 124)⟩,⟨Z3903,(R (R Z7690 u94 94) u104 104),Z3903,Z3903⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4466,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R Z965 u84 84) u115 115),(R (R Z5436 u42 42) u106 106),(R (R Z965 u84 84) u115 115),(R (R Z965 u84 84) u115 115)⟩,⟨Z2135,Z6290,Z2135,Z2135⟩,⟨(R u127 Z3261 127),(R Z7154 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4775 u38 38) u84 84),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1274,(R (R Z5634 u42 42) u106 106),Z1274,Z1274⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6576 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3498,Z7301,Z3498,Z3498⟩⟩,⟨⟨(R u15 Z524 15),(R Z4987 u76 76),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1496 u94 94),Z5834,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u86 Z2799 86),(R Z6807 u94 94),(R u86 Z2799 86),(R u86 Z2799 86)⟩,⟨Z3739,(R Z7587 u94 94),Z3739,Z3739⟩⟩,⟨⟨(R Z722 u94 94),(R Z5164 u38 38),(R Z722 u94 94),(R Z722 u94 94)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6100,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u124 (R u116 Z3106 116) 124),Z6972,(R u124 (R u116 Z3106 116) 124),(R u124 (R u116 Z3106 116) 124)⟩,⟨Z4034,(R Z7728 u94 94),Z4034,Z4034⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z4534,(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1048 u22 22),Z5495,(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R u100 Z2273 100),Z6410,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨Z3318,(R Z7186 u82 82),Z3318,Z3318⟩⟩,⟨⟨(R Z374 u24 24),(R (R Z4842 u42 42) u106 106),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R (R Z1339 u82 82) u94 94),(R (R Z5692 u42 42) u106 106),(R (R Z1339 u82 82) u94 94),(R (R Z1339 u82 82) u94 94)⟩,⟨(R Z2505 u104 104),Z6656,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3560,Z7339,Z3560,Z3560⟩⟩,⟨⟨Z588,(R (R Z5025 u38 38) u76 76),Z588,Z588⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5891,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2873,(R Z6831 u94 94),Z2873,Z2873⟩,⟨Z3813,(R Z7635 u94 94),Z3813,Z3813⟩⟩,⟨⟨(R u79 Z750 79),(R Z5221 u84 84),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1920,(R Z6170 u82 82),Z1920,Z1920⟩,⟨(R u127 Z3154 127),(R Z7018 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩,⟨(R (R Z4112 u76 76) u120 120),(R Z7780 u104 104),(R (R Z4112 u76 76) u120 120),(R (R Z4112 u76 76) u120 120)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29421 ok29421)
