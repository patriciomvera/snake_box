import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s37802 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211529) (lf 103364025614356) (lf 57349)) (node (lf 8191210140627507527822) (lf 1080973874818842696) (lf 134156257230956) (lf 8191210140627507527822)) (node (lf 127008023060679) (lf 1008901980485484590) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282160193960349040712) (lf 1062954527366152242) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 9740205143287027277830) (lf 3227973) (lf 7453367401470543560740) (lf 9740205143287027277830)) (node (lf 1053944579064422562) (lf 9297942718657935556624) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8781650092016033906830) (lf 1008926169741606964) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1974385) (lf 7305541231908302716936) (lf 1974385) (lf 1974385))) (node (node (lf 10035172900632860393480) (lf 3539313) (lf 8707755008982864412714) (lf 10035172900632860393480)) (node (lf 64325255864357) (lf 9150368770466037219352) (lf 64325255864357) (lf 64325255864357)) (node (lf 104576584825608357357961242) (lf 9150593976835685220424) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16577880247) (lf 6051198665889813790732) (lf 16577880247) (lf 16577880247))) (node (node (lf 13745439023113) (lf 5100822556) (lf 108864268189756) (lf 13745439023113)) (node (lf 4094124085) (lf 100059182432284) (lf 4094124085) (lf 4094124085)) (node (lf 942187) (lf 882810539452432392) (lf 942187) (lf 942187)) (node (lf 141304224653533) (lf 8117414146134136815628) (lf 141304224653533) (lf 141304224653533)))) (node (node (node (lf 1597579) (lf 3490073) (lf 8117513229723985657876) (lf 1597579)) (node (lf 303139) (lf 1008919579315667022) (lf 303139) (lf 303139)) (node (lf 15638012103) (lf 8265069182209072152622) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 1004413780731969604) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 5033271307) (lf 3408207) (lf 9002956954059747770404) (lf 5033271307)) (node (lf 1351139265865924620) (lf 900799095412162576) (lf 1351139265865924620) (lf 1351139265865924620)) (node (lf 1728595) (lf 100061195894838) (lf 1728595) (lf 1728595)) (node (lf 16175177961) (lf 6272631650169745866760) (lf 16175177961) (lf 16175177961))) (node (node (lf 1187977) (lf 3441021) (lf 8117450195821876772914) (lf 1187977)) (node (lf 135802102669479) (lf 819738700702728216) (lf 135802102669479) (lf 135802102669479)) (node (lf 1810525) (lf 981902372551442508) (lf 1810525) (lf 1810525)) (node (lf 136905775554745) (lf 6272631652368769122316) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 828750302635278472) (lf 900815593925050414) (lf 8707755023276515573828) (lf 828750302635278472)) (node (lf 8389107765) (lf 102260219002908) (lf 8389107765) (lf 8389107765)) (node (lf 1925283) (lf 882782499154460684) (lf 1925283) (lf 1925283)) (node (lf 1056863) (lf 8117477196528920117260) (lf 1056863) (lf 1056863)))) (node (node (node (lf 10000343173) (lf 3211559) (lf 6789167521225479897124) (lf 10000343173)) (node (lf 56628540137479) (lf 1117024662070427760) (lf 56628540137479) (lf 56628540137479)) (node (lf 99740291233316286277107722) (lf 900822184887795764) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1941613) (lf 13556768842) (lf 1941613) (lf 1941613))) (node (node (lf 42332338626571) (lf 3359067) (lf 8707691956389057855526) (lf 42332338626571)) (node (lf 1974447) (lf 8265069165716397735952) (lf 1974447) (lf 1974447)) (node (lf 8929206034056095482002) (lf 963872580610654266) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880275) (lf 8707628889501600137224) (lf 16577880275) (lf 16577880275))) (node (node (lf 7748434236364146507923) (lf 878304191582781456) (lf 103366441533496) (lf 7748434236364146507923)) (node (lf 8120639543) (lf 927825091357147160) (lf 8120639543) (lf 8120639543)) (node (lf 68725718556749) (lf 9298122896727891165262) (lf 68725718556749) (lf 68725718556749)) (node (lf 8255332411) (lf 91268860657676) (lf 8255332411) (lf 8255332411))) (node (node (lf 33537050976269) (lf 109964249595956) (lf 8707908145663846449220) (lf 33537050976269)) (node (lf 1597507) (lf 119852807847964) (lf 1597507) (lf 1597507)) (node (lf 16443580645) (lf 860285395295158292) (lf 16443580645) (lf 16443580645)) (node (lf 1958111) (lf 6789140490831622602772) (lf 1958111) (lf 1958111)))) (node (node (node (lf 10134560903) (lf 3408183) (lf 9002812838871671652388) (lf 10134560903)) (node (lf 15637733513) (lf 9297843639466133225488) (lf 15637733513) (lf 15637733513)) (node (lf 51132458639373) (lf 123151745384500) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 15570108511) (lf 1957999) (lf 1957999))) (node (node (lf 1140973575) (lf 3195235) (lf 127554489745446) (lf 1140973575)) (node (lf 1089973376418857106) (lf 900803493189877784) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 103367511432038389123694614) (lf 927851480038883400) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 139104933028069) (lf 8707745983091911983112) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1237015) (lf 89620398833688) (lf 8117513249515194957880) (lf 1237015)) (node (lf 11585104750433446215706) (lf 8855401009271242670104) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1843423) (lf 9150666042126304673878) (lf 1843423) (lf 1843423)) (node (lf 68727329366077) (lf 8117369110137863028748) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 778267) (lf 900827140340645946) (lf 129755928952906) (lf 778267)) (node (lf 125907571875973) (lf 1008923970718318620) (lf 125907571875973) (lf 125907571875973)) (node (lf 16040927463) (lf 860290894329774122) (lf 16040927463) (lf 16040927463)) (node (lf 17249018097) (lf 8707628896098669903892) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 7748515297854340235284) (lf 77978150488493595035746308)) (node (lf 270365) (lf 113262784528460) (lf 270365) (lf 270365)) (node (lf 8486466157489772093634) (lf 9150404811357684154414) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136905372803303) (lf 945860937456959544) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 10268778631) (lf 3162439) (lf 8560172045895129923620) (lf 10268778631)) (node (lf 4093992997) (lf 79169937899536) (lf 4093992997) (lf 4093992997)) (node (lf 16175079631) (lf 1117015860944044084) (lf 16175079631) (lf 16175079631)) (node (lf 13577380161132323242088) (lf 8117197971152999383048) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971768328) (lf 3309941) (lf 8707854088174666743850) (lf 1224996691971768328)) (node (lf 64325524299797) (lf 900803493190074392) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439131) (lf 9298276015816687157320) (lf 121510733439131) (lf 121510733439131)) (node (lf 9150697582724241866934) (lf 6789068428839538032652) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10330428900450345598984) (lf 117660831105052) (lf 115461338054716) (lf 10330428900450345598984)) (node (lf 33539064504349) (lf 113254932578332) (lf 33539064504349) (lf 33539064504349)) (node (lf 106994141370981130044981282) (lf 945860934235734024) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139104664527037) (lf 7305793435686459179020) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1089541) (lf 3473693) (lf 127553281785876) (lf 1089541)) (node (lf 1351843) (lf 123158389325908) (lf 1351843) (lf 1351843)) (node (lf 13490495625) (lf 1116988373153251374) (lf 13490495625) (lf 13490495625)) (node (lf 8255266891) (lf 1044942878508122180) (lf 8255266891) (lf 8255266891))) (node (node (lf 9597722763) (lf 3162451) (lf 134151425392676) (lf 9597722763)) (node (lf 1360112928808026126) (lf 8265042144118633463824) (lf 1360112928808026126) (lf 1360112928808026126)) (node (lf 63227623530515) (lf 9150512902146787754038) (lf 63227623530515) (lf 63227623530515)) (node (lf 17248952553) (lf 7231862342004387381256) (lf 17248952553) (lf 17248952553))) (node (node (lf 5570207763) (lf 3359103) (lf 111062620389426) (lf 5570207763)) (node (lf 135801968418967) (lf 9297978751853001097240) (lf 135801968418967) (lf 135801968418967)) (node (lf 53332555816989) (lf 1008926169741606988) (lf 53332555816989) (lf 53332555816989)) (node (lf 136905641238713) (lf 7231862344203410636812) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 6107144219) (lf 927848737299611694) (lf 9002920942854914785348) (lf 6107144219)) (node (lf 16912982202) (lf 1135009369000722460) (lf 16912982202) (lf 16912982202)) (node (lf 1876069) (lf 945860934504169484) (lf 1876069) (lf 1876069)) (node (lf 974959) (lf 9002956940865608237068) (lf 974959) (lf 974959)))) (node (node (node (lf 11074117765) (lf 3391789) (lf 93469494558756) (lf 11074117765)) (node (lf 12282355879) (lf 6420151563962208682000) (lf 12282355879) (lf 12282355879)) (node (lf 129206509461643) (lf 109956263641140) (lf 129206509461643) (lf 129206509461643)) (node (lf 8389533805) (lf 1062960575552520266) (lf 8389533805) (lf 8389533805))) (node (node (lf 5167521805) (lf 3539291) (lf 8707709970787567370278) (lf 5167521805)) (node (lf 1466419) (lf 8043744265628499492880) (lf 1466419) (lf 1466419)) (node (lf 64327135158341) (lf 981886979388637242) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 6936804508817045258248) (lf 16309182643) (lf 16309182643))) (node (node (lf 46732801155093) (lf 107212048072720) (lf 9002857885863061717048) (lf 46732801155093)) (node (lf 66524279119897) (lf 1008889885857775640) (lf 66524279119897) (lf 66524279119897)) (node (lf 105181121531399715726983244) (lf 981902372551442516) (lf 105181121531399715726983244) (lf 105181121531399715726983244)) (node (lf 16980599003) (lf 6936741460621285212172) (lf 16980599003) (lf 16980599003))) (node (node (lf 85835946946058649289785356) (lf 13086916660) (lf 115462009143366) (lf 85835946946058649289785356)) (node (lf 680003) (lf 138546787221532) (lf 680003) (lf 680003)) (node (lf 15906676933) (lf 1062930883168428052) (lf 15906676933) (lf 15906676933)) (node (lf 8658067569) (lf 7748371182666264117268) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355835527) (lf 3440955) (lf 101166076067876) (lf 13355835527)) (node (lf 15637880997) (lf 900799095143366672) (lf 15637880997) (lf 15637880997)) (node (lf 12249124504285601103884) (lf 113255335444532) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 7584210991) (lf 16376127604) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731956875) (lf 3178857) (lf 6936804527508742930474) (lf 9731956875)) (node (lf 31339638579221) (lf 963853888912588824) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804116066455) (lf 963880277192114248) (lf 135804116066455) (lf 135804116066455)) (node (lf 136355885498596) (lf 111059801817096) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 5838921751) (lf 1008895936929988632) (lf 129754720993336) (lf 5838921751)) (node (lf 103916399583387) (lf 8855446045267516456984) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843297) (lf 9150666047623862812768) (lf 1843297) (lf 1843297)) (node (lf 114852675792889672121417788) (lf 7305739392490930634764) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1319067) (lf 1008913531397734458) (lf 120960372670546) (lf 1319067)) (node (lf 1026930679425286276) (lf 1080987063388209180) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16040911047) (lf 945860936517435434) (lf 16040911047) (lf 16040911047)) (node (lf 3162371) (lf 7305712375291212873748) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 8707745989688981749780) (lf 1335429)) (node (lf 6509830169) (lf 123156241842252) (lf 6509830169) (lf 6509830169)) (node (lf 8486466157489704943750) (lf 8043681231726390607918) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136905372803301) (lf 990896933730746424) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13490004101) (lf 3342663) (lf 8560181053094384680996) (lf 13490004101)) (node (lf 7315365931) (lf 981863889644191760) (lf 7315365931) (lf 7315365931)) (node (lf 15101141137) (lf 1135043453861691444) (lf 15101141137) (lf 15101141137)) (node (lf 1657395039200706664) (lf 6567707497755597504520) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 1187983) (lf 3424633) (lf 101167015591986) (lf 1187983)) (node (lf 31339772796967) (lf 981868287690702872) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 1008919572671742028) (lf 138003407855819) (lf 138003407855819)) (node (lf 70926621024313) (lf 7453151215494289850380) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 101715094462601) (lf 131954482479132) (lf 134153036005436) (lf 101715094462601)) (node (lf 68723570860061) (lf 131948911951900) (lf 68723570860061) (lf 68723570860061)) (node (lf 1876163) (lf 1044909887320743944) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131196) (lf 8117450174931155845132) (lf 9445872513900345131196) (lf 9445872513900345131196)))) (node (node (node (lf 4630585349) (lf 3473695) (lf 8707854076080038838292) (lf 4630585349)) (node (lf 1351717) (lf 138551552344148) (lf 1351717) (lf 1351717)) (node (lf 1663051) (lf 900819985864507444) (lf 1663051) (lf 1663051)) (node (lf 15906726091) (lf 1062972120760156228) (lf 15906726091) (lf 15906726091))) (node (node (lf 11476787339) (lf 3293523) (lf 9003056033251550101540) (lf 11476787339)) (node (lf 11745452175) (lf 927820693310636048) (lf 11745452175) (lf 11745452175)) (node (lf 102158438020456222141603906) (lf 1116992771199762486) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679251) (lf 8560027915313891016712) (lf 7852679251) (lf 7852679251))) (node (node (lf 10403094675) (lf 3506559) (lf 129754318340146) (lf 10403094675)) (node (lf 9076653869361651925142) (lf 8855274908481676066840) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51133398229021) (lf 1117015860944044108) (lf 51133398229021) (lf 51133398229021)) (node (lf 1153058410315284664) (lf 8117306059743079727116) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 12550627475) (lf 981891932828155950) (lf 9002956971651933814852) (lf 12550627475)) (node (lf 1564859) (lf 981894675969933340) (lf 1564859) (lf 1564859)) (node (lf 7047258149) (lf 990868890211549196) (lf 7047258149) (lf 7047258149)) (node (lf 2105583) (lf 134149814779916) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221798021) (lf 3457327) (lf 9002776810074652622884) (lf 13221798021)) (node (lf 15503646887) (lf 7379382255796850196496) (lf 15503646887) (lf 15503646887)) (node (lf 1053962173196812426) (lf 981894675969933364) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 139104396091627) (lf 14094426194) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 79174300680324) (lf 3375457) (lf 8707745999584586399782) (lf 79174300680324)) (node (lf 63225878437907) (lf 9150593946049359642640) (lf 63225878437907) (lf 63225878437907)) (node (lf 51132995510293) (lf 927851479636213832) (lf 51132995510293) (lf 51132995510293)) (node (lf 68727597867061) (lf 7305757404690416893960) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 83418980840614172431630340) (lf 1080971122617221136) (lf 8117450199120411656248) (lf 83418980840614172431630340)) (node (lf 136901614297241) (lf 8265069170114444247064) (lf 136901614297241) (lf 136901614297241)) (node (lf 138553499295962) (lf 1080983764853276756) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846250203) (lf 93467883945996) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663780156267462668) (lf 131954482479156) (lf 134153707094086) (lf 85837127663780156267462668)) (node (lf 1728707) (lf 1008919572671741980) (lf 1728707) (lf 1728707)) (node (lf 15369543845) (lf 12819136548) (lf 15369543845) (lf 15369543845)) (node (lf 8658034785) (lf 8707601874500905631764) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 7305658333200028598407) (lf 3408193) (lf 7231970443788607258660) (lf 7305658333200028598407)) (node (lf 1044936279761125512) (lf 1008885487810871312) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 13893198023) (lf 1117005965339246644) (lf 13893198023) (lf 13893198023)) (node (lf 16175194319) (lf 1062977062656868447) (lf 16175194319) (lf 16175194319))) (node (node (lf 13892706443) (lf 3244397) (lf 103365502009386) (lf 13892706443)) (node (lf 64325524299827) (lf 1116976278524887064) (lf 64325524299827) (lf 64325524299827)) (node (lf 1108007568553853078) (lf 1117002666804412488) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147479) (lf 9002956938666584981512) (lf 8121147479) (lf 8121147479))) (node (node (lf 14429659287) (lf 1134996726496591896) (lf 8707908139066776682552) (lf 14429659287)) (node (lf 138001260109995) (lf 9298239960631389061144) (lf 138001260109995) (lf 138001260109995)) (node (lf 1585337444088922144) (lf 107764958093380) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 139105067245789) (lf 8560117989505461846028) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269911) (lf 109964249628744) (lf 8560280157574954451026) (lf 1269911)) (node (lf 47834057990151) (lf 1135043453861691420) (lf 47834057990151) (lf 47834057990151)) (node (lf 15503777959) (lf 1044940128319766570) (lf 15503777959) (lf 15503777959)) (node (lf 3252619) (lf 6936804515414115024916) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 111060607123476) (lf 1335431)) (node (lf 10805780625) (lf 136352529055820) (lf 10805780625) (lf 10805780625)) (node (lf 57729259986953) (lf 95663149383726) (lf 57729259986953) (lf 57729259986953)) (node (lf 136905372803273) (lf 12617244732) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 13490135177) (lf 3293515) (lf 8560199067492894195748) (lf 13490135177)) (node (lf 7315169293) (lf 8264961079325340647440) (lf 7315169293) (lf 7315169293)) (node (lf 123159128375440) (lf 900819986669961270) (lf 123159128375440) (lf 123159128375440)) (node (lf 16175194345) (lf 81372987424776) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715085) (lf 3187075) (lf 8117414167024857743410) (lf 10805715085)) (node (lf 11437512780695877238806) (lf 1134990677303001112) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 8191345281055680184474) (lf 123151745450060) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872496543863466164280) (lf 8559955859918876213260) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 6789122479188201341064) (lf 95668450787374) (lf 8707908141265799938108) (lf 6789122479188201341064)) (node (lf 499741) (lf 100061195714588) (lf 499741) (lf 499741)) (node (lf 1892547) (lf 860268902083624972) (lf 1892547) (lf 1892547)) (node (lf 9445872510601273245884) (lf 108861046964236) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 2483200005) (lf 3260709) (lf 6272640672762163413028) (lf 2483200005)) (node (lf 15369281669) (lf 1080983770423492698) (lf 15369281669) (lf 15369281669)) (node (lf 50033081278475) (lf 1008906378532012084) (lf 50033081278475) (lf 50033081278475)) (node (lf 16846250187) (lf 1044943978019749958) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624500363) (lf 3359063) (lf 8707628905994274553894) (lf 13624500363)) (node (lf 96218744414351) (lf 1116971880478769168) (lf 96218744414351) (lf 96218744414351)) (node (lf 1089990970954113218) (lf 900822185156345914) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577896691) (lf 7231889363602151653384) (lf 16577896691) (lf 16577896691))) (node (node (lf 14161207443) (lf 107212047613968) (lf 8707908135768241799218) (lf 14161207443)) (node (lf 3825655861) (lf 8265042148516679974936) (lf 3825655861) (lf 3825655861)) (node (lf 53332555767837) (lf 1135043453861691468) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056315) (lf 6272640659568023879692) (lf 2056315) (lf 2056315))) (node (node (lf 14698373275) (lf 1116999921649516590) (lf 134153572876356) (lf 14698373275)) (node (lf 175930450870328) (lf 1135017065582231580) (lf 175930450870328) (lf 175930450870328)) (node (lf 7852564549) (lf 1062972117002059788) (lf 7852564549) (lf 7852564549)) (node (lf 2056415) (lf 8707908114877520871436) (lf 2056415) (lf 2056415)))) (node (node (node (lf 4764803079) (lf 3195187) (lf 7305712384087305895972) (lf 4764803079)) (node (lf 1515687) (lf 8043465042451602014224) (lf 1515687) (lf 1515687)) (node (lf 59929625469003) (lf 113254932774964) (lf 59929625469003) (lf 59929625469003)) (node (lf 131957302051044) (lf 14765514844) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 9463480452) (lf 3490145) (lf 111061815083046) (lf 9463480452)) (node (lf 133603213631667) (lf 783709901133414424) (lf 133603213631667) (lf 133603213631667)) (node (lf 12544308438262509764628) (lf 1008916274136842312) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 112434528969722038816768052) (lf 8707709954294892953608) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 10201768082) (lf 107212584484888) (lf 8707755016679445807160) (lf 10201768082)) (node (lf 33539064487979) (lf 1008889885857841176) (lf 33539064487979) (lf 33539064487979)) (node (lf 794719) (lf 1117024657037197396) (lf 794719) (lf 794719)) (node (lf 2072701) (lf 9002776796880513089548) (lf 2072701) (lf 2072701))) (node (node (lf 270351) (lf 107214598144054) (lf 115462277578826) (lf 270351)) (node (lf 97926090784102505085681668) (lf 131948912214044) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274535) (lf 12819152934) (lf 7047274535) (lf 7047274535)) (node (lf 1056865) (lf 7748380189865518874644) (lf 1056865) (lf 1056865)))) (node (node (node (lf 40133852274697) (lf 3522881) (lf 8560136017098110894116) (lf 40133852274697)) (node (lf 102816082649227) (lf 7379481334988652527632) (lf 102816082649227) (lf 102816082649227)) (node (lf 13893165199) (lf 131948912214068) (lf 13893165199) (lf 13893165199)) (node (lf 16040911055) (lf 6272523563778688778248) (lf 16040911055) (lf 16040911055))) (node (node (lf 7600842263877932630150) (lf 3441009) (lf 7305793452179133595690) (lf 7600842263877932630150)) (node (lf 33538930286629) (lf 7379481339386699038744) (lf 33538930286629) (lf 33538930286629)) (node (lf 67626206978123) (lf 8855401035659521736776) (lf 67626206978123) (lf 67626206978123)) (node (lf 16712130791) (lf 134149546344456) (lf 16712130791) (lf 16712130791))) (node (node (lf 14429642887) (lf 107214866432028) (lf 8117450201319434911804) (lf 14429642887)) (node (lf 9224227824150620029082) (lf 95662612267036) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 843877) (lf 860277697908342792) (lf 843877) (lf 843877)) (node (lf 139105067049149) (lf 7305757406889440149516) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 1237135) (lf 963880284506996808) (lf 129757136912476) (lf 1237135)) (node (lf 98531217821732469624815622) (lf 95662612316206) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642341) (lf 860290894866645042) (lf 66528037642341) (lf 66528037642341)) (node (lf 3318163) (lf 8117396136133673811988) (lf 3318163) (lf 3318163)))))) (node (node (node (node (node (lf 90117) (lf 3293449) (lf 8707709960891962720276) (lf 90117)) (node (lf 1318945) (lf 1117002671837872200) (lf 8707908158857985982556) (lf 1318945)) (node (lf 118210990497927) (lf 1116988373152989230) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196222757368004680) (lf 1098983324385181746) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 9740205143287027277828) (lf 3260741) (lf 7748515306650433257508) (lf 9740205143287027277828)) (node (lf 1053937981793255562) (lf 819734300642934800) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 15101190345) (lf 1080983764853276724) (lf 15101190345) (lf 15101190345)) (node (lf 62129856946281) (lf 7453115184498247565320) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1224988445433233416) (lf 3424627) (lf 120957688315946) (lf 1224988445433233416)) (node (lf 64325255864341) (lf 9297942723055982067736) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357895706) (lf 9298167929425630068808) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16577781975) (lf 6124985642184786214924) (lf 16577781975) (lf 16577781975))) (node (node (lf 31337759285257) (lf 13086851100) (lf 8560181066288524214332) (lf 31337759285257)) (node (lf 499771) (lf 102258474123292) (lf 499771) (lf 499771)) (node (lf 876579) (lf 891817738707189768) (lf 876579) (lf 876579)) (node (lf 141304224653501) (lf 8560136003903971360780) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335443) (lf 3522841) (lf 8560235087493820203028) (lf 1335443)) (node (lf 319523) (lf 1080977173353726030) (lf 319523) (lf 319523)) (node (lf 13490512009) (lf 981880382318870574) (lf 13490512009) (lf 13490512009)) (node (lf 1925227) (lf 945863686705791044) (lf 1925227) (lf 1925227))) (node (node (lf 2885804043) (lf 3457359) (lf 120957285662756) (lf 2885804043)) (node (lf 1351139265865875468) (lf 7600959357463881646096) (lf 1351139265865875468) (lf 1351139265865875468)) (node (lf 50033618231379) (lf 963870381587398710) (lf 50033618231379) (lf 50033618231379)) (node (lf 17248952557) (lf 6567779555349635563528) (lf 17248952557) (lf 17248952557))) (node (node (lf 1319057) (lf 3473789) (lf 9002893911361545863218) (lf 1319057)) (node (lf 135802102669463) (lf 8264961083723387158552) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332555817045) (lf 1008923970718318668) (lf 53332555817045) (lf 53332555817045)) (node (lf 136905775456441) (lf 6567779557548658819084) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 828750302635262088) (lf 900827139535339566) (lf 111063828348996) (lf 828750302635262088)) (node (lf 68723570810909) (lf 1008908577555300380) (lf 68723570810909) (lf 68723570810909)) (node (lf 1990851) (lf 1004410478438940684) (lf 1990851) (lf 1990851)) (node (lf 1007735) (lf 8707773006888699510796) (lf 1007735) (lf 1007735)))) (node (node (node (lf 11074084997) (lf 3309863) (lf 6936741473815424745508) (lf 11074084997)) (node (lf 10846928735012479320070) (lf 1135039058432458864) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 102260219002932) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 62129722712141) (lf 14966931530) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 42333143932939) (lf 3391835) (lf 7748479278952925855782) (lf 42333143932939)) (node (lf 16174669969) (lf 9298086833846011674640) (lf 16174669969) (lf 16174669969)) (node (lf 51132995625029) (lf 1008908577555447866) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 97865662087176) (lf 16577880243) (lf 16577880243))) (node (node (lf 1220629) (lf 900827137522073616) (lf 8117414170323392626744) (lf 1220629)) (node (lf 66524279136281) (lf 83568521478168) (lf 66524279136281) (lf 66524279136281)) (node (lf 51132995575837) (lf 8265123242996786741326) (lf 51132995575837) (lf 51132995575837)) (node (lf 8255135803) (lf 8560036924712169029644) (lf 8255135803) (lf 8255135803))) (node (node (lf 51129237020685) (lf 13086851124) (lf 9003056050843736145988) (lf 51129237020685)) (node (lf 565315) (lf 123151745384476) (lf 565315) (lf 565315)) (node (lf 15638241477) (lf 882810540257738772) (lf 15638241477) (lf 15638241477)) (node (lf 1958079) (lf 6936714443421567451156) (lf 1958079) (lf 1958079)))) (node (node (node (lf 11208302727) (lf 3424567) (lf 6936804524210208047140) (lf 11208302727)) (node (lf 1515685) (lf 783705503086903312) (lf 1515685) (lf 1515685)) (node (lf 59928551661581) (lf 131948912148532) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211051) (lf 15839256684) (lf 7584211051) (lf 7584211051))) (node (node (lf 3154255887) (lf 3260771) (lf 129753513033766) (lf 3154255887)) (node (lf 8929061901273685835922) (lf 83567984214040) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 7896134315027861192776) (lf 135804116164807) (lf 135804116164807)) (node (lf 1135043461982863588) (lf 9002893888271801679880) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 3691192343) (lf 107212584878104) (lf 9002956965054864048184) (lf 3691192343)) (node (lf 103916399648939) (lf 8265123213309972791320) (lf 103916399648939) (lf 103916399648939)) (node (lf 1827035) (lf 8855446081551400173658) (lf 1827035) (lf 1827035)) (node (lf 68726792364093) (lf 8560090967907697573900) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 188431) (lf 107214866579514) (lf 134153975529546) (lf 188431)) (node (lf 125357748953282) (lf 1008926169741606940) (lf 125357748953282) (lf 125357748953282)) (node (lf 16577798375) (lf 882810541734133802) (lf 16577798375) (lf 16577798375)) (node (lf 17249018081) (lf 6789203541226405904404) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1106053) (lf 3408145) (lf 107762072190996) (lf 1106053)) (node (lf 6509830173) (lf 13086916684) (lf 6509830173) (lf 6509830173)) (node (lf 7896134315035445444742) (lf 900815588086579246) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 136904835915977) (lf 12819300408) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13490004103) (lf 3211591) (lf 8707745998485074772004) (lf 13490004103)) (node (lf 2885984269) (lf 927820693310439440) (lf 2885984269) (lf 2885984269)) (node (lf 15101190289) (lf 1135030259721961524) (lf 15101190289) (lf 15101190289)) (node (lf 1657386792662171752) (lf 8559919828922833928200) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 79724190736521) (lf 3342709) (lf 8707908131370195288106) (lf 79724190736521)) (node (lf 64324987297813) (lf 83567984410648) (lf 64324987297813) (lf 64324987297813)) (node (lf 138003542139083) (lf 113255335444556) (lf 138003542139083) (lf 138003542139083)) (node (lf 2039929) (lf 6936642381429482881036) (lf 2039929) (lf 2039929))) (node (node (lf 10330428900450345582600) (lf 119859854393372) (lf 120958896275516) (lf 10330428900450345582600)) (node (lf 68723570860085) (lf 5637570588) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892581) (lf 12818907144) (lf 1892581) (lf 1892581)) (node (lf 139104664395965) (lf 7453367388276404027404) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 872488965) (lf 3490077) (lf 129752305074196) (lf 872488965)) (node (lf 1368227) (lf 131952334995540) (lf 1368227) (lf 1368227)) (node (lf 128106595131529) (lf 1135002771931168814) (lf 128106595131529) (lf 128106595131529)) (node (lf 7181262891) (lf 1044942872669577284) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 3195219) (lf 8560280132286187012132) (lf 10403029131)) (node (lf 1360147563759878158) (lf 8855337954478412857360) (lf 1360147563759878158) (lf 1360147563759878158)) (node (lf 50033618214931) (lf 981884780365381686) (lf 50033618214931) (lf 50033618214931)) (node (lf 1974505) (lf 7305649318299359805448) (lf 1974505) (lf 1974505))) (node (node (lf 5570453523) (lf 3383707) (lf 115460666966066) (lf 5570453523)) (node (lf 135801968320663) (lf 837753098675372056) (lf 135801968320663) (lf 135801968320663)) (node (lf 51133398294605) (lf 1117012562409111628) (lf 51133398294605) (lf 51133398294605)) (node (lf 141303956185273) (lf 7305649320498383061004) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 3959644179) (lf 95668451049518) (lf 115461874925636) (lf 3959644179)) (node (lf 16912982202) (lf 109956263641116) (lf 16912982202) (lf 16912982202)) (node (lf 7315726437) (lf 12818939916) (lf 7315726437) (lf 7315726437)) (node (lf 14093889000144529899614) (lf 120955675049996) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 13221601413) (lf 3457325) (lf 8117333094534983532580) (lf 13221601413)) (node (lf 11745419399) (lf 684626311687372816) (lf 11745419399) (lf 11745419399)) (node (lf 1053962173398212802) (lf 927851479636181044) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 7584194637) (lf 1062960569982378058) (lf 7584194637) (lf 7584194637))) (node (node (lf 5167489029) (lf 3244381) (lf 9002857875967457067046) (lf 5167489029)) (node (lf 32439284441139) (lf 8265105194513416765456) (lf 32439284441139) (lf 32439284441139)) (node (lf 46734814781461) (lf 1008908577555513402) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007157) (lf 101164197019656) (lf 2007157) (lf 2007157))) (node (node (lf 46732801187861) (lf 963877532305375248) (lf 7453367412465659838520) (lf 46732801187861)) (node (lf 8120639513) (lf 1080947480969445400) (lf 8120639513) (lf 8120639513)) (node (lf 105180088500219139439820828) (lf 1008923970718318676) (lf 105180088500219139439820828) (lf 105180088500219139439820828)) (node (lf 16980598971) (lf 7231889365801174908940) (lf 16980598971) (lf 16980598971))) (node (node (lf 85837127537679366701088780) (lf 117660831105076) (lf 120959567364166) (lf 85837127537679366701088780)) (node (lf 1614019) (lf 113255335444508) (lf 1614019) (lf 1614019)) (node (lf 15906676901) (lf 860285396368900132) (lf 15906676901) (lf 15906676901)) (node (lf 8658067553) (lf 90169885884436) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208417415) (lf 3506491) (lf 8560118002699601379364) (lf 11208417415)) (node (lf 1515657) (lf 79169937702928) (lf 1515657) (lf 1515657)) (node (lf 1695823) (lf 981897974504865844) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 16375513183) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 3211625) (lf 101166478721066) (lf 9731956871)) (node (lf 64325255864371) (lf 981868287690506264) (lf 64325255864371) (lf 64325255864371)) (node (lf 1108007568553951430) (lf 981894675970031688) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 138554908754148) (lf 115457848393736) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 10268893331) (lf 1008913529116033048) (lf 134152767569976) (lf 10268893331)) (node (lf 138001394393259) (lf 9150593950447406153752) (lf 138001394393259) (lf 138001394393259)) (node (lf 1585337444088922204) (lf 9298240000213807661152) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 114852565098911132447113276) (lf 7453313345080875483148) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1319063) (lf 1135009371618508858) (lf 127557442535506) (lf 1319063)) (node (lf 125357547602052) (lf 1117015860944044060) (lf 125357547602052) (lf 125357547602052)) (node (lf 16040911015) (lf 12819185706) (lf 16040911015) (lf 16040911015)) (node (lf 3187075) (lf 97866467393556) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 3522833) (lf 9002893894868871446548) (lf 1597573)) (node (lf 270353) (lf 123158389325900) (lf 270353) (lf 270353)) (node (lf 1646665) (lf 8265042160611307880494) (lf 1646665) (lf 1646665)) (node (lf 136904835899593) (lf 1044940129259290680) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 10268844169) (lf 3162443) (lf 8707755005684329529380) (lf 10268844169)) (node (lf 7315218445) (lf 1008885487811067920) (lf 7315218445) (lf 7315218445)) (node (lf 16174882961) (lf 837769591886659638) (lf 16174882961) (lf 16174882961)) (node (lf 132507192107241) (lf 6789068426640514777096) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 88520417976457) (lf 3449251) (lf 8560118010396182773810) (lf 88520417976457)) (node (lf 30239992635415) (lf 1008889885857579032) (lf 30239992635415) (lf 30239992635415)) (node (lf 120410684874907) (lf 1135020364117164108) (lf 120410684874907) (lf 120410684874907)) (node (lf 13872528070710259515496) (lf 7748299120674179547148) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 88520954912905) (lf 136352529055772) (lf 8560280145480326545468) (lf 88520954912905)) (node (lf 499765) (lf 136347495333916) (lf 499765) (lf 499765)) (node (lf 1876131) (lf 1062954524547579912) (lf 1876131) (lf 1876131)) (node (lf 9445872513900345000124) (lf 8560172032700990390284) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 1409392645) (lf 3490079) (lf 9003001981259928535060) (lf 1409392645)) (node (lf 3557072901) (lf 981902379597906006) (lf 3557072901) (lf 3557072901)) (node (lf 50033081294923) (lf 100060658843700) (lf 50033081294923) (lf 50033081294923)) (node (lf 15906726059) (lf 1098986074036666436) (lf 15906726059) (lf 15906726059))) (node (node (lf 13624270987) (lf 3342675) (lf 9003074047650059616292) (lf 13624270987)) (node (lf 16040452267) (lf 79170474967056) (lf 16040452267) (lf 16040452267)) (node (lf 102157552558725185994768402) (lf 9150593966940080570422) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 7852679219) (lf 8707601867903835865096) (lf 7852679219) (lf 7852679219))) (node (node (lf 12013707411) (lf 3539327) (lf 134152364916786) (lf 12013707411)) (node (lf 9076653869361651826838) (lf 900803493458673688) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718605853) (lf 1135030259721961548) (lf 68725718605853) (lf 68725718605853)) (node (lf 1121531563521933496) (lf 8560027917512914272268) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 14698111123) (lf 1008901984982138926) (lf 120959433146436) (lf 14698111123)) (node (lf 1564855) (lf 1008916274136809500) (lf 1564855) (lf 1564855)) (node (lf 7852630117) (lf 1044940126306500620) (lf 7852630117) (lf 7852630117)) (node (lf 2105535) (lf 8560280119092047478796) (lf 2105535) (lf 2105535)))) (node (node (node (lf 7231862348606289805445) (lf 3506479) (lf 6789203550022498926628) (lf 7231862348606289805445)) (node (lf 8486322024707295297670) (lf 684626313297985552) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 51132458688581) (lf 1008916274136809524) (lf 51132458688581) (lf 51132458688581)) (node (lf 139104396091621) (lf 14093639762) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 79174300680324) (lf 3408225) (lf 9002893904764476096550) (lf 79174300680324)) (node (lf 92487031301390908245950482) (lf 9298167898639304491024) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 64327672045589) (lf 109956800544840) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305913909) (lf 7748479262460251439112) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 83418980840616371454885892) (lf 1116999919636250640) (lf 8707746009480191049784) (lf 83418980840616371454885892)) (node (lf 16711622809) (lf 8855364980474223640600) (lf 16711622809) (lf 16711622809)) (node (lf 138553499295962) (lf 1135026961187029076) (lf 138553499295962) (lf 138553499295962)) (node (lf 16846250171) (lf 8117333081340843999244) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736230924) (lf 138549404860468) (lf 8560280150977884684358) (lf 85837127663781805736230924)) (node (lf 1613893) (lf 1117005965339246620) (lf 1613893) (lf 1613893)) (node (lf 9003074085041038983332) (lf 11006631972) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 1056889) (lf 9002749779680795328532) (lf 1056889) (lf 1056889)))) (node (node (node (lf 1122313) (lf 3440961) (lf 7305757420083579682852) (lf 1122313)) (node (lf 1400875) (lf 1116971880478375952) (lf 1400875) (lf 1400875)) (node (lf 16040714443) (lf 117653516222516) (lf 16040714443) (lf 16040714443)) (node (lf 16175194287) (lf 1099008064269221996) (lf 16175194287) (lf 16175194287))) (node (node (lf 11745222791) (lf 3285391) (lf 8117414162626811232298) (lf 11745222791)) (node (lf 29140480991253) (lf 1134990677302804504) (lf 29140480991253) (lf 29140480991253)) (node (lf 9076798001593970114710) (lf 1135017065582329928) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8121147447) (lf 120955406614536) (lf 8121147447) (lf 8121147447))) (node (node (lf 12282159251) (lf 107214061027356) (lf 7305793462074738245692) (lf 12282159251)) (node (lf 138001260109979) (lf 9298275989428408090648) (lf 138001260109979) (lf 138001260109979)) (node (lf 17248821469) (lf 1564767) (lf 17248821469) (lf 17248821469)) (node (lf 139105067245757) (lf 8707691942095406694412) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 1269903) (lf 927851487487967304) (lf 9003002015344788996178) (lf 1269903)) (node (lf 98531217821735768226848834) (lf 819750793317351470) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 1062954526829281322) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260675) (lf 7231952420594004721684) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1597575) (lf 3293461) (lf 8117477200926966628372) (lf 1597575)) (node (lf 15100813465) (lf 138551552344140) (lf 15100813465) (lf 15100813465)) (node (lf 57729259970569) (lf 1008901980485681198) (lf 57729259970569) (lf 57729259970569)) (node (lf 16712081641) (lf 1044940129527726140) (lf 16712081641) (lf 16712081641))) (node (node (lf 7379382255801213173892) (lf 3342667) (lf 8707773020082839044132) (lf 7379382255801213173892)) (node (lf 7315365901) (lf 9150404794865009737744) (lf 7315365901) (lf 7315365901)) (node (lf 131955221397648) (lf 8855337975369133785142) (lf 131955221397648) (lf 131955221397648)) (node (lf 16175194345) (lf 8117233999950018412552) (lf 16175194345) (lf 16175194345))) (node (node (lf 10805715085) (lf 3219847) (lf 8707709977384637136946) (lf 10805715085)) (node (lf 101717107957927) (lf 7379517368183718068248) (lf 101717107957927) (lf 101717107957927)) (node (lf 9224371956933029675162) (lf 131948912214092) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 13872528070710259417144) (lf 8707529812508821061644) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 720660063086346376) (lf 107214061076526) (lf 9003074060844199149628) (lf 720660063086346376)) (node (lf 1024061) (lf 1116992771199516700) (lf 1024061) (lf 1024061)) (node (lf 1892515) (lf 860277698176778252) (lf 1892515) (lf 1892515)) (node (lf 1056891) (lf 8560181039900245147660) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630683653) (lf 3309861) (lf 6936723459416915230756) (lf 4630683653)) (node (lf 125355399856260) (lf 1135026963804553306) (lf 125355399856260) (lf 125355399856260)) (node (lf 99740291233317385855918146) (lf 1080963973643681844) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16846250155) (lf 1044943972181205062) (lf 16846250155) (lf 16846250155))) (node (node (lf 7453250302387237781643) (lf 3408215) (lf 6936777503711955402790) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 927820693713305616) (lf 131403384971407) (lf 131403384971407)) (node (lf 981902380672499858) (lf 900822185693216826) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16846332147) (lf 7305676339897124077576) (lf 16846332147) (lf 16846332147))) (node (node (lf 12013756563) (lf 783715955024183312) (lf 9003056040948131495986) (lf 12013756563)) (node (lf 31339772813337) (lf 8855337958876459368472) (lf 31339772813337) (lf 31339772813337)) (node (lf 68725987057741) (lf 963883575726997582) (lf 68725987057741) (lf 68725987057741)) (node (lf 8389615707) (lf 6789149493632830849036) (lf 8389615707) (lf 8389615707))) (node (node (lf 981886983751221386) (lf 107214597963828) (lf 8560280149878373056580) (lf 981886983751221386)) (node (lf 1441222253529727008) (lf 113254932774940) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7852564517) (lf 1098983321835044876) (lf 7852564517) (lf 7852564517)) (node (lf 2056383) (lf 9003074034455920082956) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617368583) (lf 3309875) (lf 7453286336677250744356) (lf 2617368583)) (node (lf 1368201) (lf 8264825971336519286800) (lf 1368201) (lf 1368201)) (node (lf 51132458688525) (lf 5637767220) (lf 51132458688525) (lf 51132458688525)) (node (lf 138554573168874) (lf 14764728412) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 9664831620) (lf 3514795) (lf 115459861659686) (lf 9664831620)) (node (lf 837769598262853778) (lf 83566373601304) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 1761367) (lf 1080973869248512072) (lf 1761367) (lf 1761367)) (node (lf 112434676543674628493180980) (lf 7748515291257270468616) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 83572884127876) (lf 878297595049787416) (lf 111063023042616) (lf 83572884127876)) (node (lf 67623924949035) (lf 1080947480969510936) (lf 67623924949035) (lf 67623924949035)) (node (lf 778331) (lf 1135039055815114836) (lf 778331) (lf 778331)) (node (lf 68727732084845) (lf 6789203536828359393292) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 778273) (lf 981891933365026870) (lf 8117513259410799607882) (lf 778273)) (node (lf 97926681079912863791333380) (lf 136347495596060) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7449927719) (lf 11140849702) (lf 7449927719) (lf 7449927719)) (node (lf 17249050873) (lf 91269397528596) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 9739988966106397196292) (lf 3547567) (lf 8707709969688055742500) (lf 9739988966106397196292)) (node (lf 129205167055019) (lf 783705505100316688) (lf 129205167055019) (lf 129205167055019)) (node (lf 16040714383) (lf 136347495596084) (lf 16040714383) (lf 16040714383)) (node (lf 16040911023) (lf 6789032397843495747592) (lf 16040911023) (lf 16040911023))) (node (node (lf 1187857) (lf 3457393) (lf 8560172049193664806954) (lf 1187857)) (node (lf 33538930286613) (lf 783709903146827800) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398212635) (lf 8265123239698251857992) (lf 51133398212635) (lf 51133398212635)) (node (lf 16712130775) (lf 8560280116893024223240) (lf 16712130775) (lf 16712130775))) (node (node (lf 14429905047) (lf 109964249595932) (lf 8560172059089269456956) (lf 14429905047)) (node (lf 9224227824150619963546) (lf 927837185984806940) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 942181) (lf 860280996443275272) (lf 942181) (lf 942181)) (node (lf 141304224719085) (lf 7453331359479384997900) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1564823) (lf 981894683016511560) (lf 134155183489116) (lf 1564823)) (node (lf 98531217821735768159698950) (lf 927837185984856110) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 66528037642313) (lf 882810542271004722) (lf 66528037642313) (lf 66528037642313)) (node (lf 3326211) (lf 8560117993903508357140) (lf 3326211) (lf 3326211)))))) (node (node (node (node (node (lf 286725) (lf 3326217) (lf 9002857866071852417044) (lf 286725)) (node (lf 2214830105) (lf 1135017065582231587) (lf 9003056064037875679324) (lf 2214830105)) (node (lf 127008023109831) (lf 1135002771930906670) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196226605860044872) (lf 882810542673657912) (lf 13282196226605860044872) (lf 13282196226605860044872))) (node (node (lf 84122371432583) (lf 3293509) (lf 107763145932836) (lf 84122371432583)) (node (lf 1053944578863022218) (lf 837748699420852240) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 16174932169) (lf 1117012562409111604) (lf 16174932169) (lf 16174932169)) (node (lf 70926084186217) (lf 7748263089678137262088) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1224996691971784716) (lf 3178869) (lf 129753781469226) (lf 1224996691971784716)) (node (lf 33538661720085) (lf 819738698689445912) (lf 33538661720085) (lf 33538661720085)) (node (lf 121510733439179) (lf 9150666034429723279432) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577781943) (lf 6272559594774731063308) (lf 16577781943) (lf 16577781943))) (node (node (lf 10330428900450345598996) (lf 113262784528412) (lf 111063291478076) (lf 10330428900450345598996)) (node (lf 4094124061) (lf 109955995041820) (lf 4094124061) (lf 4094124061)) (node (lf 942147) (lf 891787499385962504) (lf 942147) (lf 942147)) (node (lf 141304224522429) (lf 8707709956493916209164) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 1597587) (lf 3375389) (lf 9002956945263654748180) (lf 1597587)) (node (lf 352291) (lf 1117005970372755534) (lf 352291) (lf 352291)) (node (lf 128106595147913) (lf 1008901980485746734) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315742795) (lf 13154902084) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033287691) (lf 3490127) (lf 127554355527716) (lf 5033287691)) (node (lf 1433647) (lf 900799095949033488) (lf 1433647) (lf 1433647)) (node (lf 63228026200147) (lf 1008906378532192310) (lf 63228026200147) (lf 63228026200147)) (node (lf 17248952557) (lf 6789140484234552836104) (lf 17248952557) (lf 17248952557))) (node (node (lf 1204243) (lf 3506557) (lf 108863597101106) (lf 1204243)) (node (lf 100617327796375) (lf 8855256894083166552088) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817037) (lf 1117010363385823308) (lf 53332555817037) (lf 53332555817037)) (node (lf 141303956283625) (lf 6789140486433576091660) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 1269787) (lf 95668450983982) (lf 8117477227315245695044) (lf 1269787)) (node (lf 8389107741) (lf 1080966172666970140) (lf 8389107741) (lf 8389107741)) (node (lf 1990819) (lf 909832137485139980) (lf 1990819) (lf 1990819)) (node (lf 1007727) (lf 9002920912068589207564) (lf 1007727) (lf 1007727)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 7231889378995314442276) (lf 13221568645)) (node (lf 10847144907794593103878) (lf 1135043456478969976) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314800843) (lf 981886979388424244) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584194661) (lf 990902975072010314) (lf 7584194661) (lf 7584194661))) (node (node (lf 1946296333) (lf 3440987) (lf 103365233573926) (lf 1946296333)) (node (lf 1974417) (lf 1008885487811330064) (lf 1974417) (lf 1974417)) (node (lf 64327672045651) (lf 1135009369000869946) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 8117369107938839773192) (lf 16846315731) (lf 16846315731))) (node (node (lf 29139004497941) (lf 107212048007184) (lf 8560136028093227171896) (lf 29139004497941)) (node (lf 3825639449) (lf 963853888912982040) (lf 3825639449) (lf 3825639449)) (node (lf 68725718556701) (lf 9150593980134220103758) (lf 68725718556701) (lf 68725718556701)) (node (lf 16980599027) (lf 8707610877302113878028) (lf 16980599027) (lf 16980599027))) (node (node (lf 51131384569877) (lf 113262784528436) (lf 9003074065242245660740) (lf 51131384569877)) (node (lf 581699) (lf 131948912148508) (lf 581699) (lf 581699)) (node (lf 15638241445) (lf 12819005460) (lf 15638241445) (lf 15638241445)) (node (lf 9445859000902036996286) (lf 7231862348601457147924) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 7231952429390097743908) (lf 13355786375)) (node (lf 1351817) (lf 79168327090192) (lf 1351817) (lf 1351817)) (node (lf 59929625468941) (lf 136347495530548) (lf 59929625468941) (lf 59929625468941)) (node (lf 7584211047) (lf 15838576735) (lf 7584211047) (lf 7584211047))) (node (node (lf 5301739535) (lf 3309923) (lf 134151559610406) (lf 5301739535)) (node (lf 33538930286643) (lf 927825091356753944) (lf 33538930286643) (lf 33538930286643)) (node (lf 118211661586583) (lf 9150512912042392404040) (lf 118211661586583) (lf 118211661586583)) (node (lf 1135043461982863588) (lf 108860778528776) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 5838675991) (lf 927848735823216664) (lf 120958627840056) (lf 5838675991)) (node (lf 103916399648923) (lf 8855419023669752184856) (lf 103916399648923) (lf 103916399648923)) (node (lf 1827031) (lf 9150593986731289870426) (lf 1827031) (lf 1827031)) (node (lf 114852675792889672658419772) (lf 6936804511016068513804) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 778263) (lf 927848738104918074) (lf 8707854105766852788298) (lf 778263)) (node (lf 109964384813188) (lf 1080983764853276700) (lf 109964384813188) (lf 109964384813188)) (node (lf 15638257863) (lf 891817740988891178) (lf 15638257863) (lf 15638257863)) (node (lf 17248952545) (lf 6936777493816350752788) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1138821) (lf 3440913) (lf 8117450179329202356244) (lf 1138821)) (node (lf 2214797329) (lf 117660831105100) (lf 2214797329) (lf 2214797329)) (node (lf 8486430125394151096454) (lf 7600959373956556062766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16712016103) (lf 12348809272) (lf 16712016103) (lf 16712016103))) (node (node (lf 9731907717) (lf 3227975) (lf 9002893903664964468772) (lf 9731907717)) (node (lf 7315218469) (lf 79170474770448) (lf 7315218469) (lf 7315218469)) (node (lf 16174932113) (lf 1117024657037197364) (lf 16174932113) (lf 16174932113)) (node (lf 1657395039200723052) (lf 8707493781512778776584) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9731956877) (lf 3252619) (lf 9003074050948594499626) (lf 9731956877)) (node (lf 93091568025198314593337364) (lf 927825091356950552) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 121510733373595) (lf 963883575726948428) (lf 121510733373595) (lf 121510733373595)) (node (lf 66528440393833) (lf 7231790286609372577804) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 84122774184073) (lf 123151745048604) (lf 127555966140476) (lf 84122774184073)) (node (lf 4094124061) (lf 119852807651356) (lf 4094124061) (lf 4094124061)) (node (lf 1925349) (lf 9127583752) (lf 1925349) (lf 1925349)) (node (lf 139104127525053) (lf 7748515293456293724172) (lf 139104127525053) (lf 139104127525053)))) (node (node (node (lf 1409359877) (lf 3522845) (lf 134150351650836) (lf 1409359877)) (node (lf 1400995) (lf 131954482479188) (lf 1400995) (lf 1400995)) (node (lf 15638012041) (lf 9150593962542034059310) (lf 15638012041) (lf 15638012041)) (node (lf 16040960235) (lf 1062957277017636932) (lf 16040960235) (lf 16040960235))) (node (node (lf 11476770955) (lf 3227987) (lf 8707854084876131860516) (lf 11476770955)) (node (lf 1360147563759845390) (lf 9150485859658302554128) (lf 1360147563759845390) (lf 1360147563759845390)) (node (lf 63227757748243) (lf 1008906378532257846) (lf 63227757748243) (lf 63227757748243)) (node (lf 2105585) (lf 90169080578056) (lf 2105585) (lf 2105585))) (node (node (lf 82814444134824463330082835) (lf 3408255) (lf 120958225186866) (lf 82814444134824463330082835)) (node (lf 7010591510958326464662) (lf 837753099212242968) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 51133398294557) (lf 1135026961187029068) (lf 51133398294557) (lf 51133398294557)) (node (lf 1153058410315284712) (lf 7453223273088327909388) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 6107127827) (lf 107214061338670) (lf 8117513256112264724548) (lf 6107127827)) (node (lf 16912982202) (lf 927851479636181020) (lf 16912982202) (lf 16912982202)) (node (lf 7852597349) (lf 9396019212) (lf 7852597349) (lf 7852597349)) (node (lf 2105595) (lf 127552744914956) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074183301) (lf 3359023) (lf 8560054952304818077732) (lf 11074183301)) (node (lf 15503581351) (lf 6715299469142098378768) (lf 15503581351) (lf 15503581351)) (node (lf 981897982089117834) (lf 109956800512052) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389501005) (lf 1062972121162809418) (lf 8389501005) (lf 8389501005))) (node (node (lf 5167620109) (lf 3277149) (lf 7748515307749944885286) (lf 5167620109)) (node (lf 30240126951443) (lf 9150548910053085855760) (lf 30240126951443) (lf 30240126951443)) (node (lf 64327135158293) (lf 9150566947541339553850) (lf 64327135158293) (lf 64327135158293)) (node (lf 68727597867123) (lf 8707691939896383438856) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 83417800140907063963435012) (lf 981891930814890000) (lf 7748515317645549535288) (lf 83417800140907063963435012)) (node (lf 12416639129) (lf 1116976278525280280) (lf 12416639129) (lf 12416639129)) (node (lf 139103322218715) (lf 1080981565829988436) (lf 139103322218715) (lf 139103322218715)) (node (lf 16846315739) (lf 7305676342096147333132) (lf 16846315739) (lf 16846315739))) (node (node (lf 85837127663781805736280084) (lf 119859854393396) (lf 127556637229126) (lf 85837127663781805736280084)) (node (lf 1630403) (lf 963883575726948380) (lf 1630403) (lf 1630403)) (node (lf 16443547845) (lf 860288694903832612) (lf 16443547845) (lf 16443547845)) (node (lf 1056893) (lf 8117306064141126238228) (lf 1056893) (lf 1056893)))) (node (node (node (lf 13355901063) (lf 3350935) (lf 8707691955289546227748) (lf 13355901063)) (node (lf 1908921) (lf 927820693310242832) (lf 1908921) (lf 1908921)) (node (lf 12322920488879339945998) (lf 1008919572671742004) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194347) (lf 1062970465587028060) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892722831) (lf 3309929) (lf 8707691958588081111082) (lf 13892722831)) (node (lf 33538661834789) (lf 1008889885857382424) (lf 33538661834789) (lf 33538661834789)) (node (lf 999917328870719638) (lf 1008916274136907848) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 138555110105316) (lf 8117513223126915891208) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 10268893319) (lf 1080971123154092056) (lf 8707854095871248138296) (lf 10268893319)) (node (lf 138001394393243) (lf 9298167903037351002136) (lf 138001394393243) (lf 138001394393243)) (node (lf 12987084341976450695200) (lf 9298276037806919712880) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 114852675792886373586534460) (lf 101164465455116) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1319055) (lf 109956263641123) (lf 129756465823826) (lf 1319055)) (node (lf 1630279) (lf 1135030259721961500) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 11409285162) (lf 16577781959) (lf 16577781959)) (node (lf 3195139) (lf 8560090972305744085012) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1138823) (lf 3522835) (lf 108861583835156) (lf 1138823)) (node (lf 6509830161) (lf 131952334995532) (lf 6509830161) (lf 6509830161)) (node (lf 57729259987013) (lf 9150485876150976970798) (lf 57729259987013) (lf 57729259987013)) (node (lf 16712016101) (lf 891817742196850748) (lf 16712016101) (lf 16712016101))) (node (node (lf 110511187435657) (lf 3244363) (lf 9002902910864219226148) (lf 110511187435657)) (node (lf 4093943821) (lf 1116971880478572560) (lf 4093943821) (lf 4093943821)) (node (lf 16175079569) (lf 8043618185729653817398) (lf 16175079569) (lf 16175079569)) (node (lf 16175194349) (lf 7231790284410349322248) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 3506553) (lf 9002839868166017318962) (lf 9731940489)) (node (lf 11437512781245968695318) (lf 1080947480969248792) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 138003407855771) (lf 117653516222540) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643749955258445950943288) (lf 81373255860236) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 101715631349909) (lf 138549404860444) (lf 8707854098070271393852) (lf 101715631349909)) (node (lf 4094074909) (lf 138546787024924) (lf 4094074909) (lf 4094074909)) (node (lf 1925351) (lf 1062924286098661384) (lf 1925351) (lf 1925351)) (node (lf 9445872513899808129212) (lf 8707745985290935238668) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483134469) (lf 3178789) (lf 8707908119275567382548) (lf 2483134469)) (node (lf 6778429477) (lf 1080981571400237142) (lf 6778429477) (lf 6778429477)) (node (lf 58829174317131) (lf 100061195714612) (lf 58829174317131) (lf 58829174317131)) (node (lf 16040943819) (lf 13289119814) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476885643) (lf 3424597) (lf 6936741474914936373286) (lf 11476885643)) (node (lf 11745419407) (lf 981863889644388368) (lf 11745419407) (lf 11745419407)) (node (lf 102158438002440724053245970) (lf 9150666024534118629430) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 9002749773083725561864) (lf 7718199347) (lf 7718199347))) (node (node (lf 14161191059) (lf 109964249595939) (lf 8560280139982768406578) (lf 14161191059)) (node (lf 9076653868811560468630) (lf 7600959361861928157208) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 53332555767885) (lf 1117024657037197388) (lf 53332555767885) (lf 53332555767885)) (node (lf 1153058410315186360) (lf 8707601870102859120652) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 12550627467) (lf 1008913530592428078) (lf 127556503011396) (lf 12550627467)) (node (lf 1564847) (lf 1080973869248479260) (lf 1564847) (lf 1564847)) (node (lf 7315693637) (lf 1062954524816015372) (lf 7315693637) (lf 7315693637)) (node (lf 2056439) (lf 8707854071681992327180) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1105927) (lf 3522863) (lf 6936777502612443775012) (lf 1105927)) (node (lf 1368229) (lf 7600743184681767469072) (lf 1368229) (lf 1368229)) (node (lf 59928551710789) (lf 1080973869248479284) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135039063399416036) (lf 1062964968028889170) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 79174300680324) (lf 3440993) (lf 108862791794726) (lf 79174300680324)) (node (lf 92487031319405306755432466) (lf 9150666003643397701648) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 64327135043605) (lf 963880277192048712) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727329169461) (lf 103363220307976) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 83572884127876) (lf 1134996725959720976) (lf 9002893914660080746552) (lf 83572884127876)) (node (lf 136351858475160) (lf 9150512885654113337368) (lf 136351858475160) (lf 136351858475160)) (node (lf 16913244378) (lf 1080987063388209236) (lf 16913244378) (lf 16913244378)) (node (lf 16846119099) (lf 8560054939110678544396) (lf 16846119099) (lf 16846119099))) (node (node (lf 270363) (lf 138551552344116) (lf 8707854103567829532742) (lf 270363)) (node (lf 46734412161093) (lf 119852807913500) (lf 46734412161093) (lf 46734412161093)) (node (lf 1892455) (lf 1044940127917113380) (lf 1892455) (lf 1892455)) (node (lf 8657969249) (lf 6936723450620822208532) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 40133852209159) (lf 3473729) (lf 103365099356196) (lf 40133852209159)) (node (lf 3959808043) (lf 1134986279256293392) (lf 3959808043) (lf 3959808043)) (node (lf 13893197967) (lf 119852807913524) (lf 13893197967) (lf 13893197967)) (node (lf 16040943823) (lf 5460866824533992112136) (lf 16040943823) (lf 16040943823))) (node (node (lf 13892706439) (lf 3375473) (lf 8707709972986590625834) (lf 13892706439)) (node (lf 64324987412517) (lf 783709901536215064) (lf 64324987412517) (lf 64324987412517)) (node (lf 1794139) (lf 8043744296414825070664) (lf 1794139) (lf 1794139)) (node (lf 7986667575) (lf 127552476479496) (lf 7986667575) (lf 7986667575))) (node (node (lf 14429642899) (lf 13086654492) (lf 7453367414664683094076) (lf 14429642899)) (node (lf 7010609527555859234970) (lf 95661001654300) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15101304993) (lf 860264503768612872) (lf 15101304993) (lf 15101304993)) (node (lf 139105067180253) (lf 9002839847275296391180) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1564827) (lf 109956800512035) (lf 8707908153360427843666) (lf 1564827)) (node (lf 98530627489893313900199942) (lf 837765192095268910) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1098983323848310826) (lf 1908841) (lf 1908841)) (node (lf 3285391) (lf 7748461254658811691028) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1204363) (lf 3326229) (lf 8707773011286746021908) (lf 1204363)) (node (lf 15100813457) (lf 113262784577614) (lf 15100813457) (lf 15100813457)) (node (lf 13490512069) (lf 1116988373153185838) (lf 13490512069) (lf 13490512069)) (node (lf 16175145161) (lf 891820491177246788) (lf 16175145161) (lf 16175145161))) (node (node (lf 1138699) (lf 3391821) (lf 115459727441956) (lf 1138699)) (node (lf 1351112876378849292) (lf 837748701165731856) (lf 1351112876378849292) (lf 1351112876378849292)) (node (lf 131956429406352) (lf 9150485880549023481910) (lf 131956429406352) (lf 131956429406352)) (node (lf 1974511) (lf 8707529810309797806088) (lf 1974511) (lf 1974511))) (node (node (lf 1187981) (lf 3391869) (lf 9002857882564526833714) (lf 1187981)) (node (lf 101717107957911) (lf 819738700165857304) (lf 101717107957911) (lf 101717107957911)) (node (lf 9224371956933029609626) (lf 136347495596108) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 13872528070710125199416) (lf 9002677717688710758412) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 828750302635278484) (lf 878301994572759086) (lf 108864805060676) (lf 828750302635278484)) (node (lf 8389107741) (lf 900822184887795740) (lf 8389107741) (lf 8389107741)) (node (lf 1990891) (lf 860288693293219852) (lf 1990891) (lf 1990891)) (node (lf 1056887) (lf 8707754992490189996044) (lf 1056887) (lf 1056887)))) (node (node (node (lf 4630814725) (lf 3326245) (lf 91270471270436) (lf 4630814725)) (node (lf 1368103) (lf 1080987068958376032) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 1116992771199516724) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 15772246187) (lf 1062958370959122502) (lf 15772246187) (lf 15772246187))) (node (node (lf 1155085) (lf 3424599) (lf 6936804525309719674918) (lf 1155085)) (node (lf 8781505959233624260750) (lf 7896134284241535614992) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1089988771729391762) (lf 927843783054819386) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16443662547) (lf 93467615510536) (lf 16443662547) (lf 16443662547))) (node (node (lf 14161240211) (lf 878297594512916496) (lf 7231970454783723536440) (lf 14161240211)) (node (lf 66524279136309) (lf 9150485864056349065240) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332555702301) (lf 8043744299713359953998) (lf 53332555702301) (lf 53332555702301)) (node (lf 8389615675) (lf 6936723446222775697420) (lf 8389615675) (lf 8389615675))) (node (node (lf 15944730714125) (lf 102265520603188) (lf 8707854102468317904964) (lf 15944730714125)) (node (lf 175930450870304) (lf 5637767196) (lf 175930450870304) (lf 175930450870304)) (node (lf 6778560549) (lf 860277698713649172) (lf 6778560549) (lf 6778560549)) (node (lf 2023663) (lf 6272631656766815633428) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3424565) (lf 97867541135396) (lf 4765048839)) (node (lf 1908903) (lf 8855121781696298680336) (lf 1908903) (lf 1908903)) (node (lf 59928551710733) (lf 117653516156980) (lf 59928551710733) (lf 59928551710733)) (node (lf 138554371817700) (lf 14967079004) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 1171471) (lf 3539297) (lf 9002956955159259398182) (lf 1171471)) (node (lf 1089973376620322978) (lf 819738698689249304) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 12618104422856248672278) (lf 1117002666804346952) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 112434676557187076642734132) (lf 107761266884616) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10000416900) (lf 878301993096364056) (lf 8707773031077955321912) (lf 10000416900)) (node (lf 11585104750433446281258) (lf 1116976278525345816) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 778327) (lf 8265123247394833252438) (lf 778327) (lf 778327)) (node (lf 70926889558125) (lf 6936777489418304241676) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 221207) (lf 1116999922186387510) (lf 120959835799626) (lf 221207)) (node (lf 97926681115941660810297348) (lf 138546787287068) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7986798631) (lf 860285396771553322) (lf 7986798631) (lf 7986798631)) (node (lf 17249050865) (lf 9002758786880050085908) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 9740205138888510980100) (lf 3178821) (lf 9002857874867945439268) (lf 9740205138888510980100)) (node (lf 129205167022219) (lf 783705505637187600) (lf 129205167022219) (lf 129205167022219)) (node (lf 131405532717255) (lf 138546787287092) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040714415) (lf 6936606350433440595976) (lf 16040714415) (lf 16040714415))) (node (node (lf 9346855575561) (lf 3482023) (lf 8707746001783609655338) (lf 9346855575561)) (node (lf 64325524332597) (lf 783709903683698712) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626072694859) (lf 8855419050058031251528) (lf 67626072694859) (lf 67626072694859)) (node (lf 16712130743) (lf 9003001974662858768392) (lf 16712130743) (lf 16712130743))) (node (node (lf 7896026202252887867526) (lf 5100560412) (lf 8707746011679214305340) (lf 7896026202252887867526)) (node (lf 9224227823600260169882) (lf 95663149137948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876647) (lf 860288693024784392) (lf 876647) (lf 876647)) (node (lf 141304224719069) (lf 7748479264659274694668) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1826967) (lf 1008916280780783688) (lf 129757942218856) (lf 1826967)) (node (lf 118211393167559) (lf 95663149187118) (lf 118211393167559) (lf 118211393167559)) (node (lf 108807751488355205487820872) (lf 945860937054306354) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3350935) (lf 9002839851673342902292) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 155655) (lf 3326221) (lf 7453367392674450538516) (lf 155655)) (node (lf 2214830097) (lf 1135017065582231619) (lf 9003074085033454960744) (lf 2214830097)) (node (lf 118211393151111) (lf 819750795330633774) (lf 118211393151111) (lf 118211393151111)) (node (lf 13282196226605860028488) (lf 882806688410271800) (lf 13282196226605860028488) (lf 13282196226605860028488))) (node (node (lf 9731907719) (lf 3342661) (lf 8117450188125295378468) (lf 9731907719)) (node (lf 8633913991695749628042) (lf 900799095143563280) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893181585) (lf 1080987063388209204) (lf 13893181585) (lf 13893181585)) (node (lf 13577380161132323242088) (lf 76974940848136) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1224996691971784712) (lf 3277173) (lf 134151828045866) (lf 1224996691971784712)) (node (lf 64325524299813) (lf 837753097467363352) (lf 64325524299813) (lf 64325524299813)) (node (lf 138003542139091) (lf 9298239987019668127816) (lf 138003542139091) (lf 138003542139091)) (node (lf 16577650871) (lf 6567707499954620760076) (lf 16577650871) (lf 16577650871))) (node (node (lf 10330428896601853558792) (lf 13086916636) (lf 8707773033276978577468) (lf 10330428896601853558792)) (node (lf 8389107771) (lf 5100699676) (lf 8389107771) (lf 8389107771)) (node (lf 942115) (lf 909832137216704520) (lf 942115) (lf 942115)) (node (lf 139104664527069) (lf 9002857861673805905932) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 7158066364012550996100) (lf 3391773) (lf 120956211920916) (lf 7158066364012550996100)) (node (lf 417827) (lf 119859854393428) (lf 417827) (lf 417827)) (node (lf 15638012101) (lf 1080959575597416494) (lf 15638012101) (lf 15638012101)) (node (lf 7315742763) (lf 13154115652) (lf 7315742763) (lf 7315742763))) (node (node (lf 5033517067) (lf 3539279) (lf 129753378816036) (lf 5033517067)) (node (lf 25841409253391) (lf 8043681215233716191248) (lf 25841409253391) (lf 25841409253391)) (node (lf 50033483997203) (lf 1116992771199696950) (lf 50033483997203) (lf 50033483997203)) (node (lf 1974509) (lf 6936714436824497684488) (lf 1974509) (lf 1974509))) (node (node (lf 3422724115) (lf 3539325) (lf 9002902918560800620594) (lf 3422724115)) (node (lf 135801968418983) (lf 9150404799263056248856) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 1135024762163740748) (lf 68725987057755) (lf 68725987057755)) (node (lf 141303956283577) (lf 6936714439023520940044) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3959660571) (lf 107214061273134) (lf 8707773037675025088580) (lf 3959660571)) (node (lf 1548474) (lf 1116994970222805020) (lf 1548474) (lf 1548474)) (node (lf 8929278100447367282850) (lf 1004413776973873164) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 1007711) (lf 115458116829196) (lf 1007711) (lf 1007711)))) (node (node (node (lf 10000375941) (lf 3326251) (lf 7305676355290286866468) (lf 10000375941)) (node (lf 10847144912192639614982) (lf 684626310076760080) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416439435) (lf 1080966172666970164) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727060930637) (lf 1044946177043005514) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 42333143965709) (lf 3490139) (lf 8117414160427787976742) (lf 42333143965709)) (node (lf 16107552912) (lf 1080943082922999824) (lf 16107552912) (lf 16107552912)) (node (lf 51132995624981) (lf 7896134307331279798330) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 9002812823478508863496) (lf 16846315699) (lf 16846315699))) (node (node (lf 46731190542357) (lf 927848735286345744) (lf 8707709980683172020280) (lf 46731190542357)) (node (lf 8120639541) (lf 981868287690899480) (lf 8120639541) (lf 8120639541)) (node (lf 68725718491165) (lf 9150666037728258162766) (lf 68725718491165) (lf 68725718491165)) (node (lf 16980599019) (lf 6789167508031340363788) (lf 16980599019) (lf 16980599019))) (node (node (lf 51131384569869) (lf 5637570595) (lf 8707773038774536716358) (lf 51131384569869)) (node (lf 614467) (lf 136347495530524) (lf 614467) (lf 614467)) (node (lf 16443613413) (lf 9932890132) (lf 16443613413) (lf 16443613413)) (node (lf 8658067577) (lf 7305649324896429572116) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208351879) (lf 3391803) (lf 7305739405685070168100) (lf 11208351879)) (node (lf 1908901) (lf 819734300642738192) (lf 1908901) (lf 1908901)) (node (lf 12249124504285601153036) (lf 138546787221556) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 7584211023) (lf 15839518828) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301985295) (lf 3342691) (lf 6936777505910978658346) (lf 5301985295)) (node (lf 31339638579237) (lf 83568521084952) (lf 31339638579237) (lf 31339638579237)) (node (lf 135804116164759) (lf 9298086864632337252424) (lf 135804116164759) (lf 135804116164759)) (node (lf 138555110105330) (lf 8707754990291166740488) (lf 138555110105330) (lf 138555110105330))) (node (node (lf 3691175955) (lf 107212584943640) (lf 127555697705016) (lf 3691175955)) (node (lf 138001394393267) (lf 9150566928849641881624) (lf 138001394393267) (lf 138001394393267)) (node (lf 1827023) (lf 9298167939321234718810) (lf 1827023) (lf 1827023)) (node (lf 114852675792889672658288700) (lf 7231952416195958210572) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 10551960966120767406094) (lf 107214866645050) (lf 9003074068540780544074) (lf 10551960966120767406094)) (node (lf 1026930679425286276) (lf 1117012562409111580) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15638257831) (lf 909832139498405930) (lf 15638257831) (lf 15638257831)) (node (lf 1157563659344281824) (lf 7231925398996240449556) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 8560172037099036901396) (lf 1204357)) (node (lf 270361) (lf 119859854393420) (lf 270361) (lf 270361)) (node (lf 8486466154191170060422) (lf 900815588623450158) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638257865) (lf 14966784056) (lf 15638257865) (lf 15638257865))) (node (node (lf 10268778629) (lf 3293511) (lf 108862657576996) (lf 10268778629)) (node (lf 4093992973) (lf 963849490866274320) (lf 4093992973) (lf 4093992973)) (node (lf 16175079625) (lf 1135039055815114804) (lf 16175079625) (lf 16175079625)) (node (lf 1657395039200723048) (lf 6051198663690790535176) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9731956873) (lf 3375481) (lf 6936804531906789441586) (lf 9731956873)) (node (lf 1499191) (lf 83568521281560) (lf 1499191) (lf 1499191)) (node (lf 138003542139035) (lf 981897974504865868) (lf 138003542139035) (lf 138003542139035)) (node (lf 66528306077753) (lf 7305577262904345001996) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 101715094462613) (lf 123158389325852) (lf 129754989428796) (lf 101715094462613)) (node (lf 8389107771) (lf 123151745187868) (lf 8389107771) (lf 8389107771)) (node (lf 1990885) (lf 1044940126038065160) (lf 1990885) (lf 1990885)) (node (lf 9445872513900345131228) (lf 107761535320076) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483101701) (lf 3359007) (lf 8560280123490093989908) (lf 2483101701)) (node (lf 1466531) (lf 136352529055828) (lf 1466531) (lf 1466531)) (node (lf 1044945627757707400) (lf 9298167915131978907694) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 16846266603) (lf 1062957271447494724) (lf 16846266603) (lf 16846266603))) (node (node (lf 13624254603) (lf 3277139) (lf 8707908128071660404772) (lf 13624254603)) (node (lf 11745452199) (lf 9298059812248247402512) (lf 11745452199) (lf 11745452199)) (node (lf 63228026183699) (lf 1080963973643927606) (lf 63228026183699) (lf 63228026183699)) (node (lf 1990771) (lf 8117306057544056471560) (lf 1990771) (lf 1990771))) (node (node (lf 10134659219) (lf 3441023) (lf 127555295051826) (lf 10134659219)) (node (lf 9076653869361651925158) (lf 8264979098121896673304) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718605901) (lf 1080987063388209228) (lf 68725718605901) (lf 68725718605901)) (node (lf 9445854497302812360888) (lf 90169349013516) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 6107389979) (lf 963877534318641198) (lf 8560235113882099269700) (lf 6107389979)) (node (lf 2064573) (lf 109956800512028) (lf 2064573) (lf 2064573)) (node (lf 7047258181) (lf 14966423564) (lf 7047258181) (lf 7047258181)) (node (lf 2105591) (lf 129751768203276) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221666949) (lf 3408175) (lf 8707628904894762926116) (lf 13221666949)) (node (lf 12282290311) (lf 6862873421732043227152) (lf 12282290311) (lf 12282290311)) (node (lf 1053955576127045770) (lf 963880277192015924) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 110016824881924623630630988) (lf 1098989372571549770) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 81000833945388945089052676) (lf 3318163) (lf 107763280150566) (lf 81000833945388945089052676)) (node (lf 63225610018867) (lf 8265123208911926280208) (lf 63225610018867) (lf 63225610018867)) (node (lf 64327672045637) (lf 9298276008120105762874) (lf 64327672045637) (lf 64327672045637)) (node (lf 68727597867093) (lf 7231970428395444469768) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 83418980732527781374738436) (lf 1008913528579162128) (lf 107764488110136) (lf 83418980732527781374738436)) (node (lf 16711622839) (lf 1134990677303197720) (lf 16711622839) (lf 16711622839)) (node (lf 15034196186) (lf 1008926169741606996) (lf 15034196186) (lf 15034196186)) (node (lf 16846315707) (lf 7453250294686092181516) (lf 16846315707) (lf 16846315707))) (node (node (lf 85837127663781805736280076) (lf 123158389325876) (lf 129755660517446) (lf 85837127663781805736280076)) (node (lf 1663171) (lf 981897974504865820) (lf 1663171) (lf 1663171)) (node (lf 16443547813) (lf 882810541331480612) (lf 16443547813) (lf 16443547813)) (node (lf 8658034801) (lf 8560027921910960783380) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 13356032135) (lf 3375425) (lf 9002839860469435924516) (lf 13356032135)) (node (lf 1908873) (lf 79170474573840) (lf 1908873) (lf 1908873)) (node (lf 12322920488879339913230) (lf 1080977167783411764) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194343) (lf 1062977068226936936) (lf 16175194343) (lf 16175194343))) (node (node (lf 11745222795) (lf 3342697) (lf 7231970447087142141994) (lf 11745222795)) (node (lf 33538661834773) (lf 1080947480969052184) (lf 33538661834773) (lf 33538661834773)) (node (lf 1108007568553951382) (lf 1080973869248577608) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023543) (lf 8707809033486695284744) (lf 2023543) (lf 2023543))) (node (node (lf 12282175639) (lf 1116999920173121560) (lf 9003002001051137835064) (lf 12282175639)) (node (lf 102816351084699) (lf 9150666008041444212760) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 105012756471820) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 139105067245805) (lf 8117396131735627300876) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1564833) (lf 109956263641155) (lf 134154512400466) (lf 1564833)) (node (lf 47834058006599) (lf 1117024657037197340) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 990896932791222314) (lf 16577781927) (lf 16577781927)) (node (lf 3219847) (lf 9002812830075578630164) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1204359) (lf 3178773) (lf 9002902902068126203924) (lf 1204359)) (node (lf 794657) (lf 131954482479180) (lf 794657) (lf 794657)) (node (lf 40136939708425) (lf 9298059828740921819182) (lf 40136939708425) (lf 40136939708425)) (node (lf 15638241481) (lf 12819333180) (lf 15638241481) (lf 15638241481))) (node (node (lf 13490069641) (lf 3260747) (lf 111061680865316) (lf 13490069641)) (node (lf 7315365925) (lf 819734302656217104) (lf 7315365925) (lf 7315365925)) (node (lf 131956429406408) (lf 900819986133090358) (lf 131956429406408) (lf 131956429406408)) (node (lf 16175194349) (lf 7748299118475156291592) (lf 16175194349) (lf 16175194349))) (node (node (lf 9731940489) (lf 3539321) (lf 103366038880306) (lf 9731940489)) (node (lf 11437512781245968597014) (lf 1116976278525083672) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 9224371956933029675210) (lf 119852807913548) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259515448) (lf 8117234002149041668108) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 101715094446217) (lf 138551552344092) (lf 9003002003250161090620) (lf 101715094446217)) (node (lf 8389107765) (lf 100060658843676) (lf 8389107765) (lf 8389107765)) (node (lf 1990887) (lf 1098983321566609416) (lf 1990887) (lf 1990887)) (node (lf 9335178535360133824700) (lf 9002893890470824935436) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630618117) (lf 3195173) (lf 9003056024455457079316) (lf 4630618117)) (node (lf 10773348927598900822020) (lf 1008926176385433690) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 58829979623499) (lf 963870381587218484) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040943787) (lf 13288333382) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624369291) (lf 3490133) (lf 93469628776486) (lf 13624369291)) (node (lf 16040452263) (lf 1008885487811264528) (lf 16040452263) (lf 16040452263)) (node (lf 102158438020455122562727954) (lf 9298276005921082507318) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 111830139851395719213236274) (lf 91268592222216) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12013723795) (lf 878285499884830736) (lf 8707854092572713254962) (lf 12013723795)) (node (lf 1515577) (lf 900803493995544600) (lf 1515577) (lf 1515577)) (node (lf 68725987057749) (lf 1135039055815114828) (lf 68725987057749) (lf 68725987057749)) (node (lf 1153058410180968632) (lf 9002749775282748817420) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 14698111115) (lf 1080959579020197934) (lf 129755526299716) (lf 14698111115)) (node (lf 175925887434784) (lf 1117002666804314140) (lf 175925887434784) (lf 175925887434784)) (node (lf 7315693605) (lf 1062926485121916940) (lf 7315693605) (lf 7315693605)) (node (lf 2056431) (lf 9003001976861882023948) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617319431) (lf 3162419) (lf 7231925407792333471780) (lf 2617319431)) (node (lf 12416508069) (lf 684626313834856464) (lf 12416508069) (lf 12416508069)) (node (lf 42336231399437) (lf 1135017065582231604) (lf 42336231399437) (lf 42336231399437)) (node (lf 1135039063399416036) (lf 1098993770618060882) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9664831626) (lf 3473761) (lf 8117459196424061763622) (lf 9664831626)) (node (lf 102816619585683) (lf 9298275985030361579536) (lf 102816619585683) (lf 102816619585683)) (node (lf 12544308438262509879316) (lf 981894675969966152) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 112434676557187077582258228) (lf 8560136001704948105224) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 83572884127876) (lf 83565232750616) (lf 108863999754296) (lf 83572884127876)) (node (lf 1531963) (lf 981868287690965016) (lf 1531963) (lf 1531963)) (node (lf 16913268957) (lf 1135030259721961556) (lf 16913268957) (lf 16913268957)) (node (lf 9298289549712696230074) (lf 8707628891700623392780) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 270359) (lf 900827140072210486) (lf 8707908146763358076998) (lf 270359)) (node (lf 97926681115943860034904130) (lf 123151745450012) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 7047274567) (lf 1098983323445657636) (lf 7047274567) (lf 7047274567)) (node (lf 1056881) (lf 7231871355800711905300) (lf 1056881) (lf 1056881)))) (node (node (node (lf 40133315338245) (lf 3506497) (lf 8117414159328276348964) (lf 40133315338245)) (node (lf 90068884532267569981440010) (lf 783705503489703952) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 16040714439) (lf 123151745450036) (lf 16040714439) (lf 16040714439)) (node (lf 16040943791) (lf 6051162634893771505672) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892968591) (lf 3408241) (lf 9002857878166480322602) (lf 13892968591)) (node (lf 64324987412501) (lf 6715398552731947221016) (lf 64324987412501) (lf 64324987412501)) (node (lf 51133398278219) (lf 8265105225299742343240) (lf 51133398278219) (lf 51133398278219)) (node (lf 16712130803) (lf 129751499767816) (lf 16712130803) (lf 16712130803))) (node (node (lf 12282159239) (lf 107214597963804) (lf 107764756545596) (lf 12282159239)) (node (lf 9224227824150620029098) (lf 900815587817930780) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1153045214564941984) (lf 630578720997998600) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 139105067180221) (lf 7231970430594467725324) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1826971) (lf 109964249694280) (lf 127558113624156) (lf 1826971)) (node (lf 98531217785703672605851654) (lf 900815587817979950) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 66528037642343) (lf 860288695843356722) (lf 66528037642343) (lf 66528037642343)) (node (lf 3293443) (lf 101165002326036) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1335435) (lf 3424537) (lf 115458653700116) (lf 1335435)) (node (lf 123156108083344) (lf 963883583041880142) (lf 123156108083344) (lf 123156108083344)) (node (lf 110514274869385) (lf 927837186387722286) (lf 110514274869385) (lf 110514274869385)) (node (lf 16712016073) (lf 909834889686761540) (lf 16712016073) (lf 16712016073))) (node (node (lf 2885787659) (lf 3359055) (lf 8117513238520078680100) (lf 2885787659)) (node (lf 1351139264657915916) (lf 8264979093723850162192) (lf 1351139264657915916) (lf 1351139264657915916)) (node (lf 131956429357200) (lf 9298059833138968330294) (lf 131956429357200) (lf 131956429357200)) (node (lf 16175177961) (lf 9002677715489687502856) (lf 16175177961) (lf 16175177961))) (node (node (lf 10805715081) (lf 3416479) (lf 107764085456946) (lf 10805715081)) (node (lf 135802102669491) (lf 7600878297068635340824) (lf 135802102669491) (lf 135802102669491)) (node (lf 9224371956382669815962) (lf 138546787287116) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775554793) (lf 6125057699778824273932) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 828746454143238280) (lf 878304193596047406) (lf 8117459212916736180292) (lf 828746454143238280)) (node (lf 4094074909) (lf 102259682131996) (lf 4094074909) (lf 4094074909)) (node (lf 1925315) (lf 882810539720867852) (lf 1925315) (lf 1925315)) (node (lf 1056879) (lf 111060070252556) (lf 1056879) (lf 1056879)))) (node (node (node (lf 9463472261) (lf 3162407) (lf 8707610890496253411364) (lf 9463472261)) (node (lf 30239724199943) (lf 1117015865977405536) (lf 30239724199943) (lf 30239724199943)) (node (lf 99740291179273090748661770) (lf 1135007169977434164) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9224444023324234301610) (lf 13557555274) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957195) (lf 3490135) (lf 101166210285606) (lf 1140957195)) (node (lf 1433745) (lf 8043708236831480463376) (lf 1433745) (lf 1433745)) (node (lf 1089990970752647314) (lf 102260219150394) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16443662515) (lf 8560054936911655288840) (lf 16443662515) (lf 16443662515))) (node (node (lf 14161436819) (lf 107212047810576) (lf 7748479288848530505784) (lf 14161436819)) (node (lf 3825655833) (lf 9298059816646293913624) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057693) (lf 8265105228598277226574) (lf 68725987057693) (lf 68725987057693)) (node (lf 8255332443) (lf 7231871351402665394188) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129505521677) (lf 107214866432052) (lf 9003002007648207601732) (lf 51129505521677)) (node (lf 175930450837536) (lf 117653516156956) (lf 175930450837536) (lf 175930450837536)) (node (lf 15906709733) (lf 860280997248581652) (lf 15906709733) (lf 15906709733)) (node (lf 2023615) (lf 6567779561946705330196) (lf 2023615) (lf 2023615)))) (node (node (node (lf 9597689991) (lf 3359031) (lf 8560090981101837107236) (lf 9597689991)) (node (lf 12416508041) (lf 9150269686876188377104) (lf 12416508041) (lf 12416508041)) (node (lf 59929625468997) (lf 119852807847988) (lf 59929625468997) (lf 59929625468997)) (node (lf 138554573168868) (lf 15570821224) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 1140973579) (lf 3162467) (lf 120957419880486) (lf 1140973579)) (node (lf 1089971177395601554) (lf 837753097467166744) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12618104422856248573974) (lf 1135017065582264392) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 139104933028083) (lf 8117450172732132589576) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10201768068) (lf 900827138058944536) (lf 115461069619256) (lf 10201768068)) (node (lf 11585104750433446281242) (lf 8265105198911463276568) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 778319) (lf 8855446079352376918102) (lf 778319) (lf 778319)) (node (lf 68727329366109) (lf 97865930522636) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 221199) (lf 1135007172595253302) (lf 127556905664586) (lf 221199)) (node (lf 97926681115943859833552900) (lf 981902372551442460) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 6912794663) (lf 860288695306485802) (lf 6912794663) (lf 6912794663)) (node (lf 17249050849) (lf 93468420816916) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 9740205143286557491204) (lf 3195205) (lf 7305793448880598712356) (lf 9740205143286557491204)) (node (lf 837765199679471754) (lf 8264925050528321617936) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 131405532717199) (lf 1008923970718318644) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 7231754255613330292744) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143082815497) (lf 3506545) (lf 8560181056392919564330) (lf 18143082815497)) (node (lf 31339638464533) (lf 8264925054926368129048) (lf 31339638464533) (lf 31339638464533)) (node (lf 104575551798932480008470554) (lf 8855446071655795523656) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16577880279) (lf 8707908112678497615880) (lf 16577880279) (lf 16577880279))) (node (node (lf 1253401) (lf 10939367452) (lf 9002893916859104002108) (lf 1253401)) (node (lf 1548349) (lf 1008901980485435420) (lf 1548349) (lf 1548349)) (node (lf 942183) (lf 860290892048072712) (lf 942183) (lf 942183)) (node (lf 141304224719037) (lf 103363488743436) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1564815) (lf 1080973872671359048) (lf 134155988795496) (lf 1564815)) (node (lf 113812943986823) (lf 981880382318608430) (lf 113812943986823) (lf 113812943986823)) (node (lf 13282196226605860044900) (lf 12819251250) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3178761) (lf 7231970434992514236436) (lf 3178761) (lf 3178761)))))))
set_option maxRecDepth 524288 in
private def p37802 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x994834803d0442021c946916b0b52164c2c8802724aa22143fc883b046e0c2c17a8ff70266444292ac3c324e60f7c7fb84c9026a457a089c5910b16104c20a840f22ad042e089812f02160342043c5930b22002c00b9255255a17448a780371eda021c06852ada4aa41a401a92ad1ed94abe2e585c920d200f48a7529986d2080293dc90d11e1495694c925524f54ab6005929a8227044c068525580c642fc111806100be005c005928d22d616a42c9858f1c16383c11b830b060e0bd47fb914122220b841b1836521d60804145819324aa3db2953c223251a45ac2d485930b1a17442e4906922d208dc146929f852e0bd495390eaa53301948ab8055002e4a7c8a79299255717448345299802e01540329157253e453c2e4916925324aa614690eaa53f20ec3fc8885106a1fac44485d7078a4a348b585a90b22163c20a83f907ba136c26484bd22bd4a662c6859300ca455c2eb8063217e20d43f5883f00aa088c12282a505051d863b086daa51b16a42e385cf0b9a45a4834914f078600f4946929f255220dc41d92990fde1fe42be88eb110a0f6c3218600a5534a342e790690b9a453c01e82210b8e45a42d485930b2216347058e0f05320a3414b8f6d21d64504141828505620d8c888823705e63fdc023925501a2488410c811503414a7e94685cf20d217348a7803d0442171c8b485a90b2616442c6858b0826105420d929f22ae3b2c7fb8065081a11c48ad862525320a348758237052e0bcc953c28522820d8c88845838826160a952c45508c64a8e8ad80af1ed94a6641d87f9110a20d43f588890b9e41a42e6914f007a0f0c2e091670b5216442c692991fee4a7c1ed845508c6456c7b6804701a6045c76592a1889e11ac23891570bae01641fb529f8b9a453c2e091670b2616442c58e0b1c1e104c20a841b22ae3b2c032840d008211e4013812f0326047c04d529990761fe444288350fd6224c2e790690b9a453c01e83c30b82459c2d485910b164a648ad845507b6104c20a841b22ae3b2c032840d08d610fc0508f6d253b00fc94dc11701a54a662e6914f0b22163494d929908a14a6e2e790690b9a453c01e83c30b82459c2d485910b160f7420984150836455c765847100ca103294cc4cb09a24a5a457c8af09a6133494bd1650a0a457a457c8af120e49ac36d875f22c94a5614c9068a5271764948c255217d4a3e383817b06614a2e2c9858f250f0d8c17045838b06456c93cc0b9015e43ac7b68293051645a42e590688b074a1c93c928b110a1fe441d887d0fd6224c1e185a90b1602740108015001a382c70784150836455c765840d081e11ac078843f0b0618ac31290eb22d202d42e585c720d245ac090809b02e208dc100830b03263fda93cce0b1c1e00dc01d80311eda3fdc76580ab24f14a2e945916b251b171c2e79284a5170f0c9398ff725130074006815ca50f459c2e285bf250b41a493f9168a507457c28284bea503224c48c887ca4ff0a3414c90eb015a3db21f2c021001a0f9293ec021001a0fa293dc26520d149e600a800d0152045c93a809aa4ef0f0c9398ff7003a00347058e0f07b600dc0188f6d1d9602a40ab92758326063410052738b7200ec26a83dea4e313340948152a4df1c1c0bd84eea4db082c0f3856d105e24ac468526b89ea14148af83c90d6204a425b5269907223cc40c52678e3e1c943e2526580960f9a931c1650de2062438d92619042236c48a415f8e92146a0acc15f001e056292fc0ad01a149761e7863d0172113a92dc75306ed49660569257855e0a0a92ac155003a04bc921c11901a104be098812f0401457627487089e7f3cfc41f400581f6490c00247998ace19f424047978f2e1eb43cc4845845e45723fec7fd1089492e421888f919e223a921c02901b5001692580e324860012929c7ab0d1e24a4915c92b11e901de48c8892800b01dc018802b000a48aa928c7eb1111493e4448f3f923223a2002c0051e7d49362e483eaa49700ac0178f2ea49305c410052478fea22ba922c5d707ed490e014923ca4831fbc4754f3f84aa3cfa445c7ef111548fe1e583e4a47b17449174005800200142ec8245107e1fac4748031005600a41318f67245e16a42e786030e1e3e5a91dc3cb07d148ae0158031005248aa91cc3cb07d5210648d8840a46f170c1e5842707cd48d61e585cd07d548ce099815c91331fe444c5231923220fa917c229047548ae114922aa45b04d40ae522b847617142e88f92a4530424913c8d7101f23f4407522582ea05e4013465f8cbe163432d522382ee05cc013522182da05ac01346ed81c6041a046c13305bd021e043808d004d040606281008dcf1bb42c786e6964f0d1c19c8345164d487e11582b904fd48768a784c322bd457609986bf05bd452e90e915d08c6452a90ec45d08ae454a8bac46322e9465690e8f8508c2465290ec46308be3e0290cc41508363b9290bc22b0b2e0b641295115a22a485c90c907d05ce447288ad11505fa0b9417c9060a437128c506521985d60c0482a5217a42e445688a82f1060e414a88ad06f05da445290bd063221e0bd48a4521580ce01ac1005213869a05bc0cf521180960faa907c04702b94836906920f005600bc780520fa41a3a3c01a8e74a41b00b401980391ced482e9058faf08c247e2905c46308be3eaa904c2170775) (ReplayFast.packedGroup 6 0x23660578450912716fc3188658911321dc41fc8db11b1206610b83be90031d0c0d7835e8ff30ec43a987f58cda1f123f8c56307621d543e243e7809e0f9a3f7c6c9027e0b7a3f5c6b90b4e1be4374415385ee135409381528d9b16c411b45c58bbe01741fc4583843206821ebc07d022720dc085c91b1001021e089883b0ff2221404391670b86453c2df916907ae11548ad92a5010e459c2e285bf22d24a547b6810b253a3b2a1ebc08722ce170c8a785c50b8216fc8b492951eda0f0c834803d22d616a49398ff7008e49540ae410b810e459c2e1914f07861714834803d0b8245ac2c8858d0216105c2c14113810e459c2e1914f0b8a41a401e82210b8245ac2df91690b52164c2c68237051a49fc94f40878bea021c36682710d9a41a408985c907ae45a232dc11d058d161608e80d487af164c2c6828d24fe495c8754113810e3b2c366906904421614946916b0b52164c2c7865b022608dc185830705ea3fdc8a0911102660b8416f836302f643ac1458f6d008e1fba089c65b010e3b2c8a7841b251a16141eb915b078e45ac2d4883b0ff222141ed83dd08ae135426487eb1eda3fdc8af806f008e044c27287ef82ae068410c80da8cb7021c765914f083617d4366928d0ba616141eb915b078e45ac2d485910b1e162c3f5806f081e104423b84850cb620ec3fc888507ba13542648ff722be044c25e465b810e3b2c366906904421614946916b0b52164c2c7858d1c16383c11b830b060e0bd432d8ff7228244443bb878302660b7c19387c48fd7021c765914f08361b3483482210b0a0f5c8ad83c7251a45ac2d491570bae016440c87eb0fe203ec03e880110061fbc3fc883710fe23b43fa4819844220d443e88e90feb08dc1ee86d30c051fc60438ecb22ae01642fa842f229e106c366928d0ba616141eb915b078e2224922846b0d4e126a366c0871d9617448a7841b0b0a0f5c8ad83c70b52172c8b4845507b622043f888f10c4a1b343fa864e8d9b16a4946916b010e3b2c2c283d722b6172c8b485d1229e106c1e3845507b621f43f588df10fe1fbc47592910446176495b86cd0c051cde3a587c48e671cdc3d787328feb20642e59169010e3b2c2e8914f083616141eb915b078e16a422a83db10fa1fac46f883f251a45ac2c9858f04aa1fd485f85f700ae091c95b830f0d664ad416f91109033088c94847f58b52021c765858507ae456c1e385d1229e106c2e5916908aa0f6c43f87ef11d64a4c3014585806200bc955914e87af49e42c8858d07ae0f142c1d15708e2113a2c0c7dd0f1d0f5e93c83d7229e17442e4906922d20a647b683e5809603621ebd28d22d649e40438ecb0836042c43e87eb111216442c692a0821716a42c8858d07ba133c264929708a1021e04383d70216453a1ebd28d22d60f94358915f0b0a1604043809d003a16a42c8858f1032459426792870b060f5c43e87eb11261fd47b680af2516456a3fac81922ca021c94383d30fea49aa40cd28d22d60f94358915f010e00742c8858f1032456c05792830a0a3db4260803709b64a348b586b122be14142c2857f0b5216442c6844b08d611c48ab841507ba0fcc457d25110f92066043800d103222bc7b6528b888213d425f526ba51a17d413285d290334a348b583e50d664444043801d08ae1fd48b48819052643aa40cd28b053645021f2c08707ca45a42e4914f103249ac87580ad01724aca943c46108a64a8a935c81907ca45a42e590690b92453c043926b05124502941c5910b1e1324941526ba4d63db423091650d4e49de3c6865ea4d70034457c11501b520661f291690b92453c1e185cb20d20884043928d22d616a42c1881910fa1fac46f87f51eda02bc056915b21d618ac95647f58b524a348b580870b92453c2c18819110a1fe441d85cb20d20884957801d0b26163c3fa90eb046e0a5417a9141250e44423fac5cb051641a21f2c087251a45ac2d483e520d217448a792a50b06206443e87eb0fea456c05c80af21d60a4c7b6481987860f6c01b8f6d015649da3fac625010e0f9483485d1229e4a941e1809d003a00542d4889311be10fc235881922ae175c2c482250fea43ac8a080ad05363db240cc5910b16108c20647f5844a089c875928b22210f963208087251a17d411885d3021710a41f24087a51a45ac2d485930b221634043826520d208849358819229e17240229169004e042c7fb8039256a096c85f85d9254e20d441c87eb0fea237c45792b7878e18942c448af915e456a95ac6b10d66457c09f9110a5631d7c26986da915f22bc228410b84ca41a4946916b010e164c2c8926b1032453c02280270b92042c8b452ad8b12176412d90be8217382c707829902163db2935c5930b220c2c17a8ff722220104099802690334ab4946916b0b22163495888350fd622a440c803f00823db47fb845708c213548ad916524d6114240cd2b110761fe444288390fea2064956826520d200f41e18087251a45ac2d485930b22162c013812502263fdc26a83dd02a2104c20a817f22ae026c206811708e24ace7b6845722b5044e092883b0ff2221441a87eb11520f0c946916b0b5204cc09a911122be1acc26484b507ba136c08952b184ca41a401e82210b5208da956c26520d200f41e18221251a45ac2d492ad00823fdc1859273110a1fe441d8236a55b)) (q (ReplayFast.packedGroup 6 0x201643688048fef233c3fb48b1919e22c247dc8fd11f5228e47e88a290a323f4428484b91fa212a35bc9130d6d22d648988b490bb244c42e48bd922622f2481c91f1239230e48f88c2913b247c44e4867923e219a424c91f1091238649588e08ff724ac3fd48c19256230245cc92b1171227e495889e90cb24ac432485f9256217a479c8f3120d233647988cc919724344654895921a2252419c91910651fa648c87e89153246445447ab92661eaa473c92d0f55239649887aa91c724bc3d548e192521eaa35bc9030d6d1626471858891bf23842c4483391be1622418c8e70b1120be472858883cf20cc0f348159062079a3fdc82f03cd04b640a812c80131fec00447f78fee00223f9c7f300111fb63f680088fd31fa4004532d809e48e2280c55b0a0113762ae84dc89c3157427044df8aba137a237c55f08dd10f61e3843c88830f1c220443b878e10ea25bc3c9096d15b62ac856c8ad715642b5531d845a4c72926c3cb24994c6e2b1931aa657085c98a530587624c121f4c3cb07d1057e2b1815ea5cf15849735211879648421f5c3cb07d54b062b292c0a5bb0ec496e52e587a24b922b7c2150add20663ec8818a5170f3c94548d9879e2362939c3c324e517161e285c487cf0f2c1f352658796499292dc3b124b50af61da82bc8903159c240427f845a09fa141c22d05050a0611682808a2f158c28b43e387960f8a226c3cf0899112e1e7844a811b08bc046432f87660cba199c3b306650cd61d9833489730f4425c437d87620df21bbc3b106ed0dd61d8837484a708ac1294285845a0a1290fc0b1243d0b6e11782da85bf08bc16f44c187a2130225dc3d10975103e1e6840e89e7159427944f18aca13c2277c56509dd0cb61d9832c86630ecc19842e3845e0b8a16ec22f05b90b8611782e0850f08b41434411879a1042206c3cd081910261e6840888170f34205444f879e113a228c3cf08a112fe1e884be89d7159427544ed8aca13b22bbc5610aed147e2b1851e8a37158c28d45198ac6146228ec5630a3903ce1e680f2a62f0d4498b52cf845a4b3a937c56524dd1fbe11787eea51f0ecc9475237809648da994c04f24694c9e2e086e4903f244c40f4101840e0314080932583be07227eccfd921c94c8e01d83dca643165c37248bf91b622fa431c91310c53f761ee888512113f5e7eb8fdca63f432485a82931e794c7615880b105054c6e0db815ea633018c037842e81e701bc2f8841081df03cc077802687bb0f0c1ee531787661bf40b78330a62b15643ec856ca6230e1498850cda19a1334264900aa19b407c26a91aa897b0f4425e4fd9a19e13547ed4fd79fae3f6426a90cc9faf13342648fd6a6270e64988c5392611434e0b890d2a61f08241c281a7039946b626691ac81d306dc074820091771f442ae930709462304461892b123e234445d856d03ae1372986c7d10a724bec985c20b11ba0734416c87b10594c2610b92f0a60f06bc3a184a30a014c163a58376a607031448d81ca9f9b3f348418fc5098e421a2b8c5590ae10fa602283e8a60319bc33685a6a5ff0ecc0b7832ca5fb2354488c91312214bee2ac820b0a7215b27d2c45508c63e928f9d033237e132c8f952f98f5e1ed43c752f7878600ec0a892af07b912f636484bca1bb0e641c18ba6a1a71594381840109e13f767ee90dd0996434a25ec13f09794bd6217847108214bce7be8f0b09963dda978c5590fb215b444483bca5df06a425184fea5db011c92f52eb8ac2086c3ef857686f30ec41bc52e983d207c40cc52e7843615da423c86d108d0fae02883eaa5cb04d425f52e385c6009c13c81b506f517ae2f785eb0f890b4e11382d2a5c3132c76e52df87a204d425e52dd8e960de284fcef3098e3baa7e6d09f1f92130c7e6509f89a2132c84f47f58fba1fd296dc3d109794b662eb80590c064b5e03f88ed91da200e4678802a5ab038c15652d38b12091c3fe88e686f70ec41bd52d187621d2c1bd52cf8c7a02e414252cd8f8e1b443b3423b8452173c11d52cb8b5e180a964c67b0cee169a1ecc3c307b14b1e217847708213e8e55080c517553e867d091b5083246727d0c41b082e473261ecf6d03063c5258bcb17187a3e4422a8fb4987b2c5c61e84531f293e2e20d85af07b930f622c8b179f463e8422f8f8a960b2c9c582833f069630f2582cb27162e0d0458252c5809a0552961c7b50f5a1cd2960c17109dd4afe1d886bb0d7e0df28dec45b08ae46f295ec037256d4aee0f481f103354ae61d886bb0d7e0dda95ac22925694ade2da83de910b233c442481b83d207c40d046a9919e206a34dc6a90d361f1295ac04904754ace3c586e6a55f221c40ec86d10394ab60a581cca55719a407182aaa54f247448f88f6a54b1f2c10b92a387360ef2950c7cd077515be2ac87d50add1cae92b87db0f891c8e391872b0f894a7e15e80b301ee113a42bc91910ad4a5e324864b1a65068e0d185bb0b6e47120d1d08b0b6642320cfc19f03d6068a94ac10b10fd4a4e01883daa51b0f3403480f708214a2e057844ca50f21bc426c92b10994a0e2ac856f039649fe4698827923e209a93cc171034149ae3ea85590cce11bc347922ba456227a92bc7470e8a169a06dc6350cfd035e06b800d01b5495631c844f0896007c3a685a69237077c08248f18352140a475c6690d1d) (q (ReplayFast.packedGroup 6 0x4f9e03c93eea42f485c9f3544b84920af2a0ac169282951261b083bd288f219c4385445815a510e3198282a69b085c9a653758e864dd2a20c339153550fe35f86e8a87b084c95587d7109a21bc1df543b835214b495653df91c24f7a48dc207102220ac48d5283a50650e69138104a86f103c24053e3a7c60412a1ad39f020d50ce01f80d0a863171c372542f80ae091aa16c079031150ae31d8284a853082c941542790d60732a12c0410135508e0b9832c9147228c46b542185962002a0fc2cb06bd507609982daa83705ec278541982e213c2a0bc3d1079e1462a0ac6f50629504e0db851ca823005c0aa540f8f92081c32492b7818a4adaa06c073020d21ae415886aa817015c2ec92e2a81305c494f5407a482237a0d5c1ab06bd5016920887ea49b012c92653c787624f1aa01c04125de009aa00d191200213548bb53ff808a48fa9fec81f10e60efa9fdc5ed081d4fe62c6859d0dd14dee141827f0c7a4dea9fbc2c50cbd4fd62e5922ea7e74eec23653f18b821ba29dbd227276932361de81cf191320ac43b4c7181ca0412632c5cf0dd12e4e9d183dc952b2a545c9849519112e4e9db8a95191a1f5c644848b18e2199c632864b0d1a240443c935707322e4a9dbc20917253226644821718ca32249db8b92a7df058c0c453ed87064e929f5c7df0aed4fa635e92dea7cf0c9416f53e584020c9415e53e3901e20529f0c8c311414f7e47a868ca7bb08542b853db8b9a1ba29ecd3d70ae14db61f6846e902719a407188a7113e204c42a88f526d94f5e33480e311a2235c426880f11f64db6955936d02094f563d787b50f294f4e3e6839b27494f463ef874b0f294f3e44f846ca79b1bfc3e253cb88664f26335846ca78f1d3c1bc86c38d861f129dcc66b05554db6149868c992301349174c858c0631ee920883698071d4c1bd4a95952a2e4c63293b926da1ab4353848918e2300c10380c701ca041440788751012227c63d866b08da10cc642936719224f163a4854d0f294f0e38387f0a6db323454a8b9318ca031c10387d707324e0c0ef936ca783038c33492b6a77f07cc96853bd834e0e140e75367873a4d9a9ddd33302094ee654a8b9318ca081c64493b78a7a0e6497853b581c604129c9c39d27254ece3198280a763173491d52498aca49229d7c7cd275b0ef43b493ab920621c29d4c86d0a014e9610980c92705300e1608c02a6b70134138533ba6761a3263dcc7b191a0b1454a82c11806038c5c98209075e0e9c062935b19120dfc9c381050f3e202444f8c65274a122463853a58e964e9263dcb9306fe31ec54a82bf180631943258669270131ee5c9820706fe4d7443b8811105631940638c7b12354d6e5c9935b18c94e76062939ca74f012c91f53818fae4e029d2c46d086210cc642854d26f54e8e41e8886a74304249cfd2270ae14e760718275020a4aac4268808a7371d0c2198502a733039c237536da6ba21dc415820918ca031c9b653978c924ada9cac53f24fd4e4e104853f25e14e463aa851ea4ff082c062856f24fe235c0ef880f02094e3e1f7938d8dea05a426f534b8cce4d2a9c5c0e508de106434753898b1e0b7a9c3c0e327054e1602380d2a7070ef49aa8104a7034d749bfd33f0d194df64608824a6f706e428e5379905a249a9bbcf5105324412414c82902094dd60d78502a6e70b5c196537183da07e40cd536f82de0cca48dc91b039d4db663d81cea6d717241f15369a6aa0ef29b3c7cd07794d96333846ca6c717c4207527f841649fa9b0c84d05554d7e0dc87550a39208e3de84f08d23208c464468b8d221e7c345535d84124d5a9adc37f26b3082c29e92f0a6af1f5c1de5355902221da9a9c21726a31f641de934f90ee20fc2b842a3877a0a8c4258874a69b1f641de527f8ade49fc0e7534b81ca11b29a4c8fb0d1d4d1e05780d8a68b073c93f856ca6871d2428e53418cce0fbc237533f90f2240299ec7e910f931ee2a18c7aa6774cd42b84821904221da99cc4a30a014cde2b69335907e23fa999c89f10114cc633582ac9053203c414532fa48e220a983c73b0a014c0e0fc81a0a5eb15bc9138106a453085406492290ad94bbe02f806104014b8e3fb882ea5b348a42b752bd83ce239295bc1050d1a4ac64098900a53f0ff4278529381ca041a941c7cb0a7e15b2936c83f0ad9496609f86c905c149560059245802e05728dec22f25c53e2e103930292670f3c97a49318ab249b245dc6f1117524be20c92d8925b082c941492b879e4a7a494c55b25dd247e2d992b081d3158c074491d8ab64c1a48cc45d2379244e23192bc921b00c47c547f58e8e1fd2483c3c3256d23f61e1929291e3156c47848db878a4912366c2210d99233e1e7925482a700ec0a948c7845a496213bc22504ed110e1e3844290f7084c37643f3878a0fca1fcc3c507f1091e1118246848b088c12242438446090a21fc3c7087d08de110823685ab089c16a43db87860f6a1efc3c307bd12d61e484b487eb0f141fa43f7878a0fda1fdc3c507f512c61e484b089670f2425944ff8ab613fa281c55b0a0511b62af846c825b21ec096487990f621e242ac87b10a9208e43d8822902721ec40941e791b6079a45bc8db116d20ae46d882a914b236c452486d91b6231a408c8db1021208646d8820801321b4004483d90da20f2403c86d100d) (ReplayFast.packedGroup 6 0x18c6e585b10b5e373a6e5ce290b7a3752031c09f00c637626dac5950ca936962e38e029b1f162c2ca86589b070594a2d8c7ba4c2061246dc59d0cb90fae2e387870dc5097e28284b880c737441f58c7b00c6369446d8e5f1b06097c6c7870b172700f45c982369b1f105401e83b306aa05fc11b883b1006362c6c3c05900fd360e3d987bf0e5e537454a48db8f661efc7148e331c92360412f8e050e5e1c3c54a44358072060ca3a406387d631ec6da8063086a397c20b8059007a0f0c2e383b31c8e08dc46d8787107620dc4868803248201fca4b817f0e160d543748b050d7a38442618e08886b01cc3658dcb18f6538471c841b29663794a7084351bee385221ac3b106b210bc6204063a9c210d40318de0886b096c6c740639b6a10546c1803d0786171c11087bb03ea0ecc1da8237106a20ec41b9251110a49041ed94970e161b9c37487870b2e1abc2ce86bd04a620cc28d8055002a018c1fb8451086a361a6dad4e11c3a38a46da8e498bae0ecc017841900b208dc41d88371006490403f860302fe1c2c58283551c09391e2eb85c7083208dc41b92410c02180c340870b1c071954700c59d0dc937ee0bf949e98f731ec6e84df78f12528a63dcc7b1b960bb47348df72946385a6fbc7891c2d37763c486ea9b9737ec70183b129663774144948b1bf131ee6fd82f5060209646fb45ff98f617fa5c9c8370d074904a4b4117807e045c05780d287f32e4c11b43eb8d060ec41da8dfb1b9638041fc8595051a0faa1fcc3b107660ed41298015051a0fe26fdc3b107660ed416e82db0b2e37c600b82529af30ec41d98e33296237ea341c6831c523754737825b1b1e538471c8417007a35e4723845511fa221c41e8259046e0b9c7094d93815a0a1a6bccdf3051a37c2341c6831b2635e26dac25b1b01364e6da825b1b2536d66da8e4904b6361a724cdf304b653a26dac4311b69360ea7083b3076a17542eb825300c6360a6dac7bb07621f0c1d983b51b6a165431f8253002a09fa6f0c25b1b0536d61d883b5051a0a0412d8d7a9af31a0c12d8d788d071a0c6d2d4e11c691a0e6e88e2511b6106434188fc91b700bc2eb841900b20ed4443887f100a490403e860101f61a041634683805e0ec46d28e6308c6115434186cd05da0a341d38de08d07175c20c8059106a20ec41b92511006490446d807f00fa180410680e50d064fca6d2cda51be6392422b94b51b6937ce1d883b51bcf18f405c82869b4b118c22a8de7015a02e46d24de787620ed413f4dd7917e239204fcdd929c20ec41d983b5013e162c2d4858d0b1e17442e185cd0b92094c02a8015002e018c14394eb29e2379c6eb8e73051a37d26f3c3b107660b8c1da82871bce372c6ee828d1c01379e71a8e5f078a1acc113841307620ed414385d729ea494441994ed11b637cc2358625089e379aa7ac8351ba253ce01782f50d9953b62eb83c529d953c66ec809f076a0ecc2c5825329df002c91f54eda4a220cc46d862b0c4e11ac2278e48a9d7364c6bc94e9851a35eaa03d4070c0537f663d8600813f027c6ec825b1b15027e04f8dd90f660ecc3df807307c6109c6fe932d1b8a096439a8e0b03062c741a08b4ca9cf2d3419f8ca6a9cb165422754e384a6002c91c4dfd83f607bc996819a813f027c6ec4c858b6232143664dbd868229321fcc27f1bb90fae1408ddc813f53841d883b3076a0fac91c83e3001600340078029009e011402582530b2a165c2ea82871b5638d404f8dbd051636fa04fcdeb078a027c6c584131ba201641d883b305c60884a7192510fd20fe4094812709b64b6c6fe54e38ffe032403e54e187660ed4a6fc5f100de094aa6ece0b1cd21c3c72f54db8c622362a6cc09b002a034aa6bc3b50d4e196aa6ac83d046d534e64481cca9a3170c99654cf88e249721f9c5d707e5533628288d8a997019420754c98d42197aa63c5cd298b10a41f454c38f160eb2a60c5cd242152fe21383e2a97b170c1f154bb87620ecc09f86c905c552e61da94b78d560b1a47ac8f50d1d1eae42a87aaa96b0ec41da94a0a9670ec41da93b2a9631afc16e54af8b964ad2a56c3b1074d52ae026823aa9531af49f854a78d7a1e1c37554a597060e1c5ca54a387620ea2a50c0ad04fd527e3858354a93b10642eb805907f1526e2e683e8a93302640d05497882a175c9655495876a0b1aa49c5e5081d52463d987bf0e69523e618833f16115236090809aa9131ecc3df8730885710aca44548b8f120ea2a44c5c307d1521e35e92e4a5430e5c95054858fae4e0e1099382a90721e43d546c38d8e1b0a3b4c73d0ed152060638207039d51fe2e69264a81b17d4a06842ea793039c9e4547d88c6402aa3dc171033551e63cf93dca8ef00bc2dd830128eb01fc089c113046d51ce0dc87550a3551c63f18730a8df4d541df546d834e1cf41af546b8e0a0cd2a34c21518e1519e37a8169062d51960b286f109b9518e43388e6a52f199c34641c7a52e35ac3268d2e838b07140e38f14a8c34b3c116851f016a06cc142859f004d517e324876ca8bb05ec279545b8de21c5a8f2cb171232469423191e4a8b304f409c8200a8af47847d78457236d51563258b70a417482c8d9545388524ffaa28c04102ad513e29d853d0a6a2f72651c16302ca328aa26c20f072e1f341a283baa75b1f3439d852f2759)))) (q (q (ReplayFast.packedGroup 6 0x1b6c3ac855483030c2c70a88b281870a6477b40758d6204a42c785a90b16247c03a80c3061608dc41a883b107222a435488f3096e49c436d84f503861d642aa829923f1030e35881290b1a16a42c583c9214e06f411382f703021aa44589271138e106402c8cd301861fda0dec58d0b1606f445588ad1116225418b845d20b6113c238846b20b210fe2eb841900b20fda18bc58b19a6106482c840d1c5a11ac82d80a10c4a10fa0dec4b5096e136c27a840f08a24164931905a8303060440b88a925a5060648486b10db21c3438790a70db61d6c3218129079249c40a881bd03024a6c923905d10b6089c16982d506ae210c18b85d900ae09142c482a50c4e0a1c8244317862e2184433829306c1190e184876103822424354927080eb162c2d492610d6204a42c7858d079201d4184830305be0b843fe8891116623bc25a84b709b613d4207845120e6175c20c805907ee18044fa8cd3086620c4321909aa0e741cc8498363208f0a4c82347fd861e1ff479193f3063641b4831829306c641029f9d03f052640ec1b19038938f12d426d840f211d01d62c585a924c204a42c683c925a622cc40e927102a24fcc03a8c5b138e030c00453f3819a334a969c6b102524a6e25a84b709b613d42078451214e425c847926388ba106466952618d6204a41858237106a20ec45486a9053212d493884db019a103c6698e478832473a48fc6b102520f2448f8e4724c608dc41a883b107222a435488f3096e49c436d84f50eb214cc930526387921ac472392630d6204a445984b509b6103c79584191899498e1e486b11c8e04a440e87fd02a2060c79282df061e0c6c78f8f238bb250ba723c30b06120c0c16f82e11e6a3c9c792830f06360d8c78f8f210446176402b862725a5247e48f82f706163c8a48fc6b11f5e3cbc7af8e47046e36fc41c84f511e61b6c48f875924c315547d54e6f9cde3ec2739c5d70832180a737d201053242a272bc45d087d393e8fe8e49a14a0a647d64e47861653544594e3988c60f6a719c70728b938b62c6858b08e21034714c015089d388e01a802f1cfd387699783de9c030ec4a614df58d7a14149724def8b7a37a601e82369bc71f4c1dd89170e2d373e42b88349b2752b46c94dc38ff621ba646c2091919370608e80d69b7f04ac35a84b69b27364c70b4db38f0e36a62e386ea9b2736ac6e880a51b260a24a5a8de29b37171c318865c9b270ec46c98da91b820bb462183591b3536a61d883050706310a6c9c2891b36132c26a84d11b260a5c7314d939b2637d46f48def0b8e529a6cfc58d0dd1366ea5a8dbe922f21e448b4d998fa61c5c6bcc91710f20efa051c7d3077d016e11180a300b600226bac58d1c0135be09a920e886f1ff444340a5814a10dc6cd83b10766161416d49158842188221bc3b107660b6c16e800f0b1e48ba052c2c9014a16f42dd8d78814b35d406b8d9f122a35ec21b8d7501ae3664a5d8da9099604a46b7803d06161ac411b80a5107620e435488f31b6536ee01f94d89b2f00740694d89803a003c06a4d759af635d408e8d989aeb018c6dd80fb122a00f421b82ff046e20ec41c86a9100623cc7168d751b12018c01e80fb05fe08dc41d88031c5a04541d883b31b2e1afc7194d89a976135408a8d8902521ac46d9c15106961b626bac063007a03ec17f82371076200c7168db304de35d26ddc915007a35ec21b94bb023a35bc6d48d99014a367e6b88dba814b0c2c0524d818b7e373a6b8c3b1076652c248acd7b086e52ec1648e291ae2388c6e180391c3a52e471c8d81014b08dc35884cd02520f240318223106a20ec41c88a90d5223cc25a84b724e2054436c86db0de2059439d8533035208143e3871b24c6245402b886d03ce1fa405285029b0303ec01c8d9f1b02018a71cc2c91af1360611b883b100638b408a8d809c5b015c0c1807a9c3b0c2c6bc4761899a1ac43b04d7b87620ecca0e4af786820d2c57b48db8b1e236a486c6ab0c4110de1d883b3283a10da348c70f0db110de6e28e1d007a0f0c03185d92976088c71686cd106a20ec41c86a9110a23cc6bd84d524e6243472888a902521ac49388151106612d425b86d90db608140b284370e7614c4478870f0d2206226bdc03d0d9a20ec44286a9078652ec1d883b31af636a46dd812909961afc48683dd02a20b8c6ba841302fe387e0078017291935ee01e86cd1076221470f94b5078652ec1d883b31bd237d426586bf121a0b8c6bd800f003a4a6a70fc03d0d9a52ec1d883b31c3e52c472b4e1f80c617641d883b30252132c70f8e3385c61616007801d0b09387e35786bf1c3d38b61d883b3076a0c2c16d82dd003a167435f82871b7637d414694d71ce5387e1e18063044620d44548833096e189c31584f51ce6536c7274e1d85920ec41d98e1d283a35e41858dc29c3b52ec71183c91b3e018c2ec82c904460ec41d983b505b6507416e8d79024a00746e186af0b3a00e426682870d9a378c41a88a9106612dc313862b09ea38b4a6d8e1e9b270ec41da86331b25385641e86cc9c2301f447686009c13028421f4e058bae1802701c6bd25b5376611b93a307b5018e6ec825d00c537962ce82869bc30c0411b4dd580620f7494a807c9b9f1a7c31040639bb209540314dcb8062221c43f8805248201fc1a192ca813f200c6c34063813e) (q (ReplayFast.packedGroup 6 0x3b1ea2c84be902f3bdc0ebd1b7082e473a0e8c231102e3a7c1798ec6831707440ea81d2830f062c0eb8186a12b052c986505983ba07326decb330696337254dca9b1b7a0d0c1a48a8295372a6c54a833b14bd3f1e84a8fc705ee4162acdc0ab01a15666022809aa137422c79a84572135565e324864b19bd56560dc837ca52b4a54041559380ae1ff2ac8c5d90b12563e79f86009d6b205c75a558d819210cc7cf52199dea486476e558b86ca0b82ac4c64b019a3c6a81bd00f224e40daac3c7c70da21c5a833cf3f048d41963e386f302c64af2752d06520ce3a92ac2c45511f9365e0238d968b8b210c44785c4ab07117423651e7801a479aac0ceb5082e4252abfcead210a105c847557d80b23752833c41720cd55ce1079572aaf70fbc26f5579830a07740e45577842e55ca39fc73f0881468620c841b234155d69958889241155ce3ec934f241155c6476807caadf1c3c9004d979b2e0552456c8ad0ae155b61248332aad7092445855698de61c6a3fec0312ad1109621280650ff955a603e9567a52a23f2343c8fb0d0d420644294ec9ef73dec22a8f769e5b3cb4840845d1e513cb623184551e59559622b8f84a3cf005404d51c5a38a479c22b8fbaaac704dc16f55618062106c02b85892a0601f2aafc0650819218643083daaabb0054141555b816a0a0a348c5ad0d212e4e2d78b92886b0bfc21a521780d6485aa2fc7c928bd4f9e10693e6a70f084c9c3492b876a24aaaa1c5e12a8554c61059530aa4f0854a93550d80725432a83c5c72a0d518e01b9462aa2b16bca8a473787621cda9e5c0e727954e6e0d7939aaab3084c9da5395874a4e52978c21525e1554e2de9552aaaf0e649ae54d78a86535a458c16f1161388e01e8e22a8db0e44a36536784124d9aaaac21b24f1244e1e18912a4131f649045553807a0f6aa76c5af29d955460259346aa9f1414228554d809a0572aa5c12f02b9506e383941aaa9317842f187c4aa8f1bcc18a48a38ada228c2375243803a003c92145998b321644310554580da102aaa1c62d0b7e169aaa0c5e9081954fe3e187bd0aca05e4278953d80d20802a9dd53b1fd60bb47e5553b860a0bbc82e5127899e135481742458bb2091280bd12705ea0bcc80b51279fd20c2c893513baa7644ec1858fecaa770bd41799036aa731b0c17055378ace03b41005535841e0612a99c22b079a17c492b55318a5215b2a97c2090426083c5234bdb95e205245ed552d9d5a3b0c1768ed4aa570b2c186538b8cce039443b88751022229447d938b020d54a633a85a6aa4f038ca1c856eaa4b19243e4868caa470394333846eaa4302dc2868450aa3f1ec43db878eaa3b1f6c39653bd84124ef2a8dc341067e2daaa8cc7d128b5545e35982d2aa2b105499155138a523482a88c6bf0dc9543e1b1827eaa1b0bfc11b550b8b3a195a341c3dd0d0621faa84c43f111e20ea91ec05124794bb608e92ec9bfb37f411b55078f12195aa82c88124f6193a0adc17f02b5540e91887fe87f300f41fc550180ae180c79f8244a9fb02b41414ddd8b8e37726d7d4fd1b5d22464028890a9ff171c37454fd8ac2159c35394fb823a127296cc21525b14e260999389192153e616f837ca9ef061441083baa80b1a9c32f52cba80a4b2aa7ac02b125d53ce00e8154a9e30b1c12c82bca9db106c47e54eb832e0562a74c19702b5372e20d8dcaa9c31bcc47054dd8bb21802a6dc633050913ee35f8db2895f085c3ec83bf11124caa0dfc7e9095e20ca07fcbc70a5234c2067c461006e06fc07f80ce87e312ac1f887e889f313ec27c92bca9af15842b1852d29ad53663ea933aa9af14e469454d589ee36faa61c13305c152e62e78043245d238e48888e287ef01742ef83f68fe7491c3f954a789324bf61628496915b4bf438d400388aa18944569247112a220c2208003120d527e2c68284a91731845c3852918bd51d62e4932ca8c7115c1ef545d8266507635f82e0a7e715842b1854ea773158c2b3844d089600342c69238a6c7173c95a534986c60e9a969c33506a94abe099815aa537039c9dc52718416416c2b6414fa55e053a931c7d70cce084c930ce9d077d41ce3ea856f20b74cd43474ec18e86518ca104ea38fae0ee274ed34910e93a469d587669d1f1a0432b4e8982664b12741c1350975395e2e58c909c2b158c2b389f58c62112a4e3c6f102ca1f4c1a583bf10e6207c45e89110312137c20c871a923f1d540dc837a921301bc9b148efa5fa1c5a459c7e10e691cde3ee873691630d341994861a80a180242dc05d048920c61458ec0902f205c17a82f71d1d205e748830b1d451ff62f2840c8fef1674142476186c60a12386c7490a2d1aa631986588c871a9c32c44b78c62113a1f0c63d08a101d6025804500a2013c2e685c907c2170c03a81bd096e13347d844b7837a133485481bd0532133490041bd837a3c52061c2af050501d62c6800f001a393c03a80c3037a3c6c7808f1d096e20d4918828d1e0a0a0c15282af1e0616262ec8057048912de2c7829729e63c2c783828d062e3c120dec1bd20550c5e1b182e0837b0a647e541818142189472b40c39d3a3a3c14c8e7480eb16342d4858b0052003c006800b1cde01d475686b102520f24110830b01863a340c084b5096e136c27a840f08a23a0474185d70c4a13dc2c48e8911e6) (ReplayFast.packedGroup 6 0x59de1a59676a677192c99d56a987064c22a8dc5fb0d1d27763de85e92bf259624b7d51b13ba0d2c591495d92ba25ba810d02109924032b53c7d7077d5a961a0834b163925761a5895c992b06a40d38c94ad470e641db5335a66a1a2a7cdc4171f355a869a7881897470e641c18ba2ad3f1764642569da67e4d5ab08d3052c224b72b4dc28b21455a663eb868cad2f330c13a8c1aad2b0f341e5842ead27085c107820915d95a465cd833f15e12776a8d8cb292df27744b7568f96e60cfc65b567f8f7a59fa8a5c5e9229521ae1c4880110d650eaa95c85d2a55551e20b8f8e817707c40fc80bb2441479631a847308950776aa381dd06bd469e10a968e962f3ec422e91e292332c5c8f2891908ca11848d3568f818e14f49a2568d80ba091ab45c1eb0aed516e07280e318414b361d192cc83a705140e9489183a23ad47e395d11121245e48b945aad133fc488782f320c55a1e10b8570915b1f4437888acad0b04fc25f56838a9a1e3a52fd683068a0d1c52f5683952a0d2c5254bf3868e0d045f9568186723022a20d441068e0d045415441a8822a521fdc05d07f555e610281452af159fe23b9418acfb004400f80d2acf73e6420c8facacf31054702567786822b724aec34112b9509e1659426aceb3f2c01a8f14ace7455c8b38415229d277619f89dcace300f401c900aa30b3dfc8c2845722ed59be374878eacdb115c80855cf8d7e0b7a5edd5cf17b503ae0758070acd700ac0168f14acd30d04592566780b2015c86a4be58a7a14945f25665a3720bd488f5663960a021ab30d18d22ee106c76a565f8c6e0a1ab2ec5290a7233aab04c5c12c11596e00e82e0acb317a42045657843a15dab22c58b2c89006600c80150016093c9118070acab45247f882f7221d360e3e9820f1b05573eae7814b16b92ce659c834b1a01594e1a58ce4aca3472c8fb84191de557b6afb95ec97530e041ca8397175153de0b294f6ac9f0d2c1a38b08ac9b16bc3fe564b868e3272b0bc7d30fae3412963d2c70bd210ba0e9c3952c2e32240e956498b7e5822b23c7c30f6e1f043d895492c1259162c6867e999b06a40d38cccac87151c2998d28986f1bc461b56418b6a1ff2623c395072e2fc25d2cba517220e146234ba5872a0e045d251d38c6a113a77dc5fb1df6474c20b91ba815702ac0548200a5331f0c3e096292bc64a62b1fc00b001a03e2b1ec069081941fe37883ef20fe137ab1dc637050558e61659414ac6f02d410052458f7a50642f49244ac6b2bb40a58b12ac67002c00a80d8ac63106c743562f808e53cc06c562d802a1032966c73b0a6606a4966562b8a76149c62f49318a5206a449856298c6e0a02b13c399028e14b40c255fd82ca1bc41a495fcac4b05140a48b98ac4719243258c66ac43012492f561f875e0de2b0ec22f0669586e1ca943aac33006420655c1812605bc1a68582a48b5704922561784120e541dd5615923e153a9bcc5970b3a19fa0c2c205077621cc43b881f10560612966c1cd26f24b3263dc1630de631eab09c3451529556e1bb955b06f158460da8282ac1f1edc3de82d92c17582c19a49258a8a2492b06c1a707124ab2b05c1f106f951b63168656a0b308ac117832e830b41640c248e79186239aa13d46d0722069ca1356098bc21882ab2c62d0cb154a633c9528a30f461cab2917cac0f004c01080d8ac0b0d14a7b56038bf60f5480756018da6052c0638f1cabff45a48a784631ed953de10794f6abfb05243698c7aa4330ce490c55698bf655a2a7bc145072a53daafdc3530f621ef4afa55f989de13ac0bc840cabef0f441e684eaabeb187c39a5569868255a2af9c309215157c617b905ca123424420b9088abdf08f4a3355eda44a13c2a3ec6bd0dd11c76815947d1e291c6638e879d0e314916aaf8409081a4914a3d55eb86a622caaf3c7cb2bcd57a606693bc91df1f44369853511dd579e29d856aabcb11947c755c789e2571c27555e381620a0aaf0cd0919e61b4c62b4d399a721b4c63355dfa7364f849e549258ece4de40e648b78daa2a5226cc54107aa052436a95dd09b222dc49255dd8a821b543b65573869655caaedc863062923be477856aab531f1c36795a898f731ec38b55d986c60a02760c55b1d81575e3e88570abab007400b80f8aba705ec19a55d19d6a3f1c20c81d0a61705a426e513ba61644ec5c8530b828a051c63c513b82922f6282fc7b10f7a1cb280bd30b0ad93ad689d901720be42c2448c059293a224403e41d183a23ad282fc2f70616417aae7c17f028a2f6aae6c4a309b9572e1a5833f19695726413818aab8f05d425f55c587aa150c7c855c3a016405420a90288fdb07c419a410b82161fb2ae0c00b081956fe28e851703664b6aadec8212a6956ee37884deab731f542b855b782c6061280bd13b1f9d3f1e80b8fc6ab6b153428e5219872a55da83fc1e308dd3e867d092188227106c20c907e80f7044c03d55b38bae3212ad8c03d07bd56be02c95711c0956b63e187c10f7a0cd41b78200ab571bcc1a1871aab5315043b6514b87fa19fa7b5d14b1ee63d9c22a8f6a87f7177c1fd55a788aa241aad2c1b9036212faad1c17b0665568600b809aab3f3ee47ca84151f39475e7dc8e8d08323e7277fceff2382105c8eb485b8bbe216aac5c13b2b155676a818588a61b47f47d684632369))) (q (ReplayFast.packedGroup 6 0x132c71741d3868a074a94fc6fb253d5dd62e683e2aecb0f3c2e39764aee706cc013577183e6147abb7c7490a3d4e460dc9390aedb1d343a885a6896316e4258576b858a035abb4c4cf1cb536161f98d84aecf18bc3188516aecb18c42d35763806e10f494083da8c571a5c3e240a78abe156c053862b08855d863f0975f8df61cb220fc41f247d5d760579384aeb70c2cb58532faa9e141400e84be887b157c2ad843c8a93156c2ac8548896313241ee932f0ab6157435884b0920f156c2ae84c90d625d6c48345498ebe1522badd32f096110ee2af855b0c4a10ea1f9c55f0aba0fca21ec0a108790f6601d84cb07b24cbc259454b8386152a259c55b0aba04a42595759826a009ababc05907e9160e35a82d2810b02142c1542f8c4a11026e5c5d900ae21f46e59231285d5d5636f86e12a5148561d986fd0f890f8605c83e09d6301bc75850fb8df61cba87cd21504a5415e82b830b05ea3f9a75cd0f921f6106475c50919f1e3e6420a8fac9d573cc417a8f6082273aac08990909d6317c42064eab9d623aa420a8eaaaea71c0c278542b86d650aa82bcfc505ee415aba8c6c305b95d3e9cd937da6fa5202af0d5e1116e31343688cf0ae9b40c48088453203922de36788b6ae971b1436087c4ae931bfc3e286c509e55d1e68f8c5b0da23472ba2c46129d95d0e102820714a55d0635d86b90f89245e10987d3122e0efab9fc207074a03140e7573d8b9e1baab9dc74b06f9511e10992a2a56f081c95b435da88e0d72998c21307060ef2707c0e72661382e7078e0b040118263ec8608ae7321dc41f93dcae6f16fc3105735839a5cce4138871076d5cc637c86f70b4d23ae3eb887b256223aab97c3bf03c621cc40f8820a7cf084c19f93fd27cd51be109946eae5b0d449b755bb8c3222caa37d46f020d0b361668314a8cb059437887d3077e21cc40f88bd122254d4a3284cd0e2d50b60b295ba90430834a16461390425a9a305c60b0c2510063a487450f6a547437095c70802495aa8cc7d527b935e63e883471af25462b95c44709015ca613787328c27184c92b57278fb61e3a389c7cf27ba235446b891111f61c4cb92c7a90d1d5c8e36f951c81071394036840e81031bec27840018106000404057218b8648eab8fc58b0b1e57e4ae384bf002e1032b8ec4092cb25c6e2f687c4ae335524310566f8b1a1674b3757178b9248ea2e8c5d124755c563f18576acdf1d1cb37571384560af2b88d2cf05795c3e10996d6ae1b01a4205570b84260ef2b84c2130fae4e2c1de551b8f9e546a3d5c55f0cd61eac1565707a8de0412934c16f0331053601c823724d205328d7d1bb098e46bab82c5c10c42165c9f857038d7a12e2b80c5970c415bfe2fd871aac33166cb0c56fd87260e6c62b56fb84d60672b7cc6672dad4da69b48108adef199c9bf56f581ca5212b50d545033536d62c58db4a89b013c91f4e91872e1f34748944ca89318e422548678c5e195a308c7d30c13085cb5043618c22182492b41d5870609d43eb866903aa0aac0ec81df28910756427884d10ce21bc1b081d526ad5bce94d93c92de32294429537f8fae4dfc1dc52718faa49c2b77d1ff08324742b76c47324b95ba61e696e8a42f04dc90b48bb8a4622eab66c6952d9942862de90a0ad6b1904b5a55b58e9256d2b24c6932c914e663359398ad6300bc36655a38e0e568a27cc55b09f106fe1e481be87e30f141f853e5876a4f92963d695258d56e6b5895b8add711dcaa056e98bd2169a87ac299208141168d98fab08ae477207fc0ff1a553c8675090f4946b28d414c8293208928d67a5828d1e5128b651a8a39094628b2750cf211d41442e31a844a9e9342bc8858fb89e430a6c14882971e413a867508f27051a3d22750c2991d415b9e0329540adcb17241f456e3831220841db48cb91962202b70c5310a7a353a6ecc5bd007a3762b6dc4cd1f193f261cc8bbc9b7f3f246df8fd29f93132426a8fc8a6ef4ddcb6d533784125b4a346c7d5266e1a32b69d6d32d4d0f5e2d8841900b20f5ab6fc14703095b768368f73051643b2750c2930536410a73ccea11cf14dde9bb904905263cba750c29305323a82b6dd1051f5e0a2c85356d98bd211dc33f56d7ada64d5ab6ad6452ac93a0674084151d15271e10789c6ada74cfcb4c56d19efe41d414590f0ad9f4c6c25b56cd8b925592b65c05d25c542c62dc90b09feb3fcc7fe84c91fe94bde09484cb25ed458e2d89206a14316d42d790ae9de316c42db85bd23813b8e77184d50996458a771d155099a453274fcee31d2a3a5c2648e9e9dc73b8c26a84cb1de13b8e77184cd1db536fe26590a08007000c6df56c98d621b6a841d0831f8a133484656b987323a72b48c3852d2154fe204954113ba5ae4284953e9cf339e41468e76963f0d0458f510b8516442a418ce8d10623acab63c05707ad4dde1469376ad8b16ac2da91b4ad8716dc2d590a4ad833f2c0c1906887af00bc1eb8236ad7f48840d0529591fa00c494a56bd8512463ab5dd1b7240213248f656b9aa82277400b84bead0b1b24b4256b78b6e08dab5ac5b503455ace1a58b48ad631f5482d4e9d8fae3a749ae56af8a52345a5cec39907062e72b48c1a7191931ee1a18c7aacef59dcb48533b8faa4cea83ccf83053241e287acf8521ea0a2c83d56ad8f861f04b55d4590975) (q (ReplayFast.packedGroup 6 0x189a830d0611fa60bc47df506185de0c2483054a58f021dd43e254a388e212daa4cc5ed0e0e532a9a2c6591231405e0d3853d071a03349a24769841614a480b4387870e1da2a46c5250a7a14d45ea50578bda1beca65475fa0ae1d7aa22c62d0c5e1f12a16d02d1f960bd47f553ef86020be48c853cd873229d29d4d13b15de052c58a53698fb61cd2832d7a71f953fbe7f7833f20c94cf6842909d09963f2a965c0b1016618fa939c7bd0f621cd2850cef12142422c2d59088a4971b7c37085a6a247429438790a8a23b55bc8fe506586722c527f7cc3b068a2c927f2d02b09aa48027eecfa709923ec2734c28304fe18ec1bc4e638bda1bec2084e5fa9561cca36dcfdd0db5396601d83da9ca300dc71fc5af0bb221821fcc5bd07f138d63c3977c9c2f48fc03a83e29c1705c437d84ee9c030854aeb40078d660bac0034dff8e0e574a6f5c41b259653b23afd123211912b6231875f223d0f2602c83c924a21fa4256949c9bcf17c412c928f04a5375e23895449ba30054006948c91db23b4301443f887e492c2c44dc58c72142c2284dab88e23ac26c9c0b90c7a0a0a6c5d74b097d35ee0598475089924362c6890c9ae7165c2c786209ae3142ca244ba99c5a11c491d800b001a539420648a988e2103240ec5cd0dd51d7e91e829920b9027e04f883a8ebb1af43adc505097d1b6617a830706163f92313c62705e60c1488e4627a00a0bb47f744fd841213f4b5345dd843605bc1a694988bb71bf4b9644fd90ee204410980e5096b031408244258a7212ba1f8c213073203149b4435ba6aa040a16ac6f12dfd090610380c7278106b619f96d282a716342ce86ea82a30cfc9f74003835a000c7318dd102a636aca5a8150847f170ca5f41538006398c0d682991ba1000e0018e2502a652cc6f580031c4a0a2c9268daa83ff2ea4a5241ad800648f47124153a47a374202dc5d9280d000e02d8dc502a60f4ca568e17000607046ff8d71297639a486683091715000e0018e63295a385ca598deb06b2016c6e2815307625e3c70b405b8006398c72b805a82a7000c731805b295e36aa095c6bd0dd5016e6e880031cc60ed402d8dab288a37aca5682891c2d016e0018e6329660a2c6f5400387620ecc02d8e69000652c46ff40038256016c734800326c63742001c00302a30a346f5412b800637ac1498daa8007000c70b94b5053636aa001c3b50762379c71f845500b639a42da83c300c6088c1d994b51b5600dc05080031b8a049ca51878b1cb2070c2688b79172e518c11f933c800738fc02d8e690f7607d4700851d1cb2521c72884f70986000a02dc05b1ba204ac6f594b5053236aa095c05b051a374202dc05b09aa37142648e51026a553202dc5b507860ec41d983b500b637ac6f38e3f0c4a1154a5a8dab006e244c050887d110e220c03b881d11e611040c0846b025637140a882f7061237fc70b82dd0b3a57620a8c8a90c4a018c1118d7302a637fca5d8e510d6204a425a96c909fa0fc441986d902a21bc4a16875d0bb6375a0a9c85704461acc09388330fd20904a8b412b80c6088c6b982991ba235ec6ff86b31066177c2ec85dd0bb638d472f84251b16015c004812b035a054c36c86db0f8e1d6c3af93a911c9054e0fd81ff03de07d417582691c15016e02d97af08c611546d58e3f014b011c9a3405b8c4e16d46b980631b8a0294489805b279a37fa052cdc50c4e16d41e98d7300c636ac6c980a5009237fc02d97b124e5016e17b81270d6600ec1e1822310fa221c44188571066207402d88f32a2e0b542ed815302a21b6436d81a706b6081483257b188aa4d1c71f57af851a37449e68dff0d6616d4bd783df006209946c557af8c4e16d41e18063044621f441985d904ce397a9e6c3d3052602922b2c56527995eb636182e2af57163c32a57a9819a3232bacc17b0e0e092419a572589d210420ecd5cb16dd042602097588207040c0ec81088e371f3c4398875122223ecb92871aaf4f428c26990a8af4b07bc0fd819aaf471e8c1af57a18b16165c3755335a66a15babcfd19b052643da0eec38b03b95d1e91593caa4db1f549364ec781ee5d2c763563784fe02c4b1b53d98dfa1cd282dc6690faa416ca8c539d8faa4f627fac20727393b8e28384b89a733b8c7fa48b7ae8e22dc69c496392c62584013579daf3a584c5a6579d868e0d2c5854187830e4ff610793fc8b0704ac2c1579b8c1a18542d357998b42164c32e4f579e6a0a247ab579785363c92662c39b07063312891c23120ae448c1799012a16316bc8585795a29e457c2658ff6af2716542c68620ae2708b4b89430d868e0e5c368830caf23186c3f0834f0e6943f604c819e946b28d487e908b05163e52bc7c2ef03822e0abc6c0412a9547b681591b7099647b2bc5c20f0426296a169cbbd1a3e14fc68c40078bb20c4430188e92462215c123800705a5174602885d0ad97088cb655789815a4a72ac3c11d2709243e3c387891f01077619e82cb0de61cf40ee890f2b0d217e10d819c83bb217c43281dcaa5754ac43446898eca1e943444889aa322224b5353e381c64f8abc3c6fb09d55e161da867b0f894d161059344af071af496057738a9a057a0dbc1b72ee55e06059844eaeff051463b577d8b8e1952bbdc55d177d5dde0dc9391097a5ddabbcc1b92eef1d541bc4e2f9caa) (ReplayFast.packedGroup 6 0x427435a858320d2089c0ad8025002621041e090a905ee53a47e543c1af8e28041e6908f079e425c1e590850b4616442cf83c109561e2c7e586e50e524294a8685af0bae545443e887f1066490431285fd1d1e429a420d7c71402428c4fb897a8b075f1c2c182e905ce12ac7e545839082056c4fc858304b621622c1c9f910825f1c0ad83cd04de160c41a88e91bde423ca4b90a48b070f341e8923110ae25442c191c893f3056c188825b21aa09bc8704859af8e0f4481e90db0b7a160c6e78de89083056c1e58841062227e2420c3cb07a246ac1e6919d02b6160c42c884112a227e2ac3c6fd065d561618895850b054356be383cb079a40f48678b9321a9561642c884112a154b68c084152319543684784152149505e004889b088525ee1e783d1144e5e9ca0b8517146207a43d6857712f5541e049815aa8af168c2c886eb2f8144a61e583cf2d1a46e2822c307060a40b249ad457126a468c22e8f8e93af41144eb91a308b63e3a75bd11105ea45aa6c1d14129d24002500c0250796004c1e8815d267924d622a893493f3096c86749f7879e0f4484b84f72139275e22984611f3d24d62318f9e82b7168c01283cb079a056c7d0826d04ba24d418789d722ae435418882df2249275e49a830f07960f340ad8fa104ba09b42d1802513ae105c8a790cf06220b7c88f49d787960f340ad8fa1126a0c3c12e826d0b4600947658eb706220b7c7614935879a0f2c0ad8fa10d5624d4be18816926b24d41e583cd02b63e84133957f04ba09b401285b713ae3b2c75b8951053248c474388352a1a483c74c49d78b6e00841e58417229e433c4a89231106a0a64a868f8f2b0e402a49ac3cb079a056c7d086ab04ce55fcbe191cf0532581c7cc44399e820a6c86244379b9653b20adc43707960f344e097c702b6467476e9085005e10e411a89d7229e0d141a3892f126a46d24ebc3cd07a238cc4fc834f069a280c4af87d3041e57f44fb4935879609b412e97c5229d10e61e589c10b46009416f911f05e612ac805415b886e5f1c1e583d102b612ac99e89f682b710dcbe384392f92270449a89d702b60b9c17a82ed05e616f4010859f00260f346c1914122ae45ac02c91291402541c8b4864b05321ff47b680fb01a144a61e683d11c6627e41628943122e280c772c6fd2f21275e21b97c72f9210e449a89c113ae0b0416289a312860e4c89488771dca20fc3cf866b13e61224b4389fca2530b144a18213076e0d14be2834712be097419395eb14053b96071887710de204442682ab051655624ebc4372f8e5f2421c8935138228044eb91f1057e09244f9839312865f14b7a866705324dfa4ebd7c70042167c14196072f864dda0adc9d7079a4494012801302b524d62d1802500260f3416f8935224a275c0adcee502b6361a772c3cf225216f42c8859f100a221cac286432261275e1e8912b1fd6132c4fb49358b46009416f89d7138216441e783d105da0bcc16589e1095650b480c9001203e13dcb5c902689570094009815c887310dc4e085a3004a16441e783d11dd63ba4756843913ae0b7ca968ec305ea0b2c77c89e109ee5ae477944399d5a5f2c76585bd2f9210dc4e084391d860bd41798d82887310dc1e683d11c6627e41e78ee91dd63b9449a85a3004a0f0418d82e11d6e0d5c02e89e10956128c1ee887d24a21fa421c83f6af970f4477584371382168c01283cd05ce3b0c16f82e11c660d5c4fc89e1094627dabe4c031007a3ab2be3c591002648babe2c34506720d1c4af89d70bb6280ab5cc78b0dd5360e19b83cd07a238cc1a7834d13f2280c6c1895ead1b3ec422b91e2ab1b19a43339567934e47c4504555387960f3c1e891a30992476251cd56700fd288e3da87ad0e6125462ef968c886f581c1e683cb085e099c35597c326ee00842cf82830bea104c15f80210b3e581cbe1937705060f441e78285272247c415282af07960f344a896b9236e438c8e790a728ae216c21b955292a30f3c5118a17147256344a856b98c96282433396b913055f0e2c8859f0cb15f061e583d1219b43348dc902d099647babdfc72f2f7b1ed43c857bb8cd24ceabb7c3cf07a25dbabdcc21502095ede30d872ea8730854a1c856c8d1b19a434657b587aa3e3a956c54d2f4d1b661cf92ac8c4f1b6431357b3842a1a32b4ac61f2d2927861e783d113c24e444fd57b19c662762520d7b1147e1f5452057b18f9e1f4451e57af92ca4a5c4b64fb792ee38cc4c44eab9d563edabd3c3cf07a21c32bc7c66729b125ee4bd85450a7e28a24bdc9870a6e263a4acc95912f54f869b293e111e15d8614d94688dab052c36a8924ae5b086cb8a56ff901e235ca8c55f78df657da8f8c67d079a0f3c07b84809ddb0f2c1e88e9a9dbf47c4265902e9db70f341e7867109013a6e8f491b3099247ea74bc3cd07a23a560b884ec92b32564209801b0796004c49c809b00f23a5c74a8edf09963a6a74ac4c709863a5274bc3cb07a23a5c77684d11db5467e8dd8edf0832467a9a2d6072dfe1a9c9a256ff87960f3c48c8a0aa68b16442cf83cb079e4d14505479981ee1e62aebc2c10505574e183905caadf1b1425c55178c325d8284dc6470d193cb6796909aa9cb15145e1435d8e7a0d72a5fc5c70cb152ee3a484bea96b42348aa82ff2025400e801907b0616466a830d061060e))))) (q (q (q (ReplayFast.packedGroup 6 0x1b3e0d794d506ae0f2c1e696070ad61b3c219898b019a123c34f909113c11b3ea6a8489130a0f2c1e6856b019a123c34f909113e515ae1e583cf12690d5e48e83570a42249cbd388be86af535448e81af12a60f3c1e8835709ea4e444f487d10ad6235c40786cf0ece27944bb83d508ae2784249894092ef0f441e79391035e25e4105976f034a1d244a987d10ad6234c44e882707a20f3c9c8897900360f2c00994612c0e03347a584690522073a367c91d0b46164437186ce928351a44a0435786ae535424680210796004c1e780d50a9e275a3b3d4d5091a47c40d78953128228644cf435792ee0d5c2a78766930f1bcc1a087168ecf24744a985a3004a16441e5801307a21ba44e286d30ecd0d5e4a9891d0866276c1ab89cc92ef28dc2198a2092bb0f441e791d8917f22fc2a0899692b31ed43c949278a6a14ac51b491d92a61f4c1e883cf035e279c9c88a27130e23be0d4853107325ea2161c49501a506be0d782c3130d23968e28fa5235211747cb46cf8aae3bb20d7c8ef11ca254c36785a30b2206bc37180210026036489448ef8586260a473c9d10cce2712472c2c3035e265a464c341241123161c283bc8ecf05748f942c3835e1d9c39e82c314351d9e0d788bf0ecd0b0e0d782c3117f22fc2a38543146122fe50d854514151d9e0d789530586286c50587c707221b3c3b3892710f24d9a161c9530fa60334b4841af932606bc95689530586263c4c188bf130d042e085807e917f3edc4ba8357868e23ba161c1af2f4e1484956895305860d5c50987d104164bec46988272c1a270a1abc9530fa60b0c01081af0026034cbb781a5255a254c2d180250b221ba40ae8357129e24fc1c4909486af580480b89ce858706bcbb781a5255a254c5148a0b12921f448d38389139106be4a982c3135e156c3a18357118a22fc0d788c891c71bc4473891c835f06bc3a1855b12a60f341e88a0b128a14b410389f711c6123c50b88e510da079c48e816109da2832471ca0b079a0f444f888e31d2e283449cc4a307de4722471c01b0026026c0ad48bf804a006c0108013079a0f4424a8491142e27c43e7958d11ca17ec45f88a520fe28347198e9713b2258c37988e32b5523261ab8982918b0d5c4d787430ab60b0c4a983cd07a228248f884890906269c50b89f10cd21f3c2fd89fb24a50d5e1ab94d4905b1f3c120435786ae26bc161802100261254069848f091214c41e583d1070a23144ae882d128e27cc50f80c707aa128c7c6482d8a624e6c464882d2bd1231629881af143a5d3c4a44357935e0d5c290852b26890d5e1ab898689bb083cb53435792a61f4c4d782c30ac20d5c012802103763edc4ac821b1d2e2624251891d118a232445e8879137213744bb8161076608040ad810f266224e24acc357004a00842cf801302ae25640ad97c72f82525c1c1878b092a0a1406a96d092b328bc21989850916120c4ac4a2f87960f3c1e891a523b6132c80d4a258fa60d2cb6f495d870a08244a987d3035e0f341e88e331d2e25741dd8877105621b40e6939b028e2592472c7cf079a0f44ac688e513f71bc437997b1141926be4d794d5141d26be51382c300420f2c0098495091e253406a89fb141e0324bda42c38586289c51b8a0f0a6a5aa2161c9af0585286610a8e0101924eda4d7d6a91177148c2928a0a858722ec5148a130a5626bc2468a212bbe0b0a4d7ca1312a61f4c4a789af27d926e6251930a917729044a983cd07a2264ca6a8a0b1426285cac68a0f128a22ec2ac85230e8615bc4dc8a0c93b70f341e886f10de6276a4dcce3311a253844ec495392a6264e090815a92a7254c4c98a3f143228bc29a8215262a235c40780c9276a26e48f894691449280e9278e7293272864a748495145e53a42478a0307aa254c01083cb0026264c06980c71f1d53a650c94d5a92e056aa69d22f04e1525e2c880210b3e0f2c1e78659253a24d226fc41909bd35e610b8d78a8af1f44a98539d81ca038c4c291f112e54d3e10a939ca4e30a2c7b6526d8cd219ac4e8848d1389438624489d08f971f2cb9c9446a1b7085c3e5934f25490b0e16189b4946708f470749f98aba156c51949af81ca038c4fc499d879a0f444ce8e33135d3ede1e683d10de21bcc7db4583af8e056c010858293b728cc71989da90d3576c43450d5a4da23fa7eec5f524e13a3e07293829c3b125c24f8de981da12026e7c35321f9360e1f7939894031f5c34749f9944247c44da49f781ca038cab3497b81325a52130c5db0342098439a476983521da242cd4d32e15215e37e873090831bf4a384833818a3232394c729052a0a247a84729af8e3cbc14790488bfb0e6c4ea4583a53a4dda0fbc1f70f8913de14c907489573f747c743c18956160c1e884f707960f040ad979504de17f2341c2991ed917f6be390690796453c1e6967307f113de135815a8783160c16485a30b220f2c1e683c104660bb411a82f305ea20cc27b85fd09561e2c8058ff7202a515c37287292052105434145fd82b600940098eb729d240b227bc3c105e608d4119858302b6009400984f729d20f2c1e783d1229e457c8ad9165243a17f227bc3cb079e0f448059019203e409c27b84c312f520ce0ad80250026360a2fec4531c3a53521e0c58305925f1c0ad8025002641a41e0907529d254ea1e0c3d12f8e) (q (ReplayFast.packedGroup 6 0x5e8c18a4495837212523b6c67705791dae3e9946e8e531db43cd876a8b47004c1b0869a88df0fbc44f88b908de1ea4abd459f828e05245c345918cfa474a2c1c63b29f915f62be95048a67340c5d9853319f515c626884cb22c1053e01d8129029e0f722b5c397179114662ef96ca892b08bc116875506f9123628f85190e92155a07ac01303f203c407a81a1021206721e8c3d1072e0e545ee43d198fa0e745c543cfaa5e0eda1e6c7d724c10f2e2df865487830f04767841922f50f0620b84151dad056e9c596a681a7083c3099534803716e41ee4013af8e056c00d801301a61c2c1e583cd04de09ac1e74021a0d24aa48b4401b8042006c340815b292e264c03987d707e22512010c01b002600844b991f1130a0e4c333937f0c96260a010c01b002600842cf82a50cd20a0c1c9937f0c82160a012c2152781006e00d801301a61c2c2d1802502b60f0416f826b22210f3e834914f22ae2e4c8b341fd8a6a12ba00dc0d3069e004c069870b078244442d1802505c2006c1e683d11c66004c8af83cf272228b200dcee501a5004e009833701a6168c2c8815b04de1bac3994013802612340fe8489092a4ab406995f700360f341e8894d1296251c1f791c909462522246c48d0ad628f410b9351073226422b5c013058a253c10b9351072624fa009c0fb091a006c01083cb00260f340ad80d10ad6031413790908ad7034c1e583cd1322260c30d80c9212112363eb848d042615c42b588771022056c039810707e24e722b5c0fb0042004c06887d70b3e5c2c2b582a505061ca22b8c01b01f61a042358413093515ae46491f107322612246c68103fb264c0ad94971289025633497472d31006e00d8013091a15ac04a802503fa00844b1848712ca124c4b68667092225ac10b933a8ad712340fe950712bd12360fe83370ad6257c0ad807301a615c44fe821b2e2a22ec23580d30b2200842cf83cb00260f3c24d89f101aa186c49a848d0e6522ee0ad89f30912525c4f845719286084c3ec85711176235c4f9880f23e221ec4d1456b81a625ec0fe856b12d624dc10a88e712da1f54a8c88d7101e23ec9a7895b23e22594bd7976126a1239e0fe89670ad625ac10a802500360084009848512c6259429a80e5262a235c40785fd819204122b5c0d3004a006c010801302b625ec247949712c512363c3865c812b02540ad41fd83fa17f424580d3092257dc24683370b460094170856b2b0e08f41a289cb13822714124899b01ce12544e893412de2383a2fec48d041e0d144e785fd137d2326aab8972917f1f84bdb45fd87064d420fec15b04ca09bc2468337068a07f42d1802505c6034c38583cb079a0f0488f905d225e2e4c89241fd8042167c142825b04de034c1ab958703e207ac0fe81f9117e1ec49f285fc917f4f6406945998cd2166245dc0e52869214673c8830902b1edc3c94767883643fa2fec7e1058d15ae19f83451375123619f8345137612341a283d1079e4e441e68e330ad624fc4e689cb02ca17f445d848b139e24c44ba45fd938a0f341e88e3313960f3c9c889cd1386272421984a312b915ae2468345041e05fc19b856b0bfa11ac07d80d30dfa0f341e88e330036004c4e582c113a2239c3eb876711fe1a3c2fa881500e6026c08386cf101e273c46b93dc902b09242c8801329a51d9e069883f114a54649a089cf0d9e27022fec56b091a0d1419b85fc8d9f1f8cafa45fd81a6266c2fe87d71dca27422fec0d3041e0f441e79391079a38cc4fc866b139605942fe89cd0d9e06a44ba46cf8cd6083c3fd881510de2144b8582ab06fe09cc968944713a917f60d281f1102a0d5c4288599847a0ab22b5c48d068a0cdc2b583d1079e4e441e68e3313f2083c4cd89cb138a059445d85fd034a1fec46888090b3117f645d80d30ece07e41ab823d0bfa1b3c43b48bb8fb21f5c87089ce8bfb5c2c2fe86cf10a517f61bf82a904e64b442fe4767879a0f3c76d848113a219843db87d70ece214c43b82ab2e1609cc1bf837a8ecf3b6c4e887d70d9f20fc4088599ad0e21ec4e78079090627022b5d1f1138912361a2820f067e12348f8856b01ca27122b5c33f041e0d1424682bf127d12361e883cf27220cdc06989bb0dfa16642b5899b127e273493680e7138a123424589d1138625d44e793690a4a3f722ccc0e3133515ae06e89d50ad63b6c162893d01ce251a2b5c56b127e0f441e79391079a166436789a9136a26c44ce8491134624e44d646cf81ce27122ccc48b139d15ae4e881df07a20f3c9c8856b13622674293932b11a2230498384a3135915ae1e883cf272219a44e685272136270a1abc6fd06650d0e141837a85871b4c1a38916835f00c451c40d381a60b0c0d78953079a0f3c1e889e314260d5c4c193911176515c2a788dd068621e471989d9073223221a1c3d10ad647a2069c2c3004a006c010801301a63a5c4b183cd07a2034c71982c312a6282c1ab89d90686260c3e9962681a70b0c4a983d101a615ac50484890906285c2cc89f10bf647aa069c0d30ad70b0c505921b06ad034e161856b13e2260c1618491128a008400983d101a603147d3456b858615ac1f78a0c8ad70f341e891c886af0b0c0d783cf07a2278c9c88a0e85870b0c48e85a30b22554c37483cf23c50b0ea6a802100260d5c36792ad058616442cf865d0ad5) (ReplayFast.packedGroup 6 0xa9e10483952e660a9a510c9a50e61287e82e83112079287624989c90819286e3f1975e9433364c9af46db8b5e180218bc6bf062d1ac635886da942f183c2d34a158b2e1ba2509c01d0509283e0059410941b0ce45264a0b85be003c9174a0980820264957449389264fcc72e4a0380820572500cdef0b7a4e8cad847c181ca199c9cb47b98ac62f242938bc08ac714a429f8d2c8a5f14bc63344938926158c50085678ace14e4b5745679782148c5de45618b3a163c32c449389261584721845b1b5d124e24985619c2a280a249c4930ac2159ca7d8a088927158c2b384930896390c35384591ccd124e35387c10f72280c31f8a090926282c72684531c61282e22f84591c41124e025858d24ca124c92f4a09941236e422d8e4c9413119422c8da69407158c2b3928b2772280c71884651b45280e22f84611b7128062b0856314022f5c5e1852b17c528062b0856329ae251468c49fda47e0f8c005858b081927ee33e8567076a3b1a315c6a50c5527e678d830b1e6927de7dd828b221927ce29d957493e3280ca4e46db8b7a00f426486da8dff1bfc0ba84ec93d706e43aa891f06f2364c3f793908a5f58ac630852f1901214e13a80e310a621dc155879f266127a6062928293cf186c39949e58a764c224f1c30b1fc5278637d873093bf0a4c85949d5a4823c8c18789d49367038c4d949db8c8e5b4a4ecc207259927563018dfb00fd274e413973e93a30dfc9a9401f9282004400f80d10452273e1169376939b263c0cd49cb8b821baa4e4c06d2a792716063891a93871f2436883470eca4eac75149c1818a4e0a4dfc0e5042603249d28433137b04143cf93cf101126ee333864b2dad26e6a959420936f41f417b9054927b0e64984473d8e7a24f24dac78b0d7a569496e49b3842a4bd237fc4eb28361bfc16f49b181d6009a4d7c7490f2126b63de87b10e5d181e0a4834502ca1816ade83b68b8b17144a845798c0e15e430245e98bd25c6a4d5c25d0579004e009924a8213004c08449a980265e6a4d3c0132ed906de00981b68c17004c3054401802610021b0c01306c1269600997309347004cbaa49a180265afa05dc013017500660098018933f004ca94499d8026550a4cdc013259126660099402932f004c9804995802646f2395c0130e551fae00987ea9327004c92b49918026488a4c7c0132441262e0099224804f004c01345a78026169a45cc87310de218c43288b89313057c1d54985851a0a6479c49839e3e0a4c81c497ba1720a2c7a24979841e5b8a4bbc0371e61186630c89758df622ca0fbc1f503ed25ce10983be870f1f341c349718cd228024b6c37f20c125ae0378de685ab1f3c16a496788ae5d8a444c21711110b362d88de082cf059c166494f8fa6253a4a5c2b31295253610d894c92cb1f64b4349638bda5c92362c6c51dc5257e2de90b0810b05b4042495d842e5e2a4adc6f72e45255620e8ba881df004c15281d701dd254e2f4953e929f0d2ca7b41d3841e074a4a6d67f2489252e31b929892931f4cab449458a865b82153c2092c35079e30d95ea804708b401182a704521a9c0f342a7804608b411482a70b26168432c811d1e4125062c985a10c85008e1c1822f045a008c9828393137900963ea8024927f0d2c30448e18fbe4f12189c6692dad0a9e0eb82a5058d008e0118229045a5e640f3cf21023a59f2011c39b00460e644ca402383ae169411782290b2608b44e9802313d609d4873904305960bd44ef90f712861b92011c9d3127e0cdc1898955045e08a42c985a1045a0dd40d2899504120edc43b882b0046439c82182c505e6195c0e480bd1e41008e49f833703ae08bc1168375132a08241db886f10ee125451d855b1282277c0d283770e720c4c4aa802306a629143e986f311c219a41628a428047265410489d303ae008c115801112e205540b1814503ce0a9c7ea493f83ae08bc116893f04ea27ac24a8375128228ec0d289df132a156c10489d3067225144a3c877076d24fe117822b045a42d487390e90622277c4a192ff148a0d2c4b8431383ae08b418989eb070609d449f89df128608a4821822f21ce16942c986e513a60bd487b493f83ae08b418989eb070609d4117893f21cd0c4e10981d701c603ec117801f045608b4008849506ea250451d81a513be03444ca855b0732031479e8f5d06220c4c6e183b6928b075c117822b045a0ce488790bd21d20c4c15381e6928708bc115834f2b0d2506117822b045a0ddc1ba87b50fd924fe16589d2927b069c36a493b882210ba040c171010124e61d7973b074d24de3e6944692630394a3748c98cce5b4a0adc2130fae056a418c2132d4d075e0eb88c9058220c2493c2132df120c615f88310b42164c32c967d003e113c2c98011247224d248ec0e527a523260eb82bf03ae59f446482c11429232611485930b4208b4340865926ed20c607b867d2e25196e21993e083af075c48e865a83af247416388c9136626944db864b0b42164c32c8229045a00442458491024258644d0923b03ae20c2464c9a51192249a48ec9a5119224744d98927a61214d44d5491d8d4e2694162893b019224741148593003e16841168011091e1aac24489a1247658642278a351e5a567c22a828d1e9d2476162967c922f0b1432c48e78d4e0b1a464c393133122ee3a487929173))) (q (ReplayFast.packedGroup 6 0x543691f800d050616341f1550799ba1b4466f41ff873207faa82c5e30e11540e140827f0b2a58b2a7dc7dd0f213cfe79f8950993b327459e834116353a06328865313263a02a7bc7770c5e1972a74c6fb02f9327619f834b19392cd6b298b34a9cf12bc68c54e18c123362a6bd6a529cd53561068a70a9a7013cb8b54a5a5060cd2a4bc4e30f8906660f781fb033151a62df8658a8c3562c10054598b7216f4b5a90b2a5eb29043744a458b821dcc522474f86fa1d3c97a54579f8e1d7c0e8957d1f8e1d7c20b81d097370d1c19c8b9aa8ab3a1caa38f9888a7114c8f05449815e18fa8acc7bd0f621cc23a9c74f0ea626a2766d1531d9a105c8ac51a7a34e369aa23c9a50e590dae31d836aa88b04dc7a654358eaa5652a16c17b040150460d88201026e0df2911c0152445500e4af875ea7f708049f9c3230f894fb6249841086d70dac14053e594864b6a9d4d13b27522d6a9f0cfad0e1e3ec29e7c493081d4f3600e80f8a78f2904374858b0e114f163bc8749289224629e0c5eb14794ee671089189be337c416f52cd8ef24b327cdd5bf097105362d8814c9d034a0c3e242f7a0de414c17b8fc09cff39fc740841b1f354ede249840aa757165c96d53a39dee46dc20d91fca73b1f6c51d4e7f9f123e4c20c8e7e8dff1fbc37f539b89a239729cbce5d09aa47ca9c5c5650e06169a9a8cc57167e0cec64f53459f1e0fe47974fe3a85a3f8caf890a89507292c19f8a82a68313547d8533b9b164332998d50300fd4caeb3d8e86a64710647cc49f398fa31dc4f98c5aa6171214079530789ca0802980c013135927c638789f0a5eb1d4c2d352ef876a17a494652578b2a495a8d4d1a91ded30f661e8e869f53132c26a8fa89e3b28bc96d4f139e1a3c742648f12a59b1e143e2501dacda4072788cf0d1e361154788516f8c9a51528aad16f09a2134c8aa516fa2a213548b752c9899e3fe2956c4d509a646ca954c5e908194a661d383af0f063d34b9d52838e0a1c042d35275854a075c1da827906d2263c100526d8b3a0b8a933c6390f89498691a87328d2323cc3484fe59fca46da92bc59d0e11494e39087270f89493e8529085082a423a925cead214a106c84252458ebe074420d8eb4a44b1c243e25223803a05f2910d0851f961344851521b86d20e9a90ac369016a536a8d3c369040143e63bb87830f893e0e7c190f91eed46868d38ed49ed339ec7b384171ed13e360368f8c9dff02c407c4ee7a282463438791909813302419f8b009dc31c3c8bf4ebf9c4a35fc20d8e1a9d77462c26890009d733bfc8d08ee1082a3b9a3b3ceb91d7e1d9c75d4ebf882a105c75f52098cba1d142d35173934a1cba768c0cd019229a21e0c3c11da245ca8f8cfad2c623e3a003c70f0b5a001a8edc7091b5d476692e8934a38b4b6c8f651bd9cbe373a8d4c1832055469e0c19000a34b08f403186c3064e36e42d35183891a153a8c0c7db0f2145863da87ad0e5d44a61cd93cca2230e645da510f8096497a880c17d04013b468c1841b1da143fe8a4830b1fe143e620d8e7ca1ef269439550e18902127285cc5c90cb142d652085a690c316bc43050b186163e1a708c0570bb2384283ec30320f92be657c834b1829426e2f58252823322cc39985c71349043608c810d040104ae2e6812aa12b425484d8a4b0296291a84dc1470292299284aca57151a05145374f35a12a3cd42d58f32a12b16c42db8fb8a127507416e8173206541fe4c9878ea0c331b45c78c870cce3a72823c3411529410e0db851aa0730bfc18190a883b3572cb3481d899530cfc654503386ae0ccc2f186209317262c27650258df657e2810c0b7016628da4fcc9f91f753e7618591909e9b1b0c16f4f2b9e563d347ce828b22013d3614682991e99145628a81f6a02f0a5c804c2951f5d3f8ea16830b1fbb0bcc8994fd585e60bfc8884f2b9e56411c8494fb7a0963cc414990ac8a4f14fc2938bb09f4b1cc437b82de9f1b13a49fd4f4f9daa105c8c04f4b831a064c05549b7816e114247ac3b302de0802130c3530fc6086c37e816f04c1189e31389b71f8511be23788f49e7311143a8977109013bb61b19258815702ac9c24ee38fbe15342bb4edb89c6141c2848ec69daf4ffca26819a9d8f1f1424996ea9d47086c0b8819c81df03bc15e4e97855e364a035c06b00ce0802260c4f5098139e697f95a30979399e2dc93229cbb39747339025099e4022733c4c3098a404a72ed0212065393605a82009c87565c66d864d1a0d38c61a9819e9c43113c22686390a3536a62e38da902a61ae435d862b0cad385637d87349bf706d41004de7884613c26f0d6c11d591a6e37189c90d721aec34d49c9ae021b8a249c493139117a624985e88c57124c31545a38926168a6e1c4932ea136e624994449b17124c6c54daf892652926d3c4932c6d368e24997ac9a5b124cbc24bdd89265e325d4c4932d552e4e2499748949b124ca9c4a4589265c62055c4930155290e249974a9483124cba04a3f89265c7251ec49321f128ee24992149473124caa54a37892649d2518c4932a911a6e249869a8e6f124c39b46c389261b0a517c49328b126662498998945b124c9e34a2989264bba3fac4930fe917ae24985ea8e47124c391472b89261caa513c49324cd1fe624987f8825f124c09747c589261f12100c4930401) (q (ReplayFast.packedGroup 6 0x42a2831d0ff20c55e168349141060e45aabb8d1b105c15dbe7b290630532451abb6c6a92bf95d8eb5383bf2ec31f4c6b4519d895e33b2895c127025244aa1fbd19d07ee433a896d12d204e0bcc851500ba016407c26190269d773aec8bb575192220b528ccc2951f7141e683c9198a02f31446248bf718aa02546255009a0125d4480b5083a14e40ac17991309b7f36fc8414dfd8b6217646fe575f93360af2b32d665210944868909086aeab14bcac64945928a2f5aba9d09d1f9613348545751853613da903d09d0d6a41728dfc5bb240d3c867508f20a24346fc17a912096f719a43338b7aae9f052c0a48ae2ae9715ac5c3839d18cd25b618e83650401189e4b686268ad70e542b55749836e147a3d9c7bf0f661cb2ba3c3b32362508aba0c2e126f22932b29c027236304dcb2951adad36197a72ed1ad1cba134c8d8573f8fc61f7c37353d98fc64f62889c6fd0e59407678e90cc9ff73fec83582f322253c46788901d08ba118c80357338b8e36e43b78656ae6318d4225554f8c12314a3add54f0b3a1d6ab92c5152cb95c8eae786bf2b9704ec09b95cb05b95c7631a8450ae3738d43c38d74ad4b1f5c49851278fb61cba81bd037224e5a92b8ccb37189a05145d7571380261542b68c6eb24cf4de452046358c6a499a8e9d1d32da15c062578c76adf3054cbbe56138696584ab72c7732d5d5b8e3b896ae97271b84395482390462e4ab5ac03d2d69449e81b912709a24812b70c7a5275d5b7e3f1872cadbb1f6c3c956d1919e1f12b65cfab0382409ab60d2db219937961b78de505c537166e28480ad7f46d481484d523fd5af629c8537177157a601b95e8ad6b00d401c8f0cad5f1ed43d6872c82eb13c427581750eb95aae26191eead5347dc8d9841523955a968e184d323755a6e2e3877b1b721962b4cc59d2f552706b3a80331e5d1cf61cc89c087170e2c39e414f8996053a07ac1ed01e952ee3a294ba835b083c0d65465841e51926abc53d1aad45762f6915c9eaf10647ab50f3872643caa22c1fb2889158e29e8562930f1f4c4c349ab8cfa26aa200c60b08013ce633a8f38a6e705cc9b952fb8fa24beab4ac4292dc9258e0368962acb714142c68451003a163c25f541786c6163c2c6965b050917ae11e85ea90b30f1ca0b46d5840e21622c3c3a30da90f262c383c8835b19a40d64833873220cab46c2f521c95a1e2a08becacff513c6ab8bd6a20f0c141838ffc9fbf3f7c26a9106acfb46cc8dc84d3201559ee4d38554a73759ec1cb839d171d46c6263939b236159ee5f68395191559b636495a524b12c5e58b9200acd30cb4199822f2505592e1a3834516b92cf61a28b3ca4330ce4b254ca7a91e329c8238c32994f0d1c6539219178d523e698834718c152261a5834116512c8ea448b1306722c8aa44c33f068a30e258dd48f06720d1458d50f7a1ee004ca4455f9abf20802b29c13b040153e600e81b529f107766248cdd1972337c0ee8c969aaf150c2a38d56991332240c55505aa76400483a82f3222d4e5e797845d212d27ce3cb89af935e153a1e8c3d113e547ce2ce863b2a0a1f128d6d1f3272e46b472e544f8ad2513cb29565d945e362ab29c2d30a6e14e45e456378df64da208fc11f021e08029c5d38b0f8958c63ee8794816f02dc226562d84120efab15ca4127e1589e3db8794ac371f4c1dc5619a8e612f4a1a45eb80c617aa2d1c3b30dfa168ca8e895b0ee61b844cb939ca1bf17a49e74607841e181a827d0df23ee428c82791b29d9f3b3c89e81831ffd412e798828f2095583614a82891ea5581e8a09069052a3db25cac39307362e52880c01d016e44021c1c38307322e7a8b9c4bd219943ce1c1839917051a9632986510d4a1a844d291730ede18aa0d8c37b03623d341bb4f81a1e63e041459076ac030ecc4c88027040204ec19a55fdada257f47a882891e5d57f6147829520911b8e2e386e2abf306dc4db55f7803a12da3d5c0e70f5557d629f8baea9ef058c4bc4df78b8e37dca7b9252a20328a488055f1a6a63462a46c5671a5234642968bc28acf52342b355eb8a6214a466c46e394821b8a3f8c3ad0fe215525c9cb932ea6169aaf4c03b1e0149c6875927120d11c0e38185f2abb7440cb4d8faaab970ec410045338046004c3c84047808e28e203dc02f00f5149e29985272cba2ee2adec06d02e21042ac7c5d92b1e3c8a708c5b11c2143a68749063051a451a4bdc97b207d56be2ca8410a09f00f471f4f55851a0a647aa4f578b6200bcad74f219e423d5c1478295209d405e79790171efd3d1e7a382911ec94c862c59320ab6306e42a7417d864605f2ad5d6bd220943b68768289228d565e0ff8f20931f263c013812f0339565631d8280ab1b12bc6304519878a1462804d18f2012429aabec2951ee545d614b82991ec93dee8ba8f7aaaf73ccc149904caad30a0c2c6923aaacf488c141858d2476002c007817ca2eb11748ba5553aaa60a6c14790ecaaa7451c14990e8a7f7451c7b2846322794fce9f983b306d60da49fd554b9bfe3ac4a0d53f387660a046d3863b27e5552675682991d0d551e77b91fd214e0f5c8e750f5adba551c14990f4aa8f3c941468f468d0745a43419068aa870a0413f858d24f954fe9848cd8aa7b05c4384553986d6540c1d885e92a060da450e552b82263ae4a94c2991cfd) (ReplayFast.packedGroup 6 0x35f26fcceb91cfe1194231919e9aff102420585951c5135f62098d7f23e235f40648a9a9aff104ca6b8d7daf063e8264ec0c5178d294605796b3091e25ca430cee51635186619f8cb08a5f3b2c297914e815f218430c8a51015e1f84ac383570dfa05cc3978d7d2839186652880af0c321cca352d353164518660578a510d4a09c411d800b1afe08ec005861890c302bc64e86fd0fc2561c5288860993b1a9c70986a514a202bc64e8df90dc248bc00580af14a218646bfce25163532760578a510e6602bc52886a51c261c2c34085cf245e003cae78c9d076207fc6bf4c9d815e1a7464e4e2591663e8470dc6f92f8932763f08e1a8d4b29440578c9d0d4935f61b3869d1475327637e95870fc22186397835702e6507433686bf2e7a09c2336c66d0e6d1a9605782c5003e327443094ad0d4a0eba662c475040121865288860993b1a9c64e82c50582035c7b58d931e8d327652880af0e160b1400f86811c2635f464e86a51bf24d8c7284c9d8d02294464e82c1198a27ac3408a51193a3b241d097549afb35f47124e1b94825cf2709ca5104e119b6162801f0cda19bc9804df9a2c253ea6bfc0631afe3afc70d8df900ae15e42ec831120cd35f60318d7d2f46384a7a8ce63002a12da764c6091a653af61cd8af29b971f8445992c31f421bec51f443988724e8c21c8f51236e438c77b91fd1b2624d46e546198c3222cc37c97b0993b451489e8ec9083641b259ec63511b1294630d80ae92e7593c59e8a94911f3a6426a8ef88db74d0478a452f882e455a24cd1551fe64b247fe40af8d4e02ba1fbcaad0696294206ac0c52ced02be4b9826701aa3e8405796b30a5e2c14b628471126a5e7206ac0af2d6625cc29782c50d0232741608267061e36f449a930d0932364c23584711d7a42dc2ec8f23108648c444788e90db60fda057c0af12e60124133852f058a3e8406a80152e42568c95a5721960a5aca057c97300925acc29782c5193a568c34e849901aa005405780a909024ad6207858b25695ace353935592e6099c430c6811ca225cc13392d712e6099c024886092e71aac138461d92e64d54aac452f8d4e14bc30e837f26a6454ebf5834522a55a5e06480cd26a629c2ac6cf6b090a49728cad3532d2d45b62c090ef8e960e9a85ec2c11b2514be29790bd1ea143067bb90ef052645f230ed0bd0c3a1a047284f6fa5a2247c05b4e93a32a3ddc8be846522f126bea5589ae8a5f121485e925d126a5e74297456bad6634c2297c61d217a121492e84130d021b5cb90906d058214bc3ac856b295653ec31d874b050115aebcb90c11d260a6c2be8f708a5f1a04209906d198a15ac8b68f6f26be14ba8b6c681082641b42b585212b193dbe8a18f6f053645b285ec61d04e2012416290bd01aa005487492b50b165ec2bf5ca9506962c4a8a9c34716d543a6ad18b04a18345c48a990c11d2638fa85ec61d04e201242098861858a1a0406a80af22ce3b2c85f914f22d2456c01885d908aa2182836d1451d9244f485e80311c7d15f61ed857d10c1333e1038a5a974f08541058a46871b0e34667438f874a0e3c5d35041a0da410487457e981925562bf3cb4127322bea96bd1671d96106c8a74601a5ae1802bf2d239001e362abf1ca4309714c9e5209326afc346448bb84c923113d3e7a79176afbf153c9f2848cafbb1e1c32f57dba89a067abecc0c718795f5e24880d6afab5f5406680c914dd5f565de80c51565420684090a4af073ac4b6256e9a3620b7a411c1712716208c3de97832dd14b1e96397d4af0b013c51c50ffa1fe5e12bead7af085d5f4e9e387c4ab7b56f421757d19f1a1202851d1f921460a647d55303845a5e420fdc1ef03f60682201c1ed260501c62018070af9f17949e757cd8faa1da2be5d32d033d5c4633e879901ee5c42be4ca310b4d5b16ad184092a8a17b419955618d52559415e4dcb8b5e372a840cead210a40f447ec5892ac2210c064908088735b147a888fd08725f24be597cd054a106c6e595919b2624d247ec8fd2f925f2c20d97cc91fb5b14be484392f9656442c48843110a5f3432588fcaf9b3e3c14d9176af973a1c14d8ed49b97372c47e57c99f5a0a6c8c657c785323e3abdbc67d2f6d5f1637d840eab570cbc7c6832c9ca33b2c8b3914f083657fc85f91671eda39448a7510588aa47727a8cf512b564414147918eab570a6c14990f09ea33d447d782911efd3af677b8e8705263af285bd0b721c60a4c7a05049a09256ac14b828d21e1412682490a6af8747f4723ce471ded5f067568419211d4c8e9918e86af6f03dc15e57b59806169a985d30b085d5ec6217848508215ebe3e285e90e114146941832e93bf3cdc4ef9050a0830a4414b9040a21f047488757978b5e16d48b84e93806200ec74957219ece44f414d9152aafb047424f5553969619245a750ed8c922dca7b9c6370c76289a7a3d5531e8e3dca836d0ed20d91b5e36b976f2afa41b28bac36f0375036605680d88dbb013cb9046d7aede45d4bcb457b8dba15ec36b522ba52e48aca9157ad90ea23ecbc657ab87264e0abd4c0f3085d5e9e2e385610dd15e8e2ec8deaa777548c07293baaf370b9c1809132af330accb1d50d5a1aa1a2a824d049052241d2bc8c7250e3e1cac52089caaf1b1924345578b8cd253629f7c13b06f543fe9f7907505fa)))) (q (q (ReplayFast.packedGroup 6 0x4b5cbce8a5f019212aa802d561058d3f4e26496c89f875bbc54a4fc19f8240147e9907d1f853f4e17e82fb1fa53f06831910720de0c247e04f3b8f5e3ceabf5cbeb0a623592be5c49d084212025f3c53d0a4a2f9a120d79d0482297a802c2ff05f20c0480257c5a632094a358d06922d6453c358915eaf6b094c13857b1865e0cb4b45c7af2d155ea62178483082156f610d84832b795e8e7738a94ab7b56f40d0579788525f2abaac40303f65c960268a38ae43109c1384241952a590c3e796eb04825bbe1a58af4add70d2c56d564386962c52af9d1b105b53e767ce90452be63f2a8a5d14b09d5359eb218d66988f311c54a537f8f4a4dfab6dd28d01e60af2b67c62f0762496c0d896b387660c7c6dc548bad66522ab62c9c510ed3e768008f9d20e95ace292853d17194386870849e8fa312bc3e84f1395663c4c68d56ab8436066a8f4d02723f613348f455a1adde3be2870c41d21c1262e09a898aaa5b54b48bb51c3801e56824afd1c312be42342d69088a2ff0c7c1b387c49fff3ffc185917eacff0ec416d564f80ca108cb7552c9945e4b22afcd7e321994edea9b93b6a23f3b0c88f8417224930de3798c36abef07b42bb4d679a6614c46b34069816201a407c47eda5060b643f692dc976321e4418482d897243323e8ca9518022e3c6438c61105a2a4a38bc7d10e2d14ae2958bab19a614b466b452b8a5633ac2988bae8a5714ac2a18bb0a79b495451c93cd02b93a6e5218e9a924f316463189271511574e1878354a2ab0564a004945a4ce1ba22b3c56722aa2512ae5c5250a7a2ec2a01d40328ad563623c842e83ef0c7418f837303ee0802ab7cd07073a2ed2a85c4832f514d069a087c4a9f736e4b6c87c4a9e7267c24d48158f622052a72c395175545b63048c8722da30024acc7af12b152b624d9657092d525eb6789f48e071014381549189724b6cafb95be998b5484662548d8cd24dfa9b9d09d099242a2809c26d085d0c1e182830720254d5600694f2a68317ac33f53378bc636ba74dd2e50a0e525c74d5307a66e2b1a96bcb0f127e31da444c9d711114b2696487bd09c64f92964cdb92db24f94b929306987330e46008b13035a321a1b9c20106e65dc295fcbd914de249c5e552b59716316c2988c74a4d31d24ab751c392be16ec2d891c2a43331e4b7b8c68a3570b6c6e182dd236211ec9bc409596fa2f645de8bcb012a2f5274dca4325bd32066408e9aa33f31d42928c5a9e27249c6854c819902133c7894c81ad5646e2291cc8118be148c63049458ace2514a46516d8cd25b4a8aad48d0a56150c5f15145af6e1272444c8891a310b4eb3f82d29113346c4448ab2990314d42958c80a27b023416f816b0335445eb42891f24b1419e2e3973f0aee36cc3c3950a9fe7031c0814fa990620d6e063835a85e312e49bc97e285db3ea417682f12ba50bb689982ed21513ea68c8911705ea41d279dc7b50f7a1efc9c549b78c6226da2a8d5cb05bd149eaf086e72dfa149c2a891969e2713148d54ec98c6211d4afc4e7b8bd2169a72fd0771f86070c7934da3a0be3d343134a13952a0d2c586461b97ae031456241998c760dc45098da2815f0664057861b1cf6397c0cf4e7b84e2186e30d819899631ad428c4c9d9d920d1c19c8cb0954b334c5528cf3123a33824d7c6091a31080e7898fa92db63e5a0ccc6a7040626bc35582c503325dac0578c9d02de0dfc8f881a104365a5c9a9948e993b26bc0cc976b0d560b148f894410192031464e8439868e2e1a101c6ab04e210e4057820326de1ed4a7d94ab033d080e3558271135e066421c87dd2ed602bc162819f23e25984a5587910e96080c0648382935f1aac96b81998d5609c40578199135e0e9c9b98f3a9cf345146294a6799ba0d1c62449af8d4e1aac21c80af03324dbc3da870129f6319413841998332384c73d4203840643720ccc6a70331080e1a0839914cd066605784390fba1aac13889af0406419c9748199074e1d2c2c0823b0b9e1ba40068a412f324afa101c9af06fe1aac160827108721214057848f1cf60b1429087790a9e44f497f936f0e0239e4ac5851f074e10c49b9954d24d2080c8aa969726120dfc7f9945b020a4e0c404879f0fa6227c2368d449fe73fcc5495155a612523a89ec521135e0dfc2478e7b26123ff24d7c6ab04e210e4057913d0d5609c424784390fba02bc4d7819ea28b0d1c6804f3baa9a067a73dd76b0d5602bc0bf82c50d0239ec6be848f0d4e3cecac68f4706fe5a5a79dc6ab058a5dac21c82710d0202bc0bf8e7b1afa123c3538f3b0a4244f6833819e9e7712bc85b4e7b9ee23d9c73d8f3b0b5e00c4300c0570bb21802833d4ab20cd10e635386ab2ed64d5416083af087142de55b80c51785327664e8ab893d308544f4506da89e53946995067a2da1e5a3b4c7d90ed13ff66598a95068230e27f9c34715a13e8e5568347150d3b2654a834118693afe222854e9d7b264c3c84cb386720d1c6594e51a5064dba726ccd31542337466a82c3189138a61d893e52721384e90c8e129c4b02c47264e13952a0d046184a2d945a5ed26e5d4351b264e426beced11f452a0e1cc8ebc94a32d741a38b0e90c3003c9f240af8d5602bc5288861082652442448dca941b28345414861815e5acc528848f10c12946bb596b30d5602bc1628a510912) (q (ReplayFast.packedGroup 6 0x50143ed826d292a096419b842f20be5abca8e85e90df64a3415e94cf01ae2222358d405125a1f6c1a986a7292a09b43588da320be5b7c2a681590df657e26d1c6b10d4e1584a02892d058e0d4ca4a826d1b5e127437d958d02b2087c80e46b1a80a1e34353892d0fb60d4c1a7949504c609b432084131d16120cb6f842f0d62056473180171b453a2e2b0878d0a420cdc7a19700925b5014353949504da4534745834d25d624b2779cef9099e3bca496c13d0ac21e0c3bb892c9d1709b421786a7058e0a94a02914d04c609643208337082604f41aa837f0f060c3c90a84830aee07b406b81591d163204b3e906520963f8c36d8eed1fbd3a2e0ac920d12be190490c8f13257e033474583dd1e523c341858f969d1721f491893451d1548563538355280a04f4136842f058e525412c849d08ee5edcac690f9242a0c8c10f82009e870bb40468f9c9d173a2c7a1805704854d167a085891d0d4c1e6c785612aca1c2487c504ba68a412c9838d1b0cce342a9a2c9d7299e0af433093072cfa419436d8fdf85163f7a983d345257e031498353bf87364eba7a6d67f1e9939ee6dc8e7aa767123c32f533b87265b5a6d7cdaf0cfa12727c0c5671f014b5e0628bf0a29b1e3409e4d2d8e0a34b23aac63124ba112c25b875529f13bf60638ada9d8b131c8a64eaf9d5e3bf417a8ec4a5473be476182f51d593ec67d88f5f05ea3cba947d4e32f8934fe2ac855d0abe34fa910c013134a34b28c8c5eb04a53bfe3e285f3134d31f6aba8c6098cf5bac54a45378a6e2a1663b8c8b0a82318229bca8518b614dc6334a858a6a14ec63e42b985723bfa53bca7715222a14aef8a8aa31346448c484cd200141de83b911905ce450a08cc6a10231487e90f8e5f03864882912cbe517d148861798f5ca43f41dc179911899830e446604e818c3e1cca6a9c5250a76354a6b3c3b31d0132a61a58ca88f831f243e045638ac6359a7b7d25d1edd379605a8de48e070d2ca3246798cf21c0a70ac7e31c2947ce3e692a2935703dc4d549ff803e0b144ff4a2b803e0b1451551a58f5e4cea849c6bf212511be333846ea33f1ebc9e351858c6e47ca740c7dd1d0129163bf8a44a2f71ddc9e2469b8b821a6a4e1c397138514ce3ed8532a28b0cfca7b5117ad32219c3f39224a0df5e640cc504ba4423764b3e4f81a0de412c7c05107818a2e3a840d56d03f2512a5cac399172941f612c9005af6e0b1a7f8d7990f893b8616f93ef05b937ee7f8914303863d925d3d1532c865e3c5094a099bf6009a4cecee122f5249e06680c914e113a6319961127650aee2748200833306643e241fbadb60b1a09ed00501320aec09e8e571b1e158432f801f14121f7c97585dd117651d492a8775011a4b940fd826d0c82197c24188bb13ea104c358821b0bba026406b8d8f0ac25ea496087bf124e43cc9828241054a096425582952101249e8c2892683f756f4aaa81fb133a4892504d00514120d3409e819501320aec6c785610cbe104c32082c704da0ed4a3a86b1085e1274ac6867d07fa3c743848daf1901282615d900501322a5409e85610cbe007c504808d1036100c96e90f31dce267444997ca9413401404c813d1cae100c5d342bba00a04f472b856105760d3404682ec8577395c2b0865f222a530c099808d141228b42df86a905764b443d781f12ada0b1a802c159027934e695d842f28f64fb209ec13d0132067c131813d01325e9490993712576363c2b0865f082619047ce8d390b921964ab2863121c21f7cb55953d1b7134e635890cd28021fbc96e90f2974f0b1c12482710b7e5582496c42f093a11dc1fe97ae848318cc9d995e32dd25842108c92d03be50e2101c211174d04ee16f82dd02764b4209ec5610cbe104c320813d0b9648bc91e86a9001e40143588203160a0d5469c84bf058e095445d914484071904209813d247a401435885cb245e003c32f86a90ac2080c120911705c2585472e5005827a172c32c922f001e1aa42b0907d04c6172c917800f0d52158432f8255058e4014ab093bf05c141f6582835505be595492d90f28483098cb49864104824016124832d03f25582120c24122d904f609e85c901ae5db2516c2710f27092416342bb8d5255946c78561003e0b848d28a2d03e6401209ec5610cbe104c3208f9d05761ac445d8203160a0d5469c87ef097e04f496e90f322a9080e45d8793040522ee3ef854d1175080e06b8203219a12e44acc2591bfd1e4e3ef89591cba1e4c3a4968492b315344ac46b181ae2e2c5468c792faa081c3eb839905460fe47bb4203a51e12e410186b11a712566b4290cc8d632a54bce80cd2dd511fe5c58c7918b631d43eb88ee8577035c15d8b0506aa581a15dca9525ae087c2b0865f07660aec4ac8e5d058e092423f9759066a07e478e447f8766445c25e966d056250b215dc3b3152a4b5cb49821f01ae197c3ac85610c82153c15d977908fe0cdc8b69759219a3c7415895fc88ff0ecc94786b11e3a4b6cafe921f28450aee10f80d70cbe1d642b0847f0576568c25e86b09ecf032453247d19ece0fe4792447f8a42190412482410fa10aee18f831d0766153c3c08daf2d660aec88b891f05c25dc400e813b091a11fc22742bb87660aecad6977085770aecaf145238a46467c63b506fac1a3e02831c2492b451ac687f8a950d62) (ReplayFast.packedGroup 6 0x121c91e8527092a197c2b085c90d523c74a6745278aae125485c85c92aca1e0431897de892b48f480444478126086404a81112f0a066c0b592bb057e48f4ae08447226a1fdc9bb4447812a0afc08889392a1a24e46c982190402063c0b59249075e0e9c91e8353058a121c8df844726be159c5d48fe323d211fa223d1930a9e522c246409584da02521e8d3f10efa499a04ac3532b82024c10c82c504c6044415f809507a2125c223871d0b3604bc0c792551472080400684950376149c3cb93d50e96481450a948725820ddc2078f968b371c7419b819b257605ac3aa859b0a4e1e5cae792dc8a4f2e54b3085268eab27ac2cd471d866e14842a789eb0b36063c100850d251a24d41c1459ba1e659842cd43d1812a0afc13195c104320b141e884478cbe158412095fc87a3024c2438095057e044413183532b820cdc10c844707a204bc0c78a390402003424a8567016e06ec48c94e71e420a0c2c6859d0dd25694640449593d612521e8c33728f6066c69c816b0b2e285496d913d19020f42223c263012a0afcae080930432153c4f58447031e12566d38f20888f10bc243821928f649d47904095857e044413183532b82024c19b8219058a0dfc1d383af0e96111c1b792771b1e15844a08783227a025424a8143031e08040dc95a50ace320423f8eaf175d12564af821928f6066c95d80531e3a4f3c0b690431d3d025616285610c820864243842f0eaa4b249af8c810ace025423f94e7019a3aaa223c2bf0222098cae08093066e086422384950e3a063c90193768e3b0ebc1bf819b257605ac2cd871d26862464a4a856718fa44d4896471d9b2652522cdd4e12b3a3bec38e4495888e098c85083a7057e0444049821902fe03ec2098487092a063c1009203037202dc48c9464892b121c20990a1074e0ebc3a595c1012608640bf82c501f651ec0cd92bb00a6465c69c816d0efe165c2cd913d1e3a0dd486690431b2611fc48c8d78888f0e9c1d7874b0222098c1a98093066e086416291930a9e12540dc92490402063c02989cd232e125c86f84472375465e10c8487085e17a469c51938f0a1f9a237c0e708dd3bee9f7814b1df5450ea728c489faf0284a174baf99da33bc5d797cd19d53beeabb8cec9d3f0b1407d8e5d28ae2a546268c79256a3bea38cc5fb0e310f46313879707a136fe5ca95e11c86466a03dc21902fe0b1407d8ba908fe3a7c6df8fd700ae01ea0d1d4590345001e8a19119218e465c0039192a0972e5498290f281d703ac82555ad8b9a0f9aacecb8518a64c4c62651518b3a530a1bac93906e93fe68a885711ff155ee3c29342aa7b172c3545513a6a633fa753c29b1d4d53de3c790ef0f2d538e3339380a99f525ca168f80a6831e0c3bb90f9056e4d02a4ac851146a106c7a453ed9cba4fb2a45cf1d26f24f92a32c851252a28d250ac58b142950de3c496f8a85b1d24adf48938b7e125c44995650901508e01189932db94fbe9a98bb28ecf363cb9b43c18ece0f023fbc219058a4f1449c40bb80a602ea3b3c767051e39fa1b7c2c52f4d02d605a836f0fee5dc29f6c9192be14f1e9848c869b3f0ec4b0892671b3d4f162b08550a68b0f8c91f936b0b1a00341418f209a5f46c469751bf8efe499c9ed5121a1ea329c709504bac3a5802823cb9d25ba5bf2757d04b2242106c7574cb586720d1c65a4c3ba08e30ea229c45f08a54186b329295254535e63af929503a1057e0af92dd1af246fc879930920c146fe87990769af335e47fe86d69b5f02342c78c91237d34beb7493791e99329e4288a35082e3caa456c9351a5e329caba82171b5e22b407f530782261d9c1458e7ea59f143405b528dacc23deca9f4f43aa7e2eacaf58cd69a5f2f0c6978f43183549d613f828124db0054ad75203874e0ec48d351bb926a3e84a70518787322e3a7dcc909057a5edcb2c4f7b9ef6461a7d9d1bb1f263ee422f8fb2a37746ec8e08461240546ee2328463237548160fa81f3240948563da87ad2e6548168d895cea22f0ecc47a91b1222d2626a398988a3c33d2442884191e5546fe2cb858f0c425ed28bad7cf226f2424138513586c649b4aec50658b6216b42d590b29d875684761906521493b0ebe082f51d861064892512f9a5e5bdc6885117816a45d2855d473259e0a143a88516a0cb0bd4897504ba156481417a9134a063119422d91e0a03b18246008c871e862e3a38dc5fb0e35406e2e486592aca363cb8b8631001650da7aac29b1e653d267a4957b1eaa3d227a8d3071ea10006ace80009fbf08dcb5b91be9f2f364cbcc84809bcb08048d88de49ea351b46da91169e8719a474e4d79a91636bc6bc8be69ac714c46b14f13a15a40c417991369d1714c46a18e7b841226ea5f3c56917ce03fa6d7cdaf2a262efa6d7c53d0a4a2f7a667c205199d2fc61468f588e9f0ac493a438f83d21d3a1c6c38f071a2fc26d1c45f08aa406a37fd41b0dfd1ac613586b0925b5244a4b46b18d4e007c13694950d62171c6d4877b0ede24b439086df1cf610ba496c6b111131a9cbd346b184da501449686b11112368c24196af2a3a256c64086fb2921368e44486b10d4e24b4a02826d085e5abca8e895b19021bec25c95bf08e21272444c6b1280a24b413686a70c82222424197d7085e5abca8e8f512dba0dfc4eb8f1291131ac4353892d058e))) (q (ReplayFast.packedGroup 6 0x5a4c1d3943504810b66906936b00a60b1432f8783092e4dac2b085510eee49dc19b83a705b253ec23b847106d24d7ca088567234a148a16cc0112d26154432082c501f60b64a2191a72446136c448916c85b30e9c2a88939282253e40f889b08483576c12087f70f0a2decb6b42418c1244ba0d6c06d0c82098c162821d0922122c0d6865f0ac2363c3ef88bb057e5b5408e8259022209040fb86271bfe13a480b840926d60f02120c2c50cbe22ec6c78561043a190400882410aa20d543138a1b202e10249b59306835b01b4162865f24ee1e0cb2b406d84c604740369008812b122c24889fc80db06b4091811d057e044413182d900da0ebc3ed851880db06b416c80950246047415f811104c61f9c20e837f058a4ddc6c991a700da07c48c9957b27da13945d447e7858a1f9c28cd37700db107424382c506d6469c2f4806d12c61c743e284e50c6e452a16cc095035a048c08e82bf0222098c28c82d88a475c04922919c8a330ebc3ed88ad25f90b6604a81ad0246047415f811104b2098c16c837f066e0b14476851908ee11c49bb91a706de4fcc0f88fe32af62a54aa78523203a17ec9e34519a6ee469c28c954491db00441aa42d9812a06b4091811d057e044413182c50fce0b64456c47726ee0dac8d38f8d0f890da61b591a706d23e3476342d9858a1f9ca9c9376812b06b40918491091602543f18a1b081655149db8a3f002a005c1d7836d0e9206ea04ac48b092206b409182bf02220964008835505b237fc2049545012a4eda0d6c1ad023a098c804436f863a0dba28ccdff02f60dbe05a8200835b098c08e8123057e044412c81ad06de14647f1436f86de146618e91a726ed0dbe07d851885b30b1416c87df075d0b6618e91b12e820b64a3041ad86fe098c08e920d02460afc088833700220b1407d83550e1606b4476836f06d627d450c8521115a2ebc3258c7c975f004416284af18712866b9383ae91db47847958f4911da21420d6c01106aa1c2c90682c501f6124424587e31a5e27d450c952b18922fdc5848c551862192c0d64a1980220d543f184910e5a1bec9bb9567234d27d67e381d11d6a5744476c5d700b201f483288ec8a33551c28c8e492f820a6499149eb9a224a6c60d46b3943250d228cd20d2a8e4ddcb618d9313d60a6481e905d21523f2c84790970d66049c05086250a3127ae7a08e872d8e3cba4e6c011058a45bc00882c52aa5262637d951c9277351494d8c2c915b55d4643489397ce5faa3fbd22517ca358a3c2c53d1d151d561bc87b52d5e4b4a38ec48712751b0682f872d1e9a005c731460389c617b436087088bdf55c4301452798c214dc98443d18f621edc3c8436f86c657ca10cc5611b1e476a0afd37321090216136819e80f71e8c38a40478ba6511a008c0030242047403d819f008e534410c92791036099c008842122e9004602380850b82086403d81a102de067c422815f04ce0afc40d8403058a28e4006801106de0f44245973f20ce499c4a289a91ee63c821e8c89320110dbe2e082c5075e1dfc49c8a450ee628c4b1d930286871d2c3ef8790810b057c023807b04ce086415f81a102de206c0cf8403058a28e40068011010a122c1b78343222a0f44293865f25ba43cc7a745278a4e1f8c306861514463af41bc827f2b2d149ebc9828322410f4682383d086df0214245807b080608640cf8a39001a057c0238267057e06840b782c5075e3b8c3ef844d0aee34bc93b836f088f205cabf829928a90dbe0bf80fb06dd0f465c28c4b189239ec62a436f8a4e111a042c07b080608640cf8a39002200340af804704ce0afc0d0816f24f2206c04282c5092e224c1b783430ea90dbe16283af074e1d2c1b7860d0c2a4564b9384811d7e43da1b7cdaf0bdd057e023807b0922121c30b861f0e3a08640d0816b24f2380c0b7819f108a1b2c13382bf0bea206c16286e7128a0dbc1e8877f02bd1c761338219057e06840b7881b033e100c1628a39001a1c741a1976d0ea90d0eaf9808d0d8e16741a147559cd23c8238ec4030432067c51c800d057e06840b7927910360b141d78f510bde1fbc697878513124ee46408567193a539a2f7c37f0bea24e41418d93230a55ec456404780f608640d0816f02d6206c0cf84032f0a28e4b928047001a09c415f8a3d0b1616542cb85ef05060b7c49c859b04e2537c2178fa11c26581a2cdc73326d21baa24ac9cb0ee2289a0d1c7df2cad02ee2f4840e812b165cac5946a80f7047403d40938046174c75e407bab82024c10c8095092201ec91e8ed7247e0f8c0f8800d0b1a163c15f8283227a24e49a2407b812a122c24883532b82024c10c82c500f6098c1368111057e02ec89e8d2f0ac21f7c24a40bb8046068c32f84e91dc64c144fa80bb033608040978a39001a06ea05dc18f0175068e24a8ee30fbe068c95d8131147200340dd874b1b3e1e420d1c4952492068c7904495972a1b9cb308dbe83474b74b1495952fa61e4203dc095091612441a995c10126086416280fb075e3b8c3ef857724ee4acc13181a304da096408882bf1a5e12548d3953902d605c40c7948b00f64334a014495a5660ebc1d3874b02fe03ec49c92bb016e495495484951d86149e0d1893520c112567d08447926a312204ac09304320b1404a923d02220afcbc2947b03364aec0b58447268a) (q (ReplayFast.packedGroup 6 0x399a75fc96b1211219e2e3886728da494c6d24eb58dfa449a757c0111b113aae131826504aa48f405740a9807e566c9c280a9146e479a6cbcd97032a063c0554e499df246e420d91fe9c5b5c7400e8d8a9b4711c42174b019f860d1c1a28b0096f744148fc4a5194a2592c1a58a949413266cb2f49b7801e48fa496c0230fb6183430a8ebc91cf257408248cb92ba0efa449c6df1351212e3d797bc905b1df43b88a412f910c1eae3882c81d70c1c07548159686334c68e8da715651f0e50a85cf21691ece2ca858d27f241fa3bbd74d1b46403422c90068ecf15742ad8d208eab1244163471d84960b1a15ac2c7056a09c2273c78f04320c9225bc229058e0954baf441191960f7a1daceb509350ece34f8766864b45843c742198e8e1d144d441ef8f7a1f0c40a969b136103fe0fc97d080330c941da85c9003203fc35880d70d4e172c2e385bf0b1e07bc32f849f0936086c3ef867d01ee3b8c2bb81f713f649dc10c8627219a11fa10cc1970e3a35f425582ed08fd07be0ac86a7003203fc12c83250b921ac42e585c70b7e163c32f849f09361f7c33e81ef117608647578f9d08fd0866bdb83e10f32189c23f90cd22aa27ec25c84e521e607a43aa41ef8d4e006407f8259064a1724358849b2f6e09cc2e3815904d60cdc06b85bf0c820dfc93b81ef2cfa40dc77986db083635f20f7d7d523e235f4150884b10ea0f3a07fc0190d4e0b1c07f80190d4e126c10c81ef0b8e16fc399966283df07bc353865f0fbe03dc33e8219076a03fc00c85cb0b7e162c1249063289609c48f391c32996536c273854d27ca51ca10cc3b503de03fc2e385bf0e660064353821b0cbe126c3ef8ee30cfa03dc2bb83b31c9208621d9c21b1d462f74aaa41ef8d4e03fc00c849e81ff03fc9d985c70b7e1ccc00c86a7229a120c06b81ef0fbe4b9c2e485bf0b1a112c2e387331d8d07be07f93b30fbe171c2df873300321a9c8a6857703de07a409e84830b9616342c597732b6a12dc00a83b30846104413884e326810ece07f93b30fbe171c2df873300321a9c8a6857703d207bc0f5813d0b92163c2178483276656d425b801d24ba5dcc3bb94912836379c3de929881ff171c2df873300321a9c2e485cb0b1e0c941da9405229a127409e87770f060ecc21784e70132022c048821f01fd139e3cc83e104b65eda1d9c49d076a3aac1ff83fd1d7e09c21bad0f31dcd0c9600c88e681ff1ddc2c9858f036e410c28e847508e63b2478e84e721f1018e96d8c80803304842df85c70032004407f806c80330064353865f0eea49dc00885c90b96171c2df85930b1e1634090811d0222048c15f815904e208f403187331f82014c54a8ee721e6556c2a891b1064a093c50440ff87661ecc1aa40db912603fa00cc011023a2dec09085c700da00440ac811d16f6048c08885cb0b8e16fc2c7858d0e660afc00c83a72ee20a047e0904b2f4500662e585bf024209c408e8123057e1724008815900a62dec08886a70b26163c2c58ed71b26197c3a580db1c5a0dd42a892170dfe0064764892c86eb0dd4a1a89b681b7121c98c89332f8a036c7b7870721f13b5e2e385bf0e66047400885c91d8f021c4eb979c96f7172c2e385bf07661ecca598b0506aa2dea761c7bd29321202376c2150dd93afe12492c69d6b5c441634eafa19a45cc3f7925927865a120fbc1f70aa11b8e3c386e29d57108c24f4e9f83524ce25c9c23d00c608ac5c94e8b8d3e51a273dca3b29d139a62bb87e509353926124944b222e4bfa6efc71b10613756b96878b0e65373610786f1069636626dfc6fd0d9d36bebc1941a93b7199c4ed4da7841a01e43e9834b2e5e51ba6cfd6d310ee204445295830209367631894be9af3416419786bf0b4d358ea158ff09a73289c9934d2f9e0a3c6c1468f0098975ad4af44979868a25e24b8d69d12e130e64b8933f269930c610b820f16912f96643834516d12ebe5a4834518c12dee6ce8dcd0516377a456c8ad2415286619f8345186527262e089c893eb453c6ec9068938f48748b249b18f62589a4afd493226d2506b228944915b22b4af291b691db489c08148ad88c2117c7d748918bca108445447f7945e1d723f3c7c5063e370a3c2c08910351d7e55680c5176d03e602f80f88e3b59848f897d5052a057a31dd66123e20a5492541cb840e031c0e54523a19223f48be451984e63c82274c2631e410da600882c506d1125e10b820f162501b6036801102b10f0631d828286371f14190909a85b33c2c8588f2683a300445d98aed17d6271c5f041c583a20714b6541d1a0023dfc0e1918a80db09b403641b588b2468a0d6c393230d03ae7ff907080db098c03681ad03a20b641e0849706360c7418f8111057e0474091836f0402014c162865f0ac25dc41b9891f036a03aca7d87811f01125e1e0806d058a044409193c4878307440d6806d0c82098c19b8011058a189c15f8369ad2645b216cc06d058a172435481d104c6090608e95fc83a3048c08882bf00da06b413181d10c820cdc00882c52d260e9c4b68fe322d9074603682c50cbe1e0c4a08d8f0ac2048c0888259023a0afc93b837f035a19041318337002203ec1aa855105b2104c24396d521f21bec120895f085e1c7496480551cba48640e88dd50ebd090624382c50ac249dc32085c90d5215441bf8011058a) (ReplayFast.packedGroup 6 0x5f8a59ec00316791efe00187be9047000c41152ad80065eba849c00321254aa600193e4a533000cbe75137800644da7b9c0031ee54a36001971ca363000c8d852158006485278ec0031e39474e00191d28c6b000c31a527580065cc2933c00324cd46b600191aca4e3000cb2e50f9800643e292dc0032715263e001898ea4a7000c9664a4580062912924c003279d490e00192a8a45b000c9e052278006494a76dc0031db501ae001806a821b000c0864da9800636a234dc0030d3528760018a1c8927000c24945e9800617a2315c0030c55370e0018dc29b73000c6dc4d8b8006362a2b2c0030ac92f760018bdc9753000c5d44a4d80062932520c003148128fe0018a3e947b000c51e51a3800654da51cc003147128de0018a369463000c51846c380061b0a517c003145d03a600180e89453000c51447f580061fd2391c0030e451cae001872a944f000c513412f800604ba3e2c0030f8908060018200a13f402cbca8183213d3fb626891a29fd34b6c521c00326f2290a7f3c2e705fe3fb47f384151fd1489617382ff1fd94876180902c9feb2a1c62a8b8518823fd45fb5217818a2ed2904ca79018a2dda893c35326d140de09d9304917f482400188bf06a21bf490591270dc24c5c35f8011003e1fd481b48bfa62e22fc35f92170dd548660209232a42f17042ed83510dfa00444598792a41709742ed52098bb600443c948bf8dfa176c1a88011117e1e4a8dec48b2379455e10d8413010e3b2c0cf81a12aaa4cb40b6914f0836105c8b3949322ad367e00187e308260224137873325863854bba80bb2ce5054610781509333084c33380e51b3e20c20abc003008226640c98156a40b0814adb5203aa923bda8ffd1df23df0564800406d8006025c0364b1d96160ce458e51eb800638944c751dfa3b62d0cba78b0aa3b705140a38c5aa37f000cb6851bd869e36ba6bfc4711afd46ee6318c592d4a2a228d3d4df24de03ca8d2c0032c55468e267902ca33f4794239854d294d467600c8642822b045406b5197800601b2896c0190cb10dc61b89594a21b35f40088ae1019a2cca7ddc39307322e127acc04f255d0a3e7ac910d051e3eea644c0032259208617c82e505f63efa3b2c345028a32241e7407b80f61d92309c20d0c2620828c9c4f7231d196e298865aa2471a74b6c4b5da24641a230cc61906960d0459046198c322d728c5c70f205946160508625281532a69fe9534963f32a458f8b54a2fb2c1400894408bdf015c01885af0bb2106c2f74f5b8c6238d2784c30b05ea3c240468f5aa2eb28c439a51738fae58b2739c70f1ce51d7609f875c9eb30a4414d8f588d8b106c71f44d38d8a4332263d1e909a6131c8f7516facfa4ab426891fa8c8718c43214e2d8a0a479471647bb910a192ca7647b98f761ee2753ce771d4e3aca03dc79b00f545b62d389931b721e528b0c6bf2d7145568a6895523991d6eb2d9239001a003c3ad514da3be11746e08faca27f15cc3be85569b2f1a7424f46c78f7a1b1a0fac1f303e928260018d96845b08b45044e9f8b5e59e26a9c52d1d3d1eee29a8d5286e71eec1b951358c3e44fa7a5c0031e95333e1e0937a98971f7c89a48e38f7a238a07fc7bd01fd0ae61e98c4a81e303c4b95420b8416333a033c0670571452e16291148afb16ac2be481990325d8a849c5c12f211fb62e090928b4b18b4b6743b18b4a1fb20d8c3b103611efe2e692f48d8f1efc8cf43738d8e0dca055c003015544fe1a991bc9d7b008c75e51378b824c0a32bc2c5222a496c9828656a26b1d24b41512f886256d2478c0e5035210cc0e58825113e230423687a511e144b67128282a2430d4c3995117809e48b250bc617142d445600c86a8a1034fd413847558d42187c2df95650d52445c3aa82bf1356512c84081ed0f5e44523aac6a10eaa0b1c12e91172b46099c2df86a10d521584213811102460474ba395fd06fe1e243c680632be1445e133861f0d4216fc35491170f061dec09e82bf2241445e88b86a10c3e099c2df86a922430b1c008811d29ae49c288bc25d0d42187c2df95650d520afc4d582bd03da445624e8577220b5f748a650f78022127a86fc2f91bb1430e316867e89df13bc27685ed081934063e987d91a0142d610a939f11cd034601480d1241941b683682d2a1631f5c3e68d36a1374b0c939863ea0e35334282859d1af612fc9218a2ea0cf01249a3408584de0212751c26b1d4541868e48eeb083247aa6dac45d203118862df96490c424cdc6da4fb998920d14599437586ea2a524eac9092f6e5c347dc487fa18610dc89f480582ee0cb23a0c87d110e21fc918880513a906ae3a082d10355416664382c5152530fe54a8341187d40de2d38e5184a2394280ec6ff0979405e9848c60a00f09bc0cf4fffa6122b127f8c011058d3f1e0088403016203e27d2c8451f493f0e1638f97855e09c236ec5d10dba09c27c6c0af1ea348f413841f583e207d48d342bb85761f120fbc6c303ed3d167a28299052e3cf27a2d0c9052a3d12785c631217137ce1178df30172594a678d0cd19e13c163de87b50f5e002c0078e7a9df7488c71248e38f5e0c7c7a647438a5a1d0c2ad88e29de71f5c1a086f3290620c210cc219273927ce3ed89f290c3218491c4ed78c5e4822764c1ed03f20672763c01d001a09e40774e6789aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x259c2098417083638dc73085e51ade394c26483731c825d74238811b120d259e73584b11ade394a483d2cf143922462388891259e529c2ba84928077029c7358e651b8e390401d84d506e516ce08a857a86e70dcc94095a68af7006c6d643dfaa125d6a00dce6b13e2006c01b8463120e394c703801b1cd627c42d984631db60f7c2bd8e4087bf00dc2d9846307be220c46689671cb515ee2ad85051a2d006e4f8801b0af5381e4f8801b1cd6381c715857b9c4e17442bd4e2b89aa371c09a82992a9a374a703ce071c4e00dc7298463120d381e70b8e529bdb15742ac8d2287f7157c2ae83fa93e3029c732496788ca152200dc0a71cca006c4b38e27084e39824b3c01b1cd616cc2ae8e27083a10a471b8d8d13e23834131857b8532374a00dc413014e00dc6f6801b1cca38dc229c8af08a5006e2bd84131cd616e44b380a70abe156c2ac801b2ed23994720850508c6343c2418d28803737b401b8413014e39ac00d887d24a2381c2318e711c7a10b421d8d949c0f156470384831a31381e2af8d0a9bdb15ec2098e6b0b72259c6f680a71cd6157c2ad97691cca3904282846308e2343a6f6ce6b0b72259c01b80a70abe156c00d88831cca390446684630a9211c472d85051a1d15ee2098e6b006e12c472940a79b8236b42bd80a70b9318c489683f58abe15641628485091e34440648ac0814f39ac0538e270b7215ec20989671c81029e2e4857b014e190c72040a7884e10742098e370b9253142af855d014e0fcc1fa80591b21029e4468895014e3a146f64d77824235da2bdce0726d63704735857b1c4e16e4bb48edb1b5915ee7358dc126d6381c2bd8e271c6e36b42dc8967082e10546c6826f1cc115ee9b58e271cd637042bd8e071c5636b234ac6952ac938ae2dc80191db613247298dc70d4e197cab287811d35381e8ce8e408af746747208e6b1b8246749b58dad0af616b47778e268a97156c2ac845b0a9515ee6d68e070af63902703c4d51c4d15ee2bd85b91db515ee0508e2b0d3e16fc2af855b29923a2cab287590c4618bcbc984430e161c8c44b8e0711e60c0c2bd4eef89aa3b6e22b843d2502518a457c8af07e53b4e3f189e09d0b1a9c88a47f3896604a43f94e39806e114e2da8e388877157c2ae8059082e0fd21b9c45508750cc63da8373066106d622981b5236d2dee5bd91b298574b04a0c821b0fc63b6cb964c29ac46318c3268c8e984f00441628fef2b722c8a612d581211918ae7778e8505363b4a2ffd2830c550a06140937689772ea4963847b093619ccb5695d509750b3638785ff0599308e3508620983f4c843844c1984265c1a607ccd119be2a8407287cd07364e0a603c3530dcd2df6990869b24923e8257ec493081523fe0b88de724f117f62fe8afd1fba23fa53ec8792e152476bd6893691ff4c1c53e85fd15fa08348f483b710ee204447f8c0f00f2040c60c80c716f923fe48e8483091e307c47f8c26923b24746124bfd93461f1248ed1e926a523fe9838a7d133230622fec5fd06a630a447f9339180e2474612860906722ff248ed30714fa086c771848923d2306461189bf183d23fe9838a7d1856436c61288ff184e122460c891d183d23fe2fe972d0a421f8c95b8c0f260e29f4340864916fa035c06283a512364d0447f85f52f194d0639987352eea5f748f890572b3d436e86d8c2aa67f26a49615339917e17f295bd339184e4c1c53e933f184a086c2418c19183e039433392b71856503c5be52b78cce4c1c53e80e50c963b8c5be8c23256e1e6c32d533f8bfa4cfc61593410c3e449a9a0d33f185617f430f85fd0df222fc04c9121226a0d4c370928f04e14cfe99c8c27260e29f49ca8b7ca673123c612930714fa121460f80e50fb24c1c53e873d16f917f62fe8c292682123c6124c29a60e0b1a2fed33f185230643e9930714fa084c60f80e526720efc43b88110bf94cfe99f8c25268330a499c8608a67f4cfc2448c26a67f4c1c53e8c0f1852377c99cc34717f94cde5ac977f17ad4c1e15f9306a64f09cc14e5323a6462c8419c8b0ea6470d1419f8c34a633477c5de5307a3d24d4c6128c1900222bf410782c5184e26ec2458c1ea3d30e4c5fe4fdf8f8a1d2493a4fdd868a2ff27e7c43320313c7e7a28f1e9f7b0d8c3f3431b84a2093c4c9831a8be74f542f9916c9eeb007c163899b29e10ade15b82c69e4b035454d4f099a5e0a4c14c8fbc8d9b1b347ef49e3a06a3f3c14c8f1885ef0bdc4f18fdd2059278e17a89e2898f3dd47848f2486bf20041af81a717a9131626391e9205a131480f409fad6200bc04f4e2d951a31e4b7a8c688007000c7165175800645d28b6c00322d941c600190708577000c15d4efb80063bea880c003220118860018620a043000c81040a9800602a2430c00310c138960018e248f87000c3e1482d800620b208fc003023d219e00188668dc7000c3714d39800634e26b1c0031ac54c0e00197e48fcf000c3f340bb800602ea1b7c00306dd07de00181f692db000c4b647f780061fda4a0c00312810c6e001831a928b000c4a252fd80065f4a05ac00301694bd60019784a5a7000cb9242f180060bc224ac00309294b3600195f2a2ff000c8bf4de58006379277fc0031dfd41be001906e8333000c0cc4e9b80063a6a964c003279946ae00191aa998b000c66252c78006) (ReplayFast.packedGroup 6 0x114e2ad855902ea353c2588cfb07eb0f5469441759b5a157c2ad815900220fd40ba8abf179e031c687417587ea056410d80f10f4e157c0f081db0f4205d424782bb1dc62eec6858d130b0e31620bac01b02b2086c0ba86bd25be13ac77186e682eb006c078815907ea050c0ba854d0a1a13ea0bad3910e1a145c0ba87b525810fd61fa848302b203c4229821b00363b8c24a850d8dce13ae37d8c2a892b050c00d86cb0f4e07840ed87a10aba4fa468a977b1a4e4e44660892488a70fd424480f1096236b422b846307d6392c2a6865e87eb12240ac821b002236b400d94870af6382c74a92c108f21ebc2bb971b082e0fce2d98dd287d712c46d6845708c2391215dc4b11b5a006c22b846308c2392cbee8e4482eb006c36587a70abe07840ed87a10aba34ec5e68d410722331a078c0f102ea006c0f2c1770dce5cb40ac4177a5d60562078c17502ee22a40f2817502ee22a423880f11bda1564a0d8ca481e311c423a847302ea05dc4548ded028612c41e9801b0ab20aeca4385110a2603c42228a1107ea0fac37d8a272bda01041f943f58ab228446f6801b283228dc79d85c107e7368c7d08cd887d71564698801b0d96076c3d08c7b16910aee238817502ee22a40a18ded00361b2c2ad81db0f421564275978709da3a543da81f10a36359463d8b6282f713acb4584ec82ef006c31882bb0b8e05dc35e92df290e1a7c288802324b6265cab24177803618c415d817502f605dc2428d9c8577171c3bd86a30ca905de258801b02ea05ec2398177057618c42e383f30f121dbc011925a857715742ac850d19ed05ee31885c7292e19720bbc01b091236720bac01b02f611cc2388175090612240bb8f5b1cc905de00d8573148238dc22984951cc105d60bd801b096236b42ad855d0ab205d46918d5d0a1a118c2228cf7090a17220bac17b08e211cc0bb801b1bea050c2588dad0d96076c3d0855902ea5e1c74a87af0dc639942318b49194a31ec698417b803637d40bd81431b5a12c42af855909f60aec1fa8d1108c6006c0ba97870d720fac73243f5828605ec00d8df5057613ec92e81752f0e13b435c83eb256607e420b8f20857713ec6b892cf07ea15d42b985491af6479415d43f5803612c46d6855f0ab2529c68884631cca1e1c31883f52ef9152600d92cf24ba35c41be84b11b5a1b2c3d3855f03c2076c3d085750ae615342499243276639942318d0b177632f46898391872224920bbc01b1bea05dc93784fb896236b42af855d1a7e34ec68683d50a92338a0bbc01b1bea12c41e9855b0aba11c471984fb0a1a05dc3b383d51a9114362ae85591a460f546a54177882637d42388e330a161114286847508e615d42b9854d0916331447a8a3b02ee50945be44fb803637d42388e33096236b42ad855d0ab213ec67a8cf719aa111424484630b9338d473244fb803637d42388e33096236b42ae8559090a120c69197dd115d05ee2588dad003615742ac884528ba1bac0bd8df509f648cc00685c9112211c42418e331a4622be2318e6491234b3c227925d0b1a458460145c9803637d42af855d0b9249bc67145c9803637d42ad855d0ab211d42388e3319ea33dc286857511ea05620bdc01b108a5174375855b0aba05ec2e49473141222bc67a45c993e2006a0bdc01b108a5174919800d0d7e224496f870702f6259c00d884528ba48cc006889102f64074a5188a903cb157c2ac8d1082f7006c42286bf28ba224496f817b0e0e050c6d681e50f4215642419409253e17248a988a919522d22454c4b11b5a118c2308e6c9123156c2ae855928e62824238848314391bae448801b09620f4ca2e86bf108a48cc005800d008222a437e89070dd61d2c3ed939d0c6a11cc22749078036171c2e08e7108363652454c4130d7e50fc9f88a150b8e22a475c48918826006c25883d3112236b42318906943b38cc6ae4a098abe156c2ae926f1a79241e00d945d108a241c4f8c9f1001a48ca4f8c6bf108a4b7c383817b13e211c427849f1a94e259e227973f0c69241e2af855b28e61d9c68788af88e238ca448c4130d7e21146fa9233008212547d0926f1afd12564e593f1233e125234fc6bd1bb9114e6d684b1006e105422945b3853239922d4c0c7159d08ae2f3822b0d3e5cdc3188893079515ee2ad855d17be1d9c0638ac88a93157c2ae849109062f3468680c7157912c62588e2689931a9ca1b44b1896236b426485491b5a0a5470c4549a47a374a264d23d1ba60a64732801b07ea50da258d7750035105e2ba92d287e7366c00d43df882a0dce4579514807735c42b987c48037006c6d68373007648dc0258e6b28a648fc91e841d0abe371c7308d8d1ba60f7c71b4373823a00eca29923706e64944a268413083a0fcc6c28d9087e700ec1b99251289a10742099237082e0fcc71d44178abe1574bab43f387e638da208c41d28990dce01d804b247216a4a26841d11d2514c91b8e6b1b1a398471b8e731412383201dc57b0076035a08dc2671ba500ee01d811d003635da053d2411d3d00ee01d801b023600c47359769014d046e08e8da0814f047473585b90036029c6db8db108be10442a4403b9c4e15ec73585b31b1a00c408d8dc700760dcc2588e671ca621f42829251251610ec2388e3686e7104c20b841b1c6e2244730411b9b1a00c40538e651cd6)) (q (ReplayFast.packedGroup 6 0x24c4949876b0f3e20245e3889f26da020228cc5192535061e3e981868cab051c0a58b088c3b3a649708eea8bc3051c0a48b848b933c7486645b38f621ef46dc94688b5316a412e811d058a099c33a847328d209b4a5e867d091619d42f086610f7a17d400889cf0b9218548ac85b31af224646188c270d05172649a900926ee1a0ca6b95d9065d16ce8ac89a30aad16a615f811d058a099c2f0867f0c6e430c79094a702460b1413685e10cfe18dcb239645074e5c548ac878b0aaa4584a1a458791da3802025c04b246e49822bdc7d31831157e3da86fb01751576a4d87328ab73a3473b82971cf9017e02f84808ab3304c30e8aa889ab3f2c26a90a88a971f144d3928c81f311d407c454985fe487228bc32b0401145610d88f48a23529c79c854e8a1b1b5c82080ad2865142637086df13364e72276d6851369139e4cf80f8882b051411dc395200108be08e822f0d7e53fc008822f057e08ec1aa831d27f2048c644423b84c60434790422f821a1afc39087db069e0b7c09d801d20dd04363c486bf021a3704288422da01a40442328f0c821b043435f84e70d7e1dfc086822f082a08b416f800f04761e24a5883630a1908b6370822d02191056ac58097085e0e9c28481230222121c16f843b12da1cd2117c10d0d7e173411684ed05bd08b635f811f8dd21bf41a784e70b35043635f87730f121dfc08f86e1021a28ec116822f082a04749bb44158dfa0d3c133859a845f047c370877f0ee6043451d86bf045e1052116c6bf06c60c5c00e822c821b1e2435f958b2ac652c416f8363001e08ec286810d26ed047e3c486bf023e0b7c007823b0dd211f4008851488fb0d54b31411f8d7e562c3c4847d07d60c7c1948327287e17042e7811f0a2b035c289d34926ed047e08f827088fb1e2423e80d70d7e1446288943f0b1a144c170801d050a4dda289c36326ed144635f8c6488fb04843bf847d058a291415f8011058a1afcac586e9128217347d08973010e0c7409191a288fb11f423b965888fb1e2c3bf87890ee61afc117870724de506c1f5813f24b217a43d984bf26be11f428882c5057e19fa288d26f0d7e1e2437485cf1dda143606b9376856f1ef434e82b726dd14260918111236113ee578834715b513c613882c1232113b6007923489cf187c9f844cba0fa1272259c2b104fd12c6a7e9008892b1a743e2445381c642d221ec2c5003e265a21dc4931cc5075e15281d7133510b61599628882b266c4cb82c68037006c779440780364f8a1fdc01b25790fd600d93de87e7006c3fd43eb8efe1dcc3e243df944e46921ecc7710f890f0e3ed84e68723015c2ec874080c30184a124373acfa45bc7f6902685770a4c88d422b8e7a077c41941e183c2340c5d9854519d90786b5e95f519e5076e277840a836b06d45bd41b783ee189a08dc5c11482169a078c5c10bca2452060c6951b1e485451397368037370400d8dad096203c408d81db1c6e03046e384cb09660f7c45592471cc2222c441843b07f6244c6c68ddb1cca10b411540c18036046c0db80c10aea070472941db8036046c0db80c10aea0704729801b0182046c23881b71ae215cc2ba92cf0926490c24797dd082603c42588dad1b8e399423183d8838314146bd87f6836f03c46e38e5b036e12c46d6846103862ef20dbc4b1036e134472d41b781e2371a08dce4102360fac6d6843d112e233407884b11b5a396c6e384d10a95046e07884b11b5a07046e38e4108ae10f444b92470236394c26584b2823736b42588457087a01dc43e80c10a9a15cc28381b71cc21aac08d41b78a0e142406080f11b8e15cc2ba84b1003616bca768e591b1a104c20a8a291c6e02ecb2781b6823736b400d85c11a7251b47328299023507066d684b10ab6070472084571781070600d81c10f1615520e0c0f11b8e07046d640c18ab2156c06084b103b633ec1fa855b0ab203046a741db8ab615640608be30abe350c6d684870b5234a2060c01b03b603040788dad0aae1e2c6e381c1838238620dbc50709c644fc3e240c18962157c2ac8bc317a203045388487036d03066d684b10ab22f0c231855f17a226342ae8be103b603c401b83d30786006c07d80c103c2127c15d84132fba0ff42828dc91caa38f471787f306e60164738842d1b29078625885590abe2f4424281b683b712c46d6855903b60fcc0f0839117850fce6d682c50962156455b839188c2396a0f0c0c51b59076e2ac81db1b5a42dc0088b49178603c468c81471b8d076e00d83eb1b3a22a20dbcbb307aa2f5a0bac6ad0f8903c62588dad003603c40ba81b708ae118c1f58e4b0f0e155a0dbc01b036e1af496f845302ea03c42af85591a220fcc9af81db268607c41c8838303c10e4635e92df0f7a11dc27841e183e6157c2ac8d110036120427185150efe38620edc1750ab2114c07883f326be330c68c814300361b2c3d381e103b61e841c843f382ea155c0db81750ab2157c688801b0d7a4b7c0788dad0efa0fcc74d8de9216d0fce3de8477283205620dbc45302ea03c40a18dad003615646f68d19092a13ec3c387710a3e07c42ac8a110abe34442768407036e01341f944fb828603c40ba84530ab234642ab8495a7221564661801b0d961e9c0f081db0f421c341c8cd3307222f0a229c4530ab615640ba855f1a8603c424282bb1a51) (q (ReplayFast.packedGroup 6 0x1ac400f8d8f13261f7c32c85a50fce098c2b08f7503e607b4ada8577260636cca3a904b0c4e462423f44618132206a220c6a10b7e110424886a928d211842bb81ed09f30b1c12e876c88c31244350861f06cd110635087df0cbd0fd607984e3234d0d9e882865e81df362492f80ee848b0d9c1d6410781c6041c99993c8819f26144bd403781425d144438807019e21f403b92310b5e00dc23085d900ae1b14ac98f23048a37ac0d787cf01fa058c379866907ea13e431484408d471dec3e2469f8022007c2c585951ca10ca619485508d130ebc6be96fd01ae3dfa343c8db2861195670b90608c271c841f586df0dc2266a308c71f0c6a046a2fcc037006200f473b45e18bc2195457045f78fb25eaa2a2c1652b99142e2e5953d096d1426755937689d710a4b9044df8ee21df43e2424f849e2012237caf7181110e61359196862b192400d8209074a0c549d787a527010c562a28b4282b74a1c49b40d38d563e3200dc15b15c6006c0698bbf002229ac5de82c3170d056e069801b177e1c0c5de401b81a6006c1a5843915c5006e069801b0c222f0a00dc315058a29ac00d8bab01a6056c6d38ae2862b034c0ad8ae306961f4c10783bf00362eac38d8bc48037034c00d8bc30d3e24fc57141899e3e40fc14d903a8037123c18a869f2a5e034c3e98ae306960efc43a88fb10ee229453584831776039426d897d13022f140c48667252e4d949319523183218942fb85f907da5274050941b111a222c5cb889511be1cfc00d431589222f0c0088ae3127e034a0a8c7532585034e069935307262e1a069cbc71786034c1308ae3058a29ac2478bab00f208342448bbb2526203440f8ae3058a29ac5d5807902a23b945cb418994d62f143eb89311775034e5e38bc304c22b8c5e280d309222eac18a82c903120cdc1a784dd170e2e5c43982cb117a2e7c2378bbf271e13aa237c26115c6124410e820f0fc61bec24596571776148433383cd0bea286c365846f12b63b8cb7189b52b8e27743e2446f970e1a8c5e4418989221f8c4bf8189177e1bec70a96570c1a18542d487c50e5659ea0c4c315059212445d58bc504c22b8c2378189172e561c11e824916f2122c5dd8e0f2de2360a0c4c165041e0cfc37a84dd10e6207c45e84df031111be18a82c904c22b8c5e2820f08de2e5c19f83cd0cd2142a237c4911756098457181650fae561c124846f16f113ae2458bba88df122c2378bba862b098457184eb178a14242488bab04c22b8c26e8877114a0c545cb91bd177e0afc2458b791b062eea285c2bf16f10c561308ae309ba21cc431820f02c6505418a8bbf0f52142a284c21d09220984571820f0fc60cdc1a784dd170e2e5c439816310c6505418a8bbf0dde1e8c3d4848b2cae14841e685f514361b2c7488bc912b63b8cb7195c712a61f12069cbc7178609845718bc50a120d3c5cb8163066e098457180d30b3e2ef2284cbc7178a29ac2848bab0c3e098457193d9172e0cfc5718bbd02b2167c7fb45098fae098457187e312fe184c344868716f24f9c5cb93d90dfa183430a873113261422344c26115c61f5c1a786888c27098457180790c260d3cba59145172d184e1308ae30fae1a1c5bc86130d134f9c5cb46138dfa55b40b086128d0f098457180790fae038c475946f0bea0cfc9ec8b968c27184c275c345170d09860088a6b0fc60d4c2758213177e0984247848903ce1aac5d58bbb0f6a448451f97751f420b040398b7925260cc69998d8284c32f140088a6b04265cb4290826117921924343839b0f4a5b5a130cff10022035c1a984eb04c22e5c344849b06620ce45c3468986a65cb404c861f1d0244d46ea97dd1f2e3c82343c649277d01ee3e48689122201ec38a89230f521a1a344c7c911f2248434446a3aa4a0e84953945e88730cdc2758439178d13ae37d84eb0d5622ca34fc0990d3e2f1c37d8e0b09d61f84add848f0d460cdc5e18135095e1a74a2794bb0f891a7e21c869e8d47123c5e1819f066e182234fc7d3002229ac10983bf10ee20fc0ad93dd1785056e3e9801114d6084c0b8821b02b612242478bbb17561a8c1df869f10ee01cc452819b289a1aac7d082c107da4e645bc46a3866e0d046d78b9682b710e40ad955500e62f140088a6b0d3e1a8c5dd415b978a0044535833702b61a8e2418ddf1755056e0088a6b178a0cdc4188877114a204410d821302e22eec07295230d3e498c0ad83ed00e62eaca068e95222e066a275cbc50d4613ac7f846a386a62f0c37188dd10f20044535808107da1a8c5dd897f0df61f5cb8583830dd61f6c3a58bfd13c11bae10991f317911b8e4b28bc28d47084c3eb80e50cce548c915926b1146229c2fa887910625c2c19b87632c6e2f22275c08107da1bec0088a6b178a086c2758bbb0936548c47f88a7066e2ec2275c7e30436382c24184eb13f5142e1e685f51c290cc62418bab178a0044535883110ee20441988b7910f601cc1a99156866300445358bc5106221cc43187e309062eac5df867d06621f1451d86f7172e519c11e97b7170e0044535883110e6218ca33823d043625fcb1c8b9f06a63b1c13d8d9f134226a49ad819e866303dc10d850b172e0d440b783308a1703dc33e801114d620c44398863117a5cb45df9467047a5edc35184810a160f82351cbbf07da4e3234fc21301ca) (ReplayFast.packedGroup 6 0x56401c403d84d600e43b381350262005c090801f005228dc23d84752e52531c3b592c32e92460c2b3803c8ed7007c3aa403d807a3e4401a9086807b00f44bb4767807200a40ae4061831a018204dc09b146e04c40ae47638b16165c37c859a8eab183484947538d7a3e6a01cd675007227023a1d4f7075d00ceb5a8f2900663f12362c7c5258644dc39846af948612fa351d5d5145d1a5e225926d089919ce33986712ba91a3620d80310b6a210c918888511d20f6c32594dc8d0b106c2da8f232b1e1eec42144e7878e139a341c7db1212157c5c990fa8ca7069ca0f4651a4ba18f46624643a002397c17f8dfa8bff4004b4482ff05d241522f0d0790bc2466485745e1852e3d522d0c089131d017e032805e8087010c026819e8b27402474295fc89cf00ac2d5918489b700447a5446f8b42164c32c43b58ede1a8a0fdd07d03f5028605082d70f0e1ccc1bacb0500410286120825d01410b5e3c680230eea0b5c32986510bfd0b5e16b82410f1a1e1c1ba813d00421904bce897314be0ed403991c304ca51447e08a952c865bac2fd868b25623fca1dac2d7004209043c6878706ea04f44b9979d14be188406b83b5058e1e4c8318271019254f44ea8e7e876b04f431085d114590dd63c087750f0e456451d42d78f1a008c3c3869f06ea0b5c9058eb485af0b5c23782410d520b1c3c997b709350b5e2378c230f1a0904011858f0ca6172c3c982c726de4bfc13887bd2932023c04482e1004e0b5c1da42e1803a3b1c170446f8d3e09043c680230f0e0bc409e83758d2e359a178c61f1d6909063c6878705e21ccc8a5826704810bc61ba8011058a00843c687810f0e136c6dc846f1176122c9b58b0502b2294415f870705e24332237c4db0c620b141ba97930f0236e43168595004211bc3838e1d081e532c484800b2101136e00c891688df0afc2374375858a0dd2237c0112d260b14290864103b225bc346846e898305647fb84578bc25c621e4cc6d1192321a1e2cf670035060632f86fd235a3ad208ac2fd05f640b2043d11903863d7201bc01f1336139a010c08700423b2c01b9285253a1a0a01bc0211d96045401b40a19d0a1a9c1ba9005093500de7b68087006e41a2043c02104ca3b2a010cdc1004241a47b68683006f0a2c74290ea804300841339166804302848b48037217e021c0c0825520d20f141e49265023a453c01082971d2e02b4157827f2282456c9c2836308aa3fdc7ea89f4879300dc85f825501421a0a1e2c037217e09540c080a1010e106c8a792650d05060605085f5006e42fc12a90690ea645a414c8f6d2ed6008415782c68143028401b9290824b1a9c091936a814341a474290eb051637047b640378bea01cc11e8271024a02848b486a7006e453c09185d0806f060409280a122d252bc7b686a700ae16bc22b80370ffa459407d83751af90606209841b0ba2453a092d15b010e04943219168824b456c11e85f500e604947b6906704e1028631280a0824b456c05e86410e86453caff94ed10fa48c42c48293054a364c87540a1879217d411e807304e20f142d58057044648f48a78031083653b4b2081af0d8a21f407d820d0d0a48c42c488130142035c7b640a180ee02840c081252a450f262fa823d00e609c41e283c70b561764111882f110a53b491e914e878b11747b684550eaa453a092c6af00b20f1492880770fd20f24a4e942f024a457c26d84c08eab021c9084753823a3db48b380971d96104c16280fb06d245a42d58753229e57fc14c9593252241a23a9c2c506d245a43a1c299247a41a22b8cff90ae23b1201dc48300751d066a881a910651cfe10980e5137a4e0a38dcb4b14a65bd45a040b7919e02dc226910b25960802386c59512191bae89d91ee8dc7031ca4246a18fa61f346b646579e1234bc7e8828b1fc118be5b78d0500f22b52314c30b0a9245aa30cc4db27d1076e23c81da8b4b1f3c3a141b7836e3f022a8c0b921560f82265c659093a18c43cc4369857e048c08e80190cb218c41ba89d702f60dd40918097090e197c00c869506d2108426580112296006cafe81c51d12195c1c1919521e1132e1bf878921f2169472b83732be10da604b8123085e006432c86310cbe048c1ba8755023a275a091d23d222a05ec09184cb024642e431785612d9a5a5400c9197244e1ba215ac5430bf9048e21396952d9a3c2c0bd82b52d2a5c842b0865f2d9a05ec3208011090e048c08882bf0c321e2487c8e810aa251d47f18497152a2e9c1b44619a49a4454afe4551864e154215ac2b521c1131e51885e9085d0dd626380972fba465c263801102b2131c93b97dd06ea3a048a5817b0a9e247c00890f3280229448a045a584e20afc1fa43759d02452c0bd854f123e109ca3a923d1f820dd2263c17b093a5f741b380190cb21a543188e810d624384220c0f7058d05ee247817b0922131c163825b0c521102263c26b02f511062478019276655843ef95f682f7124422080190d4e44549d997d70d2a190c6c785610cb21f7c6dc85a50f121e349758577058e07a40f695b5096e3dd4a2587330e12131c20e817a898f1ccc209842f0c06320430c97d5098e1f422d2d3b30fbe124435385612fae44542d286290aee57f40f6850a82f74c0c0bd4629892211041b397dd0e651696248801927661a9c3218695222a)))) (q (q (ReplayFast.packedGroup 6 0x197431687891bee1a1a29fd0cd14a10d9e1b3862085b70b6c6e143318a7e0cc2281c1a9018e520464688250f3623042814673858217f216dc2db0ce64b323a8c195043d1ac604b86b08e9b1d343a8933e8ff7277c14c8bf08e07470ca2845b78b6e458a0f7cae517a61c0c5e64179a342450204bc179012e465c16287fb0ede1e243c381ef244e5e9a3fdc2c510cd1d9e52880208087010c9fa45e38bc636022c8c733152914b62a389c4878b0f14296859085ef0bdc3b383010ff50b4ea2782d320d9236e8768b6e8d5f3e843f989348d471a8c35744d18516195c2688a34919f3c041818f368f4722b459e81b48a2b206c20185148a8b354c3d185448cdf1fd43a587370cde14ca466c011032a063c05548c9aeb20d521ecc01d13150bf62eb85d921ad0a3636383d885173edc145828d05323d4a15dc2fd05d6439c15d8f5c8e031c0419948bb8b9a5e5a3c2ca3d0f0a094a457c3470c1122ae9a98d30915330fc19c8347196d229e3539376912b384c01046a1a3263dfa329d11d00410ec664094d309890da6bcd8eb685e30e243294179858a0da2087c34f05e103e608780f880e305e403842b98df245d209cc59d0761020e09c808280670ae401946938fae1a82259c0b1096516ce34985b291231734a3e41f583d207d205ac1f3016919ce16286728d3f0d3434f488da4ce169a360d1130d811f0e0a1921e845308a43e1488b9cf61f12443c37f208d21ae29888f090ab02cc880482d8b8220b2192c7db06490ec62c783b0816b07a405a47fb85d60c0c7df4767a05a44cc17482f689871d9c817900f0986408a3b3d1af09a23b7a041c4e52756020a38eca412ec91a0e7f3924e8b230314544452d819a0f12208c0c9019a29ca1f7d6e12dad0cc64f4942903be274c469431585660a143a387c4847716a424d40dd81ba2d3c1988315169503765a183ef168616441988b4b00360e64208852d168e312c32081251b1e538c5a0848b06622d2c11d8b3300360e64aab887511f621c442482090fae294c06b80c52e1e107c39e83f10d160a8c330827301ba01cc20c841b0bea17ec11894f104e23e245a6871d0d0510461988b4b0036555c43b83990822294c36cc0c51235104600d821d082206a47718b4688230cc45a5801b2aae21dc415820916861b64585423b882208ea38dc39926a508ee5a4823b169a0cc45a5801b2aae21dc41f92fb168510461988b4b0fae120c2488b410822294a2c8c33116962c2c1c9801b26ba21dc41582090d9625845a1815923be50ec8008b470f1604341d3935f286a364c05c863d0b221d9c1f58b4d2f3a1bbc6cc448d803605643fd423b803608ec2488b4916162d0c29c8395261108ee2468b2b0e96006c3ed83311696294c11d886b02f6312c3c78b470a4206a43eb88328477006c585815923be08ec00d91df02b22d0c1bf878b0e35123624688548e37294c00d833101ae031478b85391692120c38d486b969227441988a5310aa2cac00d874b16922d2c4f996dd0c82049435885212f664cd433485f5018a2bec96c961500e654f47cb485596160e049a98b48896b47fc00d448d82f612346258b4700361244ba18b0b1686006cba7886b02b240b417582a6891b1244529801b034e1f6c1988b4b16162d0c0ac91df071240043c584830aee2d040f487d72e161b5443b852d114a2d1c897934a86630cc45a183ef96924c4c00d4331866212245a04331858a294c0728331169a1f4c02c4331858a294c2448b4101ca0cc458582c514a6084c00d8395079e21dc40884b48663123c355848916660cdc70a8b4500960b045a083ef15f65f9c19888a700e6215451980ae86630b14529848910f60cc45a0441f87320314150441181ca016639e801a808b012c403923d058a035c0bf88870826026487e8461090a1aac994804b058a0b04208801b083e2d74996858f0b1a162c0698045024a0084246805925be506c129955d26ed1236092925d26ed016624691830ace480c8e591fb00b251da208c411091e221ea2997da88231f940258411091e36f401044118d560114025841327fe48fc70b90610042003c34e92a92836535a022c0450822012c403d79d0041104612d8411033d107e55c8d31183a03143ec8399270d01160698045083d012e0258806910738a42aa48138f020082403c23f0e5a1ccc994923d007210a420e84130e16049401088071106204c17f81bc910740a48e691fd1dea0164b618434902756cc8e782991f31201e6f090a7211e429475696c3125d1ff642890f50306195a3fdd1df1fed1cb6a5e97750e65157e2af872c8ab7156c7538299052a3b623fbc0e32ab24e0c404879f26c11fce23894a7259e35c42ba85730926490a3f4d61316e60d1c58c47e786060c047e847d199320ce4626459981c6084c3eb970b12e221bc2fa884d0b3209c23ddd613162a0d1c5b74701a5fe1c04a6147b397e65a0454a47af996a30ea3d3c95f1f411e861de93572ec10b4e6ab968705a51e36104821314c91e0650c8b1c8eeb0d14578428b9f6a0a2c884476baf3655fa3b3c7db0ee61b849104615ac7e4b222fcc7e30c2a289c510454b88e6152a01ec03d005e17e4797403d807a3a1c2fcc03d005600d47564441831e0654100409b8bf2388c754802b1e5100f601e84830912048401c802924aa110404d403d807a) (q (ReplayFast.packedGroup 6 0x71400d411b8d56046c30f849b03aa0b1a08dc42d02b2046c306826704de187c060826d023a16a489b87fc8a7305640bc411b885a17d408d8599057e184429c8adb15b20e4c61c4539927a0e6429c8c39260d14ee29d80dc8c232bbc49e85390d0d166608d85690c3e127a0eac60d0e3e1c9413689ab0cfa1b120a8c9a30e55046e30f842d023618445b4896906fe1834133826f0e3e09b42e085f50b320afc2d48aff144e1ce40a881d5165d16665b487d712d2296c2cc970b15fe21d43ce88fb2f1a2db2308c60d0e3e1704308811d003e0b1c3ce83ae8c23184430f871f0e4a52b411d878b0fe1184630680c10e4a10b4245801f01ba08fc33a891908e6184233ac42d0f1608fc06e80c104da15543a68a2708e624d208dc11b0b3a1fb407d860d0c3e1c7c2e08153004653cc395411b8fda19d4011826d0dca183412e871f0e4a10b42e085f5112635e408d8661102a1f5c19c868f165224041cb8a7c902b247458c47ed8dca09b4011860d04ba187c38f8725085a17043f68d79023616a450647ed8dca097430f80c10e3e1c9421686350fda205450647ed9ee609b42e090332b0e07c460187ec902b187c08e80dd297a24d233ac6e50c1a097430f842d0e3e09b42e086751fdd1b9613680208ceb40ccac38d7903e205cc7b98c032839176eb1a814702922e3a216c26704da401c434826d200e1b94008842d0d56176c33a96088bb71b9421685db0e1a1d1c51345db885a1aac3728011003e20b4975849e885b09bc136881b0dca1aac12e89c90bb620543db80c1108a0ebc1bc842d1e41205635589c90e4a29044e546e5904a1b9430f88150b82219c060943f25ba21a443dd0f30d4121a6757920e90cf20541368866904b2054136882510cf206c0988a02904b0044372877f0ee628c44128853803e52dc1d382b304f6046a412c61f0b8250fc49c46e58c3e1b9a35dc6e503fe1aec1bc481584da43f23cec6df03ae1caa3cdc7e525cd1d964e28946896312c4824475581ae40223a0c77d0dcd15c62b88ff68dd73b8cae34675803e224c3aa86750475018e0318c81026a0dca1b0c2c5003e0d84513461b8dd60f643eb817f18ee0d14465887710562f5c0a2839517ae2b14109873d0c364c92375c3d9158a2f5c3eb83f116b22b141ec874103be084c5eb8c77072a4d5c43b882b00e603f4375474187b22f5c3eb873c8dd707240a18e3086b7081c1ad83b687b31e741ec8bd90d0e2b1c062820718f20e7c375972d0a42246c43b8741076d1bae63c86eb0e821ac2375cbd918f20e7c5ad86eb07b21e743f18687158e03141038a2b066e03b41d78765076e148443b87431022184c3cd479d9aaa1f645ec83990d0e2b1cb9c970a8e830f641a2833916b622fc65743d987b22f643a0854700b11d061ec8687158e24dc43b8bd9074a1b621eccd5b18f20f646aa88af1ab10f665ec8c79073e35643ef87d3068e0f649758b5b0d62253c37580ed04b20d546a694f7021a37fa1eccbd90d0e2b1c290854d0e8102061a996370c3e02020edc171011e280c0ed83d88f3755642fe44398dce10e2343c01116b61a1c5ec8c79072a00445ad820f00b20edc4398877103e20ac38cc0cd2af11ac60ac93a91fed058e0d3834504120e540b182cb11720eec3cd879d10d20bc2343c34518f103b635380ec827f04fc526465d9f5a3cbc6fe8f408c431fac1da446fa6be0e9a076c68701d90c6e466962e81db197424f8dc1087203042e3914b012e1974a5382bf01da004407d846f0cbe363cbee8d9d235a1884ab2877b045e4c14240872121e60d54a4c831b1bfe406c20791771daa46344eb966100aa593232ec0190d621c6432f87df2aca197424582bf12891c6621c86b18e321ac4354907d09351c669b5868782461ac2336d31b089d197690a92268b6743cc3a58b948407082c10194d484c31f6c49697be830f056484a8ff681031f6c1a980811c162784b1b86bd0dc21d544cf96e72a8249540cf4059830e0164669849104c23f2468d805919a62accbea96f50906342a0c3c9af030e2acc008865d01b9061e0c38d1b04c33f2402c8cd3091e57c20c3c01b0fae084c19b805919a60fc4aab80c50e7a0e6443b81df105607240a1818321fa037202cc41300b2346c2d987d7030e2acc1308d1d102a17ec00d822b123a14849758d1e84c3016468d818715661f5c2d9866d2e5a0984339c521045519b606e8187156601e402c8d1b0fae0fc400d41878022037410780591a361f5c3368337077e21cc40f801b2632061c1a792051941061e00880dd041e016468d87d70cda0cdc1df88731222347438c81870d9601cc8cb466d80b2346c9838669002203743eb85b300363f2474e85f50bf6347470a8d1502ca581462d45b38b6603744d7865d868a316a2d9c059082643da02cc5b30cba0d4c02286ab058a104cbb580591a32086c0f38e152faa1be4316909080b30b1455982c10bfa038c3ec80588cbb34743e982c515665f547e493870ce516ce1628ab301ba083403c8da71a3a0b042fe887b101e204443a885323e632fc68f85b319420cfc7e483b68b671aac1a786fd0cd902e610d947a816302c405c848083b7495451c815d026a076a147c5b3051e3e1a316d4cb103649220bac49f1b2e05d22d9c28f2f3d030635585c1018216cc355861f1b4a1dec8d246218f12) (ReplayFast.packedGroup 6 0x94e804864b06fe4d4c6b441a3a402429c180954682f3051400d411181d2025c08e923d02220dfc8044111a47a047499480e9012e068c08881bd23b6006a088c179247a047499480e9083a121c04b823f024203ec804878b021a428c9bb811108ca116492e8f9e83470254074848700225a4c06e93530345047e08f928e82f30ebc0bc41a380220b145b489bb16a105e608e932901d2025c0908011034605e45418c3d00420a6c8d44179a31e05e44e641a3823a098c074809720110446841954681d3174415f811d247e0f8c9b5800d0b1a0a0c9bb40958242124415f80e906da102408880950ba209c4a0d94ef04a6162c1f1411181d2068c1b683110222047424881210d5e22b2204c31106da044408e84910242102420b8fa11afe24d220bc0e90345102607481a3012a12442e8831106da044408e848b02424cac204850324ba4782204c36d024202540888491057e122c1628573085a19521e6c0cd2ced0c461b6811101d21244245812106221f8c3968e15067d0c46204831086db03a4248848b00220f3420b978306da535c010441789220f34133870d1d1608fc088811d0916048420b893524ba329a20bc491079a1c34745823f04ce0444074811d0242105c7528f6905323b3220bc3cd08130044bce43cd8fc608fc08880e9023a12442458121034600c41338a231da628fc223436d823a03a411f848b0346099c33a433f9f424b0c51f4111892203a408880111f720082088c0e90222068e9fb824103450c46074802082230f3408880e90922004458d821da7b21bf4018947082230444074811d091608747b5925d21e90876074823f06221cca088c3cd02221244074801104ce4f6458d411182220f341b6857309221744074811d043a122c0088f6b0756141419f84172f290f360748021092200444b9436d892204742e888ac859f4e642e28e0e81d31244090919704da0afc10e848b058a12cc27d85732eea499c0748fa1147e102457e87710b2a143c3ab836d172a5982074c48b09220afc09091970d9612cc167811d2eea03b410e80e9126a4fe43738ee3089503a62458491057e04848cb86cb09660b3c08e84fb2eea15cc076821d069e1c8449a801124ea18d4227922301d10b3e19b8011058a037466a89ed13de302c6688cdb041e13746e6866901ce5b4c439887719ba0f342d58863114a0d3c2369399192e312431285d7282a0b3ca0344fb843a5c540d184fa8a0740c4b2844fb8dce465a259c4b3092204848cb848b00220d54aa5822f0dcd12ce0909197057e0874248848b058a1f8c390971509661f14b22926712a61bac8df44b3a32e0b143f1821d2e2a1c8413696e30966141cb8f91be8967465cbd09024885b26dc7f4433f843a00441628cef067e4c1a1d5cd71259e11348f28d7b0402005400e888a871f0e3c32a8fa0871f28fc57e96e30a1e155219fcb3719c2083c26e89db10ee33cc4528ee3279633aa197c29902b247b20afd6bb09560a640af40cf92f6033c4c1431189225dd217dc4330a050b964d390428487013c919423bac3621cc4888986833301fc0104173868e2d520a9d0590626300209cc3ab03fe54b208dc6df2c6e3c7208cc69908e608ea055c0ab2849027e20c809e8157064c02081970022007c8108475131d00de45f88450022064c020819702ba28e400e813102325cfcb8a80ab0a9a1b7c37092dd0f0e1dc46bd8037057214cc259863e8233046c055d4ab0022064c0c680ab032e007c08c411b8082057409a8131003a064c51c88bf108a52ac008818d0156065c00f86df0dc24b7401b90f302361e1c31097670ace243c83b83c4823700440c9818d015652ac45f88450082057409892dd10f504665ca86a102a60464b7c40f185660662060d05d05d642a203fc07f15b60cfc5c0407f868a0ce456e407d98ce13ec1a48774806315ac21380c108260e3c137811b0d5603c42e0825d04da008409c826702e6090cb33807d210a423c81e90a70b6a01fc0188de11f9648c40d782fb25ee254422a909d143e1d7484b407fa07a50fc82e8a1f05ca56142e28619213901f62b5841304de0304213826d0042099c355811b04ba03c41c78173048600bcb3383111076200c03e80fb296e09bc133838f018205cc03f82439dee0a5c756407f857e09b408d86ab04ba008413380f1071e15ac20980c1084e05ccb338243207a433c87185bd21be0a6421a84551e823f6cbae90d8806300843ff883506223784842803100fd090e2e0811b0d5609740789667057e0a94136802104ce0e3c2b584130182109c0b9943f0486210c9188885106a0c4484290a71c72035c797431185f200bc6f796b7236d090e121885b062244920b9cdc10d4104e613680210ad603041c7842d02361aac12e859927aa05cc9e89693004617d458287bb22a604e419995b9142e07c43348c0304f62c020b9c38f018216649ea826d0042046c12e842d160a0cbc1998173283915ae08d86ab2e090e3e08d86ab0c1e15ac21380c1071e099c3558611093a047433ad1d926ed184608d85c1287e1b941c7837f085a1aac078825d04da121c00f935312de0cbc19690510f7a07e4240863d09f115ae216811b06fe0e3c37293530ad5183e522869a871f046c373811b0b8250fc3558a450f161dfc248860f0aee0e9c429801f071d166608d86e683ab))) (q (ReplayFast.packedGroup 6 0x224055442daed6099445386a72ed60b047729591102509f60ac96fd08ae0ebc80041578932380c2b8411ba8a6055c08d86ab04ca0b0422982c5091e035c34e802109121f9400f827d011e086c3cd8fc7011247ac0c6817102de5514848924f085a290414a952d06d61e2c60f87c4885b15241e2427d82ae046c35582650582114c162848f01ae008424491e72bae09fc2ca858d0b3a557c848924f04fa1ba41b1979b078909f614a952c82af046c35582650582114c162848f01ae1f9400f86a70e6a25d437b90572122493c13e91e723860a5414c952d03ea055c8e297d484fb046c3558265091e1f9439a9057249e0b1406b909109120b0421684531dca25d437b92c305721ccc34e8021003e023c10d879b1f8e02241fb91eb003a09f40c682e31fce0f1208dc6ab04ca0b042168453058a123c06b869d004212243f2801f048e3b944ba873325860ae46be8b1b011e086c3cd8fc701120fdc8f5818d04fa2e74236878b02364bcc3e8446d858a1a2213ec01d04fa004c4414453858a035c453442d858a122492e80d70857099445343f7811e086c2d042ad8d1a162205ac2ad01690db63a08229a7f208a21aecbb50732544a18ec0c718e10bbe10488c4857f4b6c0af40b59cf23eec19b8e1312e6086c12492ff0022091c15f80b5068e33941a38aad1a0a1d7cb7a40b581ee5edc05a88f4857f25cc0088247150e31345c296170456150c53342ad9f764d4a123c247058230541a38bf6848f091c02e8d0101c61cf45db83471709091e1628fa280bb384c02e82c5066e122416082471f4605fc88686a70d56122417782131d56038cbc182c50d020c3c0828809109a0ab4155827301ae3cac79f82be85df038c3cf866b05dd0ab607182ad1c1e1e7c177c73d1759091e53c8c1516ee303490487d307323a3a02ecdbd05822be416283f700ba340459c80c908a5017616283f7042636f470982c115f20c3c2448b350cd6038c35586a7058a1a0406493b51012213444f92d505564e6402e85df048e09cc91888e91d560afe06b8f351c0a3d22085c0e1021508ee063807c845f038c0728c0c84330b04a6f41ef83de2f2a079c96b01e5048e353812283fb17fc4108ff7060a0bbc82941a38c523fda0c0c5bb0b6d05e61a981810c3e05e20c0c17911761cca0bcc1790e6656b42e683e9033d05e62e183e7033e10ac2ae412185960ce41c0835d2541047680a91d1099a4722088c88f1db9043e26a908481f7115c8004097863a5c8a04ac60901ba05e4630406d812e01b407d8181012a004419b846d0fb653dc290811126122c8c08789431d6a068c10c411186fe16cc8c0409780da04841b6406d812a004416296930476047403684af03fa14f41ec93071716192c334933a80db047411d801101f601b40ac8181012e025420b81ad085a400411787210f160e9c1f587770222479208ec23b0022025407d806d2d26056415f8b23082e06b408e86fd2002192c1f586612dad0afe11d8011057e0e4c1a2930926b20f2629a8ae6857f08ec00880952d260b141678b910c965e2c15f8b74859f0e649ac423b812a004402c801b04764c4c5d7423b81f601b400d8059012a00442468425045e1c8463081ad054e12d4694878b074e0fac2378111adda50d2036c6cb012a0044162846d0222104c243806d01ba30c440c887710de2294426860918c234c468883931b9a08ec15f82cf183501b623681110d960f2424582c508da03ec04a801116d235a46e68d5f00da00821e4c46d0222121c04a848b0792192cb7b948d057e30821e4c48b08da0444243809500220b143258393092e0f22245c60908db02540088447a2a60746bce807d08724d62088c0210d960cdc008835501f608bc4ac8011012a5a4c30481ad058a206443b882b10e6207c0e88111088e373463f87191a45111e54a87191a6110e61cc807c885b05647fb84178bb64cda1cbc29125350c46131936882a7098c0de411d812a00441628be481f72e541d78011096a0b1408e80950022125c07d8c8b191e0afcbdd8c0481f704741628c29057e0254008849701f60e6c4f28152823b0c4408e80208623025400882c5072e0d141c989cd16da2dc498482bf06210e5e1a283a10c9a025400882c50f9a27945b483972a4a23dc48195dd16b10e5e0088669057e2bfa120c4130fe63e8208ec4390e16060404b812101f60474131919700620afc12c9591019e28d47a485ef10a1071613c8d628333270c1cb937e83034fdc216811d01da105c00882c5048206043998789033205640e2442d882e4fdc3ed80ed048216fc01880950022183442b942306fe1a940104417857e03b404a80110042190416287bb22a62c0410b978a8813167c06e43d7ad3a1a2a1b6d19700410c4e32590d48623004410b83130a762c0a180cd7f1231094e8568f3108c6421a036c01100da0d541178958834716a44d64111aaee2d7c5b586f11bc503a61399376812f08fc0748111247a068c04b806d16b9025e0748097022208fc09081a30602094c14c811d1f59094e07481110242068c18882531df10c46074841d0222068c07d831107ae4744129c70f04a50c460748111002201b401083691eb21522180d1970ca5068e0748111047e025c20e923d0346094e03680208347025409082c501f60cdc399811d03464024129837f1155) (q (ReplayFast.packedGroup 6 0x12660368a46892f01b4538449180da2b52246c06d14d9122e0368a74890f01b424e446f80da2b4a236c06d1521117e0368ace88a701b452c443580da2ad200fc06d003d10b65ca85b30f2910ae8158faf038647e2204c34514250f9e204805887a7192c02c43b58fc6046c396833e8103020476940b1816242421aec5c72862267c1da433b82fe14e2197c06d09350bd632482b8858b01b47e142b9805e004213ec8c704e1091e76a85f507a659840bf84630b5606bc02b90c504aa13da11ac0c50035008e3b980230e8e1b8400984012a6619e4a53422f89be3f7c48c41e793be1fec4fb41db8fba12147ef41758d5603ee35397c326563aac14c97c11c9d00f63538ef7052e3aac75640358d4e0dfc3378b9c805f3aac160802f06fe00f412386a7058a0ebc1d38d7d0fba00d46808559095e14843a1810d0d66572c7a14035875e0b146be803d048e0dfc01a8877114a122407d8aad14f229a45508aa30fa623bc9e48aa70862153423741018b6216ac83d402faed600ba01ad61b076e084c556402f8d563eec8c6817520ea16c401a86ab231a16c401e868104d6096473e8f3d005e04020bacfbb007a091c353976e806b00d414c86ab0d4e463401e868104d6096476c90c902031804ac7817f2ba503ee109822f183204143e9880f176e21d4b51403d80aa0b140808d7d007a3eec0ba930919da314c07d8bb31016052cae4403d858a01543558d7d294e3aacbb5803d02021a0419b835304d609647dd815908ae25741db8e751e063c0478c88771c22204407188e681f72aa4bf48cd881af056407d405585820b1402a8d7d01ae076cbba8fbb1d5608d40f38353043622fc37c811b0f0a034a11ac7590d561a9c340815908ae00e48008f191e363c343c5857d08be3c5a0edc681058a035c6be86ab0d4e279c755825906a63eec0ac845700723c0481690011e323c0c6fe82f50cae4d24783405584fa079c1a9811b01a6279cbba86ab1c2a1a9c24482c10fc21ed43de86f90dfa3aacbb591912142005400b92a903b615d451e92cf0f0a01541628aa50d4e283cbca933d0c3a10d41978f11181d076e35382c52e2a35f40f493b9181d05d629585210d0227fc35586a7058a078419287490dc205d4b188975134a0e9c237863d2c31040635382c1058a040460b8b7714f2084c3558c0b018e076c60694a718e2203c43a8399137e0edc39f8c11066e10c4625854d1c2a1b7ca1641db85822ddc24482cf1825040616282c114f2084c49b839b10ee204460580c913ca31c460984891819004608080210202076c1ae8c5500222cec19d821d193502060188e1480232ed40088aab0102341cab7936710ee14b466d408186ba2ed40088aab03b65cb40bc821b0fc60f644ff854d19b633f4063808119f212ec2518dc1095644443c58f7c83b70f645da823503b64c4c67f41db98aa2ed40088aab0436341408083d913fe052c1a382c31fee33e40ed9554846b341459d82350692315211ac021020308d41bf9513176a08d408080ed066e0f644ff8c55075e0e9c1538cfd0a9a312c0dc935f021a184c6c98938820308d41d78bb518aa08d4076833707b20e9c1538cfd0a9a312c9af81b902ee043449c8d930572341419b823506fe586c43b881110560f6462a814b0586040467c80730172232215cc06d155508d65da8c55073e0f6462a814b200205640088aab242e08d2143d3f90dce4b74143423598aa0f640a5900129d605640bf80ed119a3e1473e82631fe23a8479382af046a08cc79e860104da463214ac06d093d088e018827083270a5c14a8f948273088c2734109a6be333caca9412811f40040a5805880c305941c98978806710ac047842d02725dac010803302360b14039808904ca0b0415c80611ffa51043d986ed101e4d2446b82f71c022a52030c2c5003e1a9c03081931c4a322464e81090b1a0f9c0af442baed610aa216c6ab00be52e4160842d04e60ae4010811b058a01cc7fe94410f66038c3768809101e213446b9479055510b6a5c8452862f3c6414c90348573096c01992ff02724d24229413984ca1a9cbb59008814f04343734033858a1c0c04782c504ca096c35591e70d4e1a046dd82b90042091c58295a30272428401993772bae1654a65924f212208dc14c8837239e47f405391b682730b14160808f027200845828dbb04ca096c8f386a72b322014a87937685730b1435391c304ca04e46dd802126ee06f481c82ff05d20c5c82e4139858a09948f386a728664022058d5c303865aa2047c6ab00bf514c02f842d02360b146cb94a71166415c245873312ea4fa4236405f80be10b408d82c5003e22cc4ba87332586415c047804127d202248218567006e0dfcb548f42811f22cc82b811b058a1f846cb94a7085a3b24240976b25860ae43998975003e0b04132808f0112364c09c801f2086159caed405f885a046c1628d97294e007c459905700be02c424684870f32120414180f50a211236bb586a7217a246202fd2c30fc20ae43998975085a046cbb582c51b2e529c353805f091a22b209cc491088a004cb0c8138892322cc39986b912ea12e209cc1390d111236459905702360b146cb94a7085a122e7648481090f153c282846da5861f8415c8733058a007c2a78f390026155a02fc01f00824fa4236805f123218fcba4971288db) (ReplayFast.packedGroup 6 0xb5c09e80ed0e660064021812504e23e5c12483671b82008458281370c750d9e076813d0e66225209bc81b1271010e076923d008604dc07b85cb0d4e1aa42b084b6826f03b416b813d0e660d9c7d08973026d0d9e076978306e904f609e8da90ef61e1c2e386a702461aa42b0857703da12da09ecda90f12171c35386a9003f3704afe401982465014076801902f6099400f851506ce4f641d886bf0d92174409e43b18fbe03b400c8265003e145435380a10aee07b4285401f8032172c50580190b961a9c2ce86588033007c00c82df0d4e158209bc0ed004100661e5825d0032007c35380ed0d5204dc39992c30d7e13247704137826603b409b812302f60ec40cf800f2e2e1fbc5829795026603b409b83b1033e1d9a1e5c133026e03b416b83b1079616fc13843cb826e04cc16b83b10d4e03b41e582710d5226ac3bb43cb8d4e0cba1d8c0ed0246217c70f401f803e0b5e0bd8122803f0f2ca02812301da1f7c00f82d70aed007e091801f01da568c1b393d904360b5c1d8401f824603b41b393d90d4e171c35f94312e361f7c1978577003e183c0f687050e3a3b0c13843cb8d4e1cb21d8c0ed097a0ec43b343a9a43206721b3c0ed043a1a9c0768d810bc61c342f3833303d60f2c1b393ea827b056429f802082471a9c32f81230d4e03b414a8e8500323a0409e87830d4e0a546c7871f0d2a158424382c7099603dca2583fd25590c561e28a9504fb4f847b642758822006c06284f682471a9c14a86a70b8e1aa401880ed0cbe3674bee8561242a37043c488892c6e048cadf8f812956275c0ea41e78a9252d41818fc4824316ec22f849d031611bc1d084fb0c9a04843e6853309b21352090c45f093a04840c5802103ce545c29685bb08de0e8430384d483cf11bc27d864d0b760e8435385590da2466c1d48dc104c60d540f383630fd904860c586a7075e048401883151d560b0482086d704fa52842588d748243062c22f82c12d261664373818b08de16ec258834f0b6a137413a812089631f840c5850d0e421fe41d782630d4e0b04258450d83160ebc2dd846f07421a9c3f8914688bf14340c5c4970b7617cc22f87c3031517ce2dd8497054e13520c5c5bb0726125c10483b710ee20ac2f98521031601b427d45f38e921f7435394f70f2a0e9c08682c10d6514361d7850d0b7611bc1d085f30ab21f8445f84dd0f9a0ee4439886306a6278418a81790a5a57bc05745f38a1a16ec23783a10da21f1c8a483b910e624441a6898709b9143635383af180e00c418a85f31aea3aac13ed04104fa1b5a18ac6a704ca143213fc31504fd04266c981088fe3193427d47ed893a156412c8dcd1bfe14b22f9c5bb0be600823e1c14b09a917ce19c88bf09b912b68c58ff682830504013422d9cea3c0c3008f18836b3c4c0da8253095a118c179822c836b3d8478b82f31e61023e3ef879711c21e543a3808f07c223640da85cf1e4106d63cb88e10fbe1e543a3808f08a200349e8801d283a4f5493a88d9173a05dc3cb93b11d26006c624900127aa1e5c4d88a410e821f0c01882550cf235fc2f9408f8f2e5dd40bb93d1036a006c624808f003631243f5c3891971124ebd48493085d1ece10984968f3f26c42f9435da29a47f200fc01f06b901b6036892687ef007c1fb42e5803e0b92055c06d01551d56036875482a3007c0a8475180da1d42101c06d0405186e036861a86cf01b41b3418780da061a351c06d0d451c7600f871c8f3b007c446478d80da1e3230ac06d0c29104603684108bf3007c2fc4047803e011a2a5c01f0a951e4e03695d48f0b007c51043c580da0f120fdc06d03f503be03680ee89f301b427c44cb80da132a3bbc06d296d18be036862e8a1b01b428640a980da02a2344c06d0d110ade03682b68a1701b4285477580da3c9225dc06d097517ce00f85f28ebf01b471643c3803e0f0a034c06d00d11d760368ff48eaf01b4a97474d80da46ea3a1c01f142d1d0600f916c8e7f007ca5240d180da0342396c06d0f251cae0368ffe8e4b01b4734471f803e3b5a25bc06d096d1c6603694f08e0701b483e46ed803e41fa105c06d04151bae0368a768dcb007c77f406780da019a09ec06d02791b1603690e08d5f01b495f46a580da3b4234cc06d1af91a3e03690b68d1b01b4b4b468b80da3932343c01f104519d603697d48cdf007c98045a3803e168a32bc06d2c41195600f92828c8301b4894463f80da42521e7c06d079d03d600f80f48027007c0094635803e26a2305c01f0c15100600f84008c53007c4d24621803e268a30cc06d2e85184e0368a5e8c2301b4b1f460f803e267a306c06d153517fe00f87ea8bdf007c4c945df803e2642163c06d058d087e036821e8b8b01b452b45c380da29722e0c06d151916f60368a8e8b7701b454945b780da292a013c01f004d16d60368a9e8b6301b452745a7803e169a2d4c06d14c516860368a808b3f01b453d459980da29fa2bec06d158515c60368ac08ad701b452a455d80da29822acc06d15a114ee0368aae8a7301b4550453380da2aa2296c06d159514ae0368acc8a2301b455d450f80da29ba283c06d152d14160368a9c8a0701b455844fb80da2ada27bc06d1571139e0368a8a89bb01b454c44d580da2b1225cc06d149112ce0368a88893f01b4532449d80da296a24dc06d15ad))))) (q (q (q (ReplayFast.packedGroup 6 0x1c2c0838adb0b6e2c5457a8b0d040e038c0e58b130faa41cc4d99527040b536445185ab29e9072e2db854d01ba2c4418e93332795041e36f86e102c610f40eb860f0f1614840e5849f17222dd45c4820d040a2e3c2a6801b171a577c2198b83020e5bcc03c8273170a12f481b4205a69e127a0e5c1590dbe1b840b1843d0c1e021c0a381cb090e139c2a684b322163f3c23641cb840a021c0a386df0dc2058c0eb860f0a4209442a6821101c60b2c6358c590352031c41481ca85971b8436f81630c1e075c04381470a9a084421e82cb01c608143de87710f16148436582df18be0b941e2810485cb06a41028147101a202445e88b5113e23041f984d72a4615140b084a107da13cc62e42df90d60c74404880b109a209c95581cb04e606940d3837b18890b2e6378c6310d6320a128c205010e051c36f86e102c610f42908251190e4c5446988d7104e203c7c54251810e051c29081b1230d08465ff8bfb10d62fe209dc13b05be558c3c98de4836303143ea821082c71b843b887db0f8a18a437d922714761e1c3c580870dbe058c87990370c7a5ddcb8181b102f2067c8f6826503a70a5c99e41b18ee21f6c3e286fb0f1643cc370862914761b7c81b863d2eee5c0c0b192270f0e021c0d8839900fd06c66e09795247a1b5a0c3c14709a9047e1f1923d023e088a0b1c1590ee2489c3ed8a3b092a1e2c044837921e502260f481f103e606745ee881a810f09441c981b10f16061c04387db02c61f14513922714761b7c37c86fb00424c8c0bc808925be49540e687d108c202644999182839b104c0e64089a646067c6e780890fa2073605d952c8363061c37080870fb6058c3e2813d0df61be451392271476094436f879506fe04340e693230362067c6e7826501121f4405d83e90d0506c6991814325be49540d88339195a32ac3b48b98839b021c0b19227004106c628d82e50082206a0c3c08702c61f6c9138a3b030e5cb49918020830f021c0b1813d0fb6489c51d82510f160e4c0d8932300b237040c393fb1eca514c063833b15cd06c63ed808704a2058c3c5839300b21534290813d244e28ec0bc8dc11ef610c41f081b127f60ce4649850719562e6464a937d26e9058e0e6852103a65cb43ab86e10dbe183c00c80870fb61e54086837f03ae10f41ec85fd0f7a09443eb83bd10de2134165850f0a221714707929b047a09cc2bb81e903d65cec19a850502c6141a165c1cd0a421b8436f8019010e1f6c3ca837f087a0f640eb85fd01c60b2c371805885971b8436f860f0032021c3ed81cd0a421e541bf843d07b22f2c35796f508ca01620e9c6e10dbe006404387db039a14843ca843d13a2186a0e6c6df0dc210f41ec82cb05de073430d927f0e55073e0638058839b0bbc16586df0dc2075c21e83d90bfa183c3eb820926ba21dc437882b109a0d7c288929b04e6073c05e81d302b218fc80081cd261e04340d2973b0a09074e00c972d02f21e2c2a6805923ca3dea0e7c20904a2074c0e793bd0b8a0694282972d0f164b421afc2ef05961b7c370843d07b24d7436c887686a31f5c11542ef85961b7c370843d07b2183c2878bcb0d5e084c3eb83bd2dea21dc452934b08ba0162165c39304a32e2c1cc825109a631da128cb8b04a231d42a6972d059601641ec935d10ee2044b968b0f0b82031c7f9875f00f2120c62642cb961e05642e08b8b010e1b7c370976b087a489c02c811b2fb109462e08b8b09ea09442448059256a0bec6344251971606a427a85c107b21f5c95a8832810f1d2c3a4808717161704621825118ee0d441ec87d705de21dc41592b5070a069ca40805884a3021c5c5874b18860e143a48c750b8214a497840878e960e04165817b04a22194437874b0ee6021c800815928ba4c5c9a683b7067232b2043c2cb02f60944432886f010e0bc69ab83d8810f5dac3b9825110ca21bc16582f102861dc4043934d17ae3aac32142f1a69a105a165c25110ca21bc3a587712e5a0d443ab83d907024d5a128c6e10bde1d1c3a4874b0ee61dc439c87db09b20bc4b9681590702400420a82cb06be0b2426e857703d6094439f44ddac4a2c821a8c6e10fb60d4220acb2d028a2e821a8d76b0ede1edc3da848f091201641f1822e85e3353c6658ba317ae50844008cad05924c5c0ac841516b1021e3b8972d02f61d243a58739066e0d4404383d90c361f54b53887710de20fc43282f1171654c463a42f182f60bc41c0c381072a2e82178c7d50ada1f5417882cb195614a45cc42f1974254c466442cb85e250845ea40878e960d44a5883370ee25cb43a487730d965dac26c8cad18ee353c6658ba317ae0b2c04389b889b31d2c879935289ab2b6c9888b0689a71c6c5c542ef97160bbc62141ed83da1852265c01921050c76103831c899316e47e941518dc2054225ec34f1b7d03e605980f8896f1a9c2c0420382fe080a258c019126902de31880b6892b04cc7d2445f8a96474a208c6ab09f10b362d682cc85b70b6c8d543cb89a60dca1d9c6551af10ec6356849486cf192c7d74217adfe5ee20bdc209042e1eca092c613030d0306193922c814303b405040198246006409e86a702f60974163826f076603b451191590bf218cc3b681ed08065c5405094c8808700841b480c08033006435382c680333a1416b86a700325edc197401984b6) (q (ReplayFast.packedGroup 6 0x21c39886f70dfa1ccc35591590826008c137808f833e100c92a808d1c360a54197848118960f8409b408780261f6c39886fd0e661aac02581590826037413794bd02222b9c9918fa907b1012e209801300f2012c6e080870e6609bc0bf8159297a30f408881ce810f008c03c804b066e05fc1bf8159010e0d6c8ef408784d63a62028c25526ed012e011804b00f2083c1bf801b1b820324081880f10ea0bc420983d51d0e4ffc7c7404b80961aacbb5807900261ccc13580511d0e017e064868e80a3104c00986ab0e6609ac353951d25f2417c4c487db189612242ba92c7071d012e4e8802280730d442dd403782061a34347403580261f6c3c7860b0649008e009802301da212c496951c8047004c00c8260802700c40258039006e021c36f86e10fb60144b9680130f6a1dcc3a5876f0e924b0c0118035083a017a01acebb0f460e0a011c77307c616ccb3080d6802704f401b87db0f2a00d40118039002648d4006808f1ac60b1c3908f96811f00dc3ed808f0f2901fe3ab935710ee01fc2a189c480ff01fc4cc8ae502922e22047c03700a21f6c2bb81e900b7043449c4013806e014402d8035009600e43ed8dc1010e131c009808f0c6e1342047c7c5244e1beca85822280b700dc6e0804b006a008c01c80870dc20cbc1f18621244e0b1426840518046121c3108123009600d40118039006e1b7c37087db00a21e5491387c50c52016c162909b1b460a5202dd2270ec6067c08f805b043e1f143149227024603dc1f292351e0a080490d909b088a159c145405180461f6c3da874b2586014402d827f0e05017e12c879e80b7003491a4051809600e471892c30dc217bc3a587730c42012c01a8039006e021c3ed834f04b2370c33c805b24d23f34261900b0c3a3aeca9d912b0c7e176c22b8079030e0532025c15900961ed4893404b806a00e40ac8353044600dcb96812324aa1f6c3ca810d262e46447cb8136806b1b849178039006e021c0078051009a012401a878906221bec3908e03033e427c45680dc806b01240268051006e04f445681d480471b7c370843d06c200e43ed8023247a48d400580352dca168c91384f0806b1b8401183e30dbe10f41b0841d0d4e00dc3ed87950f3e096496140238dbe1b8421e83612ed61a9c01c80370fb61c2c025805f0f2a4f543a0874b0e9217542b3802303b624641c1918d1daa37ac8bc4023809600dc35387db00be1e543a4856727aa5dac01a80370d4e1f6c02f87950e96012c36f86e1087a0d84bb580392cc23e841c180230601017e36f86e1087a0d8401c96e507d6168c91386fb015e08649858fa1005d012e36f86e1087a0d84bb586a7007200dc3ed848f0912012cb7283eb244e1bec1da805480974f449ea808f045e0e0cb304035806a3a4ca9f4039807209ac0254039806209ac01c405b8ee6006401b8087080249a475d81d323d900e600c86df0dc2166c31492c3007200fc94e80d9289100e6a63826504b6016c02f84230132056401c8413006e006436f86e10b364f5408686fd010e1c2c010807f0f02150c0da8fb304a60bf4642405f8dc21b7c2cd86fd2c6e4b0c01b8087020e0a54b9681591c3e055c58d80b100fd016e01b80190dbe1b842cd93d5021a0dfc37e9637010e5dac08d82c1298e0e9c3599703138e017c04c85670f021a347d540378dbe1b843ed878b0f0e1dc402d80372ed610f41b08a3b0f8a489c05d82650d4102ee19d8ed50df2463438582c11d56040411184f1043237c400a925503fa03440cf8adb0b6e24bc0628f78806f1b7c370803703ae0b1a025c03124e500de3b8922700961dc451387db14761b843c38037244e1f1437c86fb0c5202ec09d928f049624cc157909a82771e1c01b8771244e289c3ed87c50df602ec02d878b044648f49b1842f0276368c243854d0d2d04ee7bd9135096902ee37087710fb61f1431486fb147600dc02d878b28a61e1c04c80bb28a612d42438dc11ef615342ba8855089902ee241854f096a37042228f7a806f016c3b887870f161b7c37087db2eea0cbc31087c5244e289c37d862900ca035c05d8107006e3b2414a848108920fda05dd227144e5dd43e286fb00ca035c3148e310806495496f8dc101760a5479c848104360f849698f2080cb0734a9680652cc1041e3ed85e92abe415c0a8405b80b61b7c3708163087a183cafd832e80b7080c37086df02c6183c2a6910b020e021c0e5814902b210f40eb87870f161f6c385820504da0d3c8159029203216ac1e38625065e104c2ba813b0d4654147f5901f04ae089c35a805b1fb5081636f86e102c610f4101860f0f7a1b3c19742038416072c08386df0dc2058c21e81d70c1e1984290839f040608145bf945b17d20d143eb943d2da60a4c60c420b8396041c2908395092e08161a284ae8397041c36f86e102c610f40eb860f0cc214840e58499097215ac2e183890b62081424e820b262a5364468884d072d08162b5863f02b21e2c2a680dd1ede3f3c22941cb820e058c0e5854d01ba0e5436f86e103ae183c3c58521010e2b645728aeb2bbe4f2c2198adf11425bcc27688c304e640dc96881a509fe128c9378ae883971b7c3708163087a075c30786610a421c2c0e58aed15de2b6457282150faa26cca93905b01c608120e5c39f020f1b7c3708163087a075c30786610a42) (ReplayFast.packedGroup 6 0x2dc06b805d1e663e4c86f8dd9231a0b9c17f8f49062e0dac0688f6281af1a7435686ab0d4e470485790df1bb2463417382ff1e920c5c1b5913901a304cc1d883271e9901761608dc101620114355805d0532422202ec09b0d4e1aac850802f091e08f4340829907b621f4440829300ee49ec8268d932132189402e8e090c9e1cec2f087cd06d60ec437787ab0b3e1f2c60d40b7a0d645c414c8f70815710bc7d082b8814b3ac4b1e82bc80bb11747eb400184b2065c008826d00ba006c18d833705ae104c0bf80a51c463bc405580b7238243443008193018a523400040b7818a4a52055c2d71ded029605282631d6502960528263207d029602b8263214206bc845405d80ba004204fd1c708b6475202ec31b032e0b5c49a8427083a01747748e8708ba3bda02ec35d063624d4994817f00ba3e647d7923d272e027c1218fb080bb0d7449a9329162e16b4015805d239e48f4853809f125e1b4c33a405da47a0a649cb401180ba0044052831b289a035a052c05d031e029405b80110156513407a80ed0436036406888ac81b35cb412081190e450346120870d010502de02e818f0436036406892eb1dc6194404185950b1a02dc244870281a30ebc06840f584361eb431c808325cd036602e944d00220c6c06bc0ed12690346a26805d00220c6c0c7821b1f7603b47bd8e930ca213a2041d521198a5e04100401181ae020c45b80830022035c02e80ab289a1b9c1368e488107004406b80830036017419b80ab02864bac197944d0a4201ec23c8441034a03442598c631bbe2a52068c33704120e54b9a401180ba035c041818f02863124008801b066e086c06c80d10a424bac973872502021eb407a81b9069a077207ac20108ea147206cc01b22e621cc42e8c4919ba069c0d48cb919ae3b8c66f830d05920ebcbbc40d786a60172068c01b002214e48a180af8fae1b52041c05d0f36513424487e5031e02ac017807b0106253474d925509dd020e055805d289a00bc03d848924aa102a03dc26d1f41017602e807b0fca02acaaa817909121aac19f81070d11017603d808300ba0082041c0ab2aaa01eca2680af121203d203dc0ab2aaa050c10d81a1103614540b6808300360364068823f292601ec3f1972d092a148406b8111192e337c29c8207284e32e40188a232c3d0446297911f00625e6c17582671849035ea498c492e96035a03dd493003235ccab1807b18c63124b11881680f727242fa81110022325c66f8cdd2a0e0e8c19e8e4300f50446a49852f04ce1daa068c0ab0806086c96980d08203337c29c8cdd13b2335a068c0d90106006c05585151036086c0d0832f2aaa513402c81010fc61254068873525863e8407f801119be14e462487c9040e0e2c65c837d1d2e09c2080c6e7116e392464b8cdd18920cf48b540d98106086c05581a102da100c09780190a2a206caaa8ee325d6513490792d31d06040408380d900b212ac3d38698820f004c39941018202004cb82410180b200640af4083843602ac201832f2aaa020c3f180d102023b8c009873322b212041f089ab0eee1cca080c21b0156555404187e301a205e4201812f0032483c0808fa10d4a390c7d7410181061f8c080859d0b1e00c43c24101843602ac041972d0aaa55543f180d1065e4b7c79c86348107513410d80ab080604bc28a955501061f7c771920f1472003408084b081b34accb9180d882034a3492b84508107086c05581a100321454aaa80830202375c6e089348203006429788170f5e191c45440838156006428a8e132dfa37041d793fa80c7327470980631f42492404193211901018e6b9869b00c503d63558fa081b3257c7d088870d4102ae06c8a3709b6065c10d801901565cb4975872508ea03d4a2686e71232320402c40ab81b228dc0cb811b09b6513419780ab08ea12c2055c0d9146e099410d8197023606341d4832f08f203dc5018135289a006426d80590156057c2aa801d00261e2c1438f2081b3065c04440ab823628dc055832f0f5a03d42b9851a8157046c51b80d9043628a4132826f1dc60cbc05580f50a3e1ed496194050dce174c12d86e481b311ec19740d7875e3d3a068c62d0bca17b439a40bba4364dda058c045015d021e006845e80ab039432d404780e6067a00bc0230096005c1d380130fb60154017804680ab1214023c73301da098c163870304f6011a00bc0130e6609ac0258017294e0154197401780460e9c009951d0e6603b497c895b20be26243ed842f1cc61b0400b92db010e0b042478dcb0a9d021e37c84870aea07ec90d843a8097104c00987db00964ffca5e923f1c2e262482f800b001e4aa42af9060809702c4068804b017603746e0808704d603248f840b181761d5c043804b0826004c0ac80b10ba24ffca5e923f01ba3704a8e800b001e386c471932b1fc63bf2058c41302b203b40098c4b066e1f6c0588373219a37042ba84bb01ba1bec00189348163008c1bf8ae701620372068c4130d560a5205dc353010d02c63b285430a622d5a047c0130785021e043808f00261f6c39886f70dfa1ccc00c8a230f1e45644f0841302b21d5c29086ab0096008c1bf80dd297a02c457393230ec902c600987db219a5b0412f92c7036656d414a408f80e6004c3ed87310dee1bf439986ab00324564209808f0045021e00980190fb6))) (q (ReplayFast.packedGroup 6 0x3d46e09377007a0254758950301a61cdc3a58a3f0df61c1c0378354812b01b407a848f005e37040ba403d80da3704247802f01ea012c75586ab0d4e00f40698eb1012a0114a95409580da123c02580f5007a034c75886ab005e3704995803d004219043538eab1b824ddc139804b0582017434080cb019a12342d4848b01ce4a6cb79864d00d6213c22d90a70bae240c1668728807b190419b803d0772586c1e787cd06a6126a01ec06d01ea21dc45283af007901b6036804b0ae20b042cc86ab012a383c11e929b04e63aac353976b1e42048403383370066034a04ac497073205ec426886f26ce0ef41db846f0fa60cdc0838558807b00f40258eab00ba1a9c3408ed5012a03049cc857d013e140a060c03d05821a9c2d0859f013f19348c740959eae41d201ec06d00960b04755805d0d4e0e6c237857d0b42123c073802f012a01ac20c803c812b0a4414490a680db012c1608eab12ca234446e884d10f24d341bf83990d4e12342d4976b0a3101ae33593992de20aaa02fcdc126ed012e035848900be02545f680c1012a017c0368485005e1224160976b00962dfc5f580e30fa6027c9d240c1812a017c2448496813f0dfc7558592812b3aac9a9837f00eb37042c9405f80da0b3c6e0806d00be033403a84850066370401786ab23e101d6242848900d611bc1608eab0d4e4ddc8048f2f2a860d8c7af818b05ce16ea02fcdc100d612241608eab0d4e017c03a939b012a30ba03ac48900be3704242802f05823aac353804b00ea1f4c6168399012b03a43fb4075891206b4244805f041201b416083bd270e21dc15a891a80db01ac242802f09120b0402e801b00da05ec03a84fb183634cc40780c50732012c43a93871a621c441db406d8e36006a035c06d0f9a12241608095008a0cdc0bd801b077e4e4c035409580da02543ac8485005e1aac24483af1b82006c9c9839d0d1e3e0a04ac485006501b66e0864d0d4e01b42388faf20620302036c05d090a00bc04a84190c9a00cc1608eab0d561a9c8f091d71b26032404f852100d90306064806c812b193424280330d4e3bda036c489012a193424280330d4e03046e0806d1d19030635386ab00ba3aac242802f006619348538489012a106cbe191f9236e1fccbba944d1b822c5c815830b0b750256af388dd10f24a92033cdc1091e12141bf86a7075e0e9c3a582c1012a12dc009810d0d663aac08d80c105160dfc242848f075e0b041d3874b012a12dc009810d0d66046c06080f91b821a9c92e806708522462060c0db023e030429e8525127e2baa060d153031601b4060411f81ba5e741e7957300d5019e03383ae81f3006c49e84fb0d1e34c4a4780c1a8b615ea04ac11b091e087c29082c106fe025406080f882370ebc04c806702333704353850880cf1aac0898067085d03e6bce8118812b123c10f809501831a741d783a70e6e1d2c24784850d5a0b04355810704d6030403395b106fa238c3c981f68183123c24286ab0d0202ac2a781b908750256247821f075e1e2c34e83a70e6e1d2c6e084850d5a0b0475586ab0236025418a811f09624b3c1be80c10d86034c07c83290401047e0ac84eb05ee0d9406040958d5a123c75583af0f160e9c6e0841306fe1a74355868104b209ac1aa8159241a45fc04a411b9b82121492e83af0962019e3ee82c106d60ec434e81f5090a497424786ab0d4e019c51d86fb00264be4890821f1df6575c2c688612305046600d83cf127a01ae43b881100e9019e21482c106d60ec40fa8eab090a4974247837f0d4e4d24033817f00d643f419b825902321ae49ed4119891e017435586a70d024be483285211b8248342098119003631f402c814b084a1a3c11641199b82483420980959fc61a3432e406ba22e4ca48c192f880cf1f74160836b07621a740fa8eab1b82123c242837f0d4e087c03380d3066e0d5408c830f0c221e4c0aa806b012a06f2035cdc1091e104c02e86ab0d4e1a04901868d1e6a563c7a0406780ce01ac28b919082334fcc1aa41139d561074211848524ba370424784130d561a9c34082c106d607d403483b107ea258c0698201043e0d4c1a686030a3e460c2b38919209d044669984fb02b627aa080c3af172a3b5207ac26b023500ce135803281b3004c82f40d1881205cc50940b780462e5203ac4fb18361a3caac405d80ba098c35586a71b82393a037c011043602e4b50405d8d0202dc03780d300ba1aac068914d00ea36ac055407580ea1aacaa88fac80eb1aac35391fd016e01bc06986ab00ba45346d58681015601d405b83e280eb02dc03780d30d5601748a68dab08ca1a0415c80bd0b1a163c03a80d90eb647da06cc6ab0d4e4cbc6fc407580ba1aac8a680b700ea48fc355805d229a02dc03780d31b561a040554075816e01bc0698dab0d020ae435580ab00ea418206bc23b0c2502de02e86ab1b821214068914d24ba02da068c6ab0d4e47f205bc6ab0d4e3aac7a440b1a61a045c1ae405d80ba01be3558dc10d4e0994727405d9d56017420980b1008a1aac353806f09123ac405b406f80ba104ca538eab00ba01bc35580450d4e02de75c81131b8254a2037c6ab05823aac02e84130162086403785f1081e3afc383976b076219c405b8737074e0e0c8c640b78d4e09142f0405d9d56370405880450d561a9c16086ad0d3a) (q (ReplayFast.packedGroup 6 0x562017c17d02ca312c3ef878f0e8e1d2c3a280c3025217c412682dd04aa0bdc12d802e818748fc006800f01860b8c0dd893882cb5dd4009817702ca3fdc365837f25d61d5c26081cb076e1f5c4398875122223ec0c2951b0bf61ea438a418597b62a520b2c17d0026384c64e87df25ce535cb3b83cd03cd04a63ef86ed04aa174a04ec09d08ba11948ee925d0526440a04ecfad1f563a1c7d38f151f3216ac22c966b02523e7c71092750896027400e88e30642188c7af8cb11e8105163ab801b01ba5e741db8d9910e60514692402f9b820f1473f802e81571e3c9348e5c8147028c1538873013e2a54ba88c5c8147028cb5380aa828b059440f89112a6a051404f8c4905aa2a520a3c4351a4234ac1618c5e812f07e404b40af81ba016400d80af06860dfc51281850fae02aa057c05901ba006c0a38383144a02ac27b8ccd015d079e6e095c4821f5224b47405d885209940fd82d70042080c0f3805d021e118c6e088ce821f09940878058840709940fd8b5d0b2107ee01082d7082607ec32984290a92080c38791b907f20a646ec8373219a1b6c22a907123c5080e2a4820283f700842a482d7082610a40fd8203ad7e0fe48da41fbace21524642969f0d9a15fc12d88391fb21a4487240e78366561c0a640cb8196031407341f5895a40a20f0d7e11ef601620eed7b700cd07660ea80c515e6192407941d58aba192408f416785ea011a085d1070b7502fe1e981cc808f0ae429d81d51a06076459f8bb90fae011c339972c808f011c684834718ad011e29d82b9106221dc40880bf03aa340c0ec8b3f1772004466f80471fe502fe0ed8c1703c2342429d82b9066e20c4438884910e6218c3eb81d91772281c50281dd193e1bcc12c826b18ae5bf40808167018a5bd467397b704e60a741199383017e042a0f0c53b066e075468181d9167e2ee4103972d0a425bf43b28cde83bb07641a68b3e83b30754681817f03b20cdc62b93510692087468441db854a04820ecc1d9177102fe05f80df1831076629d82b9106221dc4158873103e315cb7e80c52af1075615c87d50a7615a45dc81e10455074e00d805902963122017c02f0eb9018e0178062839f00bc7f441cd805e0f620e5c02f0d61071e01786a2838300bc3ce41b9805e236a0dac02f0f4106ce01787ba835b00bc3d741a7805e1a4a0d2c02f2751065e01781fa832700bc7f8418f805e18ba0c6c02f1851062e017874c830f00bc858417d805e1cb20bdc02f0e3105d6017957c82e700bc3814163805e35ca0adc02f08fd055e01786c482ab00bc3574151805e07620a6c02f1fdd05260178ba4827b00bc0e3413b805e19fa090c02f058d047e01785c2823700bc5c84119805e2cc2089c02f1a8d04460178b52821300bc5b74105805e2da207dc02f190d03e60178b6081eb00bc59240f3805e2bba073c02f0921036e0178d6081a700bc5b240cd805e35a2065c02f17dd0306017832e816700bc14a40ab805e34d204fc02f18c502560178b70811700bc69b4087805e35aa037c02f00d601bc043854d1af60f8415e82c6810f00bc04a8087090e11d42388295006201bc03584df0f16004c1639711057a4b7404f827101320244045821f1be5027e18f86ff0d8d0256035801306d9021e035877d148254842c680130dd1020e5ba969117e901be017877d0106121c14a801300d646943b885eb27f201bc12d8da28107004c9fc806b09be17fc3be87710a9a15d422581c1010611c419592fd1d2a11f2035c02f08e601ac8f2406f8b9a48d42ff808680db301c0ac406b8a9a121a034d2d70935019e017848680bf177c196405d8a921f9c859404b948208a4011973c808b4acc9fc866c807b005400e80b302fa080201bd10f209100ce78a8db5205500be3558033006e123c07a802f1b8203ea01bc119008a5e2402e842900e609cc01e804b05823aac353900923b20dfc02f9353006d0116bb5804480bf2024407884d11ae25944f5404584e600cc01e821300960b0475586ab0d4e1a04055900906fe4d4ca2d8067076e0ef419b87d301a6011411e80c900bd019ea2d887710de20444268105019227aa02fc273042604149e98809101e213446b82a900be1f642b685350bf9017e49d8107185d017602594a680673aac353805f0096017416086ad0066160cb1992428067012c16080690066017475880d3005e019c755869d0d5a1aac353806b20120dac0fa8fbd076228fc92184e30df6002c00a82830b1a01b46ba923b23e2492c92290cd053228048db406d8882283a035cd93126a01ac921840d0782162c93e405d8066019c01e804b05823aac02e8413091e5dac20e809b0232364c03680d3012a044c0374095866e09cc08884af0a4204243dc406f8d4e1a040648f2d1ef63c7c1c98dfc80db0fd40798371076100ce211803280cf5dac75586a700ce4ddc20e804b05821ab4a81874b248601ae00580152ad1019e033976b007a1aac035802f046a47c2035c2c10096019c03683f501a60cdc755976b01360fb401e86a70826123c037827300d612bc290811327a901aea2d8c1b00d63442037ceab00ba1a9c3408a351c7e033a036d76b05823aac34e86a70fea1cdc14040678d56012c01e80c900da3aac34082b90d4e019c3aa406daed6104c4fe91f0807b012c1608eab0d3a1ab4353806d091e) (ReplayFast.packedGroup 6 0xce0838035100d005e01a802f003215342908337002e00cc1f38055006a00cc25a801b8732006a019c033002e120c01a802f0a9a15d46e084b100d600ec967844d007a1c1c1aa4033805e01946e0837f00b2107400b8483006a15342ba852106aa506c019806b00764b3c01e844c8067006403781a5006501be0378757066e1d944cc81ee80df006431f803280cb48f403a4059a47a005c01a8075005e0f9c19b80190a9a148402ac78b015d005e19b803500265b7c0118a1b0dfa0dfc00b83e70036186406e8ca30c09005e01780231b82005c91e854d0fbe004c1bf8575090600d41d596df0dfa006402a8033034a01fc31f40558032015200bc02f0a9a1f7c06c801314364b1c6e08575090600d41d58019219a016478880170c7d00d6037809900de3a8c01780c100de09bc1329453006a0194929878b0a9a15d43ef92c7219a016403d819d020e05bc07f9445022e0bdc54a8b8b0b82031c13e407b805e00d43c5806f28a615343ef8065258e43341378575224206446e080590182514c92984b1198a16542ce834d0e1101be017854d006a01949298575033601bc06080ff07c205cc0cf406f806a00bc0cf8dc100de48342ba819b28f615349b88ba90fbe01940fb92530f160dfc29084130906258c03d8179047e020c00c9753030204740cf833702fe3f8c54a82370f1a1f4c1dd883b10ee200c4368d870316022423685bd09ce127c219892881131e341dd8877138a24c45c44083805e15d401a80650906067c03793710fbe07dc19b878b039a3f8c5c585c109fa31a203dc02f0aea066c01a806524a6120c4b19013033d0196032826500df098c0cf406583260acc6e0804a80ab19d40ad80bf13f1012e00c9376806b05fc01780190aea008c01a804b28a648f40cf937128f6066c95d80650826120c20e805527f2530491a8097001a4b741428f2080ab00bc2ba854d175208fc91e945300321f7c3c883d1036e1ce402a9753023a37040c0808880ab073402a805880cb1f7c06097750cfa01943c8404b806a008c017854d0aea1f7c02580c10cfa03dc4fd806f033e51ec0cd816f051a008c13687df005e15d4866807b04c606da03dc059039a006454a8c4d0bf609041ae406f806a00bc2ba854d0fbe012c06089fb01ee19f4011801904ca09bc03781b7219a2a540e68059189a17ec058406f818219f403784df01fe5bea025c0230096026403d404b805e00640428083090615343ef884b0f220d0c3a2804b219a0f2c18384e51bce02e2025c7910e720f440e6805900961614526862700a90216017806f00d6212c01d40838906008c01780190a9a15d43ef8dc104ca51ec03d884b0f220f441e580590076012e0258f1080f700bc95d857528f62854042849280973dec0e6879111ca1ce40414035805e00642a685750fbe00d491e8dc10096212c3c883d10e7201ec241803b038e078486681cd00b223947888083861201565c585c118ea0154634407b805e00643ef804b0f221d141a180351b8248f42a6857504ca067c9b8947b03362ea42e4816f00b201ec1348241126901ee0e685fd0cd2008c6788ce9189a32ec6758c990f9e1bc45ce8ec0809700bc01a8dc1247a008c00c854d0fbe01bc3b893f9142a012c2e78661224604ec2d3868709061afc132819f257601ec96e808300b22e747bd40838032020c04789350035023e0a590011e221faa041c2b9152a2e146278c510b4a310201ac0230fbe00d4041977527f228542e684830381020e0178575006a514c0cd816f28f615349b88ba92576008c00c87df0f220f441a181b70e72027403284130906107408e8019047e5d4c0c0918928a6067c19b817f0a42022405e838302921f5c3758c1901c6020a044d753241a08dc41d88031b0e18ac77c84cd1d310196017857501820f8c91f858b001a49246e24035810a00bc00c87df0156024c03780351b8212c201ac08f0fbe00bc00c80ab0126030c04c8771004615d401a819d01123b24345816f2e46019496e8382806b008c017854d066e00d2061cea3011d02ae0118019142a212c05590d32832101406040ab805e00643ef8023142a1e4439c83430a9a15d41e5869f013b07342fe866905b6189c54a8c35186e2e2c2e08c7318ea1f3c10380e302d206a41fd408f804600bc2a6857526e251ec0cd92bb11ea2ea40b0808f0b2e285489e90cd0c4e01645c585c118ea17f406382070352101a047c02f0aea066c0b6947b2576067c00c87df0126124c0378097081e4b747d08b9d2002074c6e08f7a805f006401787970fbe1e543a293d5004628543a085cd085a011497584b4808b3704749402f803200bc12c80450026030a022c02f011e37043ef92e7090659bc0bb837f06aa15dc0f481eb008a4be43c7951f18960cd43a58745027e1d0c262805922f6514c20e809d08560552022d66f0ee604346ff83350e7e1ef42e680ab089649742278045125600740e740ab8ea6246402c83e72015028e3de82b32c15023e01792eb06aa37041bf87df29ee1b2c08697751bfe15dc0f588ad066a1bbc0a2403580b2006c34582090146051a017d2eb005e00d4047815900421f7c0948165015629420b2c021005e43a2094c021005e0434bd88b04806b08fca298f50805f00bc01a87df25ce05f41ba40c38fbe43bc3c7402f8186097401740c38022)))) (q (q (ReplayFast.packedGroup 6 0xfc012929d0b0a58cc0778dd10f7a1edc9b78994807b00f413280192f12412201ec2650b2500ee0598039000237040b380192dfa1a647c24039816600de00083ae806b0bfc8004033af6e0302017c121054a1764a804025804a00646e08050804b0abc09040238c1a2c7c0a887c1021d006e0fe8002802301147d9870f071900267e08002800b03740028009020a073429a80f3000a002449e810480130014004810900020254326800f042647cc1cd8871120656a40e64009800a000404a864d001e0324090821323e60e6c9d6887310ee21c40698863102221244818c7105420444139867d01ee5edc0bd944b047a020407a80f902d21bd418c82c9286a04641c38541039900163258dc1001e03243eb800500025014541970b10e2212410982a3054208c407440058fae003c0028aed0456150c5ac40058c96003c064800f000a14f49ca927f073e0022002c5690166019c1e4800f004a2b644ab841308d608543ea856f062648a4bd9943911aa234c3d486650cc6078c06f80e1000a22f444e846908ce16bc218802f0f320fb41fe84e115d1003e00780010aba126406e854703aa0e9408f875707dd003e0918499023e18fc0ac80dd1b825622001c003000250140018001172a0ebc0c683c51b823e12001c00f0006027c167811a801f0044007801b0046000c0e88608803b48f401b4011806600740bf800f0036008c54a80110c9619140018123078a37043aa8587042e48f407081af1f1d00ce008864b09650076008864b0966000c007801b00462a542fd80110c96048c38995190d962354425891102422524ab58c328037588c008c01b0a6e004200dc00f0022148409187970d964f540018023152a006c090893f0c1216dcab5917c8037008c54a82151c02536446a88dd0f52244443c871700462a5409083412aae01f4ab58b808023004400d90168023000c0088009127a127a004c7d5042a15bcbd99335019248a446a88d111a623749eb87a90f4a199c3328663287221944608849113a077c0f180df01c200142338469078e106c2d78033005e140422188591136226400e882f05a206ac00486b6805f0f1c017844310b201dc44c887d105e12a41ee40338442089414f402f837e21f41ee84a7094a4b8a004c5af08360f1c017883d003a5ac414f822506b200240198443112e01dc479887d0992399c09640338a0206fc48284c8805f226c48584430992140200ec847107a09dcb58829e8023000c3ac839b13ca149a007c37f26a6000e2dd821301f61f5c008837f077a21dc415800f066e000c5898b8f02160fc439e807303be07240a1819e80230044645800f066e000c589812101f6048c0118ffd2ad64f542908039171d00462dd821301f61d641cd8649150a0fba007c02101f616ec12c800f0242084c41896d310e2199c4248c6d2f6e09cc20f8b8e801f03ec3258c60800705fc0018b230041000e0018020801752ac11140038016000c07d87d70b7605fc8a9800f0e7a2e3a007c07302fa187c138812101f616ec09180e501fa31b4bdb865706ce3182005c0fb0fae16ec629807907e22e3a001c0fb0b7608340bf802122a6000c407887526ae0dfc01189371915000e2dd910702050006001802f00020b5c00880a0800300bc0018dc10a9a002c007878b006a000400e826f1f5e19d4b5d8e832aaa056200ec1070ca609d47d74001801e00d4017800b000637042a6815900224a24241844d00023eba007c7550fbe00bc2a68003003a003c011800b1b8248f4a55826304ce07841a1865321b9002e005802f017e000c6e0854d0aea1f7c3bc878b006600d40af8e8325ca159401d817112964dda01dc159000500d60178003265a1634121857525ea07cc98e89388067056413182652ea9002e01780030a9a1f7c005801da5ca521c3a28790802f162402b933080173704007800b2012003c0018dc1247a52ac0f083430705003e01780031b8215342ba83e11af60214790812f00224b12005c0031b82003c1a18935247a013c790800b02b9003e99494ab1e5a0a5c7bd400b801e0074a4f9238800700bc01980170006004c3c5803b2001000e02a8033002e3fdc01e802f001608fc01a80190fbe433439880031b823c44bce4055802e00f4019802f001608fc01a80190a9a15d43ef87b50f7a0f7c86692c724e2362c7698d7b0b0a3c44403403d802e00cc01a8ff714a24c8c0098840806700d400b8033007a1d9c01094710dfa4c8a01ec031001500ce005823f006600c48664033801608fc01a81a507ce0064019864b1fc900ce00994a8802f09b4005c035005e15343ef8017007a0f9c22b803328a60f8c70b923f2eea163c005800f097e418422b81a500320fb42af81850bf645548fa4033806a005c01e845707ce00cc6e084b1005e09ac120403d803200cc6e081528067005c01a810700663fdcbce8035002e00cc7fb802f020e148401e8a95024a01f40d987d7072a5b14b85403d806a005c0198ff7020e07d4bba897314a2580c0d94033820e0f9c0d2818508ae17ec0108a5101ae0f548da93a71f59005e01a802f0a9a14842418017020e00cc092803b096a40040c28021007a01f417d80d0807700d401d403d868e0d2c588403b88720082019c02f002e041c24180350a9a1e2c02e8033024a0dfc6e080c9187a09f45b389bf16a9) (q (ReplayFast.packedGroup 6 0x9946e08005987a001200bc013006202cc2098025024600e43bf810d0ee6370401d812104d60a941d3803d02fe0d34021842f098e026c00b8047a436071413c82b10d7245743018709088201c40298140808704343bf85cd007e5cec0e2827b0bfd00fe0f481f325ea4aea01ec3a704d604843b9810d0efe004c0188025043e0d544648d2d01460fac5208323007a4f6c217403d82424bbc0cb921b040100ee01c837f002600c405980c5004a09c403980210132040c4078875269a454a01ccdc102464022019c13d1f5d00be87f8002805b0024090402baa221aea014c5490345004600c918d1daa00447c24023a31a0ab401c401fa87e4b7200dc2630242370400d8f64802f3d244288017019d006e1338dc104ca0a948c68ed51efe006c91e80108037099476a8dc104ce46347bf802b04c6002420982a50b5648f400d88fd005e005c4ce800b1d9d006e01290c4801f099c6e08265054a0064012923d02020ebc5ca918d001e3e1479e82ad1eed003e0078267075e2e548c68265020248f40018009054a00443248345068e076489a8068802300640128522801f0ebc5ca82650202000c133918d1b82002420982a5004a0d141a380050af244d447480cb2462162479e400784ce3704132800908260a9400c80250f6e0acc00f8011000e0ebc00d858f0b9e08e414780030576003c95785dd1dc1001e003801b83ae004400f826704ca002420982a5004a000c9178101075e2e546488029231a4004007818305d21afc00b90ba800f004400f80070a421ec43de826304ce00942e7872f172a006a008c01f000e148433b867b0f7a098c1338019004a000433780110b9e0f441bf801ba612000c8a988b11965004633d826704c619dc3378001003e001c29082b303ae000c0088ffd22fa0e4c97840118f620064012960f07660e9c75e4007a47a0acc33e87b70f621ef413182671b8209940048019004a006c397951f003e0ebc147800706f607fc00890c1231a3b5421b931e800f0064147826304ce0994209802503e20ccc01192e9271232741bb81ff000e133c86040238eae1dd4011401f84c6008200dc2b30cee19ec1318dc104ca00242098019004a002c2e783b303ae1afc00d86df136224e4974837480371af413182650016099c00c83af257207fc7498f4700320094860918d1daa400421b85af10fe060c8638f3d0386053a007c115231a3b54800802d03060c0c00b90ca801300241318021001e0d1c00140098012003c385803f003200946e0801b26ee393c2fd801f00424d2407392ff0359007e00c937704d64d2400c92031c9e007c20d804500662554bba95a080670074001800f0e1600640128e6f2b5a06f426582f3024e40f4797909702722244903401f80060064727920308360114365944d1fc5007601d905c8037370400c93770012003c38581630e1a0074018826d0086000a004c00904d6099400d85928013007c004803f006600f4b3093630032011c9d1403d807e002400f947f006700f400c8058803f0064028826320120144131826b001200fc00c801f00ae02b4824401f80a209ac004803f0032007c9d18025221e00ca00fc05104c609ac004803f052e492c887801e80a3003c0048ee70032194c14d8dc104f9002600c8267201209b4133801f00624bb4004401d8566009400e4047852e492a01fc051007e011a028c0550572003c38580b500a1015601f816680a306640014049803200942ad920d002e3d140c44039803200947a2903a801f00e40074045803246dcbe390848077006489882991ebd005600c89e2801f0054131800f002a099c132803b247a00f600c91f12cc20a6c9d1400f802a099c090800f004a012493980ee802b00648048015024209ac00d4015802a02dc007401580320054007803b004a59847a7803104da17948ac80090242164c97697b7014900761b182e10509002e012800a801f00fc028803d0076003c1368263075e0064b308015803a4022007c03d001e00540d0821b01650056028800f007a00ec022819f02e205b40b781eb03e2005402a80630a5d015601286dc808b003c01e819f02e205b40b5816f03d607c4028803b002a513400c852f1e9e3e8464e954d2566058c6e082be802b257c94c85d1075e5982007c03b002a0154007804500f20e6c24d404587362dca007c019001e00ec00a818f00aa01148c740598ba2402202bc0192cc20f94804405580aa098c000800f003205d480440558042000422340518726000a00ac03f001e00f46238ed4801f030400a8121004a5edcb888363001e37fc4648374801f003c02a800500a214aa02ac00f00aa001402880da80ab084c007837f26ae21dc408810301920014692805180c2000a007c03b00b200ec1bf8015031e00f400c800f041e4d4c2ac8001008a391c1eb4015802a014402a818f04e60cdc1bf803b00ae016603c800480af003c10783b710ee21c441f884912ca1564000804504ea0a8202ac01504c600f400c8dc12405014609080250065011632481b900f2126a00ac0210242009400a95a313aa4d24ad54015802a08c41bf803b0c1a03543068151024200943eb82132e120ef458f88712f6e21249934015824200f401282710e1a0dd401295a313aa257c00a8761049d00f601c803c807f0004059401b84ca02a400d80090d7e) (ReplayFast.packedGroup 5 0x9a014c0ed0065009e0069329003b03b40018009046206f4179801c80470ebc0908043074d00366e0800301da09b4006825902420a94004801b04624a8c0228fb11c9e007447e968c801b000c004823105da00340ac8121009e002400d8195075e0e9c3a7803f2e750036001800904623f8a004cdc1001a1afc004881d00264f6a006c0090486003407682311cde0034076800304620c2c0de400d800600241218028801300240068031046209b4017400982420a940068231004e03b40118009082600ec42295cf00820d54393872101e24122020c01b046205fc2c280490bc100ee00180ed046200cc18d8f9c8047009c12c80ed02420034118830f069e0d3401186e70002087c82482b106dd008e00180ed00460c6c0194023803608c482280231daa40048c690030d0a0c2c86540278242003400d823104e209240018027108a43fa019c2312011009e0138002801b00cc919800d00760d8c8a8828480773704118804a804b00941384033806604341d740339b8200cc11880ed0a25006e135802d0132000c010803b003658bc0168021000600ec17c82d704621a8201dc02d01320134020803b0042096c0018b2724664d5402f404d8042000c2a4803b05fe0b9c0538fea807700b430f8035820e0eba019c0290005009e00d8ff7060a4502011c23101d5006e17c8034802b08c49128ffa800b019c0628dc1004e001c059802502460484152800507320eb4b888f851daa006c210841d00463dda002c0070aae0014131826d024219f407b82a5016603146e08033004e001c0918015028600ec9af81571232158c0c3822a8077098c136802502425edc2a88da300062e541d7812b05b10056059846b004e031401d935f28e611c46d19117004a39d400a8f03087e3c3a002c00705a6001c0598027018a3704002800b1d02069c115403b800e031409185630aa606c409e8fb480673704003803306620b3c0454033800e03140918032804f01cc0628207004e1f649d0402780e6001c0628103101e21d4aab8937010d005e00381a707e1001e05980c5040e005c01c837f000e01cc1358e810206203c43a934d0369001e00b80b3018a00ec13182671b823a0413e8003000e009c08980cd01ca17da013c007016600ec13380c5002e098c6e0923d085e0fb413e8e81040e4eec38d8d44800f02cc01d82670072031400b837f04c604846e08005247a10bc0128007074e3b1c648804d04fa3a04bdb83ff1b46505c013802100be04d47fe81ad27222f9c93f4005833e001201dc039002e03146e0812326ee000c9a48fb08073031409187550732006a00bc0b3002e098ca5590fd018a))) (q (ReplayFast.packedGroup 4 0x1cc01b801700f9005600490a68027004c1d78001001a041c00a8447000609540cf8c910b1e006c9a492ff000b45f40028b9a8037100c0cf8121026e0af415b808c802b00340104013804a0036016826b001a0c6c1318075001a0ebc00080130266238c121842f002a494c23b8066802b04349a480010ea2547c0ac813311c60d3489e87ef0b2e4b040cb4013801a05640098263001a02ec220958d03da0ac449c4013875e003402780010ea2057451c801305620482009c00d026224e2006cdc10012003413190a71e5e0a6c83a400d9b8200542178259001a0ebc000803d0ee61dfc263810d0026098c909801b0242011c1d3401ba576016a00ac0090006098c00a839320e9005600d801504b204841d783a700261dcc3bf810d06aa028c3df401b84c6000c7ce8dc1001b000c131800d26ed005600482631c624aec00a85cd004641d4015801f21e500560c9826304b2000c7ce800d075e00040ee400da6923f8a005d0750013000c00680270012006c005801c8013002411882f700620052013c231001a006c2fa8024803b00241b4400d9b8200a4006801b01da08c4901400d84da09640068027003a00cc01780ed046242844568e4f0036388c0768231008a53b41c890e305323d02017c413005d00ce3c5806c805f079405940279b82) (q (ReplayFast.packedGroup 3 0x4c004800f9b82000c91e80070726005c8c64009801a001c04c8024800f007c0048267005a187c01080190c2606cc00a86490fd20004003807c8013076c00180190012099491e800f005a004c6e080210c2606cc011864907420042007c009020e003c01040098006006400e802d0026008430981b30012008e3f48001007201f200ec00300321ccc0839273005a004c00e8021029a008c004c6490742002200ec17d2b0e0d5c11186bf003a02442ef4023868a0ce4594401f81da0036136800c801f003c090401d85c2048200dc27b02410026004907a802f3dfc8bb8247231d004e00680350026026400680210c26) (ReplayFast.packedGroup 2 0x3000a00041c983af000e099c0054007800a00041d78019000e003c001800500020e4c1d7800a800f000c002800107260ebc132800a800b048c0018007001a0024137825d033e100c05986170c3e0084002816f2cd21c0400d84108013048c003802d0132)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37802 : (runProg 6 (evenMask 217) (s37802,get4 s37802 0) p37802).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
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
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4049 := (m.poolC true [11, 13] [16] 0 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4396 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [35, 41] [16] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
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
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 43] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h32 h44 h78 h84 h86 h88 h90 h96 h102 h104 h106 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37802 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3352,(R (R Z7123 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R u79 Z757 79),Z4580,(R (R Z7848 u44 44) u108 108),(R u79 Z757 79)⟩,⟨Z1799,(R Z5427 u90 90),Z1799,Z1799⟩,⟨(R Z2670 u20 20),Z6442,(R Z2670 u20 20),(R Z2670 u20 20)⟩⟩,⟨⟨(R Z166 u20 20),Z3635,Z7249,(R Z166 u20 20)⟩,⟨(R Z1071 u86 86),Z4812,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2029,(R Z5577 u90 90),Z2029,Z2029⟩,⟨Z2859,Z6722,Z2859,Z2859⟩⟩,⟨⟨(R Z374 u24 24),Z3832,Z7459,(R Z374 u24 24)⟩,⟨Z1303,Z4964,Z1303,Z1303⟩,⟨Z2318,Z5784,Z2318,Z2318⟩,⟨(R u127 Z3057 127),Z6884,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z567,(R (R Z4155 u78 78) u102 102),(R (R Z7700 u44 44) u108 108),Z567⟩,⟨(R u32 Z1501 32),(R (R Z5102 u78 78) u90 90),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u49 Z2518 49),Z5990,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3217,Z6988,Z3217,Z3217⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3437,Z7159,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4636,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u104 Z1850 104),Z5484,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨Z2694,Z6540,Z2694,Z2694⟩⟩,⟨⟨(R u1 Z201 1),Z3682,Z7282,(R u1 Z201 1)⟩,⟨(R (R u22 Z1100 22) u24 24),(R Z4859 u102 102),(R (R u22 Z1100 22) u24 24),(R (R u22 Z1100 22) u24 24)⟩,⟨Z2083,(R (R Z5618 u102 102) u106 106),Z2083,Z2083⟩,⟨(R u88 Z2898 88),Z6749,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3876,Z7593,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1376,(R Z4984 u106 106),Z1376,Z1376⟩,⟨Z2348,(R Z5802 u102 102),Z2348,Z2348⟩,⟨Z3101,Z6902,Z3101,Z3101⟩⟩,⟨⟨(R Z616 u108 108),Z4330,Z7739,(R Z616 u108 108)⟩,⟨(R u22 Z1518 22),(R (R Z5131 u78 78) u106 106),(R u22 Z1518 22),(R u22 Z1518 22)⟩,⟨(R u113 Z2536 113),Z6063,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3235 63),Z7012,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3500,Z7190,(R u65 Z63 65)⟩,⟨Z937,Z4724,Z937,Z937⟩,⟨Z1896,(R Z5522 u90 90),Z1896,Z1896⟩,⟨Z2753,(R (R Z6611 u44 44) u108 108),Z2753,Z2753⟩⟩,⟨⟨Z251,Z3733,Z7341,Z251⟩,⟨(R u88 (R u84 Z1215 84) 88),Z4879,(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2135,(R Z5674 u102 102),Z2135,Z2135⟩,⟨(R u113 Z2952 113),Z6791,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z455,Z4004,(R (R Z7638 u44 44) u108 108),Z455⟩,⟨(R u32 Z1401 32),(R Z5021 u102 102),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2365,Z5827,Z2365,Z2365⟩,⟨(R u63 Z3137 63),(R (R Z6927 u44 44) u108 108),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z688,(R Z4384 u90 90),Z7766,Z688⟩,⟨Z1659,(R (R Z5160 u78 78) u102 102),Z1659,Z1659⟩,⟨(R u113 Z2569 113),Z6118,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3260 127),Z7041,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3574,Z7226,(R u65 Z116 65)⟩,⟨(R u84 Z1006 84),Z4750,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z1942,(R (R Z5555 u90 90) u102 102),Z1942,Z1942⟩,⟨Z2806,(R (R Z6679 u44 44) u108 108),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z305 15),Z3767,(R (R Z7389 u44 44) u108 108),(R u15 Z305 15)⟩,⟨(R Z1286 u90 90),(R Z4911 u78 78),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2215,(R Z5761 u106 106),Z2215,Z2215⟩,⟨Z3002,Z6846,Z3002,Z3002⟩⟩,⟨⟨Z512,(R Z4086 u102 102),Z7674,Z512⟩,⟨(R Z1471 u31 31),Z5044,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5860,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3195,Z6967,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z734 15),Z4476,(R (R Z7810 u44 44) u108 108),(R u15 Z734 15)⟩,⟨Z1754,(R Z5179 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2621 113),Z6306,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨(R u127 Z3295 127),Z7080,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3392,Z7131,(R u1 Z18 1)⟩,⟨(R u32 (R u15 Z761 15) 32),(R Z4592 u102 102),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨Z1812,Z5441,Z1812,Z1812⟩,⟨Z2678,Z6470,Z2678,Z2678⟩⟩,⟨⟨(R u84 Z175 84),Z3642,Z7254,(R u84 Z175 84)⟩,⟨(R u22 Z1081 22),(R (R Z4817 u90 90) u102 102),(R u22 Z1081 22),(R u22 Z1081 22)⟩,⟨(R u104 Z2064 104),(R Z5582 u90 90),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R Z2881 u24 24),Z6727,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3848,Z7484,(R (R Z379 u24 24) u40 40)⟩,⟨Z1307,(R Z4969 u90 90),Z1307,Z1307⟩,⟨Z2328,Z5788,Z2328,Z2328⟩,⟨Z3068,Z6889,Z3068,Z3068⟩⟩,⟨⟨(R Z590 u44 44),(R Z4168 u78 78),(R (R Z7718 u44 44) u108 108),(R Z590 u44 44)⟩,⟨Z1506,(R (R Z5107 u78 78) u90 90),Z1506,Z1506⟩,⟨(R u49 Z2524 49),Z6006,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3221,Z6992,Z3221,Z3221⟩⟩⟩,⟨⟨⟨Z35,Z3455,(R (R Z7164 u44 44) u108 108),Z35⟩,⟨(R u113 (R u65 Z847 65) 113),(R Z4660 u106 106),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u104 Z1857 104),(R Z5492 u106 106),(R u104 Z1857 104),(R u104 Z1857 104)⟩,⟨(R u49 Z2717 49),Z6558,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3697,(R (R Z7286 u44 44) u108 108),(R u65 Z221 65)⟩,⟨(R (R Z1150 u24 24) u31 31),Z4864,(R (R Z1150 u24 24) u31 31),(R (R Z1150 u24 24) u31 31)⟩,⟨Z2093,Z5630,Z2093,Z2093⟩,⟨(R u88 Z2903 88),Z6754,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u1 Z415 1),Z3880,(R (R Z7607 u44 44) u108 108),(R u1 Z415 1)⟩,⟨Z1383,Z4990,Z1383,Z1383⟩,⟨Z2352,(R Z5807 u102 102),Z2352,Z2352⟩,⟨Z3112,Z6907,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z622 15),Z4340,Z7747,(R u15 Z622 15)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u96 96),(R Z5137 u78 78),(R (R (R Z1548 u86 86) u90 90) u96 96),(R (R (R Z1548 u86 86) u90 90) u96 96)⟩,⟨Z2541,Z6078,Z2541,Z2541⟩,⟨(R u63 Z3241 63),Z7026,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3528,(R (R Z7197 u44 44) u108 108),(R u65 Z67 65)⟩,⟨(R u84 Z948 84),Z4736,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1913,(R (R Z5542 u90 90) u102 102),Z1913,Z1913⟩,⟨(R u22 Z2768 22),Z6622,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u22 Z263 22),Z3741,Z7351,(R u22 Z263 22)⟩,⟨Z1235,Z4889,Z1235,Z1235⟩,⟨Z2144,(R Z5688 u106 106),Z2144,Z2144⟩,⟨(R u113 Z2958 113),Z6818,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z475,(R Z4024 u106 106),Z7642,Z475⟩,⟨Z1410,(R Z5025 u102 102),Z1410,Z1410⟩,⟨Z2369,(R Z5838 u106 106),Z2369,Z2369⟩,⟨(R u127 Z3153 127),Z6935,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z692,(R (R Z4396 u90 90) u106 106),(R (R Z7782 u44 44) u108 108),Z692⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5164 u78 78) u102 102),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2573 113),Z6163,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3266 63),Z7047,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3593,(R (R Z7233 u44 44) u108 108),(R u65 Z127 65)⟩,⟨(R u84 Z1011 84),(R Z4758 u78 78),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R Z1950 u40 40),(R (R Z5559 u90 90) u106 106),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u63 Z2815 63),(R (R Z6686 u44 44) u108 108),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3793,Z7423,(R u79 Z328 79)⟩,⟨Z1291,(R Z4915 u78 78),Z1291,Z1291⟩,⟨Z2235,(R Z5768 u106 106),Z2235,Z2235⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6858 u44 44) u108 108),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z531 15),Z4106,(R (R Z7680 u44 44) u108 108),(R u15 Z531 15)⟩,⟨Z1481,Z5051,Z1481,Z1481⟩,⟨Z2454,Z5869,Z2454,Z2454⟩,⟨Z3201,Z6973,Z3201,Z3201⟩⟩,⟨⟨(R u79 Z742 79),Z4500,(R (R Z7833 u44 44) u108 108),(R u79 Z742 79)⟩,⟨(R Z1762 u106 106),(R Z5187 u78 78),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2632 113),Z6326,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3317,Z7098,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,Z7135,(R u65 Z22 65)⟩,⟨(R u15 Z765 15),(R Z4606 u102 102),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1817,Z5468,Z1817,Z1817⟩,⟨Z2684,Z6478,Z2684,Z2684⟩⟩,⟨⟨(R u84 Z183 84),Z3651,Z7262,(R u84 Z183 84)⟩,⟨(R u22 Z1085 22),(R Z4821 u90 90),(R u22 Z1085 22),(R u22 Z1085 22)⟩,⟨(R u104 Z2074 104),(R Z5586 u90 90),(R u104 Z2074 104),(R u104 Z2074 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6735,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3860,(R (R Z7573 u44 44) u108 108),(R u104 (R u88 Z389 88) 104)⟩,⟨Z1343,(R Z4974 u90 90),Z1343,Z1343⟩,⟨Z2338,(R Z5792 u102 102),Z2338,Z2338⟩,⟨Z3089,Z6893,Z3089,Z3089⟩⟩,⟨⟨Z599,(R Z4180 u78 78),(R (R Z7726 u44 44) u108 108),Z599⟩,⟨Z1510,(R (R Z5112 u78 78) u90 90),Z1510,Z1510⟩,⟨(R u113 Z2528 113),Z6019,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3225,Z6997,Z3225,Z3225⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3464,Z7168,(R u1 Z39 1)⟩,⟨Z864,(R Z4672 u106 106),Z864,Z864⟩,⟨Z1871,(R Z5511 u90 90),Z1871,Z1871⟩,⟨(R u113 Z2732 113),Z6564,(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3704,Z7291,(R u65 Z232 65)⟩,⟨(R u88 Z1158 88),(R Z4868 u102 102),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2104,(R Z5636 u106 106),Z2104,Z2104⟩,⟨(R u49 Z2920 49),Z6761,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3885,(R (R Z7625 u44 44) u108 108),(R u65 Z437 65)⟩,⟨Z1390,Z4999,Z1390,Z1390⟩,⟨Z2357,(R Z5812 u102 102),Z2357,Z2357⟩,⟨(R Z3120 u108 108),Z6913,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4352,Z7758,(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5152 u78 78),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2545 49),Z6087,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3250 127),(R (R Z7030 u44 44) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3540,Z7201,(R u65 Z71 65)⟩,⟨(R u84 Z952 84),Z4741,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1922 u102 102),(R Z5546 u90 90),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2781,(R (R Z6654 u44 44) u108 108),Z2781,Z2781⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3758,Z7360,(R (R Z294 u78 78) u86 86)⟩,⟨Z1254,Z4899,Z1254,Z1254⟩,⟨Z2154,(R Z5753 u102 102),Z2154,Z2154⟩,⟨Z2978,Z6830,Z2978,Z2978⟩⟩,⟨⟨Z483,Z4040,Z7648,Z483⟩,⟨Z1430,Z5032,Z1430,Z1430⟩,⟨(R (R Z2397 u78 78) u106 106),(R Z5844 u106 106),(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u127 Z3164 127),(R (R Z6941 u44 44) u108 108),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z696,(R Z4412 u90 90),(R (R Z7790 u44 44) u108 108),Z696⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5168 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2577 113),(R (R Z6214 u44 44) u108 108),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u63 Z3270 63),Z7051,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨Z139,Z3615,Z7238,Z139⟩,⟨(R u84 Z1020 84),(R Z4764 u78 78),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨(R u104 Z2004 104),(R Z5564 u90 90),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2840 127),Z6703,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3813,(R (R Z7439 u44 44) u108 108),(R u79 Z341 79)⟩,⟨Z1295,(R Z4919 u78 78),Z1295,Z1295⟩,⟨(R Z2240 u108 108),(R Z5772 u106 106),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3024 63),Z6873,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z545 79),Z4118,Z7685,(R u79 Z545 79)⟩,⟨Z1491,Z5055,Z1491,Z1491⟩,⟨(R (R Z2479 u40 40) u44 44),Z5915,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3209,Z6979,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z747 79),(R Z4556 u102 102),Z7837,(R u79 Z747 79)⟩,⟨Z1783,(R Z5192 u78 78),Z1783,Z1783⟩,⟨(R u113 Z2636 113),Z6338,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3322,Z7107,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,(R (R Z7147 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R u79 Z789 79),(R Z4616 u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z1828,(R (R Z5474 u102 102) u106 106),Z1828,Z1828⟩,⟨Z2690,(R (R Z6515 u44 44) u108 108),Z2690,Z2690⟩⟩,⟨⟨(R u84 Z187 84),Z3668,Z7269,(R u84 Z187 84)⟩,⟨(R u22 Z1095 22),Z4834,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u104 (R Z2078 u102 102) 104),(R Z5610 u106 106),(R u104 (R Z2078 u102 102) 104),(R u104 (R Z2078 u102 102) 104)⟩,⟨(R u104 Z2891 104),(R (R Z6743 u44 44) u108 108),(R u104 Z2891 104),(R u104 Z2891 104)⟩⟩,⟨⟨(R u88 Z393 88),Z3866,Z7584,(R u88 Z393 88)⟩,⟨(R Z1367 u31 31),(R Z4978 u90 90),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨Z2343,(R (R Z5798 u102 102) u106 106),Z2343,Z2343⟩,⟨(R Z3095 u44 44),Z6898,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨Z612,(R Z4314 u90 90),Z7730,Z612⟩,⟨(R u32 (R u22 Z1514 22) 32),(R (R Z5120 u78 78) u106 106),(R u32 (R u22 Z1514 22) 32),(R u32 (R u22 Z1514 22) 32)⟩,⟨(R u113 Z2532 113),Z6030,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3229,(R (R Z7004 u44 44) u108 108),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3493,Z7173,(R u1 Z43 1)⟩,⟨(R u84 Z906 84),Z4700,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1886,(R Z5517 u90 90),Z1886,Z1886⟩,⟨(R u113 Z2743 113),Z6590,(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3716,Z7305,(R u65 Z239 65)⟩,⟨Z1167,(R Z4874 u102 102),Z1167,Z1167⟩,⟨(R Z2130 u106 106),(R Z5663 u102 102),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2940 113),Z6783,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z3980 u78 78),Z7630,(R u65 Z447 65)⟩,⟨(R u32 Z1395 32),Z5017,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2361,(R Z5816 u102 102),Z2361,Z2361⟩,⟨Z3124,Z6917,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z660 79),Z4364,(R (R Z7762 u44 44) u108 108),(R u79 Z660 79)⟩,⟨(R u32 (R (R Z1628 u24 24) u31 31) 32),(R Z5156 u78 78),(R u32 (R (R Z1628 u24 24) u31 31) 32),(R u32 (R (R Z1628 u24 24) u31 31) 32)⟩,⟨(R u49 Z2549 49),Z6096,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3255 127),Z7034,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3555,Z7218,(R u1 Z92 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),Z4746,(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z1932,(R (R Z5551 u90 90) u102 102),Z1932,Z1932⟩,⟨(R (R Z2802 u86 86) u102 102),(R (R Z6674 u44 44) u108 108),(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R Z298 u78 78) u86 86) u102 102),Z3762,(R (R Z7372 u44 44) u108 108),(R (R (R Z298 u78 78) u86 86) u102 102)⟩,⟨Z1274,(R Z4906 u78 78),Z1274,Z1274⟩,⟨(R Z2162 u44 44),(R Z5757 u102 102),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨Z2989,Z6837,Z2989,Z2989⟩⟩,⟨⟨(R (R (R Z508 u78 78) u90 90) u106 106),(R Z4052 u78 78),Z7658,(R (R (R Z508 u78 78) u90 90) u106 106)⟩,⟨Z1452,(R Z5038 u106 106),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5850 u106 106),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3177,Z6945,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z728 15),(R Z4436 u102 102),(R (R Z7803 u44 44) u108 108),(R u15 Z728 15)⟩,⟨Z1734,(R (R Z5175 u78 78) u106 106),Z1734,Z1734⟩,⟨(R u49 Z2598 49),(R (R Z6274 u44 44) u108 108),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z7062,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩,⟨⟨⟨Z159,Z3619,Z7245,Z159⟩,⟨Z1063,Z4803,Z1063,Z1063⟩,⟨(R u104 Z2010 104),(R (R Z5569 u90 90) u106 106),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2849 127),Z6716,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z349,Z3828,Z7444,Z349⟩,⟨Z1299,Z4956,Z1299,Z1299⟩,⟨Z2303,Z5776,Z2303,Z2303⟩,⟨(R u127 Z3049 127),(R (R Z6877 u44 44) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4144 u78 78),Z7693,(R u79 Z556 79)⟩,⟨Z1496,(R (R Z5093 u78 78) u102 102),Z1496,Z1496⟩,⟨(R u49 Z2509 49),Z5962,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3213,Z6983,Z3213,Z3213⟩⟩,⟨⟨(R u79 Z751 79),Z4568,(R (R Z7844 u44 44) u108 108),(R u79 Z751 79)⟩,⟨Z1789,(R (R Z5422 u90 90) u102 102),Z1789,Z1789⟩,⟨Z2658,Z6406,Z2658,Z2658⟩,⟨Z3326,Z7114,Z3326,Z3326⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3357,Z7126,(R u1 Z4 1)⟩,⟨Z758,Z4584,Z7849,Z758⟩,⟨Z1800,(R Z5429 u90 90),Z1800,Z1800⟩,⟨(R Z2671 u20 20),Z6446,(R Z2671 u20 20),(R Z2671 u20 20)⟩⟩,⟨⟨(R Z167 u20 20),Z3637,Z7251,(R Z167 u20 20)⟩,⟨(R Z1072 u86 86),(R Z4813 u90 90),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u104 Z2061 104),(R Z5578 u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨Z2860,Z6723,Z2860,Z2860⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3837,(R (R Z7479 u44 44) u108 108),(R (R Z376 u24 24) u40 40)⟩,⟨Z1304,Z4965,Z1304,Z1304⟩,⟨Z2319,Z5785,Z2319,Z2319⟩,⟨(R u127 Z3061 127),Z6885,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z579,(R (R Z4156 u78 78) u102 102),Z7702,Z579⟩,⟨(R u32 (R u22 Z1502 22) 32),(R (R Z5103 u78 78) u90 90),(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,⟨(R u49 Z2520 49),Z5994,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3218,Z6989,Z3218,Z3218⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3439,Z7160,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4640,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u104 Z1851 104),(R Z5489 u106 106),(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨Z2700,Z6546,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z206 1),Z3684,(R (R Z7283 u44 44) u108 108),(R u1 Z206 1)⟩,⟨(R (R u22 Z1102 22) u24 24),Z4860,(R (R u22 Z1102 22) u24 24),(R (R u22 Z1102 22) u24 24)⟩,⟨Z2084,(R Z5619 u102 102),Z2084,Z2084⟩,⟨(R u104 Z2899 104),Z6751,(R u104 Z2899 104),(R u104 Z2899 104)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3877,Z7596,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1377,Z4987,Z1377,Z1377⟩,⟨Z2349,(R Z5803 u102 102),Z2349,Z2349⟩,⟨Z3106,Z6904,Z3106,Z3106⟩⟩,⟨⟨(R Z617 u108 108),Z4332,(R (R Z7743 u44 44) u108 108),(R Z617 u108 108)⟩,⟨Z1519,(R Z5134 u78 78),Z1519,Z1519⟩,⟨(R u113 Z2537 113),Z6064,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3237 63),Z7014,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3505,Z7191,(R u65 Z64 65)⟩,⟨(R Z938 u20 20),Z4726,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,(R (R Z5525 u90 90) u106 106),Z1897,Z1897⟩,⟨Z2756,(R (R Z6612 u44 44) u108 108),Z2756,Z2756⟩⟩,⟨⟨Z256,Z3735,Z7347,Z256⟩,⟨(R u88 Z1218 88),Z4882,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2141,(R Z5676 u102 102),Z2141,Z2141⟩,⟨(R u113 Z2953 113),(R (R Z6813 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z459,Z4012,Z7639,Z459⟩,⟨Z1404,(R (R Z5022 u102 102) u106 106),Z1404,Z1404⟩,⟨Z2366,Z5828,Z2366,Z2366⟩,⟨(R u63 Z3140 63),Z6929,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z689,(R (R Z4388 u90 90) u102 102),Z7767,Z689⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5161 u78 78) u102 102),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2570 113),Z6130,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u127 Z3261 127),Z7042,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3575,Z7227,(R u65 Z117 65)⟩,⟨(R u88 (R u84 Z1007 84) 88),(R Z4753 u78 78),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z1943,(R (R Z5556 u90 90) u102 102),Z1943,Z1943⟩,⟨(R u63 Z2808 63),(R (R Z6682 u44 44) u108 108),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z308 15),Z3771,(R (R Z7390 u44 44) u108 108),(R u15 Z308 15)⟩,⟨Z1287,(R (R Z4912 u78 78) u102 102),Z1287,Z1287⟩,⟨Z2229,Z5762,Z2229,Z2229⟩,⟨(R Z3012 u106 106),Z6847,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4088 u102 102),Z7677,(R u15 Z518 15)⟩,⟨Z1478,Z5047,Z1478,Z1478⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5863,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3197,Z6968,Z3197,Z3197⟩⟩,⟨⟨(R u15 Z735 15),(R Z4480 u102 102),(R (R Z7811 u44 44) u108 108),(R u15 Z735 15)⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5183 u78 78),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R u113 Z2622 113),Z6310,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨(R u127 Z3296 127),Z7095,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3393,(R (R Z7132 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z762 15),(R (R Z4596 u102 102) u106 106),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1813,(R Z5464 u102 102),Z1813,Z1813⟩,⟨Z2681,(R (R Z6474 u44 44) u108 108),Z2681,Z2681⟩⟩,⟨⟨(R u84 Z177 84),Z3644,Z7255,(R u84 Z177 84)⟩,⟨(R u22 Z1082 22),(R Z4818 u90 90),(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u104 Z2065 104),(R Z5583 u90 90),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6728,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z380,Z3849,Z7486,Z380⟩,⟨Z1308,(R (R Z4970 u90 90) u102 102),Z1308,Z1308⟩,⟨Z2329,(R (R Z5789 u102 102) u106 106),Z2329,Z2329⟩,⟨Z3071,Z6890,Z3071,Z3071⟩⟩,⟨⟨(R Z591 u44 44),(R Z4172 u78 78),(R (R Z7723 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1507,(R (R (R Z5108 u78 78) u90 90) u106 106),Z1507,Z1507⟩,⟨(R u113 Z2525 113),(R (R Z6010 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3222,Z6993,Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3456,(R (R Z7165 u44 44) u108 108),(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4662 u106 106),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1860,(R Z5493 u106 106),Z1860,Z1860⟩,⟨(R u49 Z2719 49),Z6559,(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3699,Z7287,(R u65 Z225 65)⟩,⟨(R (R Z1153 u24 24) u31 31),Z4865,(R (R Z1153 u24 24) u31 31),(R (R Z1153 u24 24) u31 31)⟩,⟨Z2096,(R Z5633 u106 106),Z2096,Z2096⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6755,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u1 Z426 1),Z3881,(R (R Z7618 u44 44) u108 108),(R u1 Z426 1)⟩,⟨Z1387,(R Z4993 u102 102),Z1387,Z1387⟩,⟨Z2353,(R Z5809 u102 102),Z2353,Z2353⟩,⟨Z3115,Z6908,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z630 15),(R Z4342 u106 106),(R (R Z7754 u44 44) u108 108),(R u15 Z630 15)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R Z5148 u78 78) u102 102),(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u49 Z2542 49),(R (R Z6082 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R (R Z7027 u44 44) u108 108),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3531,Z7198,(R u65 Z68 65)⟩,⟨(R u84 Z949 84),(R Z4737 u90 90),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z1918 u102 102),(R Z5543 u90 90),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u22 Z2769 22),Z6623,(R u22 Z2769 22),(R u22 Z2769 22)⟩⟩,⟨⟨(R u22 Z266 22),Z3745,Z7352,(R u22 Z266 22)⟩,⟨Z1236,Z4890,Z1236,Z1236⟩,⟨Z2145,(R Z5689 u106 106),Z2145,Z2145⟩,⟨Z2965,(R (R Z6824 u44 44) u108 108),Z2965,Z2965⟩⟩,⟨⟨Z478,Z4028,Z7644,Z478⟩,⟨(R u32 Z1413 32),(R Z5026 u102 102),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨Z2370,(R Z5839 u106 106),Z2370,Z2370⟩,⟨(R u127 Z3154 127),Z6936,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z693,(R Z4400 u90 90),(R (R Z7787 u44 44) u108 108),Z693⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5165 u78 78) u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2574 113),Z6182,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3267 63),(R (R Z7048 u44 44) u108 108),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3595,Z7235,(R u65 Z128 65)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4759 u78 78) u102 102),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z1977,(R Z5561 u90 90),Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R (R Z6687 u44 44) u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3794,(R (R Z7429 u44 44) u108 108),(R u79 Z331 79)⟩,⟨Z1292,(R Z4916 u78 78),Z1292,Z1292⟩,⟨(R Z2236 u108 108),(R Z5769 u106 106),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R (R Z3016 u90 90) u106 106),(R (R Z6869 u44 44) u108 108),(R (R Z3016 u90 90) u106 106),(R (R Z3016 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z539 79),Z4108,(R (R Z7681 u44 44) u108 108),(R u79 Z539 79)⟩,⟨Z1482,Z5052,Z1482,Z1482⟩,⟨(R (R Z2475 u40 40) u44 44),Z5870,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3202,Z6974,Z3202,Z3202⟩⟩,⟨⟨(R u79 Z743 79),Z4510,(R (R Z7834 u44 44) u108 108),(R u79 Z743 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5188 u78 78),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R u113 Z2633 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3318,(R (R Z7102 u44 44) u108 108),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3399,Z7136,(R u65 Z23 65)⟩,⟨(R u32 (R u15 Z766 15) 32),(R Z4608 u102 102),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨Z1818,Z5469,Z1818,Z1818⟩,⟨Z2687,Z6482,Z2687,Z2687⟩⟩,⟨⟨(R u84 Z184 84),Z3661,Z7263,(R u84 Z184 84)⟩,⟨(R u22 Z1086 22),(R Z4822 u90 90),(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u104 Z2075 104),(R Z5591 u106 106),(R u104 Z2075 104),(R u104 Z2075 104)⟩,⟨Z2886,Z6736,Z2886,Z2886⟩⟩,⟨⟨Z390,Z3861,Z7575,Z390⟩,⟨Z1355,(R Z4975 u90 90),Z1355,Z1355⟩,⟨Z2339,(R Z5795 u102 102),Z2339,Z2339⟩,⟨(R Z3092 u44 44),Z6895,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨Z602,(R Z4184 u78 78),Z7727,Z602⟩,⟨(R u32 (R u22 Z1511 22) 32),(R (R Z5113 u78 78) u90 90),(R u32 (R u22 Z1511 22) 32),(R u32 (R u22 Z1511 22) 32)⟩,⟨(R u113 Z2529 113),Z6022,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3226,Z6998,Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3465,Z7169,(R u1 Z40 1)⟩,⟨(R u22 Z881 22),Z4676,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨Z1873,(R (R Z5512 u90 90) u102 102),Z1873,Z1873⟩,⟨(R u113 Z2733 113),Z6566,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3706,Z7292,(R u65 Z233 65)⟩,⟨(R u88 Z1159 88),(R (R Z4869 u102 102) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2105,Z5648,Z2105,Z2105⟩,⟨(R u49 Z2921 49),Z6762,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3886,(R (R Z7626 u44 44) u108 108),(R u65 Z440 65)⟩,⟨Z1392,(R Z5012 u102 102),Z1392,Z1392⟩,⟨Z2358,(R Z5813 u102 102),Z2358,Z2358⟩,⟨(R Z3121 u108 108),Z6914,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z657 79),Z4354,(R (R Z7759 u44 44) u108 108),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5153 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2546 49),Z6090,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3252 127),Z7031,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z87,Z3542,Z7215,Z87⟩,⟨Z969,(R Z4742 u102 102),Z969,Z969⟩,⟨Z1929,(R Z5547 u90 90),Z1929,Z1929⟩,⟨Z2790,(R (R Z6655 u44 44) u108 108),Z2790,Z2790⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z3759,Z7361,(R (R Z295 u78 78) u102 102)⟩,⟨Z1259,Z4900,Z1259,Z1259⟩,⟨Z2155,(R (R Z5754 u102 102) u106 106),Z2155,Z2155⟩,⟨Z2981,Z6833,Z2981,Z2981⟩⟩,⟨⟨Z484,Z4044,Z7650,Z484⟩,⟨(R u84 Z1440 84),Z5033,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2398 u78 78) u102 102),(R Z5846 u106 106),(R (R Z2398 u78 78) u102 102),(R (R Z2398 u78 78) u102 102)⟩,⟨(R u127 Z3165 127),Z6942,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z697,(R Z4418 u90 90),Z7791,Z697⟩,⟨Z1712,(R Z5170 u78 78),Z1712,Z1712⟩,⟨Z2593,(R (R Z6215 u44 44) u108 108),Z2593,Z2593⟩,⟨(R u63 (R u32 Z3271 32) 63),Z7052,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨Z141,Z3616,Z7239,Z141⟩,⟨Z1023,(R Z4766 u78 78),Z1023,Z1023⟩,⟨(R u104 Z2006 104),(R (R Z5566 u90 90) u106 106),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2841 127),Z6710,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3823,Z7440,(R u79 Z343 79)⟩,⟨Z1296,(R Z4920 u78 78),Z1296,Z1296⟩,⟨Z2241,(R Z5773 u106 106),Z2241,Z2241⟩,⟨(R u63 Z3025 63),(R (R Z6874 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4132 u78 78),Z7688,(R u79 Z550 79)⟩,⟨Z1492,Z5056,Z1492,Z1492⟩,⟨(R u104 Z2494 104),(R (R Z5935 u44 44) u108 108),(R u104 Z2494 104),(R u104 Z2494 104)⟩,⟨Z3210,Z6980,Z3210,Z3210⟩⟩,⟨⟨(R u79 Z748 79),Z4560,Z7839,(R u79 Z748 79)⟩,⟨Z1786,(R Z5418 u90 90),Z1786,Z1786⟩,⟨Z2645,Z6342,Z2645,Z2645⟩,⟨Z3323,Z7108,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3418,Z7148,(R u65 Z27 65)⟩,⟨(R u79 Z791 79),(R Z4620 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1834,(R Z5477 u102 102),Z1834,Z1834⟩,⟨(R u84 Z2691 84),Z6522,(R u84 Z2691 84),(R u84 Z2691 84)⟩⟩,⟨⟨Z189,Z3670,Z7270,Z189⟩,⟨(R u22 Z1096 22),Z4836,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u104 (R Z2079 u102 102) 104),Z5614,(R u104 (R Z2079 u102 102) 104),(R u104 (R Z2079 u102 102) 104)⟩,⟨(R u88 Z2892 88),Z6744,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u104 Z394 104),Z3868,Z7586,(R u104 Z394 104)⟩,⟨Z1369,Z4981,Z1369,Z1369⟩,⟨Z2344,(R (R Z5799 u102 102) u106 106),Z2344,Z2344⟩,⟨(R Z3096 u44 44),Z6899,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R Z613 u108 108),(R Z4316 u90 90),Z7732,(R Z613 u108 108)⟩,⟨(R u32 (R u22 Z1515 22) 32),(R Z5125 u78 78),(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,⟨(R u113 Z2533 113),Z6034,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3232 63),Z7006,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3495,Z7177,(R u1 Z44 1)⟩,⟨(R (R Z915 u86 86) u90 90),Z4706,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z1892,(R Z5518 u90 90),Z1892,Z1892⟩,⟨(R u113 Z2744 113),Z6591,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z244,Z3718,Z7321,Z244⟩,⟨Z1171,(R Z4876 u106 106),Z1171,Z1171⟩,⟨(R Z2131 u106 106),(R Z5665 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2943 113),Z6784,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3990,Z7631,(R u65 Z449 65)⟩,⟨Z1397,Z5018,Z1397,Z1397⟩,⟨Z2362,(R Z5817 u106 106),Z2362,Z2362⟩,⟨(R u63 Z3127 63),Z6920,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z669 u78 78),(R Z4372 u90 90),Z7763,(R Z669 u78 78)⟩,⟨(R u32 (R Z1629 u31 31) 32),(R (R Z5157 u78 78) u102 102),(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u49 Z2550 49),Z6098,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3256 127),Z7036,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3560,Z7219,(R u1 Z100 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),Z4747,(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z1933,(R (R (R Z5552 u90 90) u102 102) u106 106),Z1933,Z1933⟩,⟨(R (R Z2803 u86 86) u102 102),(R (R Z6675 u44 44) u108 108),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R (R (R Z299 u78 78) u86 86) u102 102),Z3763,(R (R Z7383 u44 44) u108 108),(R (R (R Z299 u78 78) u86 86) u102 102)⟩,⟨(R Z1282 u90 90),(R (R Z4907 u78 78) u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2189,(R Z5758 u102 102),Z2189,Z2189⟩,⟨Z2990,Z6842,Z2990,Z2990⟩⟩,⟨⟨(R (R Z509 u90 90) u106 106),Z4064,(R (R Z7662 u44 44) u108 108),(R (R Z509 u90 90) u106 106)⟩,⟨Z1465,(R Z5039 u106 106),Z1465,Z1465⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5851 u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3182,Z6959,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z730 15),Z4452,Z7804,(R u15 Z730 15)⟩,⟨Z1735,(R (R Z5176 u78 78) u106 106),Z1735,Z1735⟩,⟨(R u49 Z2607 49),(R (R Z6275 u44 44) u108 108),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨(R u127 Z3291 127),(R (R Z7063 u44 44) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3620,Z7246,(R Z162 u20 20)⟩,⟨Z1064,(R Z4804 u102 102),Z1064,Z1064⟩,⟨(R u104 Z2013 104),(R (R Z5570 u90 90) u106 106),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2850 127),Z6719,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z353,Z3829,Z7450,Z353⟩,⟨Z1300,(R Z4957 u102 102),Z1300,Z1300⟩,⟨Z2304,Z5779,Z2304,Z2304⟩,⟨(R u127 Z3050 127),Z6878,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4152 u78 78),Z7694,(R u79 Z557 79)⟩,⟨Z1497,(R Z5094 u78 78),Z1497,Z1497⟩,⟨(R u49 Z2511 49),Z5970,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3214,Z6984,Z3214,Z3214⟩⟩,⟨⟨(R u79 Z752 79),Z4572,(R (R Z7845 u44 44) u108 108),(R u79 Z752 79)⟩,⟨Z1791,(R Z5423 u90 90),Z1791,Z1791⟩,⟨Z2664,Z6410,Z2664,Z2664⟩,⟨Z3327,Z7115,Z3327,Z3327⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3359,Z7127,(R u1 Z6 1)⟩,⟨(R u15 Z759 15),Z4585,Z7850,(R u15 Z759 15)⟩,⟨Z1808,(R Z5430 u90 90),Z1808,Z1808⟩,⟨(R Z2672 u20 20),Z6454,(R Z2672 u20 20),(R Z2672 u20 20)⟩⟩,⟨⟨Z172,Z3639,(R (R Z7252 u44 44) u108 108),Z172⟩,⟨(R Z1074 u86 86),(R Z4814 u90 90),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u104 Z2062 104),(R Z5579 u90 90),(R u104 Z2062 104),(R u104 Z2062 104)⟩,⟨Z2870,Z6725,Z2870,Z2870⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3842,(R (R Z7481 u44 44) u108 108),(R (R Z377 u24 24) u40 40)⟩,⟨Z1305,(R Z4966 u90 90),Z1305,Z1305⟩,⟨Z2326,Z5786,Z2326,Z2326⟩,⟨(R u127 Z3062 127),Z6886,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4160 u78 78),(R (R Z7707 u44 44) u108 108),(R Z588 u44 44)⟩,⟨(R u32 Z1503 32),(R (R Z5105 u78 78) u90 90),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u49 Z2521 49),Z5995,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨Z3219,Z6990,Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3451,Z7162,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4644,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1854,(R Z5490 u106 106),Z1854,Z1854⟩,⟨(R u49 Z2706 49),(R (R Z6550 u44 44) u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3686,(R (R Z7284 u44 44) u108 108),(R u1 Z207 1)⟩,⟨Z1129,(R Z4861 u106 106),Z1129,Z1129⟩,⟨Z2089,(R Z5621 u102 102),Z2089,Z2089⟩,⟨(R u88 Z2900 88),Z6752,(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨Z406,Z3878,(R (R Z7600 u44 44) u108 108),Z406⟩,⟨Z1381,Z4988,Z1381,Z1381⟩,⟨Z2350,(R Z5805 u102 102),Z2350,Z2350⟩,⟨Z3108,Z6905,Z3108,Z3108⟩⟩,⟨⟨Z618,(R Z4334 u102 102),Z7744,Z618⟩,⟨(R u22 Z1520 22),(R Z5135 u78 78),(R u22 Z1520 22),(R u22 Z1520 22)⟩,⟨(R u113 Z2538 113),Z6070,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3238 63),Z7015,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,Z7192,(R u65 Z65 65)⟩,⟨(R Z940 u20 20),Z4730,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1911,(R Z5527 u90 90),Z1911,Z1911⟩,⟨(R u22 Z2766 22),Z6615,(R u22 Z2766 22),(R u22 Z2766 22)⟩⟩,⟨⟨(R u22 Z261 22),Z3737,(R (R Z7348 u44 44) u108 108),(R u22 Z261 22)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R Z4885 u106 106),(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2142,(R Z5679 u102 102),Z2142,Z2142⟩,⟨(R u113 Z2955 113),Z6814,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z471,(R Z4016 u102 102),Z7640,Z471⟩,⟨(R u32 Z1406 32),(R Z5023 u102 102),(R u32 Z1406 32),(R u32 Z1406 32)⟩,⟨Z2367,Z5833,Z2367,Z2367⟩,⟨(R u127 Z3151 127),Z6930,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z690,(R Z4392 u90 90),Z7768,Z690⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5162 u78 78) u102 102),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2571 113),(R (R Z6150 u44 44) u108 108),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u127 Z3263 127),Z7043,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,Z7228,(R u65 Z118 65)⟩,⟨(R u88 (R u84 Z1008 84) 88),(R (R Z4754 u78 78) u90 90),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z1944,(R (R Z5557 u90 90) u102 102),Z1944,Z1944⟩,⟨(R u63 Z2811 63),(R (R Z6683 u44 44) u108 108),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z309 15),Z3773,(R (R Z7391 u44 44) u108 108),(R u15 Z309 15)⟩,⟨Z1289,(R Z4913 u78 78),Z1289,Z1289⟩,⟨Z2230,Z5766,Z2230,Z2230⟩,⟨(R Z3013 u90 90),(R (R Z6851 u44 44) u108 108),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨(R u15 Z519 15),Z4092,(R (R Z7678 u44 44) u108 108),(R u15 Z519 15)⟩,⟨Z1479,Z5048,Z1479,Z1479⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5864,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3199,Z6971,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z737 15),Z4484,Z7813,(R u15 Z737 15)⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5184 u78 78),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R u113 Z2623 113),Z6314,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨(R u127 Z3298 127),Z7096,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3394,Z7133,(R u65 Z20 65)⟩,⟨(R u15 Z763 15),(R Z4600 u102 102),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1814,Z5465,Z1814,Z1814⟩,⟨(R u84 Z2682 84),(R (R Z6475 u44 44) u108 108),(R u84 Z2682 84),(R u84 Z2682 84)⟩⟩,⟨⟨(R u84 Z179 84),Z3645,Z7256,(R u84 Z179 84)⟩,⟨(R u22 Z1083 22),(R (R Z4819 u90 90) u106 106),(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u104 Z2066 104),(R Z5584 u90 90),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6729,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u88 Z382 88),Z3854,Z7488,(R u88 Z382 88)⟩,⟨Z1311,(R Z4971 u90 90),Z1311,Z1311⟩,⟨Z2330,(R Z5790 u102 102),Z2330,Z2330⟩,⟨Z3073,Z6891,Z3073,Z3073⟩⟩,⟨⟨Z593,(R Z4173 u78 78),(R (R Z7724 u44 44) u108 108),Z593⟩,⟨(R u22 Z1508 22),(R (R Z5110 u78 78) u90 90),(R u22 Z1508 22),(R u22 Z1508 22)⟩,⟨(R u113 Z2526 113),(R (R Z6011 u44 44) u108 108),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3223,Z6995,Z3223,Z3223⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3458,(R (R Z7166 u44 44) u108 108),(R u1 Z37 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4664 u106 106),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u104 Z1863 104),Z5504,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u113 Z2727 113),Z6562,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3701,Z7288,(R u65 Z226 65)⟩,⟨(R (R Z1154 u24 24) u31 31),Z4866,(R (R Z1154 u24 24) u31 31),(R (R Z1154 u24 24) u31 31)⟩,⟨Z2099,(R Z5634 u106 106),Z2099,Z2099⟩,⟨(R u104 (R u88 Z2905 88) 104),(R (R Z6759 u44 44) u108 108),(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z429,Z3882,(R (R Z7623 u44 44) u108 108),Z429⟩,⟨Z1388,(R Z4995 u106 106),Z1388,Z1388⟩,⟨Z2355,(R Z5810 u102 102),Z2355,Z2355⟩,⟨(R Z3118 u108 108),Z6909,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z631 15),(R Z4344 u106 106),Z7755,(R u15 Z631 15)⟩,⟨(R (R (R Z1550 u78 78) u86 86) u96 96),(R Z5149 u78 78),(R (R (R Z1550 u78 78) u86 86) u96 96),(R (R (R Z1550 u78 78) u86 86) u96 96)⟩,⟨(R u49 Z2543 49),(R (R Z6083 u44 44) u108 108),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3248 127),(R (R Z7028 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3536,Z7199,(R u65 Z69 65)⟩,⟨(R u84 Z950 84),Z4738,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1919 u102 102),(R (R Z5544 u90 90) u106 106),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u22 Z2773 22),Z6624,(R u22 Z2773 22),(R u22 Z2773 22)⟩⟩,⟨⟨(R u22 Z267 22),Z3746,Z7356,(R u22 Z267 22)⟩,⟨Z1238,Z4892,Z1238,Z1238⟩,⟨Z2146,Z5700,Z2146,Z2146⟩,⟨Z2966,Z6827,Z2966,Z2966⟩⟩,⟨⟨Z480,Z4032,Z7646,Z480⟩,⟨(R u84 Z1428 84),(R Z5027 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2377,(R Z5840 u106 106),Z2377,Z2377⟩,⟨(R u127 Z3162 127),Z6937,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z694,(R Z4404 u90 90),(R (R Z7788 u44 44) u108 108),Z694⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5166 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2575 113),Z6186,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z7049,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3613,Z7236,(R u65 Z129 65)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R Z4760 u78 78),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R Z2001 u40 40),(R Z5562 u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2834 127),Z6695,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3799,Z7432,(R u79 Z335 79)⟩,⟨Z1293,(R Z4917 u78 78),Z1293,Z1293⟩,⟨(R Z2237 u108 108),(R Z5770 u106 106),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R (R Z3017 u90 90) u106 106),Z6870,(R (R Z3017 u90 90) u106 106),(R (R Z3017 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z543 79),Z4112,Z7683,(R u79 Z543 79)⟩,⟨Z1483,Z5053,Z1483,Z1483⟩,⟨(R Z2477 u44 44),Z5872,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3203,(R (R Z6977 u44 44) u108 108),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z744 79),(R Z4553 u102 102),(R (R Z7835 u44 44) u108 108),(R u79 Z744 79)⟩,⟨Z1765,(R Z5189 u78 78),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R (R Z6331 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3319,Z7104,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3410,(R (R Z7140 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R u15 Z767 15),(R Z4610 u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1821,Z5471,Z1821,Z1821⟩,⟨(R u84 Z2688 84),Z6498,(R u84 Z2688 84),(R u84 Z2688 84)⟩⟩,⟨⟨Z185,Z3665,Z7264,Z185⟩,⟨(R u22 Z1093 22),(R Z4824 u90 90),(R u22 Z1093 22),(R u22 Z1093 22)⟩,⟨(R u104 Z2076 104),Z5593,(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R u104 Z2888 104),Z6738,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u88 Z391 88),Z3863,Z7577,(R u88 Z391 88)⟩,⟨(R Z1364 u31 31),(R Z4976 u90 90),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2340,(R (R Z5796 u102 102) u106 106),Z2340,Z2340⟩,⟨Z3093,(R (R Z6896 u44 44) u108 108),Z3093,Z3093⟩⟩,⟨⟨Z603,(R Z4186 u78 78),Z7728,Z603⟩,⟨(R u32 Z1512 32),(R (R Z5114 u78 78) u90 90),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨(R u113 Z2530 113),Z6023,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3227,Z6999,Z3227,Z3227⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3488,Z7170,(R u1 Z41 1)⟩,⟨(R u22 Z882 22),Z4684,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨Z1874,(R (R Z5514 u90 90) u106 106),Z1874,Z1874⟩,⟨(R u113 Z2738 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3710,Z7296,(R u65 Z237 65)⟩,⟨(R u88 Z1161 88),(R Z4871 u102 102),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2107,Z5650,Z2107,Z2107⟩,⟨(R u49 Z2932 49),Z6763,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z441 65),Z3934,Z7627,(R u65 Z441 65)⟩,⟨Z1393,Z5013,Z1393,Z1393⟩,⟨Z2359,(R Z5814 u102 102),Z2359,Z2359⟩,⟨(R Z3122 u108 108),Z6915,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z658 79),Z4356,(R (R Z7760 u44 44) u108 108),(R u79 Z658 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5154 u78 78),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2547 49),Z6094,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3253 127),Z7032,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨Z88,Z3543,Z7216,Z88⟩,⟨(R u88 (R u84 Z997 84) 88),Z4743,(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨Z1930,(R Z5548 u90 90),Z1930,Z1930⟩,⟨(R Z2800 u102 102),Z6667,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z3760,(R (R Z7365 u44 44) u108 108),(R (R Z296 u86 86) u102 102)⟩,⟨Z1260,Z4901,Z1260,Z1260⟩,⟨Z2156,(R Z5755 u102 102),Z2156,Z2156⟩,⟨Z2984,(R (R Z6834 u44 44) u108 108),Z2984,Z2984⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4046,Z7651,(R (R Z506 u78 78) u90 90)⟩,⟨(R (R Z1443 u90 90) u96 96),Z5034,(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u106 106),(R Z5847 u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106),(R (R (R Z2399 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3166 127),Z6943,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4420 u90 90),Z7792,(R u15 Z726 15)⟩,⟨Z1723,(R (R Z5173 u78 78) u106 106),Z1723,Z1723⟩,⟨Z2594,Z6222,Z2594,Z2594⟩,⟨(R u63 Z3272 63),Z7057,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z150,Z3617,(R (R Z7243 u44 44) u108 108),Z150⟩,⟨(R u22 Z1025 22),(R Z4767 u78 78),(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨(R u104 Z2007 104),(R (R Z5567 u90 90) u106 106),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2846 127),Z6713,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3826,Z7442,(R u79 Z344 79)⟩,⟨Z1297,(R Z4952 u90 90),Z1297,Z1297⟩,⟨Z2295,Z5774,Z2295,Z2295⟩,⟨(R u63 Z3037 63),(R (R Z6875 u44 44) u108 108),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4136 u78 78) u90 90),Z7689,(R u79 Z551 79)⟩,⟨Z1494,(R (R Z5088 u78 78) u90 90),Z1494,Z1494⟩,⟨(R u104 Z2495 104),Z5954,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3211,Z6981,Z3211,Z3211⟩⟩,⟨⟨(R u79 Z749 79),(R Z4561 u106 106),Z7840,(R u79 Z749 79)⟩,⟨Z1787,(R Z5419 u90 90),Z1787,Z1787⟩,⟨Z2647,Z6346,Z2647,Z2647⟩,⟨Z3324,Z7112,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3420,Z7150,(R u65 Z28 65)⟩,⟨(R u79 Z793 79),(R Z4624 u106 106),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R u104 Z1845 104),(R Z5479 u102 102),(R u104 Z1845 104),(R u104 Z1845 104)⟩,⟨(R u84 Z2692 84),Z6534,(R u84 Z2692 84),(R u84 Z2692 84)⟩⟩,⟨⟨Z194,Z3672,(R (R Z7278 u44 44) u108 108),Z194⟩,⟨(R (R u22 Z1097 22) u24 24),(R Z4842 u106 106),(R (R u22 Z1097 22) u24 24),(R (R u22 Z1097 22) u24 24)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z5615,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6746,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u104 (R u88 Z395 88) 104),Z3874,Z7587,(R u104 (R u88 Z395 88) 104)⟩,⟨Z1370,(R Z4982 u102 102),Z1370,Z1370⟩,⟨Z2345,(R (R Z5800 u102 102) u106 106),Z2345,Z2345⟩,⟨(R Z3097 u44 44),Z6900,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R Z614 u108 108),Z4320,(R (R Z7736 u44 44) u108 108),(R Z614 u108 108)⟩,⟨(R u32 Z1516 32),(R Z5128 u78 78),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u113 Z2534 113),Z6054,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3233 63),Z7007,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3496,(R (R Z7183 u44 44) u108 108),(R u1 Z45 1)⟩,⟨Z917,Z4712,Z917,Z917⟩,⟨Z1893,(R Z5519 u90 90),Z1893,Z1893⟩,⟨(R u113 Z2745 113),Z6595,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z247,Z3719,Z7332,Z247⟩,⟨Z1181,Z4877,Z1181,Z1181⟩,⟨(R Z2133 u106 106),(R Z5672 u102 102),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u113 Z2946 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z450 65),Z3992,Z7633,(R u65 Z450 65)⟩,⟨Z1398,Z5019,Z1398,Z1398⟩,⟨Z2363,Z5823,Z2363,Z2363⟩,⟨(R u63 Z3128 63),Z6921,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z676,(R Z4374 u90 90),Z7764,Z676⟩,⟨(R u32 (R (R Z1630 u24 24) u31 31) 32),(R (R (R Z5158 u78 78) u102 102) u106 106),(R u32 (R (R Z1630 u24 24) u31 31) 32),(R u32 (R (R Z1630 u24 24) u31 31) 32)⟩,⟨(R u49 Z2551 49),Z6102,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3257 127),Z7038,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3566,(R (R Z7222 u44 44) u108 108),(R u1 Z104 1)⟩,⟨(R u88 (R u84 Z1003 84) 88),Z4748,(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z1934,(R (R Z5553 u90 90) u102 102),Z1934,Z1934⟩,⟨(R (R Z2804 u86 86) u102 102),(R (R Z6676 u44 44) u108 108),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨Z300,Z3764,Z7387,Z300⟩,⟨(R Z1283 u90 90),(R Z4908 u78 78),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R Z2212 u44 44),(R Z5759 u102 102),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z2991,(R (R Z6843 u44 44) u108 108),Z2991,Z2991⟩⟩,⟨⟨(R (R (R Z510 u78 78) u90 90) u106 106),Z4072,Z7665,(R (R (R Z510 u78 78) u90 90) u106 106)⟩,⟨(R Z1469 u31 31),(R Z5040 u106 106),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5853,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3188,Z6960,Z3188,Z3188⟩⟩,⟨⟨(R u15 Z731 15),Z4464,(R (R Z7808 u44 44) u108 108),(R u15 Z731 15)⟩,⟨Z1736,(R (R Z5177 u78 78) u106 106),Z1736,Z1736⟩,⟨(R u49 Z2609 49),Z6298,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨(R u127 Z3292 127),Z7067,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3632,Z7247,(R Z164 u20 20)⟩,⟨Z1069,(R Z4806 u106 106),Z1069,Z1069⟩,⟨Z2015,(R (R Z5571 u90 90) u106 106),Z2015,Z2015⟩,⟨(R u127 Z2852 127),Z6720,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z354,Z3830,Z7451,Z354⟩,⟨Z1301,(R Z4959 u106 106),Z1301,Z1301⟩,⟨Z2312,Z5780,Z2312,Z2312⟩,⟨(R u127 Z3051 127),Z6880,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z562,(R (R Z4153 u78 78) u102 102),Z7695,Z562⟩,⟨Z1499,(R (R Z5095 u78 78) u106 106),Z1499,Z1499⟩,⟨(R u49 Z2514 49),Z5982,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3215,Z6986,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z753 79),Z4576,(R (R Z7846 u44 44) u108 108),(R u79 Z753 79)⟩,⟨Z1796,(R (R Z5424 u90 90) u106 106),Z1796,Z1796⟩,⟨Z2668,Z6426,Z2668,Z2668⟩,⟨Z3328,Z7117,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3380,Z7129,(R u1 Z9 1)⟩,⟨(R u15 Z760 15),Z4587,Z7852,(R u15 Z760 15)⟩,⟨Z1809,(R Z5436 u106 106),Z1809,Z1809⟩,⟨(R Z2673 u20 20),Z6455,(R Z2673 u20 20),(R Z2673 u20 20)⟩⟩,⟨⟨(R u84 Z173 84),Z3641,Z7253,(R u84 Z173 84)⟩,⟨Z1075,(R Z4816 u90 90),Z1075,Z1075⟩,⟨(R u104 Z2063 104),(R Z5581 u90 90),(R u104 Z2063 104),(R u104 Z2063 104)⟩,⟨(R Z2880 u40 40),(R (R Z6726 u44 44) u108 108),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3847,(R (R Z7482 u44 44) u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨Z1306,(R Z4967 u90 90),Z1306,Z1306⟩,⟨Z2327,Z5787,Z2327,Z2327⟩,⟨(R u127 Z3063 127),Z6888,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4164 u78 78) u106 106),Z7710,(R Z589 u44 44)⟩,⟨(R u32 Z1504 32),(R (R (R Z5106 u78 78) u90 90) u102 102),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u49 Z2522 49),Z5998,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3220,Z6991,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3452,(R (R Z7163 u44 44) u108 108),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4656 u106 106),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u104 Z1856 104),(R Z5491 u106 106),(R u104 Z1856 104),(R u104 Z1856 104)⟩,⟨(R u49 Z2707 49),(R (R Z6551 u44 44) u108 108),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3688,(R (R Z7285 u44 44) u108 108),(R u1 Z213 1)⟩,⟨Z1141,Z4863,Z1141,Z1141⟩,⟨Z2090,(R Z5623 u102 102),Z2090,Z2090⟩,⟨(R u104 (R u88 Z2901 88) 104),Z6753,(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u1 Z414 1),Z3879,Z7604,(R u1 Z414 1)⟩,⟨Z1382,Z4989,Z1382,Z1382⟩,⟨Z2351,(R Z5806 u102 102),Z2351,Z2351⟩,⟨Z3110,Z6906,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z621 15),(R Z4336 u102 102),Z7746,(R u15 Z621 15)⟩,⟨(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R Z5136 u78 78),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1547 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u113 Z2540 113),Z6072,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3239 63),(R (R Z7022 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3525,Z7193,(R u65 Z66 65)⟩,⟨(R Z941 u20 20),(R Z4733 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1912,(R Z5529 u90 90),Z1912,Z1912⟩,⟨Z2767,Z6618,Z2767,Z2767⟩⟩,⟨⟨Z262,Z3739,Z7349,Z262⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R Z4886 u106 106),(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z2143,Z5681,Z2143,Z2143⟩,⟨(R u113 Z2956 113),Z6817,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z472,Z4020,Z7641,Z472⟩,⟨(R u32 Z1407 32),(R Z5024 u102 102),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2368,Z5835,Z2368,Z2368⟩,⟨(R u127 Z3152 127),Z6934,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z691,(R (R Z4393 u90 90) u106 106),Z7774,Z691⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5163 u78 78) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2572 113),(R (R Z6151 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3265 63),Z7044,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3591,Z7229,(R u65 Z126 65)⟩,⟨(R u88 (R u84 Z1009 84) 88),(R Z4755 u78 78),(R u88 (R u84 Z1009 84) 88),(R u88 (R u84 Z1009 84) 88)⟩,⟨(R Z1948 u40 40),(R (R Z5558 u90 90) u102 102),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u63 Z2814 63),(R (R Z6684 u44 44) u108 108),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3774,Z7412,(R u15 Z320 15)⟩,⟨Z1290,(R (R Z4914 u78 78) u106 106),Z1290,Z1290⟩,⟨Z2231,Z5767,Z2231,Z2231⟩,⟨(R (R Z3014 u90 90) u106 106),Z6854,(R (R Z3014 u90 90) u106 106),(R (R Z3014 u90 90) u106 106)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4096 u106 106),(R (R Z7679 u44 44) u108 108),(R u15 Z524 15)⟩,⟨Z1480,Z5049,Z1480,Z1480⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5865,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3200,Z6972,Z3200,Z3200⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4488 u106 106),Z7817,(R (R u15 Z741 15) u31 31)⟩,⟨(R Z1761 u102 102),(R Z5185 u78 78),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2624 113),Z6318,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨(R Z3316 u96 96),Z7097,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z7134,(R u65 Z21 65)⟩,⟨(R u32 (R u15 Z764 15) 32),(R Z4604 u102 102),(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨Z1815,(R Z5466 u106 106),Z1815,Z1815⟩,⟨(R u84 Z2683 84),(R (R Z6476 u44 44) u108 108),(R u84 Z2683 84),(R u84 Z2683 84)⟩⟩,⟨⟨(R u84 Z181 84),Z3649,(R (R Z7260 u44 44) u108 108),(R u84 Z181 84)⟩,⟨(R u22 Z1084 22),(R Z4820 u90 90),(R u22 Z1084 22),(R u22 Z1084 22)⟩,⟨(R u104 Z2073 104),(R Z5585 u90 90),(R u104 Z2073 104),(R u104 Z2073 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6731,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u104 Z386 104),Z3858,Z7567,(R u104 Z386 104)⟩,⟨Z1341,(R (R Z4972 u90 90) u106 106),Z1341,Z1341⟩,⟨Z2331,(R Z5791 u102 102),Z2331,Z2331⟩,⟨Z3086,Z6892,Z3086,Z3086⟩⟩,⟨⟨Z594,(R Z4176 u78 78),(R (R Z7725 u44 44) u108 108),Z594⟩,⟨(R u22 Z1509 22),(R (R Z5111 u78 78) u90 90),(R u22 Z1509 22),(R u22 Z1509 22)⟩,⟨(R u113 Z2527 113),Z6018,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3224,(R (R Z6996 u44 44) u108 108),Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3460,Z7167,(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4668 u106 106),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1868 u108 108),Z5505,(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u113 Z2731 113),Z6563,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3703,Z7290,(R u65 Z227 65)⟩,⟨(R u88 Z1156 88),Z4867,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2102,(R Z5635 u106 106),Z2102,Z2102⟩,⟨Z2912,Z6760,Z2912,Z2912⟩⟩,⟨⟨(R u65 Z434 65),Z3883,(R (R Z7624 u44 44) u108 108),(R u65 Z434 65)⟩,⟨Z1389,Z4998,Z1389,Z1389⟩,⟨Z2356,(R Z5811 u102 102),Z2356,Z2356⟩,⟨Z3119,(R (R Z6912 u44 44) u108 108),Z3119,Z3119⟩⟩,⟨⟨(R u15 Z634 15),Z4348,Z7756,(R u15 Z634 15)⟩,⟨(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R Z5150 u78 78) u106 106),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96),(R (R (R (R Z1552 u78 78) u86 86) u90 90) u96 96)⟩,⟨(R u49 Z2544 49),(R (R Z6084 u44 44) u108 108),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3249 127),(R (R Z7029 u44 44) u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3538,Z7200,(R u65 Z70 65)⟩,⟨(R u84 Z951 84),Z4739,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R Z1920 u102 102),(R Z5545 u90 90),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2774,Z6626,Z2774,Z2774⟩⟩,⟨⟨Z269,Z3756,(R (R Z7357 u44 44) u108 108),Z269⟩,⟨Z1239,Z4894,Z1239,Z1239⟩,⟨Z2153,Z5707,Z2153,Z2153⟩,⟨Z2977,Z6829,Z2977,Z2977⟩⟩,⟨⟨Z481,Z4036,(R (R Z7647 u44 44) u108 108),Z481⟩,⟨(R u84 Z1429 84),(R Z5028 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2396 u78 78) u102 102) u106 106),(R Z5843 u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106),(R (R (R Z2396 u78 78) u102 102) u106 106)⟩,⟨(R u127 Z3163 127),Z6938,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z695,(R Z4408 u90 90),(R (R Z7789 u44 44) u108 108),Z695⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5167 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2576 113),Z6194,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u63 Z3269 63),Z7050,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3614,Z7237,(R u65 Z130 65)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R Z4761 u78 78) u106 106),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R Z2002 u40 40),(R Z5563 u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2837 127),Z6702,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3800,Z7434,(R u79 Z340 79)⟩,⟨Z1294,(R Z4918 u78 78),Z1294,Z1294⟩,⟨(R Z2238 u108 108),(R Z5771 u106 106),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3018,Z6872,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z544 79),Z4116,Z7684,(R u79 Z544 79)⟩,⟨Z1490,Z5054,Z1490,Z1490⟩,⟨(R Z2478 u40 40),Z5879,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3208,Z6978,Z3208,Z3208⟩⟩,⟨⟨(R u79 Z745 79),(R Z4555 u102 102),(R (R Z7836 u44 44) u108 108),(R u79 Z745 79)⟩,⟨Z1770,(R Z5190 u78 78),Z1770,Z1770⟩,⟨(R u113 Z2635 113),Z6334,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3320,Z7106,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3412,Z7144,(R u65 Z25 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R Z4612 u102 102),(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨Z1822,Z5472,Z1822,Z1822⟩,⟨(R u84 Z2689 84),(R (R Z6514 u44 44) u108 108),(R u84 Z2689 84),(R u84 Z2689 84)⟩⟩,⟨⟨(R u84 Z186 84),Z3666,(R (R Z7267 u44 44) u108 108),(R u84 Z186 84)⟩,⟨(R u22 Z1094 22),(R Z4831 u106 106),(R u22 Z1094 22),(R u22 Z1094 22)⟩,⟨(R u104 (R Z2077 u102 102) 104),(R Z5608 u102 102),(R u104 (R Z2077 u102 102) 104),(R u104 (R Z2077 u102 102) 104)⟩,⟨(R u88 Z2889 88),Z6742,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u104 Z392 104),Z3864,(R (R Z7583 u44 44) u108 108),(R u104 Z392 104)⟩,⟨(R Z1366 u31 31),(R Z4977 u90 90),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2342,(R (R Z5797 u102 102) u106 106),Z2342,Z2342⟩,⟨(R Z3094 u44 44),Z6897,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z605,(R Z4188 u78 78),Z7729,Z605⟩,⟨(R u32 Z1513 32),(R (R Z5118 u78 78) u102 102),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨(R u113 Z2531 113),Z6026,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3228,Z7000,Z3228,Z3228⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3489,Z7171,(R u1 Z42 1)⟩,⟨(R Z888 u20 20),Z4696,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1879,(R Z5515 u90 90),Z1879,Z1879⟩,⟨(R u113 Z2739 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3713,(R (R Z7302 u44 44) u108 108),(R u65 Z238 65)⟩,⟨(R u88 Z1162 88),(R Z4872 u102 102),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2108,Z5652,Z2108,Z2108⟩,⟨Z2935,(R (R Z6774 u44 44) u108 108),Z2935,Z2935⟩⟩,⟨⟨(R u65 Z446 65),Z3976,Z7628,(R u65 Z446 65)⟩,⟨Z1394,(R Z5014 u106 106),Z1394,Z1394⟩,⟨Z2360,(R Z5815 u102 102),Z2360,Z2360⟩,⟨(R Z3123 u108 108),Z6916,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),Z4358,(R (R Z7761 u44 44) u108 108),(R u79 Z659 79)⟩,⟨(R u32 (R (R Z1627 u24 24) u31 31) 32),(R Z5155 u78 78),(R u32 (R (R Z1627 u24 24) u31 31) 32),(R u32 (R (R Z1627 u24 24) u31 31) 32)⟩,⟨(R u49 Z2548 49),Z6095,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3254 127),Z7033,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3553,Z7217,(R u1 Z91 1)⟩,⟨(R u84 Z998 84),(R Z4744 u106 106),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1931,(R Z5550 u90 90),Z1931,Z1931⟩,⟨(R Z2801 u86 86),Z6670,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R (R (R Z297 u78 78) u86 86) u102 102),Z3761,Z7366,(R (R (R Z297 u78 78) u86 86) u102 102)⟩,⟨Z1273,Z4903,Z1273,Z1273⟩,⟨(R Z2159 u44 44),(R Z5756 u102 102),(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨Z2988,Z6836,Z2988,Z2988⟩⟩,⟨⟨(R (R Z507 u78 78) u106 106),(R Z4049 u78 78),(R (R Z7655 u44 44) u108 108),(R (R Z507 u78 78) u106 106)⟩,⟨Z1447,(R Z5037 u106 106),Z1447,Z1447⟩,⟨(R (R (R Z2400 u78 78) u102 102) u106 106),(R Z5849 u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106),(R (R (R Z2400 u78 78) u102 102) u106 106)⟩,⟨Z3175,Z6944,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z727 15),Z4432,Z7794,(R u15 Z727 15)⟩,⟨Z1733,(R (R Z5174 u78 78) u106 106),Z1733,Z1733⟩,⟨(R u49 Z2597 49),Z6230,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z7058,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩,⟨⟨⟨Z154,Z3618,Z7244,Z154⟩,⟨Z1049,(R Z4799 u90 90),Z1049,Z1049⟩,⟨(R u104 Z2009 104),(R (R Z5568 u90 90) u106 106),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2847 127),Z6714,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3827,Z7443,(R u79 Z346 79)⟩,⟨Z1298,Z4953,Z1298,Z1298⟩,⟨Z2300,Z5775,Z2300,Z2300⟩,⟨(R u127 Z3045 127),(R (R Z6876 u44 44) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4140 u78 78),(R (R Z7692 u44 44) u108 108),(R u79 Z555 79)⟩,⟨Z1495,(R Z5092 u78 78),Z1495,Z1495⟩,⟨(R Z2503 u108 108),Z5955,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3212,Z6982,Z3212,Z3212⟩⟩,⟨⟨(R u79 Z750 79),(R Z4564 u106 106),(R (R Z7843 u44 44) u108 108),(R u79 Z750 79)⟩,⟨Z1788,(R Z5421 u90 90),Z1788,Z1788⟩,⟨Z2652,Z6402,Z2652,Z2652⟩,⟨Z3325,(R (R Z7113 u44 44) u108 108),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3434,(R (R Z7158 u44 44) u108 108),(R u65 Z29 65)⟩,⟨(R (R Z810 u78 78) u96 96),Z4628,(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1848,(R Z5481 u106 106),Z1848,Z1848⟩,⟨(R u84 Z2693 84),Z6538,(R u84 Z2693 84),(R u84 Z2693 84)⟩⟩,⟨⟨(R u1 Z200 1),Z3680,Z7279,(R u1 Z200 1)⟩,⟨(R (R u22 Z1099 22) u24 24),Z4845,(R (R u22 Z1099 22) u24 24),(R (R u22 Z1099 22) u24 24)⟩,⟨(R u104 (R Z2082 u102 102) 104),Z5616,(R u104 (R Z2082 u102 102) 104),(R u104 (R Z2082 u102 102) 104)⟩,⟨(R u104 Z2897 104),Z6747,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u104 Z397 104),Z3875,(R (R Z7592 u44 44) u108 108),(R u104 Z397 104)⟩,⟨Z1371,Z4983,Z1371,Z1371⟩,⟨Z2347,(R (R Z5801 u102 102) u106 106),Z2347,Z2347⟩,⟨Z3099,Z6901,Z3099,Z3099⟩⟩,⟨⟨(R Z615 u108 108),Z4324,Z7737,(R Z615 u108 108)⟩,⟨(R u22 Z1517 22),(R (R Z5129 u78 78) u102 102),(R u22 Z1517 22),(R u22 Z1517 22)⟩,⟨(R u113 Z2535 113),Z6062,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3234 63),(R (R Z7011 u44 44) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3498,Z7186,(R u65 Z62 65)⟩,⟨Z934,Z4716,Z934,Z934⟩,⟨Z1894,(R Z5520 u90 90),Z1894,Z1894⟩,⟨Z2750,(R (R Z6610 u44 44) u108 108),Z2750,Z2750⟩⟩,⟨⟨(R u22 Z250 22),Z3722,(R (R Z7338 u44 44) u108 108),(R u22 Z250 22)⟩,⟨(R u88 (R u84 Z1214 84) 88),Z4878,(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨(R Z2134 u106 106),(R (R Z5673 u102 102) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u113 Z2947 113),Z6790,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z452 65),(R Z3996 u90 90),Z7637,(R u65 Z452 65)⟩,⟨(R u32 Z1400 32),Z5020,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2364,Z5824,Z2364,Z2364⟩,⟨(R u63 Z3136 63),Z6922,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z686,(R Z4376 u90 90),Z7765,Z686⟩,⟨(R u32 (R (R Z1631 u24 24) u31 31) 32),(R (R Z5159 u78 78) u102 102),(R u32 (R (R Z1631 u24 24) u31 31) 32),(R u32 (R (R Z1631 u24 24) u31 31) 32)⟩,⟨(R u113 Z2568 113),Z6110,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u127 Z3259 127),Z7040,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3572,Z7224,(R u65 Z115 65)⟩,⟨(R u84 Z1004 84),Z4749,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1941,(R (R Z5554 u90 90) u102 102),Z1941,Z1941⟩,⟨(R (R Z2805 u86 86) u102 102),(R (R Z6678 u44 44) u108 108),(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z302 15),Z3765,(R (R Z7388 u44 44) u108 108),(R u15 Z302 15)⟩,⟨(R Z1285 u90 90),(R Z4909 u78 78),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R Z2214 u44 44),(R Z5760 u102 102),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z2992,Z6844,Z2992,Z2992⟩⟩,⟨⟨(R (R (R Z511 u78 78) u90 90) u106 106),Z4084,(R (R Z7673 u44 44) u108 108),(R (R (R Z511 u78 78) u90 90) u106 106)⟩,⟨(R Z1470 u31 31),Z5043,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5857,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3194,(R (R Z6966 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z732 15),Z4466,(R (R Z7809 u44 44) u108 108),(R u15 Z732 15)⟩,⟨Z1737,(R Z5178 u78 78),Z1737,Z1737⟩,⟨(R u49 Z2610 49),Z6302,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3293 127),(R (R Z7077 u44 44) u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3633,Z7248,(R Z165 u20 20)⟩,⟨(R Z1070 u86 86),Z4809,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2019,(R Z5573 u90 90),Z2019,Z2019⟩,⟨Z2855,Z6721,Z2855,Z2855⟩⟩,⟨⟨Z364,Z3831,Z7458,Z364⟩,⟨Z1302,Z4962,Z1302,Z1302⟩,⟨Z2317,Z5783,Z2317,Z2317⟩,⟨(R u127 Z3056 127),Z6881,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z565,(R (R Z4154 u78 78) u102 102),Z7696,Z565⟩,⟨Z1500,(R Z5098 u78 78),Z1500,Z1500⟩,⟨(R u49 Z2515 49),Z5986,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3216,(R (R Z6987 u44 44) u108 108),Z3216,Z3216⟩⟩,⟨⟨(R u79 Z754 79),Z4578,(R (R Z7847 u44 44) u108 108),(R u79 Z754 79)⟩,⟨Z1798,(R Z5426 u90 90),Z1798,Z1798⟩,⟨(R Z2669 u20 20),(R (R Z6430 u44 44) u108 108),(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3351,Z7118,Z3351,Z3351⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37802 ok37802)
