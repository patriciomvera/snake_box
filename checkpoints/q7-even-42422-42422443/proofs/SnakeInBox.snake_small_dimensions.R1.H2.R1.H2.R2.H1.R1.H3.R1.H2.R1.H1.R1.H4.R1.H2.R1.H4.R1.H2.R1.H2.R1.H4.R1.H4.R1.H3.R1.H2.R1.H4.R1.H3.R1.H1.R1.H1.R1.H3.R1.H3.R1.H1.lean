import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1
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
private def s38273 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162439) (lf 9002902910864219226148) (lf 57349)) (node (lf 127005338427527) (lf 1080949682140479504) (lf 127005338427527) (lf 127005338427527)) (node (lf 121509793800333) (lf 963880283500363848) (lf 121509793800333) (lf 121509793800333)) (node (lf 1657395039200723052) (lf 122609103372362) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 9740205152082650513412) (lf 3285391) (lf 882798991359115306) (lf 9740205152082650513412)) (node (lf 100617462112403) (lf 109961632350248) (lf 100617462112403) (lf 100617462112403)) (node (lf 1794139) (lf 7600977398250670227520) (lf 1794139) (lf 1794139)) (node (lf 16577781943) (lf 8560090965708674318344) (lf 16577781943) (lf 16577781943))) (node (node (lf 1224996691971784712) (lf 113260637683790) (lf 891813887195267128) (lf 1224996691971784712)) (node (lf 855786745484361882) (lf 981902376980660310) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1153045214564941984) (lf 9150666047623862812768) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 115457138689183988937637950) (lf 101164465455116) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 120957017759898) (lf 1116999922454822970) (lf 13556711498) (lf 120957017759898)) (node (lf 8486466157489704943750) (lf 981896874993221672) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66527500738601) (lf 105014367191076) (lf 66527500738601) (lf 66527500738601)) (node (lf 3178773) (lf 97863783038996) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1204359) (lf 3539279) (lf 90167201955876) (lf 1204359)) (node (lf 10920940888539839889416) (lf 837768496401563664) (lf 10920940888539839889416) (lf 10920940888539839889416)) (node (lf 999912930287337614) (lf 1008923976355545174) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16443662547) (lf 1564780) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476787339) (lf 3449251) (lf 134151828045866) (lf 11476787339)) (node (lf 134702591025317) (lf 105565197140032) (lf 134702591025317) (lf 134702591025317)) (node (lf 8191345281055680184474) (lf 8265123235300205346880) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 113643749955257345633878072) (lf 127552476479496) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 14161207443) (lf 112161125400616) (lf 990893080339775544) (lf 14161207443)) (node (lf 1581121) (lf 900815587817930792) (lf 1581121) (lf 1581121)) (node (lf 1925351) (lf 105012488142856) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 9002902897670079692812) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 1826977) (lf 1135014321366990912) (lf 127557442535506) (lf 1826977)) (node (lf 128106595147973) (lf 1117015860944044072) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835899593) (lf 12819185706) (lf 136904835899593) (lf 136904835899593)) (node (lf 3162407) (lf 14093533204) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4630618117) (lf 3473755) (lf 107763280150566) (lf 4630618117)) (node (lf 1400973) (lf 9297978747454954586128) (lf 1400973) (lf 1400973)) (node (lf 14698569875) (lf 7896071254737473241142) (lf 14698569875) (lf 14698569875)) (node (lf 1675407239156768868) (lf 630578715964833800) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 112710479093899) (lf 112163272884259) (lf 882803390747803698) (lf 112710479093899)) (node (lf 135802102669479) (lf 918836589034569786) (lf 135802102669479) (lf 135802102669479)) (node (lf 16980353243) (lf 9298122893429356281928) (lf 16980353243) (lf 16980353243)) (node (lf 8389615675) (lf 909804095509004300) (lf 8389615675) (lf 8389615675))) (node (node (lf 1499287) (lf 1008913530592428078) (lf 127556503011396) (lf 1499287)) (node (lf 55530505183301) (lf 837769590141796392) (lf 55530505183301) (lf 55530505183301)) (node (lf 7315693637) (lf 105014366601236) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 76973062422540) (lf 17249018097) (lf 17249018097))) (node (node (lf 12953329821) (lf 1117005968225271886) (lf 9003056058540317540434) (lf 12953329821)) (node (lf 99740291233316286277107722) (lf 7896107279136445759534) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16846250155) (lf 105015306715186) (lf 16846250155) (lf 16846250155)) (node (lf 3506479) (lf 747687704002871332) (lf 3506479) (lf 3506479)))) (node (node (node (lf 10134560903) (lf 3195235) (lf 127554489745446) (lf 10134560903)) (node (lf 131403384971431) (lf 7896125277042280857616) (lf 131403384971431) (lf 131403384971431)) (node (lf 47834326425623) (lf 9150548930943806783542) (lf 47834326425623) (lf 47834326425623)) (node (lf 16443547829) (lf 738665111585325064) (lf 16443547829) (lf 16443547829))) (node (node (lf 5301985295) (lf 1008895936393117712) (lf 945853784188928050) (lf 5301985295)) (node (lf 12416639157) (lf 963880281889751112) (lf 12416639157) (lf 12416639157)) (node (lf 794719) (lf 9150566957436944203852) (lf 794719) (lf 794719)) (node (lf 8389566573) (lf 8560036924712169029644) (lf 8389566573) (lf 8389566573))) (node (node (lf 6107127819) (lf 837769597188259894) (lf 909835983628353606) (lf 6107127819)) (node (lf 47833655336967) (lf 927847081589604392) (lf 47833655336967) (lf 47833655336967)) (node (lf 6912794663) (lf 134155384815636) (lf 6912794663) (lf 6912794663)) (node (lf 3383707) (lf 990883183660941332) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 1135030262339436640) (lf 1351717) (lf 1351717)) (node (lf 1679437) (lf 1135007173736103990) (lf 1679437) (lf 1679437)) (node (lf 7584211047) (lf 122608700719172) (lf 7584211047) (lf 7584211047)) (node (lf 3277117) (lf 8560118002699601379364) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 90119) (lf 3342663) (lf 909817291930681380) (lf 90119)) (node (lf 1035927981061849222) (lf 819734300642836496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 990904631520952460) (lf 1117002670831239240) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 17248952553) (lf 14093639762) (lf 17248952553) (lf 17248952553))) (node (node (lf 9731907717) (lf 3457393) (lf 108863060230186) (lf 9731907717)) (node (lf 102816619585683) (lf 123155772080168) (lf 102816619585683) (lf 102816619585683)) (node (lf 104576584825608357357961242) (lf 8855355995265201438784) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528440393817) (lf 107761266884616) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 9731940489) (lf 123156242333792) (lf 909828287046959160) (lf 9731940489)) (node (lf 9224227823600260169882) (lf 1008926173768187994) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 876645) (lf 14966161471) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 828739304498331660) (lf 2105567) (lf 2105567))) (node (node (lf 270363) (lf 927847087293972544) (lf 134153975529546) (lf 270363)) (node (lf 40136939708425) (lf 1135019264605519912) (lf 40136939708425) (lf 40136939708425)) (node (lf 66527500509225) (lf 1099000915631702052) (lf 66527500509225) (lf 66527500509225)) (node (lf 3293461) (lf 13153894420) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1335435) (lf 3277139) (lf 9003056033251550101540) (lf 1335435)) (node (lf 10994736881380318601250) (lf 963869285968166928) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 1728595) (lf 1117012566435889242) (lf 1728595) (lf 1728595)) (node (lf 16846315731) (lf 16375513183) (lf 16846315731) (lf 16846315731))) (node (node (lf 13624500363) (lf 3187075) (lf 1098971775352111146) (lf 13624500363)) (node (lf 1098979476296319140) (lf 117659825045590) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1810525) (lf 9298167925027583557696) (lf 1810525) (lf 1810525)) (node (lf 141303956283625) (lf 990866690986934280) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 945853788618670227) (lf 123156241842216) (lf 108864805060676) (lf 945853788618670227)) (node (lf 17248559265) (lf 100067638165544) (lf 17248559265) (lf 17248559265)) (node (lf 1990891) (lf 860280996711710732) (lf 1990891) (lf 1990891)) (node (lf 8658067553) (lf 8560199054298754662412) (lf 8658067553) (lf 8658067553))) (node (node (lf 1826971) (lf 963880284506996808) (lf 15570108504) (lf 1826971)) (node (lf 127556839325892) (lf 1135043453861691432) (lf 127556839325892) (lf 127556839325892)) (node (lf 1080992019110461640) (lf 1098983323848310826) (lf 1080992019110461640) (lf 1080992019110461640)) (node (lf 3424553) (lf 884756) (lf 3424553) (lf 3424553)))) (node (node (node (lf 9463472261) (lf 3244381) (lf 882796793678037030) (lf 9463472261)) (node (lf 1433647) (lf 7600923328666862616592) (lf 1433647) (lf 1433647)) (node (lf 16443482323) (lf 9298023804341949300790) (lf 16443482323) (lf 16443482323)) (node (lf 16980549875) (lf 76974940848136) (lf 16980549875) (lf 16980549875))) (node (node (lf 112710479126669) (lf 107212047712272) (lf 9002902918560800620594) (lf 112710479126669)) (node (lf 9076653869361651925158) (lf 1135009371148746810) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 139103053766813) (lf 8855446071655795523656) (lf 139103053766813) (lf 139103053766813)) (node (lf 16980599019) (lf 6125057699778824273932) (lf 16980599019) (lf 16980599019))) (node (node (lf 12282159239) (lf 105565197197376) (lf 945863681135755332) (lf 12282159239)) (node (lf 97926681079912863791333380) (lf 927841584031383592) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 6778560549) (lf 105015306240020) (lf 6778560549) (lf 6778560549)) (node (lf 17248952513) (lf 9003001976861882023948) (lf 17248952513) (lf 17248952513))) (node (node (lf 1843361) (lf 1080981571400237142) (lf 1098999263142838360) (lf 1843361)) (node (lf 129207314784459) (lf 7600977388355065577518) (lf 129207314784459) (lf 129207314784459)) (node (lf 68726792478797) (lf 1004411580903374904) (lf 68726792478797) (lf 68726792478797)) (node (lf 3277107) (lf 93469494558756) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355835527) (lf 3342691) (lf 1044926379995103270) (lf 13355835527)) (node (lf 1974447) (lf 8265069165716397735952) (lf 1974447) (lf 1974447)) (node (lf 1108007568553951430) (lf 9298276005921082507318) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147479) (lf 91268592222216) (lf 8121147479) (lf 8121147479))) (node (node (lf 13892722831) (lf 1134996725959720976) (lf 97863783350322) (lf 13892722831)) (node (lf 16711622839) (lf 1117002669220626504) (lf 16711622839) (lf 16711622839)) (node (lf 1843423) (lf 8855401038958056620110) (lf 1843423) (lf 1843423)) (node (lf 139105067245789) (lf 8560054939110678544396) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 12550643867) (lf 1008906383028650038) (lf 120959567364166) (lf 12550643867)) (node (lf 98531217785703672605851654) (lf 1080969471201902632) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15638257831) (lf 1004400584444756004) (lf 15638257831) (lf 15638257831)) (node (lf 3293449) (lf 882798990016725012) (lf 3293449) (lf 3293449))) (node (node (lf 10773348921001831055364) (lf 1135043458626453624) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 59929625469003) (lf 1080966177230815290) (lf 59929625469003) (lf 59929625469003)) (node (lf 16175194347) (lf 13289119814) (lf 16175194347) (lf 16175194347)) (node (lf 3408193) (lf 7453367401470543560740) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 286739) (lf 3244363) (lf 127554355527716) (lf 286739)) (node (lf 31338833174537) (lf 918813493921382416) (lf 31338833174537) (lf 31338833174537)) (node (lf 43435743043599) (lf 981896881033134156) (lf 43435743043599) (lf 43435743043599)) (node (lf 8255348851) (lf 1826904) (lf 8255348851) (lf 8255348851))) (node (node (lf 1138699) (lf 3178869) (lf 9002902914162754109482) (lf 1138699)) (node (lf 6863008549520194945170) (lf 98967724720174) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 121510733439131) (lf 8265069192104676802624) (lf 121510733439131) (lf 121510733439131)) (node (lf 66528306077753) (lf 108860778528776) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1204243) (lf 138549405122684) (lf 127555697705016) (lf 1204243)) (node (lf 21207416896) (lf 1117015863360159840) (lf 21207416896) (lf 21207416896)) (node (lf 942183) (lf 1004410478170505224) (lf 942183) (lf 942183)) (node (lf 2056415) (lf 882782498684698636) (lf 2056415) (lf 2056415))) (node (node (lf 221199) (lf 981891934036115520) (lf 1044946171204403274) (lf 221199)) (node (lf 57730333745221) (lf 1135020364117164072) (lf 57730333745221) (lf 57730333745221)) (node (lf 108807751456828358694338600) (lf 14966636582) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3490079) (lf 1098986069003108372) (lf 3490079) (lf 3490079)))) (node (node (node (lf 7158066364012550996100) (lf 3424599) (lf 93469628776486) (lf 7158066364012550996100)) (node (lf 11745452171) (lf 1116991673299042320) (lf 11745452171) (lf 11745452171)) (node (lf 12470512453668972421186) (lf 1135030263480287328) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 2007157) (lf 1098993770618060882) (lf 2007157) (lf 2007157))) (node (node (lf 1206973497100812292) (lf 3416479) (lf 1098971775352274986) (lf 1206973497100812292)) (node (lf 31339772796967) (lf 136351522717816) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725987057741) (lf 7896125307828606435400) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153058410315284712) (lf 8560280116893024223240) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 151734014066692) (lf 136350381572136) (lf 111063828348996) (lf 151734014066692)) (node (lf 581699) (lf 112162266251304) (lf 581699) (lf 581699)) (node (lf 1597603) (lf 909832137485139980) (lf 1597603) (lf 1597603)) (node (lf 8658034753) (lf 9395961868) (lf 8658034753) (lf 8658034753))) (node (node (lf 1564815) (lf 1117002671837872200) (lf 14764834908) (lf 1564815)) (node (lf 127556839325832) (lf 1116991675312308270) (lf 127556839325832) (lf 127556839325832)) (node (lf 1925227) (lf 1004410480989077554) (lf 1925227) (lf 1925227)) (node (lf 3162411) (lf 7248478228) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221601413) (lf 3375457) (lf 7748542329347709157414) (lf 13221601413)) (node (lf 11142328850567594819598) (lf 8855301925681393827856) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 14765670596) (lf 7600977392753112088630) (lf 14765670596) (lf 14765670596)) (node (lf 16980582645) (lf 738665108095533064) (lf 16980582645) (lf 16980582645))) (node (node (lf 13758472325) (lf 819744752043212816) (lf 909824988512075826) (lf 13758472325)) (node (lf 1515577) (lf 963875883843240000) (lf 1515577) (lf 1515577)) (node (lf 139103322218701) (lf 9298239987019668127816) (lf 139103322218701) (lf 139103322218701)) (node (lf 16846315707) (lf 7453223273088327909388) (lf 16846315707) (lf 16846315707))) (node (node (lf 12416458889) (lf 117660831875158) (lf 1098986069003272260) (lf 12416458889)) (node (lf 15369576645) (lf 864793387331960872) (lf 15369576645) (lf 15369576645)) (node (lf 16443547845) (lf 122608834625556) (lf 16443547845) (lf 16443547845)) (node (lf 3187075) (lf 747687700647411732) (lf 3187075) (lf 3187075))) (node (node (lf 303139) (lf 1008926174237950042) (lf 1044956067077619804) (lf 303139)) (node (lf 120410416439435) (lf 9150666020136072118318) (lf 120410416439435) (lf 120410416439435)) (node (lf 110016824881924623630630988) (lf 105015709368376) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3424567) (lf 7748434241857140441124) (lf 3424567) (lf 3424567)))) (node (node (node (lf 7305658333200028598407) (lf 3260777) (lf 7231925411090868355114) (lf 7305658333200028598407)) (node (lf 1974417) (lf 9150593946049359642640) (lf 1974417) (lf 1974417)) (node (lf 9076798001593970114710) (lf 7527172407557188288576) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 7305676339897124077576) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 13087703196) (lf 7453367412465659838520) (lf 13892706439)) (node (lf 16711688377) (lf 981896879422521420) (lf 16711688377) (lf 16711688377)) (node (lf 1843297) (lf 9298276019115222040654) (lf 1843297) (lf 1843297)) (node (lf 1153060609606975708) (lf 7305712370893166362636) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627467) (lf 878307492936286266) (lf 945864780647383110) (lf 12550627467)) (node (lf 127007486189767) (lf 927851479636181032) (lf 127007486189767) (lf 127007486189767)) (node (lf 16577781927) (lf 909832139095752740) (lf 16577781927) (lf 16577781927)) (node (lf 3260685) (lf 1044928579017981972) (lf 3260685) (lf 3260685))) (node (node (lf 1026919682161262724) (lf 837755302262030352) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 51132458639373) (lf 927847088434823232) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040943823) (lf 122608834773062) (lf 16040943823) (lf 16040943823)) (node (lf 3522881) (lf 8560172045895129923620) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1204357) (lf 3408207) (lf 945846088949710884) (lf 1204357)) (node (lf 57728185999397) (lf 1134986279256391696) (lf 57728185999397) (lf 57728185999397)) (node (lf 131405532717255) (lf 1135019268364009548) (lf 131405532717255) (lf 131405532717255)) (node (lf 8255332435) (lf 15570108479) (lf 8255332435) (lf 8255332435))) (node (node (lf 9597722763) (lf 3252619) (lf 11409227818) (lf 9597722763)) (node (lf 8929061901273685835922) (lf 927837191219560494) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 138003407855819) (lf 8265105220901695832128) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643749955258445950943288) (lf 909801898767892488) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570207763) (lf 102265520603176) (lf 8560235107285029503032) (lf 5570207763)) (node (lf 1581247) (lf 1135043456009207928) (lf 1581247) (lf 1581247)) (node (lf 1925349) (lf 9127583752) (lf 1925349) (lf 1925349)) (node (lf 2023615) (lf 9002893890470824935436) (lf 2023615) (lf 2023615))) (node (node (lf 1319067) (lf 1080971125838446656) (lf 1044946171472969802) (lf 1319067)) (node (lf 12101532535098123534404) (lf 1008926169741606952) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 132506789404873) (lf 1099000915765919782) (lf 132506789404873) (lf 132506789404873)) (node (lf 3227941) (lf 13556596756) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483101701) (lf 3277145) (lf 7231952430489609371686) (lf 2483101701)) (node (lf 15771984011) (lf 7600878292670588829712) (lf 15771984011) (lf 15771984011)) (node (lf 14698602707) (lf 9297996782744185028662) (lf 14698602707) (lf 14698602707)) (node (lf 13724936103172250681444) (lf 1099000919389798492) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1207006482650996740) (lf 3441023) (lf 107764085456946) (lf 1207006482650996740)) (node (lf 101717107957927) (lf 1008906382558887990) (lf 101717107957927) (lf 101717107957927)) (node (lf 1567320846489067596) (lf 8855365006862502707272) (lf 1567320846489067596) (lf 1567320846489067596)) (node (lf 1153058410315186360) (lf 1098953083654602760) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 5838659591) (lf 837765199141748782) (lf 9002920942854914785348) (lf 5838659591)) (node (lf 1630403) (lf 123157382692904) (lf 1630403) (lf 1630403)) (node (lf 7852597349) (lf 945860934504169484) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 134149814779916) (lf 17249050873) (lf 17249050873))) (node (node (lf 6509830161) (lf 1080976071694614604) (lf 16375513196) (lf 6509830161)) (node (lf 58829979623499) (lf 7896071250339426730030) (lf 58829979623499) (lf 58829979623499)) (node (lf 7181262891) (lf 14966734898) (lf 7181262891) (lf 7181262891)) (node (lf 3309867) (lf 7305658340891777351716) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3490145) (lf 9002920926362240368678) (lf 2617319431)) (node (lf 11745419407) (lf 8265042144118633463824) (lf 11745419407) (lf 11745419407)) (node (lf 16376365252) (lf 7896134305132256542774) (lf 16376365252) (lf 16376365252)) (node (lf 16712114357) (lf 6567779555349635563528) (lf 16712114357) (lf 16712114357))) (node (node (lf 1140973579) (lf 878307490117713936) (lf 120958225186866) (lf 1140973579)) (node (lf 66524816023593) (lf 1116998271174115392) (lf 66524816023593) (lf 66524816023593)) (node (lf 14832738461) (lf 9150512914241415659596) (lf 14832738461) (lf 14832738461)) (node (lf 9298289549712696230074) (lf 738667311950757900) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 12349259912) (lf 131954483036272) (lf 9003056050843736145988) (lf 12349259912)) (node (lf 8412634141899923931268) (lf 1116994970222805032) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1892455) (lf 1826836) (lf 1892455) (lf 1892455)) (node (lf 3285391) (lf 990882084149297172) (lf 3285391) (lf 3285391))) (node (node (lf 1351843) (lf 1080987066810892384) (lf 1351843) (lf 1351843)) (node (lf 8043708269824413548682) (lf 918834391621926966) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13429788191944845590604) (lf 14966882372) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3211577) (lf 7231952429390097743908) (lf 3211577) (lf 3211577)))) (node (node (node (lf 40134926016521) (lf 3244397) (lf 828755795830571050) (lf 40134926016521)) (node (lf 11289920815357227327522) (lf 12080873512) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 66526963769417) (lf 8265042170506912530496) (lf 66526963769417) (lf 66526963769417)) (node (lf 16712130743) (lf 9002776794681489833992) (lf 16712130743) (lf 16712130743))) (node (node (lf 10035172900632860393480) (lf 107215269888064) (lf 8560172056890246201400) (lf 10035172900632860393480)) (node (lf 102816351084699) (lf 1135019266753396812) (lf 102816351084699) (lf 102816351084699)) (node (lf 12987084341976450695200) (lf 9150666042126304673878) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 1056887) (lf 8560090967907697573900) (lf 1056887) (lf 1056887))) (node (node (lf 121506572230797) (lf 1008908582051905594) (lf 1044943972449714246) (lf 121506572230797)) (node (lf 8486466157489772093634) (lf 1117002666804314152) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 66528037642343) (lf 14966620196) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440913) (lf 909824986230177812) (lf 3440913) (lf 3440913))) (node (node (lf 88859811084653856798556166) (lf 927827294809604112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12249124504285601153036) (lf 1080969475765698624) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16040714415) (lf 13557555274) (lf 16040714415) (lf 16040714415)) (node (lf 3227973) (lf 7748524313849688014884) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 90117) (lf 3211591) (lf 111061680865316) (lf 90117)) (node (lf 819750800901554310) (lf 1116978479159509008) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 120960038027460) (lf 981894682009878600) (lf 120960038027460) (lf 120960038027460)) (node (lf 1657395039200723048) (lf 1099000918181838922) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 9740205152083120300036) (lf 3375473) (lf 8560172049193664806954) (lf 9740205152083120300036)) (node (lf 133602945179827) (lf 112160655638568) (lf 133602945179827) (lf 133602945179827)) (node (lf 51133398278219) (lf 7896125303430559924288) (lf 51133398278219) (lf 51133398278219)) (node (lf 16577650871) (lf 801715507710803976) (lf 16577650871) (lf 16577650871))) (node (node (lf 1224996691971768328) (lf 117658684194902) (lf 111063023042616) (lf 1224996691971768328)) (node (lf 1126004372998078634) (lf 1008923974744932438) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1153045214564941984) (lf 9298240000213807661152) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105595) (lf 828739303156154380) (lf 2105595) (lf 2105595))) (node (node (lf 990879889489084556) (lf 900827140743299136) (lf 120959835799626) (lf 990879889489084556)) (node (lf 1646665) (lf 1008918473160097832) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 90167202013220) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195157) (lf 12348489748) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1335431) (lf 3162451) (lf 1098968476817227812) (lf 1335431)) (node (lf 10920940896786378440712) (lf 864790094165835792) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998050958) (lf 1080981570393604182) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16443662515) (lf 884831) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624270987) (lf 3473785) (lf 945849387484594218) (lf 13624270987)) (node (lf 101167217918116) (lf 109963243651144) (lf 101167217918116) (lf 101167217918116)) (node (lf 9224371956933029675162) (lf 9298140903429819285568) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775554793) (lf 9127690248) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 12013756563) (lf 113260637044776) (lf 1044936275868319800) (lf 12013756563)) (node (lf 11806492703664705568800) (lf 1008901980485435432) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1990887) (lf 1098983321566609416) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 111060070252556) (lf 2105473) (lf 2105473))) (node (node (lf 1269911) (lf 918844286085726280) (lf 14093746258) (lf 1269911)) (node (lf 110514274869385) (lf 1135030259721961512) (lf 110514274869385) (lf 110514274869385)) (node (lf 136905372803273) (lf 14966669354) (lf 136905372803273) (lf 136905372803273)) (node (lf 3211559) (lf 720916) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2483200005) (lf 3490139) (lf 882796792335859750) (lf 2483200005)) (node (lf 11476967565) (lf 7084387473004291375120) (lf 11476967565) (lf 11476967565)) (node (lf 16309182611) (lf 8043645207327418089526) (lf 16309182611) (lf 16309182611)) (node (lf 139104933028083) (lf 6051162634893771505672) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 13758472331) (lf 89620667826192) (lf 108863597101106) (lf 13758472331)) (node (lf 100617327796375) (lf 1008908581582143546) (lf 100617327796375) (lf 100617327796375)) (node (lf 14832853149) (lf 8265123239698251857992) (lf 14832853149) (lf 14832853149)) (node (lf 8255266907) (lf 9395404812) (lf 8255266907) (lf 8255266907))) (node (node (lf 1761431) (lf 1135002774548742190) (lf 13154222148) (lf 1761431)) (node (lf 42336097181701) (lf 864791188308672552) (lf 42336097181701) (lf 42336097181701)) (node (lf 7315693605) (lf 122606552645652) (lf 7315693605) (lf 7315693605)) (node (lf 17249018081) (lf 1098955282677694476) (lf 17249018081) (lf 17249018081))) (node (node (lf 15100813469) (lf 981902377450422358) (lf 1098993765584830546) (lf 15100813469)) (node (lf 120410416455883) (lf 8855337970971087274030) (lf 120410416455883) (lf 120410416455883)) (node (lf 15772246187) (lf 122607492759602) (lf 15772246187) (lf 15772246187)) (node (lf 3522863) (lf 747687705345048612) (lf 3522863) (lf 3522863)))) (node (node (node (lf 11208302727) (lf 3228003) (lf 11140956198) (lf 11208302727)) (node (lf 8781505959233624260750) (lf 8265060158517142978576) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 103367511432038939215151126) (lf 8855446061760190873654) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 9298276040563618513076) (lf 8560027915313891016712) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 9731956875) (lf 1008913528579162128) (lf 945853785531105330) (lf 9731956875)) (node (lf 136901614297269) (lf 981894680399265864) (lf 136901614297269) (lf 136901614297269)) (node (lf 778331) (lf 8855446073854818779212) (lf 778331) (lf 778331)) (node (lf 8389566557) (lf 6567806579146423091212) (lf 8389566557) (lf 8389566557))) (node (node (lf 6107389979) (lf 864791194952532022) (lf 9002920943954426413126) (lf 6107389979)) (node (lf 47834057990151) (lf 963875879145439272) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040927463) (lf 1004393987374891044) (lf 16040927463) (lf 16040927463)) (node (lf 3211529) (lf 1044926379994693652) (lf 3211529) (lf 3211529))) (node (node (lf 1315073083908046852) (lf 1135030264486920288) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 51132458688581) (lf 900822192135667770) (lf 51132458688581) (lf 51132458688581)) (node (lf 7584211023) (lf 1098986074036666436) (lf 7584211023) (lf 7584211023)) (node (lf 3309885) (lf 828752498637864996) (lf 3309885) (lf 3309885))))) (node (node (node (node (lf 155655) (lf 3424585) (lf 115459727441956) (lf 155655)) (node (lf 31338833174565) (lf 837748699420753936) (lf 31338833174565) (lf 31338833174565)) (node (lf 120960037978252) (lf 1135017069340753992) (lf 120960037978252) (lf 120960037978252)) (node (lf 140753663541480) (lf 14966997074) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13490004101) (lf 3482023) (lf 7748524317148222898218) (lf 13490004101)) (node (lf 133603213631667) (lf 131951865233448) (lf 133603213631667) (lf 133603213631667)) (node (lf 104576584825608357357895706) (lf 9150503900445091135552) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528440164409) (lf 882780299661443080) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 10805715085) (lf 123158389817440) (lf 115461069619256) (lf 10805715085)) (node (lf 8389140539) (lf 1080983767806247002) (lf 8389140539) (lf 8389140539)) (node (lf 942181) (lf 738665112055087112) (lf 942181) (lf 942181)) (node (lf 2105535) (lf 7305793435686459179020) (lf 2105535) (lf 2105535))) (node (node (lf 270359) (lf 927848738507571264) (lf 945866978328461386) (lf 270359)) (node (lf 57730333745223) (lf 963883575726948392) (lf 57730333745223) (lf 57730333745223)) (node (lf 108807751488355205487820872) (lf 1004410480183771174) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (node (lf 3326229) (lf 107758045659156) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1597579) (lf 3293523) (lf 1098968476817391652) (lf 1597579)) (node (lf 10994736874783047434250) (lf 981883684477681680) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 63228026216531) (lf 1135026964945403994) (lf 63228026216531) (lf 63228026216531)) (node (lf 16846315699) (lf 16376389748) (lf 16846315699) (lf 16846315699))) (node (node (lf 7453250302387237781643) (lf 3219847) (lf 990885383758381098) (lf 7453250302387237781643)) (node (lf 134152566751396) (lf 119858848301146) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332555817037) (lf 9150666030031676768320) (lf 53332555817037) (lf 53332555817037)) (node (lf 141303956283577) (lf 1044909887320686600) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 151734014066692) (lf 123158389325864) (lf 8117459212916736180292) (lf 151734014066692)) (node (lf 1153027620231119008) (lf 102266661453864) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925283) (lf 860285394758287372) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 909804097791148044) (lf 8658067521) (lf 8658067521))) (node (node (lf 1237135) (lf 1008916278633300040) (lf 884824) (lf 1237135)) (node (lf 110514207752328) (lf 864790096179101742) (lf 110514207752328) (lf 110514207752328)) (node (lf 1117020816129425608) (lf 1099000916034355242) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3457321) (lf 16375513108) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11074084997) (lf 3277149) (lf 9002893904764476096550) (lf 11074084997)) (node (lf 61026049810471) (lf 7896071233846752313360) (lf 61026049810471) (lf 61026049810471)) (node (lf 16443400389) (lf 7896107283534492270646) (lf 16443400389) (lf 16443400389)) (node (lf 139104664576181) (lf 8559919828922833928200) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 13758505101) (lf 98965710462992) (lf 111062620389426) (lf 13758505101)) (node (lf 9076653869361651925142) (lf 900825489059938368) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15101305037) (lf 9150593976835685220424) (lf 15101305037) (lf 15101305037)) (node (lf 16980599003) (lf 6789140486433576091660) (lf 16980599003) (lf 16980599003))) (node (node (lf 14429642887) (lf 109963243708488) (lf 990899676335767620) (lf 14429642887)) (node (lf 11953940559313576148996) (lf 1008906378532012072) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 16443580645) (lf 122607492284436) (lf 16443580645) (lf 16443580645)) (node (lf 17248821441) (lf 1044912086612508684) (lf 17248821441) (lf 17248821441))) (node (node (lf 12953329809) (lf 1117010366271782998) (lf 127550597431384) (lf 12953329809)) (node (lf 120410282221707) (lf 7896134300734210031662) (lf 120410282221707) (lf 120410282221707)) (node (lf 68727060930661) (lf 12819300408) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309875) (lf 765702102512386084) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208417415) (lf 3178857) (lf 91266713583654) (lf 11208417415)) (node (lf 16174817455) (lf 9298086833846011674640) (lf 16174817455) (lf 16174817455)) (node (lf 999917328870719638) (lf 8265006138411358617658) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8121147447) (lf 747672312182259720) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 10940022824) (lf 990889781804892210) (lf 11745222795)) (node (lf 12953526453) (lf 1135017067730141256) (lf 12953526453) (lf 12953526453)) (node (lf 1827035) (lf 8855446074954330406990) (lf 1827035) (lf 1827035)) (node (lf 141304224719069) (lf 765688909715030028) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 14698127515) (lf 1008913531129298998) (lf 127556637229126) (lf 14698127515)) (node (lf 98531217821732469624815622) (lf 1116998268757737512) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16040911047) (lf 882810541331480612) (lf 16040911047) (lf 16040911047)) (node (lf 3326217) (lf 11408850964) (lf 3326217) (lf 3326217))) (node (node (lf 1315106069256880132) (lf 85771570970640) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 51132458688525) (lf 1116994974249844794) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175194343) (lf 13288333382) (lf 16175194343) (lf 16175194343)) (node (lf 3440961) (lf 107763145932836) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 11006738468) (lf 77978150488493595035746308)) (node (lf 57728185999399) (lf 1008885487810969616) (lf 57728185999399) (lf 57728185999399)) (node (lf 12322848423038629232654) (lf 1008918478797406284) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 7852679251) (lf 14765514844) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885787659) (lf 3277173) (lf 111062083518506) (lf 2885787659)) (node (lf 8929061901273753084066) (lf 864786796436258862) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 138003542139083) (lf 9150512907644345892928) (lf 138003542139083) (lf 138003542139083)) (node (lf 66528305946681) (lf 8117459179931387346952) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1543675923) (lf 12079923235) (lf 12348915768) (lf 1543675923)) (node (lf 532543) (lf 1135030261869674592) (lf 532543) (lf 532543)) (node (lf 942187) (lf 1004411577682149384) (lf 942187) (lf 942187)) (node (lf 2056383) (lf 8117450174931155845132) (lf 2056383) (lf 2056383))) (node (node (lf 188431) (lf 1008911880586788928) (lf 111057922883658) (lf 188431)) (node (lf 48933166948361) (lf 1008923970718318632) (lf 48933166948361) (lf 48933166948361)) (node (lf 108807751488355205487591464) (lf 1004418176765280294) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3522847) (lf 13288128532) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1089541) (lf 3473751) (lf 7453286337776762372134) (lf 1089541)) (node (lf 15772016811) (lf 1135006071808557072) (lf 15772016811) (lf 15772016811)) (node (lf 12470404365078690807826) (lf 1117024661063794800) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 68727597867123) (lf 14966161496) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9887797105876965343236) (lf 3506557) (lf 101167015591986) (lf 9887797105876965343236)) (node (lf 30239992635415) (lf 138550545973372) (lf 30239992635415) (lf 30239992635415)) (node (lf 12839492374438441861196) (lf 8265060189303468556360) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 9445854497302812360888) (lf 990866692060708872) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 18522218500) (lf 136347495456808) (lf 8117477227315245695044) (lf 18522218500)) (node (lf 614467) (lf 113261777895464) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 12818939916) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8657969249) (lf 120955675049996) (lf 8657969249) (lf 8657969249))) (node (node (lf 8191210140627507527822) (lf 963882483530252364) (lf 134155183489116) (lf 8191210140627507527822)) (node (lf 127556839309448) (lf 1135006073821823022) (lf 127556839309448) (lf 127556839309448)) (node (lf 7449976939) (lf 891817741525762098) (lf 7449976939) (lf 7449976939)) (node (lf 3195179) (lf 127550597431316) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221798021) (lf 3408225) (lf 909818390100131878) (lf 13221798021)) (node (lf 11745452199) (lf 9150449830861283524624) (lf 11745452199) (lf 11745452199)) (node (lf 16376365266) (lf 8265060179407863906358) (lf 16376365266) (lf 16376365266)) (node (lf 139104933028021) (lf 747672307484491784) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 13758603405) (lf 878301992559493136) (lf 9002920932959310135346) (lf 13758603405)) (node (lf 35737953558569) (lf 981890282352754752) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709890863261) (lf 9298276015816687157320) (lf 123709890863261) (lf 123709890863261)) (node (lf 16846250203) (lf 90169349013516) (lf 16846250203) (lf 16846250203))) (node (node (lf 101165808402568) (lf 123157383241824) (lf 8560280149878373056580) (lf 101165808402568)) (node (lf 13490495621) (lf 900822184887795752) (lf 13490495621) (lf 13490495621)) (node (lf 16443547813) (lf 122609103093780) (lf 16443547813) (lf 16443547813)) (node (lf 3219847) (lf 882795691481792532) (lf 3219847) (lf 3219847))) (node (node (lf 319523) (lf 1008926176385433690) (lf 9003056064037875679324) (lf 319523)) (node (lf 129206509461643) (lf 9298276001523035996206) (lf 129206509461643) (lf 129206509461643)) (node (lf 13429788193594314408036) (lf 1004411581708681284) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3473719) (lf 801730899531415588) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1122313) (lf 3309929) (lf 97867943788586) (lf 1122313)) (node (lf 131954281660560) (lf 9150666003643397701648) (lf 131954281660560) (lf 131954281660560)) (node (lf 53332287348809) (lf 7600959383852160712768) (lf 53332287348809) (lf 53332287348809)) (node (lf 16712130803) (lf 93467615510536) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 100066498150454) (lf 107764488110136) (lf 13892968591)) (node (lf 1116998273120780468) (lf 1008918477186793548) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 12987084341976450695256) (lf 8265123247394833252438) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 140754468946140) (lf 7453286323483111211020) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 14698111115) (lf 918836589504331834) (lf 108858899628102) (lf 14698111115)) (node (lf 113812943986823) (lf 963880277192015912) (lf 113812943986823) (lf 113812943986823)) (node (lf 15503777959) (lf 1004413778584485924) (lf 15503777959) (lf 15503777959)) (node (lf 3293453) (lf 93465736462356) (lf 3293453) (lf 3293453))) (node (node (lf 1368103) (lf 864776900026302480) (lf 1368103) (lf 1368103)) (node (lf 59928551661581) (lf 963875885453852736) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943791) (lf 1044943978019749958) (lf 16040943791) (lf 16040943791)) (node (lf 3547567) (lf 882795694166409252) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1335429) (lf 3440975) (lf 9002956954059747770404) (lf 1335429)) (node (lf 57727112224777) (lf 810743600102359056) (lf 57727112224777) (lf 57727112224777)) (node (lf 113813078204559) (lf 1008919578309034062) (lf 113813078204559) (lf 113813078204559)) (node (lf 7718199347) (lf 15570821224) (lf 7718199347) (lf 7718199347))) (node (node (lf 10403029131) (lf 3375481) (lf 120957688315946) (lf 10403029131)) (node (lf 101716973740197) (lf 1116988375569465390) (lf 101716973740197) (lf 101716973740197)) (node (lf 120410684874907) (lf 8855401031261475225664) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445950812216) (lf 115457848393736) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 5570224147) (lf 105564055535656) (lf 1044936275599753272) (lf 5570224147)) (node (lf 1564859) (lf 98967723819048) (lf 1564859) (lf 1564859)) (node (lf 1990885) (lf 14966390792) (lf 1990885) (lf 1990885)) (node (lf 1958111) (lf 108861046964236) (lf 1958111) (lf 1958111))) (node (node (lf 1319063) (lf 1116998271643877440) (lf 1098989367538319434) (lf 1319063)) (node (lf 12101460469257547055112) (lf 1117012562409111592) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 136904835915977) (lf 860285396771553322) (lf 136904835915977) (lf 136904835915977)) (node (lf 3260709) (lf 945866977925742612) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630585349) (lf 3342681) (lf 101166210285606) (lf 4630585349)) (node (lf 129205167022219) (lf 7896026197850478526480) (lf 129205167022219) (lf 129205167022219)) (node (lf 16309215443) (lf 7379562420672666271798) (lf 16309215443) (lf 16309215443)) (node (lf 1675407239156768882) (lf 127556167499880) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 9731940491) (lf 3506559) (lf 7748515314347014651954) (lf 9731940491)) (node (lf 101717107957911) (lf 1116992773615976502) (lf 101717107957911) (lf 101717107957911)) (node (lf 15101305051) (lf 9298086864632337252424) (lf 15101305051) (lf 15101305051)) (node (lf 1153058410180968632) (lf 738667307118788620) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 5838921751) (lf 864786796906020910) (lf 115461874925636) (lf 5838921751)) (node (lf 1663171) (lf 131953475846184) (lf 1663171) (lf 1663171)) (node (lf 7047258181) (lf 1044940126306500620) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 945832894810177548) (lf 17249050865) (lf 17249050865))) (node (node (lf 6510092321) (lf 1117004870861127756) (lf 990907372917162066) (lf 6510092321)) (node (lf 50032947060747) (lf 8265006131814288850990) (lf 50032947060747) (lf 50032947060747)) (node (lf 16040943819) (lf 1004418177570586674) (lf 16040943819) (lf 16040943819)) (node (lf 3326251) (lf 7453232293481722200100) (lf 3326251) (lf 3326251)))) (node (node (node (lf 4764803079) (lf 3514795) (lf 115459861659686) (lf 4764803079)) (node (lf 16040452263) (lf 8855337954478412857360) (lf 16040452263) (lf 16040452263)) (node (lf 1761367) (lf 8855364996966898057270) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 7231862342004387381256) (lf 16980549861) (lf 16980549861))) (node (node (lf 1140973575) (lf 918823943845543952) (lf 127555295051826) (lf 1140973575)) (node (lf 1405158271937331240) (lf 1135012669683630144) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 16980353181) (lf 8265105227498765598796) (lf 16980353181) (lf 16980353181)) (node (lf 2072701) (lf 6789149493632830849036) (lf 2072701) (lf 2072701))) (node (node (lf 101165808402568) (lf 136351522775160) (lf 1098986069003436100) (lf 101165808402568)) (node (lf 1630279) (lf 1135009369000722472) (lf 1630279) (lf 1630279)) (node (lf 7449944167) (lf 127556167467028) (lf 7449944167) (lf 7449944167)) (node (lf 3293443) (lf 1044925280483049492) (lf 3293443) (lf 3293443))) (node (node (lf 1368227) (lf 1080987068958376032) (lf 1368227) (lf 1368227)) (node (lf 8634004080183119200394) (lf 963870387895713846) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13429788193594314358860) (lf 945863686705791044) (lf 13429788193594314358860) (lf 13429788193594314358860)) (node (lf 3277113) (lf 101166076067876) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9740061023700435124228) (lf 3260781) (lf 7305793452179133595690) (lf 9740061023700435124228)) (node (lf 11289920813158002606098) (lf 100066027552808) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12691900407449987498056) (lf 8855337980866691924032) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 16577880279) (lf 7231925392399170682888) (lf 16577880279) (lf 16577880279))) (node (node (lf 10035172900632860393480) (lf 109964250284104) (lf 882806689282687032) (lf 10035172900632860393480)) (node (lf 138001260109995) (lf 1080977170736480334) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450662432) (lf 9298276023513268551766) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056879) (lf 801717706734059532) (lf 1056879) (lf 1056879))) (node (node (lf 121506840682637) (lf 1008913531397734458) (lf 9003056051943247773766) (lf 121506840682637)) (node (lf 7896134315035445444742) (lf 1135017065582231592) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 62129454243881) (lf 1004418176631062564) (lf 62129454243881) (lf 62129454243881)) (node (lf 3457297) (lf 11945787412) (lf 3457297) (lf 3457297))) (node (node (lf 88859811120682653817520134) (lf 963856091828633616) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 121509793849541) (lf 1116998272784728128) (lf 121509793849541) (lf 121509793849541)) (node (lf 8855513644349823500462) (lf 13556768842) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260741) (lf 891802892078989348) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 155653) (lf 3260743) (lf 7748542328248197529636) (lf 155653)) (node (lf 1035927981531652258) (lf 1134992877669023760) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 112713499443340) (lf 1008916279774150728) (lf 112713499443340) (lf 112713499443340)) (node (lf 1657395039200706664) (lf 14093533247) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 9731907719) (lf 3408241) (lf 882798992701292586) (lf 9731907719)) (node (lf 102816485367955) (lf 117658213859368) (lf 102816485367955) (lf 102816485367955)) (node (lf 67626206978123) (lf 8043699256020504772672) (lf 67626206978123) (lf 67626206978123)) (node (lf 9150697582724241866934) (lf 101164197019656) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9731956877) (lf 117660831678550) (lf 909828285704781880) (lf 9731956877)) (node (lf 1126004372998078618) (lf 1117010365802020950) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 140752589668512) (lf 9298276029010826690656) (lf 140752589668512) (lf 140752589668512)) (node (lf 2105591) (lf 8117396131735627300876) (lf 2105591) (lf 2105591))) (node (node (lf 120956816408716) (lf 918839888039215168) (lf 127556905664586) (lf 120956816408716)) (node (lf 48933166964805) (lf 1080976068271767592) (lf 48933166964805) (lf 48933166964805)) (node (lf 66528037642281) (lf 122606553235492) (lf 66528037642281) (lf 66528037642281)) (node (lf 3227925) (lf 1044936275599491092) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1597575) (lf 3195219) (lf 8560280132286187012132) (lf 1597575)) (node (lf 10920940896786378424328) (lf 918833289694380048) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 1071978770998018190) (lf 1135024765922148438) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16577880275) (lf 1826924) (lf 16577880275) (lf 16577880275))) (node (node (lf 11476885643) (lf 3506553) (lf 1044928579018358826) (lf 11476885643)) (node (lf 1098979476296319140) (lf 112162266906700) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9224371956933029609626) (lf 8855446067257749012544) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 136905775554745) (lf 134149546344456) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 14161240211) (lf 117660831105064) (lf 9003056044246666379320) (lf 14161240211)) (node (lf 12953526433) (lf 1116988373152940072) (lf 12953526433) (lf 12953526433)) (node (lf 1892547) (lf 105012755857420) (lf 1892547) (lf 1892547)) (node (lf 8658067577) (lf 909804096448970764) (lf 8658067577) (lf 8658067577))) (node (node (lf 1269903) (lf 918844288233209928) (lf 134154512400466) (lf 1269903)) (node (lf 128106595147913) (lf 1117024657037197352) (lf 128106595147913) (lf 128106595147913)) (node (lf 9150666052579048063176) (lf 1044940128319766570) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3227943) (lf 14764703764) (lf 3227943) (lf 3227943)))) (node (node (node (lf 4630683653) (lf 3539291) (lf 8117450189224807006246) (lf 4630683653)) (node (lf 1351821) (lf 7379562399781945344016) (lf 1351821) (lf 1351821)) (node (lf 8929206034056095482002) (lf 8265006136212335362102) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16712114419) (lf 6124949611188743929864) (lf 16712114419) (lf 16712114419))) (node (node (lf 9731940485) (lf 107212853870608) (lf 8560181060790966075442) (lf 9731940485)) (node (lf 135801968418983) (lf 1080966175620202554) (lf 135801968418983) (lf 135801968418983)) (node (lf 139103053766861) (lf 8855419050058031251528) (lf 139103053766861) (lf 139103053766861)) (node (lf 8255135803) (lf 76973061865484) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159251) (lf 100067639058486) (lf 134153572876356) (lf 12282159251)) (node (lf 11953940561512800755778) (lf 900819985864507432) (lf 11953940561512800755778) (lf 11953940561512800755778)) (node (lf 7852564549) (lf 122606686879764) (lf 7852564549) (lf 7852564549)) (node (lf 17249018049) (lf 8560280119092047478796) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319057) (lf 1008923975214694486) (lf 1044956066809086040) (lf 1319057)) (node (lf 129206509478091) (lf 9150485876150976970798) (lf 129206509478091) (lf 129206509478091)) (node (lf 1126030764498567338) (lf 1099000916571226162) (lf 1126030764498567338) (lf 1126030764498567338)) (node (lf 3162419) (lf 9002758795676143108132) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13355786375) (lf 3260771) (lf 134151559610406) (lf 13355786375)) (node (lf 1581231) (lf 8855355968876922372112) (lf 1581231) (lf 1581231)) (node (lf 103367511432038939215052822) (lf 9150593966940080570422) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2023543) (lf 738665112927502344) (lf 2023543) (lf 2023543))) (node (node (lf 9731956871) (lf 1116982327450206224) (lf 990889780731117618) (lf 9731956871)) (node (lf 12953526455) (lf 1008916278163537992) (lf 12953526455) (lf 12953526455)) (node (lf 778327) (lf 9150593979034708475980) (lf 778327) (lf 778327)) (node (lf 8389501021) (lf 7231889365801174908940) (lf 8389501021) (lf 8389501021))) (node (node (lf 10537361555) (lf 878307492667850806) (lf 115462009143366) (lf 10537361555)) (node (lf 98531217821735768226848834) (lf 981890277923356712) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16577798375) (lf 860280998322323492) (lf 16577798375) (lf 16577798375)) (node (lf 3227913) (lf 91266713174036) (lf 3227913) (lf 3227913))) (node (node (lf 1315106069458231330) (lf 1117024662070427760) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 59928551710789) (lf 918836590645182522) (lf 59928551710789) (lf 59928551710789)) (node (lf 7584210991) (lf 1099000917779185732) (lf 7584210991) (lf 7584210991)) (node (lf 3350935) (lf 9002839860469435924516) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 155659) (lf 3457353) (lf 11006574628) (lf 155659)) (node (lf 22542605918217) (lf 864770297587630096) (lf 22542605918217) (lf 22542605918217)) (node (lf 1695823) (lf 927853685504589900) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 1564760) (lf 1990771) (lf 1990771))) (node (node (lf 13490069641) (lf 3506545) (lf 8560181056392919564330) (lf 13490069641)) (node (lf 133602945163411) (lf 136349911810088) (lf 133602945163411) (lf 133602945163411)) (node (lf 121510733439179) (lf 9298077853035035983936) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926621122649) (lf 8117450172732132589576) (lf 70926621122649) (lf 70926621122649))) (node (node (lf 10805715081) (lf 131952335356016) (lf 12348751928) (lf 10805715081)) (node (lf 21206925370) (lf 1117012564825276506) (lf 21206925370) (lf 21206925370)) (node (lf 827427) (lf 1004393985495842824) (lf 827427) (lf 827427)) (node (lf 2056439) (lf 7453367388276404027404) (lf 2056439) (lf 2056439))) (node (node (lf 270351) (lf 963877535526600768) (lf 945866979670638666) (lf 270351)) (node (lf 48933166964745) (lf 1008919572671741992) (lf 48933166964745) (lf 48933166964745)) (node (lf 108807751488355205487820840) (lf 1004411579695415334) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3359007) (lf 1044942872669356052) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1335443) (lf 3342675) (lf 7231889380094826070054) (lf 1335443)) (node (lf 10994736881380117200906) (lf 1008905282241953808) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 50033618214931) (lf 1080987067951743072) (lf 50033618214931) (lf 50033618214931)) (node (lf 16309182643) (lf 115461539594322) (lf 16309182643) (lf 16309182643))) (node (node (lf 1155085) (lf 3375485) (lf 1044928579286925354) (lf 1155085)) (node (lf 134152768102564) (lf 123157383184480) (lf 134152768102564) (lf 134152768102564)) (node (lf 68725987057755) (lf 9298239982621621616704) (lf 68725987057755) (lf 68725987057755)) (node (lf 136905641238713) (lf 74774039166984) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 18522218514) (lf 131952334995496) (lf 891820485607211076) (lf 18522218514)) (node (lf 1597507) (lf 105565196386344) (lf 1597507) (lf 1597507)) (node (lf 1990851) (lf 860288693293219852) (lf 1990851) (lf 1990851)) (node (lf 8658034801) (lf 9002920912068589207564) (lf 8658034801) (lf 8658034801))) (node (node (lf 1564823) (lf 1008916280780783688) (lf 16375513176) (lf 1564823)) (node (lf 1044945627757707400) (lf 918833291707645998) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117024664621465800) (lf 860288695843356722) (lf 1117024664621465800) (lf 1117024664621465800)) (node (lf 3506473) (lf 120952453791764) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13221568645) (lf 3293533) (lf 108862791794726) (lf 13221568645)) (node (lf 11142328850567594852390) (lf 8043645186436697161744) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 16443482309) (lf 9150485880549023481910) (lf 16443482309) (lf 16443482309)) (node (lf 16443662517) (lf 630578721870413832) (lf 16443662517) (lf 16443662517))) (node (node (lf 10537246853) (lf 98966986424336) (lf 7748542335944778924082) (lf 10537246853)) (node (lf 9076653869361651826838) (lf 918839887569453120) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 16980386013) (lf 9298167929425630068808) (lf 16980386013) (lf 16980386013)) (node (lf 16980598971) (lf 7231862344203410636812) (lf 16980598971) (lf 16980598971))) (node (node (lf 14429905047) (lf 109964250480712) (lf 1044942872669519940) (lf 14429905047)) (node (lf 11953940561512599404548) (lf 1080963973643681832) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15638241477) (lf 107764957872148) (lf 15638241477) (lf 15638241477)) (node (lf 9482761497348356702400) (lf 9003056020057410568204) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 15100813457) (lf 1117010368419266646) (lf 1099005860212703320) (lf 15100813457)) (node (lf 129206375243915) (lf 9150548926545760272430) (lf 129206375243915) (lf 129206375243915)) (node (lf 68727060930637) (lf 12348809272) (lf 68727060930637) (lf 68727060930637)) (node (lf 3326259) (lf 7453286336677250744356) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355901063) (lf 3211625) (lf 1044926380263669798) (lf 13355901063)) (node (lf 1581201) (lf 9298122862643030704144) (lf 1581201) (lf 1581201)) (node (lf 1108007568553951382) (lf 8855337977568157040698) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986896951) (lf 9002758780282980319240) (lf 7986896951) (lf 7986896951))) (node (node (lf 13892706443) (lf 95668451639342) (lf 1044932977333436466) (lf 13892706443)) (node (lf 136902151184565) (lf 927853683893977164) (lf 136902151184565) (lf 136902151184565)) (node (lf 1827031) (lf 9150593980134220103758) (lf 1827031) (lf 1827031)) (node (lf 1153060609606975708) (lf 9002776796880513089548) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 12550627475) (lf 1080963977066709046) (lf 13288439878) (lf 12550627475)) (node (lf 98531217821735768159698950) (lf 1135012667535654952) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040911015) (lf 1004410480049553444) (lf 16040911015) (lf 16040911015)) (node (lf 3178765) (lf 945849385739436052) (lf 3178765) (lf 3178765))) (node (node (lf 12148056197) (lf 98966516662288) (lf 12148056197) (lf 12148056197)) (node (lf 59928551710733) (lf 900825490670551104) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175194319) (lf 14966898758) (lf 16175194319) (lf 16175194319)) (node (lf 3473729) (lf 882795692824231972) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1106053) (lf 3391821) (lf 134151425392676) (lf 1106053)) (node (lf 57727112241161) (lf 1080943082922639376) (lf 57727112241161) (lf 57727112241161)) (node (lf 12322920488879339945998) (lf 1080976072835465292) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7852679219) (lf 14764728412) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033271307) (lf 3309941) (lf 7748542331546732412970) (lf 5033271307)) (node (lf 8929043885775664726162) (lf 900815593455288366) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 121510733373595) (lf 9298086860234290741312) (lf 121510733373595) (lf 121510733373595)) (node (lf 66527500640313) (lf 891787500258377736) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1812111379) (lf 12080930856) (lf 134152767569976) (lf 1812111379)) (node (lf 516151) (lf 1117024659453182064) (lf 516151) (lf 516151)) (node (lf 106994141370981130044981282) (lf 1004413776705437704) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2023663) (lf 8560172032700990390284) (lf 2023663) (lf 2023663))) (node (node (lf 516119) (lf 1008913531800387648) (lf 1098989367538155594) (lf 516119)) (node (lf 57729259970569) (lf 1117010363385823272) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205353373736) (lf 122606687289382) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3178789) (lf 945864778902454292) (lf 3178789) (lf 3178789)))) (node (node (node (lf 872488965) (lf 3178841) (lf 97867675353126) (lf 872488965)) (node (lf 12550758539) (lf 7084369458605781860368) (lf 12550758539) (lf 12550758539)) (node (lf 12470512451469747699730) (lf 1135039059573309552) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 68727597867109) (lf 134155384815704) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1207006482650996746) (lf 3359103) (lf 7305793456577180106802) (lf 1207006482650996746)) (node (lf 93696104730989123407855638) (lf 864791194482769974) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1567305453124927564) (lf 8855355999663247949896) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 1153058410315284664) (lf 1044909887589253128) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1237015) (lf 138549404860456) (lf 8560199085085080240196) (lf 1237015)) (node (lf 680003) (lf 117659824472104) (lf 680003) (lf 680003)) (node (lf 1876069) (lf 9396019212) (lf 1876069) (lf 1876069)) (node (lf 8657969217) (lf 127552744914956) (lf 8657969217) (lf 8657969217))) (node (node (lf 1318945) (lf 1008918477656555596) (lf 15570141288) (lf 1318945)) (node (lf 1663051) (lf 9297996778346138517550) (lf 1663051) (lf 1663051)) (node (lf 7315742795) (lf 1004411580500721714) (lf 7315742795) (lf 7315742795)) (node (lf 3244331) (lf 134148204101652) (lf 3244331) (lf 3244331)))) (node (node (node (lf 882795696314450053) (lf 3440993) (lf 8117477210822571278374) (lf 882795696314450053)) (node (lf 11745452175) (lf 9298023783451228373008) (lf 11745452175) (lf 11745452175)) (node (lf 16376283332) (lf 8855355989767643299894) (lf 16376283332) (lf 16376283332)) (node (lf 16712114405) (lf 9126969352) (lf 16712114405) (lf 16712114405))) (node (node (lf 7526974222789667537028) (lf 837759150552727568) (lf 115460666966066) (lf 7526974222789667537028)) (node (lf 66524816023607) (lf 1008911880117026880) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218653) (lf 7896134317226884448332) (lf 139103322218653) (lf 139103322218653)) (node (lf 16846250171) (lf 738667310608580620) (lf 16846250171) (lf 16846250171))) (node (node (lf 10738647176) (lf 123158390014048) (lf 990899677409542212) (lf 10738647176)) (node (lf 15369609413) (lf 918836583665713192) (lf 15369609413) (lf 15369609413)) (node (lf 15369543845) (lf 1564692) (lf 15369543845) (lf 15369543845)) (node (lf 3227907) (lf 11006148628) (lf 3227907) (lf 3227907))) (node (node (lf 352291) (lf 1080983768276009050) (lf 1099005860212736104) (lf 352291)) (node (lf 129207314768011) (lf 837769598329110582) (lf 129207314768011) (lf 129207314768011)) (node (lf 13429734148749317144652) (lf 13154902084) (lf 13429734148749317144652) (lf 13429734148749317144652)) (node (lf 3506487) (lf 8117369123332002562084) (lf 3506487) (lf 3506487)))) (node (node (node (lf 22541129293831) (lf 3178861) (lf 801734199408476202) (lf 22541129293831)) (node (lf 1466419) (lf 9298239956233342550032) (lf 1466419) (lf 1466419)) (node (lf 66526963769431) (lf 7896107289032050409536) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130791) (lf 8560054936911655288840) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842263877932630150) (lf 102265521406010) (lf 882806687940509752) (lf 7600842263877932630150)) (node (lf 1531963) (lf 1080976071224852556) (lf 1531963) (lf 1531963)) (node (lf 12986944728738600517664) (lf 9150566962934502342742) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 139105000128732) (lf 97865930522636) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 14698373275) (lf 927843788759089210) (lf 8560280150977884684358) (lf 14698373275)) (node (lf 127008023060679) (lf 981894675969933352) (lf 127008023060679) (lf 127008023060679)) (node (lf 9076870068535266164902) (lf 12819136548) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3326221) (lf 882803388063301652) (lf 3326221) (lf 3326221))) (node (node (lf 30239724216359) (lf 900805697045331984) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468941) (lf 981890283963367488) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040911055) (lf 122608834936902) (lf 16040911055) (lf 16040911055)) (node (lf 3178821) (lf 9002893903664964468772) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1597573) (lf 3457359) (lf 990882084149723172) (lf 1597573)) (node (lf 57728185999369) (lf 7084333429808762830864) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532684431) (lf 1117005969366122574) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577896691) (lf 15570108511) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476770955) (lf 3408249) (lf 127554758180906) (lf 11476770955)) (node (lf 134702591025331) (lf 100067639001142) (lf 134702591025331) (lf 134702591025331)) (node (lf 138003407855771) (lf 9150548936441364922432) (lf 138003407855771) (lf 138003407855771)) (node (lf 113643491687329514818043960) (lf 9127526408) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 5570453523) (lf 107215269134376) (lf 101162318233656) (lf 5570453523)) (node (lf 1564855) (lf 819750793317302312) (lf 1564855) (lf 1564855)) (node (lf 1876163) (lf 945860934235734024) (lf 1876163) (lf 1876163)) (node (lf 1958079) (lf 891789697939456012) (lf 1958079) (lf 1958079))) (node (node (lf 1319055) (lf 1116999922857476160) (lf 14093582418) (lf 1319055)) (node (lf 12101532535098123534344) (lf 1135026961187029032) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 136905372803301) (lf 860288695306485802) (lf 136905372803301) (lf 136905372803301)) (node (lf 3309861) (lf 111056580591636) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1409392645) (lf 3359067) (lf 828753596807315494) (lf 1409392645)) (node (lf 8633913991695749628042) (lf 8855256889685120040976) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14430134419) (lf 7527136373262611120182) (lf 14430134419) (lf 14430134419)) (node (lf 1675405039932162148) (lf 1099005865245966440) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 112709673787531) (lf 3539327) (lf 882803389405626418) (lf 112709673787531)) (node (lf 135802102669491) (lf 1135007172125491254) (lf 135802102669491) (lf 135802102669491)) (node (lf 123709890977949) (lf 8043744296414825070664) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056315) (lf 801717702841499660) (lf 2056315) (lf 2056315))) (node (node (lf 1237139) (lf 878307492130979886) (lf 13154058308) (lf 1237139)) (node (lf 1728707) (lf 136351522422824) (lf 1728707) (lf 1728707)) (node (lf 7047258149) (lf 105012756578316) (lf 7047258149) (lf 7047258149)) (node (lf 17249050849) (lf 990868890010189836) (lf 17249050849) (lf 17249050849))) (node (node (lf 1319069) (lf 1135019267223158860) (lf 1044950569250914386) (lf 1319069)) (node (lf 99740291233317385855918146) (lf 9150449847353957941294) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 16040943787) (lf 122607492595762) (lf 16040943787) (lf 16040943787)) (node (lf 3359023) (lf 91270471270436) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3539297) (lf 11140792358) (lf 4765048839)) (node (lf 16040452239) (lf 9150485859658302554128) (lf 16040452239) (lf 16040452239)) (node (lf 48934106587207) (lf 9150512902146787754038) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664461493) (lf 7305649318299359805448) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3154255887) (lf 927831143100301328) (lf 11946262578) (lf 3154255887)) (node (lf 1405189058262908968) (lf 918844285615964232) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 139103053652125) (lf 8855401037858544992332) (lf 139103053652125) (lf 139103053652125)) (node (lf 70926889558125) (lf 7231871351402665394188) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12349341832) (lf 136352529547384) (lf 111063962566726) (lf 12349341832)) (node (lf 47834058006599) (lf 900825483422728232) (lf 47834058006599) (lf 47834058006599)) (node (lf 7047274567) (lf 12818677780) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 882796790993436692) (lf 3326211) (lf 3326211))) (node (node (lf 1400995) (lf 1117015863829921888) (lf 1400995) (lf 1400995)) (node (lf 8634058123378647646346) (lf 1008906384169500726) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1957999) (lf 122608700555332) (lf 1957999) (lf 1957999)) (node (lf 3178813) (lf 828752497295687716) (lf 3178813) (lf 3178813)))) (node (node (node (lf 9740205138888510980100) (lf 3309933) (lf 7453367404769078444074) (lf 9740205138888510980100)) (node (lf 11289920815357025861650) (lf 102265050841128) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1549291054346977352) (lf 9150485886046581620800) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 16577880247) (lf 7305712368694143107080) (lf 16577880247) (lf 16577880247))) (node (node (lf 1224988445433233416) (lf 112161126056012) (lf 9002893914660080746552) (lf 1224988445433233416)) (node (lf 138001260109979) (lf 1117005967755509838) (lf 138001260109979) (lf 138001260109979)) (node (lf 140752589668572) (lf 9150593986731289870426) (lf 140752589668572) (lf 140752589668572)) (node (lf 1007727) (lf 7231952416195958210572) (lf 1007727) (lf 1007727))) (node (node (lf 87971467575436) (lf 1080966176089964602) (lf 1098987168515063878) (lf 87971467575436)) (node (lf 8486430125394151096454) (lf 927853678659469352) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 66527500755017) (lf 122606553071652) (lf 66527500755017) (lf 66527500755017)) (node (lf 3490065) (lf 97862440861716) (lf 3490065) (lf 3490065))) (node (node (lf 100617059360903) (lf 981870490338148368) (lf 100617059360903) (lf 100617059360903)) (node (lf 112713566560397) (lf 1135012671294242880) (lf 112713566560397) (lf 112713566560397)) (node (lf 1974385) (lf 14966931530) (lf 1974385) (lf 1974385)) (node (lf 3293509) (lf 8560181053094384680996) (lf 3293509) (lf 3293509)))))) (node (node (node (node (node (lf 286725) (lf 3293511) (lf 909817290588504100) (lf 286725)) (node (lf 1035923583015338118) (lf 98965710503952) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120960038027404) (lf 1080973873812209736) (lf 120960038027404) (lf 120960038027404)) (node (lf 16175194345) (lf 14094426194) (lf 16175194345) (lf 16175194345))) (node (node (lf 13490004103) (lf 3441009) (lf 9002893906963499352106) (lf 13490004103)) (node (lf 133603213615283) (lf 119857237147688) (lf 133603213615283) (lf 133603213615283)) (node (lf 51133398212635) (lf 8265060184905422045248) (lf 51133398212635) (lf 51133398212635)) (node (lf 2039929) (lf 828737104132898824) (lf 2039929) (lf 2039929))) (node (node (lf 9731956873) (lf 119857707450458) (lf 8117477220718175928376) (lf 9731956873)) (node (lf 1126004372998013082) (lf 1135024764311535702) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 843877) (lf 9298276037806919712880) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 8560117989505461846028) (lf 2105583) (lf 2105583))) (node (node (lf 120957017759884) (lf 918841539252813888) (lf 13556875338) (lf 120957017759884)) (node (lf 57729259987013) (lf 1117004865827602472) (lf 57729259987013) (lf 57729259987013)) (node (lf 62129453998121) (lf 1098983323445657636) (lf 62129453998121) (lf 62129453998121)) (node (lf 3277077) (lf 909834881834975252) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1204363) (lf 3227987) (lf 1044925280752042020) (lf 1204363)) (node (lf 1400875) (lf 927840488949137424) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 1008926175378800730) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577880243) (lf 16376127604) (lf 16577880243) (lf 16577880243))) (node (node (lf 13624369291) (lf 3539321) (lf 93465736839210) (lf 13624369291)) (node (lf 134152768102578) (lf 113261778534478) (lf 134152768102578) (lf 134152768102578)) (node (lf 9224371956382669815962) (lf 9150593972437638709312) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 136905775456441) (lf 945830695786921992) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14161436819) (lf 119857706909736) (lf 1098979471933669432) (lf 14161436819)) (node (lf 17248559289) (lf 1135002771930857512) (lf 17248559289) (lf 17248559289)) (node (lf 1892515) (lf 860277698176778252) (lf 1892515) (lf 1892515)) (node (lf 8658067569) (lf 8117477196528920117260) (lf 8658067569) (lf 8658067569))) (node (node (lf 1564827) (lf 963880282359513160) (lf 14764703832) (lf 1564827)) (node (lf 128106595131529) (lf 1135039055815114792) (lf 128106595131529) (lf 128106595131529)) (node (lf 1117024664621465828) (lf 122606955888682) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3375401) (lf 15570108436) (lf 3375401) (lf 3375401)))) (node (node (node (lf 4630814725) (lf 3178845) (lf 8560172046994641551398) (lf 4630814725)) (node (lf 11409850508) (lf 7527136352371890192400) (lf 11409850508) (lf 11409850508)) (node (lf 14832787653) (lf 8855301946572114755638) (lf 14832787653) (lf 14832787653)) (node (lf 136905641320629) (lf 6272523563778688778248) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10537279629) (lf 89619861667856) (lf 891810590002561074) (lf 10537279629)) (node (lf 7010591510958326464662) (lf 1116994972639232058) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510733389981) (lf 9150566955237920948296) (lf 121510733389981) (lf 121510733389981)) (node (lf 16980599027) (lf 1098955282677137420) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642899) (lf 107214867431482) (lf 945863679793578052) (lf 14429642899)) (node (lf 11953832472922519257092) (lf 918834384642424872) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 7852564517) (lf 122606955347988) (lf 7852564517) (lf 7852564517)) (node (lf 17248952545) (lf 990868891083964428) (lf 17248952545) (lf 17248952545))) (node (node (lf 1581217) (lf 1008923977362178134) (lf 120953527566424) (lf 1581217)) (node (lf 113813212455051) (lf 9298059828740921819182) (lf 113813212455051) (lf 113813212455051)) (node (lf 68727060930667) (lf 882810542673657912) (lf 68727060930667) (lf 68727060930667)) (node (lf 3227955) (lf 6567806592340562624548) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208351879) (lf 3309923) (lf 990883183661350950) (lf 11208351879)) (node (lf 1433745) (lf 9150503874056812068880) (lf 1433745) (lf 1433745)) (node (lf 135804116164807) (lf 9298167919530025418806) (lf 135804116164807) (lf 135804116164807)) (node (lf 8121147507) (lf 9002749773083725561864) (lf 8121147507) (lf 8121147507))) (node (node (lf 11745239183) (lf 1116999919636250640) (lf 1044932977064869938) (lf 11745239183)) (node (lf 136902151184567) (lf 1080973872201597000) (lf 136902151184567) (lf 136902151184567)) (node (lf 778319) (lf 9150666036628746534988) (lf 778319) (lf 778319)) (node (lf 114852675792889672658419804) (lf 93467883945996) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 10537361547) (lf 927841589735833654) (lf 13288276038) (lf 10537361547)) (node (lf 98530627489893313900199942) (lf 1008911876090232872) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15638257863) (lf 1004396186398179364) (lf 15638257863) (lf 15638257863)) (node (lf 3260681) (lf 801734195516096532) (lf 3260681) (lf 3260681))) (node (node (lf 10773348921001831055364) (lf 1135039058432458864) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 42336231399437) (lf 1008908583192756282) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449731119) (lf 1004413780866187334) (lf 7449731119) (lf 7449731119)) (node (lf 3375425) (lf 7305793448880598712356) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 120957285662756) (lf 548875)) (node (lf 57727112241189) (lf 900799095143464976) (lf 57727112241189) (lf 57727112241189)) (node (lf 61028197556295) (lf 963882482523619404) (lf 61028197556295) (lf 61028197556295)) (node (lf 7986913395) (lf 778328) (lf 7986913395) (lf 7986913395))) (node (node (lf 900799099506311300) (lf 3539313) (lf 891806191956049962) (lf 900799099506311300)) (node (lf 133603213598867) (lf 138548935098408) (lf 133603213598867) (lf 133603213598867)) (node (lf 138003542139091) (lf 7896134310629814681664) (lf 138003542139091) (lf 138003542139091)) (node (lf 66528306077785) (lf 882780301003620360) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 720655664502898824) (lf 136352529350776) (lf 120958627840056) (lf 720655664502898824)) (node (lf 21207416890) (lf 1135026963334791258) (lf 21207416890) (lf 21207416890)) (node (lf 876647) (lf 860280996443275272) (lf 876647) (lf 876647)) (node (lf 2056431) (lf 107761535320076) (lf 2056431) (lf 2056431))) (node (node (lf 221207) (lf 981890282822516800) (lf 9002956974950468698186) (lf 221207)) (node (lf 57729259986953) (lf 1117005965339246632) (lf 57729259986953) (lf 57729259986953)) (node (lf 108807456308923179341512744) (lf 12819152934) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3473695) (lf 107759387836436) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1597587) (lf 3359063) (lf 7453250308979743342630) (lf 1597587)) (node (lf 12550791339) (lf 1080962876280012816) (lf 12550791339) (lf 12550791339)) (node (lf 63227757748243) (lf 1117015864970772576) (lf 63227757748243) (lf 63227757748243)) (node (lf 9224480056519836713138) (lf 122609640243282) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 42332338626571) (lf 3391869) (lf 9003056036550084984874) (lf 42332338626571)) (node (lf 1499191) (lf 131953476206704) (lf 1499191) (lf 1499191)) (node (lf 68725718605901) (lf 7600977402648716738632) (lf 68725718605901) (lf 68725718605901)) (node (lf 141303956185273) (lf 1098953083654438920) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 151734014066692) (lf 136347495235619) (lf 9002902928456405270596) (lf 151734014066692)) (node (lf 565315) (lf 109963242962984) (lf 565315) (lf 565315)) (node (lf 1990819) (lf 882810539720867852) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 115458116829196) (lf 8658034785) (lf 8658034785))) (node (node (lf 1826967) (lf 1117002669690388552) (lf 127558113624156) (lf 1826967)) (node (lf 1044945627757707400) (lf 1008905284255219758) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 1117024664621449416) (lf 882810542271004722) (lf 1117024664621449416) (lf 1117024664621449416)) (node (lf 3522857) (lf 127550328864788) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11074117765) (lf 3318163) (lf 111061815083046) (lf 11074117765)) (node (lf 11142328850567594852366) (lf 8265006115321614434320) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 134155184259268) (lf 9298059833138968330294) (lf 134155184259268) (lf 134155184259268)) (node (lf 139104933028069) (lf 9002641686692668473352) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 112710479093893) (lf 98965710725136) (lf 909824987169898546) (lf 112710479093893)) (node (lf 9076653868811560468630) (lf 927847086824210496) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101304989) (lf 9150666034429723279432) (lf 15101304989) (lf 15101304989)) (node (lf 16846315739) (lf 7305649320498383061004) (lf 16846315739) (lf 16846315739))) (node (node (lf 12416376969) (lf 113261778591822) (lf 107759388000324) (lf 12416376969)) (node (lf 13758963909) (lf 1135007169977434152) (lf 13758963909) (lf 13758963909)) (node (lf 15638241445) (lf 122608700391444) (lf 15638241445) (lf 15638241445)) (node (lf 3162371) (lf 1098955282677858316) (lf 3162371) (lf 3162371))) (node (node (lf 15101075617) (lf 1135024766928781398) (lf 134148204101720) (lf 15101075617)) (node (lf 129207314800843) (lf 9298167915131978907694) (lf 129207314800843) (lf 129207314800843)) (node (lf 68726792429645) (lf 14966784056) (lf 68726792429645) (lf 68726792429645)) (node (lf 3359031) (lf 97867541135396) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13356032135) (lf 3228009) (lf 9003056034351061729318) (lf 13356032135)) (node (lf 1974465) (lf 8855446040869469945872) (lf 1974465) (lf 1974465)) (node (lf 1108007568553853078) (lf 9150593969139103825978) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986798679) (lf 7231889363602151653384) (lf 7986798679) (lf 7986798679))) (node (node (lf 11745222791) (lf 12080930972) (lf 1098976173398786098) (lf 11745222791)) (node (lf 16711622837) (lf 963882480913006668) (lf 16711622837) (lf 16711622837)) (node (lf 1827023) (lf 9298167932724164952142) (lf 1827023) (lf 1827023)) (node (lf 140754468946164) (lf 7231925394598193938444) (lf 140754468946164) (lf 140754468946164))) (node (node (lf 14698111123) (lf 864793393975787578) (lf 134153707094086) (lf 14698111123)) (node (lf 118211393167559) (lf 918844280247222312) (lf 118211393167559) (lf 118211393167559)) (node (lf 16577781959) (lf 1004411579561197604) (lf 16577781959) (lf 16577781959)) (node (lf 3244301) (lf 93464394285076) (lf 3244301) (lf 3244301))) (node (node (lf 15369412773) (lf 819740903752515600) (lf 15369412773) (lf 15369412773)) (node (lf 59929625468997) (lf 918839889180065856) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175194287) (lf 1004418178912763974) (lf 16175194287) (lf 16175194287)) (node (lf 3506497) (lf 8117450188125295378468) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1138821) (lf 3359055) (lf 945846087607533604) (lf 1138821)) (node (lf 31338833158153) (lf 1116971880478474256) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920488879339913230) (lf 1117004869854494796) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7986896979) (lf 14967079004) (lf 7986896979) (lf 7986896979))) (node (node (lf 5033517067) (lf 3342709) (lf 9002920928561263624234) (lf 5033517067)) (node (lf 8929061900174174208146) (lf 918829991964803118) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 138003542139035) (lf 8043744292016778559552) (lf 138003542139035) (lf 138003542139035)) (node (lf 113643749955258445950943320) (lf 111059801817096) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 3422724115) (lf 12080144424) (lf 945857082723811384) (lf 3422724115)) (node (lf 516143) (lf 1135039057962696816) (lf 516143) (lf 516143)) (node (lf 1892581) (lf 12818907144) (lf 1892581) (lf 1892581)) (node (lf 2023647) (lf 882782500026875916) (lf 2023647) (lf 2023647))) (node (node (lf 86441664369572614215221262) (lf 1080969474624847936) (lf 990902975944425546) (lf 86441664369572614215221262)) (node (lf 57730333745161) (lf 1135024762163740712) (lf 57730333745161) (lf 57730333745161)) (node (lf 136905372803303) (lf 122606687453222) (lf 136905372803303) (lf 136905372803303)) (node (lf 3195173) (lf 108858899480596) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409359877) (lf 3211609) (lf 8117369124431514189862) (lf 1409359877)) (node (lf 15772115115) (lf 7527091316375616405520) (lf 15772115115) (lf 15772115115)) (node (lf 12470512453668770955282) (lf 1135043457619820664) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 13724936103172250681444) (lf 1044956072647655516) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1207006482449645572) (lf 3383707) (lf 7453367409167124955186) (lf 1207006482449645572)) (node (lf 93696104730989123407757334) (lf 918834390011314230) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1567320846287716428) (lf 9150503904843137646664) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 1121531563521933496) (lf 9003056017858387312648) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 3691175955) (lf 98967724777518) (lf 909834884116725828) (lf 3691175955)) (node (lf 1614019) (lf 119858847760424) (lf 1614019) (lf 1614019)) (node (lf 7315726437) (lf 14966423564) (lf 7315726437) (lf 7315726437)) (node (lf 8657838145) (lf 9396125708) (lf 8657838145) (lf 8657838145))) (node (node (lf 4362346513) (lf 1008918479804039244) (lf 134155988795496) (lf 4362346513)) (node (lf 50033081294923) (lf 7527136368864564609070) (lf 50033081294923) (lf 50033081294923)) (node (lf 7315742763) (lf 12819251250) (lf 7315742763) (lf 7315742763)) (node (lf 3260715) (lf 7231871364596804927524) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3473761) (lf 909818391442309158) (lf 1105927)) (node (lf 16040452267) (lf 7896107262643771342864) (lf 16040452267) (lf 16040452267)) (node (lf 134155184259268) (lf 9150503894947532996662) (lf 134155184259268) (lf 134155184259268)) (node (lf 136905641205941) (lf 1044909887320129544) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 1171471) (lf 864780748316999696) (lf 11946098738) (lf 1171471)) (node (lf 66524279136297) (lf 1080969474155085888) (lf 66524279136297) (lf 66524279136297)) (node (lf 16980353229) (lf 8265069198701746569292) (lf 16980353229) (lf 16980353229)) (node (lf 16846119099) (lf 8560027917512914272268) (lf 16846119099) (lf 16846119099))) (node (node (lf 12349341846) (lf 131953476264048) (lf 1044942872938086468) (lf 12349341846)) (node (lf 13758931077) (lf 1008908577555300392) (lf 13758931077) (lf 13758931077)) (node (lf 1099005867796758692) (lf 778260) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3260675) (lf 90165859352596) (lf 3260675) (lf 3260675))) (node (node (lf 417827) (lf 1135026963804553306) (lf 417827) (lf 417827)) (node (lf 8634058124478226456770) (lf 864791196093382710) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 13429788193594314408012) (lf 13154115652) (lf 13429788193594314408012) (lf 13429788193594314408012)) (node (lf 3522871) (lf 8560090981101837107236) (lf 3522871) (lf 3522871)))) (node (node (node (lf 22541129293829) (lf 3195245) (lf 101166478721066) (lf 22541129293829)) (node (lf 32439284424723) (lf 95667980976168) (lf 32439284424723) (lf 32439284424723)) (node (lf 66526426882121) (lf 8043681241621995257920) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712130775) (lf 765686710691774472) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 105564056289344) (lf 8117450199120411656248) (lf 1187857)) (node (lf 3959840811) (lf 1117004868243882060) (lf 3959840811) (lf 3959840811)) (node (lf 106390194929471084095537184) (lf 8855446079352376918102) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 140754468896988) (lf 801717705391882252) (lf 140754468896988) (lf 140754468896988))) (node (node (lf 8043618171440365453450) (lf 963877535123947578) (lf 9003002008747719229510) (lf 8043618171440365453450)) (node (lf 118210990497927) (lf 1008916274136809512) (lf 118210990497927) (lf 118210990497927)) (node (lf 1908841) (lf 11006631972) (lf 1908841) (lf 1908841)) (node (lf 3375377) (lf 891810587452260372) (lf 3375377) (lf 3375377))) (node (node (lf 88859811120685952419553314) (lf 918820095554846736) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 12249124504285601153092) (lf 1008911881727639616) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040911023) (lf 1099000917913403462) (lf 16040911023) (lf 16040911023)) (node (lf 3195205) (lf 108862657576996) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1138823) (lf 3490127) (lf 1044925280483475492) (lf 1138823)) (node (lf 10920940896786378440740) (lf 7527055287578597376016) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 1071978770998051014) (lf 1135020367875637326) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846332147) (lf 15571083368) (lf 16846332147) (lf 16846332147))) (node (node (lf 13624254603) (lf 3424633) (lf 11409391658) (lf 13624254603)) (node (lf 134702322573477) (lf 102266662256698) (lf 134702322573477) (lf 134702322573477)) (node (lf 9224371956933029675210) (lf 9298122889031309770816) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 113643749955258445145505848) (lf 120955406614536) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 12013723795) (lf 109964249595944) (lf 8560280143281303289912) (lf 12013723795)) (node (lf 1564847) (lf 864786790262095912) (lf 1564847) (lf 1564847)) (node (lf 1876131) (lf 1044940126038065160) (lf 1876131) (lf 1876131)) (node (lf 1827007) (lf 8560181039900245147660) (lf 1827007) (lf 1827007))) (node (node (lf 1564833) (lf 1135012670153392192) (lf 120960372670546) (lf 1564833)) (node (lf 12101532535098123517960) (lf 1080987063388209192) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 132506789388489) (lf 891817740988891178) (lf 132506789388489) (lf 132506789388489)) (node (lf 3326245) (lf 111057922768916) (lf 3326245) (lf 3326245)))) (node (node (node (lf 2483134469) (lf 3391835) (lf 828753598149492774) (lf 2483134469)) (node (lf 1400997) (lf 9150404794865009737744) (lf 1400997) (lf 1400997)) (node (lf 16309248211) (lf 7600923349557583544374) (lf 16309248211) (lf 16309248211)) (node (lf 1675407238955417700) (lf 134155384815724) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 10537246859) (lf 109964249595939) (lf 8560172053591711318066) (lf 10537246859)) (node (lf 101717107859607) (lf 900822190525055034) (lf 101717107859607) (lf 101717107859607)) (node (lf 14832853197) (lf 8855401035659521736776) (lf 14832853197) (lf 14832853197)) (node (lf 8389615707) (lf 882782497342128140) (lf 8389615707) (lf 8389615707))) (node (node (lf 1237127) (lf 963877534318641198) (lf 120959433146436) (lf 1237127)) (node (lf 1613893) (lf 138550545711144) (lf 1613893) (lf 1613893)) (node (lf 7852630117) (lf 1098983321835044876) (lf 7852630117) (lf 7852630117)) (node (lf 17249050817) (lf 1044912086343942156) (lf 17249050817) (lf 17249050817))) (node (node (lf 10805813393) (lf 1008919579315667022) (lf 115455969394770) (lf 10805813393)) (node (lf 99740291179273090748661770) (lf 9298023799943902789678) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16846250187) (lf 1044940128856637490) (lf 16846250187) (lf 16846250187)) (node (lf 3457327) (lf 7748380198661611896868) (lf 3457327) (lf 3457327)))) (node (node (node (lf 9597689991) (lf 3162467) (lf 120957419880486) (lf 9597689991)) (node (lf 96218744414351) (lf 9298059812248247402512) (lf 96218744414351) (lf 96218744414351)) (node (lf 65426915254355) (lf 8855401025763917086774) (lf 65426915254355) (lf 65426915254355)) (node (lf 16980549813) (lf 90169080578056) (lf 16980549813) (lf 16980549813))) (node (node (lf 5301739535) (lf 963877532305375248) (lf 134152364916786) (lf 5301739535)) (node (lf 106115288719541) (lf 927851484870721608) (lf 106115288719541) (lf 106115288719541)) (node (lf 9298167940976811278492) (lf 9150548943038434689100) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68727329366109) (lf 91268860657676) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 1269787) (lf 138551552802940) (lf 7748542346939895201862) (lf 1269787)) (node (lf 56630687899719) (lf 918839882200645672) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274535) (lf 14966161428) (lf 7047274535) (lf 7047274535)) (node (lf 3482023) (lf 11140382740) (lf 3482023) (lf 3482023))) (node (node (lf 1466531) (lf 1117015865977405536) (lf 1466531) (lf 1466531)) (node (lf 8634058124478159274122) (lf 1116992775226589238) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584211051) (lf 107764958199876) (lf 7584211051) (lf 7584211051)) (node (lf 3244349) (lf 8117396144929766834212) (lf 3244349) (lf 3244349)))) (node (node (node (lf 79791760605864921497911300) (lf 3342701) (lf 107763548586026) (lf 79791760605864921497911300)) (node (lf 102816619602099) (lf 105563585773608) (lf 102816619602099) (lf 102816619602099)) (node (lf 1549304248486510664) (lf 9298059838636526469184) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 16577781975) (lf 97865662087176) (lf 16577781975) (lf 16577781975))) (node (node (lf 1224996691971784716) (lf 112163273539660) (lf 108863999754296) (lf 1224996691971784716)) (node (lf 138001260044443) (lf 1135020366265024590) (lf 138001260044443) (lf 138001260044443)) (node (lf 123709958095008) (lf 9150666044325327929434) (lf 123709958095008) (lf 123709958095008)) (node (lf 974959) (lf 7453313345080875483148) (lf 974959) (lf 974959))) (node (node (lf 990879889489084556) (lf 1116994973108994106) (lf 115462277578826) (lf 990879889489084556)) (node (lf 8486466154191170060422) (lf 963882476215304232) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738633) (lf 990896932388569124) (lf 66527500738633) (lf 66527500738633)) (node (lf 3522833) (lf 1044932977064558612) (lf 3522833) (lf 3522833))) (node (node (lf 127005875364007) (lf 1008892088102420496) (lf 127005875364007) (lf 127005875364007)) (node (lf 121509793849485) (lf 918844287226576968) (lf 121509793849485) (lf 121509793849485)) (node (lf 1657386792662171752) (lf 111063493083210) (lf 1657386792662171752) (lf 1657386792662171752)) (node (lf 3342661) (lf 891802893421166628) (lf 3342661) (lf 3342661)))))))
set_option maxRecDepth 524288 in
private def p38273 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x228444f5325818e0612991c5690b4d3cb61f283f31e594c86382870d0dd94c7e1978045025e4b441a5531d867a0cdc22a531b82ce02fc0be53198e761bba1bac4ed0cfe0dd4237531789da1d84982867f08dd4c560e48156a6271cec93393030a654c4619d85c30a654c3e292802504110c1618d83048f771f943dd530da6024c2e0de81a303014c269819304a60f05c4183530580c60822981c5710ada1c8213dc1d704f54c060de8152a5ff1b3418252678e76499a195c73f06554bf604092fb90e61da64278768a5f307140ad52f782820b3297ac1db0ad208128fec319038e0caa3ded1fd0f794bce06e8250860f0c6c18352f186361b3418352ef82d2060a976c53b0b214bae2db85b9226d3d1e2fb85f30a653c9e22e847e9e270754049822c8a0b1d1c2824f0d9e1a3c9c78983e51e8d3c9e7868f2707c63c5a795c3950a760d2a793c3e91e1b3cac79383ef1e194ba638687030d714b9e0a1846c87d70fac1f39154a5cb01041a652e38332068c0aa52e18636187c3118302a5bf075404b822ca5bb1884228434d8a820d323fec84f0ff94b6e0cc81a302b54b662aa805303e14b5e2a98662a5ab0464021922324511e264278788a5a718243038720a5a31ffc3c5c7e50f15218e29085230db11d862b987608f6b1c4c387820104c5108e27480e908451e9618c874b039e0caa3bdc73f0de519b60dc873309c2179418b80dd05ea214442b88b711161e343de88b50ef62224967825101fe04043008603044e157c02c8093006a16dc29b822d0f721ed442788990eb6218c3d280130a2a07ec09b866d032e1c040af86bd060d4b3e2f2831701ba093a966c4e10e6613e2965c53f0072490a927c53f249d4b262a185b703aa024c923822b258f47fc3ca52c58c2a045c097827b25871f143c052c1a52e1ce439052bf867213bc2768380a56f1d2c95b52bd8d4e1abc39052bb84c6028c07983daa573025c11547c591521f1295bc4e9039e14127facff50a8e150c8ad4ff59fe614fc7fa415d82ba450c2a291b882bb14fc2a0914482b305640cd815ca56b049c22242b5862a0ad23b1c7630fed49be189926ea56700ec1a452b183aa075c83952af85721d82956d13d07de469a146c03123ce0a3416552aba27a0fcc79852a9813e0f62953c16b02ce0f62952c4ed23d200c40b281b2a5470c4c399927125021f9c950c8b70f794a7e0cf81b1021d4a76335926ca537180c94cd1fd102d4a5e36486c70a654a562dd85fa840f076c1035293813e0f6a3b0c1db0ec14a169489143250a44c2948d29107ce0f9479b5291a30e0fcc791528f8b7e0f6c1eb80290d9e14ca946c20d20254a2e18c832aa513152c35685a6a50f1b2c26486f2a50b0fb41f28f0ea507179430152818bca07d4128520989de03cc904527f813e0f7293ec6cf087e128a93dce891d460fcc7245279a4f2450c1f88f36a4f30fbc1fa8f0ea4ef3ccc8d883f3227d49d627081bb24de13e4939c7ef10b3216c42c5271862a0b4c937c1bb064549b618a81f50bca09440c982b6a4d705040e382e502b549a618d86d524cf17a4390526589d2133c280526389d60c6c36b8720a4c3194437841878c5a049c14a4185830a06640c3524b8a2a492c2ec525f822e04c20f4c53d03d149762b0805d06d5496e05285270a4a148411e816d0061496610681e700fe495e3cb876391561d8a35dc6cd0e411ade35d87050d6d495643c8798a4a7086c0f352518dbe0fd42ec4345865e0d12927c6e10bb1493628a924b90ea22a442f52498dbe18fa0f2c1d103c9491e0e8803f03d549162da85d4a48707440f55241865e0d3291fc5b70ba948f637085d6a47706f40ab52398692176491bc7f910f3226443c52358dc218fa919c8750ba91d663ac88930c7d48c6341814d059548be2a28045069948b631586d7052d48ae08c8130a453151c0f552278d0605342365225866a184c08c8436a44704c4910c79b0f0f22043c3480f901e22a43b6521f8d461aa4390521d80a20d6290dc3f50171486636584a2a42f13a428252138676484a2edc569057e01ac10445d78bb614242eb52158b6a0fa42ec52138b8602a41ed5211848a3c5a907c6d506054836287858ea4171f144548890a41317e4211520789de17e421346f7a3ca06ca37ac6f50e061bda902c14105c2054a901c4ef084547de2a7855322b1201e42788068f6347dc3d852018e02180c45a91fd916e220a400c8a9101d1d463a88800800f001c00291fca3ff22a43d8507d828606ca436c5b70b6a41f2414c75910511d4e3a9886ca3fb0bdc30a827c8f931d643e448038ea6200a8fdc2411f9147e64088899104d47de4548874a3eb153c2aa91568f6700e401a8ed28f471e8c45587b28f4322a43d051f38f8e47c644c87b4a3df040c8f6c85723d7222c3bd51e9828e052c01851e78292051401851e5827e04f401851e38d9605ac25151e181ba04023b0c06f04111d7e2f2873309c603740dc84f910a2215c3b0875f107a1dec444848b01fe0fb430051df8142095411e51dd82ce05ac1ee51dba3b644241f990f0a3b70fb41f390faa3b306740d2818283cf07440f351d78e161c0c11a83069ca31c2c381816906090d1e19783469c83475c720803500723aea720d1d71ca200fc72051d7806e00f40218e429e7b3cf47a083f1238d3cf61f983ef1e79) (ReplayFast.packedGroup 6 0x10529e1c07902014f062b9837ea77f134c0e184fea77b132c0e684fea7771afc24553b984363a8a9dbc1c3099e13fa9dac54326ce49542ec53b3837a05fa9d8c3c701554ebe1e19208a75b05d436b84a48c0b132c27e45ff8c0a1bec2ff53ab839a485a9d4c34f08154e9e3be87eea74b012c0f853a382b24e860a082f2a73f037c20a539d8a9616aa9cdc8890c054e662f1835d082d223e3f8888ea72f0734281539580964dba9c9c1cd0a014e460e18502a71f4dac047538d8bc6180a9c5c4f9271321644465387902e1dda9c2c58725054e0e2f38250a70315a4982537f82024cc4301537d90521fea9bdc6bf09114de60989377801a02da9bad2df26e747b408053718392485a3ddc7bb0f254dbe2a781f0a6db05ac614536b80be01840d953518eb61e428f7d1ef25bd065e0cb8868a69703fc30093318efe223a98bc5ed08494c4e2a2934aa61312a422c52f7837a0552979c0c100614b962f6860aa5ab0dbc23752c581be040295dc1270c5a0a5a336c31b0cd94ae60ed9312851b0c741465239865e48e23afc4ab0ebd4ace18e92f6a53b076c984528f83ae4b1293bc33b257549d616b929ca4b300e492c527183b64c5a933c037025d486e01e921aa49314fc92452618a8e48d2928c53f24a148a61899274a3c349e493b4f2b86364d42280c4e90a0122f6275933087d70fb41f548bb87e64b9245cc03b1e5522de3649266916b0c5c97948b183a24b521a6c32f069922be19792b2915716e495c48a9808648a2450c547248507a60e881e891331cdc938488b86764a3a42dc04524bd213e39c926083c707440f1432386260c8a127c317049d08a60ea8228845b0754116422b83aa08aa421c1b723c113e627084f886cb0cc41b2436b86620daa15bc315056d07ee0e981fa83ef074c0fb41f983a607e2128c31704a10efe19983be849b0c5c126427d83ae09f213cc1d704f10d2619783488fe701141a34435866a10d21b3c33106cd0da6198836886db0cc41b64431866a10c2219c3350865122e271848a882b139c20a478d8fe61e323f8c7f30fe11f5e3f987d68f871fcc3e147af8fe61eba3bfc7f30efd065e42d8196903f216c40f47e590b6210a3bec85b0ef9004e3f280128f3f1f943cf47758fca1dd23b5c7e50ed51f363f287cc8eb7213c3ad484d909e21323b9c84f0ee520ae427882a9113222c444481d91162072406c88b10191efe44587be8f57222c3d54831914220c2405c8a11015224e45888ae907f22c441f481591622052432c8b710c91d7645b875c907b22dc41e482f916e20ba40bc8b7102d1f3e45b87ce91032204449484b9102212a41cc88110711f8644087e08fb722043ed484991322122408c89910211f7e44c87de8edf22643b74837915620da3ecc8ab0fb1217e454885e8e9f22a43a748239152208a380c8bd0e0121a645d870090cf22e43804865916a1c0228ac8650a292186430851490bf217c28a479390d214523c8c8670a29065e3c881968f1f1e3c0cb478d8f26065a3aec78d032d004e3ae80128eb71d6c00947578eae004a3aac75500251d3e3a7801283d7074429f81ea8913138c244446389ca118a232c4e508c9104e2738412882f139c20b43c186660f021dec333077910de19a843689ef138427b44f389c213ca27ac4e109e94cd60dd9334a65f0c6c997521989d64862282c4e90a090cae18c832aa60b076c98252e789da4b9a988c1dd26214bfe18d92fea6d30bac8fe52af8ae64aba96fc1b9259949be39b926e8f6b16e496f40ef81de1ed2953c33b254d4aa619d92a8a56b18b495a527f867649fa917c32f245d4d9e2a19246a67f070c932522d83be48b2949c33b25254976198925ca43b0cdc90e527d89d649f2907c31b241d478e26491e2a3ef15548fb4263863e098a0f8c1d903e1109e277842686b30cdc1ac449f89d6127a1efc33b07bd0f6619d83d887af0cec1eb442189de108220fc4ef083d1096277842485930c7416442cd863a0b32167c31d059d0c2618d830886070c6c181430186360c02104c1db041108160ed8204a3bf07748ef429183be0a4214ac1df0529111619e84448407076c101437f86720dfa238c4ed08e111be276846e88db13b423642c7863a0b1a165c31d05950a660ef82988527077c149429783be0a5a11ec1dd04790e0619c838086fb0ce41be437986720de21bdc33906f50f6e19d83da87bb0cec1ee446989da11a2235c4ed08d5129e27584a6894713ac25144a189d61282252c4eb0949477619d91dc89ff13a427f44fd89d213f2281c4e90a054cde19c933ea61f0ba499b45318a624c3a96cc1d925b1489e2769226830f077c0c35231863a48c22edc1db0bb54d962a58662a6c7045c9b0c27b258604c29afc0d7021d4d76022834aa6b7046498f53598a96169c9abc5230cc51ea645087a88fa322843e853558062019c0d95353a41609ea9a8c22f06014d3e0b4817ca69b01149a5c63d26930d2c9a3c7fd11294d1608b931ea6871e2444a534180c601bc1d7533f80de15cc1c0533d83be1b343638298a67703bc075803086970cbc1a553398a4a00941035337863a19e40a082caa66b138439b84f68a03133428051d782e2475a999c14306e94cc60b980e303654cbe366830289f7138427d532d8ad216aa995c5eb0bd214ca994c31d02820b1a993c855113f)) (q (ReplayFast.packedGroup 6 0x52660238345292f4fb40f346278c56189aa4ac04303c5524e2a8921ca923192432d8f46a91f07240a185030e0a11baa46c66908ee1a5aa45c74726e15076070941ca91320a428a548782860552419c31f036520be05180990809207606f8833105e207442884170df651caa42c08124af495c0f3548382ea1b5c25140e58e72194435a40e381c603940185481899e1d0c9c8547f81120214018543da74e0c8a0e7c1cf287951f634082cea8f71ca425684f8a8f312ac1db9182a8ef1d0c90b54758e6e51caa2cc1b928b151ce0dc84faa8e319c409d82b6a8df15241a5546da3ce00c414082caa8d719ac15b5127a24e448c34991d4a24f1a3c34a9126a8d3160c5cf538d8b0a4e32a33d46715c211d466384ad19a5519e23c847319ea12b467d5465829a11c2a31c6690d35465e0b2817ca2673c341f5913307e6465aa30c125024206caa2fc4b109562c3a79ecf3d2295517618d81690365515e0b48306a5e706f49798154a89b17e40798424a76303b49d8535582764d529e9c6c527a550fe1e184028b5f2194a1f45ad8b5a145c2d7544ba3da03faa23c169288d50de11783068f1f1e3c07f5423887211b2a0dc05903f550262208450a7ff2c442588af6a7fb051416353f7903a215a977c0d325dd4fc6069817ca72705342375387828611ba3ebc7d70e014db619e833b09414d7e0b48180a5e713640d1813f027a4ecc9f892f2a6ab19c415a481ba7ee206a9a5c297059530de0b781b298674e1c0804c2f82864b52614c7890f7130760f98222982f02cc604c7750ffd2fee3a987f697631c4c3794b3d83864ff2558c6d5046e0c1a282c31b283507360e6850492b705040ab46f78dee2ac4063826d04ce09c45fd8bb1167a30cc60484d5185e06ec4ad84a92649302637b826d17f62ac406381bf281230da518c73d2725256e2f287370dee13e4914885110ae4a844449283038a161c1098c0904a202349af475f846a512a3a5cea11cbe083c73446f794622ac43a58bfb036e1d7c05680d3182e256c61b84d5185e1cdc37b8c3304d2508c5d8895d89f247b4a0146f792b630dc3af8a3115621d2c5fd81b7019a02b405f84d5185e1bdc0698c17048a2cf44ae84ab18522fae0b58bdf837a06024aec737036e48a48f78217201d256e3af8241156202fc06680ad14621d2c5fd81b712ba256c3958c1d186609a459e8bb128060c2c8f58beb0fda0c6c0b48301060e0c8c386871105a20b4c5ef814105120b340de9354983b1d2c5fd872b15621d7c0698c17048202fc0568a31036e17349a58bb106162fac0b483070dae1b5461483dd2412515c8c3475f94621d2c5fd81b7156250dc26a8c2f0e6e517460b875f186609a4a118b3d176213e4914885705a20b4c8f58bdf1086050403993008ebf28c4558943728ba305c60e936d0ebe2fac0de92eea6db135461781bd26d91d7e5188ab1286e517460b8c1d09aa30bc3af8c2902d64eca60ec4d5185e12a426492df18522144950875f17d605a49ff92f08ebf4b7c428883d0d8a058c9f4875f09163074a268bb0a8bb13740c25445907e214a932c1c30e8e4992a1bcc370e962fec558830b17d605a4a12c1bd02f9134e0e184d327f95026185934f17d51d2e5588a3104de09946198b3d17621d2c05680d3182e502461b84d50e7e30bca1b81b90e665092a04ca3101ba0c5c39385cd269651140dc8bdf185e0b943d2474b84ca2ec459e826f18662ac40e08a310e9630dc26a8c2f03721ccca0092df09524db4a148c168e9709bc6198265176228c406e8317167a2ac40e094090e4e30bc3d2874b0a06134c60b85cd288a0b945ef545b899a13f2a2cc0df01fd515e1db8c1ca8ab135c20554538bfa09caa28c74709f9513e9f6834aa69717349a544d58e7a1352a26c3b52411512e1448030a893153c2d55447845e4bc2a22c5e525021ef4300544382ca059c018536d895212ac9b6418382d6060a3c7d1eb0f1d510641f8818a87f220c300543d8e96140aa1dc58700f24dfaa1cc16925e150de25884ab186e4a1c6145435837a4b8c0be543382ca0602a18c35b082d50be382870d0de550b62ec942b8eea21faa14c0d30309509e11e8246a81330cc5188bb104e61ccc0dc81c128122cf4a12d40125bd508e25884ab186e30a439d92868def2fec39b895d12b612a40bc817b09f2215c8f580ff2806035c06f8bb1183a0c7c27786f6a84319ec390541f876e50762f38414a8371b4418286278c4e1c82a0cc5e7049d505e2c894158ea61e5aa09c7ef10b213eaa08c041016d503e2e0823ca81b1b54183540b8872128c386846ca81312a4256936da6da060aa03c74f280b1e5492145018e7a14029a5c0dd0bca4d2aa01c0dd01fd500642b888923d6214495080dd0bca4a0c45a821502014ffe1178227259e2ec29fec7470a0541f6276907ca7f7203442b53f9869e0eca9fbc83108c94fd63ba8792a7e710e497353f1819e05fa9f7c75310ed4fb63cf87fea7d747b427d53e98d8a0edc24553e7846617129f2d1e705994f8e0708416a7c31b5c25353df818a02ec01853dd8872129a9edc47306ba4f66338813b08c94f5e0a082caa73f178c9cf53d58c921bb29e9c16309154e869d08154a7a306740d58154a79f018c10353cd8ad2081a9e5c4d109f913560e184d50a054f263a38604a78f05ac25253c58bc6) (q (ReplayFast.packedGroup 6 0x3454ae58de686c710b41b1874e9b17037c0dc8487a7d60402242c4ed09de157c2ae8d8b266e374a0cbc487090a065a6cac4ed09de365499b8df09b3313b42778d99266e37da923c53d248d576e3a9858aabb31ffc3ba80b6abaf535c604834cabab227c43355d38ea2208c21a84330a220edc1b255d180ba15841b455b58c2656d4915475790521d5aae7d3270d3d4afe03292be877b16d41f484830779572e27684ef2b9557363ac87faab9701941d1837aab930f9c92055c78a521112ae2c4eb09de570e05485c307bd57063118296ab7f13b427592b4ab7b13b427584ef06f20dec290801f07bd525e0239497248156ee1f89240ab73197c37855b7825e56d69a1863ea8330384a0c55b3a73613e2ad8d2d1025556be23e95ad906e1fdaad5c1af03420552ad4c76f0ec9569e39a85e3036e495e92b8322ab4b1ccc96f939ba712180a92bd39b0fd9020e92b8082ab4711dc23c8b92a56b0cf495a55a1855e09eaacfc06506f5567636b8175060d566e2da8e2d8a8238b29e0c06f278156663a086b88d771cec35d5597822e185409792c304f956565fd858eab270e4429d8695042616429cbc743272d53b629c94ec83f301740fc55918ad255caac7c253040d563613e91f329a5562e2b3837cab1304c43c38770ab0f48ac21b88230f01561641587caab071d0435895818e2a182aabfc6cb093d55f631b85cd0b1555ee2e183dcaaf350540f35577812a0fb405944a782d6129a1dfc0950b6a0efaabad2352a962252ab9c2b9041155c636686eeaadf157ca0d43bf87da0efaab6c2b9052955ae41695698f1604ba911d22326cd559e1f98348aacb1c3438295638cba1bbaab0c0a701520c1aa32c68328c9557e1bc838100ca0eca3efd243061e1f7c3cc555d846a05c41804d4d823a09f4aaa92428f93010c17b8117045a1edc8ff87c90f2a09f428592429a9335d403d8d491a99556e70683911c353526023854924861e743c48d4924be35526a4c549008e3524aa8d5512485377e08b94b69b5f152402392429a9b35d403d8d4d008636bc92185431bbd36be6d78d4d2ab3045caabc043244555563e28794aaa70f9469e5521823a186c21b54f5801a09f29b0c7f1114d38c6440887a9bc70ffca7a479384fa1f343c94dc78f8a1f726b5c731064534e618e8ab69a4b045c022936080f701ec6928d749a5f1d3c3c04d259bc6371c6b594e91a5e34e41228d249a7334e408c8045246a537c44a4d39848a34e26f1cde31bb70c6c18e8623053e0a4a6e3c2451a7935ae03d8dc70a8a35ac697c2451a5d371e03d8dc71bb6361c6f1c2451a7d376e2a0831b063a188c149829f1b01371e13a8d6b2a420a7c6f1407b84ea363c03d85490a8e54846f1829d1b8e353410580431c623476911949480f7376c03d8d1d1aa955463ce87890265553e291851b0b55553600c802701a938b692092370ba934760238d1d1c6252da68ed4e906360c74716860d0c260a6400c81110042011c6c7931f025e0e0c3c3808f0f36347410681e69c5b011ca7488b11c5a4984a5e81ea80f735546c7954d041603dc6ed804703ce1e743c4876900f65544aa74e31822238c2aa8d4e9021248ac68e554f9b1e011c10581e70f3a1e24a74922b1a7155366e594e908aa0c6c18e8623053a0a4a6edcddb1a9901ee02c807a9bb7010ca748ddb24861e74aa5c789245548d63099234aa9309c42d455478b6e4942aa2c79f03c9550e0f29541a4aa1752a9fc31f063209ca3e1c2f70f8554f62ae858eaa775354a9cc7b90ee6535aa9bc31f06324a7c13955358dca2baa951c0e1254554ce3729500aa6314a411e4e3182320c6c18e94e90532188c718552f80760d2c3b1807e8f23201c3c8552d8ea21fd41a547bb8b721eec3da4153835a067c0a94d8f9b1e527ca54552b8a52198aa94c31d063252e2a93c5c910bd549618d831d063e080c01082990a460812a91c05b0101548618d831d1bc653646d7551f8a421564949840d06d154763a9858eaa37011ca2781e6aa330e3c02d80392909545e18d831f2a2b170c054823caa2716dc42f5511aa12543e9a19266aa1314e4a84550d886a542e4148804a82f14f4a0b81e8a443045c91055098c2a53b2a83c82b0f39541638981a7089611342515503863a0c7c97a55018a86490c92a9214a9ff007c06a54fda48252b43ff54fb812a53e63ce8773016d53de2ae8364a9eb123493f54f380ca0dfaa78c095016d53be23a8cc6a9db1a3c31e54eb8f36220431c54e986360c74a73c1270c5a0a62a72c3a729c701341ac54e190f2174a3e1c003000a08b48f9827c8e031f0c38046dd8dba065aa6ec615022e53749b054df8f1204baa6ec2d729b704bc9a1863ca9b3188c14954d7812602daa6ac2f729a716dc78954d18ede1e62a67c393069553365508a9f953e0c2c55954cb8d1e1bdaa64c043244304bc91081e8a98f0e3c2ae805b06d55316021812f2442079a976c3870aba4bb2a37c04728dd530e2b3837ea983186c08e8434a97f18f4a5ec8810f3552ee00c81f0a973529c17954b7825e1e1c3cd9242a96b185431e54b38a8e1854a58c63d295f225ca56c79f248552ae2d18272a95306b40cf8154a94f1c2c38c86b0a94b012ca51c55303e152861778156a93f0c7418f949d80c6080aa4dc5e50c014fc60ce81a527e12f8e5f6830b17c5) (ReplayFast.packedGroup 6 0x5ae684e839520fd5ade0a682cead6b04ec23156b38e0e1c5435856b19c923cd41ca8f0e9037066425144179036105ab57c1a3059d5ab639984faad571ccc27956a98fa20ada7f3c395071e3f9ab53ce5f1fd60e5480856a58aba505a8edc04724813c261a886610aad020e01c80829dff0e2c896480d901a0e7a77ed1db1e123bf41f28efead47053416656a1808e079ab4fcea3236a0e3c8b6569d9d6a455c1c49178a9c353843cc569ba3da03ea0fcc56103f15a660cd846ead2f0e348b55695a3963cfc1f9914c907f195435847e9907e1fa2b49c4d927655a46b488ead1d2a0e147475691ad2244b41c6914ead230e241c99172aac71c3c3839562ad1f1124913568d85ae311a5a6cb6905aa2d32692c6151a495a2e0358208ad130bc42d65009a5760b3a76ccff31db20f9c80455cf8e5e573ab43c4c50dd95a168068feb0726397a66ecce708ea3372b41c06f040d5a061f288aeacff48dc1a6567d870a3fdab3cd6792cfa396c1c28e5cacfb0e341c98fe6acf7053c23756799cc23fb41c48ffaa7f74fec27d56778d3e203640688a2aceb47fc4555673871e0e548965671a8c21112ae7c4792b17573c27d40b98cd61a7a05ac0b9000602d203fc03b00fd1d8e1d280652b1501fe03f8763115d3fa699384fa910f227c4434ed19da23fa41f68ecc9da30fcc1f28ed0acdf34bc098519ba2b6466c1f38f4eacdb047c14a566b80ca0df2b34c615022e09f2b33c12305295656aca8348accb0a6c1825615822e5852b31c51b0a2e0ae4ab98021053159860b28128abcf0cd4af355438a86550a6a6c61b1a99488e01f92228f770ccc3dd428d8a5a0a3291cc5412471566e29f9574a93f0f94acd52218086488294ed49f253949de18f9276ac5f048cb17562583725892b2fc03f03cd597602181e6ab930104ae4560d8a76583235dc31b0d75564e2af9592acb700f491555bb808256eaa0fc0e1283d4fa60b193e8a80706dca015281862e4a02b2bc5492cad55be10a956eacb3132c27f48bb865e22ea45cc32f117122ae0ea88aa9153074445453698e7e4da28f1c4eb23c5595e0238348acab15742af904caca723dc488830b11e9494e29d9252a9fb1524a7e56518126593e2db822aac9b1514a67564b891a0f729c9c683272559262b185650e41563e2b4958ea9cb1534a7256478a9a4872b21c4c32c850ad633582b4ac8b08bcace5643887259060b584a2ac7f1c54387862f265558f6292851d0b4958ee036837aac7316ec1ef563780d206ca209c0df082558d61718204ac670e1c7fb56319ce6392475192c91cbd58be0d481a72c5b189c14b4e0388ea380ab15c849104d58a62e180a909ba13241ee56278be214cab12c0dd28964b7a914c7372451588e06f85e3082d5886053849507b953f602394fcac3f1c1c38786ecac3b1ce43584c37838a22f4a3f84eb186d586e0e0928aac33196435b56178bc65692a31c1b928f5380e39794629b57380cae28daaac2b185413d561389d62b8ab06c38726b957b6708960d2bda58462268e16abdb4d341c595ed2c1a06840d484a92c221174b09817f160313a427684eb15de2c042558b02ac27117425484ed034206a40bf834f15c15846b06844b1c1557b6b06844b269a3844705844d1c2e57b427681a1035213ac22e8dfd09060604580560dac1a3562b07c45d298158366ec853b269a57acb05c04506961ffc3c58132ac130a7414a56078232045c6dd560585ca055ab01c4ed09d658063108444abff12a422855fd8c46198aafdc553054207c2afbc04f03e157ce000834aa913522421a5353822e18549a99508a58f074445492c71155379e01c8de6ab430ae4179534da69a37b2a5bc043296d4d3627684ef266e36426ccc2a1294936560248109011d364e22284549b1b0ae414a80212ae512162ae855f090a3652686c6e32b69338615092d8890b15742af8ce11b3236342428d0d1ab136362ae855f19c23664af995f50ab206bc0d0815505c2572c9828d8c9a1b1a3c283851107224d32670c55d0abe141c27684eb1a1a364c225862119c2121422283911a8b044498f4d0dab4257dc2a895fd1a1a351402981f09a1b157c2ae8d0d072e141c01c821b03ce1e743c487690102002cafd55fdabea15742af85110ab2572c6c6930500c655cc15792d91b6a351408e827b0f961e24afdcd592bf3010c09755a1abee57d42ae855f0a0e14442ac82a1053a35146708043023204bc3c087870f8a1e6c0f3821b1a1a572c6c68db52b424c12afbc507090a0e449ad8ce0abeb06bc0d081569b2713b42778d93266e37ba689c553053e4e92686c4ed09de344c99b8d0cabe718c42ae855f0e121c5c2bb86b1299636526a2c4ed09de3512af8c4ed09de567aa42c059290933d622e8cf4abdf0ae414955ed89d613bc1fe92a8abd70e2c1c38ddca3df06e48f7551383aa14dca894e399c7e1b9471c55e9852a0c22af3c11d0c361e4aaf2c5c70b15578e5fd8348abc30bdc56455df85ee1b8c56455dd8572080a92cc05924b1576e0f095d9815a091aac6c11d04f94fae5fd834aa66b57649205273abb61fda929c395115d37c617b958c9bcf14f49294d458abe15746b193371add34560dd8737064649cc99a4cfd98120d22670c4ed09de157c2ae8d45266e3542663c4e909da13ac67e8cf519c211cc1a78cc6885b)))) (q (q (ReplayFast.packedGroup 6 0x2b52130c2612f555f462c385feaf9f479461b54cf806e533a91ac53f2469566e01e959aa60f08d4983578d8a925e32b94c72f2e515be614f96f8ae271cb4b8956cd8cf65b329f1c5e727c5593601d964caf9b1d0c9d542838cfa0a0ab5fc6cb2d7d1a8633d86a0ad471a0cb5156838ae65a0a0cbc4e3032d0d8e19883628f27075c3c9576789ba50a262bc65f05592d1e5a38c572ece322a62bc2d305b2315abb3c2d7187930eebb396ac968b2d14be682d705b230eaad1cb952b455f3662682d318f95f2ebe5821904263f02be5d01f041641a2be4d1112076083c7ed57c7a2263c041f990f2af8b48dc1a257c3a0c2082c80857c18ac615342d457bf84461ea43f557bd8b760f5abddc20f1e695ec6bd8912907164502bdcc2f72b2d5ede05282f9024605dabdad00d20ba083c8d457b3829e06cabd8c385072245aabd7cf3123020f9c89e57ad86de4e4aa5ec1e5297a190220cc56b083259aabd5c0632f115ea60d184a2af4f21243fc4f5d814e126c0bb4807900e22527a9cf531eba083c7c657a5808a011c7aa57a39fd63b76820820f22813b3676e8ecd041e3c529a4c545008a4d243205799af32319616982d918c95e8664c8477194d4e2e0e2975902a915b62b6820496f31ccc9c58600968b2d745bc82d516895e7e2b1854f0b515e765ae922916ed2d1e5c38b5f05aa2d1abcdc54f2dc5595e1f980b2a51b418c9468ea29cd72d7c9148b829ccb39948369027041a3ad2732d6571cca083c73556578436595abcccca705ae3112bcbcb6716960b545d053519dae08347704e4b80ba4d42722ce45041e392abcaced7042a3b22a27cdaf0a92011ca2756579f86085481353ed9b5e4fb4b2b5793855a0ae415557918dde1134379578f8a7a4752bc6c5410a76409abc5c53d0a8615248ab57898ada081abc3d01307ca400abc2c4c502ed5e0e30a863eaf03184c31f577f9d3a086c80655b38e6656cabbdce9d201a083482e55a396f22ddc23a8b72972b568c5ca5777aeee5deabbed77d043a0844830577da222085481d5777aefa5ddc72f577d8422085c7de577ba0763f6c1068e84aef3444481d82151d091d2ebb9874aaeef082c73457758b12161c6735773aee6085410d8fbcaee740441069060ad735ae473957718a6e15048a6529588324a52bb7d1e502b55db62a0931ea85b00f4059c5b7012650b4059550180865402bb5c5411fe9197632e8556aed3025c3e457678e664e6aba4c7312e920c8abb2d6ad0b064e6abb1c5830c055d8639a8322a9331524a4c575f8e6a1802b55d6ab27134e242ff575da82649babadc6530d655d660cd81ab021d5d5e19c833707552b0e589830b15855d560658404aea7049c22a575185320aaaba7d42309bd5d3658c830b158d599e183966706055b7635096dcae9712c427c51378e5e11d47f48e02a267068c0d580ab23c93c3626086ec87d73c3489983eb07ea0fc489b5749a6c21a72ba3c70f0e0e137437949f193e227cab94c7312e515d1602480d493e30c2c4f85743a2221a3c88a5741a21a5cfe8d6869123515cf62568ad2ae7706ec27d569b91261b9aab1d69b09f1192e387864b2ac64caaac5c72f0cd211d4ac55739a28a45bc1c48ea4adeb09fcb7a8304ad335a6490b57378372573ab9ac70f0e0e1bbab99c5b52495364e25f8d92ae6344f48d583e523015cbe95d8450ae5b006c01480d4a9ff0054a7f572b808216dc91c558d8c2a56329eac70f0e0e4f52a0ad41503c95ca63928ca8ada300fcb68572784fe5572b92c23501555c8e8918f0707e643e29fdd5c1257611521ced3fb07395c8602380431f155c7e57c971d86162b0255fc30b157d5c6e2b58380ae330f9c7c757178c460a52b8ac0e908415c4e397873119495c4621e846cae1f3a748b3838f2351300e6058c05095a300ab86d2b508a55c2e5558aad095a2acab84c5bd04795c1e74e913d0712459ab82ce9d227a0e548d457038ad60de2b78cf991f520f947c4464b8c964c6237cd6d90df126c631196f08107150c04149ad936226a64d6970308ea26a24d8c9b113bd5c0e23c89ac978311e423a8bc0ae0311cc58249b1939a11cc4d849ad938e11dc4d656ff860a08f2b7ec47908ea31d2b0fc65b2c3d2f6e3348bdaadf716ec1ed5175a2ea0e248a956f98c464b5ab7bc09b013206cab3dc06906f92e565d08473172933e6b35967a997f32fc67c8473199d32fe23c8475197d5bd60d182caade70cf419b844eade35b5c22a4c11896212b4608555faabe0ea2b77c81f0fdd5bae2b185a885070b8414145fb8a4614a42fd4dc79b8e0c3a95cc71d0e1e1c6c38a932b257207740ef96ea82930b2c1648149040d5baeb7582ceabcf075caf356ed869e1162b75c1a306115ba613f8304adcf13640c256e583b6077c16456e38ac6169ab70c5630b49589e2fa9626adbf0a1c18256ddadb214cab6dd11d21ea0fcc78156d9867a0ce423456d783be0cf4316853285070a0c9eb56d58d8a058c24456d39ffa0e247f856d18a86079ab67c62d08a91be68f4846e8d4310ec973469d8d421be434e56cd887611a2b65c0f503655b261fa8f10a88346a489e838722cd4fa69f49441283d105e070813b082d5b1e26c840a882f0d743388416ad8b444487f838721e55b0e08c94c4ad8316241cf56bf89924f1ab5ec72f09f55aee013802101e9) (q (ReplayFast.packedGroup 6 0x184c2ae853f08ba1a3c21a882510461d4c448957c9cb30f8486a90d72ad2436ca728e7e8a2b640429f98ff088e0cc4a4483ed07c23f447e98fcd0232184c22e9569015210d472c8fc7105253940ea85b70a2a15747eb5903b1fe111cc7790d4b20363fc22690deb1ff0fd486c548987ea5224c7ec44721b155a608c803d00b60e3422e98fd0a220dac404d569101163f608c803d31db1174ab5d56b08695226a4498ed007a0fb41fa83e121b2432c86a844d0b86046486f90d720e64ac429f86130126488c7e798af31f2430c1d090db31f71a3ca6d58f9866a016c22e98f1802620b421a5489b1da14642d883ed07ea0f8486c844d088e39fc86590d721aa437ca7294e30746170c19a81190a7e184c86d90c3256211742ae9488b1db0fb41fa83e131e263b2c7bc8a931eb1e74c79c789025963c61fa90d9089a046401e83ed07c2432c86f83dd0902628eab598a2b1df046491158eda1b2432cb2590d4b1d7002c09558e9835606740458154b1cf19e4c1453a7a74e03f2c72c5d90f621ed2c45c74531154b7696e8662b1c711340c0542189da5082c70c6270531637e22c964b08a9536e309811929b505be0b784410941561e12c820682070464a5b850b2b0d03f607e818d0205605e39687eb0fda227c44498170d3d637625583b717f551160db8c3381be30ccb114bfb89f2511424548b997f622e2b6fc6d12dbd636e366877aaa5f14ec1ca952ea7134e2496f58d985b249bac6bc70f0e361c1cb249288b1ab17949cdc7332736607ac66d8cd1e71634e4c38985006163462c2822284f7047413d58cf8a7a0792c66d14507e646e2c65d14107e646d2c64c1dd03b2091ac63c5410a7615148ea58c587e6404aa68c03f2486534405858c38ea6564ac60d1ab23020fb479858bf8a4214642d358bd8a4a14742d358bb8a4e147c2d357dd83ba5f72c5cd3932d065a8ac5bc679059562d614082c6b16715342b383a10b5562c6a21817cb15f014c2aa8358a443083c91058ad807a02dac55c5432a825b42c54c55f0b1d58be0a0831d0e424acc16782e105fa58ba20bc5e7082d629e2db85d8b14b50aca6b4e4b83a6392a60bc4ed09de0e84c4b48af982e22bac51c613086d62861fe805101a9627e0b78128b13b47fc115589b893a125c22846558caa19142995899863e17dc39058978ace0de2c40c1733101617e024985eb12b050c97b57a7af4e12d2c49c29f060962463a88364b11f132c27f5559aab25252c46c1750dae0c12c45c2f123f962262b394f2b10f19dc96a5885a6c21a6293fc3ff24fd608e38387053045620e1788272b10305bc018587f85de0562c3ec7410e425804c3c587b8bda5baac0ad8150a65516e39e945a8beb0dc42fa8424a7c305d49f058798d9e1b4c29958778bda480ac3ac0e9084961ce2b2867b0a6561c61299682914300fc450586f9052618ac36c00d016161ae3a0860ab0d312ec27f5867809a0e8cbfc58658b6e08a213cc61504f148ce2da9232b0c7184c27184e5086158ae031958e8967138c2728613096658ac21844b389c6138425958618f2a079ac2fc09f00614df627184e50c264df41a644b38dbe12ca9bed37d0861617627284e108fa614c4118834b0b720e440258598132027c90154f789ce1394a7b5857907211f2c2ac2192cb947e68fc985389c6139408c8432b0a319dc973584f8e8e4b92c26c05b06cd09ee30d827ab09716d41e058498dc214fc2e9541d81c25072b69d3a50a2e4f3a3d7c04b00c6023a10fc1f50172087c3d788a6aaf7190c3279626a0f70c7433c87209fcf02a4abd4f3f80de612227fc1c909fd3c762ce85970a6539be83d9083071e39ba788cf111e3a0e1c79f4e5b9cb63f9cb6958498ae60df272dce631cb60e1c72e58478cfe11bac22c5210a3216aaa58c5472961610e1ae8afeb08318a43128720b07f19ec390862908e160f62b482088c3b187c30e8720b07749fc36a85c3060d60e62d1860aa78706dc9e1538381c24e0ac1bc5e703ea22d2baec7372eb960d639a975d83765d72c19c6750ce614cac18c35b289960be2f18600a87b06dca1e582d836e037c39a85e326fd60ae17785acb0530ba495958278cee1ac2c12c4a92451608e1b792d503561092c10c5a32b3150f6a1e8100b03b166cc0e581f8e6651ca419c4ef01e620cac0ec5a1252d606e1b7944c8f7b161439680dd25061ef494058198e5a51cc42a8857113e222434b98178dfe180ac0ac02907b9604e33b846eabaf0fccaeb58118e8613f2c07c5e501ba50eac06c56f0e41602e971817eb0131d0c28158078b062ceabeec1db04c5580600d8023011d0dee22c960108a101a6034837aaec71cb4bb1541d8bce5074bee82508e03139c18b85e70e020942c02d43d01fd600e3118298b003023c02f806508495ffe03c8a32affb0de4bfdc37f00d2480abfcc065011d5fde2df83d6ac370bacb0d57f58e061c3435a57f38ca25fc626d86f4afdf16642cf9296aecb1cb4bb25009829a4e4c913968320110cae0e3832aafdb136cbf5c65f0de95fa632986f4afcf1c34bf2c6512c39504e39881bb24de11e4a0957e38b3a165c94b57e182820b3abefd419283a5f7640f87c0a8ef57b470f4133839251da096c133000a04b2bedc567074a16a2becc191082942ee08c811721755f5e1858a7cafab0c2c58b57d39586) (ReplayFast.packedGroup 6 0x86c10e8215207a23647e0432d9d3a5d5c40c8601065a0b84217d757221a247c10b900c865b00ec48f88bf065a0cdc19c833d048a08fc2798885115a236488b91011e065b6c88e90790aba024c92987f5085e544a46cc2a1263922b619b833d22360a8422a4885866e0cec10e8211214a46448e590692ee25a0499c87f5049259d240cc6012eae009419b85251d16247c40c90f5043a08448a6904309e6082240cc91f0a3a0cdc29282e105de14c42d59043042a4532300d757129913ce28e85250b5216ac134982888bf1c3437743eb89564fa2017c45f07d62684017802500560cdc00e833b1032180427998d290330ce419d97148c030fac4d0993f0c02262c4ca83eb1342247449e84ab076e4fa44b888f92872089cbef460188be0fac51889a088bf247413983eb1342009400e802f0056117cc698337067613ce26b840288bf117c46c8601132a06e427984a907d6268439d891d127a20644c8941f27d2205c4b888510d9a13e4377872f0ca2267240cc3eb3289180627983eb099a2682279c3eb134251944c88885328512f606e81b901fd0fae1f584bd132a23e425484ad3281117eca4898a87d723e419b833b07d613644c3845f11b2031c942445f88be23e41f584d9130e17344cc84c3132212f44ca8729123a24f419c833b037213e44288817283e64e44c543eb897a2654394891d127a0fac05684f328962362279c0c711f1117e25e89950e5223e49f0891d127a0c5cca6860126da264425688ad12ca26749ed898d10321b9c45988590fca13e4279818908be122240cc601066e0cf440c48ad8e52138419b833d10ca22b437388198c62113a300d765097a26544c38601133223e440c936d1322221619d994928f2262a40cc4bd132a261c25886011332247449e8885130602b4ca4898b283e0edc40c881507f1260e25e89950c02266419b833906765ebcb79994b13062674ca7c5a30751512e06e93bf83722cf6a2584f8910b23e426189908c0312f44ca8b3d0952247449e85e50e524f84300888511261b9c318931c967b12f44ca88f926da264425691b0897b23e49df84cf11f212f44c88987095e2cf44cc85cd23614f8619d833d0d824f82ca6c91d127a0ce419d85dd0bce107c4c5594b88ea518c4c658298cf24ce4c1447438e861812ca4c339067664e248ec26712390fae19b833b08120fac4c359478e5a4dfe06f85e30b0a4dfabcac2c104114d46bca821b26a147668ec8262aaff0f948c1491d84ca2472a32c33b067a55fa4b2c339067a19ac334896528ca2632ca2c4c113412476134891cb2834db44c8576589b223e2b79c33d08f211cc4ce9851131912f625e936cadb311e4bb2546386720cf474cc14308d5247674c891ca7b719dcb6c4e99b276262c4cc88d928c65bcc4d0994127b6265474c93bf11f13a664cc89a10e4e0cdc19d89870b9a3a3c74c982f07ce22343be80fcb283518cca088d8b27f64fc4c8594180f25d5c4c156f3a8c6266446c993b13160cdc19c994100f2260ca2d8995075e15dcc5e961709525bcaca0c9993276262c2f180df3281518e4cc88d93276262c2f180df004a0074039808f28c62684ca0d9413287265426a88f8b28306e4399810123d61df442b888d25be180c2548585133a5bce32896f2b27f0cecb5f88f8a8c72664a31993d866e0ce4c5e83a8a8c764eca31898ab27717e4c9d546380e64f6c0998994a7c325c435f93e113214f6e06f81b9020247ac42b92df28c612a44c8936d11f120761ae93db08e62072c9dc339067603cc21359398bda107a9b6c16b26d944ae1c7912aa40f03cc90358b784fe62da90cd5c12576048c90c593785d2256ac9ac5cd16f164ce0de945c9db33b4476c593187c253f2c97c00d025d64b6a7e90f29ae3527c6b8592b8ade1a0ca79592985ca4ca2b51c2e52d455c960b89724873b1ccc2c184790739649e71d83f31a7564962558b36b24711e42c4839caf9f0224be74dff87e60f9c6ff5921814e0f7ac8fc49908ad5b2eb7b96cab23b2dac5ac830b1751646e33c80e4b2332b5cbead7d5158954ae28c952ab22f10f4228591587ca440ac89c0a101461712b88c6772e215e2e38a87070d713fcebc5978d1fe614dc7f859118c86193c299551d8f2e143ca8e5023a03e1a44811590f863e03ac05381b2b21b10f422a590b828e11b2c84c73f2ae1641e3a998a8b20b632c79a59038a2609f2c80c48d09bd63fe26f848d08a963f66438475190563ee0228348b0af14ec2af95949fcb3f843478fe4ae575cac8c04a09941a0b54504572b87ce3cc2a7ac2f729ea08b2a8dc5492a355af62f6971aad6f1b84b95568b8cee11b2af2c22f04c54e6606f847327324fdcc0f4bd785ae2f5aabec1b92d7955a69e0944caa730504b4554c78d065adaa44d53929a53f5e02c8fd6885f016c19a87510e9e10bca6350c3847e098a7ebc211010114561f9851521713f1e00f8017011d39662df849307b921862ce9832900b615c40245a58a46146c2d2463789265fda008c45d0aba0cc434786131f8e0044005836b100a1d44401888110d62184af286368a2b3dec1f09489002e145472c8fd706b2153486d4fd7a1b60e848614e598a6e0fd472c803d21b2113486f98fb21ad3f3622390d49cb363f486a451587c263fc223990132061454c578e5921aa0e0c08c90d71f8f))) (q (ReplayFast.packedGroup 6 0x17b43a080e90356182c2d1859711f60f1478e960125ed236e0d585ed310e113c074819d034a521cc00804902f9113e2f6874101d206c40d5819d09de113c33b9851310e610446d894d120a0344c009486929b5804a4348db8356113c27785ed0e8206c4c289841310e19dc09982f105a203a4076819d01ae25444a68905136a236c4c28921134601e44aac7372879241600e874109de06c42f6872105de182c4828f1d0b82091a4a6c19d01da03a422789510bda06acc09894d08364a124a8c0d50092521a4a6c7410c165394a43494789be0dea367c01d0da21b5478e444f8d9e17b43a080f101da06c4277844f0c161a9c35685a30b2e22dc1bf841f07ba1b4e26b86f4889f17b43a0860b003a1b4c36785ed05de06c40d284ef257a1ab42cb859d11f60f14482844f0da23c7498881df060125062b08e4a927f3a7c1c6916892573a24492c38d072644a2227c3c50db218a4227490583560674478d39502a9113e0799515048e0ff41ff844e8da71b3c2f680f101da06c42778925257a168c2cb837f083e16fc1ee46cf803a241447886d30d9e3c74492c5ed30d523c647885ed0e8206c427787210cea23ea482c8f1034a243c48286cb09821292487c1df03ba1b5c184490b88726142482c2f12ca523ee2f6874101e2107cc1c837e91e317b43a081b109de23c495e860a91e30f3c1e185ed0e8203a4367860b003a3c74b9698c891cf1cd492b48e38a8a0d2a46fc3070531236639c975a91a7158408c8e4a91930e5484648c5a3da210a300c72909ed118e231818f26f514c636693188a5b0904a2b451da3363cb489c83ed1e3113367468e93070e3ac2253c4d708ad0cf62c482d72e6d0cee1688e028673136c22b433783724dca0e6c27f054500be40f87e5076e5f649dd402b86020c0c0cc870325150096b4d8852803b00943009463039a00744d48955039a518c00e89ad0a3a11cc4c1894c803b0734a31851d11e2133400e89db327a24ac46c88e3121625944a084e506760cf40bc8995311625ac01786710e6a06dc16983230fd61f9c3e8886526aa1af413a84a7060a274c362897a803b1334a31851d08ea00744f2898312b1007647880ad09520cdc19c801d075601cc04691ef09b2231200ec8f1015a12a419b8339003a14c41d78073011a47bc296401d91b202b4254802b003a03544ca988b005e06ec91492cd05a221740ac87f100e647bc464889911a514c6c5e84cd866e0ce4ca784cd039a14c44db84d9121514c6a31851d08ea26ec26c890e8a5b0734a3185310a39133646c81cd11e200ac19b801d06720f8406a826f09b600bcbab80730a5a0ea42d181cd28c6147447880ad09521334298c8e308ea239a296c7370e56278a266c1b701fa47ac42b87ed09f20c8c49582d913bd073647884cd039a00ac00e84cb11bd1336a31851d067214b429889052c7a133447d847713ca27a42e6895f128e24761c2917891f723ec482c5313279237e26780d48a5b14b4298c4cf099623c4015801d2f9a0352296c4cf0a5a132c4dd452da8c614744788477099600ac00e80d511b2269228ec905099e23c4492891d127e00bc05684a9138e622c28e89ad2c360bac3a4815913920234b1288de8a3b14b428e84db0a612496492895093330ba4c8d499582f664da492c925099e2412492c9c71306273449282d93049264630d88f8931b06f40be898b8346055a4c3d5ad068d2606395943c92830c4c18b891d128125de113824692e31cd430149658bc617944df993b1281257e19b8339067a452422e912c928f0cdc19c83911dfd23ee26788fa923f0bac15148ff82d207040be48f18a5a1474a3188f1120a136c4e788ff037a05f498e81a302d2198c0ab896512ed23fe4c1895091e323fc478891f12e214b428e894713d206f498e817d0cc6068c0b4815712ca26024a3c91f11fe23c44c1895f037a622c0be802f02d20c2c4a3495593be25544c1c659263925c6296851d0d0e11d44f181bd02fa4c740d181690cc6055c4bd896585d60c2c017491f91fe136c478c90b08ea23c448748ff8996133c48f88fe91e30cdc19e88f10cb2115249ec2eb0f49247e19b833b2509236604697568a630cdc19e866308a9149633c86b489e706a439043638a925a82108c67905910096279833b06c60844298891f232a3664882833d2316236402080250a3a149400e81f1053e3e74867811902621e043e2827b055e0ac41049052923f0cec46c8041015a151448f972b2481247e1b1833d0676462c46c87ff0f16596c7ce48f9823a230617b827d23e61ed21b1c3630a8246aa1e0c23f214d0d8e46c80ad066e0cec20288f9235623641b183bf10021fd4ae443638672459c2da88d907ce147419b8525067a0d8c1c1944106ba26ccc2885aa86c70f9c460809500820d243fa880107820d8ca3189b291f30cf48ce48d98a62091479848ad82d20c02298c531066e0ce4a20853107060844012851d0a4a007445642db862a0c4c16d48bf83a200fc04a9406915b552404748858a92525a40cd22d093d180619b833d08a114c6279944f201913ce19b913c885f00e42a1954103cd0cb62da83e50ba9084619b83392e0e20643009757066e0cec19685311d3a08442178245080a5cac4d2442f8a3a5d5c29285ab1d3a0bbc217421189e6247c8348211041a22b480f44f3923e) (q (ReplayFast.packedGroup 6 0x254c3c781df03b604d417082c6904308440e188cd118e23540fa882111a123560ef81db11aa0bdc81a48d583b60774818421191de09bc0ef81dd02be4cbc480897f11aa25bc0af873d03be077499788e923d61fb448c821124de23d2108c1df03b60b44169821112c124060ef81dd02be4cbc46a88ed12de06dc483891905b22404191490782be077c0ee932f0e5e516c4bc48f589aa25e2477c15f0e7a23bc39f961b11e923de26a896891eb070c466895711de245449189450f7a23cec4586f69187516c0af473d8e7a057c51888c28e7b057c461873d03b2077412393cb2e5923be0e1824904e523ae16992289187077c0ee815f265e23bc46188f505ee070c0ef81db11d607d481a48ef91e6208447748c3918609bc47b88ea92071b2c3bd48f79186076428f81db0a4e07747e49031041e248484e48c391ee07740ec890911d606ec39b890304e2230c12380ad038603740ec81db03ba03fc7e4903123d6082c3f68322920723ac0e1824903b2076c0ee8273048e04248188e73041a3f22480c7ef0efa23a60e188d783b20774aec9402908b139427189c290831364992452b82d6130c9d9415f82be14ac49496530f7e070c12487e9a4ca09ca295c15f0a56271c29587e9095224a4b298937108212ac2588beb13ad21064de830b12e51fa629581d903ba1fa413882470e6e06ec0e180ad10820c2c4ae88d49083070c4ae88e88fd324a40e1824904e624a4b2987bf83b2077406382468a5724a4b2981d903ba267c4c987290a561224123452b896224dc4c24489838602b4063944b11ad057e0ef81dd060205a448881df03ba0c040b4819902be0c0c38189271252070c47588f303ea23dc16998c90a56077c0ee83030e1e0c040b4892911ee1cac1da87bf121e241c49388f3034606640af87030d7a1c34496848908521fa491489088fd31fa419187eb0fa251c423689028fd306dc9d588c28f7f070c42088450f7e1fc49c1926f0646240448481b70846230a295c1c3121e241c0fa89490a561fa24a4c2f503be07640ed81dd20ae3eec81790330dca1b842a185b720aa416449a844920a11fa62818909095a22643f493ba925b24b4483452b803a14bc28f852b0a4e0ffcc0a49438086377a49ac61b0f863532496c4a9095a140c484492984da23b2493c1df03b6077418183010e1a5aba0c1c0d30382060a476c26f311623b44918915119a070c4ab86f70f7a2512491c1df03b664a2490d88b0b4d24362c2860291db077c0ec891e91cb135cbf5482185c2077c0ed93288eff24541698944882b050cc0944098ca21ada152c34f0811070e15288ed0386099c46341c383860a9447682651235070e47682a5121a037c47288ed054a070c491830b0bc624d44758927082a208440b877f10a2220c494945925be24ec1fa89209253076c0ee84dd2e8e034c8ec4927876a5afc49383b7124213740698406924709a449648e591da0a94472490d9342248a472c9ad1231070e15281c312510a9647682690549238676f97bb1da523763a09838854b23b413388dd11c2239415298ba91cb24340ec81db11ca5f22152c1df03b2622c4a48659054923960ec81db2f85238646e890d11c22392486c1d903b615dcbe4821304323ef2472c8dd03b6077c994896d05a62432470c1db03be0764bbb932900e623b44d088e105a62344c16896691c30c8447689ad1342077c0ee90b320ee252c17b95a712e92376168890d11da070c4d081d903b609944a197731312253c177899711c223744b588e4932f1cd44d081b7287a25f406b89c12fba16142ee88e69313070c47689a111ae26244c989490e6606e4177937f1335253e39a894f119a25f606f943c92870b4447689a10aee62ec4a582ef1292569c4a7490d91da09940e189d9128626e447689ad0a56268401483db12fa265c91484ab121a5afc4ea494b838623b44d088e111ba252c46b494391da09944a149a9869e0ea24a1c937137e070c47689a1319202b4461890911ee077c0ed890128b247ac3f6926f1352250a4e3c979061627824bec99712fa0c2c4f349bf84ce23b24ddd03f2246083c7f149b783762de24dac0df130518160db9760838718140ee81db11da1c1c131819d2cb2070a4d9c2d90b0a239a302c605038526b60ef81dd06020c0c0d2870f2fb9070e0e188ec934b4d447228e4292870b4c47941c384ce6324b9684cf038606040d28942934701e475049a181e617e4bee4943afba1c1c9c8493b8bc65d7a49cc6cb0de524de06998c891db077c0ec88ed055624da476c9a11276268c4a1830b11da269449c49a985a24ca24d2c1df03ba22b24d1c65f126d268649b82eb03be07641518936921f05d4487499d83be077499749958be6098a4c1c731287925ee0a181c705e2055a4b5c5851295259600e97e325a52316462947492bf17e4b7d4959808a1514a6e494d803a1944386981d2c39252e0dd88fb8bc6239a46dd3c132564aca227c55f0a7a083c2c8401b803a03a407880ed036206ac0d284ef0e8217b4227801b0a5e610430e8627025200c40d598e925ee249422a401b91b623ec00d492b980a48a45f64925809a023a00dc5ed0e820bbc305801d0bda03a407881b109de1a9c95e85a30b2e16741bf841f0b7e605478e987d00360d644a58905ae0e24ac49283851d2123ee00e88db089e) (ReplayFast.packedGroup 6 0x342602194ae8eb317f42d64457832e2c041f08e1f1b2240f46a3820f1ab2010c22b8d090eb234343718d511aa53426580834f1a11354e27684eb1b864ad471747598086083c0f3879b11021854a8492491c65115e58083e10952115cadf949703ce37946f08db10f361b7c30a87589aa307943cd8799110221e46a5c63f0a26493a6a3c1971af1342638484e909da1c5c35895a31c692c3e2548452959356fc6b44197895213b427581970aa60a84670903e957f160c2c38a8c8de32afc5754197832e40bc38881a90952114cadf83050e121c5c3588b012dda1bc40d0818109d213b42758e1128ce5f4a0cbd05505de065a159c5612495065e82a829b0e2206a418284a90342060482982a10a9e40bc1688b0126120cfc1a78c170b5a16ac2fe8559032e0ed4ae282b3161e1b7c6af8ac91a960bdc6a34b0f8e2206a41828dc32bbe369a159c71103520c142548dc51c7257846d54197895206840d4818116020f846a881971c7e38e46a985d6832f1c5c0d782cf0e2206a418284e909da13ac2778d5f1a12370c6fa8d971c021b8cbe98adb03762af45478aff161e2c1c58c8aeb0e6219ac15990510822065a6afcb0107c224b46a9d8f310f9354658083e11ac2352c6a88d5f1aa61b8c0eb8615066214fcb995057a45e0114ad850558a9e12a427684eb25b240fe0f8801906f540be17584a909da13ac96c845906f6154ca5d4dbb9b7611746da4b018952415438881a10352213c0c08e11207e40bc580847515ed415681f902f095206840d484eb030240ca81fc4e9205e304c25481a10352414c0c0903ea0a71c4438495b8a0a311d437f86fb06ba1624b3b8398990b32142568c8ca0872e242568b80a07f40bc27484eb15e640ce57c84ad15e135f66088c18869b38cc6ee8d7d2e4256c41a64cf589da13ac2418cf4a05f40bc819503d8a7214f46c450339c4a0fa46fe502f89d613bc9548e2507ea34da7f1c4d70ca24c827e0c2cd059e0b8414b4fbb896248a27a3c493323d3cb632b86b4957f2afc5654f1f8ce25ad278ec0a502a25eca32bc6570c8e14ca786d68327253c0e30a853f0dc216dc31f88911dff47fc3e294f49db7567414c467b8cf6051c2354c278a961ab4afe4c119822304c2578c269d631b2cb434e938e4e1734a4d4e8d8cee1ad23c8c5610f213a2e06996929c9706f44c593b29c8b1ccc3014e4380e605626efc0dd13a1364e0ce9216986f10e42354a31839205524f4c3851e3d279e4a5815480db01b4b1b49e58b42166c299417582ea1b5cb7441bf837e032426c89a702fd278e9d192f693c30f742df86f293bf06f496d817c93bb07cc981856928ed276e078803093b30b844ad49d7846e559429949d589862faa4e9d68324123cfa4e8c1b926e919ee23493930cf60a52000c00131d5273e13495148f231e441b449cd8a4e15a42b38071006100be25785e3005d272e35f84ad10ca214430049c98e2a1c1c35949c78976140c0cd942281ff040407f805b006a025404095a9016d165625899348b2716542838592938b00dc04049c38ad660324e0c4430c4604a200ec01d2f9d26fe00e991090c300744304655803a19524dec01d30bd26e600e987893630074c3e49af803a61ca4d6c01d310126ae00e98b0934f0074a2149a1803a60724cfc01d2fc5266e00e9832932f00749f24993803a55ea4c7c01d2fdd262600e8f1c930b0074bb7497f803a44ca325c01d0c951d7e00e875e92f30074b134975803a4ae24b9c01d186d25c600e963e92df0074a48496d803a51fa071c01d01c525ae00e946c92d300749794967803a3d1a4b1c01d27bd258600e932a92bb00749604957803a4a924a9c01d252d253e00e91e6929700748f24949803a47a2018c01d006114ce00e8532916712bc2f185cd0e4e1afc01788b30dcd251626c92ee8c5318a42478444926f007490f85c10ca924b636f85d68ee3486c36f87710eea220443f863f1253144c9284927808652ca491c271011d23762f688dc9243083c8da4919923226bc4d58475134d246e2c298169233246423c8473139524664ee84771389245608b86150f25244604694e2921f13649d449099db6083c78344f3834e13ca3ddc51b0f75241e0db832292030b644b548f78bca25c219ec66b067923d638e98d691df1b2c78648ed81be4f0a474c473082d0a36297828c91af0b8cc5b48d58e6e5cea468c53d30a9233604f98a0918f0514c5a48c3803a09240e1933a9043364c22c47bf8372558a3ddc52313611e3e0ea87ba851b19f4146473da06208347394489a182084628a8eee81d303a4901415f8e7a1efc0e181df03b20774410815f042206dc1238915015a500c8f587ed05460b4417783230e6224c2108c15f11da246a0afc82111da057c477873b0e7a070c0ec81dd04221e3c4b181f5126e091c9438985131e122426a8992891302b40e180dd037212ac07f84890eee1bec95088b48f1f1cf40af81df03b60504167877f89b650ba108c1df03b60844168932905a2077c0ec82a30efd084641081c3042249bc3f7877d11ad084641081c303b20774108878f03ea091c0569403108b06dc3bb91eb25421fb445a86fb06451e3e39e88f702bd0846477821110421cf40af84d502be1cec39e92870f1e058c4e8478f83be076ca638845036e070c06e831703b2077412380ad1186))))) (q (q (q (ReplayFast.packedGroup 6 0x4478e4937802224da4b2c01112c93646008990e9b130044b654d85802264ca6bdc01131c135e600898989ae70044b1749b1802226c26b7c011307d35b6008962c9ad30044b7b4d678022610230ec0110c39358e008938e9ab3004483d4d51802259226a3c01125a51aee00886ba8c4f00443134d438022517269bc01128c1141600885049a3700449b548b7802222da688c011260533ce008929c9807004495e495d802225725bac011243d2d4e00892688e43004439041b3802206ca590c011308259c238fcb7116de2c845bb8b5307d62dd238bc01100da0df2384d45f206513be29d834a8023384438f870909de387c9a68011072234dc38b82451af11c262778e1f269a004429d83912b5601041a587fb0fee22043a995930e2e1c2495f85171b9e35e49d28d99053638aca848db88e13387c0088391269a1c5c3848d6e8e2f0044107951a8e13387c9a68011072214ec020834b0fee1d4cac98dc90ff62204ad587090e2e36643588df70d1e542437b829b1b6913bead584ef0ec637b238fc011070a356467985411c4913b603193cc802707d4a0e40119bb2004470880131806382a009c71f1bb238ac30980131c2e100469b95ab2b9637b422e8d59023200f4ab540119bb256acae5871f0e1213b438b94e51c3e1ac47088e2b1bda38946888e0b07161a3c29c845d0022337a688cc031bb133d642f92329897148c28d85a89803301423a8c00978311d45e081f518951c7e38f8dd899e7004c70b935b1c161124adf8e2b16e636e2663c7970ea654f2661c3ab0ace169a660c253048d32f628d85a6982f1004b234c038026111c70b4b738a8a4d12580c2d92e992b2699182ce93bb4f341349322926b4ad422a492380720834a4248098722546a38fc0132c211c461c9951a89d7018cac841a187160682274cb0f30b63c9a242d34104110e065fa8bf7095a2ff21aecaad095a2aaa0d7c8232c1d06a62b3838083431174587950b2981004eafa801303e64d3400987110e3e1c240d489dd03e651dc27684ef266e0684580834f0a961ab499183ab04d24f3a0d4c4a916025bb40d0c1af034205540d4801303e62c0425487110e1213a40d084eb06ba51dc24286ed180512160d084a91602004c1ae89231c3d0d761ae84590a961ab4996435da7020d54c9b932c8353004c0ed8b0103521b6c1ae848510120d5c1aa932d1c3e56ac0318925037e2b24491c38b1c212026009930903e61c7c388870913ba51dc33085aa890b13b40098b0109521c7c388870909d60d3c22c837b13ba0084170820886bb1964404434d8ad216a20d4c35d03c22c041f084a909d213b40d081a909d6414c6ac818110122c1c58984850cb22bac58c834f08ea0dec088834c90130d740f084a909da13acb8682aa890b13b42779843160d0d762428d7900264c2496c8b01069e12a482994291592202427684ef266e38446f6835d160d202625486e31c71121600981f316020f8438f87110e122774a3b84850a961ab42d58383069e57fc6b696031a860444684471b85ee24d2242c01303e651dc1509054885b585490585d08567571c1ef40139a8e004c708419784e22492009c4851982065c70f871b05661ab427484ed09d656ac40498450b5a112c009842d1bde120c66194ef1979004e70585fd16020f8427684eb08ba32f4241801290132c0425484ed09d613bcc22837b004e0f7c20144859982065c70f871b090a38446ec83851bd91c6e27684ef312d121670881971c3e305c159844b0d5a330458083e1035e13a427681a109d60554c2285ad090a20246f78483198e11dc38d48099c1613a427684eb08ba120c67a871b88f233ca242c5fd16020f8421680139ab2010c19881d109d613bc7058dfd1b220464ae283df00ba368c71280910026150c2db887f0ba910b60398b0106ae13ac277842d07be007c49141979982065c708838b072e346caf88dec832f0acc66081972bda083c0d781a10e363444242471b89d62dd2242c2b3032e112c7058335056633046ac81971012188c580835503be1c6c2bb87170aea14cc2d880430a7a57b4107848503a22dcc215885f30c12dce2768b729013112c02195ed2c0e48846de8d511b7636d4404925c9aa306bc0d08d11ab9605520cbcd59056657b40cb84a909da13ac688845106f656fc0888d51008614f458083e12b620d12688c2b32bda083c660853d16020f84a4b95eb09da13bc6ee8dd3072e567c6884d61951e2a246afc4ad150d354e29d960a9aa335b49108db09a9f098c1394cc196020d3c1c1819707c212a427684eb06f604446608d431ada342602295b10fe533062768b01069e12a4275837b022233046a7804302621e1c3cd92430a863782660d93116012c3e22e925c959313a45729613095a2baa2e8c5472f050ace1598d5886bb13a4277847306ba33ba22bc47908ea3302159c457032e2c041f085d11b12358c6c2853f03a61b7c5878ac91a1235cc6a88d6f06620aca6a8cb0109525bb4ade4d099b122b240e98d85076a35446844ac98c2618545648d7a9aa32c0425485611ade305c2014d0986662c3c6c4853f10be22449244b0f8b6a16dc6b995c51acd17462e885430a8e38fa2e8c5d1161e56fc4a18dc48ba32c0425496ed0086115c58083e11c4a1b7c68492490c82144c34385ad0bfa1744686d4ad10fd) (ReplayFast.packedGroup 6 0x1564aa7844b012d065ec228197047a1c4c17f8d62812f58242fe83e1012e0ff412340978dae211404b909f2126426c2dc8f6a908b432c7bd90d921ba16e60219532812f0bdc04b918722fe150c817409785ee16e404b87b50f9247fc7d48fa510ea1d5e37285d68daf3f248058fcf1322400a0fdc26f05e5004e3ab83a7003a018c2a688450b561594959984519ea181c30484ff00c2017c00f876329ca0f8413481fb1aa2004c17a8d850dae1aec1ef8407048a09047128bd318d2115c5894c69a356403484c91810a86319e2db98e497a7334c67d8cf118d234144748bd28027007400f83a7108a611467a8269047a553c031854d0b5615949598021053218243ab81fb1aa213fc03080570ec65394633844b1c4a055c0de8cef0546197c12286d9080e12041da8d790026115c669847319f533be1d39395048e233437b81bf233a435c84c89912301319e27f86f5054e1bdc5198c31167e2f8419e8c0a83f70e9c00e80630a9a16ac2b292b30ab2553c2fe802100ae53941f0831b1b1e38846e582990bae36dc43a82b10f421f140fd827b0416381c6ba844b054e4b623abc7571c421b94709475799ea09bc13494e50eae034c725475799ea18241d3854d108a16ac6a8801d00c615949599845003e53943ab8cef080e09144d88c671aca082c156806c9acb418c372905e99df0f7c24c84528eaf1d8c00e80611c4a0e9c031854d108a16ac2b292b3308a553c67a86070c1213fc010801f00ae53942258157033233bc240926309420a6411e83fd256235946bc8d8721fe3e0c78090b3221641dc198803d0126045c3ab960e9b0f2d146328b0588e611e45824d79a56246747988fa321ae426419a81192a42024c01e87569acb568c82e910d21ae0ac453d4cef8db60f7c20382451362319c5a28cef2b46469c37291aa99df082c82e905f28ce3192633d10f0dca444a4d8d0130dca403a422ccf50c0e18241d384ff003a018c030802100461d8ca72854d082a639c2cb8157033e071c0de826918ce33bc4d886b5108a19649ca881d06ba417c887820b201d33be303870d0d4619cc4cd84531aca11141e485c4908b1d8c20a86090d6a196440e8a331816307c5d98bfd108a2f82633cfe312b92f3ebdf8322908b2114476401397462f3c633801319dd35962e18241080d33d61d3801d00c6018402f80210ec6153402685ad0b525f0420a98e70a46159467a80e511a609cc131822f047e090414c8e4b1a830a8ca66481d966a2ccc5948b2f167220745034d27854636aa67ac5650a4616b435682f102a21abc22982731af2111418f849d1ac5234e0e381568d9f0bfc11e45278b6a0ccc29f861319e9065e2d598451aa20c6c11e40e786361b3c390401d9c66159402683a70ec637949c388d301ce53944928527207e065c9ca8523021203dc1f08407003a361c6938d7f1b02545c6b28d410dbe14fca16401d820e071469b801d20b13796469903f08a530869d692b491a7039ca7283a7124a38cc81f8197272a15a42ac80f70ec6111c20083fb1eaa234c801494182320ccc2da90151da63ef404a803d0c2614fc4a048d391a60ccc8008ecf1ffe3fe47dc86130a7e00f4abb85b503a64fd2469c333202a3b4c809900b1f7a184c29f8095007a16d44694c0188ba0464309950d161d06fe0df8c0081cf0e9c492827101cd06fe23c84771841039e82980e682431ce475886ed0e262c8422940e7809a0e9c719903f29ca24940cb85650b5a41543b184150a4e148c0e28121029e114c0df831f01ce34dc6f241bf8b5a4e5c2b498e70a4e06fc819505981c600c422280bd079726b41e580aa82430714090505585e21d1435a5053809a0e9c71985690b5a639ca7289250a4e06fc81f81970aca148c3b18e1f099612fc82985ad05e2053c3b18415038a149c0839055063638e40d950558ac6218c6018e2b1c19414e20a8687038a055cbfa86b5034604f43a28295060a36ae6d58e2b9c562a8a6d5d0d71f4646b46d5910ca0a3041c0d94121afea114c0ab8121088a068c4a583cb094940fe0cb8e330ad2158c2938523074e249402681c529ca112c22682710b5a639c356865102ae068c0d6813d12962dd414a903d2aba218a81ec3cb094140ce53c8aa1153a2abc5538a9125462ab20cbc3a7124a065c32c82710b5940be2db95e698cb3194bd04197874e24940268e330a4e15a429181c5032e16b4c1598e729425fd44a5813d260e0a641534197874e065a78ec4ad15c538fe69b80309c7305c471ac16d006138ce1d389250a9a5522717c18708a538aebe98a9f17e711cc5f94df78a9a0e9cc3d804d1bed3896c2398131bd9387e26b94e49c2f029c1ee4e11af625102422c2d303ea2112705c31d028206ca700c72f037201e4c914dfd838a039c0d94df7b0ea600200ec10701520074ae14df585c24c026f7d311080937b62a683a70b55379622288c3135a06ca5a6cb4d05b25a326f0c1c91bbb050c0ab4dd98a92476a6e9c9671b9f230c1314dc980d6019c0d945f1834a4a9c8ee85f108493716ac782469b8715249a24dbd8a8a4d726ddc85b25a2238a6dcc0a5036536d606f85e3287536c61ed83d90b7e128a6d5c547008652d4a6e88970f3e59726d3c6770d7103a638a856f01d20df26d1c54303c901b659486f705aa2cb2008c01100d9270e00889c29b2f)) (q (ReplayFast.packedGroup 6 0x11527fccd5125113f8e996947c9fa315a46e48daa9a071cb434f47258e5e1c946814fbf8a8a1524bb5902a9f7318746b38454962f2c5c2568b0a9f431c5438386b49f3f159cc234f9d86361c84760cb531d813e6e38c81ad08dd3e562e289ae9ef346ac751839322853dde38685c50cf93db638685c49b4f1d146d343c7878e480a79dc01106fd3c966e482029e4719f43904f0b8e723562779c2e127ad3bc668882089d9f0b04390467b830e19ea762c12900613b0636885329d2b508433f853293d327a4785838b1e2927a61c889e89ce346e434891b49cdf5c647cf4e339d7e3b141f28ec08cfb1a0433e85329c5716fc3904e25889a1ada352c6a50d561c82184c7210612189c3424e1f814203d2702d69d2ce63a3c1c38e94919339bc70288c91ce138161c383891ce937b6909928491b3372c38688d89bd3057c39d898f0ddd37962b897949b97194c6dbc7390ddd36ae10489a7129e06ca6c3c1a5033a06026bccb6b08ea2d8a697c17b02f206ca693c11102553416142803099f706f483e4cf58c9a0ab2678c28f0a6533be4cd895c917314f445c953c98d314ecaca4c2182a2053c6b44bd382a2053c0d94941934e06ca47cc10b020a06ca45fc1a5035604a2416c3cd01551bb64a986ec905726e404b480186360a146b480308f9b252c91d47cb934e060211dc289047600c23dad55729291b764d684a28daf3084a73460f8dca2aca2b0c03d0a4f1e243b99378896f0464c7644a58a4208f224ed4f903c5120e37286e3237109f638984a4835f1e7442684b6832f151cb2e411388ba120c400882330960034219410d8c2652fa011c5b5315500760df86f68027007403180610042008c00f80570ec653941f083a70a9a004c2268447080212fc26c83fb021a06640bb811325b208fc08a829b02ad047608c803d2b1202d208ac2f50606483c36885330ab204548d191a521aa14fc30a811d0662065c7cd90950b6e24520cbc6150a7e16d43c789151ed904768af878f2115045608a8197035e186c08e827d0f8a224424e923522c5127630d85b52bce14fc47c9090835f3bc47bb959b2191065e0cb81af21be14fc309878f20e506be2da861b023a579c13e853f0f961f1c41591f12c1e1ed48544197832e186c08e827d0f9a20b4b0791951e4a566c7ce41979ef2434cacd8ef2822b04548c390dd0c36047413e87cb0f8e20ac8f8960f0f6a429a08ad16122fa431c847861311f1044e17a876303a2065c0d78113093a45cc08a9160893b3e4c2a18333823252da0d7cff922e206bc7ca419785ea0cc40cb83331eaa40647df901b200a3f442b0853f0b6a2452199cfa1035e46348e18f3b21c6151c08b88be835f010c2a192430f2a1e6c3cc87c5110221e40d7918f2cd243320d7c543248a17f42d68687234a52d486a4197832e3e8c08981af06620bd408a8f7b1f563d7c2da85430c2a04742b08792835f3e747cf8ec11ef24d9ca83960e832f044c08c8043032e06bc22e91870a86490c3ca88232c1e10d430990d2835f0bd486791952b1a555445441978226010c08c833105ea06bc0cb8543248622fc3ca8f431dee1f14ac641af8226010c08c8331022a150c92188bf0f2a06bc77a41139eaa400c08981152041074617c8246822b3cdc19a811522fa3e5c7ff8547023222fa08ac095066a117408a8fa92372074401f81190c2663c20cbcfb1239e3d048c991bf204204641998547117d04363b1801d002653941fd8447089a0e9c031810d032d10467d1919d1e6246acc77900c832f0f848d6919d22ce46048d5905d0ac21272086c01d032e346c0a8801329ca0fec2008447089a04347919187231245fc8818f990a7e1a4c01e94da821b00740cb810d1a35103e3138294822b404c7aa811392823fda086c333003a018ca7280130802111c226805705fe04348d28fab0a4e3ce2086c01d00c653941d380131c3e132c26c81b5021a071c2a68151108a0bfc199876300c238942008447089a017c010805707c21b5c7028e0920b63e8488591a322ca3cbc34985b50a7e158404a803d17a609cc2fe85d510ea21ec400885f0e9e22041df860f0c22044c08a86410822103c36e4bd3824209a4131822f0b5208fc291900b0532349a422d2b331ce15942d546d78c260e9ca7280130802153400e806300ae0f8417f86d70b6a14fc24e85591bda16a434385fd0baa21ec440863c8daf0ccc7d48f370a4f046404a803d1a5e48aa24ec2ff0c260ccc2da853f0a4e217c2fe88910b5a1a1c31e42ff83a2074c0ea8fbd047e40c20cbc763003a004ca7283fb088e11341f08319063e363c0e9808504e617f47138de91c42381c6fc85610a4d004e00e80850025048630396ea812f16fc1ef4013803a018402f876319ea1824303801302a2389404b8453032e1a9c09081a7093a2c82090c3a7032e33d4304801d00be181c0098151012e0bbc01186a701ce53943b180611c4a048417884ff009a358c7068e8b1c55065e2a683a7003a017c0318cf50c12181c009815105fe025c229876300c23894010801f009a16acaa78565088a09a49318197053212746b18e271c4236dc7818da0893b127427942ffb1ce382c2d585651ae5025e00e83a70026054467a86070c12018c02f8021003e53942a6804d0d5a57ec2d5856504d2065c04b8d731c15025e2a686ad0b56) (q (ReplayFast.packedGroup 6 0x4122a3ec22f28f31eec14c545d804e51740d95477834a0c1aa3ad74d15b151b675f92429387218c4e1546584c617e4b8d54639fce4822a30c371078a14ca98ec1a32639517e4e78246a85b1164a168454a7bf034c2f84f778e2a3dda9abc51726ad4a5e08f9296a6bb17ac2ba4f878e1a590a737d35d27bd38ce7198e6f07da0fcc7c3545d859e05c4ae0544b9c560f5aa21cb2d2eba2ce29d6d3ad2575510622a845931be1234ae3514dae2e188c091811f229a0a4aa1dc6f728762cbc2c28c06a8771624c03536ba6d65dd45c28583170d50b62488444a84338ac1ee45bf8e6a25f22ddc5bb0b7e300cc5f54099fd66314769540784325262a01c04b26de4e942a986b6a32b1cfc8ca4e2b8b7638aa9fac0972c7235629f4d92d1fb5113e227853d2af13bc66ac8ef0a00b401422a53e5897605da9f0cd2d07e6374275fc0471d7d4d762c4935d19554f7e9ae8b689e470c7479153dbad060ea29eac2f92a620a629a6c23326994f2e33c896aa7872d545af830b17114ece34093cea747148428c85a8a72f5b3c4104ebb80823aea75fc03f00863afa9c8c16924354e3e37080b2a71b1c3438186b0a7073f9cc4695148c5f109438a870f0c5e25e265ec52319792d5e1858b56a6ff067c0be4abf957e2c542c48a8aa6eb44f49b9d3ed20194db64bc8424a6d72dbc65b858519694d762c3858316d54d4657a858515ed4d360ff8532a677116422a84bb08894ce62c28a66a6571614563532595ee2bd42c28a82a4e714ec939834a9db7115415581271db6111298ec19b02f9039e3a080e68477077411d4fc182823f024d5c15f13554c262619408a5570104aeb47bb8a521eea796c6d11e591c9639687249bef37dc009503d8c4658220b9c173207937d60a08df4984f0a7461342fd8c560bf2897c3a53111051e0a39710a1df057c2994d1183e63442457c03b115d087e16b821e936f178c4db504b8e5a4e32081c0430205402634190089f6b06f4c05475f83be1d7a4b5d6e512d53e5e90496829bdb0f846f64f91a55646aa7b9d91522253da60188cf182da33c27b2c1bd26361f323c8c40d1ed21e442a0931f1ef63dac7818faa8f230cbc7b981d51f223d947c08fb51f2e18542a2805d0f213e4698f812d0a1615143c08eff21dd3da6984904b025a3dd47c88f031ed1412e3c087850ea221e4c24904b2ba244ba984cf8f22b6421486086150f865ee2981d59d25694bcea7382372dad40660af9018a5df539c22a52d3b1fa322a6cbc0a11b2d4b4617092b2a583115422c84c3088944168828404a57f10141ef92bd897e102a863d0c720194ae6a90958504f5253e16596e5129d3f8e7f185aaa5632cc48cd8beea54f38c42e952a589be124422a4997adca265a951d2370ba5441e1f29106a53b1b8459f4cf182be33c41835297824606ca796c287060521862cb874110c23cb2944c02702e257a2359c7410d652ad656c82d7156935be0a18d6f270d49a6b8f8acc9adf1c646b7525796a22d0416a8b58a4a72a3c928d7d714fd492e142830099e308dc6788304892f125c26f52338a521704829872092932524236501992c24062916c15f133e1ab498c521f933e4c625e0c479178131365e281f51899486e052823c91d32d8c5b08b4311d22c7a8f9c4511a6e0dea314c62908b1123e2478454a3df5d748f4c4b115b5479e20a81430ec6056a74ace950e4147964cf8c029337266cbf24dfdaa7207146e48dfd040d477639d86f2a3b7029c1ec51d99f3a0a628e1c59f0a6546960b8907ca3370b6437b51958d961c828c9c70f0de53e563868f94a32305b44b6518f8c1617a42f58654a31b382c053896ca3171504be285d4a2ff11acb668031079a14ca743cfdd2236086c743517da9c2490a8bcc5e90bd6195c4e45165ac3e45928b8c1f3040a34466c78d10a2cb4f544b051639f4640348d591a72a0246028b0c9c31e75432e3a086070d4e039a7a3c7211ace3d1c8654f0d9e1a531a87cc7030e1e182a78ecae51e3a2baa81cc207003e20aa13ec1a704f93f660d180ab129d385e2558a86993f12c454442fd85fa048c14c4c9d863a253c01881b302460b3a380c9ad1c2d0386070870098930aac9a78298977f31fc64a8c49193e23a45df458b8a76578c2c54c6584fe3bca1f5cb3116562ccc59c8b1b07d62cda630cc6508f211cc63082d3193932c66589161196d35be6b798470a653aee0228eba88d7051c2354fb7a0723f6410790f89d97084c10c8fb692132424765502da05a083c8414b4996920b545b0516188ea32ca8afc99b01cd453618d81b2937f057c4df86eea2731cec305870f2f2144ce5468a7b05aa29fa896c70b0e3a182a88ec7052b01445e69b8454a20b0f7c24a840aa203029c4d683dea1eb00dca6d50d387fa591a867c613023263e2866d04107ca413a865c5bf0db143264a58156a18f59f47f54f739ee641d48428b73216142ce0af8030a14b004cc598df69a2b304c68a8beea12b185480a50919d46085c809508d96ba5d745bb508b8d060534166829b298d41ee1db941ca0f3531c79f939297af407c10e8e6080db01b437b82d917ad41a65a78b6d05aa2ea2314c62908a9414e2b28684a07f187431382aaa06719f49eb502f835606740ab501b8cfa0b3a80cc5c50a6511ae21e846aa00b10fc26f50018daa1b444f24fff869e) (ReplayFast.packedGroup 6 0x3e8aba8c0192ea15d968ce8119201a32cc8d45725ae4a2b6a8b4c38f22d15d7e1ae8c24aeaf5d5c552575b982611d4607575789562aaaba3cd8701a95cee0318924ae6f009c094844107b910860d2870108415cce8d9868f235d5cb65448a8d08ea2a12078d2092d0603c2b95c97924055c9e8eb8030ae4b12bc569571fae3e00f40218ed2ae3f3d5401f8ec2a307460c807909b23664b1c7d2425f84be080a9cbd753272d5b6eb6d82f2a9730c74a5c556d803238feab685232ae5387e0af8d971c3e38fab8dd59d07b95c660768424ae2b0c6c1484df383ba570c1e3c03101da0f1a65bc391070a37ca659c53d296d32be6598cb5196e31c45b78901195d5c460af954d13792f6e3358bda9b9337241034e7d870e39f2b83cf891f4e5c161ca8e54adf71e2c09649af935e4e1a7b4d0010609338e0af951501523da266eccdd19c501c60388030adef02fcb79c0cd00615bb605f80cd037a279ab74d1e915995b6e33e967481e3108420f80f12f115b5e26d8184ad9f06940ce817cad9b2ab457b96cb88ea2aa2b5ed753059d221e2c185ff110e340ab5ad7052d6a0e441cb8e88ad6b45041c98ea0ad5f0c6418d94cc9d6f3adc106906e9cdb086c1078e6c9ca7083c72956a1a4522cb2b4ec20325ea4d02b4dc4d928515a36a1d801d23515a1e7c4951b1ea9273618081a3139931268cb8c4893b71c9439487331a0d03b607689daad030bb4139567f9d4a0834832567da36e45141ca8ea4a6074c0c95d56778e0e15d2b3ad7e105e5347e6ea8e0d07260e4468f5673ac8611b2b38cfeb2082083474454eb8a8e53ac921462b8c56515ab29ce8704e559266e78272959319f45645525ac7a09ca447c88f2ec15376c28922705e5405e0a1846d1d2b1c1474a4be797ce2fda5abcba316ae2d9a803c5850bfd3f4e6088c3085fb549417e4dd3850a374a74ac70d0e2a3a527e2c295027a055217ec2051e4a0bf46884f5d824a3d72733ce67205208547e24fcb82660bca447c88f0bfd264680b8fcb200e26447e9545da9ba3faa61cd45d08892ed683f90b92262264489d4b5b976a2d6c0fa8c38ac871c3438a87191d29556eaad8dd4ac7f51343b08e86ac7b3a1c3b09206ac735674a735637a7021d841d4562f81520bec11e560387ce0fcc8cc55b984fe31943868302a4d3137cace9268a24344842ea52fd8b6a5502899cab52265495602c855f25f92ad655a82d905a62aea794cf2907ca3c521e7c3cf0cf9336e672847719b53fa63978fe90d2f1cbc34b45058a0a580c92a49dfab72277ab16c9530ddd1c5e00881b30e2e03b40184071929601c2b13c67d2565587e9ec8b62939b557418081a513995876b3f85d6ab73033405f894b260136e60508db8a4ab1414adc4da38bae49546d1518f819e03044a54a0b82be463a300cb6d2eba2e8a012c729004a180236cca19141a0c2c505467585f61b62339c6750ce5389e3708e269a47348c3708d20ac3716dcaa04e2d87e6010471655618b6e38b2a5fc0a307b9448691b83489713057c39d94be96ab2d7c5c4945716a93f660d58fd8a213189c30e82a6a20f1014ab09105060d43c688490f107de441a884d0fb22420f8c8844f9d82be3e743869456921f034c4874d05a60e3414181561584d25a0a58ec2d516394bf697e858eac27192432d8532a1ef0a64a73990aa1e343dc1f490f0ac2335a406a560982be254c98c47438e860d62aa0c5432a82490ab03d60101a9580e11b8532ac03027c11c85c4809f013c9b752a38a824a8c1a5443b8c9a10ec22a55c7ab8e2cbaaffd5c3048d57d62db842eabe32b9478e9228abdb5fecc4b55eba3563cc41fa91a6abd3091415655e387ea3c02a70d4e103cd3dce7b990f287ab0f5426f55e182be0c6c7ce870d2032189c1814dc9804237220e7c44d039d1b662e086d8abbf4a5c14a55d9838e1d2494555d782864e4cc238208926f077449b46738e1a19cc80c55cb8b6e62aa504ca09142d572659a86f708ea2ce279dc5671e75571e8cd8bec905b00c44168532ab8b109407893ccab7f41dc9648f00ab7b354429955778a9a4c8a7fdc67d05993a1e2fc95bc97af3a1c5eb82192aed3986730838f1ff556f60798262ab73503429955ad88960ab26e4c01f02ee3722164c67d0591261e4c3847e8293052497a55ab8a76150489155a9822e3422acac54b0b4d56364f285bd0b822dd2ac2c1a504c5560694b8298a66f5a0c1d54641a9ce114a31dc6410a1618ea7cbcf97266d55ee8888e8504363f6aabcc4ad28f627444288191107a4deaabbc2171d5555ae6e493ccaac7159c2d4555782460c1aaaad297052d072e0e58745251555264bc841eaa6715843f1830caa634fb48085521a4a664642c29474a3df5f4c8f79268aa271154246845897cf2f9c1858c30aa1b4004181550bae4e38d418050e1822e046487055079baa35241f98e20a90b1aac30e9484a8832084a205501881610142498096a9f33844a2754ef98fa161463d5469a8d22e824e1c9c306fd31de63f8c79095a31daa6ec39120212f8e5f18c0aa8bb3cb40bb4c9da8ba3272490c92120c5530630592e52df52d561858b54a97f192c30554af935a476aa56d7250061526e832820f236d359e3588d6713c9425684a8fcea93314849828994a92f3d7c7d3820f1ea95246b5e860aa90b1b64352547f841e)))) (q (q (ReplayFast.packedGroup 6 0x3a62268f0d01d243840748f0d0aa22104a7140e9821e03a432c82f104f6057c0a781c5020e5abca6681b3070305c48c841cf955a3c74baf8381162e11ccc1a40e9889a13fc0e7815f04e23c34c1582a105d6193414e827b05a2113422585510c621d3408794e3029e03a434e8d150212568c8de89c31b1e35fc1078e369387041ca7182710e9a07140d98107010a057c20380a712da05b44e1936d2bfd345622595051a291a760af8e0d1a2a1a747d691bb203a471408c8cb281d34b9c74c80e92ce534560e288bd313e25b234ec07304e20cfc78e8dd30d3a042470681c5020e06cc0af8407014e25b40b697d2821f057c78681c527a2345408741cf84f6154433186a11e1a11340e292a9277a073ca7193a0a55309c42a893570cc614bca9595fd05a218c419f81c504da0bccb6d831d028237f40aa81a500e625cc00e917ea37b3c746e99467160711dc581517f99c63c746e98aad0d3b1a7458b50e19f6a0324a494fb98232532268ac1c52926014405e89e699ef568c57085850cfd338e2d6943b23892b866648cf708ee340233fc587199503a633f966b00ca0f14074427b838a140432f86511e1a112c671835704da09ea406cae11f7109ee2a881c504e234540a793a5010a429417994dd055e2034a1d801d1f5e46f480f90e721c257e4961827a993b32fc2c28587245231f2406c2f303be0ae415e8107063a327234ec583101a1a72570c47908ea2b827dcd70115d1338e2a881c529c64f449718ce29e1b023470fd3d1038a35760aa813d027e057c4b1810e99c7382c6714d15a7a207149718e0b05e5338e13682f2942b2e7c5c185cd17451e465088a150b9a2862221c1ab025203b20a2c443028a1cec0af92690ddd110e2d19582828b0514221826f05e664340af826920123c349c9837726660c74671808b074a1e443af90f928ed338e1d992e30b3e182430385048f23022c0a891a5006119ce2769336859f3e7468a414584d2110c13782f3063a115422c85fd0706057c16785990b3e18243038fb922fe14cc2d88d5d010e022c2768151272a0e940a2870d19c619cc1239513137a0ffc95481110f21357622a82f3059e1824303859f0b32050497192f70a0a5332167c269028244741d983a91aba021c0459683059e5b7495d4ce39c3e338cc9c517fa56a45fc95d5269931e43e2339c6731eee0bca8bfd263057a62327ced75b0ded3b6e3048e2a9abb0ecc1d48065292120beb9e8ada8887110c0af845908aa522c170882f04820aac3dd975329ce3b6c29893331aba167c30486070a0a57847ce83ff254935762ab90f9076640645dcc087137920be134845508860b841558247105e16642cf92f2905f53a42ab83b307524bcc0a8808701160dc470f44438bfa0b441c1815f03de07b414d845908aa20bc2d185992c12522c17582e104d208fc12286090c0e5e64934990107c22ee4088843d0886414c29985b11c563754684918b1ab92ee622a84593202544c254815f06e65ec41d2808722fe31042228fb917723832bd8c45525c652a41d585051f723d1c2338820a4d3101480284df091e4062417c45508b20a6c0f6815f07660ea45c4912d048a01941378269047e3104a45979902a2053c93499011eba06cc417841b01e949a622c9285080a49a2bccd435037a5f125dcd253177227c2b8ad08501263c5ab5ed1b323624364781909a990b456485f90831e06455a4a4c027087a252233dd3930cf5051618e87210c520514b5e4c2b990a12c4615440fae2a103a910d0b91fd641048a092211f115d5e26b84589fa72b6456a847515a128a651486f6982330447e94a63810e279a530ca6308ea2982b3bd75715593b161588bd49c6b1c14b3b4d7d934e3b12615cc850956328a608cd7d182212ac6154c9faf622fda584cc9f151d1c263848af3162612bc5844c418602557471a4bb9afa651d423a81b90e5e13e4428885d25421fc49378acf177260dc62053ffa7fe2c62514ca2d08ea28a2bcbc4b1155906a60d483aaaee7084c808557baaf65dcc75082191cbd5dce10e8217202122fe13188bf1b9d5cfe1b8936cae4f028c9b64b2b96562cfc1858b2cae231da40058080adbb0a24b9354158a7a50542c8515f8b3a457a4f0c52913c122e61c388b8ac87590cb6e562faee65cfa9ead4ff2e214f2e05293d4a70b0b8c9e552338e664e1212fc06704bd170e2e1962e93b713c44ed51958632465208ac15f02290c2618d83089fa3076c7e84dab83b636aa4e5c4e313953e5638a8f94a31b16f4919515f8e82457a81cc1c5231937be0ed903893c314846f7480183be200245cc21b1171275e04f89e0933b26744eb49bf8e7226fa3e5d7992f2d0f1e04387ca86e70dcc1e34dd396222c642568b0c86e70dccb8c4287850e374a24ec03f0939555e14a955705255f760c0816502d61112beccfdb27da43cabebc0d100a93f667ec82caa8c7518c74357cf852a0a4c09192f0af8b021c4d557c38232045c86a57bf9a025d746554c1998322fbc1858be4af77022cbd9c0870061590e3829642af6306e451157a1ae821bdabcad015289e4512bc8c12d2e874d0c31d5741ae825dccba15783845e56149785775a64662fcb1357738d261a548db4cc399860ecabb8c1b913e5577eaef955d29995dbe16c82d714695dae94b829093e327c45025765aeca) (q (ReplayFast.packedGroup 6 0x3a40718d99038a4e5413681ca81d34e2c05e80e31b3211540ec808d0112021413881a7070226b40928f5d12da029407493bd02e20bbc14d982b084514068db909d236a3c0c86d4171817a366422a81d9274a146c222826d02e23f2a074d38b01c6076405e8d9908aa04944b680a507023d7422c80e90a021014952450184e202f4046982b05360bbc6cc9757011a02f4211c27101ee4a149b589471e6903a69c580e303b202f46cc8455024a0e047ae8085011226b40d381a508b207149d293950a36111413681712eaa0bcc26f873901d1038e9c5808d011202140a780bd038a09c40af8247020e09b413380e3277a14049d5813309fe1c1c38585ad097606cc7f3838124b6108cb358e110de1038e13880bd04ce4e2c083824702be02340448085029e071467181b30702496c90d8cd72a2a4f3c28c93a313c20bbc17080e3053a4a1464e4ce39baa541ca7e8d7499af09c405e826704da4e2c083824702be02340e281a7014a0e0490d896d2e12545428c93a313c2170488b8d370d4a4a14a6e96cd2ec932769b59221181353f480840e988aa52e4b5998271641038e0af8089029e02f40e282ab08aa1eecba9829901d253a4071838120f92fce24a91da86ab0d54794960307da44d2297c52f2b4525364a68db697274f041318e872e052d2ea898444928f321434e89471176302405a49638a8a57324a3cc850d3a0fcc7748f4d1e063be234ed0ad1e963ecc8ea90ed0a3f00f4bdc4417882e423224dc49b1e2a3d2c1f78f448937126c8ab83f123a1126e1fa83f322a50d568fa96031e950ace32886291b6d043e1e8894681930494053849b056502f606480bd0212056205ec0bd019207140ac8085011226aa05ec9630212258c0468355315e043c06480bd0559043e4b1808d06aa538c28f851b0a2e022404280c9038a041c1368267040e043c28092170e0a1c2c95995df2191043e0468271021e032405e81c50d6e055c0a181410d390d564b1835516964e9404481d9010a032405e81c5020e08fc15381570286252c4bf83cb07f65c325a5c0c9017a0ab406481c502ae05040a180bd04e2258c046810f0d6e4ef4136869c92c72d2c0e280c902b604fc09e815f12c52d2e0e280c9162f5d640ad40c9962e042458b8089010a03240e289aa964736140c081a702ca55541708298962f0324063938a938714f429c8537205525ce5fc922918592466672904b19ad1c6e2db871a922348a445e48e9980616b245ecbf317d919fe33f975d0e2d21062c19816882f105cbae88e8882f2c8c5c98b4b082e2e323b8cf2d0a651c668db91a1202222c47d347179cde53ba33fc43f0cfe5efa21fc5890b0a3322064c1c501924f446ae442d8a7e1dc213ed75d28d1073e730839707163972064c271010a022404680c9021e057c0e792d9053662bc17782eb11ca132c11f8c412a425f4c378947508f246a20e7c271011a043c06484470952053c16880bd039e0bbc17582e10556041c084808d038a091c133827d0e321c2c97393ab04e2091c133827d1c1a568c2978e1a84fb06cc94b93ca839f09b4138808d021e032422380bd038a53740e7850109ae538c28b85192d1a4e344df41cf82be07140e782f3020e382c1c094cc839f02f4138808d021e52e4064815f029e073c08389732f9a137a0e7c40102be07141238107036602944b6816d2999043e2a6810e839752e482840c9811a02240a780bd038a09c422980c905de0bac170982b02be073c21c843d09fe038c4b6827d055662bc0e588e52aba38342168dd31e3a11e4be9427da9d24694a7341cf817a114c04680e9055662bc472808d315e02f422984ff02be02240428271039e383421691bd04fa10fc220951720b110b618d95211c6d073e05e8453038a072c0838d3683970234c5780cb02be02240e280e312da06cc053840681d353a40e540c984da057c06490a5017a114c0a782d105e652e41578171085a03a20b8c08d0112071421e80e312da41f481c817125764024904907881d302f4229815f01d2023427f8271039e1c5a216c1c50a021b6c85292d9017a114c0468271039650ec00e91cd1f5e407c21690e68e2f09c448c452f993a33da0e5c1df01d24ad2064d2d9017a114c0468089029e071417882e902be072c28b854d0dea529c064843d302625b438b809b014a091a0e5c0bd08a60ba40a782f102be023404481c504e2043ca53938d109e032421e896d01c641f40b894cc81930324a6640e9838a110445e896c8193061c0e28107311a34dc0d9844502e214bc4b640bd8aa211340748159122202f40648e4a817b09c42a880e902b202340878911277a07140ab814101121134225833f0396057c4a581731386197c05e826d2aba210413891332a42447a05ec55102b22444138808d021e0a7c1368159011207140ab815f129605cc05e8091028202341388b171083210478e9133157e446a58bc0f722663f7c88f8f050a7a53424e1c159038a055c9de81410286023413889c306561a76036869c938707140ab8159294a4ef40a181ad0346023404480730c6209c49ab86631bfa49f448c884122fe5f2c59c8d5f167d246600e8ce29083050c48c91bd02e6252a34ed43b003a446a0e5c2710aa203a40ac808d021e07140ab8141027a068c32c865125d25c5c0e5827b860a5332087d5631bed) (ReplayFast.packedGroup 6 0x34e62bb93190c621a64332866b1a72351a560c15f0ca6487a47bca83159a47b457c88f705a20b641698af732362ada47bcacd15ea2b0455291ed15f223dc910920f15e523de0af865311ee161c4a68adc91ef1814ad38aed0e72194c3f688890fde1f9447b8a9724125fa447783b509524f4c578522195ee17f40dd91ed15f22a0c99282d91202562ca09922915da2bbc56e84a9285e30ba90dc269176d483e8f6945b15f147d606e84878e5e11e403c848692ef02b44bb51edae3a2b328ead2e92f163bc274ace112cd65ad252cce9508d1295e52e8a5708ea29628ddc00b298946962a18922a327159c1d085a8a32302141d297f89faf0e4c7eb517f80c63652663c53d0436379c1c78cc6a2df14f4663965ca2b714f410d9518a2a70b9413948af8c0e5c62047c085011d0a360ec81ef03da08c4146934c80ff01fc00488aea26b0e4cb05511faa7a4beca914df7b0ce37da88dc20305c25b4a88cc3fd2439445e049876f016d43c629b858f27de48fa873c5b70b6a425a870d4d505ee1ede3db90a58fc20c3a846c6130c2a438a763c04500823b1a83cd3a70c09416636493e6878f057cbf885512dae034c066844d243a4c2c0de83c725ed41461209438a08f09a411e50399caa3924752959b1d4540ae609902b1829275e2a08cfc87a35b5c06697f1017e057c1e886ad0f990f461e889d72dae031cbf8953f0a96057cc5f8cbd2dc6169c9918d730aca159c066815f017e1be481c97dd08a140e6063819d0382353e1208d4e9343057c4d04fd184b23f42815d617144940a60d3937e9f0b08fcb2449d793ae136cb6b80d329ca4c326b9c6eb0dd21874ade49d793ae1ab4bf849d7a14a136c3bfd30b25ed0f46bb383d0884f1cc434c43d1884e09a426d97eb2dae013c1e8442789b617b439d928702be1bd437981850a96254c4eb85671b0e109a38fc2471fce477c90143d1a852057c39d86f3131e1bd42a58f8502be1cec379898f09aa4a1ca1783d128961bd42a589530ace267c9968e5d0d761dfc9c389050e3e5dec94696711cc232c23bfd7ed002613b4137873b04e240a491682f320560c740de81412636386c0d9877f1ae540a6814902b89b63972814c4db203e1cec943826f04e2057c37a83d1285e1bcc2a588b7133e263c99681591f8e5a6cb1383dd00da43c49f4501f8e76182a804c54329c13ff62a6834c9bff37fc9204ff5807e53ecb2f4fe5a9ae50acc534fdf93124e327e5cfe50d2a1a4c8144d8d8a36145c6c64fbf808a1514ada4fb5810a3c3602597f89b273c346c9414584e205127d7c2ef0cb25fd27c2d21d29c63ed27a5c5cd0bfd3cf642086049e5b0edc9cf4f298a723c5e30a81172b6d1c9e39385cd305d364e1b798231b261092786c36f0e0e1c54b4c41a983520eca783cf170726393222fc70508bd3c16bfa8db69dfb0fcc79749a1934236da774c5b704593b3e7d096e299fb010467e94109bff3afc75d4d319bfe554c698481b90363cf2731d14322620fa489f4e6187de55fa72ec7072325206e40d96c9229d38de95691aa938f47b407e481b87e20fbc7a04503897610e44e385030e1a206a70fc0190042023a70dc05f01e937f60d284429aff2b7ca0e8a9497630b041024b43ac3e2d0a1a9c1cf1762398a02ac35300a9137626e86f49abf4bfcc4684de9abb1bfcae74d158a9a0d6267bd733234d15ae2b5929499af3a948db838f22dd32761c78f1a910f17344434bb1871a3ff233ac6270cea1c823d1d5c3060118963d1941a879f0f3c7bb456f88ce15bc3128684962f08e4123467f9816301c2e68bfe84fb19fc13e908c93c304f40ab42c7858e4ecc9eb496daf0e3faa367d3271a0513ce1588b40814b029427985c10d9d09f6737867f04f9256e55f8a8115d2161457349478b6e0e023b8cfbf1fe907160ed806f006102ee37a932f2f09023612d8ece8113188cbe74085811a387c04281c50112031c4d5408d811a042405d45d9b18e17648ac853f22ad176629b853922b510fe17c976a8847483c3b843d18e162ec21c0c53f0bb248dc91740c59d4a52cc73f40bb811a02ec0af80c5038a279a159d6b529862412083c6510da5038e55280bdaf2e2aca046c0e3011a06ac08392f8811b038c0e2895b02be0e0404480e3038a09b41598157129602f409e8143128e19344f0829f2aba09c404686590b5a197c0d1823f07a22d14708963b27622d1ca90990487a30e04044815f01c6071413682b302ae04f44a580bd0286251c32689e1047e25fc138808d0cb216b432f80f72f8e0f449de84ff26d611247c28f07023a44621e8c157028606b41e884a9084625b421f44238286068c21143d1a3e6102c1e8843e93c3091c15182350531251e31482a7260e51e2159c0e3038a377407181c5017a0e0404682b32806529403693a50a3644349ca851729e65b140ab8455027a1114410933b2a263bf465842b3848e0e04046808902be038c05e81c504e2055c09e894b046a251c15994cc928f01b44a3496d87a2137a4a3c5ad28764442211c423276214be0af894a884716b4b1d8e11168a108a21fc5ad2b3e38445a297c7195d108e2d6910d0a5e44421c0c0e3038a2c5a0b8cb77087e332a074c20b208d038e9c5814f01d2038c6cc808d017a0714138817105d660ac828870b0e261bbcaad81cb86361bc20b8d38b029e))) (q (ReplayFast.packedGroup 6 0xf2a4a8c08512a1272e0af8f689327159caf6497b82be58b248bc15f2a19131e0ee934c8307131c0c144d189a21bd2489c07313bd1efe05687be9167575434c47d987ba5c9c1eb41cf839e40423ebc101266239123c6c039008639523c1c3971d2d1c96392872f0e6231e2392cccb0e6e31f2074c0e91fe11b0e974978b0b891aae01e83490ffe1e2cc978cfc8d3f00f49bc469b8a9e0d3203fc3950a7601fa33ec3ed1fe919be0de8ddc8bf7027c0af804927aa252c69745f39db616ea2d9c063011d15fe026808e8afb02146fb455b9c92327479a452d95d612c457244af83e6363ca7f806700d634ba034d3c11d0e01a45c9446d8dca46e2114c2f70451118e2f9905885934c8cc5f82c888c33ddc9eb44439eda11b221bc7fd070651ba21ac31f063210ae0428272883b5ca4137872487ef010499a43bb82be5bb21dcc08531050d7e0de815f284a465cbdd92e282cb06f40af8181030a4b8c04d816500925eca147c15f037a055c0ac808b2636252a07ac1bd010a057c18d8169326e0a3c1af831502aa36140ab8d1b0d4e03d41dc85a12002166c0458c0319e2230c01880ed1b2e17ec94443b9810a06f41cdc1690636358c024934e81eb057c2d180e70bda17bc7e380f48733022c2d4435f837a0bbc1af428f837a0a3c1afc157062b06f40af934f263603344a5428f851e02140de835f029e36140b4815f269e4c6c79580cd03020c1470d938d0892110a147c1bd06be05a418d8d1b02be0c54147934f26365bca18ac1bd02d205f418a938d0a590c560de816931c60d7c6cc8085326e0bbc14a8e1f05e2061ca6e8ff30d5618c40be80ad030212a41c18027022209d40a78d850732035c18d8d1b00e60b449f8839b2aae567435e8e5907723624134825929020fdc18a80fd0ef21f441dd97a3263e525a1fbc3f7083a48a4516441d94a2291c52688b314910fde07e87790fa226041fb93551936320c64788b3192d0fde61e8c3f188622cc62343bb969e4d545cb431594ea290452a8a6d14d61cd418a867109ca4d542f187d687734b94a92439b86360bec11786a51c3610741d443998636057c39c86cd2872028437794470d4a264c70d436186c22e8c2578b8286c312ac821435f837a057cb76934e86830094597433b9d963eda19cc0ad01f90b6e2db924d247d06568898f01222a3e0cacd910a831f38e49784161905e2b5209cc2090a46560207dd5650cf902e60048057045609241034025a3da2cc469c9221004a2cfc26d91a6804b2cc469c81bd010a281c0dc922109ea2154418802501f61bdc428883d01722cd43348463166e130c8d340b987062cc469c81bd010a281c0dc922109ea2154418802501f61ca444f84f11bba0b4436182d10dee2ca417980b904de50ea07dd93716523c7c4bd8b34804b16cc0968789112a1e045988085140e34e40dc922109ea215441881bd070610a408c920f01f61bdcc289937166a2ca421593d906be04e459f80250c6218f422a8535243a538ca1a41398ca20ce2012c91712261afc21b80250682549a07dcd391662021450392210b66483c08c812d0f02208c0dc84f510aa227c0de872f01f610d4309869a81f734e45988085140e48842d9920f122e244c0b08139031e064c3978119025a1e2444a8781037213d442b91eb10a220f442a889f032a0d0c3a780af077603ec9dd83951f7e52320cac461026a19a439784f510aa227c4058399073615fc03981952f020cec98041618cd21cbc2d98119085204b43c387fb0f061f643c08b31010a281c69c81b9244213d442a889f106221742708917122611941b082db23c62cdc0b0857d06730f1c19c42db966202145038d390372488427a8855106219a4232872f0b6604b43c08823113e0b6c912948d070e19ba16dcb3f166202145038d390372488427a8855106219a4232835f06c21cbc2d98119025a1e1c3fd87830fb21e044298815113e21742708917122610ac0b0866f0c6a217c1dc85c907ed05861a1960d0e9e1a7c06c816105b61e320cac4f510aa20c4428883d08c610ac35f880b031e06542308bfb13960e641dc855b10bd1b0e17294428b6734e47d1457d966234e4910857d1f5a11347c5457d8c6210a45988085140e34e40dc922109ea214c40a8855113e214427081bd122e244c09681190f021e0c41187d90cde19448f186f7166e1cbc34d8435291a380c334857d0afe0b6c42f86c3077221942d983f68d37185c215869b166a0b446ee466f825a1e0408c8b311a7202145039221037206f41c18b3f086e186401285cd167627541378b37165610ac18d8169269e2cd40668d63290d10de394882309ea21544058917122610d421b86bf004a17242e685cf1676217c137866f06be2cb41cc83130ab6272a910c4ab241f275459b4d399a721bdc23c91eda76e2ce269ccb311a722cfca408b3908e62cd40de897b92f6377459682d11f7534e626a8739167211cc32884db166a06f4c13948729ca11625d8c70d0e0a34445d84ac1940e2ce459d9625163523de38282bd081d23661db939f2532412a292c74505ce1492329c65313422362325c64b0e3f02144fb464b959a06dc55291ed15f2057c47b864b04d22e2454b8577150603745608af70e620b6419187eb0fde1ea444f877d1a721b24365926915ba23b403c8aed044a03e40f080ad0e3d) (q (ReplayFast.packedGroup 6 0x1b4cbcf854f0b52029c14d823f2a6e23a41808863097e114c24c84068c5f0d3c08a446d814e4b8a0f6c0a725c604541c181ed08da4f247fe85ad2f3e4adcc0493bd033a072a236c1ed2dce0a8436980a708da24fc2418b1308f20bbc58c446d8c5e17f40f696e705421b4c1f08fd905360b442368f3912c63cda236c5610fc625c4543846d23652a1e4b186e3236125c6589975d0621258e370853f0bae21f443d8561110218fc30a8ef690931b842eb8e310c7518be1c1982a83db04541c196e705421b4c25f84cb07f6111cc15993905de0a842a7829b03b225c41378271014e0e0c16885ab0aca11a40f687032cca258cbe9947508f23a720f6c54f070616acc22826f04e2076411f82690602218c4b197d328ea3c8c6a88d2328262efa08ac1d90542029c2a7811505de0eacaa78961075616ac2b2954f270e52a49e88d470816101421284931092025a08ac0a70a9e07b4317811530e918be0f6862f014e0a841d595372eb25e7c62588e930265404424c027104107b631782ed03da08fcb40953f05c6029c1d5963f2f3e1a6c4748f85004e5402317c0a705d602142a793232f364f440e5d0c304e504561d5987a814f0bac42480a7097e045415084552d361b4c0a8814f05de02140f7804b0536076411f862f011e5fe47e38e1f150e346c6ea8e0d1f36072c410954f196d2a1e0bb8b35308e108a317c23f022a0a8422a84291092029c25f84cb2d361b4c25482ef010a012c039829b03c207641688145010e31043174a7d93b613e2317cabd0c5e27ac5458a8f150e2a240db95788c5f2af4bea8abd0e6a18bc3f78a7d10b22c4496f8a02957b2b544f98ad715a62b6c59b957894fb1fac3f787a90fca089453e85852daa2c2a4dac87d112a352a424c2a108b2045612282a1014e364404287af1c3e3f1c02581512d363e2c2be83e103de3f6414d884907f6111c25f89b5157a38346b18177047e045255ecabd0ac204b443e88950f0a352c3b7908d315a53b404a9198957b3c6c7978f351dea068476f49b5825a1e143b78f39007a62b4a6b8095047e425a424c2a1014e364436980852d36012c7c5857d05de0f841708fd905360b447718f13025a1e043c287510ede26d44248f4d1e423d3c1c5953490933f64096878510921dbc15080a70da65a6c17783e105c200f405a94d7157a1b9411f90b0957b2a3c58c8abd15d60cf425c49b5811e015c0398f4922ee474c05a838b0aba2b2c57489b506d13c4e09687850f12212443c88951a963c4c37191d12a1243aa789ca05151e2c6455e8aeb0b120cf425c91d09dc704b43c2878910f222547718d4b1e82471c8e590e9007a1b8c7944d4b8dc214fc6a54ee3a392473c8e686e512b617f42eb4d91869e029a317c323036e27c2053c1ef00963b8c1ac8245014e0544be240a783de012c7718359010a3e2c2be829b0542076478982eb010e029c0188d91034a049431794ae9b23012c0ec81ef1dc60d6415080851e2608fc14d82eb010e15f40538031029e04a422384410dea13fc38496bc814f05440a780a3014e36445e9912d04e53c4e175823f03b20a6c02581ef1dc60d640438c41048a3f64150857d0a02192cc608eed1e261a3c37097909e27461c86e88c1213d3bb68c491b907da3ce2771c245047e3bb47ec829b1e2614fc3708ee31e063bd401e85151fc93b8e37090591dca410c77150598dc214fc01e8f1720e214547facff50a260e02789ceed00963f6414d8f1320ea429c8428b7307060e140478065211d3c4e7768fd905363c4c9088efb008a5ee2789c51f21b93bb614d8fd90542437c08b8eed21623d3c17b803d02621e048ff87c532063c4a776c11720b2421c77680452b6222ea82ccf391853045c01e94d5185204c2821c545008a3c5a812c70715892996532933914212b160a89216939b05b44e64963a4a601e44f848e392c6238a53eca7d26562b127eccfd91f513fd629f863f268e22ea7eccfd905423eac781823f1ed53f6614d8f7a9faf1b8429f85b7314e21d47dfd1ff0f8a3efa633c2f718cd3efe30a94f49f6b14fc953863e9f1701941d1808e9edb0afc792494d8ca225321d6d683279a0eb23c6c78d1eaa00dc72f4f69a5421f3c93a42518bca0942486c72d12193d1618e8683116d3c7e2918283041116ce02685b28b2315741c585909db7254c3794ecb91024982722c2b92079380e22691ae9be7045c28a471b8a861c6a682c0a301da0f6a1b6c36908ee0db21f2d18507ca45046f9844d236e34142238fa7116246826fbc043032e5314b88879c9be746141f491ae9a0b34148c283e9204a0fa41f682451e8934168c283ed07ca34147f882451e29230608b86151181361614d92ba9a0b4614808844d088e46dc8d08fa71a0a3a8469cc1192a1e48d2682c3e11f4e111c8d08119235262bc1c1844d236e0e8c8b5845d2ba6224491a4951828635a44a84cf1b1ea36ba64ec39326b5325e370863a988f47fc17a822c87971e74021954a805300a41e5418f82be063a33ec5430cf90cb62a0832c988700ec7eb49498032252247bc71511ed30f609e96609873019cac34b9780c6446a0b6c16d24952e4e09193ca969f0e947da4b3783760214bb84b35824a30e2143c1df050d29d6b728fd894db37cc7f34a6b80a65d42524c541224114160af85049483057c68243cb803e) (ReplayFast.packedGroup 6 0x2cc6d486e1010a09cc2fe85d710fa1ff41a48383070e5fe46cf40b387e601040e980f71c4e02ca0e9c5b71b1e157c1f98041065e074c18d831d063e0c6413985fd0baa0b6c52488750c1a0e0c1c391ff1c3e5fe4286407f815a091c6ea80410542631c03f851f07e615846878d230b6e347c91c456187e601042b08da51c7a1b847f2456187e601046c781f30e3a06c418c856b0bfa072a28fc0ad0e161c4c3778d8f06360c6471d8d21042a1426814925280ff631c6c780f70a12016403f8e3b042a54ba03fc0411b1e0fcc03f8da5271e38f203fc21500fd143614c94d51b6514260208d0f1a42348c2a0965685430a840d6819f02ad0a861508d7507ef06b40cf800711e10a860f08ce283af152402381e70f3a1ff445d414981a65b1a095d5032ad502e637486eb1a2102c62b48148815f19ec981407d800e4b62027c0072bf60064ae040098012001c96c91428013002400393951d4500260048007272a3ea49b7803325b208fc7bc909f00fa4372004c009000e4e54a54804f015e46e2027c00726de006447b823f1f52151405c8009000e4e54a54832f26de00cc00b804f25b202c483590a703a6016404983f72cde0f8440d97af023217ccb2591be81730024003939529523ea49b78033009e4b647a08f07047e3bac03e8efb015e3d3c058c545226902be003936f003223dc2a7823f006e570461380851cba636c97886bb034a072a03ec11702564c7c3c085090a163bfa004cfa9000e4dbc00a804f25b2153c9ca959100123d047838efb16e63d3c35689dc8013001c9b78015279a4e54a548fa90066005c02792d90a9e0a841f080af0012206cbd78e5912be300c4ee4009872602e403e80090016562405840b98ece1d943c3876f30da04aa057c007272a153c96c936f002a00cc7d482a107e20f9c1f08de52b2215a4a54832f002e02bc0eb851f263e04ac284850d0a8a1e043a791ff0172001c9b780150a9e08fc4ee86ad2161147e08b811921d6434487185f32c950a860eb87f30ffe1e2c3ba937883af5a44b0a8578814f153c00381d90d5a029a098c26f2db5029e9ac88f5317e35ca01bc8f70c46309c81e95c10dd61ba439089751ff1001e05382a1228600dc54381310dc60a8414d854f10b63f642b0800700a60d641d09173047e147a01bca8702621b8c1508fd910b600dc2b0811703ae0d6c198805b048a18bc11f851f2cde3d0404990a68c5f091442d805b0662029c1508fd9006e158408b81d72cde08fcb8a413185422a1c7ec81310ac1147e01b811724ce565c3c082f71046423c855960f088e428a098c23f11d20bdc84f40a7950e029c14d854f05420cfc7ec856110b600dc6dd83830a8a045c0988789112a52d4343851f0b5515e61c185a90a3f159cb4842a19fb215841508a86801f1b8429f861505ee16dcb348fbf0f8e22448f886391dd21a1c00785a70ab22452236c6e10a7e185417b85b72cd23efc3e38875112247c42e986391dd215e400789148537091414d43c187da18ba14dcfd90ac22a1c14d82a18a7e216c01b87e285372a1c7ec885b0ac20a6c2368f410a3e0f0214dc29b054208fc34e4a87950e3f642b082a1048a08fc79c8c2921412a1e15091b890b7029c42d8ea292c70fb4922485b8ac23f644b1885b0a7e26d412285611e06029c11f8e46936b00f478b485b8542029c7ec8561048a393c614885a92c71b8405382a11d49201e91a8807161d15867ec896305360a8412290df1dea14542b089b492e312347f3496385364372108ceef042218ba08ac0371e2d001e003834f022923a66e396688c5f16d404a924f285662b208ac115014e0ecc003c3e1014e0a84003862f11d2091472748e98542029c75c8fd90536437c01e953b10b708fc73c462f9fb20a6c150800721be0f8401b91b9048a3ce4a9d823f2141001e7ec829b0542216c29c80070c5e00dc36986e11e2e435c347839705de334a317c007014e0a6c73f80a71e0608fc739400790b6029c7ec829b0542001c31789631d061b8c7598401088e39344748ea72a124d0cb2d496390b6258c1cb91aa92c7258c12296e692c7001c36d885b1fb20a6c01b90dd0a72045c09887810f121f1444a9669296a0bd434386f104de256a317c62f014e3f6414d8e8f218200dc08b81310f021f14b3482f7047e4212003c85b0a72029c7ec829b047e001c01b8f1721b9001e7418e770c2a3c5c31f920b000d216e08a80a71fb20a6c42d90ed1d6a045c01b81310f021f14b3482f7047e42b242dc115014e0a6c42d8e811e0608fc73a485b9fb200dc29f81150536436c3f1c6e11e2d18be14d8fd90c5e0f8491787ff0f16216c08a82a1318e029c3f18e83226a43a23f1cfd90c5e0f8491787f910f21fec4408d4a8c5f045415098c71fb20cfc053829b21be59f49a2456b872a0854c2b446d822e54420d4c2f7215d045608a854f0ace06a417785aa83db0464c5141a9854207b408a85670a9e029c15081d90b4e16a40d480cb074211541d086af0d4e101494f85bb1ace099c2b5443ba35a426486b8f03235506a608a854f0ace169c17185a90742029c0ec823f2d020c7cb1f8245080a16ec29992bf003e10ec0d44115848a04520f6c34f0289045614d846d047e0c0408a826f03da0a8431786d32dce1bc208ac115069e1f8a474ceaf0dc23ab23f1c46d0542)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x211c7048823067e34d427184e10a7622ec6cb8e152f4e56ea45dc449077d211e69a882330a620a43fd88bb1c45208e6eb8d35077e11346ab8e151c460fd427184e1096a0efc41188468fbb1c0c3ee4929922a16aa407c80f29e1208e4119853106d2136c2e883788963822277c39109dd201627284e1071a201427384e53099204e1228d0a8973139c27284e1070a11f441a88390ea21fec6cd43bf9c520efc6bb98f71aad12ce08493d4877f0efc1228d34877f38a471183bf1c2a1b7c1fa84e10972212c43d884d112a24a492443bf9c52388c1df8dd7085e355a23dc393070a34645a78dea877f0efc2238e08877f13942708d9d1bae0efc6fd84b31c2a0fec7079863104a20dc6ab88b11aee62bc1c1847b0d2601f46e644b387ea12ca1dfc4e7077e61bc4094d9d80820fcc9be4d9babe60d9a6cbcd351c2a0fc46eb4d9180821504ab34d339a6641026c7c98d1b1303342864d8181161f326bdc15f05a2263406680bf0f991fa695b87e888370ab4a66437f86fe106c4a04d7587ca46d20bec241272205f26b9c70f1cb2480a531c015003e298a6b8c6052dde588a6b6c1bd02be4c6c4f34d699f4e46d48088d678a8652da6b1c1b7300935763d282729ab70bbc1474d55a84a059c1af4d51809205e44a34d49a5c606f41dd817c92a3254407444cf959a133c6434d478092056269fc6312641267614195b9133a319269ecce10d5a153469e815f0c0e61142d58d29080e159435d945e9a7b1ab42d64d3ba85e15d476d4d37a1f209ca4ddcd312f9124264dd890881d303a47db4d339dbe0fcc831433b834a2fccb10852926d903a619d80e89a6334c4105821920c134c6bb98fbc937734c410582191dc125464dd89511a620fcc81382131f8534c676b82131d9126ee4dd83f31211254610582191dc20fcc83640398072254201bc039006d34be01c8f6c814f00e40534bd380722f4a696c0392b0104e601c81388be700e42f945fb807217ea610c039184134ae01c8db89a5300e46b94a5980722962691c03923a9348601c8fd0887f00e421f4675807219d2046c0390119347e01c96109a3700e46e44d178072405a688c0391ff1343e01c8d2e99f700e48844cef80725212671c0392aa932de01c8f3a926f00e449b4c03807250825dfc039252d16ee01c85ba96ef00e47154b7580723bc25b7c03923c92d6e01c91f2968300e48c64b35807240fa590c03922c12c6601c8f468d4b00e43524b1380723c92585c03919f52af601c8cee953300e46d548f9807223e2543c0391641004601c8010948f00e46cb4965807225924d5c0391b1125d601c8d7a92bb00e46b64957807235a230ec0390c39251e01c8d62928300e483e49158072354247bc0391a8d189e01c862691eb00e469b48f18072346a45bc039116d23a601c8c0290b700e44ae481b8072255a3f9c03916e91c8601c8720836700e40d947e3872e5a5a3efc0390e761b2c6a847dda84610e4bd447c780ca36523b7c97d16f9077601c81dd2b191d9e9688b468ecb5ad4ab189048e3b5e745bd8b6f09622dda38bc7171cde2d72389c70d1d811c2e01c8c212e891a76b6c85831ab919f60428a468c7300e40de89408c5f050491d45bfadd2321a2bcc04d1f15158606f80dd1531147ea30972a8a1b057c7b2450997de305460685bf144913ce4d398e2886b06f44d5442f87e61b847fa43f787e21aaa001c2f70a861b942db830f0fba1f848ff879b045a000c92143e380861f7a1c3c0071b1a07c218fce61230e0f8c8d842ab8556001c153431d800e4e9218dc52910c2553a18cc6090c0e057c4579939084a01240d282470a0a273a16dc5ed289a5712150c54d232506c612d93cc835b3f2c8118fdc834f01440cfc08501a905fe96c824682b702142f685f904e503de3488faa807300e407b4153a8a662a203dc5471bed00e60ad8e211b1e06c468b820d02a634ccb68803900f635540bf84470796381a0bfcd332da21e743b9819f034e384c0bf83f50cfa2a0c6fc83e106360c7ca8a94d71b41056e0d881ad033e35d41fb815a836315f403d4153848a35d4150807b03621c740a990d32406004cb2383e11b1e07cc18c8d171c4237e410685b51a9e17f421742a180f6054c14dc0cb2c8d054e03d81ad033e054c1d3815482a7054c8968d8f03e61c740d8831903a702146a7415383a601cca9b81d300e61c74385860b1c42054c1c18d8f07ee46946ba41d380f6345c1d380f7a25a10d2059c425002501feac9839127d501eea54807b054237540cf81a719c6091411f8ddb1b3205f40e993e1324e02cc03f83f31b820bdc07b41d3847e09140e98da51a7638ec6df80412a75074e0cf81a7048a05f411f853b0166010403f8d8f06360c640e98dc11b5a084c9288fe483a70bdc07b953b1ba103de6c7831b063a084c27940b39b1e0c6c18e8d2b1a5234b415882f704262d0203fcd8f063a366c6ce82b1042629ea03dc07f00f6352438587130dde363c18d831d063e091411f8d2b1a7a34fc69486e105ee2d6a03fcdd5015a0c7c18d807f2a2a34c411f8041054202cc042953f0bfa53f46b840b39b1e38ec6c0820f110901fe05682a11baa631c38587130dde363c18d8319048e01fc0598e3b01ee3744109850881ef0a6ca9440b380960fcc0598da51c7a1b844a38d5a81670fcc020831f0632) (ReplayFast.packedGroup 6 0x4ee338826b15de04ec23a88ba8ce309ac577813b15ea19c423b847515ba2bcca2d8af9256e2b3427f84bb18061afc578467182761a1c541935115ea0dbc1358aef0cd2340c45288a710b21fc43418acd0ce227dc65892b715e519c657a836f027609ac57786690d0e2a0c9a88d03114e1fc4338868386de181438f436f8d060dbc55b468382760b5c541436f86de2134566436f973204ea135c26b159a1a0c09d836f15ba1bb4579826b28262b32376c13b04d62704566426b96a60dbc09d86fb06de2b7409d92b715e606e434e826b15e90dbe1b7814311fa071c0aa467184da2b3209dccdb0dda2bd42788af715062314566897915de04ec46b8ab70ce20b4c44c87eb0fce1f44950947124da07cc54b8e87045e192a46bcaf7118a050446b8aa491bb19642be845882772bdc3768af519b613c44628acd12f22bbc541808502762adc46e8aa482771bb457a8aed0bc6336c4fb81b9027619c4169889911ce25f43f582152d5123760a08af711af235c32548c5b1162bda376c26f11ba2b743768acd04e227dc66d826915062a5c03c88c491bb255457688dd15ed1bb64aa8aed159a2bdc46f86ed11ba2b72376ccdb15ee11cc3768aee91bf255457685ed159a336c57b82d111ba2b7423988df15dd255613889f719b62b3457b8a8319be2b742d1895500e6342c93787e7254205641748ab7306e271a685c2d105a6608433c8ab692ab2bdc06f8cdb12aa0b44b0c8aa499bf037c39b80791b162554239868315dd336e57b813315e525f64fb8af50e6a25f45764cb188ea607a601c08513ee06dc190836f15de19a4189872d17325d843f3847d0bca178c54b8aed154a192c11795b92c7d2d4e13689f68df72b7416887a50df62bca4c5c1b90d391bee04289f704d61bec57a426b837209ac54191f5152d1bee397808513ee11e4a3988571112160c9418265152d1a0e16883210dda2bdc16a8ab7154a1a0c632864a8ddb0c840af867730a2262c3a086b52b3218844c48b530c950dbe566808513ee0dbc0398c0315062adc9c986832f5a0d6c1d28aed0df6511416882d915ea566457b436f959a0dbc57b86ed13150dbe566836f17330b64541436f8e621a1c04289f7036e0c8c3f7881f19620d6c1b78b9915da588c57a4cb18e6202144fb81b706461fbc42c87eb113e27045798143270e30dc3768af525be12a43848cb10aee0ec2658c6651a7e1a62601c08513ee057c039808b15060b4c37d8aed185e0dbc38a846b2e3123f6137814311fa213493848fd95ea23f457b8a8300e65a8c55b826505ae2a5c7b481f50f4e634247ec1c702860bc4c4391e71b4d1bb6a458af3028605640aa92e305a2071c566922929164ccc0a188fd0952502c38486ed0cbe1944b098f4505e52e6657b8731010a27dc0db83230fde207c1ad836f15da4f8c4e3c269152d1bb639d814506a21bb24e0d48b1bc22bd4398808513ee0b4430287eb0fda227c44489c11b262b74bb185830dfe17fc34c945b0dc22be24e0c08513ee0b440e4814315da1bec039815493172bd4099897992f20bbc5524979810a27dc4bc885d0fe218140a183210c962a9446b8ab705a62a0a4bcc08513ee2bcc33b92df27e6039438448df8cee23f4a45874115e61c8491493f30e12267cbf346fb836e037c4be92c513061bec3bb8af7102e50c420a48bba9162bca459c73101be358a456c86911be0a9a434c1991315219e025800703b23d92432c15f2c86159c4d7484d838e0504b02484b91ea1112423c9c72af920de2588b98905307f49c242298b6e08a21c6c97505550df60af896123b10d1e724838d1e35052e1be967b02960d1a413c9c10cc520966588cdb08e611e466f48238e4226e4601471387de403a184c15f0e260c22409c31f1cc520462a29240900b1bdcb658aac9007405496c91448fbb056432f82711bd2387c153845f26324b4499e475d92f2386a144c027051208f22d7c54b122a16a2285c02112e9139e26d84e70309077e0ef96dc89cf41446c3862303be139c14b82930032008421944e78c460a74273450782be2582281c2490386259a273c1bd285e4c2c6c3935f261a255c696804912d6018c1664005800a22ca272c0050b5d138e002920089c3001443344b9800a1d7225ac00510d111f600288648867050431c44318c364d8a1dfc4c3278d0ef65f188ad15450d9615c9170868f343ca7f400b8a96187429940059c1e002c6ab8045000a0e4c27284e108fa20e43fd834b0a820d941a382451b0500161b2800510260d1a1b2c0051a32002c1c98364800b001470e8d570016011427284e1072256bc2774005800a0d1c0249190800b00146f5400b8016375a1b3c1c7290d002e6ab83bf00160e0c426400b877e0d1c2268e150aa2139c88c800b1c4637ec8fc83bc86cb139427095af28dd00160028dd71c1e388c2a084b8801720dc1df4005877e20dc70780051bae0efc2a8800b104a200c4138811068e201468c836507fa4464a72838329ee38721b2c3bf089a38542738dfb077a388a005d8531aad001627384e309ca383c1c28365086610c4002800a86cb139c27288251052200c3fd836506ce141caf9400b8016142ca96836688f7140c38287dc868f355c1df88471c12112445d8e1d1a6a208c020833f09c613846cb8e15096a212c3fd83471bb235dc23d8e0e9177)) (q (ReplayFast.packedGroup 6 0x5e82250c2dd02124f543859745013a3f1c1c181e5074e12842bc86c31aea04ea361c04311a2086434a87952d4a505c8ff908922ba1564b2a88ab04924f3a250c0430af2078488691a92356459c10c96a52c5e11348b186e5234d0b767d181092e8a3f1c0f2870b074e0d447c193d5013a057c16e84a10f021adc3618133133611340718fa48f031bdc958869513991286c4586f70d2a3e9a16ec1092e8a079404d81e10e164f541568c57089a112c27f84a10e123e920f2c1092e8a3f1c1c1944f021253fcba2809103ca55349ea870b21f6027484292eb05ba3e3c02187c9218218b409d87810f6a0a5c14c8141109a4c5432f84490cb2494cbe99155160247a23dad08505ea08b4c7987b88f0307843b895e924860a5c623879485bb3e3c0219149245604643c087b523fe082c10c822b2092455c12493cc83cb042438581e527aa3dcc09d41e582760424ba28fc707060274048870b27aa0794a27886c83cb0424ba28fc727aa0f94b9886950432150c1c181e5282a1e6c2af87db05ba0abcb1b90cc90db21b42a18049232244c47c4907f0b72010c3e4913f248642e43ce8789245644ec05784492bd101fe29d807e923f27a478846459fce091a2dec5bd0b8223a20eec64503b920ae2cc91c28837288c5fc8bf517fa55e45fb431ba99a0c661178246803702147e38e1f0afa16742cb815f06361a9c17882ef0242432c47b896508361a9c0af896521961ab42ce831d0afa165c3a08319003644bc58c9850883720aca8092851831006e00d9876863702144348fc70b3a165c3a0881931160c6c48f812104d2141449b940f0dde106a48fc31b048d218637798fe863702144348e1f02be4e543d7886106362ac4c738299123d310e11b83029807181c0054b9d9d7e2e725e2c2ef2c312e7675d8fea97331544311850697034f34bc4860a96a7153c48a85a6966750dc1179584962717bc2f696ba95f33e1c9f94af789b2538a57ac5230a36081c80d45a58b4a4d9253ad6830ada10924fac2ab2db5261615c898490033ddc53a45f187fa17c2142c4011a3d02860438151029e057c71c828510022f4c01880a1048d26160438151040609645e98a83027104360868196923f1964153476b8ed659323d7c0850f5d24260e395d90f4a622c0af89091a8e247c4fa82451309247e0af8909123e27d46a3801f0f9927d60ac8d951213071caec87a53116242457a89f502b22afe0e38085157d2bd60e38af394ba2bc60428159157f21a44a34a5d809605624fac98d123e056481788690b5a01344a095a31c224f044dd4909931a24224c2c01f130a16b40318ddd1376568a48fd88b2bb216b44848abf235124260ac81c71bba622caec85ad154627843d2832b0642021413289f52b4621a4426894716260134024804b01d2242448f8cf5289e0a6417a8ff312a237fca9987f71f063d6cc618f5093eb09942d6895b239602144fa8a5d1996333cc6a8bc493eb02145728ae713ea6354c0c86e1178d2bbe16b958a903305640af898d00921f320b7c16f10312bb6af1911295bb4b64225844d0cb22b3403e815909fe15e474c972c959b09140c24ab780de56423b5c7ff0ed6310a54cd1a1235211748b54a97828259b2541c087011638e251fcb3715a9259ea3182532c7d0a360fe828c8ebb057c4b3875c9413057c86481c704e5276e15586f6939b0f947d9488b9116476c1ec97bd322606ca4c9c1c9290d11ee25d847a92fb050ca05486390c62452395c7310e56341a460c03d1a39225e09686e32e85127e24f9641119920de74f9169235d0d861b08b81106e2e72315c2910c560a52082c10501325d1a448d0151eaa404caba900a90930c9c3a645a9855a0aac5df82bb0531105e86e909f1f5246e4460918685db276c27d429b94125dbc4be40cb80a627da009c08500260e9c028854d069e61fc155815927a20bac17082411ada032c466954d0b32181c30495e112e9051e06b8d6281db224444b91ff0f3e490c80188ab1f91032e2a695772dc6353a009c01321a601442a6987b1506480c4c998b302be03b2009ca97182e1bd400982450536153490e90d300a21a0c0658241028e1824134826f24a657842b385650b2e273413f82ad05a2623c9c395a3082d051e2a68ffd0b5216b40a382ed0559051e9298273050e2732076c14701d90a6e122829b0afa28fc2a6921d07c2305c0288a99251a048412086e12eee1e3415588490b5a17f42eb887d10fe1e243cf81eb025a3d52424c6871092114c2fe81271b9e5a0254cc54d0ad24cb47fe82692c6a57a254bc54d02412a0ec3d841e947f46e47d58245202a150c021955093ef001c9b749d78ee61e241fa93788faf06e43eb49c7846609ca4e0cb2d1676281cc168b3292b327041058fcf1fd640544ac8f54938340d48208f5f12b241924beca1714a60b4c51f49799d863e241f98fa892c31014942813a92ab5f1c7809077222643cc47ec09313ad237e042854f0096023c1a685ad2dd6017cc4581ca91af629491f48c584b65eaa45dc68f24e50ade0fa88b50dfe0ada453c6a316ee002a452c54f00fa1d9238fc57300de2a6237dc267119919860af864d0cc22582376d1b10dc246ca341c0d32c8d19c682e820b20190dbe2a6890484d7057c90f413b827619c4566826b15e60dbcbae467184de19c2135d48b0ce1) (q (ReplayFast.packedGroup 6 0x12a427f43cf897e50fa0c0c1ef0d36194c99141678462255c1234137a5ce3a641d0911c81f34edc5b393b7099e09a45dd813701a6321c0668167194e02b40428a4f030231e42c4807901f203f43bb881713aa3284a0f8c910bda60046fa8bf6856f0f4480f40f981ba31143e581f504461eb43d3877d25421f3c07c818b056d092e170896a830304dc0de808502be03342e78087134e060425484cf017e252c31c8031136e044413489ab00e64edc5dd8317048a09040698167194e02b452780fd0ef21df43e883cf223a43e4972901f185e515c3918ca9193231ac33486c1096a35a45fb841f1f920bdc1258fcf1f7a0a04101441fa76e2fdc0b38ca70b02086410794b728e23e0c1708c44879f1ddc41e87790f5201cc1348bbb0aee18242cf8599074a141420f8d7b18d60ed4411822327a607d465083cf1889173e1dd8136899f4edc0428a4f026e059c06980cd017e321c6538ca504e609040af894b037a133c12c871f036651340b58c9111b23282267c085276e293c6528167194e3a1c64888d913aa32820b3c137015a02149db8a4f037a2754650816718f2133c6528b6700f203f43bb88172636034c0668c871e5a3244139946301e61c7ca2644cfa76e2d9c9db816718f202145278079026e1d044ea8ca101ea02b40de815f2636034c06682691296321c5dd80fd0eee205ca0f8c9125ca0f44a508be682cf4edc6ad8bf6826f50940b38819284a4b8c9db8bf705c2311400382d1030a136c98e81bd2942329cb948ca92dce133c5b3934f18d650940b58ca10d8a059c1af8c790b12191409b82ab1892146c57b87ba826f19ac2548631089a1a6444d889d0f9e224c09b86e70b9e3b44a5b8e328f7f035c3df96ce959362fc5644a0b8e82282cac14b19847e0ab2560d845265a589c5a246d78dae114a531c3e9309524d649a82aa84ef057c531413784ee04dc15a49c38b0a3dc247fc6e106211dc63b8843f037a4c6c122835e8ee3099421f81bd26360d7c066815f1a92021c01881111b1e053c0b2817905ca0bac137988b293a23fc3b8844d09b6209c9ac85351f123facbd194c48ee323fc21f81bd26360d7c6c78d4902ca0b94a4e80cd02be021c018811101a602b425482eb04de622c9db80850dee2b043b894e51ad25ed4a4b89c30d1e52dc80a47718ee23e24a5b8fea91ff10fc0de931b06be03340af8d49010e00c40888383289e404cbb68f548c572f845198bb30f7a30d221fc909037a09bcc45808505d60b94b448d49087e50ec7d390db022e35a4a52823f0a0110fe70f862b052210fc47f80cd128d2c4eba08058961b2fe41858be895c306ec0dc8a52958f14a48298b76951b449c738910c942f057c8bc986a93d306e424347a3b2421e8a25cc51b0971046e08d8c648e17001cb0c456b8a8648fa084c1090e1500ee01d856a938b068c697494d82be25323aac5170ea900a600b80288b73005c2dc46d58daa310a00dc5a300351cae39a872a9293153c991443f834a10fa016c02d129126de1388b1289bb2c545018b1125be214441e8ac727a62c3205dc4dd017526766878b2292671adcbd042c9b1760b2203ac075237524c619f8dfe86ab15541aa492f837255e213fc27f2a1503ee0af80fa8bf70ffc2fd49138a9634a2421c3831d290a36003828c858f0504163442382be108a159c38305651ed665f8ae08ecf057c62047558a465cfa21fc199087d1a067aa82191f4d0096597802514f119b600d932c8413076c2918209097314a4311903284db34b41554059951a01649db8ba080b3016454642518a0a058e54192da82371a044ce4059926624bc4f48ba90f6a2e943b3826d04ca285c59281b9062e03742f28595170e060c5cd84ad28f658944e888510cda00d4950883d16b24b3c12881632daa024c88b80590972046c3aa47678dee1ed4042827316d62e944f48ba92d362e1c25885cd136e64745c78169045e59143b3963d307650923dac271142e06e44f48ba916322e1c4e2885723d609bc5b587b5126209a4592891310852c663da80d314cf136472549e9afda1bda3dac2d10f6a2e1c1378b6b245212ac4ea8b9a938b1ca4ba547b581a60b441378b6b24de1fbc42c8271142e06e4b4996d702d62ea4a3d8b9a8ecf05a413f8f2a8bdf522c3e485ef0ece1ed488e90f9203e27145c38b832e824e1c226844b16fe266c23a91a6938b1d9c88e93870bde182c3a487b5138a4ac47ce910c938b2714abd827113765cec2f7860b0e92407c87c88690f6a0ab4151844d0896128c0b287090c96443c13f8b46938b17bc305874921f21d9cc57805325b208fc12283b1131a021c520864a8bdf1d9c30389c50bde0ec4c57957a8bdf271430385ef0bd61c3c3da804d279e26ecc578555274a08fc122808704de1984b04898d14822736ba09474938b181c3da8b872e821984598499b86c2590409d47678f6a62cc138826f2c2a619c2fe911d0ece4434888911320763a14bbc85370abe0e5c02c858f10e61da44e28f828ecf1d9c9584937a2ca407a3dac9370f6a5394c3f4937ac321ed2436c5032f111ed63da828f15491f6e225910a8f6b1ed43e4d4e502b11ed635b855129c605623c0ca6114cd1b0e0c2813a8b73009c04e8dce8943151c2a191b885bb0424ba293d50e163f1c0f283a705ba128488191130b72443c22686b72bd2) (ReplayFast.packedGroup 6 0x1fccbe38d8131fe194c39c939516ea5024699820b0656270213fc3b9141109b604283a5225e4e8c2d68fc72c966142104c181010a539494291e10412312c9d185ad1f8e39641ed8415289a09cc3a285af28810826136827f29ca06048f092850a52588465e851b2812057c04382b1051e5f1c1ea820b1a664e04104899920090f56a72818123c24a141ea8a7884ff53941368181250a09fc9c08d33084216842cd9311048d10860c094e504da3e44c5f91e1250a5884a04838302be0ac4be3820b12f20164a8d94950d264514894879508921d44587913a84ff53941368b9d030250241c191e1250a09fc2b484ed289a18dc4628421317e56541eb98cd090212344bc81ed289e44ea210d4e523c24a141748f0b0fe6050491d98fe84ff639c0c094e523c24a140af98bf2c4209fc158c08b1a0a2f4a13fd8bf29ca06046998f9102be5f1c10580590d26589c2a598cc84db53940c091e1250a057c2a7939500960c740438867006240bc1ea936d0c6e09b4bba804b02be021c018939529ca060494291e10a9e0c74817886707aa4db431b93072f8e4e04699827f05620a640d543d5997a191c32998fe84ff53940c092850096057c04380310a9e0c749ca902f10ce47849b68637260e0a640d5826d317e1f64240848d257244ec77e91a284db372c1ea89e483573bd428a90dc830306042ee81ab2b2a15942a59323317e057c0a092d120364d64273813a835706042ee95950aca16b4043854b2dc662fc65e8671232202140af826d289a4db4aa487d72e32108413981ab297e5cdc19382eb24c65362136c1810a9602140af867123221774c5f89af0b5a0e0c31894e500e615dc13688fd0f0209fc4fb93748f0333743c089b705ae1cb43358699114622248258919037225624dbcce50d6a336213fc27f2219256666a8aef19b117760c08671232202142bb86ad0cb2177247ecb83170a284435a8b7c84db09b451b47d7a05e4db2136cc5518a61ad462841818fae060417785ad197a19c4042815f29ca0bac139826d11865d4c155426d82a20b845e98a8304d906063eb808502be539481788fd04e62c64af489590a9e237c4338ecf0d86021c131856913ba060478f85332fea63fc2e24959855a1f5a47ec7d7055a1f5c338815f29ca091411f86c3038e14349b4815731fe25fa3ebc67123220214039857711fa3034a268c13182a28945d685e50fad23f6a7280850aee1164254902a8bbb01cc6098c15144a1ad4606944d205e10945d685dd0faf03743eb46b581be178c3eb4671936e022c47e85ad29ca40bc43486b512b22a2c5988c1317fe19c42398c0f0cee2c2c0a1974f08b12a2e4db895900960ab24acc08b0b5a1aa42d78faf02be022c9d1854b2dd616b435497db1ade23f45988c13181e2ffc23986708d6b26dc04588fd0b5a312c025801929ca194439c86b52fea19e467982ad052a256459849b785a2022c47ec8fd009653949f48a8b0b5a26dc1dc4a8b8b5a012c024801729ca021403993e9077260acb4486af0d4e095412b87210d8635cc28449b78b5a639c2be963f0096021403993e930565a2428448fd8b5a012c2be938105d24fa2338c27f11be19c480680150092082c798905d2b1e13b484c8249259246aa13fc3830afa44f413f806311f909fe045857d227a0e0c0af88fd0ad24e042768c3908664dccac7936f04fe099432548fda0ba082c8068245047e3cc484c88fd235519c6047806311be19c24b5c22f2b710f3e1a783ce91b32a2c0de931b2d362e1446c82d1103123663b88b6912d62e9c46c8fbb173d265e26d816492d72cecbf68a8a91b34edc54548ad834648a2127d2a112ee093a44ec1bd01ea4c6c5f182ef1031224e00a801f03fa265a427d17f1375208ec678daf292a3e323d9d1e117e64a1216dd68305b50a2e294828b04791eb69c08d22896f0b1ca4e41a984ca06a4426949c835308fc12281a923720c7402589f7096e01f43d987ad1e864aac85447b39f56421c78c803d0f621e14c6691168f6304b47d547ad9f5646e476384ef0ffe1e2c3ba8f3907e61a7a25bd1f71e9a4aac85741a9838e08fc025928b0e0a1c0c95984b726de07c428d955721be0c0c3d6912520de06a476247ad838e4a2c38292b3096e1c0c11f804b03e2146caab90df25b24dbc2ec89090706622c7d581170dee4c7c3d844b78096242404381c725161c0c11f8a4113c21c14959988b048a46e47d582a7115a539c3068cbd0f5a47347a690af238200f425b92ab22f60e8c8ac47adb11608fc0e389e125161c149598703115a32f43d68b128f63454434a90fc8f5b445410990648f4f045c65947778a865e3a38fd57b069a5dda373c2ad05251b1626b942e8d8333041394387800e0e1c00a956c8a3f147c9b645cf8b6e4a8a2c0d0131da63f2480790152ca21ec4aa344d5a02a397c80690131da63f243d9965103aa024c3dc91ff0ffa21d4b2695471fd6403c1d084471fee402c8678f54899f404c9f69142896b3adc733441f85b216144d983230dfe62120d1c1a306c212a44ea97eb03460d8426a992516710d860d193b703460f844ea83608347068c20f8b088347068ca2d8a88834712a42788e17096a068c21c972d0dea112c71b41a38dea1b2c25181990346055c16884b500b202144f581b90c6244dc542942f25cd12d6365884e883f)))) (q (q (ReplayFast.packedGroup 6 0xdc7f1859902be035229acce10a96001c35692dd09e6029c17985351e8a219229ac0070d5a152c2798ce125ba1cecafd801912720dea279c007294a4f4435680a70a960214991979b0395029e00394a527a23384356836704de49ac0e380a72f3632f49ac9053232a2d6a268c44d234d129e4c8944f217a451c8a7871b21010f7e8108fed1daa3d5c1c6c5410d550dbeb3b91a6867b150c8be42b7856e083481b8f611b86411215bcf591fde56a47ea41c58d5a54ac9ab81c484d712641ef426782be014427941dba1ae42648ce91ab0e3640320e2c15f114506360db8a0082ff19ac3348c5881db037c076414d8bc603b40c68c3a81db178c94d93c481ab14a445140bba2624bf47f540b18bca1cb4301406f80de1b4c0e2406f816201bc05d40b18a3605342a683d101620a5c95d80d48163153c0a6851b2e6a117c15b854d0a32076c1e880b104d2099c129817f048e0e0c4f293d7307a01b4a7f83e12fb101be1298269049236342a782470a9a146429a86db00de1b4c075878d01da027cc6f40ed81da5e5431f8615212a513c85c40d5894e035205dc51b029a1bd42a78519279a007c010823d052e091c135812b01760214257426b88be4bd428d814d279a008414b806b05960b442a78519003e08f41239735056e1bd4254806f021609ac13984d10b3e24aa15bc56907a209948ca93cd25ea346c010806b064a4d2a0e2c1c5055509ae53a801f095e509a0e2c14d0a9e598c28d83d101aa1b9cbc9829681ab153c00c802700424f34ac7826701aa091a0a6c5190a6264242b495710d9a26fc0a6824125e20c0c09185ad23ae15341e8867304ce09ac068818f038a018c1d5426ba9fe0354ab98d46829b16b42a6854f0d82099c339406f8706025c7fe8569012e0e0c2d6873900de02147e380eb22fe4f3c9c082e91d621014746956927e901be1c18097120a4f043b0806f13a605349d185ad0d361bd4b458de31b8905fe78285ac812f0e0c04b856904d25a0c9e7817f06de4cb2098c38d05e5025e303809702b209ac37a826f0e760cf439086cb0d7609ac04b838302fe553cc228131182e24142b382b724fe5ff215bd2e716124b4415b433d84d6117a15bd0f7055509ae04b8131048a0e0c0bf984502be228c48985650ace2414b23865f089611a4a28815f12d229e45568b052ef5025e098873b048a0e0c0bf984504e2057c7e3857d00921f1cc0090c704d6152c451891312521f7c04b8403056e0b72135cd9500be09c47e3815f0092252c37a8d0f0da65d120bfc17f07061674090417f82be267c39d833d0ddd04c6098838302be181c135833d308a05fc48987c90fb3478436147c9a8a20e0c9ce8567308a152c0af85ef0afa62bc22595eb2eee29645ca433d82be267c3f9417f8a96181c0af873b308a24a448986cd0816101c4e7865f02fd09ae369838304d6611422f873b11de04c413887c902b23f1c1ee92b329161f749428b3117b22894609833d0ded0ace2be815882630e0c0af860716de611458c81310a620acc68a98af002e411c12342b3826214c422f873b0dde23bc303827102be2dbc1c18abd05661f6470f826f25ce3f04584933d05551f661c1815f0c0e2af45b78b1902621cec47798450bfa1b6c4828f790ace14cca248535173a5a1432292851a1a175a159c2710706115422280211c3e0aca098cb190706181c0af8b6f308a2af439d89130a96002c49487df0ace1b343ec865f0c0e0e0cc22815f0a962c8c68a801912ba04c2591d2850d852c661c194551a7a1b4a584d2bb2ce92af629185290a362af4aa74039839200e257bd00125d12bbe239947295171ca42588b3c94eb09cc9e69789203d2706174963f0771123e24792a531fe4f724dbcbfd245230c24d1c2b905f926664e2815492bf0bac00e4959a006086c8c24919aefe46a247ed2df10ae47ac0dc92c5043a585a451c6091805219e1178e8690c3048c15547b78b9a1edc77447818f6e534a338c087011610d2329c34124a517767aa8f931f4e456c72a45af8b12268a28ad22915110dfe008837e89db04f409440678406019c53a44218186101a1eac54926ce52dc3ce800d0ee60fcca084209841239f4740420987120e5486241819f2a3ddc82940eb830203ac10492b7010a4edc9b881090e0e40bc6a74209809202142b493b7039254e468f40eb83024adc0428273041208c4075813326e21c1c13189490d810ac60e490c8841308241d28181256e0214139944d29ca04cc9db98bf04ff0f6c4b04209830204cc2d6418184120604a72808504fe09143b8826c84ff0ac42a5854f0a320824024818129ca02141399191289a09b4949827f010a082405f83d104e60924024824102be16b40de894b128e3544a50816b1822460a158c209009202141208273056245fc70f96eb1b9d0ac6042827304ff082404294e50302091413680bf009209040af80871b1206f44d396f717a63484088825d04fe16ec93b427f92da5bc46788d67228509b69ea81e512d908260c0808529ca4a148f0826d0412009c72c827f317e0f6ca2682b104e60c9c3b88d1110c10ac6a728181250a47841368209004e09fcc5f83db289a32f40428e1f02be360415898ff0a961f5a158c32b04e509fe04294e503024a148f0826d0412387c0138e59004200640af80730aee09fca26895f11d2) (q (ReplayFast.packedGroup 6 0x57c0ee8655132a2ddc20280c31411002e01b815901160e941d38087205e0e0c2a580550b324c5c4ee826f0c0e057c304800b0c3a00dc2a58071262208e43e68031048211ac2028ded16824ff411d864a80e300dc0ac815f0a9604a40de8071270e3a642358f95089226f420591e1027501c60428037025206f40cd860702be1824005861d10d205642a580a7048e01c438686850302581c4de86c5118e209a038c54b0b6217f4042803725662ddc1be954d07c201c49f68f890176133a053c037205e181c131815f0c12002c30e8159058e414c05341298c0e057c304800b0c3a00dc434902f0a96055c4a08e0b027a414c1848975014f22dc151936480e33fac8c584ce80ab00dc0ac83a7205e02140af854b264603ac65e98bf2dc6147c02a8037038e055c09e8159010e022c0af90c90a965b8c07583a701864af42028a6d048d01561398d4f04c608c495f40378a961ab40428037014e4c8c0388173036a0a7417585a72dc611242b3844d04e6015445f8255048208c4094808701d605542024129a5c604a202ac085011663a46a78054836b029c356854b2dc61ab4053935900e21ab4053815f317e244a0b9c071014e057c356854b308a60ac2d296e1122501c635680a700e216b20aac0a702be1ab42a58cbd317e330c28f808b22022f4a038c6ad0a96029c2d385672dc64c8c01b808502be05540758173184e4d6417592e327a209cc7958d4f04c6015411889e700e204a40e484411092218a0b9c6ad014e152cb719323010a05cc3bd82732f061ab4053854b2646057c32f98bf02e61decb6d85a702aa516c4cb9333243220141b741738a96029c356815528b6265c32f80eb264600dc36583832cee46c482f8e9f234a403a0aac6ad0a96029c2d393330ace0e0c01b808502be0b44318857707c213fc1a781551986102c0a780ad048211440578ac900e61bdc9ba8bdb145203f43bc889f0d321cb43978c2c82ab0d3c27f86ad0a96029c2d38567317e0214175865f08a209cc3a6944d1a22330c2058403184209aa053c15f0d5a029c1708155059e05cc2cc860911460d3c228840b08062b1c5bb99170ade2ee41d541738d5a152c99682cf02aa0f84053829d0bfa00dc0b981b5203a43947d690672ab253f4106914b0afa3aa20dacfa3025a1e1443c8757235505ce16794510a960b04356984510ca568c2d58567265a06d40aa80a705c20a74137803705a215dc0b9945107c209a43788ae5311a5574a33842700e60adc97193d108960d5c09441738d5a152c2d5856511ee159c160984510ca4cb41679451036a0554053829d010a0ddc2be844b06ae4b8c9e8893f025205cc8de437788a2100c48284991c3e0dea167c1b502aa0f8416080a7053a00dc04286ad0a96112416798450b564cb422685670ac612fc1bb839b1c3e0f7c0d28177084a1e8c95f8489218e53f41208bb4891305543568037014e0b3c14e82c10a9616ac25f8377089a61142b1856707be069421292bf010a1124996839b1c3e06d40bb87a300e6132c43282e104de0b442bb8a8104d2090421384a687bf00dc053829d02aa0b042a586ad08920b3c996844d0b56159c25f83770736054403984cb308a21940da83e105c209bc04282d10aee251c5e980330092091c13491df05ea124c24490c707bd1226a7e914f228e122485e4493ab46109c86394fd228642e47878f89022e488a244c5431a99109e3928ae5166e2ba4b7e8bc1179d0e6e97193d12fae04a21bbd55d084d04a60af8071129604a2167c15f014e1934415844d0cc211240aa829d006e182416781431d324b9c1d283770e1a4b8cbeb81290062580458b42cf82be20ac2d880a7070605541f082e1053a17f401b86ad16822b1c267918b176902ee02180ba836b055426c81bd0d5a152c16741558d5a152c0aa81b5037a0b3e0c28bdf02ca4c2c6c3868302d616ac7cf8b5a836b0554a2886ad006e029c14e82c102aa06d42a5932d308a2194167826f05a20e6c8f793ff104a14b423c8b028737469c37897d328ea504cb7e42cfb08a6234aae83dd29161c248d3900f20be2094ad1820d102615f474f41b5814e522c2cc815505820a7401b81b50e12436480791b11f4a150c4a141b5814e19340aa82e102be1ab42a589b9036a10e482988f6836b1144251857d25c505560af839b014e0b04167948b0c9a0a7426f988d0b32152c4dc86ad089212a4170826f05a218c42bb88f70cca1a1474c8143074a05540da97d3038a51d21cdc6ad014e152c2d585670aca113416782c1053a09bc47b948b092e137c6af849312c2042448286f0859f0b042a586ad0892029c14e8085037a30f416785ab13aa35241cd84278c12218a167c1bd02be355413b96f68583197c05341c58e5e1a6499384f881ab109c9b08d6a814f09bc0af86ad05e6029c3118c2709ce0af404b88b710562a8a053c54b04de1ab417981411fc6522c2cc803702be0b440e286091146181c4c791dd0e425a3c25484db09ae1304160844d0892029c1d281510116042406a888b250a0b3a06acdfd262d029e402977b14f100de0af86ad0a96338400380092bf657dca52801900664b8c05389e305e6050427985fd0a6a00dc7f1838301aa4b5c41586db09ae4bfc2d892a3047e192c244907f21c23c3a06ac4f30a96001c35680a705e60504afd80190a6a) (ReplayFast.packedGroup 6 0x3fac454879b110248d208fc1d9009e3c3c17a803d1fd6150c005862322823e24021821d21e60a74af7829705264104bd1811f02460abc2af81e711f21e543cb87a10ea655bc0fb8e890492387c1c182e502a508767c4800b228200f47f598f511a1076617b90b883571a5489e404f92ee00f6122823f1e1e450c83f8f8903b242e401e91452b361b8489d913d0f020bd46c290f30d265e4201ec1d9217208fc83f9143048a3c3c005829f22825294744803d2bf60e1c027801920820bd4b8b855f042a534c1578624807b076485c829f294a3a2400591410c46154c1228f891e1e00f411f907f228606ac879821d11b208ec17a94bb052d08ee04987b7291107661228f891e1e08fc83f8c29228506ae2fe8245047e09a4787914320fe16dc04981ab03b24514c24887510fa47fc7df877329a642e417a8f892b360f04c56913b22624784a73862d091a049cc5c844483b306ac879823f20fe450c1228f0f04de09a413885fd0016450488e8f890a6e00f446b91e10476076414f8449217242ec89d861b1be107662a981d900da07c495984b9002a29d496b423b942e52940ac41ab84de08fc00381ab228a36642a9823b006e61ac87c96b5076617ac2f48507137e4b845f1423b848a06ac8a295fb0066005c00a8553000e08fc83f91431e1e09bc13485fd03b20bcc0a0800b228214dc46b83e1250a530439d86632a565be457a41aba28608fc83f85b7048a3c3c2fe984910ea47fca6a94d321720bd46c28f892b3644ea0cad39f27ee4b7a09cd2d9048a092c11d823f0356155418e805303b202141538273205e0654c47931503924dc40308141129625fc38391d7293204e493b4195849608ec04282730aaa0c7402992d9205e06ac1538245131a15f435b823f2e820654a7187af0da60a1ca3a4195810a15e4139944d25b2091411f81ab0aaa0c74039805303b20d3c043824f28ea2c4450197eb2e6a2cdc25484470396065413586ef0e4613e442b91eb258a2bf2135c95303fe44ca127ca412b3a05b4bfb94ac849708ec2be8555063a06ac35b823f21f2091498c898d10d20c1c4e6423b8af2155418e89090aaa0c740e38d8f0afa06ac35b805303b2021c96c90c904ca0a9c4268ddd048a4a2c10191d729ce2c4cba08155032a2aec10981f515322f32105c1ff050220b20d5d4a50416112c2268555063a014c14f865f159a092c122823f10d22afc0e3834f251604ec38181ab09461c2411d424b8af2193414f8555063a15f402981d904961c34387824f2aba1b544a785330aea018ca4e822f0ecd093e2be824b0e06093c2bc844b0e1a11a432f864d0cb2082c3188555063a01cc0ec925328ea5f4ca9099192e522cdc04287d713e21ad420f8a99191d092e2aa831d10d2112c22698930946197c2be844d04160a7c32c824b049e6464a9097d3166e51d4b9492530c6246bc20f882e849f1984305424bafa62cdca3a92530af2155418e87070e9a09c4134902f13e2091411f84250ac2121c378834f0bde1c240d5823b9f4a3ccc84d8c292361082e22684fe83bb38cc32541b5801614920d8d0391d35060613283251355055676f90631ebe416cacd9064829b17349c441299e3645b41f6915c81cf08c46e740a781ba241c6b1824f0fcd008e0d1979c801700dc2a5808502be002c52e824503e20564817823f053e008c00d988b0c8e4c3c46f827313ca4e044ca40238a96008c30396e28047002c01b8a5d047e21a42a581f1053e0c040ac8b4f0afa01cc8178d8f048a02143188577084a008c1c1808713ba4ca413180a701d609cc6ae85a7080a102c0e3928b26664af41da84a90e46255404280e7029a0164544812913d505360a682d709b9053655d8ab9025228e451d8475029904a6ad298192c2e179423a8bca81cf021446c84dd05ae318c62d8a3d18be11d46c540a7806e002c52e854b03e20a7c0ac902f169e1094011808713ba4ca42be824502be18242cc88a3014e4a148f08ac708923a62053c037001640bc0ac8b4f084a008c2cc854b010e27742be8d8f048a029c74c813b0892102a05dcc5d05a6324a053c15f114600dc005860914ba152c0f8829f265205642be8d8f048a2b1c4b04023801600dc0ac857d1b1e0914042854b0b5a3f1cc2285ab0c122454a80827e801702140af80370a96002c0118159205e21a4039857d009245fc04797f91c3e3f1c4a387cd02422114a7f81c9038e090413183e11a9e029cc2289af0bfa00dc05d90c729fa039cb90914f2c364202073cb9518c243ca05dc15f006e152c2bb8a811582109c88640a78c1218740af80370a961a8c4b2859701ce0df46a04023801600dc2a580230ace16ac0ac85672322006c1cc4023801600dc2a58159004619b41a64023806e05642be8023208241748268fbd1ebe15241c2960a804700dc0ac800b010a00dc2a5857d02423f1c053802300361fcca8080ea804700dc005854b0242029c0428fc70afa057cc2285ad135e522c01140a7a05e1092011c54b0b56159447b85fd308a00dca8083db250a20948868f31201a46048d5820b004501c633580d480ab198ca66861f0609002e0af80370a96056404383a70116002c2cd85a30d521a8c14780eb00aa1eb40d8988b1ab2229c42d840515ee030c12594cc80ab00dc0ac800b0b4603ac35186a90b36022c1d3902f010a))) (q (ReplayFast.packedGroup 6 0x2ec4b4181ab04e643e489c83031a92533415582e105de112c101917100d61d1c23883b12fa6203448c41ab80fa1d2c192899882a7057c01e81390afa054c0d581d1009e5ed40fa801d80c204e42be857902a209dc00e911d04de4d7487c824703be0aac2a891190c9a406200ec0850afa15e409c83b904e6091c3b892b705d6042400e943b08023a6423791b5235e112c22f860e83eb04e42be804d035607440af804f011e021410e8273048e1dc40fa421d809a0544047857d027209bc12381df0556099c0fac34f0211077e88e8a0b2ce9013e09c804d0afa2314a4e8063009e407c15f82e1011e09bc87c81510606091ca66895702ca111c6be41d1896e26ea0d5c57d0272077c0e881ab2f69077e2be813902be07440d5949701420ee4c358b992b0502860d58139009a15f42bc81df010a053c0a8821d04e60bcc123911d21f20a744ab86f90142251c0fa88cd0212100436b40a182a2053c4ab829d009a15f409c83830142021ca738031022205d47fb900b1f7a300480a421d827206ac2bc92b705d6091c33d823b0ee20b741a7801c83eb515c0bc864083bf06ac170823b0af24e4c15d82e1027201342be808502a20b9413982472916255c89c801d010e0d4401895fd02221284a5b41d183a215f409c89bb1f063f6c83b949d009e010c16185fd02ae06f4123911305ba0f84b0d41d1809a15f42bc813900e60b4469888c5293a018c02782c5011e09c49c3948b2bb2608428682471702407c05681df28ea27c4be98b011fa6211a0a9c03d009a15f42bc813900e6057c0a982d11a620984a4e93cf00c6013c5c085210ae2090421a827130d6407c39187470e924e1c25b82890ebe5c644f897d316022b3c7e98d8a82a700f4026857d0af204e40af81531fb63fdc808900d071607447de81f5043a08ec125c68705d2061c274900a847704e42be90110af208b42a895fd089a24dc0428e5d04e60c9c69d422da996405210ed00d0716404c14e82e105de4054403868f2016313405094e683eb04e40a98fdb03a23ef4806857d202215e47fb8f551f9e068480581f503ef112c15541f5827215f480885791fee40347e781a120160764225900d2026404480a938d1b6e1b849a981f51765076637b844b0d1e40520e8c04d0afa0984a4e93cf00c6013c5c0901f05720b8492d8241086a43e43a4827a83570ae4a4e4153809a15f409c807302be054c13881ab04c252749e780632e76148492d9333048210d4426948b21f261ac80f81d1096e4434817875f0eaa51d44f88fd30ac2260a0e8d49d148e0ae4b7f41ab82be26eca4b8a47223a09040a881750222045c01888f10356436c1079034835707445c9828b1f8105d6a5b853d1ad1054e026857d0af204e402794970086054c4dd906122d646d4bda854324861e543ce879b0ea21e243f0817507060214587827323420c8422588ff236d05d6042808f02a209cc47882e51726497c86d4153808614f410792430f361f84831808504e60c8418886e11aca02c62269064809f5274042884d04e500f601e8feb009e41fc058914102a6040c10d82192f463a248798253293a61c417482e1075250ea081c17507c2013c83f8241250a47844b8913b1fce120401e8feb02063e220bad143007a3fac027907f04823c3cb68879d0ee63e24c56800d1181054e01e8feb016245040a98e89043617f47f9804f20fe379c663879722521d4cc3890412d6a62a20a9c5fd009e41fc0ba89cf035609040a941ab81624504027907f007a3fac10c97a321e6094c9e78a47094905d60589141009e41fc01e8feb04d205d410c97a321e60984c38949d00c60b84c3595d7227a0ea4a45801c82eb0bd40ec85fd009e41fc1208153046a09bc13880b103ee0f846f69279035653047f3984f140e284c506874102ea0a6c91441f7807a013c83f8241173a3fac058914103d21e6443c85fd22863fcc3ab913f089244ecb618f8883570bd40ec803d009e41fc1208b9d1fd602c48a081e90f361f842fe8153046a09a403983e11bda49e4a609383309e0c3c186874100b206ac879898124520a7406e8bae835702c40d5914083b300f4027907f04822e747f580b1228207a43cd87e122864514370830e82a7450c89885b5007a3fac7879285315502c68a180b10d0e002c8a2804f20fe00f47f582411e1e2e7437094eb0a26184c9da913b07c24a144b891e08163450c01e8feb001645142a3804f20fe090478786e111421e6c3cc888110f202c42fe923d07c24a148f089712f0244ea058c04f20fe00f47f5800b228a090478788a10f3221e43cd8881228602c407583e11a9502c6744914300164514027907f007a3fac96587950f8a02c410b967121e6094cac792f51762007c15782b9217209e417a823d281e23dcc5f40b19d1200f47f5804f20fe450c00591450dc24b2c3cd87e102a6151c2bb88d90b5a01641c180b103b2094c491904083b3002c8a286e1164e0f4453b40b18bca02c444192a1049a4b3c92c4153848217f41348da3250a545417a830e809f013c8a141238c2a1f0c7df9404809f00f47f58f890086013c2db854324861e543ce91ff0f1208b400695f8823f4f6c8bf404f85ea013c78781d9023e048c0a9913b2bd24aea0a9c03d1fd645144588f8882473e2408f914503b20bd4091913b25760b84a734123807a) (q (ReplayFast.packedGroup 6 0x3164c2973a815f05d408b81190896435204ec57d049226ec129809d008602bc10c91b5018a4272057c04320ee444c88885b70a86490c6598795001a627204ec6811f05015615686f6801f0084124803d0f1a0154bbb812104a60384007809d015e41dc10b8e72815f14fc12481c30b6e490c3ca879d23fe1e24455822b001a02bc10b8e9713be1bea057cf8324ce3a1204ec0e12c62085cadf400faaf65ddc00582530492003c00982692af6153426a871e801f5ddc1298fc91eaa55ec00580e10a9a048406382690542003c0578fce80ab008401e80551cbe02740aa900b02fa404c00590150dc214fc13482a102164aec11780ae82fb0554805809d0016405472f90131eaa09240098ed3088e403c2c086f5030a10b41fa822f04ca04ec03c834f0de1055604e800b202610a4063d015018e397a04ec74b04a63f240ea90131eaa1e34124809d1da6594404987b902aa402ca6f8111022e3f3c72284470b0105563c48335023200043ad409d9f92404c8088537013a10041fe900f200622ac8ff88751362485204ed0110e963d543c68919013a15440d5844b255e1d848058fcf055e10c204ece5f1eaa404c80a80c70d1e225c03340558f1a008402a81530e96094c124809c82a7395410d8fa6813b027409180c58b6e150c92187950f3a47fc3c480c482474ee48da40c5b25e08aa02ac021049200f400584a1018a01549468269054251340a9873d02aa083475292c72c62048c74b4155a0ca4b1c964904f1dbe048e04f85bb0245054e02a878d0482490c3cd8799110221e40a9820d31ee41920a9cea51c92352c1e083e124263a5a091c3fd07b503162b4825b04a6153412481c304d24c8c1a686af11d240040a9800b0a9a4c8c343878d018a048c250878d24861e743c4879523fe055486e907324ce16dc006822a82ab12843c692430f2a47fca5990a1045246e2091c4a11ed63ea47d585b702463dea0a9c2b90a1655ca095c2af05724a3c7e74129a13a083c8184121aaf6002c03540f1a6ce491c8da409da13a086c739405580aa3952033c447201d01567aa820d1ebd00860af803d02a6008411f815900aa019c3a5854d07425dec04e832531164adc13798bf02fa26bc1758804813b1534005824101e210ac30386091bd2166404e81210472170447b812905560d7ca664129857a539c09b8b40824314cc31389f481e3168c1dc409d846e141417c89f480cf0154c38806700160ec2033c15930e2015403383b1064e0c945d8854d311604ac99186070149019e02a8159047e019c2a692e325ea5e4c15c958f003e15a4120809d2646181c3048de906be1414a66409d8b7a272c11e4067b0e20ec402ac159047e04843a580550a2e14642a88207040a5e4c00f82b924d608f4042827321f20c14ac1816913b627b42d78aa280ab056411f81210e9602741208055002a081cbc495dd0406148411e988d00ce49ac078986b085503c6aee82ab2f12276c04282730c161d1c7288aad13da2a445518b3723e9019ec38806703e603c41ab844d030a1b0caf58d7502520e2c54a8adf20f62b8a033c3571fcd01560ac823f02421d2c12083592dce0554225844d080e5454a4195c300ce0ae497182e105d20b9497f805482ab0d64369823f07c204843a5987103e61e34b738155076a0fec0d8979300ce570c24089191afe0d4c66b969f106e128492186e1035d06c65518ab319ae1b8c41b415586b25b9c0ac86d3047e0274090874b176261c40af80f1080e246437c84a9088e132c0d8895903ea055419386b112bd0556168822702aa1bc457282ab05f62cdc0ef872306c907d666b83970ab65a7c1e08fa683bf0b4427c922910a25bf495082ef192650645de409d82b208fc090874b30e20b4400b801f013a02a41ac95dd0406101cb739393057e2464254844d099634ac155832502ab2444556412182b208fc0af800b0a9a048494681df002e02740548359080e111c0aa81b1041a031c80a41df82be0564090854d0016077c2d598450b5a08f413789f50aca0bec47b41df82b2057c2de823d21960ee2090c54d0242563c5d8932d1ffa007c47b85bd22be503a010c1530042056208ad77d2ef239a41098ea081c3424488940c79eaa34e4805406ba02a3a9410b91148043054c0af803d00fa01ac0058021251a031c07086e12cfe4052070c07d00d6002c0708013048d038603e800b022a077c6f480e083bf002c37a807d048e305c4d08085197a09cc17297ce822b01f41688bb3048e02b4028811503a21bdc04291530c550746c45842a822b1534138826f14662ff406e8d630e621cdc37b8c310b461d0a070c6f5182e091a063c03d00fa4a3400582ab018e1b8429f80e10216083481890350b6e048a085cf55022a3f3a070ce731e0639fa063d67f1005008601e807d001615340f98569279a4bd4b418bb1002a008415c9793018e4c8c99686f711ee22bc6f486bd1bde105c070810b1f55038637080e122c6111c0ed410b9006437c85090e72ed24622070c68d0d121b845d980e1183d031e005807d25ea5e4c15c85690a9a1abcc45897b048e042ca6680c729561a0a085d0cb122e0d32035c07d0e9601ac15c95dd040a00842918299048e042c38192e3060d06ae1d8921c821706ac15c856d1346182c085827283570ae4192832705f901ae042807d0e96) (ReplayFast.packedGroup 6 0x7ae0f581f50f36144c7654217810a387a0c3c07b00323b4c79881871e360e14a274187830e099c780807b1e6200647698e49042e1c42133c1871e023cc400c8ed300f6099c79a82191011099e00c8ed300f664c40754187830e3cc400c8ed300f6513c1c183910b5a3cd20c3cf31030e01ec01b8f3507221a1c19f8019173a3b4c17487611dbe238422741878d0e01ec00c8ed30a920cfc5ce8f3905de0ba476194db124e3cbc0c38ef480333b0c042826700f600646a98f3484cf006403d833f07065ac412dcf0d1c21006603d833f04b6001c4fb803700123b0c00b80191e72099c11f8ee71e061b842db8ef507020a5414883e1250a14a4b8d4267855e01ec12d8ec3006e3ce44fb80170012001c19f8d251dea0af413385130c263cbc17486f70c660e041f091e1250a17ccb25426780f6096c01b8f3913ee00cc00482e9047e3b9c37085b711c63ed41c1875884b7096c2b4826b04ce4f3a135ce4900163ce4761807b0a8a096c13396831e360e24b0542679d86002c79c825b0a9e01ec1348f3726461a6c370868707064d2212dc1a100f63c047618edf04ce39245a78f1b1e621a4c1c2825b2691099e03d8f010ed63cc212dc6e11e6d01ee12d8ed31e623b0c08c8f3900023c3c13386870d1e3cd42be98b31c920d1c03d42679e6e3b0c08c8f390002096c76981970f3622041e58f2f1e1e18ec36f84471e65096e79b8f0f02323ce479882671e021a4c76181391c9214fc87a8f2f088e225c79941199e623c3c08c800115b904667698ec30232096a133c07d1e1d046608c8f0e84b70004a62853d00163cd208cc11908963cba0d9c33f000102964e280a50365093e5a2814105a2093c9808260849f2d14168807304b618bc042824d049e31f45ae8a4518f631cc125994684b70b4412d866f04c3093c565425b8bf203cc5a282d111b61092127ca8105b22ba2126cb450282571c13882d104d20934130911d04b64acc632824f1f8e12949e7426185a2571c126815f1582152c156425b849a2d140a082d1223a4acc127917f048d093e980957b150109365a295c702be0b440f78ac1223a4acc3d78158849706dc565423b899a45d41ca912a84731f8c748838b1d4108de0d1899a84571a548d740b3946628b42568a2a81535f04b59405d80ba02a42bc84150772513405940a99a920174177833f015102ce115805d05de02cc987820f30220cfc0428001103908ae02e82ef041e0cfc0b280a9800229e202ec0a9045605640268277041e0e9c974815f0d6e112c36e90c902720a3c059981108425864b3b805c815308ac0ac804d010a057c8648139051e2334054824680bb0174807422b95e201340ac410d8a8e0432082cfa5235e403c7dc919e8167083c042993701661544311822b05de40f403e914d29b23f1400c80271c3e1d7435282fb069e0414123422b8166188c0ab8659152d02ce115815702b240bc35b8fa1028644bc059422bb26e083c1778e2e841f0cfc254820f05a20bbc1788133045508b62a3877684570004114d6a11671089e0de8b0b196d039e013801701cd083e1598e248407444487f838b221907de25f845283eb1b8419e41df872e40320ecced320260fd480741d58af23fda0e1d45d201906c68098fc9202a1b842e741afa2da5a0c83141ab867e05742a0853b001646d20d0c00b1e7105f6b4189ba82eb042c0b84155add213e4ad988570bc6222464a8f4b1901048633a82aa8217160c2c3805881df230c4d381b281c308fc0f892530ece108c18180ef1a6d031e29b920d2011031637091b6813b1b848d6406789061bb2018c9b90db90086384834f1e39003e29b9012800300f4000807d02720562000c0210492070c01e800f0062019c12982591f92018c2bc804d011e40341c1857d20223fdc2ae8f55013a3f6c34a80c520161174793883510761d443c5800106d50316ad6844b126502760318579009a575c042857d20223fdc2ae8331018a05445e990131f9e26b429b85b7022e0bdc3c995e70c1a212c8054067807a0084007857d006240442bc8ff71eaa26ec7de900d00ce3f3c0d0900b03ee15f44dd90110af23fdc8068fbd1f9e06848058d3103b204cc178900d202207643439013089640549c68db70dc2225c4db4067806240342bc857d1fee3d5403390110af23fdc806838b0cf6092c808822d03b21bdc2a8862320161614281866308ba407c61140678afa40441c5829d202a1a3c600889700ce402a018c57d013a00c40639497008615f449085432aa1031e042804d0afa09240e1825304b2018c0628bd302a2053c4d3805d018e3ea47b592c9050a3b0a063c24903860214062857d018e045c08c8fcc818f010cafc8cb30f0e46d43cd80af8a86490a02ed1af1f4a1e9c86c4031813a0214026857d0492070c01894971f4e3ea4129825900c6031429e8f6b17a605440a78f7b134e4b247618d1f0df60f847cc86e518cd00c604e80af0942010c042804d0492070c02e8063018a490c3ce87892bf200c408b90dc80631e2402195f913ae044408b8ef5184200c202ec0af094215e42be892129365ed436f804324861e543cd87511102492431d85130a22199c308868f0d1a0cf470c916b20c2138c02e85e306d902be021809d010a15f412481c3015e0a7406289210a861b9492183e30f3a0bd43c48d272b81))))) (q (q (q (ReplayFast.packedGroup 6 0x48e023853d0aee17f48d583910246418c49093eb3151048e026833f0aee048c134811e824717f47519615117245b2041c39724a902067ed8695201901d600c96d10a861e743b4803f0246020c03a808082470064b6887970ea6150c01d82690bfa39547d38cc731523e4cb418f5e809b006401d801504d20cfc02681870e96048cb4183f31c224fb20c3c01903ae013401d91b51d460e54a8d404d809a0cfc01d801504d200640c381af07e653f20d7d6912d064a320c3c33f007600640eb8f7882fb641c0d7404da7da013419f803b002a00641f9929102fa4a34a8d417da3c20f8413482db176218dc47b404d82b200ee026803b002a15f401e800b003205f4a7e8f5482fb53f4809842f20290136138803b009a0e0c00d98451f8e00542be8b9d007a002c00c83e107e64a448f098cd2c960f748d1848103da25e2026c03b009a15f4095d44f0079013601d857d007a002c00a85fd0032404c80a94091b221fe443c923c8077005400c817d009a404c7aa80f1007600041f9838c8077005401d826f02fa0134078900d1eaa404c007971f04d209c42fe8019030e06847fb858f10d621cc43787510f421ff443c8d91007a07e47de88c5293a4f3c0318a7530d60b840959357100507e600a90130bfa2c3cae881f92016080c22381d88407491491f97de830f00540be804d01e25c7c13485fd0af25a0c01e940930ae3ef2078d00d038601ee1c581d4809b00540be800f00765c7c13485fd009a3ea48d580f103d21e5c3a9807b07220e2c01e857922d901ee8b7807a81e300044908391293a0ae46e190dc809b03c400a817d001e00eca4581512e3e447413482710bfa00641f083f3007a0004026857903d21e5c3a981a10b1e0e0c0c394e3128e6304af585192c4106862ac93cf2ca9061e2bc938707062e54a718741107d03c600a817d001e00ec137948b2e3e0b442fe8019030e3e8c07895410f321e5c28785b510f21d4c7cc87571f4a080c0d080008407163c735839107f600f20c3c01502fa003cb8f801901e21e743b9818683430e449f64187a6ee52da0bec015003240448da8fa70a8605f42da85b7230a42744e782f507aa35a41f18001001a172424e417d802a40448da85431f4e5c7c2fe8019067a550419980c53196112c8d04093a35e11348db400f8a7a003a01dc03b012605f41018271223a00ec1c18093007a5cecacc82690002061c026815f1f8e0ac20c3d11d00e609c4137805925660a6c3e5872f037211e427d885723d6040406e8b1d163d05f62bc803c812709a400a803b067e38440be803b002a024c0c388852021061e01d80150722403401d888501270cfc00c83f331960e448d5403b802a09a42fe80190076061c19f978d318a0fccc6597c704320d8c3cb87530125061e01d80150bfa006401e8001030e44447ed8aed007e07a48878797089a1d4cba08592830f00ec000803d223a068cacc80592e82113411595ea8077005413480190076447487c85fd030e0104bc683490ffe1fe43cf887903424fb48098fdb14920cb42eb850f20061b6c634858b139e26ec3438691293a4f3c80a96f526ad06866d79010830f17f401e80010bde061c80891b531565b442da8799230a21e41fd8757235d061e0c3853d007e07a43cc879710f21d4cc54858f0a1e15642ea93cf20c5061e8098537030e21dc3a9953d03a9061e80985d7248a400c1fd89b08077005413485fd003200ec01f804120223f240008186807700ec00081a11f92427c84e853d03d25474c5541a1830e4044ae591b4830f061c80990f10ab2157c9e78fbc830f14f4b2f87990f2e21e43a9923f012754f403dd8a9035d00eebc683490ffe1fe43cf8879007648fc8da9013222608640f4403b9f924274a039076802b09a42fe80190012005401d807b027200f402081ab07e603846c887f910f248fc11f8139007a29242878093030e344c25b4187a13a41dc818821318d1038609c82710706096a049ca490a1e16dc84e907721421a442c5407b802a056201dc01502b2002400a9113223a00eca5286b31ce21bda01dc04b002a0024134826f222646d488e8271142e2e2401d807b1ce20164109906300c610d203dc00904d2005411f90f904e24474889826f142e2e2401d9457213e46d414f90dd263a0bdc165949d24ae084c831403b83de012c11f91b500f6418c10980590076038203dd49d2b723bcca3a803b9a2639c200ac015007646e400491b5003201f401e804104d217f403d8b9720c646ac2af8391117501ee0048015236a01f401e8ea3072a01f400a803d035601ea01dc009002a46d403e803d035600646cc8fa9047e3a8c84f8395012633f48f08449234632748d54015801201f401e81ab0032010413482710bfa0fcc0c395fb1b3209bc11f80150076024c91f85b710fa29243b998ad2e0d00ee01e8007213a5ae4739803b20620e1c1d68a750779061e00c807d007a0fcc02085fd034100ce0d183f1000100260c3800b0bfa0064004807d007a0fcc4fb8033034308fcab08f6b085e42820c3c1590c12153c18e93950c0e33ec5a7804b027209c40af800b02ba00f400d81870b5624a47e38e1f0aca1be4314418782be17f400c8383105616c4716807bac163ea200cc0191da601ec0c38f311e6a0e44a2741878342061c79b85fd00f60cfc00c8b9d1da6) (q (ReplayFast.packedGroup 6 0x2cd406280b10cea0b440198067016e12ec73540c582be16f44c440b7803a00fc04e86070c12020c05082ab00122cd4009824700ce02c425f8674816315343868565057a414c49492f3026d0286137809d05a200cc5988b2d24522ce42698a7880130074004801325b1027601f80458566007201fc03d110a00fc00e800b007a17f402286e12c3a048cbd24045803a17f480a8fab0012090c02295612141024e80990150dc2587201ac015007a0134a044033803a002c0198035007a007400084a900ce1bd40098b3e8107002c00e4035810600d4a7e4083824600d425485fd202626c4bd2961c806b068c00083ef006a00fe0919012806b068c00083ef09520c7c19f83e100660784134944f070606bc3e381e527be2f7a019c0190066006400a803b006a12a400e800b00ce17f40419015237201340008da2806b00fc01a8e5e810712a400e800b00ce00542fe80830eea1dcc3ff887f0f3a2044496800103c6404a041c015048e09a400c94f1016e024404982f5214a020a049c5fd139e08f480191870b620cf2041c015003217f43cd887b114248f48094075803a00ec2be82711f9201d41f093d512d901d6809803d008a17f4ab04021891e137a00ec0210246091c00e91b5213a40440af85fd00ea011c6d7961b0f3a0f841f283ef0f121ff48d78fa7012605e40bd808311e2349c4de4083803a46d403a8123202236bc3ce87fd1f4e150c0414093803a46d409190110a860b74041d1a9299e3a8203ac01d0042048c8da909d0b6e40442a185fd007a0004aa180830346024a010c269003a46d409190110a8609040268001003200fc0f3879910f200848c2951505ea1e6c3f0803d061e03143728e02809f00ec0268e5e8047513c8074021803a46d42fe83b51aea491200ec269003a008c02680010aee00ec010804f1caa02747d1404f80460064010804f07ea048c007801d009a0004b2f803d007601d474f844707963a6a03ac075072e008c027801d009a048c01e95eb088e104203ac01d00460134000857700ea008204ec39700e9013e00e8023003201340008123001e013cb2f87970ea61e6443c803b004217f4c55923f0a1e39cc2c783972131008e027801d004215dc2fe8023013a0f840508f6b1caa054cafa40a1813a0f840118577009e007401081230bfa3dac05085b72a850276011857704de013c00e80210246003c87c85fd013a0b74a2b8f6b0b6e02840418fab016200f489c844d27860d847d240b18aee048c011809d014209c419f817d2d0d0286000833f023e525a04ec023003a15dc0a98023013a0074091800f0bfa1e3472a81e7198e1e5c7c987532c2a62a47af409d82461e3400e80210bfa5c140d0803c804715dc0c380232d6a008c01e801d0142546a011c5770246003c00e80430142079c3cb87530bfa00840c3804f04de1e6443c809d07c206842c98687018e62a40d186e100460ec4b0a80b120bd008e1378271049a008c3f48a8083430e0ca4981eb1d4a0e5c8d6409d8aee44e400e80210246003c87c82710bfa027446683fd16a9061e2bb8123001e007402180a103ce1e5c3a9879910f2013c01082710bfa061c2bc81a10b1e16341c1892500be075c04e856b0eae17ec84d41d787c2068ca4982dd19ee073e0de8d50830f15dc00e80a104e200f4a8d817d80920e0cbfc8e108143007400080a11b5e05f43ce84370f8d05f6000801d067e15dca7c40a180020cfc00e857702461d2cb4194f8813b49142b5909281076124aa2887e809f090400e80210aee048c00785fd003200ec02680012cbe1e643cb88790ea6258c027858f0a1e15642ea83e10106027403a8e96813b484c2f6961518721092041c021003a006402680010aee048c007965f0bfa1e5c3a9803b315201d4734404f803a006402680010246003c010965f0f361f843ce8789007a00ec02789cf05ea020c1cb812d1ca9020e18786e509a2027202dc2392e1d013e00e804d0bfa048c007802100320004b2f879910f2258c01d87832301007600e8019024600ec72f800f1eaa013cc62839531f65bec3ff404f8246007401d8e5f03be000401e812304d2008400785fd009e21bc43c805b13621b84226901480b7048c00e80190076397c01a8021001e17f42eb81d9088e1134448404faa7a62a47fb96831f7900762bb8123003a013c07881ce809f013c01e857903be397a027c3830aee0cfcb1987c72d4d00760918f550aee048c02d8e5f04d2090488e815f201a020c01e8001030e3f6c50580a1009e007410e40838246403402d8e5f004209047e485b704e2057c2fe833f2f4a29241f0826d0e2613bc0bd81790ffe23c43c58d272ded016e091900d0aee048c7aa80730f1a00841208fc90b6e09a400782710bfa020c000874b067e2924a67961507c225b438987f51fee12bc3a8805b2a3e081a041c123001e17f40418fbd2c2a447c7fb4021824600848094123848a0052010c123000214f42fe91ab00420064134803b007e3a8c1cb81e9198e05f43cb402183ae048c00085770042282c02c40218aee46ac7518397007a43e40af868f2372113449b803d089a46c4a28800104e2057c2258237093e00848c792f683af46ac0918001007a15dc88e90f902be15e49c38a0b00b21a3c8dc844d28a246c4ad1844b069e24dc11b41878aee0b4434a959900b1) (ReplayFast.packedGroup 6 0x5acc3d98cae814f012c047805f00462f4c00d81f10a364b64a528061010a387c78680a7302650b2053c26f011e017c5e980851c3e028617993932859008e025801b03e2146c96c8245294a4e540478061010a387c7e38f0d0f5e500c57989091032072405380b10046028422f82cc81632424126911d2f8e4e1c4108bfe814f500c02581f10a2e08fc96c8245272a1ebc04280931086571c4aa401b8096023c02f8061010a3c343d7815f000e242400d80a7016209cc122823f03de26547fd81391c222d144aa40b1800e029c4348909010a3f1c40c80b11a2608fc18080e117121bc2058c2ab000e029c0428f0d0f5e04e488e92b3270e24d422a823f2c71029e00488de80371c2c46f8245003502962218d1680474e540428f0d25b2008a050c6b72d8a29e437b8aad23361624546847917fa1b848e6409d801216b204bc3a50ace1d8c03280850afa36540a8809731160ba400d938101d61014205837f09b209cc4338f5c812f44bc233809d074a01946ca8b4f0b5a09bcb0a85ad03f623dca638097161102761d280851c3e01946ca8b4f05de0aac170982b2a9e0a6447b809785f6091a049c23f2ca5020e1c1876480eb094c5d8827305be0c94193825f0ada0292035c209217e42d41c78e7a809f12fc4be404d8372092c9db8c78808b2b9c21f804515ce5fb4603404595ce334463d8045061631b40b48bde808b02140228cc500d6334435f804d19921ca42548a5b037201d465a84df010663745fd8cb9076a48245e180dd15160f9c0274083808a33140268cc9037251ec42b91eb032204040398d4880eb1364573406b89b62b9a027c00111b101369db8ae6808b2754573403f8c2e186423e403b910a00f201ad51b007900ce05d82d705b230fa011c06d2d890076ba082a70ded00460428e1f007a0f8400480111a26188cbd2801d006e40f47228ff3057a0b947e0924104e60bd43fa8249045e47fc011901330ca3f22011c88512426194094401d807a004468997a507c2002c7f992410ffe1e7c00e8daf1fb50076008800b07c200f468997a51fe649043ff87750f1653f47aa801d0f8e1a7c00c401d8022344c1f0803d29fa002c8088f552f4a3fcc92087f70ea61fec41c8e111fee4034ac986951f7a3c9c8bf900b00320fdc224900e8023021470f83e1001200442d68c4b003a1054410401d807a2d3c3e3815d12621fec3fc888110f253f480a8d4b20250046042803d07c2623c9cb87bb08b25d5c26c84bf00223c34604801d0d6e5d046ee93e900b2071c10c80f104c100763e380851e1a387c01e800905a2101420c801504e60074174827d0e2e0e44af8401d86320a6200ac32705d60b942074011810a050c70f8009270e4e4c33d870d0e2a49c414c8b3304e60bac48440098246002400a803b00223d5412080748013005401d80110012000419f993103c900560048001067e020c2fe8123002a2e74026803501250056120826902460024000833f002a00740d7944e803b00240008123048200546d7879910f25e942fe832d004609a40918083001200cc00e91b300d64624b3f8bb1013e0ffc72c88f6802b020c091800900025e9400a801d04e217f480a90131cbe06c437080972ffd0056091800900020cfc041815d0bfa00fc94680150482011480a8e5f1f921b842db85d310fa1ff4b26900c808b00541208123001200fc9468083000217f4023873d2cfe16dc0fa403f84d2048c041801d0ad25e4c1024011803a002c0048001002236bc3ce87890f6200fc0048001002236bc3ce8789025a3ea201fc0090002005412280112f4a008e2fe81ea8023004400a82450012000419f815d2f4a034c01985fd201e40548098f55112205e4370949f1e2e400c7e784c330764aea00ac0090002007400c80150016013480a9013085e3d52008c01d0016048c156800900025e9419f815d0bfa0044011900d235607ac8d640118012000419f815d00220904bd2803304e217f401f8e5f201e06c40a883831aa100fe00480011b5e513c3ce83830f1204b401982711f4a073c72a40238012000489a8393289e3d52008c009000201340278f55226a4032004c033003a002401f826f024609a400586070c12004402282d1013a091c011933f04520aac59a80c5016214ac33a409d815a004c050402394f2048c1238011003a01143048607001609bc01f82ab166a031405888f705f6494a008c01d0016048c304826900120f84137803f006600f401a80ad0482028415682d100220424929959d013a019c74f802309fa0e4c3004011801200d406680bf024600743038609007e0f841378269001602b40508b3505560ab4120803304e2057c93282ef037a252c02c899d2e52035c0d280a702da5674c1d896d002204aa053c6d9277e2d5a050c27116362cb459f8a0701ba06dc5458b39276e29e204ed48b09bd004601e8343006a057c2fe96f7037a23c400897392d2207acb3c403f803a0f4404b800b1bd22a02004c01d02be00fc0418009013a09a430386090142004c1558b35048e031405888f705f61704a07882b002e029c3698d14814f007401f809d01060024304860701422cd40098247018a62cc155826904de02c447b85c3327201641688271016e2e4450c8b6d164e179c39880a6816f00fc04180a10556002400e8013048e1824303809d04de))) (q (ReplayFast.packedGroup 6 0x91c16d8257284a05ac0de934f00e60174bf98cef028e48a414a845508520bd214bc01b048a50d20bcc38302ea002416893b7037a051c9a78be30dee504c0bc8b0d04fb0a5434e414782ea002416893b7037a03e45f380f5269e1cac05681fb028e06f418a8d4282f332b44c580a6829305e400481bd00ba05240ba834082f305d40bc9767068105e602c93b700122364168969b0e3a160c8da8a1513160a5a0bad69b05d60024177982b05a206f40ba943317be06146c3816b276e4b8c13e87c722fe074c38a938706f606ccad1417585d600249db82ef3056001c16884a9058605ac0bc8645061a1c5c9b59229252205d40008b9e861b40447d38d7519e20004735427d84fa46a2161c1bd284a0b0c6a442af966e0c3451f426783fe10aa0e8c5832d55065e19b981e82df4eb40b7415dadbe2ac48774095812a12b44078a628207002c04bc15d020600241d2912f0b5a025cc28415d8afa00f4081815d001203ac1f081972f4a49043fa875129fa40547aa90c71fee099c0e8845b24ba3ef2133c57d007a040c00480eb032e3d548639397202a2dcc7e741d1832e15f401e84eb27023f3c1578d24832f153c18e41038afa00f400480eb07c253f42be803d03a2065cbd2800901d60f842bb90151eaa403482b81030d26044498989870c1a116c41041d18012065c07583e10afa4fa20cbc00901d60f842be803d00360e0c0ae83450ff61fe44408879032e44546a59112832f15f401e801b0706002407583e102ba0d143fa91ff205e153c76781971f5646e40d48d0908560034124964f039658ac85041978afa00f400d8383001203ac1f0815d068a1fec44081970c7a1a1c65e81d0832f15f401e801b0c1a065c0e8c54f00123b3c817894903a2072e00481ca83a300242a78ecf169e40bc212939501d615f41328245054e08fc0e8870323f90746c5f8b53220e0ca46968bbf317220820cbc6310c26183413385a105a25fd47d083a5070600240758415032e4e94025902f03a208cc13185c529320f3441441978c1a002407583e1067e4fb48059095024e2082081c6930706006cbd281030c62002407583e1067e53f41c1801b001203ac00890948207151400493130c7a0e0c44a801b0ffa49041f080eb2962404207bc0091d3e03ac8d74067867e000400d857d01ee040c80781970f3622043188cf700ce18ea081c401021206f416140f78c6215f419f800101ee1adcaf486f681ef040c34380090b5a03da081c6870012006c08185ad0359040e3438327065a040c2be97408207065c3ce87fd0012040c6ec83e101d65d02196c0090b5a46da193c5772e810c7e00d884e81ef3e9c07b8f8286230dc471a430f887230dc2bc8454861b06dc08242cb9cba0b2a05fc65f00120c3421580bf02120c94a43430d84ca0c3405f824102120bcc20a864f0c864f443b0850304c50c3605f8109006e489c22583b304575ad455140bf8ca2139c06680bf02be099417981bd298e07f412c822a82bf00243b8842a814b0f948e5409382be0292042c085012501d604280748613057cbdd40b3810a02ca0bec08502f9082e0af820a831b02140c6403182be00c2077c15f01dd0606042818082c7057c0b1430582be2bda181c08515c10bf6042862a85f7021426e42f982be200217ac085083509460af825085bf057c54142db810a271a0a5c08502950b3e0af96f6859b057c19d42cb82be34ea162c15f08650b0e0428d508583057c6c042bf82be18e215ec0850a110aee0af8eda839702140e542b9810a299215bc15f08c10ac60428a568543057c7ef429f810a3e1214dc08514c10a5e0428790852b021464f429382be0dca145c0852e890a260429524850f021414d428582be584a13fc08513e109ee0af936c84f302147e3427382be3dda138c15f0e0109be0af90c884db057c819426b82be195a133c15f13c909860af89e684bf057c32a425b82be26f2126c0851199092e0af89a684870214a7f423d810a553211cc15f12dd08de0af89688457057c40d422982be254a10ec085119d082604288ca840f02145104205810a28ca101c085144507ee0428a2c83f3021450841f5810a281a0f8c08513d507b60428a0c83d7021452141e9810a286a0f3c085143d07960428a1c83c7021453441df810a29c20ecc0851489075e0428a5e839f021450741b1810a29ba0d7c08514a106860428a36830f0214513417b810a28ba0bbc0851425054e04289fc826f0214512412d810a27b2095c085146904a604289f282470214500411f810a27ba08cc0851405041604289fe81e3021453940e1810a292a063c085149d03160428a52817702144fd40b7810a27e2058c0851409029e0428a5481430214515407d810a2932037c54f0b4d0186005806e8047008c2268aed221d008e225844d006e0cfc000811900fa076408283f5236a468c7d4800f2d85006e02587af010a3c340478fc71c3e018402f801b294a4b640f8823f0a36008c5e980a7276e02c405098e7016d028696c80a08163029c9db804b011e017c0118bd3003607c428d823f25b2529403080851c3e3f1c78682e5016d029e025808f00be008c5e9801b03e2146c28c8517047e4b6412294a5272a01840428e1f1f8e3c343d780a701620b943b880b788aa1164a16849108de05dc38696668163024c0e591051086) (q (ReplayFast.packedGroup 6 0x169a0edc009155d06c60048cea835f002463141ad801233a20cfc0090361067600481ae82f700240bd41238012048a0cdc00915ad06060048caa824b002461640f180123292073c00917a1034600480f0817f002461a40b980122bea04dc00919fd02660048d008113002464d406b80122c52031c00919cd01460048c148007002400180d100a20124031819b0766002403180030092014406880cd0336197c1154063a8b6000c066805100920564971845500c60bac17082ab0582539a031c4550dea1304254973502b20b449e880b90e7e0c941b38a868007018c0ac800309b6135c120808900d6023632f82aa80d7002400184db09ae067c04c809b048a516c12082d10486063c26080630106039c32d8649089a1ba4375800b017e01ac21582f3047202342dc406b84ca0c94935917107662c8413d806a81cf090400184db09ae090c0c7823d033e1304254806328b65cd422f80b904ca1cfc1b387210c520cfcc2c800107d502e6083922915590226004819f0132090c0c7823d011257041488e3f2e6a21340e940898012197c17582e12e6a074c78f829880d71d2c1f54003801201ac37a800b0c92196cbf58e5d00c609040418245011210ac17981410172568412c826703fa08a414282bf013e093416183c521660f849fc82970222000c2ee8d09007902e600493d103a50226035945b0dea1924bf5942f1cba018c1208083232a0c949359487011202e4013826081730914222837b067e076c00095c880d70564031c24100d6018c47284d7069e3974a1780b90012021c195818f205e074cb9793d72c6d02e6004806309ae50bc369800b0cb601ac1a788e50186090404180870a5e0c240a8818f08a25cbc09288f5017210ac12c967481731cfc107818105760dc4165406380c61dc4084832a80c70024075806b0482020c122842b00c6136c16d8243047a042416e8463031e315c07384490472570405c88be81cf06b437b40b981720a12031c0090856397403180e71b9e074c0cf819d2865018e37a865b2fd6020c031818f02ca08f4161810905ba570415b806d1fb501ae00482410106085c047917f0f8e16b402f806b0486136c72e87711b9e05aa035c0090da6135c32d8e5d05961cfc0e940039cb608ec4648e05000601aa114c2290b8a43ba199c0091862173461640d981ba0364b2743319cca1b84196ce671cda12d20bbc177065a2e344598b66865b1cbc91493bf01be2d82194c89d15450c9e0d1851514fd05de0f6922902ed036e06d8100861b5edc15542f5818609ba16dc3ff09650b1607c8ad48587027c0cf40a5ad2a12cc05242c18a624bc4117842a85430024b22842a852f3cfcb3d8262852b62b400694b684fb09e49db828a84d300f4086ce8502723a14889857d222214dc000810d222a3e0c7ed96c30fb5043688885371fb60004886868f021a443c36f94bc821b0004223910b021a3e0a118c009046106d633c8745036a1ae2118d88b0b59089e96295a722b635c2107c2e504ca5a72101c70326e103de07b93b7027503de00480f7041e322a07bc22701ee080c644867d190e06e45af8585028a0b440ac422781ee080c10792d3312a04ea107c0f7040661fc083415583e6219a07bc67d18e203dc03c8b5e81ef03dc0048231176e32246438c710cfa09a40418c8d0e5206e45af85871b6a051c640944d041e03cc75092db044d03de0048c89190e31c433e82690106323439481b90b7e2d7c03c858701ee055426f820f1216320c2398e9c84d3321c33e8c7119162d7c03c89e904d2037490d42698cfa321c63884792afa215c8f581b9020203745db872f1b1632046449831073908c6124816a841f05ac1018c71003603aca268b5f0af20004a7e81c28407083c10182c10275083e6448c870cfa04ec0a7808b010e01cc15f80d713a212a40b2420396be022c04380eb191201cc33e8c87037240bc0b5800104620cfc1d4835b18663204b1f82c5027505169cd96ad0dfe1b3a083caa1028a13c40834145a76e2fda083c10717da059426d8145020e2fb40de827717ee080c5fe8729027b12a416780cd077604f415f80730f7d05160838d5517d9041e5fb8203028a041c03c8b2c828b051c1c181bd1bba22f2083c107028e2fdc0a28295040613ec42b91eb01fa02b45334107820e083c101810701be2fc406e8bab0bf2035c5f78383052a2fdc5fc842506b60e7437b808301ea2ff425885cd2712161c329410797de2fdc101800917f227440cb84b108f2041a107c20301ba09a45d541458e5e1ca4083c6f701062ff2072c6ff11cd020e3288f0505de253408386510dea083c39c88ef1b6e1b24363845f2fe60394bf282a107720ba40758967007a2a8c0418905114a145c0a282472d0a37b4a7e419b806e03ac0ac417983de19720bac5f1049905ce2a78354809b06dc026416b801210aa01cd3b70071052e0cd85a8828b052c1bc405d9a92017401b857d121e0514075405d801200dc0de805c828f06f41c18009028e05cc02ec5ad00ba312c08192f7312a04f49604147801206f40b5814700ba05f46a44147870600240ba93b705a21bdc0bc8147282609f45fc417982d635241e3817c82d70e0c0048175276e0a5c1688149030a091c25489730b0e05ac0bc97672c520c320b5c383052e0024a1a842b276e05d416881850952) (ReplayFast.packedGroup 6 0x43a00ec23f00421a1c0398229050e05ac01887cb00a258fc00e40518e5a1ad434a8d8a803b1a1c00e4031847e00546cc902f02d6021c00581391bc20ea4b1b94648057529400a40299a260052010c0151a2600540258021047e36643d2902f048a363c19581c7311609bc01593ff0052374a015c065002a3664434804b205e0914010823f010e071c13780ab076a622c6c7802b0f4a154c02885230c4200c417d4065802a012ca5184a90c9a014600a8d9910d2012c8178245004208fc0e3826f0156622c02c89412516363c13284b700161e942a9813900a20c440358119162223f457e4051806643ba010c0150096528c12285531b32363c4348021058e4c3c9948283098e4f5c79582f928ea01bca17403387a6557a010c1392c6e00546cc804b205e528c2a9816b03961934281401d80662d2200ac23f048a04e402583830042021c6aa86d3002a014400e800700ce1b4c09c8007009627dc1f08245299a06a4032807b0d1e3df47b78fd71f6101ee7d98f711e063dfa032c007013e076c0328c8521da10bc77c40658d1e161494e90e8803b012c09c8021010e005402882a728064dbc00e405785fa2cfa028c2452ea611543dd939727f63614a7398b903de21a4817820b2115005609c80870096567416f8767281a0c1cba9870f0da20054bfa805103de24d499990ee80a3012c09c80872ea600549b797a0802b001c71f8015053d00861228d55010e08fc025802108b2015c0d280512b3a063c183820309bd0146010831d0a32091411f805700fe11540038d5507064aec003831d01d61764025807b00a20204047811111860b6c37b80a300ca1a3cbd78b30814717640b98c850d563be2028c007013e0774719988b17ca014459886f705ee270a04fc5d916e632148a1846d0dc226d4772408fa1be020498f90c1042242da040cf811c663af47b396b71ee901fe05198de80f714740d4864a80cf23cca664057863a146c28c808708aa001c0a8814f05a235540258bd311ea0b7c138942d19c6015c38a8de50cee072c0d480670dee019453c406782e62a92032c68f0b0a5ebc028405781d64b5402b9055035210eca65850080af4a1403982bc804303ac1228d55010e08fc0258021054e1d9c9d285170a3640bc02b93d7090a01940e394cd2e6a072a032d02f10d211541378ddd13c22d2c05540578e0a117c8fe94cc804309140259753061203ac35b8d55010e116422a8869205e1eec25480ab076a544c2228de10042063cba082fa801f09147aa807b0706403403383a3007a0194081901100ae1a547ed800f009230846a290b280cf019c08189a900f5019e806810320223d5402b86951fb601ec033810900fe0ea4226816480ff403408190111eaa015c34a8fdb021201ec007838300ca0e8c01e8d45059d01ee03d833f015a1f1c863804502063d54808807f0b0a02040e7804500e60b4483c8b5d05d62cba03dc067007a00042be949308964034808807b0d0e15e4c478e992b4501fe806805780f600f4bd2857700ce0124a2e84ef0fea1fec3fb875110721d4c03f8ff707521574976831f011e085c0a8805711e23c9c23f83692016116c2068621088a0324224989b077e100c121407f80ca01ec01e97a509de1fec41c87ff0f1615dca2e8ff3009211fc22d809f1f2e3ef403f8fdb1842349c859409f9a8a096a03dc067067e11340009013001e4034807807b2006112c80581d50b2221ac1f4811280f74034007833f0002019c2a8844d07fa027c88c83830746112c7fb8175201636c42ae859108ba1034c48886a80cf040c8089015038600f4806868f2026000429c806707463fdc119859080cf070c01e901300f640547aa806709521b7c37a814480f7040c80881c3007a01ec80641c382060cfc0e182e9202a040c808868f20190ba67aa90151b7a1fec4408c97202508ce4388881192d075e02e8158836b08cc4ca4145828a33349db8aea828b075c1748073008a05146ef8bc7036a0d020a2c2e9028a12a460588dd17890ba617484a90efe2baa174c1b5189e0514c458304836b05141748159028a639c8bf8145003606d4c7381c5998205aa0dac2e9036905160a28aeb037a2764605414599a6313c0a282d716f505166278cd303ae01140dc8b7b0b0a1ef40a28bc708ae0d0c0399947197617e4079842503ae01140dc814508ae050c627866b0f8e15e40e28aeb2d8e259a0e2c30f087218c422884a903890d0e0a192f715d50d066278265060b2dec4758c7e82c7020c147925302d6058c182943684a30944929433d82160cda037c4d70982197c7f38449089a136c0018247294a00f40d5813b007a00647c8897907e649ec64e91a2801300240374075801201d2022c00900890216004808481530024054418d8012063219dc009138103ae00480ea866f002446c42fd80120bf217dc00905f50cd60048b0c835300240d44325801219fa176c00905d90bce004884885b700241dc42bd80120af2165c00914f90ae600482b88593002416441d38012074a14fc009053d05c60048170858700244ad42c180121c5a15dc0090f690ade0048cc28513002414442998012548214bc00926d50a46004943a850b0024625427b801232f2133c0092fa9098600498be84770024c15423980126462115c0092e2508a60048b4c841f002499141fd8012)))) (q (q (ReplayFast.packedGroup 6 0x1bda004c05700da006c012800900522aa46c98aa680af006c004945b156601b400480250cd21cc400d83130642516c0e49659027617349b884ff0e0612ec55594cd0d7e13942f28a91286e0b7c9714029803600a40db85e3136629e2012c06700ae0092033c06700db00249db81da80cf015c014800928b606dc19080650dee0a448cd8d6b111e1fac19287a900f241e411293b7015a078418d816a80cb04cc0044057b11e0022028c5cd236900fe95b8008805304b400dd3b70013002400d8029015a04b401f852b0ee25b5c0598051020d00fe00d812d005202b4bf9803f0a5602ca01fc03f003604b400481bb0ee2041a01fc01b03ea002403292cd10a220f4014801b025a015c0f485e52fe608142ca80b50eda2de42e385cb026e56cc18b821d04121ccc2bd816b10be019c0c1803f040e5b540504051a452466c0fa4029803604b400d80292fe608143b880f500a2041a033c0650036015c0f485e52fe6081400481c1128a165409b405784ca041c00d97f3040a03d4028c30b040d00a601480032dad00a600d820500121dc408381bb037a00a403280512d36275496681370142214c2e6881506160fe410383b702d20c5441981868053019400d81e90bca1bdc0048771020e06ec4d981f48037006c0b5806500ce622c37b802906560b943b88a790f7a2a72014d88b0dee00a400d884d00ad019e00d80668053006c01480678ee22a42014c77101ba01942f2800903721ccc53c980f00522a8c3e0888d116a4a044868603042a084c54e86f705ce012a014c065001221643be881f25be12f4254806706ba02b4014401b84ca006a033c4a901c6240cb3b402980520a945514029876a0f0c014401b80ce020c00d806d2e16006cb4d8c1080db041c0338065003612a4004873313aa02f453c8ab301c601b416882d3153a4c3cc73816f03fe0ed41e483c304be2a9c35b857701d901b6032801b001206e430287ef0fda1df440f8889275e2a9c01492c528b224ec03b809480cf00240dc801b020e019437b806700da12a439986f50c62107c53c406d80ca002425487330dea18c420f81a32d362cc2033c06d00ce006a036c6f700ca041c00d800903721ccc53c85852336240420f888f2b16504c36f8c25028a606c60f4067ad362754608401b80ca002496f885d0fe20994083860505a2006c8cd8d8f14f1006e004806504ca041c96f885d0fe2006c033860505a201b403d9437033264da03dd2e900165fd2036c1070c5e2a7a033c00900ca4b7c42e87f10006099408386050106466cb6b8a788037099403d800900362f840839229010601b200dc07b0012019496f8b2910ba1fc4004801b0dee6364033401b953a03d43b8801b17a901ee004806525be21743f88265020e48a444c82d50dee020c59580f514f101be33582d70b0a340a033c265020d019603281070ee2076a032c0650dee0024033885d0fe2636419b40678dee1cdc0bd81b911aa13e423c84a9008a05940ed40658642020c05f833501ea076a02ac47903a101462548beb016500a609681db273e2a9a004c0290012041c028919b167101460418aad01ea2f9a014c7711559002602892d9048a04940fd8b3900ca0e0c0148001003208fc02a810702d61cd430282490fde1fb440f888900ce0fcc6c88c130fea10148ff83b52ca24e7c60d80f30bea0cec00486f70b0a4272033c125167200a4803982f0dee0cec60d4051824a07ec59c80670052015408381b700a2223c751821b202501460148b3900aa05ac000806f06660fcc028406f83f604940338001035600a402a810700ca0e0c03780770e6a4fb41a487f523fe01ec6b1801901b247ea03dc02900ce02b4660874b00ba2ab2037d0791cbe0fcc9f640678052019c02a8b3880cf00a40398065024a07ec0838735287a053c045808701ae0afc55640658052301459c806500ab04940fd826505e20b9402a8bae80cb051c556405597ba1ef437b402980520562028c003003100a602880290dee44340df814324762ab2028d10d02b201cc00a802904d230141c880510812448c7f0833329f901460818158809700a4742401b8616041a00ac015003501062c4833c806713245f54031a76e2b62015c0292c5e005435b8054805301cc13480210706513a010c0151fb5007612380158706005400e80731b3209a47c1800b2b56582a00ec0150aa6366409c80210d0e00a4015902f003a0b2491880871b1e21a442682c72652382c14193d704da3cac0ff828d039221b4382827300660c242768449285e1104be9868704a20b644178fd3238a16140cd401d802a36640108d8f003a1e940188ab905ae2a22018c01d002a36640e38869205e09144a0802904ca0cac3d2800b004204e40f08031083a0e0c020804b081611240288019233a04747d1404b8d0e0a6c0f381f903420ae410f40419f221a54c824031802a3664434804b205e091411f801d038e09bc05583b525161c1c0ab8135012225044f0802904ca12dc19587a51b1e002c01086870c6204e40398383037200c41d4835b00ca1f6400c803d05fe12a4224832f03560104165834b10a2215c3fa881723d6104c06d81010e9e0374be18979179101960dc841d07c2102c254805109ee362c42a817f1062227c2328697171616140d640518d2a00f486d95a91f4d00c609c804b0526) (q (ReplayFast.packedGroup 6 0x46454d81b9301d003602c800d02d6013c085805102322a6cc6a8b1080a300340af404f8132039c06880dd00f206e408091eb10ae0bb427a873f09521bcc365809b0956018cbb3806a801b003404c826500365d746bd806a801b0e0c028824900b20274027800d05a209940338d7b162207cc085805907060274b56885510ae1ea48f58889003a5f4408c8079004e08849648e74809f0e0c0288059009e094c04e823f2f950146132801b060606dc0ef404f84ca094c12b82550216016400d80430e6a0c8cbae88e7111e31bc3f587ef03be177c185880b0f521df403c839f044a009c1f993b4801b042c02c804f04ca0032027c73506465d7447d87eb03be33b43d48079183a3a1a01fc33710820162019c2d1051d006e006801b0011009e03c80fc80371964c3f809717890036013801b001a00cc65380c50e662b640de81651aaa09dc09e4033801a0b1401981b3007e013c07b80510982000c8f04051804e00cc2c2803f009e014407b805d0006126c037816b1fce0184743405d804e00cc2c2803f009e03dc00684a909b60abc9668857111217fc001805c80c30184107406fa41205aa02ec00107e60062028c0f700660004001929123c26414260826107ad013e01f84d7011e006a01fc033004e006c027803f07c200542c28383020654c4000403f807e013c039800d0456009c019858501ee03ac02880f9185601742e683e5014e328c1da81b913a256940c886fd17f501760758027006616148da405181d603dc01380330b0a0034b92805109be32a42e691d0807f006c027808700e6009c019800d007e275456a8051801a0abc07b802700661614b7492cd10ae22242ff85cd15b500fe1a783cf00a201742959309007d01762c281290d6a2b3a028c0c701f232441579946809f003416280270066161400d800d009e03dc0288d4915b65ba40a640519a9204a2027c22b0b0a08dc157812902b24b8c168958b15a2013c0b084f92c2e5004567981b1525009e01380731a92066a013c01b001a03c40ce8181004e022423a957d10ae47ac0cd83391aa9009e0a180272476066a013c01b033605ac0a1989515f201740de80150116021c12580ef057e3a2c013843d01e6097412a83d929ba3c24049401b8012014456c8051159600340288ad5003600cc03c809d1c0211e41ad957d10aa202cb60833f1c21014600d80f903720b040068d8f05a2051c0228c7d2b1631d4bf68af92d36051463b814d01ed00c6c01805680370b0404e81d9018a002400d81471b1d007600a917f0389006e0ce800d018e076423c8033055e5ab442a885110ae227c41e888900de48cc09581e512d609fc00e8fe90c621bd426084a9003601f200ec6ff2db1006e17082830066046c0f593d3076a118c07d92d1112607fc87781790aaa15fc5eb400d8266516c0068033003a01e405380770b0e0724039801b013a0314c4780f70b9a521c8e5847701c1007603b801b28b60514099809d0582014400e400d826600c400d93b715960204006801b058202740488039311e0cfcc8280f68123006c160809d0066623c07b833f012209f49db821704f200540b585f901e602549e089510086126c9f28bd2812b0cfc48f83f3123a0292048d59f1c21020600d809d05823aac9db81c9290e2b2c23b8ad0808757940b5400d8266006c13c809d058200342bf85b300be05ac0da84ff099612ec07b83dd1ae9003600d82c1001a00ca01cc0390f8e0202006c09d002a3fc47c6804322ae072410b809102d6092400480af13b21e543ce91ff0f1204bc00681172c9e42fca3e902c812300548bf8f1522ae3fc40b58253049201fe964908280ef4edc0cd401b80360076c4780f680374edcc34945b003661a41f0807702d6259c90481411fce0074518407787c204cc03b815b30b101de11e8d93034e0a2c1d982b704f6152c99d401b83362b6c567801b15a500ce019807f16cd00ce01981a301ee12a4a148a7e80db24d4004403394fe0cdc0f692df10ae2224428881700662d840ca83b500da2db4393833703da4b7c0198b61032a037c048885723d606e403b838301fd01b60f683372ece5afc5af8f2d16c900ce048835b14fe0cdc0f692df10a220f4036816b288e481c5a883b527a600cc5b2409194fe06f498d833703da4b7c428881700ee588c5b0806d07a20f1c0b580f30bf2355403b80cd03a614bc9a082be80db01b45af8a7f037a4c6c19b81ed25be215c444807716da3a4c58f80f31aaa03342978277057d01b653f81bd066e07b496f8855106201dc069867102d601b49028b2c80db01dc0368687303651346bc835b1685023e00193a880ef0cdc0368b5d00ee2db4a2d8b6703da06e453f8d7b0d390206265948e80ef01dc03fd3b714fd01de5b3833700da1a1c1608b5d08f207b40dc86db05da215c44498190dc217fa00dc01b0e4d01b602c807700fe2d740368073010261fc53c4081828e056203fc05902c601ee177800880ef01640998b6680db07b402c808316da0cdc0369851085224bc21c8b6480db2d740f68059066e1ccc5b1847315de4e640cb885516c203744188b1f289a0d6c9e098e71685019e4dd801502290106343804080cb196400440578546002201fc0cf018242ca017c2a9001100a61558008804b0ab4004401b805e2232004c009007e041a004c00900ca) (ReplayFast.packedGroup 6 0x4416882eb00360bbc02c8731005e00ac00c810305c200c42bc944d006607846aa832726e213fc01187030e0e00ec98282590a2e2f4c22382cd0e3200d4208403b85a20c9ca2d8b3324a500d63478eec80671dbc0fc4031870600b401a402f80560d3c017402b80220bac01682ef020605240168030802301cc008804b020600ac016801d02c6006432f801b00b20b546bd806124a500c60028a80805f0f84016803a802300b40088103005d00460188d8f00220b72018c02d0206208c3ce87fd0022078415687d9007a011c0f08449110a5d9427799048023040c0168011005f01cc19f810d2c32001401c8771150100460f0801100ad00b60818033005e44340398269008e06cc0168daf0f3a1ff4a7e84ef2e4500be017803100122f1401c4031805e05ac01981b3005a01cc1c1804b0432040ca27824903c200c40744033805a0784123800905de0014017816b005a07840d98b9d04a600fc155800b1fe6513ca368f531d9a00cc3ce94b71be6149a01fc02f02d608bc00482e103660a74977402f805e0022018c25322ae01fc78a402f85d60072016c03f001600b4039802f009601240f08087029e00c416e8771057e05ac12c800119e2525a018c02f070600c201fc03f005e00b4039804b18420c2400482ab024e3ffa01fc02f005a01cc0258c21061204440a780870092078416e80eb0ee20afc116816b04b252dca4b4033a8fe455a017c02f00a22424017cd9500be45fc01681e102d6074c38a87070bee17e4017809d000a0c7c8bf80ad19f2011404e801b00e62b1483c82b12f6900be0818001067e020c18f817d05de0ca2016c2d1005e00b46ca917f00be0024019816b03a606d42fb803904d6272201cc16b000a093a019c04f005b0b440f0802d0072006c019919b05ba015c0618309050244ca01cc0390ee20b7201cc1c705a2012417a402d805e0b44016402f85a200bc1c180eb006300041f093ec805f0784075801300160044017401fa86e494a00ec84d0039005e00b801f046a063a016d6190011009e7ad8f63041a395a00cc16b00a200640b58159003b00540e3928b13c2242418491d7006100660b5814111a5004e1598019074201440b5944d067e000403d805904f615340fe80cb006e0b442be85770012004c123822f04aa052c1ba81d71462006c19b82af151223ecac58b8a8033002c00e801900490076004809d0d4e1abc11880190a9a004c04182e3050a02a4155824702d608bc09094e714d607dc1ac401980a627dc159400d892a5eda002c00d0032264c00e80050ded00760068383003200e400a8005276e516c49e816b004e006a00cc019003605ac002800d276e516c1c1802d2e9a1bdc117816d000e091c01f801d009240946e7403f80320034a2d93b7000a05ac00d974d045e0e0c034809d00b500b600c801b02d6001400681c9276e0e0c98a815915e604fc6ca945b004f0c64ba64005800a006695b800c800b010400693b728b605ac00d8019004e00140f88a8f036e29e4929896b226600fc02a400587060274006801900360b640b580270e620c4c02093b728b600b4185800900ba09fc117896b2c8a047c0a9866b0d7e018c0c5818900ce1a64002889b0bc61f3c05b815528d5019e35f866b0c6218d43718633055609d415a87d50fa61f443f287ab09c24dec24582250bc222c43c78f7080c719ac00d82d90e620c4c5e7976103e61f9c433847d0bc602da02ec2d90e6206dc20f803f8dc2223a016c01b05b21cc40b5804103924edca2d80b1036e60b479e8bcf083e41e44c18aff08ee07cc31880ad01ae3a1c0428b07063611ec1868940804f006c3988041276e516c19b818d05b20c8c5e787ef03e61df401388ed0172006c4338266804f4edc0914019801a4edc00c833700f2048a00cc00d1c860b4400c82d1311e01cc9db945b1326009c05880bb027619a4443402788ee02ea00cc073003607249db80791e7a11dca438a84801b003402e801b007e0b64a09800d00ba0064157816b007e00b400d82d91ad61fac3d4804100c6009c0cf88fb1236078c43381f304460e4c0004027845e006c15782d91ad61fbc3be87eb0f52010403c80272bb60892031c1050c62006c15782d91ad61fbc3be87eb0fa21ea4115804100f2009c4c18225179e064c0f98aad11422b0c3cd86db08be22049688ab90ba20ad2016c01b05b235ac3f7877d04560104ba480d500e211e433286ff00c626cc00d8383033e0aec03c88ed0d4200b45e781b103e6219c7e04063936606ba01fc05d00360064157800d00820cdc01f805500c61bfc3458c3b1511018e02082af151211e47f4406192d629ea02ac0e501a900fe004803f066e01740b58019001a018492996451ac2018c37080551511018e00d8ba320d2504a030c6310706003404e82e12e8100fe318838300ba006c00c82af001a0274b17863107060cdc020809d1ad61a7401f95a300061b4c22f86f517064b9c223990480bb0e0c484805185d60022027c2d1121100c6018802480331dc40068041009d00360068051003235ec02783970722051c134404f9af60e0c04e814722210066006805900320e44000401980a20e0c02780090036016404e805d0006197c8db8001236a3e9c217801880bb51d4b22896b1ba62c4455a922880a30994027c16b0ee201ac02c8b110e66))) (q (ReplayFast.packedGroup 5 0x35541178255177e023492940039a92003400482ef000a2a040138241001a0024177805925c64f44170801100060b4400b824102d60d3c1d7876104c61c3c00f401784820ecc0d3802f002e00aa017c0ad049a494c14482a11ac205da013c00902d6003400382d1048e08bc013925311ca00ae00d8a89115a192a013d45b24a500460b593d11326072413b80110761003600482eb0012009c1778005000e0b4400d816b03663fcc0158a47048209545e9802f006600c432f800105561bd443097b7001a13141848ed9052d00ce3388185276e60940b840318012001c01382ef000a06cc7f9816b005600bc1178298805f00047f8960b1eb500b697782aa805700240038247001f0004007402780120bac0138009005605ac117865905a2352432f863100360a64ba6823904fe06dc02a402b80120bac0048027053a06cc32f8001000e5a9c6a492e306020ecc378402780a200240d9816b000e155c01982aa80231d84a324001805600241778011000a513c000401180120bac0b5802d00224b8c7958d4905a2009c325925328b60c9a013c02b004e002401b802d0555009e013802f00220eca017c34f004f00b40f0805700120bbc013800907c200149f6824100020b4419b82ef05c20bac002801b02d6073c30287ef0efa58fc018402780560f840f08247006a002401382ef27da01d404e8edd05d6008a013c01303c2091c0048075006a0044017826500462694732854326ce1e743b9801307c20a54013403580f60012018c0450036073c5b8804d044d00b60048035005a06cc015802d002235241778005002600c495783b1150100c6018802b053a00449e892e31a9209040e9870f2e6a0c1c9294031806200d6175802a806300b4009801103c205ac015829d038a091c1168e4104aa08bc921879b11020b846a4803128b60724696860d24a60cb4198863e806305ac0f0802b048e08bc1708011053a35241778e41005a004c11692430f3a1e2412b81c505a200c437a84a9002600440f088e50e960c9c7354031853a00b400982f302620444afc802724a500b60048035001600c400881e1005a0bac17092e327a24bbcb22822f286e091c386870f03a64abc2ed846f126900b601a800b005900d601a8008804f00440f08026806b00c401581e1053a155c008803385c24f4497182652ea611543dd94e70a0659140ae8043088a15cc10095d6806300c40044027804e086c7294031805600be175816a805b0784156402b82b200460088008804705245404011802200b4177802b00320bac00d80590e620b44039802f006215e4a2680330346008c0568109276e05da011c073005a) (q (ReplayFast.packedGroup 3 0xc0ac4001800600940328003000a24240028003004a002c01c80011b1e0b0a001c00300220016003800502b1001e0818006800b0144003810327a24b8c00380370052003400980090542003c002806d0e1a2adc9c34007800e000c00e8158800f005c0034009805a002200bcbc50011004611d8008801f50dc00c400d85c20022000c0011fc1001e00380150019001e00380090006363c62b8009001e0734899400f80362c04929400d80060562003c001000600840ac400582d608bc183870f0085000e004800d05d60bbc002802300120bac001800f001200341758003029e05440b5800702ce022c04390b3048e) (ReplayFast.packedGroup 0 0x1002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38273 : (runProg 6 (evenMask 217) (s38273,get4 s38273 0) p38273).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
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
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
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
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2513 := (m.upC 48 0 [49, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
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
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5946 := (m.poolC false [53] [30, 46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6629 := (m.poolC false [39, 40] [30] 0 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6641 := (m.poolC false [39, 51] [30] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [18, 24, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [18, 36, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h14 h26 h30 h40 h74 h76 h84 h86 h88 h94 h104 h106 h108 h118
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s38273 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3642,Z7264,(R u1 Z3 1)⟩,⟨Z962,(R Z4765 u14 14),Z962,Z962⟩,⟨Z1968,(R Z5545 u26 26),Z1968,Z1968⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z6624 u118 118),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R Z165 u12 12),Z3823,(R Z7448 u108 108),(R Z165 u12 12)⟩,⟨Z1264,(R (R Z5063 u14 14) u84 84),Z1264,Z1264⟩,⟨Z2295,Z5717,Z2295,Z2295⟩,⟨(R u127 Z3062 127),Z6815,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4158 u14 14),(R Z7655 u108 108),(R (R Z378 u24 24) u40 40)⟩,⟨(R Z1494 u94 94),(R Z5178 u14 14),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R Z2503 u108 108),Z5869,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3247 63),(R (R Z6975 u40 40) u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z720 u74 74) u94 94),Z4508,(R (R (R Z7798 u40 40) u104 104) u108 108),(R (R Z720 u74 74) u94 94)⟩,⟨Z1817,(R Z5280 u84 84),Z1817,Z1817⟩,⟨Z2662,(R Z6226 u118 118),Z2662,Z2662⟩,⟨Z3412,(R (R Z7105 u74 74) u118 118),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3688,(R (R Z7285 u108 108) u118 118),(R u65 Z25 65)⟩,⟨(R Z993 u24 24),(R Z4814 u26 26),(R Z993 u24 24),(R Z993 u24 24)⟩,⟨(R Z2025 u104 104),(R Z5573 u26 26),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2946 113),(R (R (R Z6646 u40 40) u104 104) u118 118),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3861,(R (R Z7473 u40 40) u104 104),(R u65 Z232 65)⟩,⟨Z1329,(R (R Z5104 u14 14) u26 26),Z1329,Z1329⟩,⟨Z2343,Z5743,Z2343,Z2343⟩,⟨Z3097,(R (R Z6866 u40 40) u104 104),Z3097,Z3097⟩⟩,⟨⟨(R u65 Z447 65),(R Z4218 u84 84),(R Z7683 u118 118),(R u65 Z447 65)⟩,⟨Z1606,(R Z5212 u84 84),Z1606,Z1606⟩,⟨(R u113 Z2530 113),(R Z6022 u118 118),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),Z7008,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z746 79),Z4552,(R (R Z7820 u40 40) u104 104),(R u79 Z746 79)⟩,⟨Z1847,(R Z5308 u84 84),Z1847,Z1847⟩,⟨Z2687,(R (R Z6322 u40 40) u104 104),Z2687,Z2687⟩,⟨Z3498,(R (R (R Z7152 u40 40) u74 74) u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3738,(R (R Z7355 u40 40) u104 104),(R u1 Z42 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),Z4837,(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u106 Z2116 106),Z5602,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6713 u74 74),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨Z282,Z3938,(R Z7595 u118 118),Z282⟩,⟨Z1376,(R Z5129 u14 14),Z1376,Z1376⟩,⟨(R u106 Z2380 106),Z5778,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3128 63),(R Z6893 u74 74),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z4356,(R (R Z7751 u40 40) u104 104),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1724,(R Z5235 u84 84),Z1724,Z1724⟩,⟨(R u49 Z2547 49),(R Z6102 u74 74),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),(R (R Z7029 u108 108) u118 118),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4642,Z7841,(R u79 Z787 79)⟩,⟨Z1896,Z5467,Z1896,Z1896⟩,⟨(R u113 Z2744 113),(R Z6442 u118 118),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3542,(R Z7183 u108 108),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3767,(R (R Z7380 u40 40) u104 104),(R u65 Z116 65)⟩,⟨Z1168,Z4870,Z1168,Z1168⟩,⟨Z2204,Z5641,Z2204,Z2204⟩,⟨(R u106 Z3011 106),(R Z6759 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z320 15),Z4034,(R Z7618 u108 108),(R u15 Z320 15)⟩,⟨(R u76 Z1423 76),(R Z5151 u14 14),(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5809,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u30 Z3195 30),Z6929,(R u30 Z3195 30),(R u30 Z3195 30)⟩⟩,⟨⟨(R u15 Z633 15),Z4422,(R Z7774 u118 118),(R u15 Z633 15)⟩,⟨Z1774,(R Z5260 u84 84),Z1774,Z1774⟩,⟨(R u49 Z2610 49),(R Z6168 u74 74),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3341,(R Z7064 u74 74),Z3341,Z3341⟩⟩,⟨⟨Z864,Z4718,Z864,Z864⟩,⟨Z1924,(R Z5520 u26 26),Z1924,Z1924⟩,⟨(R u63 Z2811 63),(R Z6564 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3602,Z7235,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3651,(R Z7270 u118 118),(R u1 Z8 1)⟩,⟨(R Z967 u84 84),(R Z4771 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1975 u118 118),(R Z5549 u26 26),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u88 Z2903 88),(R (R Z6631 u40 40) u104 104),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u76 Z178 76),Z3829,(R (R Z7454 u40 40) u104 104),(R u76 Z178 76)⟩,⟨Z1273,(R (R Z5069 u14 14) u84 84),Z1273,Z1273⟩,⟨Z2318,Z5722,Z2318,Z2318⟩,⟨Z3074,(R (R Z6841 u40 40) u104 104),Z3074,Z3074⟩⟩,⟨⟨(R u88 Z391 88),(R Z4174 u14 14),(R Z7665 u118 118),(R u88 Z391 88)⟩,⟨Z1499,(R Z5183 u14 14),Z1499,Z1499⟩,⟨(R u49 Z2510 49),(R Z5946 u118 118),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R Z6980 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z726 15),Z4522,(R (R Z7802 u40 40) u104 104),(R u15 Z726 15)⟩,⟨Z1822,(R Z5284 u84 84),Z1822,Z1822⟩,⟨Z2667,Z6232,Z2667,Z2667⟩,⟨Z3418,(R (R (R Z7130 u40 40) u74 74) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3703,Z7291,(R u65 Z29 65)⟩,⟨(R Z1045 u22 22),(R Z4820 u26 26),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2083,(R Z5579 u26 26),Z2083,Z2083⟩,⟨(R u113 Z2955 113),(R (R Z6651 u40 40) u104 104),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3866,(R Z7482 u108 108),(R u65 Z239 65)⟩,⟨(R Z1338 u74 74),(R (R Z5109 u14 14) u26 26),(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2348,Z5749,Z2348,Z2348⟩,⟨Z3108,(R Z6874 u108 108),Z3108,Z3108⟩⟩,⟨⟨(R Z455 u74 74),(R Z4238 u84 84),(R (R Z7734 u40 40) u104 104),(R Z455 u74 74)⟩,⟨(R u88 Z1652 88),(R (R Z5222 u26 26) u84 84),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u113 Z2534 113),Z6042,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3267 63),Z7013,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4568,(R (R (R Z7824 u40 40) u104 104) u108 108),(R u79 Z750 79)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z5312 u84 84),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,⟨(R Z2696 u84 84),Z6346,(R Z2696 u84 84),(R Z2696 u84 84)⟩,⟨Z3510,(R (R (R (R Z7156 u40 40) u74 74) u104 104) u118 118),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3745,(R Z7360 u118 118),(R u65 Z62 65)⟩,⟨Z1129,Z4851,Z1129,Z1129⟩,⟨(R u106 Z2168 106),Z5607,(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u106 Z2997 106),(R (R Z6724 u40 40) u104 104),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z288,(R Z3984 u84 84),Z7604,Z288⟩,⟨Z1389,(R Z5137 u14 14),Z1389,Z1389⟩,⟨Z2384,Z5783,Z2384,Z2384⟩,⟨(R u127 Z3152 127),Z6901,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4378 u26 26),(R Z7757 u118 118),(R u79 Z555 79)⟩,⟨Z1735,(R Z5239 u84 84),Z1735,Z1735⟩,⟨(R u49 Z2551 49),(R Z6118 u74 74),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u127 Z3299 127),Z7033,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 (R u76 Z791 76) 79),Z4684,(R Z7845 u108 108),(R u79 (R u76 Z791 76) 79)⟩,⟨Z1905,Z5473,Z1905,Z1905⟩,⟨Z2761,Z6460,Z2761,Z2761⟩,⟨Z3559,(R (R Z7195 u40 40) u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3774,(R Z7389 u108 108),(R u65 Z127 65)⟩,⟨(R u88 (R u86 Z1212 86) 88),Z4879,(R u88 (R u86 Z1212 86) 88),(R u88 (R u86 Z1212 86) 88)⟩,⟨(R Z2236 u108 108),Z5652,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3024 63),(R (R Z6772 u40 40) u104 104),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4046,(R (R Z7625 u108 108) u118 118),(R u79 Z335 79)⟩,⟨(R u76 Z1430 76),(R Z5155 u14 14),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z5825,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3209,Z6943,Z3209,Z3209⟩⟩,⟨⟨(R u79 Z647 79),Z4454,(R (R Z7778 u40 40) u104 104),(R u79 Z647 79)⟩,⟨Z1788,(R Z5265 u84 84),Z1788,Z1788⟩,⟨(R u113 Z2624 113),Z6184,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3357,(R Z7072 u74 74),Z3357,Z3357⟩⟩,⟨⟨(R Z888 u26 26),Z4732,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1932,(R Z5529 u26 26),Z1932,Z1932⟩,⟨(R u127 Z2834 127),(R (R Z6574 u40 40) u104 104),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3615,Z7249,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3665,(R (R Z7275 u40 40) u104 104),(R u1 Z15 1)⟩,⟨Z978,(R Z4775 u84 84),Z978,Z978⟩,⟨Z1990,(R Z5554 u26 26),Z1990,Z1990⟩,⟨(R u49 Z2917 49),(R (R (R Z6636 u40 40) u104 104) u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨Z194,Z3842,Z7460,Z194⟩,⟨Z1282,(R (R Z5088 u14 14) u26 26),Z1282,Z1282⟩,⟨Z2328,Z5728,Z2328,Z2328⟩,⟨Z3086,(R (R Z6849 u40 40) u104 104),Z3086,Z3086⟩⟩,⟨⟨Z406,(R Z4186 u14 14),(R (R Z7670 u40 40) u104 104),Z406⟩,⟨(R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30),(R Z5188 u14 14),(R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30),(R u30 (R (R (R Z1526 u14 14) u22 22) u26 26) 30)⟩,⟨(R u49 Z2515 49),Z5992,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3255 127),(R Z6996 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4536,(R Z7809 u108 108),(R u15 Z732 15)⟩,⟨Z1832,(R Z5291 u84 84),Z1832,Z1832⟩,⟨Z2671,(R (R Z6268 u40 40) u104 104),Z2671,Z2671⟩,⟨Z3465,(R Z7136 u74 74),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3719,(R (R Z7300 u40 40) u104 104),(R u65 Z34 65)⟩,⟨(R u86 Z1052 86),(R Z4824 u26 26),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R Z2104 u42 42),(R Z5583 u26 26),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨Z2965,Z6670,Z2965,Z2965⟩⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z3875,(R Z7488 u118 118),(R (R Z268 u14 14) u22 22)⟩,⟨Z1343,(R (R Z5113 u14 14) u26 26),Z1343,Z1343⟩,⟨Z2362,Z5755,Z2362,Z2362⟩,⟨(R Z3118 u108 108),Z6878,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R (R (R Z484 u14 14) u26 26) u42 42),(R Z4246 u84 84),(R (R Z7741 u40 40) u104 104),(R (R (R Z484 u14 14) u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5226 u26 26) u84 84),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2539 113),Z6070,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3271 63),(R (R (R Z7017 u40 40) u104 104) u108 108),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z754 79),Z4584,(R (R (R Z7828 u40 40) u104 104) u118 118),(R u79 Z754 79)⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5429 u26 26),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨Z2700,Z6412,Z2700,Z2700⟩,⟨Z3517,(R (R (R Z7165 u74 74) u108 108) u118 118),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3758,Z7371,(R u65 Z68 65)⟩,⟨(R Z1154 u24 24),Z4856,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R (R u106 (R Z2184 u74 74) 106) u108 108),Z5617,(R (R u106 (R Z2184 u74 74) 106) u108 108),(R (R u106 (R Z2184 u74 74) 106) u108 108)⟩,⟨(R u106 Z3003 106),(R Z6731 u74 74),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u86 Z292 86),Z3998,(R Z7610 u118 118),(R u86 Z292 86)⟩,⟨Z1394,(R Z5142 u14 14),Z1394,Z1394⟩,⟨Z2388,Z5787,Z2388,Z2388⟩,⟨(R u127 Z3163 127),Z6909,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u76 Z608 76),(R Z4400 u26 26),(R Z7762 u108 108),(R u76 Z608 76)⟩,⟨(R u106 Z1752 106),(R Z5247 u84 84),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2575 113),(R Z6136 u74 74),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3318,(R Z7037 u74 74),Z3318,Z3318⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4694,(R Z7849 u118 118),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1912,Z5506,Z1912,Z1912⟩,⟨Z2774,(R Z6486 u118 118),Z2774,Z2774⟩,⟨Z3575,Z7221,Z3575,Z3575⟩⟩⟩,⟨⟨⟨Z139,Z3797,Z7413,Z139⟩,⟨(R u88 (R u86 Z1224 86) 88),Z4899,(R u88 (R u86 Z1224 86) 88),(R u88 (R u86 Z1224 86) 88)⟩,⟨Z2241,Z5708,Z2241,Z2241⟩,⟨(R u63 Z3037 63),Z6784,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4136 u14 14) u26 26),Z7644,(R u79 Z344 79)⟩,⟨(R u76 Z1439 76),(R Z5160 u14 14),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2454,Z5837,Z2454,Z2454⟩,⟨(R Z3226 u94 94),Z6962,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R u79 Z658 79),Z4472,(R Z7785 u118 118),(R u79 Z658 79)⟩,⟨Z1797,(R Z5269 u84 84),Z1797,Z1797⟩,⟨(R u113 Z2635 113),Z6202,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3376,(R Z7079 u74 74),Z3376,Z3376⟩⟩,⟨⟨(R Z914 u84 84),(R Z4756 u14 14),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1942,(R Z5534 u26 26),Z1942,Z1942⟩,⟨(R u127 Z2846 127),(R Z6584 u108 108),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3619,Z7254,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3682,(R Z7281 u118 118),(R u65 Z21 65)⟩,⟨Z985,(R Z4783 u84 84),Z985,Z985⟩,⟨Z2015,(R Z5558 u26 26),Z2015,Z2015⟩,⟨(R u49 Z2929 49),(R (R Z6641 u40 40) u104 104),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3854,(R (R (R Z7469 u40 40) u104 104) u108 108),(R u65 Z221 65)⟩,⟨Z1287,(R Z5094 u14 14),Z1287,Z1287⟩,⟨Z2338,Z5739,Z2338,Z2338⟩,⟨Z3093,(R Z6861 u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u1 Z415 1),(R Z4206 u84 84),Z7675,(R u1 Z415 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5192 u14 14),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2526 113),(R (R Z6003 u40 40) u104 104),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3259 127),Z7000,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4544,(R Z7815 u118 118),(R u79 Z742 79)⟩,⟨(R Z1839 u40 40),(R Z5303 u84 84),(R Z1839 u40 40),(R Z1839 u40 40)⟩,⟨Z2679,Z6292,Z2679,Z2679⟩,⟨Z3491,(R (R (R Z7145 u40 40) u74 74) u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3729,Z7333,(R u1 Z38 1)⟩,⟨(R u86 Z1059 86),Z4830,(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u106 Z2110 106),Z5597,(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R Z2987 u26 26),Z6700,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R (R Z273 u14 14) u22 22),Z3883,(R (R Z7590 u40 40) u104 104),(R (R Z273 u14 14) u22 22)⟩,⟨Z1369,(R Z5123 u14 14),Z1369,Z1369⟩,⟨(R (R Z2374 u14 14) u42 42),Z5765,(R (R Z2374 u14 14) u42 42),(R (R Z2374 u14 14) u42 42)⟩,⟨(R Z3122 u108 108),(R Z6883 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u15 Z530 15),Z4322,Z7747,(R u15 Z530 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5231 u26 26) u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2543 49),Z6078,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),(R (R Z7021 u40 40) u104 104),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z767 15),Z4610,(R (R (R Z7832 u40 40) u104 104) u118 118),(R u15 Z767 15)⟩,⟨Z1879,Z5458,Z1879,Z1879⟩,⟨(R u49 Z2719 49),(R (R Z6424 u40 40) u104 104),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3524,Z7179,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3762,Z7376,(R u1 Z91 1)⟩,⟨(R u88 Z1161 88),Z4864,(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R (R u106 (R Z2188 u74 74) 106) u108 108),Z5626,(R (R u106 (R Z2188 u74 74) 106) u108 108),(R (R u106 (R Z2188 u74 74) 106) u108 108)⟩,⟨(R u106 Z3007 106),Z6751,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u15 Z302 15),Z4008,(R (R Z7614 u40 40) u104 104),(R u15 Z302 15)⟩,⟨Z1412,(R Z5146 u14 14),Z1412,Z1412⟩,⟨(R u106 Z2392 106),Z5794,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3175,(R Z6915 u118 118),Z3175,Z3175⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),(R Z4412 u26 26),Z7767,(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1761,(R Z5256 u84 84),Z1761,Z1761⟩,⟨Z2594,(R (R (R Z6144 u40 40) u74 74) u104 104),Z2594,Z2594⟩,⟨Z3324,(R Z7049 u74 74),Z3324,Z3324⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4710,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1919,(R Z5512 u26 26),Z1919,Z1919⟩,⟨(R Z2778 u22 22),(R (R Z6544 u40 40) u104 104),(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3582,Z7228,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z160,Z3813,(R Z7429 u108 108),Z160⟩,⟨(R Z1257 u26 26),(R (R (R Z5059 u14 14) u26 26) u84 84),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2259,Z5713,Z2259,Z2259⟩,⟨(R u127 Z3051 127),Z6792,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4148 u14 14),Z7649,(R Z374 u24 24)⟩,⟨Z1490,(R Z5164 u14 14),Z1490,Z1490⟩,⟨(R Z2478 u40 40),Z5860,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3233 63),Z6968,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z706,Z4498,(R Z7794 u118 118),Z706⟩,⟨Z1812,(R Z5275 u84 84),Z1812,Z1812⟩,⟨Z2652,(R (R Z6208 u40 40) u104 104),Z2652,Z2652⟩,⟨Z3394,(R Z7099 u74 74),Z3394,Z3394⟩⟩,⟨⟨Z940,(R Z4760 u14 14),Z940,Z940⟩,⟨(R Z1948 u40 40),(R Z5539 u26 26),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z2852 127),(R (R Z6602 u40 40) u104 104),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3635,Z7259,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,(R (R Z7265 u40 40) u104 104),(R u1 Z4 1)⟩,⟨(R Z964 u84 84),(R Z4766 u14 14),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R Z1971 u104 104) u118 118),(R Z5546 u26 26),(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6628,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R Z167 u12 12),Z3826,Z7450,(R Z167 u12 12)⟩,⟨Z1265,(R (R Z5064 u14 14) u84 84),Z1265,Z1265⟩,⟨Z2300,Z5719,Z2300,Z2300⟩,⟨(R u127 Z3063 127),(R Z6816 u118 118),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4166 u14 14),(R (R Z7660 u40 40) u104 104),(R (R Z379 u24 24) u40 40)⟩,⟨(R Z1495 u94 94),(R Z5179 u14 14),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R Z2504 u104 104),Z5870,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u127 Z3248 127),(R Z6977 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R Z721 u94 94),Z4516,(R (R Z7799 u40 40) u104 104),(R Z721 u94 94)⟩,⟨Z1818,(R Z5281 u84 84),Z1818,Z1818⟩,⟨Z2664,(R Z6227 u118 118),Z2664,Z2664⟩,⟨Z3413,(R (R (R Z7111 u40 40) u74 74) u104 104),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3697,(R Z7286 u108 108),(R u65 Z26 65)⟩,⟨(R Z995 u24 24),(R Z4815 u26 26),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2027 u104 104),(R Z5574 u26 26),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2947 113),(R (R (R Z6647 u40 40) u104 104) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3862,(R Z7477 u118 118),(R u65 Z233 65)⟩,⟨(R (R Z1335 u74 74) u94 94),(R (R Z5105 u14 14) u26 26),(R (R Z1335 u74 74) u94 94),(R (R Z1335 u74 74) u94 94)⟩,⟨Z2344,Z5746,Z2344,Z2344⟩,⟨Z3099,(R (R (R Z6867 u40 40) u104 104) u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u65 Z449 65),(R Z4222 u84 84),(R Z7685 u118 118),(R u65 Z449 65)⟩,⟨(R Z1631 u24 24),(R Z5218 u84 84),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2531 113),Z6026,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R (R Z7009 u40 40) u104 104),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z747 79),Z4554,(R (R (R Z7821 u40 40) u104 104) u118 118),(R u79 Z747 79)⟩,⟨Z1848,(R Z5309 u84 84),Z1848,Z1848⟩,⟨Z2690,(R (R Z6324 u40 40) u104 104),Z2690,Z2690⟩,⟨Z3500,(R (R (R (R Z7153 u40 40) u74 74) u104 104) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3739,(R Z7357 u108 108),(R u1 Z43 1)⟩,⟨(R u86 Z1108 86),Z4838,(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨(R u106 Z2119 106),Z5603,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨Z2992,Z6714,Z2992,Z2992⟩⟩,⟨⟨(R u86 Z283 86),(R Z3978 u14 14),(R (R Z7598 u40 40) u104 104),(R u86 Z283 86)⟩,⟨Z1381,(R Z5134 u14 14),Z1381,Z1381⟩,⟨(R u106 Z2381 106),Z5779,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3138 63),(R (R (R Z6894 u40 40) u74 74) u104 104),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z4366,(R (R (R Z7752 u40 40) u104 104) u118 118),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1725,(R Z5236 u84 84),Z1725,Z1725⟩,⟨(R u49 Z2548 49),(R Z6104 u74 74),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3296 127),(R Z7030 u108 108),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z788 79),Z4674,(R Z7842 u118 118),(R u79 Z788 79)⟩,⟨Z1899,Z5470,Z1899,Z1899⟩,⟨(R u113 Z2745 113),(R Z6444 u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3543,(R Z7186 u118 118),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3769,(R (R (R Z7381 u40 40) u104 104) u118 118),(R u65 Z117 65)⟩,⟨Z1181,Z4872,Z1181,Z1181⟩,⟨Z2212,Z5647,Z2212,Z2212⟩,⟨Z3013,Z6761,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z328 79),Z4036,(R Z7621 u118 118),(R u79 Z328 79)⟩,⟨Z1424,(R Z5152 u14 14),Z1424,Z1424⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5811,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u30 Z3196 30),Z6933,(R u30 Z3196 30),(R u30 Z3196 30)⟩⟩,⟨⟨(R u15 Z634 15),Z4426,Z7775,(R u15 Z634 15)⟩,⟨Z1783,(R Z5262 u84 84),Z1783,Z1783⟩,⟨(R u113 Z2621 113),Z6172,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3352,(R Z7065 u74 74),Z3352,Z3352⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4720,(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1929,(R Z5522 u26 26),Z1929,Z1929⟩,⟨(R u63 Z2814 63),Z6566,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3603,(R Z7236 u118 118),Z3603,Z3603⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3654,(R (R Z7272 u40 40) u104 104),(R u1 Z9 1)⟩,⟨Z972,(R Z4772 u84 84),Z972,Z972⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z5550 u26 26),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R (R Z2906 u104 104) u118 118),(R (R Z6632 u40 40) u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u76 Z182 76),Z3830,Z7455,(R u76 Z182 76)⟩,⟨Z1274,(R (R Z5070 u14 14) u84 84),Z1274,Z1274⟩,⟨Z2319,Z5723,Z2319,Z2319⟩,⟨Z3081,(R Z6843 u108 108),Z3081,Z3081⟩⟩,⟨⟨(R u88 Z393 88),(R Z4176 u14 14),(R (R Z7667 u40 40) u104 104),(R u88 Z393 88)⟩,⟨(R u30 Z1504 30),(R Z5184 u14 14),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨(R u49 Z2511 49),Z5963,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3252 127),Z6992,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z727 15),Z4524,(R Z7803 u108 108),(R u15 Z727 15)⟩,⟨Z1826,(R Z5286 u84 84),Z1826,Z1826⟩,⟨Z2668,Z6256,Z2668,Z2668⟩,⟨Z3420,(R (R Z7132 u74 74) u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3704,(R Z7292 u118 118),(R u65 Z30 65)⟩,⟨(R Z1046 u22 22),(R Z4821 u26 26),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2095,(R Z5580 u26 26),Z2095,Z2095⟩,⟨(R u113 Z2956 113),(R (R Z6652 u40 40) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z244,Z3868,(R Z7484 u118 118),Z244⟩,⟨(R (R Z1339 u74 74) u94 94),(R (R Z5110 u14 14) u26 26),(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2350,Z5750,Z2350,Z2350⟩,⟨Z3110,(R Z6875 u108 108),Z3110,Z3110⟩⟩,⟨⟨(R (R (R Z481 u12 12) u14 14) u42 42),(R Z4240 u84 84),Z7737,(R (R (R Z481 u12 12) u14 14) u42 42)⟩,⟨(R Z1655 u94 94),(R (R Z5223 u26 26) u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u113 Z2536 113),Z6050,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),(R Z7014 u118 118),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4574,(R (R (R (R Z7825 u40 40) u104 104) u108 108) u118 118),(R u79 Z751 79)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z5420 u26 26),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,⟨(R Z2697 u84 84),Z6348,(R Z2697 u84 84),(R Z2697 u84 84)⟩,⟨Z3512,(R (R (R Z7157 u40 40) u74 74) u104 104),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3746,Z7361,(R u65 Z64 65)⟩,⟨Z1142,Z4853,Z1142,Z1142⟩,⟨(R u106 Z2170 106),Z5611,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z2998,Z6728,Z2998,Z2998⟩⟩,⟨⟨(R u86 Z289 86),(R Z3993 u26 26),(R (R Z7605 u40 40) u104 104),(R u86 Z289 86)⟩,⟨Z1390,(R Z5138 u14 14),Z1390,Z1390⟩,⟨(R u106 Z2385 106),Z5784,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3153 127),Z6905,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4382 u26 26),(R Z7759 u108 108),(R u79 Z556 79)⟩,⟨(R Z1736 u42 42),(R Z5243 u84 84),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u113 Z2569 113),(R Z6120 u74 74),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 Z3300 127),(R Z7034 u118 118),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4686,(R (R Z7846 u108 108) u118 118),(R u79 Z792 79)⟩,⟨Z1906,Z5482,Z1906,Z1906⟩,⟨Z2764,(R (R Z6466 u40 40) u104 104),Z2764,Z2764⟩,⟨Z3560,(R Z7197 u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3793,(R (R Z7390 u108 108) u118 118),(R u65 Z128 65)⟩,⟨(R u88 Z1217 88),Z4882,(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2237 u108 108),Z5659,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3025 63),(R Z6777 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4122 u14 14) u84 84),(R Z7628 u118 118),(R u79 Z340 79)⟩,⟨(R u76 Z1432 76),(R Z5156 u14 14),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5832,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3215,(R Z6944 u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z648 79),Z4456,(R (R Z7779 u40 40) u104 104),(R u79 Z648 79)⟩,⟨Z1789,(R Z5266 u84 84),Z1789,Z1789⟩,⟨(R u113 Z2632 113),Z6194,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3359,(R (R (R Z7075 u40 40) u74 74) u104 104),Z3359,Z3359⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z4751 u14 14) u84 84),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z1933,(R Z5530 u26 26),Z1933,Z1933⟩,⟨(R u127 Z2837 127),(R (R Z6575 u40 40) u104 104),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3616,(R (R Z7250 u40 40) u104 104),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R (R (R Z7276 u40 40) u104 104) u118 118),(R u1 Z18 1)⟩,⟨Z979,(R Z4780 u84 84),Z979,Z979⟩,⟨(R Z1999 u40 40),(R Z5555 u26 26),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u49 Z2920 49),(R (R Z6638 u40 40) u104 104),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R (R Z7461 u40 40) u104 104),(R u1 Z200 1)⟩,⟨Z1283,(R Z5091 u14 14),Z1283,Z1283⟩,⟨Z2329,Z5730,Z2329,Z2329⟩,⟨Z3087,Z6852,Z3087,Z3087⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z4197 u26 26) u84 84),(R (R (R Z7671 u40 40) u104 104) u118 118),(R u1 Z408 1)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5189 u14 14),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2518 49),Z5996,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3256 127),Z6997,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z735 15),Z4538,(R (R Z7810 u108 108) u118 118),(R u15 Z735 15)⟩,⟨Z1833,(R Z5299 u84 84),Z1833,Z1833⟩,⟨Z2672,Z6272,Z2672,Z2672⟩,⟨Z3467,(R (R (R Z7138 u40 40) u74 74) u104 104),Z3467,Z3467⟩⟩⟩,⟨⟨⟨Z35,Z3721,Z7324,Z35⟩,⟨(R u86 Z1053 86),(R Z4825 u26 26),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R Z2105 u42 42),(R Z5584 u26 26),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z2966,(R (R Z6684 u108 108) u118 118),Z2966,Z2966⟩⟩,⟨⟨(R Z270 u22 22),Z3878,(R (R Z7571 u40 40) u104 104),(R Z270 u22 22)⟩,⟨Z1355,(R (R Z5114 u14 14) u26 26),Z1355,Z1355⟩,⟨(R Z2369 u42 42),Z5757,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3119,(R Z6879 u118 118),Z3119,Z3119⟩⟩,⟨⟨(R (R (R (R Z485 u12 12) u14 14) u26 26) u42 42),(R Z4247 u84 84),Z7744,(R (R (R (R Z485 u12 12) u14 14) u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R Z5227 u26 26) u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),(R (R Z6074 u40 40) u104 104),(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3272 63),(R (R Z7018 u40 40) u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u79 Z757 79),Z4600,(R (R Z7829 u40 40) u104 104),(R u79 Z757 79)⟩,⟨(R (R Z1870 u104 104) u108 108),(R Z5430 u26 26),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,⟨(R u49 Z2701 49),Z6414,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3519,(R (R Z7170 u74 74) u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3759,(R Z7372 u108 108),(R u65 Z71 65)⟩,⟨(R u88 Z1156 88),Z4857,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R (R u106 (R Z2185 u74 74) 106) u108 108),Z5621,(R (R u106 (R Z2185 u74 74) 106) u108 108),(R (R u106 (R Z2185 u74 74) 106) u108 108)⟩,⟨Z3004,(R Z6732 u74 74),Z3004,Z3004⟩⟩,⟨⟨(R u86 Z293 86),Z4000,Z7611,(R u86 Z293 86)⟩,⟨Z1399,(R Z5143 u14 14),Z1399,Z1399⟩,⟨Z2389,Z5788,Z2389,Z2389⟩,⟨(R u127 Z3164 127),(R (R Z6910 u40 40) u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z4406 u26 26),Z7763,(R u76 (R Z612 u74 74) 76)⟩,⟨(R u106 Z1753 106),(R Z5248 u84 84),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2576 113),(R Z6140 u74 74),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3320,(R Z7043 u74 74),Z3320,Z3320⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4696,Z7850,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1913,Z5508,Z1913,Z1913⟩,⟨(R Z2775 u22 22),Z6536,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3577,(R Z7222 u108 108),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z141,Z3799,(R (R Z7416 u40 40) u104 104),Z141⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4901,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2247,Z5709,Z2247,Z2247⟩,⟨(R u127 Z3045 127),(R (R Z6786 u40 40) u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4138 u14 14),(R (R Z7645 u40 40) u104 104),(R u79 Z346 79)⟩,⟨(R Z1442 u84 84),(R Z5161 u14 14),(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R Z2475 u40 40),Z5853,(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R (R Z3227 u94 94) u118 118),Z6963,(R (R Z3227 u94 94) u118 118),(R (R Z3227 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z659 79),Z4478,(R (R Z7789 u108 108) u118 118),(R u79 Z659 79)⟩,⟨Z1798,(R Z5271 u84 84),Z1798,Z1798⟩,⟨(R u113 Z2636 113),Z6204,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3378,(R (R Z7080 u74 74) u118 118),Z3378,Z3378⟩⟩,⟨⟨Z917,(R Z4757 u14 14),Z917,Z917⟩,⟨Z1943,(R Z5536 u26 26),Z1943,Z1943⟩,⟨(R u127 Z2847 127),Z6590,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3620,(R Z7255 u118 118),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3683,Z7282,(R u65 Z22 65)⟩,⟨Z986,(R Z4799 u26 26),Z986,Z986⟩,⟨Z2016,(R Z5562 u26 26),Z2016,Z2016⟩,⟨(R u49 Z2932 49),(R (R Z6642 u40 40) u104 104),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3858,(R (R Z7470 u40 40) u104 104),(R u65 Z225 65)⟩,⟨Z1316,(R Z5100 u14 14),Z1316,Z1316⟩,⟨Z2339,Z5740,Z2339,Z2339⟩,⟨Z3094,(R (R Z6863 u40 40) u104 104),Z3094,Z3094⟩⟩,⟨⟨(R u1 Z421 1),(R Z4210 u84 84),(R Z7679 u108 108),(R u1 Z421 1)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5208 u26 26) u84 84),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2527 113),(R (R Z6004 u40 40) u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3260 127),(R (R Z7002 u40 40) u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z743 79),Z4546,(R Z7817 u118 118),(R u79 Z743 79)⟩,⟨(R Z1840 u40 40),(R Z5305 u84 84),(R Z1840 u40 40),(R Z1840 u40 40)⟩,⟨Z2681,Z6298,Z2681,Z2681⟩,⟨Z3493,(R Z7146 u74 74),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3732,(R (R Z7336 u40 40) u104 104),(R u1 Z39 1)⟩,⟨Z1069,Z4832,Z1069,Z1069⟩,⟨(R u106 Z2112 106),Z5598,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R (R Z2988 u26 26) u42 42),(R Z6702 u118 118),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R u86 Z276 86),Z3885,Z7591,(R u86 Z276 86)⟩,⟨Z1370,(R Z5125 u14 14),Z1370,Z1370⟩,⟨(R u106 Z2375 106),Z5767,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R Z3123 u108 108),(R Z6884 u74 74),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u15 Z531 15),Z4326,(R (R Z7748 u40 40) u104 104),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5232 u26 26) u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2544 49),Z6090,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),(R Z7025 u118 118),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4616,(R Z7833 u108 108),(R u15 Z768 15)⟩,⟨Z1880,Z5460,Z1880,Z1880⟩,⟨(R u113 Z2738 113),Z6428,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3525,Z7180,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3763,(R (R Z7377 u40 40) u104 104),(R u1 Z92 1)⟩,⟨(R u88 Z1162 88),Z4865,(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2189,Z5629,Z2189,Z2189⟩,⟨(R u106 Z3008 106),Z6754,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u15 Z305 15),Z4014,(R (R Z7615 u40 40) u104 104),(R u15 Z305 15)⟩,⟨(R (R Z1415 u12 12) u26 26),(R Z5147 u14 14),(R (R Z1415 u12 12) u26 26),(R (R Z1415 u12 12) u26 26)⟩,⟨(R u106 Z2393 106),Z5803,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3177,Z6920,Z3177,Z3177⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),(R Z4414 u26 26),(R Z7768 u118 118),(R (R u76 Z616 76) u108 108)⟩,⟨Z1765,(R Z5257 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2595 49),(R Z6158 u74 74),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3325,(R Z7050 u74 74),Z3325,Z3325⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4712,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1920,(R Z5515 u26 26),Z1920,Z1920⟩,⟨(R Z2779 u22 22),Z6546,(R Z2779 u22 22),(R Z2779 u22 22)⟩,⟨Z3585,(R (R Z7231 u40 40) u104 104),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3814,Z7444,(R Z162 u12 12)⟩,⟨(R Z1259 u26 26),(R (R Z5060 u14 14) u84 84),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2263 u42 42),Z5714,(R Z2263 u42 42),(R Z2263 u42 42)⟩,⟨(R u127 Z3056 127),Z6808,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z375 u40 40),(R Z4152 u14 14),(R Z7650 u118 118),(R Z375 u40 40)⟩,⟨Z1491,(R Z5169 u14 14),Z1491,Z1491⟩,⟨(R Z2479 u40 40),Z5862,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3234 63),(R Z6969 u118 118),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z712,Z4500,Z7795,Z712⟩,⟨Z1813,(R Z5276 u84 84),Z1813,Z1813⟩,⟨Z2654,Z6212,Z2654,Z2654⟩,⟨Z3395,(R (R (R Z7100 u40 40) u74 74) u104 104),Z3395,Z3395⟩⟩,⟨⟨Z941,(R Z4762 u14 14),Z941,Z941⟩,⟨Z1955,(R Z5540 u26 26),Z1955,Z1955⟩,⟨Z2855,(R (R Z6603 u40 40) u104 104),Z2855,Z2855⟩,⟨Z3637,(R Z7260 u108 108),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3647,Z7266,(R u1 Z5 1)⟩,⟨(R Z965 u84 84),(R Z4767 u14 14),(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R (R Z1973 u104 104) u118 118),(R Z5547 u26 26),(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R Z2885 u24 24) u40 40),(R (R Z6629 u40 40) u104 104),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u76 Z172 76),Z3827,(R Z7451 u118 118),(R u76 Z172 76)⟩,⟨Z1267,(R (R Z5067 u14 14) u84 84),Z1267,Z1267⟩,⟨Z2303,Z5720,Z2303,Z2303⟩,⟨Z3068,(R (R Z6822 u40 40) u104 104),Z3068,Z3068⟩⟩,⟨⟨(R u88 Z382 88),(R Z4168 u14 14),(R Z7662 u108 108),(R u88 Z382 88)⟩,⟨(R Z1496 u94 94),(R Z5181 u14 14),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R Z2505 u104 104) u108 108),Z5871,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u127 Z3249 127),Z6978,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z722 u74 74) u94 94),Z4518,(R (R Z7800 u40 40) u104 104),(R (R Z722 u74 74) u94 94)⟩,⟨Z1820,(R Z5282 u84 84),Z1820,Z1820⟩,⟨Z2665,(R Z6228 u118 118),Z2665,Z2665⟩,⟨Z3415,(R Z7115 u74 74),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3699,Z7287,(R u65 Z27 65)⟩,⟨(R Z996 u24 24),(R Z4817 u26 26),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R Z2028 u104 104),(R Z5576 u26 26),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2952 113),(R (R (R Z6648 u40 40) u104 104) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3863,(R Z7480 u108 108),(R u65 Z237 65)⟩,⟨(R Z1336 u94 94),(R (R Z5106 u14 14) u26 26),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2345,Z5747,Z2345,Z2345⟩,⟨Z3101,(R (R Z6868 u40 40) u104 104),Z3101,Z3101⟩⟩,⟨⟨(R u65 Z450 65),(R Z4232 u84 84),Z7686,(R u65 Z450 65)⟩,⟨(R u88 Z1649 88),(R Z5220 u84 84),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u113 Z2532 113),(R Z6030 u74 74),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3265 63),(R Z7011 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4556,(R (R Z7822 u40 40) u104 104),(R u79 Z748 79)⟩,⟨Z1854,(R Z5310 u84 84),Z1854,Z1854⟩,⟨Z2694,Z6338,Z2694,Z2694⟩,⟨Z3501,(R (R (R Z7154 u40 40) u74 74) u104 104),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3741,Z7358,(R u1 Z44 1)⟩,⟨(R u88 (R u86 Z1114 86) 88),Z4849,(R u88 (R u86 Z1114 86) 88),(R u88 (R u86 Z1114 86) 88)⟩,⟨Z2135,Z5604,Z2135,Z2135⟩,⟨(R u106 Z2994 106),Z6715,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u86 Z285 86),(R Z3980 u14 14),Z7602,(R u86 Z285 86)⟩,⟨Z1382,(R Z5135 u14 14),Z1382,Z1382⟩,⟨Z2382,Z5780,Z2382,Z2382⟩,⟨(R u63 Z3140 63),(R (R Z6899 u74 74) u118 118),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4370 u26 26),(R (R Z7753 u40 40) u104 104),(R u79 Z550 79)⟩,⟨(R Z1733 u42 42),(R Z5237 u84 84),(R Z1733 u42 42),(R Z1733 u42 42)⟩,⟨(R u49 Z2549 49),(R Z6108 u74 74),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3297 127),Z7031,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),Z4678,(R Z7843 u108 108),(R u79 (R u76 Z789 76) 79)⟩,⟨Z1900,Z5471,Z1900,Z1900⟩,⟨(R Z2750 u118 118),Z6448,(R Z2750 u118 118),(R Z2750 u118 118)⟩,⟨Z3553,Z7187,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3771,(R (R Z7382 u40 40) u104 104),(R u65 Z118 65)⟩,⟨(R u88 (R u86 Z1210 86) 88),Z4873,(R u88 (R u86 Z1210 86) 88),(R u88 (R u86 Z1210 86) 88)⟩,⟨Z2214,Z5648,Z2214,Z2214⟩,⟨Z3018,(R Z6762 u118 118),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z331 79),Z4042,(R Z7623 u108 108),(R u79 Z331 79)⟩,⟨(R u76 Z1426 76),(R Z5153 u14 14),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z5812,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u30 Z3197 30),Z6936,(R u30 Z3197 30),(R u30 Z3197 30)⟩⟩,⟨⟨(R u79 Z645 79),Z4428,(R (R Z7776 u40 40) u104 104),(R u79 Z645 79)⟩,⟨Z1786,(R Z5263 u84 84),Z1786,Z1786⟩,⟨(R u113 Z2622 113),Z6174,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3353,(R (R Z7066 u74 74) u118 118),Z3353,Z3353⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4724,(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z1930,(R Z5523 u26 26),Z1930,Z1930⟩,⟨(R u63 Z2815 63),Z6568,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3613,Z7237,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3656,(R (R (R Z7273 u40 40) u104 104) u108 108),(R u1 Z12 1)⟩,⟨Z973,(R Z4773 u84 84),Z973,Z973⟩,⟨Z1977,(R Z5551 u26 26),Z1977,Z1977⟩,⟨Z2912,(R (R (R Z6634 u40 40) u104 104) u108 108),Z2912,Z2912⟩⟩,⟨⟨(R u76 Z185 76),Z3831,Z7458,(R u76 Z185 76)⟩,⟨Z1277,(R (R Z5071 u14 14) u84 84),Z1277,Z1277⟩,⟨Z2326,Z5724,Z2326,Z2326⟩,⟨Z3083,Z6844,Z3083,Z3083⟩⟩,⟨⟨(R u88 Z396 88),(R Z4178 u14 14),(R (R (R Z7668 u40 40) u104 104) u108 108),(R u88 Z396 88)⟩,⟨(R u30 (R (R (R Z1521 u14 14) u22 22) u26 26) 30),(R Z5185 u14 14),(R u30 (R (R (R Z1521 u14 14) u22 22) u26 26) 30),(R u30 (R (R (R Z1521 u14 14) u22 22) u26 26) 30)⟩,⟨(R u49 Z2513 49),Z5968,(R u49 Z2513 49),(R u49 Z2513 49)⟩,⟨(R u127 Z3253 127),Z6993,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z728 15),Z4532,(R Z7806 u118 118),(R u15 Z728 15)⟩,⟨Z1827,(R Z5288 u84 84),Z1827,Z1827⟩,⟨Z2669,Z6260,Z2669,Z2669⟩,⟨Z3460,(R Z7134 u74 74),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3706,Z7297,(R u65 Z31 65)⟩,⟨(R Z1048 u22 22),(R Z4822 u26 26),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2096,(R Z5581 u26 26),Z2096,Z2096⟩,⟨(R u113 Z2958 113),(R Z6666 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z247,Z3873,(R Z7486 u118 118),Z247⟩,⟨(R (R Z1340 u74 74) u94 94),(R (R Z5111 u14 14) u26 26),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2351,Z5751,Z2351,Z2351⟩,⟨Z3112,(R (R Z6876 u108 108) u118 118),Z3112,Z3112⟩⟩,⟨⟨(R (R (R (R Z482 u12 12) u14 14) u26 26) u42 42),(R Z4242 u84 84),(R Z7739 u118 118),(R (R (R (R Z482 u12 12) u14 14) u26 26) u42 42)⟩,⟨Z1659,(R (R Z5224 u26 26) u84 84),Z1659,Z1659⟩,⟨(R u113 Z2537 113),Z6054,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3269 63),Z7015,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4576,(R (R (R Z7826 u40 40) u104 104) u108 108),(R u79 Z752 79)⟩,⟨(R Z1867 u104 104),(R Z5422 u26 26),(R Z1867 u104 104),(R Z1867 u104 104)⟩,⟨(R Z2698 u84 84),Z6402,(R Z2698 u84 84),(R Z2698 u84 84)⟩,⟨Z3514,(R (R Z7163 u74 74) u108 108),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3747,(R (R Z7363 u40 40) u104 104),(R u65 Z65 65)⟩,⟨(R Z1151 u24 24),Z4854,(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R u106 Z2179 106),Z5615,(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R u106 Z3001 106),(R Z6729 u118 118),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u86 Z290 86),(R Z3994 u26 26),Z7606,(R u86 Z290 86)⟩,⟨Z1392,(R Z5139 u14 14),Z1392,Z1392⟩,⟨(R u106 Z2386 106),Z5785,(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u127 Z3154 127),Z6907,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4384 u26 26),(R Z7760 u108 108),(R u79 Z557 79)⟩,⟨(R Z1737 u42 42),(R Z5244 u84 84),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2570 113),(R Z6130 u74 74),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3316,Z7035,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z793 79),Z4688,(R Z7847 u108 108),(R u79 Z793 79)⟩,⟨Z1907,Z5497,Z1907,Z1907⟩,⟨Z2767,(R (R Z6467 u40 40) u104 104),Z2767,Z2767⟩,⟨Z3561,Z7219,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3794,(R Z7395 u118 118),(R u65 Z129 65)⟩,⟨(R u88 (R u86 Z1222 86) 88),Z4893,(R u88 (R u86 Z1222 86) 88),(R u88 (R u86 Z1222 86) 88)⟩,⟨(R Z2238 u108 108),Z5669,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3031 63),Z6778,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4130 u14 14),(R Z7630 u118 118),(R u79 Z341 79)⟩,⟨Z1433,(R Z5157 u14 14),Z1433,Z1433⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5833,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R Z3224 u118 118),Z6945,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u79 Z656 79),Z4458,(R (R (R Z7780 u40 40) u104 104) u118 118),(R u79 Z656 79)⟩,⟨Z1791,(R Z5267 u84 84),Z1791,Z1791⟩,⟨(R u113 Z2633 113),Z6196,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3372,(R Z7076 u74 74),Z3372,Z3372⟩⟩,⟨⟨(R u86 Z907 86),(R (R Z4754 u14 14) u26 26),(R u86 Z907 86),(R u86 Z907 86)⟩,⟨Z1934,(R Z5532 u26 26),Z1934,Z1934⟩,⟨(R u127 Z2840 127),(R (R Z6576 u40 40) u104 104),(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3617,(R Z7252 u108 108),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3672,(R (R Z7277 u40 40) u104 104),(R u65 Z19 65)⟩,⟨Z980,(R Z4781 u84 84),Z980,Z980⟩,⟨(R Z2001 u40 40),(R Z5556 u26 26),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u49 Z2921 49),(R (R Z6639 u40 40) u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3848,Z7462,(R u1 Z201 1)⟩,⟨Z1285,(R Z5092 u14 14),Z1285,Z1285⟩,⟨Z2330,Z5731,Z2330,Z2330⟩,⟨Z3091,(R Z6854 u118 118),Z3091,Z3091⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4198 u26 26) u84 84),(R (R Z7672 u40 40) u104 104),(R u1 Z411 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5190 u14 14),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2524 49),Z6000,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3257 127),Z6998,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z736 15),Z4540,(R Z7811 u108 108),(R u15 Z736 15)⟩,⟨Z1834,(R Z5301 u84 84),Z1834,Z1834⟩,⟨Z2673,(R Z6276 u108 108),Z2673,Z2673⟩,⟨Z3488,(R Z7139 u74 74),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3725,(R (R Z7325 u40 40) u104 104),(R u1 Z36 1)⟩,⟨(R u86 Z1057 86),Z4827,(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2107 u42 42),(R Z5585 u26 26),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨Z2976,(R Z6688 u108 108),Z2976,Z2976⟩⟩,⟨⟨(R (R Z271 u14 14) u22 22),Z3880,Z7588,(R (R Z271 u14 14) u22 22)⟩,⟨Z1364,(R Z5116 u14 14),Z1364,Z1364⟩,⟨(R (R Z2370 u14 14) u42 42),Z5758,(R (R Z2370 u14 14) u42 42),(R (R Z2370 u14 14) u42 42)⟩,⟨(R Z3120 u108 108),(R Z6881 u118 118),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z512,(R Z4250 u84 84),Z7745,Z512⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5229 u26 26) u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2541,(R (R Z6075 u40 40) u104 104),Z2541,Z2541⟩,⟨(R u63 Z3273 63),(R (R Z7019 u40 40) u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z758,Z4606,(R (R (R Z7830 u40 40) u104 104) u118 118),Z758⟩,⟨Z1871,Z5453,Z1871,Z1871⟩,⟨(R u49 Z2706 49),Z6416,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3521,(R (R Z7172 u74 74) u118 118),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3760,Z7373,(R Z87 u74 74)⟩,⟨(R u88 Z1158 88),Z4858,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R (R u106 (R Z2186 u74 74) 106) u108 108),Z5622,(R (R u106 (R Z2186 u74 74) 106) u108 108),(R (R u106 (R Z2186 u74 74) 106) u108 108)⟩,⟨(R u106 Z3005 106),(R (R (R Z6741 u40 40) u74 74) u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨Z295,Z4002,(R (R Z7612 u40 40) u104 104),Z295⟩,⟨Z1401,(R Z5144 u14 14),Z1401,Z1401⟩,⟨Z2390,Z5790,Z2390,Z2390⟩,⟨(R u127 Z3165 127),(R Z6912 u108 108),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R Z4408 u26 26),(R Z7764 u118 118),(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨(R u106 Z1755 106),(R Z5249 u84 84),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u113 Z2577 113),(R (R (R Z6142 u40 40) u74 74) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3321,(R (R (R Z7046 u40 40) u74 74) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4698,(R Z7852 u118 118),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1917,(R Z5509 u26 26),Z1917,Z1917⟩,⟨(R Z2776 u22 22),(R (R Z6542 u40 40) u104 104),(R Z2776 u22 22),(R Z2776 u22 22)⟩,⟨Z3578,Z7223,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z147,Z3810,(R Z7421 u118 118),Z147⟩,⟨Z1235,Z4902,Z1235,Z1235⟩,⟨Z2248,Z5711,Z2248,Z2248⟩,⟨(R u127 Z3049 127),Z6790,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z349,(R Z4142 u14 14),(R Z7647 u108 108),Z349⟩,⟨Z1447,(R Z5162 u14 14),Z1447,Z1447⟩,⟨(R Z2476 u40 40),Z5855,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R (R Z3228 u94 94) u118 118),(R (R Z6964 u40 40) u104 104),(R (R Z3228 u94 94) u118 118),(R (R Z3228 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z660 79),Z4482,Z7791,(R u79 Z660 79)⟩,⟨Z1799,(R Z5272 u84 84),Z1799,Z1799⟩,⟨Z2645,(R (R Z6206 u40 40) u104 104),Z2645,Z2645⟩,⟨Z3380,(R Z7097 u74 74),Z3380,Z3380⟩⟩,⟨⟨Z922,(R Z4758 u14 14),Z922,Z922⟩,⟨Z1944,(R Z5537 u26 26),Z1944,Z1944⟩,⟨(R u127 Z2849 127),(R Z6596 u118 118),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3632,Z7256,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3684,(R Z7283 u108 108),(R u65 Z23 65)⟩,⟨Z990,Z4802,Z990,Z990⟩,⟨Z2022,(R Z5564 u26 26),Z2022,Z2022⟩,⟨(R u113 Z2940 113),(R (R Z6643 u40 40) u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3859,(R (R Z7471 u40 40) u104 104),(R u65 Z226 65)⟩,⟨Z1318,(R (R Z5102 u14 14) u26 26),Z1318,Z1318⟩,⟨Z2340,Z5741,Z2340,Z2340⟩,⟨Z3095,(R (R (R Z6864 u40 40) u104 104) u108 108),Z3095,Z3095⟩⟩,⟨⟨(R u1 Z426 1),(R Z4212 u84 84),(R (R Z7680 u108 108) u118 118),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5209 u84 84),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2528 113),Z6006,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3261 127),(R Z7004 u108 108),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4548,(R (R (R Z7818 u40 40) u104 104) u108 108),(R u79 Z744 79)⟩,⟨(R Z1843 u40 40),(R Z5306 u84 84),(R Z1843 u40 40),(R Z1843 u40 40)⟩,⟨Z2684,Z6302,Z2684,Z2684⟩,⟨Z3495,(R (R Z7147 u74 74) u108 108),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3733,(R Z7338 u108 108),(R u1 Z40 1)⟩,⟨Z1075,Z4835,Z1075,Z1075⟩,⟨(R u106 Z2113 106),Z5599,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R (R Z2989 u26 26) u42 42),Z6706,(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z277,Z3886,(R Z7592 u108 108),Z277⟩,⟨Z1371,(R Z5126 u14 14),Z1371,Z1371⟩,⟨Z2378,Z5774,Z2378,Z2378⟩,⟨Z3124,(R Z6888 u74 74),Z3124,Z3124⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4328,(R (R (R Z7749 u40 40) u104 104) u108 108),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5233 u26 26) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2545 49),(R Z6094 u118 118),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3293 127),(R Z7027 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z4618,(R Z7834 u108 108),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1892,Z5462,Z1892,Z1892⟩,⟨(R u113 Z2739 113),(R Z6432 u108 108),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3536,(R (R Z7181 u40 40) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3764,(R (R (R Z7378 u40 40) u104 104) u108 108),(R u1 Z104 1)⟩,⟨(R u88 Z1165 88),Z4866,(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2191,Z5630,Z2191,Z2191⟩,⟨Z3009,Z6755,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z308 15),Z4018,(R (R (R Z7616 u40 40) u104 104) u118 118),(R u15 Z308 15)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5148 u14 14),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2394,Z5804,Z2394,Z2394⟩,⟨Z3188,Z6922,Z3188,Z3188⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),(R Z4416 u26 26),(R (R Z7769 u40 40) u104 104),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1770,(R Z5258 u84 84),Z1770,Z1770⟩,⟨(R u49 Z2597 49),(R (R Z6162 u74 74) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,(R Z7058 u74 74),Z3327,Z3327⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4714,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1922,(R Z5517 u26 26),Z1922,Z1922⟩,⟨Z2806,(R Z6552 u108 108),Z2806,Z2806⟩,⟨Z3598,(R Z7233 u108 108),Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3816,Z7445,(R Z163 u12 12)⟩,⟨(R Z1260 u26 26),(R (R Z5061 u14 14) u84 84),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R (R Z2264 u12 12) u42 42),Z5715,(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨(R u127 Z3057 127),Z6809,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4154 u14 14),Z7651,(R (R Z376 u24 24) u40 40)⟩,⟨Z1492,(R Z5170 u14 14),Z1492,Z1492⟩,⟨(R (R Z2501 u104 104) u108 108),Z5864,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3238 63),Z6972,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R (R Z718 u74 74) u94 94),Z4502,(R Z7796 u118 118),(R (R Z718 u74 74) u94 94)⟩,⟨Z1814,(R Z5277 u84 84),Z1814,Z1814⟩,⟨Z2655,(R Z6216 u108 108),Z2655,Z2655⟩,⟨Z3397,(R (R Z7102 u74 74) u108 108),Z3397,Z3397⟩⟩,⟨⟨Z960,(R Z4763 u14 14),Z960,Z960⟩,⟨Z1957,(R Z5541 u26 26),Z1957,Z1957⟩,⟨Z2859,(R (R Z6604 u40 40) u104 104),Z2859,Z2859⟩,⟨Z3639,Z7262,Z3639,Z3639⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3649,(R Z7267 u108 108),(R u1 Z6 1)⟩,⟨(R Z966 u84 84),(R (R Z4770 u26 26) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R (R Z1974 u104 104) u118 118),(R Z5548 u26 26),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u88 Z2892 88),(R (R Z6630 u40 40) u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u76 Z176 76),Z3828,Z7452,(R u76 Z176 76)⟩,⟨Z1268,(R (R Z5068 u14 14) u84 84),Z1268,Z1268⟩,⟨Z2304,Z5721,Z2304,Z2304⟩,⟨Z3071,(R Z6824 u108 108),Z3071,Z3071⟩⟩,⟨⟨(R u88 Z385 88),(R Z4170 u14 14),Z7663,(R u88 Z385 88)⟩,⟨(R Z1497 u94 94),(R Z5182 u14 14),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R u49 Z2509 49),Z5872,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),Z6979,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R (R Z723 u74 74) u94 94),Z4520,(R (R (R Z7801 u40 40) u104 104) u118 118),(R (R Z723 u74 74) u94 94)⟩,⟨Z1821,(R Z5283 u84 84),Z1821,Z1821⟩,⟨Z2666,Z6230,Z2666,Z2666⟩,⟨Z3417,(R Z7129 u74 74),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3701,(R Z7290 u118 118),(R u65 Z28 65)⟩,⟨Z1023,(R Z4818 u26 26),Z1023,Z1023⟩,⟨Z2029,(R Z5577 u26 26),Z2029,Z2029⟩,⟨(R u113 Z2953 113),(R (R Z6650 u40 40) u104 104),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3864,(R (R Z7481 u108 108) u118 118),(R u65 Z238 65)⟩,⟨(R (R Z1337 u74 74) u94 94),(R (R Z5107 u14 14) u26 26),(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2347,Z5748,Z2347,Z2347⟩,⟨Z3106,(R Z6872 u118 118),Z3106,Z3106⟩⟩,⟨⟨(R u65 Z452 65),(R Z4234 u84 84),(R Z7687 u118 118),(R u65 Z452 65)⟩,⟨(R u88 Z1650 88),(R Z5221 u84 84),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u113 Z2533 113),Z6034,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3266 63),Z7012,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4566,(R (R (R Z7823 u40 40) u104 104) u108 108),(R u79 Z749 79)⟩,⟨Z1860,(R Z5311 u84 84),Z1860,Z1860⟩,⟨(R Z2695 u84 84),(R Z6344 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩,⟨Z3508,(R (R (R Z7155 u40 40) u74 74) u104 104),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3742,Z7359,(R u1 Z45 1)⟩,⟨(R (R (R u86 Z1127 86) u94 94) u118 118),Z4850,(R (R (R u86 Z1127 86) u94 94) u118 118),(R (R (R u86 Z1127 86) u94 94) u118 118)⟩,⟨(R u106 Z2167 106),Z5605,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨Z2995,Z6716,Z2995,Z2995⟩⟩,⟨⟨(R u86 Z287 86),(R Z3982 u84 84),(R Z7603 u118 118),(R u86 Z287 86)⟩,⟨Z1388,(R Z5136 u14 14),Z1388,Z1388⟩,⟨Z2383,Z5781,Z2383,Z2383⟩,⟨(R u127 Z3151 127),(R Z6900 u74 74),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4376 u26 26),(R Z7754 u108 108),(R u79 Z551 79)⟩,⟨(R Z1734 u42 42),(R Z5238 u84 84),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u49 Z2550 49),(R Z6112 u74 74),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u127 Z3298 127),(R Z7032 u118 118),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),Z4680,(R (R Z7844 u108 108) u118 118),(R u79 (R u76 Z790 76) 79)⟩,⟨Z1901,Z5472,Z1901,Z1901⟩,⟨Z2755,Z6454,Z2755,Z2755⟩,⟨Z3557,Z7189,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3773,(R Z7388 u108 108),(R u65 Z126 65)⟩,⟨(R u88 (R u86 Z1211 86) 88),Z4874,(R u88 (R u86 Z1211 86) 88),(R u88 (R u86 Z1211 86) 88)⟩,⟨Z2229,Z5649,Z2229,Z2229⟩,⟨(R u63 Z3019 63),Z6763,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z334 79),Z4044,(R Z7624 u108 108),(R u79 Z334 79)⟩,⟨Z1427,(R Z5154 u14 14),Z1427,Z1427⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5814,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3198,(R (R Z6939 u40 40) u104 104),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z646 79),Z4438,(R (R (R Z7777 u40 40) u104 104) u108 108),(R u79 Z646 79)⟩,⟨Z1787,(R Z5264 u84 84),Z1787,Z1787⟩,⟨(R u113 Z2623 113),Z6176,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3355,(R Z7069 u74 74),Z3355,Z3355⟩⟩,⟨⟨(R Z887 u22 22),Z4726,(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z1931,(R Z5528 u26 26),Z1931,Z1931⟩,⟨(R u63 Z2826 63),Z6572,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3614,Z7248,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,(R (R Z7274 u40 40) u104 104),(R u1 Z14 1)⟩,⟨Z974,(R Z4774 u84 84),Z974,Z974⟩,⟨Z1989,(R Z5553 u26 26),Z1989,Z1989⟩,⟨(R u49 Z2914 49),(R (R (R Z6635 u40 40) u104 104) u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3832,(R Z7459 u118 118),(R Z190 u84 84)⟩,⟨Z1280,(R (R Z5072 u14 14) u84 84),Z1280,Z1280⟩,⟨Z2327,Z5726,Z2327,Z2327⟩,⟨Z3085,(R Z6846 u118 118),Z3085,Z3085⟩⟩,⟨⟨(R Z401 u104 104),(R Z4184 u14 14),(R (R Z7669 u40 40) u104 104),(R Z401 u104 104)⟩,⟨(R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30),(R Z5186 u14 14),(R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30),(R u30 (R (R (R Z1525 u14 14) u22 22) u26 26) 30)⟩,⟨(R u49 Z2514 49),Z5970,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3254 127),(R (R Z6994 u40 40) u104 104),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4534,Z7807,(R u15 Z731 15)⟩,⟨Z1828,(R Z5290 u84 84),Z1828,Z1828⟩,⟨Z2670,(R (R Z6266 u40 40) u104 104),Z2670,Z2670⟩,⟨Z3464,(R (R Z7135 u74 74) u118 118),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,Z7299,(R u65 Z32 65)⟩,⟨(R u86 Z1051 86),(R Z4823 u26 26),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2099,(R Z5582 u26 26),Z2099,Z2099⟩,⟨Z2961,(R Z6668 u118 118),Z2961,Z2961⟩⟩,⟨⟨Z251,Z3874,Z7487,Z251⟩,⟨Z1341,(R (R Z5112 u14 14) u26 26),Z1341,Z1341⟩,⟨Z2356,Z5753,Z2356,Z2356⟩,⟨Z3115,(R Z6877 u108 108),Z3115,Z3115⟩⟩,⟨⟨(R (R (R Z483 u12 12) u26 26) u42 42),(R Z4245 u84 84),Z7740,(R (R (R Z483 u12 12) u26 26) u42 42)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5225 u26 26) u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2538 113),Z6062,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),(R (R Z7016 u40 40) u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4582,(R (R Z7827 u40 40) u104 104),(R u79 Z753 79)⟩,⟨(R Z1868 u108 108),(R Z5427 u26 26),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R Z2699 u84 84),Z6410,(R Z2699 u84 84),(R Z2699 u84 84)⟩,⟨Z3515,(R (R Z7164 u74 74) u108 108),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3756,(R (R Z7370 u40 40) u104 104),(R u65 Z67 65)⟩,⟨(R Z1153 u24 24),Z4855,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R (R u106 Z2183 106) u108 108),Z5616,(R (R u106 Z2183 106) u108 108),(R (R u106 Z2183 106) u108 108)⟩,⟨Z3002,Z6730,Z3002,Z3002⟩⟩,⟨⟨Z291,(R Z3995 u26 26),(R Z7607 u108 108),Z291⟩,⟨Z1393,(R Z5140 u14 14),Z1393,Z1393⟩,⟨(R u106 Z2387 106),Z5786,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u127 Z3162 127),Z6908,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u76 Z599 76),(R Z4390 u26 26),(R (R Z7761 u108 108) u118 118),(R u76 Z599 76)⟩,⟨(R u106 Z1749 106),(R Z5246 u84 84),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u113 Z2571 113),(R Z6132 u74 74),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3317,(R Z7036 u118 118),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z794 79),Z4692,(R (R Z7848 u108 108) u118 118),(R u79 Z794 79)⟩,⟨Z1911,Z5505,Z1911,Z1911⟩,⟨Z2770,(R (R Z6468 u40 40) u104 104),Z2770,Z2770⟩,⟨Z3572,(R (R Z7220 u40 40) u104 104),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3795,Z7396,(R u65 Z130 65)⟩,⟨(R u88 (R u86 Z1223 86) 88),Z4898,(R u88 (R u86 Z1223 86) 88),(R u88 (R u86 Z1223 86) 88)⟩,⟨(R Z2240 u108 108),Z5703,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3035 63),Z6783,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4134 u14 14) u26 26),(R Z7632 u118 118),(R u79 Z343 79)⟩,⟨(R u76 Z1436 76),(R Z5159 u14 14),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5834,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R (R Z3225 u94 94) u118 118),Z6961,(R (R Z3225 u94 94) u118 118),(R (R Z3225 u94 94) u118 118)⟩⟩,⟨⟨(R u79 Z657 79),Z4470,(R (R Z7781 u40 40) u104 104),(R u79 Z657 79)⟩,⟨Z1796,(R Z5268 u84 84),Z1796,Z1796⟩,⟨(R u113 Z2634 113),Z6200,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3375,(R (R Z7077 u74 74) u108 108),Z3375,Z3375⟩⟩,⟨⟨(R u86 Z908 86),(R Z4755 u14 14),(R u86 Z908 86),(R u86 Z908 86)⟩,⟨Z1941,(R Z5533 u26 26),Z1941,Z1941⟩,⟨(R u127 Z2841 127),Z6580,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3618,Z7253,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3680,(R Z7278 u108 108),(R u65 Z20 65)⟩,⟨Z984,(R Z4782 u84 84),Z984,Z984⟩,⟨(R Z2002 u40 40),(R Z5557 u26 26),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u49 Z2926 49),(R (R Z6640 u40 40) u104 104),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3849,Z7467,(R u1 Z213 1)⟩,⟨Z1286,(R Z5093 u14 14),Z1286,Z1286⟩,⟨Z2331,Z5738,Z2331,Z2331⟩,⟨Z3092,(R (R Z6856 u40 40) u104 104),Z3092,Z3092⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4199 u26 26) u84 84),(R Z7673 u108 108),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5191 u14 14),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2525 113),(R (R Z6002 u40 40) u104 104),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3258 127),(R Z6999 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4542,(R Z7813 u118 118),(R u15 Z741 15)⟩,⟨Z1838,(R Z5302 u84 84),Z1838,Z1838⟩,⟨Z2678,(R Z6288 u118 118),Z2678,Z2678⟩,⟨Z3489,(R (R Z7143 u74 74) u118 118),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3726,Z7328,(R u1 Z37 1)⟩,⟨(R u86 Z1058 86),Z4829,(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2108 u42 42),(R Z5586 u26 26),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R Z2986 u42 42),Z6690,(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3881,Z7589,(R (R Z272 u14 14) u22 22)⟩,⟨Z1366,(R Z5118 u14 14),Z1366,Z1366⟩,⟨(R (R Z2373 u14 14) u42 42),Z5759,(R (R Z2373 u14 14) u42 42),(R (R Z2373 u14 14) u42 42)⟩,⟨(R Z3121 u108 108),Z6882,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4314 u26 26),(R Z7746 u118 118),(R u15 Z524 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5230 u26 26) u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2542 49),(R (R Z6076 u40 40) u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3274 63),(R (R (R Z7020 u40 40) u104 104) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4608,(R (R Z7831 u40 40) u104 104),(R u15 Z766 15)⟩,⟨Z1873,Z5455,Z1873,Z1873⟩,⟨(R u49 Z2707 49),(R (R Z6422 u40 40) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3522,Z7178,Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3761,(R Z7375 u118 118),Z88⟩,⟨(R u88 Z1159 88),Z4862,(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 (R Z2187 u74 74) 106),Z5623,(R u106 (R Z2187 u74 74) 106),(R u106 (R Z2187 u74 74) 106)⟩,⟨Z3006,(R Z6745 u74 74),Z3006,Z3006⟩⟩,⟨⟨Z300,Z4006,(R (R (R Z7613 u40 40) u104 104) u108 108),Z300⟩,⟨Z1403,(R Z5145 u14 14),Z1403,Z1403⟩,⟨(R u106 Z2391 106),Z5792,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R u127 Z3166 127),Z6914,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),(R Z4410 u26 26),(R Z7766 u118 118),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨(R u106 Z1756 106),(R Z5254 u84 84),(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R Z2593 u118 118),(R (R (R Z6143 u40 40) u74 74) u104 104),(R Z2593 u118 118),(R Z2593 u118 118)⟩,⟨Z3323,(R (R Z7048 u74 74) u108 108),Z3323,Z3323⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4706,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1918,(R Z5510 u26 26),Z1918,Z1918⟩,⟨(R Z2777 u22 22),(R (R Z6543 u40 40) u104 104),(R Z2777 u22 22),(R Z2777 u22 22)⟩,⟨Z3579,Z7224,Z3579,Z3579⟩⟩⟩,⟨⟨⟨Z153,Z3811,(R (R Z7427 u40 40) u104 104),Z153⟩,⟨Z1247,(R (R Z5058 u14 14) u84 84),Z1247,Z1247⟩,⟨Z2250,Z5712,Z2250,Z2250⟩,⟨(R u127 Z3050 127),(R Z6791 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,(R Z4146 u14 14),Z7648,Z353⟩,⟨(R u30 Z1452 30),(R Z5163 u14 14),(R u30 Z1452 30),(R u30 Z1452 30)⟩,⟨Z2477,Z5857,Z2477,Z2477⟩,⟨(R (R Z3229 u94 94) u118 118),(R Z6966 u108 108),(R (R Z3229 u94 94) u118 118),(R (R Z3229 u94 94) u118 118)⟩⟩,⟨⟨Z669,Z4492,Z7793,Z669⟩,⟨Z1800,(R Z5273 u84 84),Z1800,Z1800⟩,⟨Z2647,(R (R Z6207 u40 40) u104 104),Z2647,Z2647⟩,⟨Z3392,(R Z7098 u74 74),Z3392,Z3392⟩⟩,⟨⟨Z939,(R Z4759 u14 14),Z939,Z939⟩,⟨(R Z1945 u40 40),(R Z5538 u26 26),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2850 127),Z6600,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3633,(R (R Z7258 u40 40) u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3686,(R Z7284 u108 108),(R u65 Z24 65)⟩,⟨(R Z992 u24 24),Z4804,(R Z992 u24 24),(R Z992 u24 24)⟩,⟨(R Z2024 u104 104),(R Z5565 u26 26),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2943 113),(R (R Z6644 u40 40) u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3860,(R (R (R Z7472 u40 40) u104 104) u118 118),(R u65 Z227 65)⟩,⟨Z1323,(R (R Z5103 u14 14) u26 26),Z1323,Z1323⟩,⟨Z2342,Z5742,Z2342,Z2342⟩,⟨Z3096,(R (R Z6865 u40 40) u104 104),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z446 65),(R Z4216 u84 84),Z7682,(R u65 Z446 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5211 u84 84),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2529 113),Z6018,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3262 127),Z7006,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4550,(R (R Z7819 u40 40) u104 104),(R u79 Z745 79)⟩,⟨(R Z1844 u40 40),(R Z5307 u84 84),(R Z1844 u40 40),(R Z1844 u40 40)⟩,⟨Z2685,Z6314,Z2685,Z2685⟩,⟨Z3496,(R (R Z7150 u74 74) u118 118),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3735,(R Z7341 u118 118),(R u1 Z41 1)⟩,⟨(R u88 (R u86 Z1103 86) 88),Z4836,(R u88 (R u86 Z1103 86) 88),(R u88 (R u86 Z1103 86) 88)⟩,⟨(R u106 Z2115 106),Z5600,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6712 u118 118),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u86 Z281 86),Z3934,Z7594,(R u86 Z281 86)⟩,⟨Z1375,(R Z5128 u14 14),Z1375,Z1375⟩,⟨(R u106 Z2379 106),Z5776,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u63 Z3127 63),(R Z6891 u74 74),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4348,(R (R Z7750 u40 40) u104 104),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1712,(R (R Z5234 u26 26) u84 84),Z1712,Z1712⟩,⟨(R u49 Z2546 49),Z6098,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3294 127),(R Z7028 u108 108),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4636,(R (R Z7835 u108 108) u118 118),(R u79 Z786 79)⟩,⟨Z1894,Z5463,Z1894,Z1894⟩,⟨(R u113 Z2743 113),Z6438,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3540,Z7182,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3765,(R (R Z7379 u40 40) u104 104),(R u65 Z115 65)⟩,⟨Z1167,Z4867,Z1167,Z1167⟩,⟨Z2192,Z5640,Z2192,Z2192⟩,⟨(R u106 Z3010 106),(R (R Z6757 u40 40) u104 104),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z309 15),Z4028,(R (R Z7617 u40 40) u104 104),(R u15 Z309 15)⟩,⟨Z1421,(R Z5149 u14 14),Z1421,Z1421⟩,⟨Z2398,Z5805,Z2398,Z2398⟩,⟨Z3194,(R (R Z6925 u40 40) u104 104),Z3194,Z3194⟩⟩,⟨⟨Z618,(R Z4420 u26 26),Z7770,Z618⟩,⟨Z1773,(R Z5259 u84 84),Z1773,Z1773⟩,⟨(R u49 Z2598 49),(R (R Z6164 u74 74) u118 118),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3335,(R (R (R Z7061 u40 40) u74 74) u104 104),Z3335,Z3335⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4716,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1923,(R Z5519 u26 26),Z1923,Z1923⟩,⟨(R u63 Z2808 63),(R Z6562 u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3601,Z7234,Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z164,Z3817,(R (R Z7446 u40 40) u104 104),Z164⟩,⟨Z1262,(R (R Z5062 u14 14) u84 84),Z1262,Z1262⟩,⟨(R (R Z2266 u12 12) u42 42),Z5716,(R (R Z2266 u12 12) u42 42),(R (R Z2266 u12 12) u42 42)⟩,⟨(R u127 Z3061 127),(R (R Z6811 u40 40) u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R Z4156 u14 14),(R (R Z7653 u40 40) u104 104),(R (R Z377 u24 24) u40 40)⟩,⟨Z1493,(R Z5171 u14 14),Z1493,Z1493⟩,⟨(R (R Z2502 u104 104) u108 108),Z5866,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3241 63),Z6974,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z719 u74 74),Z4506,(R (R Z7797 u40 40) u104 104),(R Z719 u74 74)⟩,⟨Z1815,(R Z5279 u84 84),Z1815,Z1815⟩,⟨Z2661,Z6218,Z2661,Z2661⟩,⟨Z3399,(R Z7104 u74 74),Z3399,Z3399⟩⟩,⟨⟨Z961,(R Z4764 u14 14),Z961,Z961⟩,⟨Z1959,(R Z5542 u26 26),Z1959,Z1959⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z6622 u118 118),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,⟨Z3641,(R Z7263 u118 118),Z3641,Z3641⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38273 ok38273)
