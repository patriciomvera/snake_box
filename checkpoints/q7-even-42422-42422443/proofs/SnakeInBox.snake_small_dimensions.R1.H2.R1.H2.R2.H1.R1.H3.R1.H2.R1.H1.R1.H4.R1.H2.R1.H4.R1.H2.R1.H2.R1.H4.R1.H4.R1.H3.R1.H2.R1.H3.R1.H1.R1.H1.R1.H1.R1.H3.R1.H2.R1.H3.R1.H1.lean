import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1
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
private def s36701 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 101166478721066) (lf 57349)) (node (lf 1368103) (lf 13422133272) (lf 1368103) (lf 1368103)) (node (lf 129757137707210) (lf 981890277923356716) (lf 129757137707210) (lf 129757137707210)) (node (lf 1957999) (lf 1004410480452206634) (lf 1957999) (lf 1957999))) (node (node (lf 1812045835) (lf 3482023) (lf 129755526299716) (lf 1812045835)) (node (lf 92487031319405306755432466) (lf 963883575726948376) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726248130400632852) (lf 109963243061300) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712130775) (lf 666607512983797768) (lf 16712130775) (lf 16712130775))) (node (node (lf 12013756563) (lf 1116971880478343184) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719541) (lf 109961632448540) (lf 106115288719541) (lf 106115288719541)) (node (lf 9224371956933029609626) (lf 918839882737614912) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 11140382732) (lf 1007727) (lf 1007727))) (node (node (lf 15944730714125) (lf 900825488254566416) (lf 15944730714125) (lf 15944730714125)) (node (lf 127007486189767) (lf 102260219002920) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 9150666037728258162766) (lf 1892455) (lf 1892455)) (node (lf 3375385) (lf 7305739396888977145876) (lf 3375385) (lf 3375385)))) (node (node (node (lf 1089541) (lf 3244369) (lf 101167015591986) (lf 1089541)) (node (lf 57727112241161) (lf 1116988373152940056) (lf 57727112241161) (lf 57727112241161)) (node (lf 8781650092016033906830) (lf 1135019264605519916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 1004418177973239864) (lf 16040911023) (lf 16040911023))) (node (node (lf 42333143965709) (lf 3219847) (lf 129756868477016) (lf 42333143965709)) (node (lf 64325255864341) (lf 1135043453861691416) (lf 64325255864341) (lf 64325255864341)) (node (lf 135804116164807) (lf 9150666023434607001652) (lf 135804116164807) (lf 135804116164807)) (node (lf 113643749955258445950943320) (lf 91268592222216) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 83418980840616371656237060) (lf 918813493921382416) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 1126004372998078634) (lf 1080949679992766492) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 8389369885) (lf 9150666030031676768320) (lf 8389369885) (lf 8389369885)) (node (lf 1958079) (lf 101162049536012) (lf 1958079) (lf 1958079))) (node (node (lf 120956816408724) (lf 7896125277042280857616) (lf 120956816408724) (lf 120956816408724)) (node (lf 110514207752328) (lf 131954818023464) (lf 110514207752328) (lf 110514207752328)) (node (lf 13282196226605860044900) (lf 122609640030271) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3162407) (lf 7969876226739257507860) (lf 3162407) (lf 3162407)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 118759604551736) (lf 4764803079)) (node (lf 128655344099466) (lf 1080963973643681816) (lf 128655344099466) (lf 128655344099466)) (node (lf 102158438020456222141603906) (lf 1135043453861691436) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 15839518828) (lf 7852679219) (lf 7852679219))) (node (node (lf 9731956875) (lf 13086916632) (lf 8117540277710028996676) (lf 9731956875)) (node (lf 135802102669491) (lf 837755296490553372) (lf 135802102669491) (lf 135802102669491)) (node (lf 66526426865689) (lf 918834385179476022) (lf 66526426865689) (lf 66526426865689)) (node (lf 8255266907) (lf 107761266884616) (lf 8255266907) (lf 8255266907))) (node (node (lf 14429642899) (lf 963849490866208784) (lf 14429642899) (lf 14429642899)) (node (lf 11806492703664705568800) (lf 131948911886376) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827023) (lf 119860189937748) (lf 1827023) (lf 1827023)) (node (lf 17249018097) (lf 107759119400972) (lf 17249018097) (lf 17249018097))) (node (node (lf 1269903) (lf 8855419019271705673744) (lf 1269903) (lf 1269903)) (node (lf 8043708269824413548682) (lf 136347495596072) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040943787) (lf 122609103093772) (lf 16040943787) (lf 16040943787)) (node (lf 3408175) (lf 1062930883705405460) (lf 3408175) (lf 3408175)))) (node (node (node (lf 22541666164743) (lf 3211625) (lf 8707773031077955321912) (lf 22541666164743)) (node (lf 16040452263) (lf 1135012667535654936) (lf 16040452263) (lf 16040452263)) (node (lf 64327672045651) (lf 981880382318870574) (lf 64327672045651) (lf 64327672045651)) (node (lf 112434676557187077582389332) (lf 1004418179181199434) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 9731956873) (lf 131948912214083) (lf 8707836095766389784658) (lf 9731956873)) (node (lf 35737953558569) (lf 7527082315773431414812) (lf 35737953558569) (lf 35737953558569)) (node (lf 12765696388745191374922) (lf 109963645714490) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 114852675792889672658419804) (lf 8117513223126915891208) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 1269787) (lf 810727103401459728) (lf 1269787) (lf 1269787)) (node (lf 11953940561512599404548) (lf 1080962874132037672) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1925351) (lf 1080976068271833164) (lf 1925351) (lf 1925351)) (node (lf 3227913) (lf 129749620686860) (lf 3227913) (lf 3227913))) (node (node (lf 4362346513) (lf 98959536488472) (lf 4362346513) (lf 4362346513)) (node (lf 7315497029) (lf 1080962874132037676) (lf 7315497029) (lf 7315497029)) (node (lf 110016824881924623630434348) (lf 1004400584578973734) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3522871) (lf 11140923430) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 90119) (lf 3342661) (lf 828755796904312874) (lf 90119)) (node (lf 88859811084653856798556166) (lf 117653515894808) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 5302214727) (lf 112163608428588) (lf 5302214727) (lf 5302214727)) (node (lf 7449960527) (lf 1004423674591936554) (lf 7449960527) (lf 7449960527))) (node (node (lf 5033287691) (lf 3195253) (lf 129755660517446) (lf 5033287691)) (node (lf 133603213615283) (lf 117653516222488) (lf 133603213615283) (lf 133603213615283)) (node (lf 65426781003847) (lf 8855355988668131672116) (lf 65426781003847) (lf 65426781003847)) (node (lf 16577781975) (lf 882780298318807048) (lf 16577781975) (lf 16577781975))) (node (node (lf 1220629) (lf 6641530507245635469328) (lf 1220629) (lf 1220629)) (node (lf 105565532897460) (lf 1135017067730141212) (lf 105565532897460) (lf 105565532897460)) (node (lf 6241869901) (lf 8855365002464456196160) (lf 6241869901) (lf 6241869901)) (node (lf 2105591) (lf 1062940778772611084) (lf 2105591) (lf 2105591))) (node (node (lf 51129237020685) (lf 8855301925681393827856) (lf 51129237020685) (lf 51129237020685)) (node (lf 127008023109831) (lf 918839882200645672) (lf 127008023109831) (lf 127008023109831)) (node (lf 7047274535) (lf 1080981565829988436) (lf 7047274535) (lf 7047274535)) (node (lf 3490073) (lf 8707691946493453205524) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1409392645) (lf 3293523) (lf 120958225186866) (lf 1409392645)) (node (lf 10920940896786378440712) (lf 109963242799128) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 647185) (lf 1135020364117164076) (lf 647185) (lf 647185)) (node (lf 62129856946281) (lf 1062972119954849848) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 14764900444) (lf 81000833945388945089052676)) (node (lf 101716973740181) (lf 819740897712603164) (lf 101716973740181) (lf 101716973740181)) (node (lf 9076798002144061571222) (lf 900825490804703286) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 113643749955257345633878072) (lf 93467615510536) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 85771907383428) (lf 981863889644093456) (lf 85771907383428) (lf 85771907383428)) (node (lf 532543) (lf 9150666010240467468316) (lf 532543) (lf 532543)) (node (lf 139103053766861) (lf 963882483865796684) (lf 139103053766861) (lf 139103053766861)) (node (lf 8658067569) (lf 13288128524) (lf 8658067569) (lf 8658067569))) (node (node (lf 221207) (lf 9298077826646756917264) (lf 221207) (lf 221207)) (node (lf 58829979639883) (lf 112155823800360) (lf 58829979639883) (lf 58829979639883)) (node (lf 13282196226605860028456) (lf 1004410478170505224) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3375401) (lf 882786898610257940) (lf 3375401) (lf 3375401)))) (node (node (node (lf 9597689991) (lf 3440993) (lf 12348981304) (lf 9597689991)) (node (lf 1351139264859291660) (lf 109963645501464) (lf 1351139264859291660) (lf 1351139264859291660)) (node (lf 120410953375891) (lf 819750795330633774) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880243) (lf 1004418178778546244) (lf 16577880243) (lf 16577880243))) (node (node (lf 11745222795) (lf 4496654376) (lf 990899677141106756) (lf 11745222795)) (node (lf 135801968418983) (lf 927827290380140572) (lf 135801968418983) (lf 135801968418983)) (node (lf 14564376776) (lf 9150512902146787754038) (lf 14564376776) (lf 14564376776)) (node (lf 16980599003) (lf 118756383326216) (lf 16980599003) (lf 16980599003))) (node (node (lf 963870385950048390) (lf 1134986279256424464) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1153027620231119008) (lf 918829986595848232) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1585337443753328672) (lf 1080981571735781462) (lf 1585337443753328672) (lf 1585337443753328672)) (node (lf 3162371) (lf 972888576092618764) (lf 3162371) (lf 3162371))) (node (node (lf 1826967) (lf 85764859985944) (lf 1826967) (lf 1826967)) (node (lf 1679437) (lf 1117012562409111592) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1004393986301149204) (lf 1941613) (lf 1941613)) (node (lf 3522863) (lf 8707628905994274553894) (lf 3522863) (lf 3522863)))) (node (node (node (lf 9740061023700435124228) (lf 3178861) (lf 972878681561825336) (lf 9740061023700435124228)) (node (lf 16174817455) (lf 117661166649368) (lf 16174817455) (lf 16174817455)) (node (lf 64327135158293) (lf 9150666020136072118318) (lf 64327135158293) (lf 64327135158293)) (node (lf 112434676557187076642734132) (lf 122609103437898) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 3422724115) (lf 783705503086870544) (lf 115456506396754) (lf 3422724115)) (node (lf 66524279136297) (lf 819740899725983772) (lf 66524279136297) (lf 66524279136297)) (node (lf 121510733439179) (lf 927843783457488954) (lf 121510733439179) (lf 121510733439179)) (node (lf 14020102025498824900700) (lf 8707836055084459556872) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 85232590957988797898440714) (lf 9150395787665754980368) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 112713432342661) (lf 864791188308672552) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 8855419052257054507084) (lf 1990851) (lf 1990851)) (node (lf 3244301) (lf 91269397528596) (lf 3244301) (lf 3244301))) (node (node (lf 12953329821) (lf 13422100504) (lf 12953329821) (lf 12953329821)) (node (lf 7315496973) (lf 918834384642424876) (lf 7315496973) (lf 7315496973)) (node (lf 132507057873101) (lf 1004410480183771174) (lf 132507057873101) (lf 132507057873101)) (node (lf 3473723) (lf 7969876236634862157862) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 111062083518506) (lf 1106053)) (node (lf 127005875364007) (lf 810743593928343576) (lf 127005875364007) (lf 127005875364007)) (node (lf 61028197556295) (lf 131954818023468) (lf 61028197556295) (lf 61028197556295)) (node (lf 110620845065368920025317422) (lf 1004411580500721714) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 11476885643) (lf 3252619) (lf 129755928952906) (lf 11476885643)) (node (lf 1089973376620331187) (lf 138546787287064) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 12618104419557713788950) (lf 8855364995867386429492) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2039929) (lf 1062924286097981448) (lf 2039929) (lf 2039929))) (node (node (lf 46731190542357) (lf 702640712344371216) (lf 46731190542357) (lf 46731190542357)) (node (lf 1531963) (lf 8043699236229295472668) (lf 1531963) (lf 1531963)) (node (lf 51133398294557) (lf 981890277923520576) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056439) (lf 11945787404) (lf 2056439) (lf 2056439))) (node (node (lf 10478164980977407000588) (lf 927851484065415184) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8486466154191170060422) (lf 981890277923356712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16577781959) (lf 1117012562409111636) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 111060607123476) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1122437) (lf 3490133) (lf 8707755013380910923826) (lf 1122437)) (node (lf 32438613270539) (lf 1116991671687872536) (lf 32438613270539) (lf 32438613270539)) (node (lf 925713) (lf 136347495596076) (lf 925713) (lf 925713)) (node (lf 8657969261) (lf 14966898758) (lf 8657969261) (lf 8657969261))) (node (node (lf 81000834017453136398098436) (lf 3359103) (lf 7969903274725300846660) (lf 81000834017453136398098436)) (node (lf 1499191) (lf 927827290380107804) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 8855301946572114755638) (lf 5973401685) (lf 5973401685)) (node (lf 140754200477880) (lf 7748434226463977652232) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 98966516703364) (lf 810727101253910544) (lf 98966516703364) (lf 98966516703364)) (node (lf 1581247) (lf 100059182366760) (lf 1581247) (lf 1581247)) (node (lf 138553297944780) (lf 1135019269706186828) (lf 138553297944780) (lf 138553297944780)) (node (lf 1056889) (lf 14764703756) (lf 1056889) (lf 1056889))) (node (node (lf 516111) (lf 8855364976076177129488) (lf 516111) (lf 516111)) (node (lf 120410416455883) (lf 113255335444520) (lf 120410416455883) (lf 120410416455883)) (node (lf 7315742795) (lf 1004423672310235144) (lf 7315742795) (lf 7315742795)) (node (lf 3522857) (lf 945837293393559572) (lf 3522857) (lf 3522857)))) (node (node (node (lf 11208351879) (lf 3539297) (lf 8117450199120411656248) (lf 11208351879)) (node (lf 11142112669538808283150) (lf 1116994970222805016) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 1089988771729391762) (lf 918844286823923758) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 1126035163082014898) (lf 107759924707391) (lf 1126035163082014898) (lf 1126035163082014898))) (node (node (lf 13892968591) (lf 112155823800355) (lf 107759925002308) (lf 13892968591)) (node (lf 9076653869361651925142) (lf 1080949679992438812) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16644776136) (lf 1135007169977679926) (lf 16644776136) (lf 16644776136)) (node (lf 16846250203) (lf 9127755784) (lf 16846250203) (lf 16846250203))) (node (node (lf 48929945329673) (lf 7600842263873569800208) (lf 48929945329673) (lf 48929945329673)) (node (lf 680003) (lf 1116988373152940072) (lf 680003) (lf 680003)) (node (lf 942183) (lf 927853679062138956) (lf 942183) (lf 942183)) (node (lf 3260675) (lf 111058459639820) (lf 3260675) (lf 3260675))) (node (node (lf 1318945) (lf 109961631989784) (lf 1318945) (lf 1318945)) (node (lf 5167996941) (lf 864786790262095916) (lf 5167996941) (lf 5167996941)) (node (lf 68727060930661) (lf 1004410478975811604) (lf 68727060930661) (lf 68727060930661)) (node (lf 3309875) (lf 101166210285606) (lf 3309875) (lf 3309875)))) (node (node (node (lf 79174032212100) (lf 3309933) (lf 101162855235640) (lf 79174032212100)) (node (lf 16107700398) (lf 927853678659469336) (lf 16107700398) (lf 16107700398)) (node (lf 64327403610181) (lf 9150422829054728552500) (lf 64327403610181) (lf 64327403610181)) (node (lf 8121147479) (lf 122609640308818) (lf 8121147479) (lf 8121147479))) (node (node (lf 5570256915) (lf 864770297587499024) (lf 990910673062690904) (lf 5570256915)) (node (lf 66524816023605) (lf 900825489059872796) (lf 66524816023605) (lf 66524816023605)) (node (lf 121510733373595) (lf 9298276008120105762874) (lf 121510733373595) (lf 121510733373595)) (node (lf 140754468946156) (lf 1062924286635638792) (lf 140754468946156) (lf 140754468946156))) (node (node (lf 14698127515) (lf 819734302656217104) (lf 14698127515) (lf 14698127515)) (node (lf 1026930679425286276) (lf 100061195714600) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 7852597349) (lf 9298276018015710412876) (lf 7852597349) (lf 7852597349)) (node (lf 3408145) (lf 7969741118750436147220) (lf 3408145) (lf 3408145))) (node (node (lf 352291) (lf 117653515862040) (lf 352291) (lf 352291)) (node (lf 59929625468941) (lf 918836583665713196) (lf 59929625468941) (lf 59929625468941)) (node (lf 139104396091597) (lf 1004421475300212774) (lf 139104396091597) (lf 139104396091597)) (node (lf 3375425) (lf 945847188998209574) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 129753781469226) (lf 1138823)) (node (lf 126456052375686) (lf 918829986595848216) (lf 126456052375686) (lf 126456052375686)) (node (lf 1071978770998051014) (lf 112155823800364) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 1062972119552196658) (lf 16175194287) (lf 16175194287))) (node (node (lf 15944059559947) (lf 3473785) (lf 129756465823826) (lf 15944059559947)) (node (lf 1482805) (lf 1080983764853276696) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 8855401024664405458996) (lf 119311441748119) (lf 119311441748119)) (node (lf 66528306077785) (lf 7748299118475156291592) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 83418980732527781374738436) (lf 819734300642836496) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 138001260109995) (lf 927827290783072284) (lf 138001260109995) (lf 138001260109995)) (node (lf 8389369941) (lf 8855401031261475225664) (lf 8389369941) (lf 8389369941)) (node (lf 2023663) (lf 891813885987192844) (lf 2023663) (lf 2023663))) (node (node (lf 87971467575444) (lf 1117002668415320080) (lf 87971467575444) (lf 87971467575444)) (node (lf 119310502125705) (lf 112163608428584) (lf 119310502125705) (lf 119310502125705)) (node (lf 66528037642343) (lf 1135043453861691476) (lf 66528037642343) (lf 66528037642343)) (node (lf 3408159) (lf 9932963860) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1613957) (lf 3490135) (lf 107764488110136) (lf 1613957)) (node (lf 102816082649227) (lf 109963377033240) (lf 102816082649227) (lf 102816082649227)) (node (lf 63228026200147) (lf 1080983764853276716) (lf 63228026200147) (lf 63228026200147)) (node (lf 140753663541484) (lf 14967079004) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5301723147) (lf 3506559) (lf 7969939303522319876164) (lf 5301723147)) (node (lf 93696104730989123407855638) (lf 1134992876326158364) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 5973401625) (lf 927851486615552054) (lf 5973401625) (lf 5973401625)) (node (lf 140754200232120) (lf 7231952413996934955016) (lf 140754200232120) (lf 140754200232120))) (node (node (lf 3691192343) (lf 109960826814480) (lf 3691192343) (lf 3691192343)) (node (lf 1581121) (lf 112155286667304) (lf 1581121) (lf 1581121)) (node (lf 1135028616763637916) (lf 1080977173689270350) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 1056833) (lf 909834881834975244) (lf 1056833) (lf 1056833))) (node (node (lf 1319055) (lf 981863889644453904) (lf 1319055) (lf 1319055)) (node (lf 120410282221707) (lf 1135020364117164072) (lf 120410282221707) (lf 120410282221707)) (node (lf 16846266603) (lf 122606686879756) (lf 16846266603) (lf 16846266603)) (node (lf 3457325) (lf 972858891157831700) (lf 3457325) (lf 3457325)))) (node (node (node (lf 13356032135) (lf 3260771) (lf 891813888269008952) (lf 13356032135)) (node (lf 11745452199) (lf 105558753935384) (lf 11745452199) (lf 11745452199)) (node (lf 48933972369477) (lf 8855355985369596788782) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727597867093) (lf 1004421477447696454) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1140973577) (lf 1080977167783411747) (lf 972888577971781706) (lf 1140973577)) (node (lf 35737953558581) (lf 783712102706954268) (lf 35737953558581) (lf 35737953558581)) (node (lf 51133398278171) (lf 9298276005921082507318) (lf 51133398278171) (lf 51133398278171)) (node (lf 2072701) (lf 8707745983091911983112) (lf 2072701) (lf 2072701))) (node (node (lf 84628054252200188107210772) (lf 7084360451406527102992) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1728707) (lf 109963242799144) (lf 1728707) (lf 1728707)) (node (lf 1892581) (lf 9150512914241415659596) (lf 1892581) (lf 1892581)) (node (lf 3326211) (lf 118754235842572) (lf 3326211) (lf 3326211))) (node (node (lf 270365) (lf 1116978477548142616) (lf 270365) (lf 270365)) (node (lf 59929625469003) (lf 963865983540641836) (lf 59929625469003) (lf 59929625469003)) (node (lf 62129722466349) (lf 1004421474092253204) (lf 62129722466349) (lf 62129722466349)) (node (lf 3359031) (lf 107763280150566) (lf 3359031) (lf 3359031)))) (node (node (node (lf 109960827576454) (lf 3375473) (lf 115461874925636) (lf 109960827576454)) (node (lf 1466419) (lf 1080976068271767576) (lf 1466419) (lf 1466419)) (node (lf 51132995510293) (lf 864790090139303988) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986798647) (lf 122610042962008) (lf 7986798647) (lf 7986798647))) (node (node (lf 12013707411) (lf 79170474541072) (lf 120954064535644) (lf 12013707411)) (node (lf 35737953443865) (lf 8855301932278463594524) (lf 35737953443865) (lf 35737953443865)) (node (lf 138003407790235) (lf 1080973874617516096) (lf 138003407790235) (lf 138003407790235)) (node (lf 140754468831452) (lf 945837291111350284) (lf 140754468831452) (lf 140754468831452))) (node (node (lf 14698111115) (lf 7527109330774125920272) (lf 14698111115) (lf 14698111115)) (node (lf 12027736550504854511682) (lf 864793387331960872) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7852564549) (lf 1117005965339295822) (lf 7852564549) (lf 7852564549)) (node (lf 3195157) (lf 93468420816916) (lf 3195157) (lf 3195157))) (node (node (lf 1867956) (lf 138546786926616) (lf 1867956) (lf 1867956)) (node (lf 130306960629957) (lf 918839882200645676) (lf 130306960629957) (lf 130306960629957)) (node (lf 1080994218402152652) (lf 1004400584847409194) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3506497) (lf 1062940778773151782) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 7231952432688632627242) (lf 90117)) (node (lf 30239724216359) (lf 112155286667288) (lf 30239724216359) (lf 30239724216359)) (node (lf 1062970472097464516) (lf 1080969471201902636) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 7584211047) (lf 1004413778987139114) (lf 7584211047) (lf 7584211047))) (node (node (lf 2885787659) (lf 3506545) (lf 13154287684) (lf 2885787659)) (node (lf 102816619602099) (lf 1080977167783411736) (lf 102816619602099) (lf 102816619602099)) (node (lf 102762974726248130400518164) (lf 1080973873812209716) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16712130743) (lf 747672307484426248) (lf 16712130743) (lf 16712130743))) (node (node (lf 14161240211) (lf 1134986279256260624) (lf 14161240211) (lf 14161240211)) (node (lf 136901614297269) (lf 981894680399265820) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224371956382669815962) (lf 8855355995265201438784) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 974959) (lf 882796790993436684) (lf 974959) (lf 974959))) (node (node (lf 51129237069845) (lf 7527136352371890192400) (lf 51129237069845) (lf 51129237069845)) (node (lf 113812943986823) (lf 1080966172666970152) (lf 113812943986823) (lf 113812943986823)) (node (lf 7449944167) (lf 9298239990318203011150) (lf 7449944167) (lf 7449944167)) (node (lf 3408153) (lf 7748461254658811691028) (lf 3408153) (lf 3408153)))) (node (node (node (lf 872488965) (lf 3293521) (lf 107764085456946) (lf 872488965)) (node (lf 57728185999369) (lf 819754091852234776) (lf 57728185999369) (lf 57728185999369)) (node (lf 647245) (lf 113255335444524) (lf 647245) (lf 647245)) (node (lf 16040714415) (lf 972882535221231672) (lf 16040714415) (lf 16040714415))) (node (node (lf 42334217707533) (lf 3375485) (lf 14496464984) (lf 42334217707533)) (node (lf 1387139475112869908) (lf 85764860084252) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 118211661586583) (lf 9298239976024551850036) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950812216) (lf 7969741112153366380552) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 99516339626131) (lf 927820693310341136) (lf 99516339626131) (lf 99516339626131)) (node (lf 1126004372998078618) (lf 1116978477548601372) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 51132995575837) (lf 9298239982621621616704) (lf 51132995575837) (lf 51132995575837)) (node (lf 9445859000902036996286) (lf 1062950674377408524) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 120957017759892) (lf 8043699229632225706000) (lf 120957017759892) (lf 120957017759892)) (node (lf 118760746303624) (lf 136352864600104) (lf 118760746303624) (lf 118760746303624)) (node (lf 13282160193960349040680) (lf 1004384089891045384) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211559) (lf 8117450179329202356244) (lf 3211559) (lf 3211559)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 120958627840056) (lf 2617368583)) (node (lf 1053944579064422538) (lf 1116992771199516696) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 102158438002440724053245970) (lf 810743596075876398) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 8255332435) (lf 1826932) (lf 8255332435) (lf 8255332435))) (node (node (lf 9731956871) (lf 918820090991108124) (lf 972885278631592004) (lf 9731956871)) (node (lf 101717107859607) (lf 864776894657429532) (lf 101717107859607) (lf 101717107859607)) (node (lf 8120901657) (lf 8855355989767643299894) (lf 8120901657) (lf 8120901657)) (node (lf 8255135803) (lf 108860778528776) (lf 8255135803) (lf 8255135803))) (node (node (lf 12282159239) (lf 981863889644126224) (lf 12282159239) (lf 12282159239)) (node (lf 12953526433) (lf 136347495268392) (lf 12953526433) (lf 12953526433)) (node (lf 761945) (lf 131954818023508) (lf 761945) (lf 761945)) (node (lf 17249018049) (lf 1062957271447273484) (lf 17249018049) (lf 17249018049))) (node (node (lf 1564827) (lf 9150666003643397701648) (lf 1564827) (lf 1564827)) (node (lf 8634004080183119200394) (lf 138546787287080) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16846250187) (lf 122610042732556) (lf 16846250187) (lf 16846250187)) (node (lf 3440943) (lf 6789167522324991524902) (lf 3440943) (lf 3440943)))) (node (node (node (lf 22541666164741) (lf 3260777) (lf 8117513249515194957880) (lf 22541666164741)) (node (lf 131403384971407) (lf 112163608428568) (lf 131403384971407) (lf 131403384971407)) (node (lf 51132995624981) (lf 1080959575597416494) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389300) (lf 1004421477716131914) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 10805715081) (lf 702640708586242064) (lf 972892976018292818) (lf 10805715081)) (node (lf 35737953558553) (lf 8855247889082935050268) (lf 35737953558553) (lf 35737953558553)) (node (lf 12765561280206010400794) (lf 981894682412531770) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 14020102025499227619436) (lf 945830696323792904) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 3959660571) (lf 7896017190651223769104) (lf 3959660571) (lf 3959660571)) (node (lf 11953940565910645915652) (lf 1116991671687872552) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1990887) (lf 1117004865827668044) (lf 1990887) (lf 1990887)) (node (lf 3293449) (lf 7785480204) (lf 3293449) (lf 3293449))) (node (node (lf 270353) (lf 100059182333976) (lf 270353) (lf 270353)) (node (lf 5167947789) (lf 1116991671687872556) (lf 5167947789) (lf 5167947789)) (node (lf 110016824868412175078228012) (lf 1004403883113906214) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3359035) (lf 129753513033766) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3162439) (lf 8707691958588081111082) (lf 155655)) (node (lf 88859811120682653817520134) (lf 131948911886360) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5302214671) (lf 113263120072748) (lf 5302214671) (lf 5302214671)) (node (lf 7449960495) (lf 122606955954218) (lf 7449960495) (lf 7449960495))) (node (node (lf 5033517067) (lf 3228021) (lf 13288505414) (lf 5033517067)) (node (lf 133603213631667) (lf 119852807913496) (lf 133603213631667) (lf 133603213631667)) (node (lf 47834326425623) (lf 9150503893848021368884) (lf 47834326425623) (lf 47834326425623)) (node (lf 16577781943) (lf 972852292208394248) (lf 16577781943) (lf 16577781943))) (node (node (lf 15944596496403) (lf 900805697044971536) (lf 15944596496403) (lf 15944596496403)) (node (lf 136351858475188) (lf 7600977378459460927516) (lf 136351858475188) (lf 136351858475188)) (node (lf 8389369947) (lf 9150512907644345892928) (lf 8389369947) (lf 8389369947)) (node (lf 2105583) (lf 828755793682972684) (lf 2105583) (lf 2105583))) (node (node (lf 85837127537679366701088780) (lf 9150449830861283524624) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 8486466157489772093634) (lf 927847081589604392) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 6912794663) (lf 1117010363385823316) (lf 6912794663) (lf 6912794663)) (node (lf 3522841) (lf 828743703081713684) (lf 3522841) (lf 3522841)))) (node (node (node (lf 4630618117) (lf 3342675) (lf 11946229810) (lf 4630618117)) (node (lf 1333122668064743432) (lf 918833285130780696) (lf 1333122668064743432) (lf 1333122668064743432)) (node (lf 7583948817) (lf 117653516222508) (lf 7583948817) (lf 7583948817)) (node (lf 7584211053) (lf 122607895478328) (lf 7584211053) (lf 7584211053))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 15838576744) (lf 81000834017446539126980612)) (node (lf 12148170901) (lf 864776894657396764) (lf 12148170901) (lf 12148170901)) (node (lf 9076798002144061472918) (lf 7527136373262611120182) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 136905775325369) (lf 7231889363602151653384) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 98966516703378) (lf 1080943082922639376) (lf 98966516703378) (lf 98966516703378)) (node (lf 516155) (lf 9298275991627431346204) (lf 516155) (lf 516155)) (node (lf 121510733389981) (lf 981896882375311436) (lf 121510733389981) (lf 121510733389981)) (node (lf 1056893) (lf 13556596748) (lf 1056893) (lf 1056893))) (node (node (lf 221199) (lf 927820693713305616) (lf 221199) (lf 221199)) (node (lf 99739700883462732043010058) (lf 1080976068271767592) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1925227) (lf 1004413776705437704) (lf 1925227) (lf 1925227)) (node (lf 3424553) (lf 7969939277134040809492) (lf 3424553) (lf 3424553)))) (node (node (node (lf 10134560903) (lf 3473761) (lf 7453367412465659838520) (lf 10134560903)) (node (lf 164933992292364) (lf 918836583665713176) (lf 164933992292364) (lf 164933992292364)) (node (lf 133605092909203) (lf 9150404811357684154414) (lf 133605092909203) (lf 133605092909203)) (node (lf 16846315731) (lf 1004421477313478724) (lf 16846315731) (lf 16846315731))) (node (node (lf 13892706443) (lf 112155286667299) (lf 8707854102468317904964) (lf 13892706443)) (node (lf 135801968320663) (lf 85767544471580) (lf 135801968320663) (lf 135801968320663)) (node (lf 16644776150) (lf 9298086854736732602422) (lf 16644776150) (lf 16644776150)) (node (lf 16980598971) (lf 120955406614536) (lf 16980598971) (lf 16980598971))) (node (node (lf 13745439023113) (lf 6641611572038928285712) (lf 13745439023113) (lf 13745439023113)) (node (lf 565315) (lf 927837185984806952) (lf 565315) (lf 565315)) (node (lf 843877) (lf 1117010368754810966) (lf 843877) (lf 843877)) (node (lf 3187075) (lf 990902974870536204) (lf 3187075) (lf 3187075))) (node (node (lf 1564815) (lf 783712100156669976) (lf 1564815) (lf 1564815)) (node (lf 5167996997) (lf 1117024657037197352) (lf 5167996997) (lf 5167996997)) (node (lf 68727060930667) (lf 1004396185324437524) (lf 68727060930667) (lf 68727060930667)) (node (lf 3162419) (lf 765703203903062054) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9740061028098481635332) (lf 3195245) (lf 8707836081472738623544) (lf 9740061028098481635332)) (node (lf 16174669969) (lf 131954818023448) (lf 16174669969) (lf 16174669969)) (node (lf 51133264076869) (lf 7084369478396991160372) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023543) (lf 1004421478253002834) (lf 2023543) (lf 2023543))) (node (node (lf 5570207763) (lf 810727101253746704) (lf 1062964968565866578) (lf 5570207763)) (node (lf 66524279136281) (lf 9150404801462079504412) (lf 66524279136281) (lf 66524279136281)) (node (lf 138003542139091) (lf 9150512904345811009594) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067180253) (lf 972852294088065032) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 10537361555) (lf 9297969740255699828752) (lf 10537361555) (lf 10537361555)) (node (lf 1026932878649893058) (lf 109963377033256) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 1089999768121016514) (lf 9298140910026889052236) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293453) (lf 7231871355800711905300) (lf 3293453) (lf 3293453))) (node (node (lf 12953329809) (lf 112155286634520) (lf 12953329809) (lf 12953329809)) (node (lf 59929625468997) (lf 100061195714604) (lf 59929625468997) (lf 59929625468997)) (node (lf 139104127639757) (lf 1004411579695415334) (lf 139104127639757) (lf 139104127639757)) (node (lf 3506491) (lf 882796793409601574) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 118758665027626) (lf 1138821)) (node (lf 100067236438150) (lf 819750793317302296) (lf 100067236438150) (lf 100067236438150)) (node (lf 12322920480632667160590) (lf 136352864600108) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 16175194347) (lf 1004413779524010034) (lf 16175194347) (lf 16175194347))) (node (node (lf 13624369291) (lf 3375481) (lf 13556940874) (lf 13624369291)) (node (lf 1089971177462849682) (lf 1080981565829988376) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 12618104419557713690646) (lf 9150512901047276126260) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 66528440393833) (lf 74774575415304) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 46732801155093) (lf 8855139796094808195088) (lf 46732801155093) (lf 46732801155093)) (node (lf 11585104751532957909018) (lf 8855355975473992138780) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 51133398229021) (lf 1080969471202066496) (lf 51133398229021) (lf 51133398229021)) (node (lf 2056431) (lf 1062947375842476044) (lf 2056431) (lf 2056431))) (node (node (lf 10478164982626875768844) (lf 109960827142160) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 8486466157489704943750) (lf 1080969471201902632) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16577781927) (lf 1135026961187029076) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 115458653700116) (lf 3490077) (lf 3490077)))) (node (node (node (lf 13221568645) (lf 3359063) (lf 8707773027779420438578) (lf 13221568645)) (node (lf 58827831877675) (lf 1135006070465789976) (lf 58827831877675) (lf 58827831877675)) (node (lf 1513271052682756112) (lf 138546787287084) (lf 1513271052682756112) (lf 1513271052682756112)) (node (lf 13577380161132323242088) (lf 14966931530) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1171471) (lf 3383707) (lf 8117477227315245695044) (lf 1171471)) (node (lf 31339772796967) (lf 85767544438812) (lf 31339772796967) (lf 31339772796967)) (node (lf 66526426882133) (lf 9150449851752004452406) (lf 66526426882133) (lf 66526426882133)) (node (lf 1153058410315055288) (lf 8707664918298619166728) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1237015) (lf 819734300642869264) (lf 1237015) (lf 1237015)) (node (lf 1564859) (lf 102258474057768) (lf 1564859) (lf 1564859)) (node (lf 121510666272924) (lf 113263120121934) (lf 121510666272924) (lf 121510666272924)) (node (lf 8658034753) (lf 851980) (lf 8658034753) (lf 8658034753))) (node (node (lf 10551816850932691550222) (lf 9150512881256066826256) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 129206509478091) (lf 981897974504865832) (lf 129206509478091) (lf 129206509478091)) (node (lf 7315742763) (lf 1062972116733624328) (lf 7315742763) (lf 7315742763)) (node (lf 3162411) (lf 8117540251321749930004) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13355835527) (lf 3162467) (lf 882806689014251576) (lf 13355835527)) (node (lf 11142328850567594852390) (lf 109964048203800) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 1089990970752647314) (lf 109962840408110) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 68727597867123) (lf 122608700784708) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7600842263877932630150) (lf 112155823800387) (lf 1062957271984472132) (lf 7600842263877932630150)) (node (lf 9076653869361651826838) (lf 1116978477548273692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1794139) (lf 9298140897932261146678) (lf 1794139) (lf 1794139)) (node (lf 16846250171) (lf 7748515291257270468616) (lf 16846250171) (lf 16846250171))) (node (node (lf 48932092846101) (lf 783705505637187600) (lf 48932092846101) (lf 48932092846101)) (node (lf 1614019) (lf 819754091852234792) (lf 1614019) (lf 1614019)) (node (lf 942187) (lf 7896134317226884448332) (lf 942187) (lf 942187)) (node (lf 3285391) (lf 1062964968028782604) (lf 3285391) (lf 3285391))) (node (node (lf 2214830105) (lf 918820090991050776) (lf 2214830105) (lf 2214830105)) (node (lf 51132458688581) (lf 109962840096812) (lf 51132458688581) (lf 51132458688581)) (node (lf 62129722662957) (lf 1004411578487455764) (lf 62129722662957) (lf 62129722662957)) (node (lf 3326259) (lf 7231952430489609371686) (lf 3326259) (lf 3326259)))) (node (node (node (lf 900799099506311300) (lf 3342701) (lf 1062950674914705464) (lf 900799099506311300)) (node (lf 16107552912) (lf 112155823800344) (lf 16107552912) (lf 16107552912)) (node (lf 48933972254741) (lf 900825490670485556) (lf 48933972254741) (lf 48933972254741)) (node (lf 8121147447) (lf 1004423677678944344) (lf 8121147447) (lf 8121147447))) (node (node (lf 5570453523) (lf 109960826650640) (lf 1062968266563846232) (lf 5570453523)) (node (lf 31339638497305) (lf 7527136358968959959068) (lf 31339638497305) (lf 31339638497305)) (node (lf 138003407855819) (lf 918844288031883328) (lf 138003407855819) (lf 138003407855819)) (node (lf 140754468946140) (lf 828743699054886924) (lf 140754468946140) (lf 140754468946140))) (node (node (lf 12550627475) (lf 8855256889685120040976) (lf 12550627475) (lf 12550627475)) (node (lf 1026932878448541828) (lf 1080963973643681832) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7047258181) (lf 963883575726997582) (lf 7047258181) (lf 7047258181)) (node (lf 3440913) (lf 747678908983590932) (lf 3440913) (lf 3440913))) (node (node (lf 417827) (lf 119852807553048) (lf 417827) (lf 417827)) (node (lf 121509793849541) (lf 1080966172666970156) (lf 121509793849541) (lf 121509793849541)) (node (lf 139104127590605) (lf 1004423674323501094) (lf 139104127590605) (lf 139104127590605)) (node (lf 3408193) (lf 972868785957175334) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 11409457194) (lf 1204359)) (node (lf 1035927981531652230) (lf 95663149137944) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 999912930287337614) (lf 963882476215304236) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 122607492825138) (lf 16040943823) (lf 16040943823))) (node (node (lf 24740152582155) (lf 3506553) (lf 14093811794) (lf 24740152582155)) (node (lf 31339638579221) (lf 1117012562409111576) (lf 31339638579221) (lf 31339638579221)) (node (lf 135804250415303) (lf 9150548929844295155764) (lf 135804250415303) (lf 135804250415303)) (node (lf 66528306077753) (lf 8117233999950018412552) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 83418980840616371656237074) (lf 837748699420753936) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 138001260109979) (lf 8855364982673246896156) (lf 138001260109979) (lf 138001260109979)) (node (lf 6241820701) (lf 9150548936441364922432) (lf 6241820701) (lf 6241820701)) (node (lf 2023647) (lf 909828284765110284) (lf 2023647) (lf 2023647))) (node (node (lf 990879889489084564) (lf 1135017066924834832) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 119310502109321) (lf 113263120072744) (lf 119310502109321) (lf 119310502109321)) (node (lf 66527500754985) (lf 9298276025712291807322) (lf 66527500754985) (lf 66527500754985)) (node (lf 3440927) (lf 129752305074196) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1105927) (lf 3359067) (lf 108863999754296) (lf 1105927)) (node (lf 102266259726474) (lf 918834384642424856) (lf 102266259726474) (lf 102266259726474)) (node (lf 63228026216531) (lf 1135026961187029036) (lf 63228026216531) (lf 63228026216531)) (node (lf 1990771) (lf 852031) (lf 1990771) (lf 1990771))) (node (node (lf 3154239495) (lf 3539327) (lf 8117513256112264724548) (lf 3154239495)) (node (lf 93696104730989123407757334) (lf 783712100156801052) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 66526426882073) (lf 1080973873946427446) (lf 66526426882073) (lf 66526426882073)) (node (lf 2056315) (lf 7969822176946659196936) (lf 2056315) (lf 2056315))) (node (node (lf 5838675991) (lf 918813493921415184) (lf 5838675991) (lf 5838675991)) (node (lf 1441187619047669792) (lf 113254932512808) (lf 1441187619047669792) (lf 1441187619047669792)) (node (lf 138553297830044) (lf 1117005970708299854) (lf 138553297830044) (lf 138553297830044)) (node (lf 17249050873) (lf 945863679390810124) (lf 17249050873) (lf 17249050873))) (node (node (lf 1564833) (lf 1080943082922999824) (lf 1564833) (lf 1564833)) (node (lf 129207314800843) (lf 117653516222504) (lf 129207314800843) (lf 129207314800843)) (node (lf 15906726091) (lf 105015708942348) (lf 15906726091) (lf 15906726091)) (node (lf 3506477) (lf 8707854076080038838292) (lf 3506477) (lf 3506477)))) (node (node (node (lf 7305658333200028598407) (lf 3309923) (lf 8707755016679445807160) (lf 7305658333200028598407)) (node (lf 11745452175) (lf 963875879145439256) (lf 11745452175) (lf 11745452175)) (node (lf 64327403610195) (lf 9150503890549486485550) (lf 64327403610195) (lf 64327403610195)) (node (lf 68727597867061) (lf 1004423676470984774) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 18143082815497) (lf 117653516222499) (lf 8707854105766852788298) (lf 18143082815497)) (node (lf 31339772813353) (lf 9150368772665060474908) (lf 31339772813353) (lf 31339772813353)) (node (lf 67626206978123) (lf 900825491073138746) (lf 67626206978123) (lf 67626206978123)) (node (lf 68727732084845) (lf 882780301540491272) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 84628054252196339615170568) (lf 900818891184701456) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1613893) (lf 918833285130780712) (lf 1613893) (lf 1613893)) (node (lf 1925349) (lf 9298086866831360507980) (lf 1925349) (lf 1925349)) (node (lf 3350935) (lf 1062968266563715084) (lf 3350935) (lf 3350935))) (node (node (lf 2214797329) (lf 1134992876326060056) (lf 2214797329) (lf 2214797329)) (node (lf 51132458688525) (lf 1080959575597105196) (lf 51132458688525) (lf 51132458688525)) (node (lf 68726792233005) (lf 1004423673115541524) (lf 68726792233005) (lf 68726792233005)) (node (lf 3424567) (lf 115459861659686) (lf 3424567) (lf 3424567)))) (node (node (node (lf 109960827576452) (lf 3408241) (lf 118760409858116) (lf 109960827576452)) (node (lf 32439284441139) (lf 1117004865827602456) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327672045589) (lf 8855301945472603127860) (lf 64327672045589) (lf 64327672045589)) (node (lf 7986667575) (lf 1062972122370768988) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161191059) (lf 963849490866044944) (lf 1062970466124005468) (lf 14161191059)) (node (lf 66524816023593) (lf 9150449837458353291292) (lf 66524816023593) (lf 66524816023593)) (node (lf 9224371956933029675210) (lf 1117002671636545600) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056891) (lf 972858889278226444) (lf 1056891) (lf 1056891))) (node (node (lf 14698373275) (lf 7600896307069098344464) (lf 14698373275) (lf 14698373275)) (node (lf 12027736546106338197510) (lf 109963645501480) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906676933) (lf 1135020364117213262) (lf 15906676933) (lf 15906676933)) (node (lf 3277077) (lf 97866467393556) (lf 3277077) (lf 3277077))) (node (node (lf 1867908) (lf 98959536521240) (lf 1867908) (lf 1867908)) (node (lf 1062970472097464516) (lf 927847081589604396) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1135039063399416012) (lf 860288695306485802) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3522881) (lf 1062940779310055462) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 7453313361573549899818) (lf 155653)) (node (lf 56628540137479) (lf 113254932512792) (lf 56628540137479) (lf 56628540137479)) (node (lf 129757137707204) (lf 1116998268757737516) (lf 129757137707204) (lf 129757137707204)) (node (lf 7584211023) (lf 1004418177033715754) (lf 7584211023) (lf 7584211023))) (node (node (lf 5033271307) (lf 3539313) (lf 118760544075846) (lf 5033271307)) (node (lf 100617462112403) (lf 1117005965339246616) (lf 100617462112403) (lf 100617462112403)) (node (lf 1761367) (lf 1117002670831239220) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 828737101985054728) (lf 16577880279) (lf 16577880279))) (node (node (lf 14161436819) (lf 702640709391581200) (lf 14161436819) (lf 14161436819)) (node (lf 136902151184567) (lf 1080973872201596956) (lf 136902151184567) (lf 136902151184567)) (node (lf 1810525) (lf 9150503900445091135552) (lf 1810525) (lf 1810525)) (node (lf 14093889000144529899582) (lf 909818389160312844) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 18143888187405) (lf 7600923328666862616592) (lf 18143888187405) (lf 18143888187405)) (node (lf 127008023060679) (lf 1116994970222805032) (lf 127008023060679) (lf 127008023060679)) (node (lf 7986815079) (lf 9298276019115222040654) (lf 7986815079) (lf 7986815079)) (node (lf 3424537) (lf 7969822183543728963604) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1409359877) (lf 3162451) (lf 115460666966066) (lf 1409359877)) (node (lf 1333096278779019272) (lf 837768490630152216) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 7583948877) (lf 1080977167783411756) (lf 7583948877) (lf 7583948877)) (node (lf 8855513644349823500462) (lf 1004421476508172344) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 24740957888517) (lf 3391869) (lf 14764802140) (lf 24740957888517)) (node (lf 1387172460663054386) (lf 783712100156768284) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 9076798002144061571270) (lf 9298276004821570879540) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 113643491687329514818043960) (lf 747672311913824264) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 99516339626117) (lf 79170474672144) (lf 99516339626117) (lf 99516339626117)) (node (lf 1126004372998013082) (lf 1134992876326518812) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 68725718556701) (lf 927853686846767180) (lf 68725718556701) (lf 68725718556701)) (node (lf 2105473) (lf 101162854842380) (lf 2105473) (lf 2105473))) (node (node (lf 270363) (lf 8855355968876922372112) (lf 270363) (lf 270363)) (node (lf 118760746287240) (lf 138551887888424) (lf 118760746287240) (lf 118760746287240)) (node (lf 13282196222757368004648) (lf 9127321608) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3309863) (lf 882786897804951572) (lf 3309863) (lf 3309863)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 12348883000) (lf 4764852231)) (node (lf 59926403964941) (lf 1135007169977434136) (lf 59926403964941) (lf 59926403964941)) (node (lf 102158438020455122562727954) (lf 9150395804158429397038) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 7718199347) (lf 1004411581708681284) (lf 7718199347) (lf 7718199347))) (node (node (lf 11745239183) (lf 918820090991370268) (lf 8707836088069808390212) (lf 11745239183)) (node (lf 135802102669479) (lf 109961632120860) (lf 135802102669479) (lf 135802102669479)) (node (lf 136903762043081) (lf 9150503894947532996662) (lf 136903762043081) (lf 136903762043081)) (node (lf 16980599027) (lf 111059801817096) (lf 16980599027) (lf 16980599027))) (node (node (lf 14429642887) (lf 1080943082922672144) (lf 14429642887) (lf 14429642887)) (node (lf 17248559289) (lf 138546786959400) (lf 17248559289) (lf 17248559289)) (node (lf 1056861) (lf 136352864600148) (lf 1056861) (lf 1056861)) (node (lf 17248952513) (lf 107759924707340) (lf 17248952513) (lf 17248952513))) (node (node (lf 1826971) (lf 9298239956233342550032) (lf 1826971) (lf 1826971)) (node (lf 8634058123378647646346) (lf 1117010363385823272) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16846250155) (lf 129757338238988) (lf 16846250155) (lf 16846250155)) (node (lf 3457327) (lf 93469628776486) (lf 3457327) (lf 3457327)))) (node (node (node (lf 22541666230281) (lf 3309929) (lf 8707809059874974351416) (lf 22541666230281)) (node (lf 8781505959233624260750) (lf 113263120072728) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327135158341) (lf 1116988373153251374) (lf 64327135158341) (lf 64327135158341)) (node (lf 112434528969722038816768052) (lf 1004423676739420234) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 87970662170760) (lf 79167521751056) (lf 990907373722501202) (lf 87970662170760)) (node (lf 66524816023607) (lf 9150395794262824747036) (lf 66524816023607) (lf 66524816023607)) (node (lf 12765696388745191374874) (lf 918836584202731578) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 14020102025499227619420) (lf 8117540244724680163336) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 6107144219) (lf 8043591143241168617488) (lf 6107144219) (lf 6107144219)) (node (lf 97926681115943859833552900) (lf 1135006070465789992) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 1135019264605585484) (lf 1990891) (lf 1990891)) (node (lf 3326217) (lf 129750157590540) (lf 3326217) (lf 3326217))) (node (node (lf 532513) (lf 102258474024984) (lf 532513) (lf 532513)) (node (lf 7315628109) (lf 864791188308672556) (lf 7315628109) (lf 7315628109)) (node (lf 110016824881924623227781164) (lf 12819152934) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3391803) (lf 11141021734) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155659) (lf 3211591) (lf 107763548586026) (lf 155659)) (node (lf 88859811120685952352403462) (lf 136347495268376) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7449731143) (lf 13422460972) (lf 7449731143) (lf 7449731143)) (node (lf 7449927727) (lf 1004403883919212594) (lf 7449927727) (lf 7449927727))) (node (node (lf 11476787339) (lf 3277173) (lf 120959835799626) (lf 11476787339)) (node (lf 133603213598867) (lf 131948912214040) (lf 133603213598867) (lf 133603213598867)) (node (lf 12618104419557713788998) (lf 9298077846437966217268) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 16577650871) (lf 990866690986311688) (lf 16577650871) (lf 16577650871))) (node (node (lf 15944596496389) (lf 7526974222785304559632) (lf 15944596496389) (lf 15944596496389)) (node (lf 136352328261814) (lf 918820091528314908) (lf 136352328261814) (lf 136352328261814)) (node (lf 6241869853) (lf 9298086860234290741312) (lf 6241869853) (lf 6241869853)) (node (lf 2105567) (lf 11408850956) (lf 2105567) (lf 2105567))) (node (node (lf 10478164982626875818004) (lf 9298023783451228373008) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 7896134315035445444742) (lf 105558753935400) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16040911047) (lf 1135024762163740756) (lf 16040911047) (lf 16040911047)) (node (lf 3326235) (lf 107762072190996) (lf 3326235) (lf 3326235)))) (node (node (node (lf 4630683653) (lf 3391829) (lf 129754318340146) (lf 4630683653)) (node (lf 1400875) (lf 98961684070424) (lf 1400875) (lf 1400875)) (node (lf 925773) (lf 119852807913516) (lf 925773) (lf 925773)) (node (lf 7584211049) (lf 13153894463) (lf 7584211049) (lf 7584211049))) (node (node (lf 81000834017453136398098442) (lf 3506557) (lf 950376) (lf 81000834017453136398098442)) (node (lf 12416622741) (lf 109961632088092) (lf 12416622741) (lf 12416622741)) (node (lf 9076798001593970114710) (lf 7600923349557583544374) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 141303956054201) (lf 7969759126551875895304) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 98966046916740) (lf 1116971880478474256) (lf 98966046916740) (lf 98966046916740)) (node (lf 516151) (lf 95660598984744) (lf 516151) (lf 516151)) (node (lf 139103053766813) (lf 1080976074177642572) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658067521) (lf 14093533196) (lf 8658067521) (lf 8658067521))) (node (node (lf 516123) (lf 7896134284241535614992) (lf 516123) (lf 516123)) (node (lf 99740291179273090748661770) (lf 1117004865827602472) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7449976939) (lf 1004418174752014344) (lf 7449976939) (lf 7449976939)) (node (lf 3457321) (lf 8117513229723985657876) (lf 3457321) (lf 3457321)))) (node (node (node (lf 11208302727) (lf 3490145) (lf 7748515317645549535288) (lf 11208302727)) (node (lf 1433647) (lf 102260219002904) (lf 1433647) (lf 1433647)) (node (lf 1089990970954113218) (lf 837765193840148526) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16846315699) (lf 1004423676336767044) (lf 16846315699) (lf 16846315699))) (node (node (lf 11745222791) (lf 112155286855724) (lf 990899677946413124) (lf 11745222791)) (node (lf 7010591510958326464662) (lf 963856087935975452) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354006221000) (lf 1080963973643927606) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315739) (lf 9127657480) (lf 16846315739) (lf 16846315739))) (node (node (lf 18143619751945) (lf 900815592649768976) (lf 18143619751945) (lf 18143619751945)) (node (lf 581699) (lf 95663149137960) (lf 581699) (lf 581699)) (node (lf 876645) (lf 1117024662405972080) (lf 876645) (lf 876645)) (node (lf 3219847) (lf 111057654333452) (lf 3219847) (lf 3219847))) (node (node (lf 1826959) (lf 837755296490422296) (lf 1826959) (lf 1826959)) (node (lf 6241755211) (lf 1135039055815114792) (lf 6241755211) (lf 6241755211)) (node (lf 62129722712109) (lf 9932627988) (lf 62129722712109) (lf 62129722712109)) (node (lf 3195187) (lf 97867675353126) (lf 3195187) (lf 3195187)))) (node (node (node (lf 110510650499207) (lf 3244397) (lf 990893080876646456) (lf 110510650499207)) (node (lf 16174817425) (lf 136352864600088) (lf 16174817425) (lf 16174817425)) (node (lf 64327672078421) (lf 9150404814656219037748) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147507) (lf 1004423677276291154) (lf 8121147507) (lf 8121147507))) (node (node (lf 3422740499) (lf 819734300642705424) (lf 990910672257384536) (lf 3422740499)) (node (lf 35737953542185) (lf 8855274910680699322396) (lf 35737953542185) (lf 35737953542185)) (node (lf 121510733439131) (lf 1080966172667183162) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653533) (lf 8707854069482969071624) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361547) (lf 900819990696345616) (lf 10537361547) (lf 10537361547)) (node (lf 918844288368394372) (lf 918834384642424872) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1876069) (lf 9150666036628746534988) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 7305658332095684329492) (lf 3326221) (lf 3326221))) (node (node (lf 105563922071696) (lf 113254932480024) (lf 105563922071696) (lf 105563922071696)) (node (lf 51132458639373) (lf 1080963973643681836) (lf 51132458639373) (lf 51132458639373)) (node (lf 139104396091621) (lf 1004413778718703654) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522875) (lf 8707745999584586399782) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 120957688315946) (lf 1204357)) (node (lf 126456052433063) (lf 837765192095219736) (lf 126456052433063) (lf 126456052433063)) (node (lf 131405532717255) (lf 138551887888428) (lf 131405532717255) (lf 131405532717255)) (node (lf 16175194343) (lf 1004418177570586674) (lf 16175194343) (lf 16175194343))) (node (node (lf 13624500363) (lf 3424633) (lf 120960372670546) (lf 13624500363)) (node (lf 1089973376486105234) (lf 1117010363385823256) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 119311441748167) (lf 1080962874132299828) (lf 119311441748167) (lf 119311441748167)) (node (lf 66528440295481) (lf 81372987424776) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 46732801187861) (lf 79167790317584) (lf 46732801187861) (lf 46732801187861)) (node (lf 11585104751532957843482) (lf 9150503880653881835548) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 68725718605853) (lf 1116998268757901376) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 12348489740) (lf 2056415) (lf 2056415))) (node (node (lf 121506572230805) (lf 981894679593959440) (lf 121506572230805) (lf 121506572230805)) (node (lf 119310502125765) (lf 1116998268757737512) (lf 119310502125765) (lf 119310502125765)) (node (lf 15503777959) (lf 1117024657037197396) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 118757188632596) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1220741) (lf 3408215) (lf 8707809056576439468082) (lf 1220741)) (node (lf 90068884478223274941366282) (lf 837769590141796376) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1728595) (lf 1080981565829988396) (lf 1728595) (lf 1728595)) (node (lf 16175194349) (lf 14966997074) (lf 16175194349) (lf 16175194349))) (node (node (lf 3154255887) (lf 3408255) (lf 8707773037675025088580) (lf 3154255887)) (node (lf 93694038668630720082395158) (lf 1080949679992406044) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 48934106603545) (lf 9298023804341949300790) (lf 48934106603545) (lf 48934106603545)) (node (lf 136905708208312) (lf 801715508247674888) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 1677910035) (lf 837748699420786704) (lf 1677910035) (lf 1677910035)) (node (lf 1564855) (lf 105557411594280) (lf 1564855) (lf 1564855)) (node (lf 138553297944732) (lf 963883583377424462) (lf 138553297944732) (lf 138553297944732)) (node (lf 1056881) (lf 15838576652) (lf 1056881) (lf 1056881))) (node (node (lf 1319067) (lf 9298086833846011674640) (lf 1319067) (lf 1319067)) (node (lf 113813212455051) (lf 1080977167783411752) (lf 113813212455051) (lf 113813212455051)) (node (lf 7181262891) (lf 122604674252808) (lf 7181262891) (lf 7181262891)) (node (lf 3375405) (lf 972858890352525332) (lf 3375405) (lf 3375405)))) (node (node (node (lf 11208417415) (lf 3195235) (lf 8707746009480191049784) (lf 11208417415)) (node (lf 11142328850567594852366) (lf 918839882200645656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 8929206034056095482002) (lf 7600977388355065577518) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528306159701) (lf 1004413780866187334) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1187857) (lf 1135019264605519907) (lf 1062958371496099910) (lf 1187857)) (node (lf 9076653868811560468630) (lf 1134992876326191132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 51133398278219) (lf 9150666024534118629430) (lf 51133398278219) (lf 51133398278219)) (node (lf 16846119099) (lf 7969876220142187741192) (lf 16846119099) (lf 16846119099))) (node (node (lf 48932092846089) (lf 6715425569931664982032) (lf 48932092846089) (lf 48932092846089)) (node (lf 1630403) (lf 837768490630152232) (lf 1630403) (lf 1630403)) (node (lf 876579) (lf 8043708269816829296716) (lf 876579) (lf 876579)) (node (lf 3293443) (lf 115456506216460) (lf 3293443) (lf 3293443))) (node (node (lf 2214830097) (lf 85767544340504) (lf 2214830097) (lf 2214830097)) (node (lf 59928551710789) (lf 918829986595848236) (lf 59928551710789) (lf 59928551710789)) (node (lf 68727060930637) (lf 1004413777510744084) (lf 68727060930637) (lf 68727060930637)) (node (lf 3375413) (lf 7969822193439333613606) (lf 3375413) (lf 3375413)))) (node (node (node (lf 900799099506311300) (lf 3211631) (lf 108864805060676) (lf 900799099506311300)) (node (lf 131954281660560) (lf 963882476215304216) (lf 131954281660560) (lf 131954281660560)) (node (lf 64327403610133) (lf 7527136372163099492404) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986896983) (lf 1062972122102333528) (lf 7986896983) (lf 7986896983))) (node (node (lf 10134659219) (lf 918813493921251344) (lf 118755041280088) (lf 10134659219)) (node (lf 66524279119913) (lf 7600923335263932383260) (lf 66524279119913) (lf 66524279119913)) (node (lf 120410684874907) (lf 927851487286640704) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606910172) (lf 9932275724) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 14698111123) (lf 9150404794865009737744) (lf 14698111123) (lf 14698111123)) (node (lf 1630279) (lf 1116992771199516712) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 981897974504915022) (lf 7852630117) (lf 7852630117)) (node (lf 3457297) (lf 8707610881700160389140) (lf 3457297) (lf 3457297))) (node (node (lf 15369412741) (lf 131948911853592) (lf 15369412741) (lf 15369412741)) (node (lf 130305886871749) (lf 1116994970222805036) (lf 130305886871749) (lf 130305886871749)) (node (lf 9298240007368016167116) (lf 1062972118746890278) (lf 9298240007368016167116) (lf 9298240007368016167116)) (node (lf 3440961) (lf 8707836071577133973542) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204363) (lf 3490127) (lf 882798992432857130) (lf 1204363)) (node (lf 31338833174537) (lf 963865983540641816) (lf 31338833174537) (lf 31338833174537)) (node (lf 1071978770998050958) (lf 1080976068271767596) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 1004411580903374904) (lf 16040943791) (lf 16040943791))) (node (node (lf 24740957888523) (lf 3539321) (lf 120960775323736) (lf 24740957888523)) (node (lf 64325255864371) (lf 1117024657037197336) (lf 64325255864371) (lf 64325255864371)) (node (lf 119311441649815) (lf 8855419039062914973748) (lf 119311441649815) (lf 119311441649815)) (node (lf 66528305946681) (lf 666607519426314248) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 83418980840614172431630340) (lf 864770297587630096) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 138001260044443) (lf 963856087936303132) (lf 138001260044443) (lf 138001260044443)) (node (lf 8389369933) (lf 8855419045659984740416) (lf 8389369933) (lf 8389369933)) (node (lf 2023615) (lf 972878680487821324) (lf 2023615) (lf 2023615))) (node (node (lf 990879889489084564) (lf 7600977371862391160848) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 118760746303684) (lf 13422460968) (lf 118760746303684) (lf 118760746303684)) (node (lf 66527500738601) (lf 9298276037806919712880) (lf 66527500738601) (lf 66527500738601)) (node (lf 3490079) (lf 9933062164) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 111063023042616) (lf 1006706695)) (node (lf 128655344124075) (lf 927841584031383576) (lf 128655344124075) (lf 128655344124075)) (node (lf 50033618214931) (lf 1117024657037197356) (lf 50033618214931) (lf 50033618214931)) (node (lf 7986913395) (lf 1826920) (lf 7986913395) (lf 7986913395))) (node (node (lf 5301723143) (lf 810727101253836816) (lf 945863680867319876) (lf 5301723143)) (node (lf 101717107957927) (lf 810733698323677212) (lf 101717107957927) (lf 101717107957927)) (node (lf 8120901717) (lf 1117002670965456950) (lf 8120901717) (lf 8120901717)) (node (lf 8389615707) (lf 8117396129536604045320) (lf 8389615707) (lf 8389615707))) (node (node (lf 5838921751) (lf 927820693310373904) (lf 5838921751) (lf 5838921751)) (node (lf 11806492703664705568800) (lf 5637505064) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1827035) (lf 1135020369217814606) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 972885277557686284) (lf 17249050865) (lf 17249050865))) (node (node (lf 1826977) (lf 1116971880478834704) (lf 1826977) (lf 1826977)) (node (lf 120410416439435) (lf 119852807913512) (lf 120410416439435) (lf 120410416439435)) (node (lf 15906726059) (lf 1826828) (lf 15906726059) (lf 15906726059)) (node (lf 3522861) (lf 990873289667346452) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1122313) (lf 3342691) (lf 8117477220718175928376) (lf 1122313)) (node (lf 16040452267) (lf 1080969471201902616) (lf 16040452267) (lf 16040452267)) (node (lf 48933972369429) (lf 927837186387722286) (lf 48933972369429) (lf 48933972369429)) (node (lf 66528305913909) (lf 1062972120894373958) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 1140957193) (lf 117653516222531) (lf 1062960570519355466) (lf 1140957193)) (node (lf 31339772813337) (lf 7084360458003596869660) (lf 31339772813337) (lf 31339772813337)) (node (lf 51133398212635) (lf 9150449853951027707962) (lf 51133398212635) (lf 51133398212635)) (node (lf 70926889558125) (lf 909801899304763400) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 84628054252200188107210760) (lf 7527082309176361648144) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 11953940565911115702338) (lf 927840484519739432) (lf 11953940565911115702338) (lf 11953940565911115702338)) (node (lf 1990885) (lf 963882476215369804) (lf 1990885) (lf 1990885)) (node (lf 3178761) (lf 1062970465587003404) (lf 3178761) (lf 3178761))) (node (node (lf 4362346521) (lf 2953117720) (lf 4362346521) (lf 4362346521)) (node (lf 59928551710733) (lf 864790088797028396) (lf 59928551710733) (lf 59928551710733)) (node (lf 110016824881924623630630988) (lf 1062972117538930708) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3473719) (lf 118758396592166) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1138699) (lf 3441009) (lf 120959433146436) (lf 1138699)) (node (lf 92487031319406406334308386) (lf 1135019264605519896) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 64327135043605) (lf 9150449850652492824628) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130803) (lf 122610311397468) (lf 16712130803) (lf 16712130803))) (node (node (lf 12013723795) (lf 981863889643962384) (lf 129750157590632) (lf 12013723795)) (node (lf 66524816023577) (lf 918844285615964188) (lf 66524816023577) (lf 66524816023577)) (node (lf 8191345281055680184474) (lf 1135017070146060352) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056887) (lf 81371645247500) (lf 1056887) (lf 1056887))) (node (node (lf 8043618171440365453450) (lf 837748701165731856) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12027736550504384708614) (lf 918836583665713192) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941733) (lf 8855401038958056620110) (lf 1941733) (lf 1941733)) (node (lf 3293461) (lf 101165002326036) (lf 3293461) (lf 3293461))) (node (node (lf 15302295684) (lf 100059182366744) (lf 15302295684) (lf 15302295684)) (node (lf 120960038027460) (lf 105558753935404) (lf 120960038027460) (lf 120960038027460)) (node (lf 1135037413930598604) (lf 1004403883382341674) (lf 1135037413930598604) (lf 1135037413930598604)) (node (lf 3547567) (lf 97867943788586) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 548869) (lf 3293509) (lf 7969822195638356869162) (lf 548869)) (node (lf 88858040197222780681601030) (lf 5637505048) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1695823) (lf 1135012667535654956) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 1004421475568648234) (lf 7584210991) (lf 7584210991))) (node (node (lf 2885804043) (lf 3178869) (lf 13288407110) (lf 2885804043)) (node (lf 133602945179827) (lf 1135020364117164056) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106587207) (lf 918833285667848244) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577880247) (lf 9126903816) (lf 16577880247) (lf 16577880247))) (node (node (lf 7748434236364146507923) (lf 702640709660016656) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 136902151184565) (lf 1117002669220626460) (lf 136902151184565) (lf 136902151184565)) (node (lf 6241869909) (lf 927847081992372288) (lf 6241869909) (lf 6241869909)) (node (lf 2105595) (lf 91266444738572) (lf 2105595) (lf 2105595))) (node (node (lf 51129505521677) (lf 864770298930003984) (lf 51129505521677) (lf 51129505521677)) (node (lf 118210990497927) (lf 109964048203816) (lf 118210990497927) (lf 118210990497927)) (node (lf 7047274567) (lf 981902372551442516) (lf 7047274567) (lf 7047274567)) (node (lf 3473689) (lf 8117396136133673811988) (lf 3473689) (lf 3473689)))) (node (node (node (lf 4630585349) (lf 3277139) (lf 118759201898546) (lf 4630585349)) (node (lf 1333122668064743462) (lf 864790088797028376) (lf 1333122668064743462) (lf 1333122668064743462)) (node (lf 925775) (lf 1117005965339246636) (lf 925775) (lf 925775)) (node (lf 1974385) (lf 1062954527768805432) (lf 1974385) (lf 1974385))) (node (node (lf 42334217805837) (lf 3416479) (lf 129757136912476) (lf 42334217805837)) (node (lf 12416622771) (lf 810733698323644444) (lf 12416622771) (lf 12416622771)) (node (lf 8191327264458147414166) (lf 9150422830154240180278) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 113643749955258445145505848) (lf 6789167505832317108232) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 810733704834072708) (lf 963849490866176016) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9224227823600260169882) (lf 9298140883638609985564) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718491165) (lf 112163608494156) (lf 68725718491165) (lf 68725718491165)) (node (lf 8658067577) (lf 13153894412) (lf 8658067577) (lf 8658067577))) (node (node (lf 270359) (lf 9150503874056812068880) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 927853678659469352) (lf 1663051) (lf 1663051)) (node (lf 13282196226605860044840) (lf 14966390792) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326247) (lf 8707745989688981749780) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4765048839) (lf 3408225) (lf 129754720993336) (lf 4765048839)) (node (lf 164933992292394) (lf 864793387331960856) (lf 164933992292394) (lf 164933992292394)) (node (lf 133605361377491) (lf 900819992709611566) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880275) (lf 1004413780731969604) (lf 16577880275) (lf 16577880275))) (node (node (lf 13892722831) (lf 2953117731) (lf 972885279436898372) (lf 13892722831)) (node (lf 100617327796375) (lf 918820090991181852) (lf 100617327796375) (lf 100617327796375)) (node (lf 136354006221000) (lf 9298077847537477845046) (lf 136354006221000) (lf 136354006221000)) (node (lf 16980599019) (lf 115457848393736) (lf 16980599019) (lf 16980599019))) (node (node (lf 14429905047) (lf 1116971880478507024) (lf 14429905047) (lf 14429905047)) (node (lf 17248559265) (lf 109962840096808) (lf 17248559265) (lf 17248559265)) (node (lf 761889) (lf 138551887888468) (lf 761889) (lf 761889)) (node (lf 1157563659344281792) (lf 108859436351500) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1237135) (lf 85764591550488) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 1080983764853276712) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 15772246187) (lf 14966226956) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 7231889380094826070054) (lf 3506479) (lf 3506479)))) (node (node (node (lf 9739988966106397196292) (lf 3342697) (lf 945857084602859576) (lf 9739988966106397196292)) (node (lf 12953444497) (lf 13422460952) (lf 12953444497) (lf 12953444497)) (node (lf 46734814781461) (lf 1135002771931168814) (lf 46734814781461) (lf 46734814781461)) (node (lf 112434676543674628493180980) (lf 1062972121162809418) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1204243) (lf 79167790186512) (lf 990907374527807570) (lf 1204243)) (node (lf 31339772715033) (lf 7527091322972686172188) (lf 31339772715033) (lf 31339772715033)) (node (lf 12765696388745191309338) (lf 9150503897146556252218) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 14020102025499227553884) (lf 972852293282758664) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 6107389979) (lf 8855247882485865283600) (lf 6107389979) (lf 6107389979)) (node (lf 125907840344261) (lf 837769590141796392) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925315) (lf 8855401037858544992332) (lf 1925315) (lf 1925315)) (node (lf 3178765) (lf 6789149498030877360148) (lf 3178765) (lf 3178765))) (node (node (lf 10805813393) (lf 105557411561496) (lf 10805813393) (lf 10805813393)) (node (lf 6241755149) (lf 109963377033260) (lf 6241755149) (lf 6241755149)) (node (lf 139104396091627) (lf 14966636582) (lf 139104396091627) (lf 139104396091627)) (node (lf 3440955) (lf 7748515307749944885286) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227975) (lf 108863060230186) (lf 77978150488493595035746308)) (node (lf 100617059360903) (lf 138546786959384) (lf 100617059360903) (lf 100617059360903)) (node (lf 5302181903) (lf 117661166649388) (lf 5302181903) (lf 5302181903)) (node (lf 7449731119) (lf 14966734898) (lf 7449731119) (lf 7449731119))) (node (node (lf 13624270987) (lf 3309941) (lf 13556842570) (lf 13624270987)) (node (lf 837769598330101906) (lf 136347495596056) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 12617969311018801217558) (lf 927840484922605620) (lf 12617969311018801217558) (lf 12617969311018801217558)) (node (lf 9150697582724241866934) (lf 74773770108936) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 29139004497941) (lf 7600761199080276983824) (lf 29139004497941) (lf 29139004497941)) (node (lf 136352328261812) (lf 7896125283639350624284) (lf 136352328261812) (lf 136352328261812)) (node (lf 68725718605909) (lf 963875879145603136) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105535) (lf 828760191729549324) (lf 2105535) (lf 2105535))) (node (node (lf 10478164982626875817996) (lf 918844284810657808) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 8486430125394151096454) (lf 963875879145439272) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040911015) (lf 1080983764853276756) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 108861583835156) (lf 3375389) (lf 3375389)))) (node (node (node (lf 10000343173) (lf 3424597) (lf 11946328114) (lf 10000343173)) (node (lf 32438747504683) (lf 1080962874132037656) (lf 32438747504683) (lf 32438747504683)) (node (lf 630801) (lf 131948912214060) (lf 630801) (lf 630801)) (node (lf 7584194665) (lf 14966882372) (lf 7584194665) (lf 7584194665))) (node (node (lf 81000834017453136196747268) (lf 3539325) (lf 15838642284) (lf 81000834017453136196747268)) (node (lf 101167217918100) (lf 918820090991149084) (lf 101167217918100) (lf 101167217918100)) (node (lf 1777753) (lf 864791189650931766) (lf 1777753) (lf 1777753)) (node (lf 140754200477912) (lf 97865662087176) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 810733704834072708) (lf 1134986279256391696) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 516143) (lf 98959536521256) (lf 516143) (lf 516143)) (node (lf 139103053652125) (lf 1117004871196672076) (lf 139103053652125) (lf 139103053652125)) (node (lf 8658034801) (lf 14496235532) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 8043708236831480463376) (lf 188431) (lf 188431)) (node (lf 99740291233316286277107722) (lf 1135019264605519912) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8255283307) (lf 1004421473286946824) (lf 8255283307) (lf 8255283307)) (node (lf 3506473) (lf 945837292588253204) (lf 3506473) (lf 3506473)))) (node (node (node (lf 13355786375) (lf 3514795) (lf 7969876246530466807864) (lf 13355786375)) (node (lf 61026049777679) (lf 1080966172666970136) (lf 61026049777679) (lf 61026049777679)) (node (lf 981902380672499858) (lf 864786791604420654) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16309182643) (lf 1062972120760156228) (lf 16309182643) (lf 16309182643))) (node (node (lf 13892706439) (lf 1116999922052169780) (lf 1062957271447568452) (lf 13892706439)) (node (lf 9076653869361651925158) (lf 981870486713892892) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136354006221000) (lf 1116992771199762486) (lf 136354006221000) (lf 136354006221000)) (node (lf 16846315707) (lf 129751499767816) (lf 16846315707) (lf 16846315707))) (node (node (lf 31337759285257) (lf 7527055287578597376016) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 1080959575597105192) (lf 614467) (lf 614467)) (node (lf 876647) (lf 1135039060915486832) (lf 876647) (lf 876647)) (node (lf 3227907) (lf 1062960569982205964) (lf 3227907) (lf 3227907))) (node (node (lf 8191210140627507527822) (lf 864776894657298456) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 7315497035) (lf 1135043453861691432) (lf 7315497035) (lf 7315497035)) (node (lf 68726792478765) (lf 14966489108) (lf 68726792478765) (lf 68726792478765)) (node (lf 3277107) (lf 8707664934791293583398) (lf 3277107) (lf 3277107)))) (node (node (node (lf 110510650499205) (lf 3260781) (lf 1062950674377801784) (lf 110510650499205)) (node (lf 12886327440) (lf 138551887888408) (lf 12886327440) (lf 12886327440)) (node (lf 51133264076821) (lf 9297978767246163886132) (lf 51133264076821) (lf 51133264076821)) (node (lf 8121147495) (lf 1062972121699680338) (lf 8121147495) (lf 8121147495))) (node (node (lf 3422773267) (lf 837748699420622864) (lf 8707854113463434182744) (lf 3422773267)) (node (lf 35737953542169) (lf 9150422815860589019164) (lf 35737953542169) (lf 35737953542169)) (node (lf 138003542139083) (lf 9150666026733141884986) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606910172) (lf 990866692597579784) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 12550643867) (lf 7527091316375616405520) (lf 12550643867) (lf 12550643867)) (node (lf 8412634141899923931268) (lf 927841584031383592) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7315726437) (lf 9298239989218691383372) (lf 7315726437) (lf 7315726437)) (node (lf 3375377) (lf 7748380189865518874644) (lf 3375377) (lf 3375377))) (node (node (lf 319523) (lf 5637472280) (lf 319523) (lf 319523)) (node (lf 59928551661581) (lf 1116992771199516716) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057823949) (lf 1004418176765280294) (lf 132507057823949) (lf 132507057823949)) (node (lf 3350935) (lf 882796794214907942) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 11409358890) (lf 1597573)) (node (lf 126455515504774) (lf 109962840096792) (lf 126455515504774) (lf 126455515504774)) (node (lf 113813078204559) (lf 927853678659469356) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194319) (lf 1004423675128807474) (lf 16175194319) (lf 16175194319))) (node (node (lf 909820593553129611) (lf 3449251) (lf 14093713490) (lf 909820593553129611)) (node (lf 1089973376620322962) (lf 1135024762163740696) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 135804250415315) (lf 1116991671688134708) (lf 135804250415315) (lf 135804250415315)) (node (lf 70926621122665) (lf 7231790284410349322248) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 83417800140907063963435012) (lf 810727101253877776) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 102816351084699) (lf 9298077833243826683932) (lf 102816351084699) (lf 102816351084699)) (node (lf 6241820749) (lf 1135012667535818816) (lf 6241820749) (lf 6241820749)) (node (lf 2056383) (lf 882806686598234124) (lf 2056383) (lf 2056383))) (node (node (lf 121506840682645) (lf 1080973871396290576) (lf 121506840682645) (lf 121506840682645)) (node (lf 110514274869385) (lf 1135012667535654952) (lf 110514274869385) (lf 110514274869385)) (node (lf 1108016365720617126) (lf 1135039055815114836) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3359007) (lf 120956211920916) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 1062947375842918450) (lf 13221666949)) (node (lf 90068884532266470469812234) (lf 864791188308672536) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 50033618231379) (lf 1117010363385823276) (lf 50033618231379) (lf 50033618231379)) (node (lf 17248952557) (lf 14496235583) (lf 17248952557) (lf 17248952557))) (node (node (lf 5301739535) (lf 3441023) (lf 909834884653596740) (lf 5301739535)) (node (lf 93696104730989123407855654) (lf 1116978477548240924) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8120901719) (lf 918844287360794678) (lf 8120901719) (lf 8120901719)) (node (lf 1153058410315055288) (lf 101164197019656) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 1677910023) (lf 864770297587662864) (lf 1677910023) (lf 1677910023)) (node (lf 1564847) (lf 13422133288) (lf 1564847) (lf 1564847)) (node (lf 1135028616763637916) (lf 981897981886939214) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8657969217) (lf 950284) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319063) (lf 963849490866536464) (lf 1319063) (lf 1319063)) (node (lf 129207314784459) (lf 1117005965339246632) (lf 129207314784459) (lf 129207314784459)) (node (lf 16040960235) (lf 122605478772748) (lf 16040960235) (lf 16040960235)) (node (lf 3391789) (lf 8707836061681529323540) (lf 3391789) (lf 3391789)))) (node (node (node (lf 13355901063) (lf 3228003) (lf 882806689819557944) (lf 13355901063)) (node (lf 11142328850567594819598) (lf 927847081589604376) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 51133264076883) (lf 918829987132964910) (lf 51133264076883) (lf 51133264076883)) (node (lf 68727597867109) (lf 1004418178912763974) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 9346855575561) (lf 113255335444547) (lf 8707836091368343273546) (lf 9346855575561)) (node (lf 1515577) (lf 7527055294175667142684) (lf 1515577) (lf 1515577)) (node (lf 67626206978131) (lf 9298239977124063477814) (lf 67626206978131) (lf 67626206978131)) (node (lf 9298289549712696230074) (lf 8117450172732132589576) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 84628054144109948558278664) (lf 6862999522521609830416) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1663171) (lf 864790088797028392) (lf 1663171) (lf 1663171)) (node (lf 106994141370981130044981282) (lf 8855365009061525962828) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 990910671452045324) (lf 3318163) (lf 3318163))) (node (node (lf 4362346525) (lf 1080949679992307736) (lf 4362346525) (lf 4362346525)) (node (lf 42336231399437) (lf 95663149137964) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 1004418175557320724) (lf 68727060930605) (lf 68727060930605)) (node (lf 3424565) (lf 8707691956389057855526) (lf 3424565) (lf 3424565)))) (node (node (node (lf 109960357789828) (lf 3285391) (lf 111063828348996) (lf 109960357789828)) (node (lf 16107700368) (lf 981896874993221656) (lf 16107700368) (lf 16107700368)) (node (lf 64327672045637) (lf 7600923348458071916596) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986798679) (lf 118755041148991) (lf 7986798679) (lf 7986798679))) (node (node (lf 10403094675) (lf 927820693310210064) (lf 1062968267100749912) (lf 10403094675)) (node (lf 66524279119897) (lf 864776895999770652) (lf 66524279119897) (lf 66524279119897)) (node (lf 138003407855771) (lf 109964048367680) (lf 138003407855771) (lf 138003407855771)) (node (lf 139105000063196) (lf 882786895388639244) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 12550627467) (lf 900822189719633936) (lf 12550627467) (lf 12550627467)) (node (lf 47834057990151) (lf 1135007169977434152) (lf 47834057990151) (lf 47834057990151)) (node (lf 7315693637) (lf 1080977167783460942) (lf 7315693637) (lf 7315693637)) (node (lf 3178773) (lf 747678909788897300) (lf 3178773) (lf 3178773))) (node (node (lf 1474692) (lf 136347495235608) (lf 1474692) (lf 1474692)) (node (lf 130306960629963) (lf 109964048203820) (lf 130306960629963) (lf 130306960629963)) (node (lf 1135039063399416036) (lf 122606687518758) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3473729) (lf 972868786762481702) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 873778601320824964) (lf 3211601) (lf 972870984980430890) (lf 873778601320824964)) (node (lf 57728185999399) (lf 1080959575597105176) (lf 57728185999399) (lf 57728185999399)) (node (lf 1071978770998018190) (lf 1117004865827602476) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 1004413779926663224) (lf 16040911055) (lf 16040911055))) (node (node (lf 24740957921293) (lf 3187075) (lf 14496366680) (lf 24740957921293)) (node (lf 64324987412501) (lf 1135039055815114776) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415255) (lf 9150566944242804670516) (lf 135804250415255) (lf 135804250415255)) (node (lf 66527500640313) (lf 6789149491433807593480) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 83418980840616371454885892) (lf 109960826781712) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 855786745484361882) (lf 981870486714220572) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 6241755165) (lf 9150566950839874437184) (lf 6241755165) (lf 6241755165)) (node (lf 1958111) (lf 990893079265738764) (lf 1958111) (lf 1958111))) (node (node (lf 120957017759898) (lf 918813494458548240) (lf 120957017759898) (lf 120957017759898)) (node (lf 972888033719779464) (lf 119860189937704) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 66528037642281) (lf 122609103093823) (lf 66528037642281) (lf 66528037642281)) (node (lf 3522847) (lf 7748515297854340235284) (lf 3522847) (lf 3522847)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 115461069619256) (lf 2617319431)) (node (lf 128654538793098) (lf 100061195714584) (lf 128654538793098) (lf 128654538793098)) (node (lf 63228026183699) (lf 1135039055815114796) (lf 63228026183699) (lf 63228026183699)) (node (lf 7852679251) (lf 15838576703) (lf 7852679251) (lf 7852679251))) (node (node (lf 5301985295) (lf 810727102260609040) (lf 945863681672626244) (lf 5301985295)) (node (lf 101717107957911) (lf 819740897712635932) (lf 101717107957911) (lf 101717107957911)) (node (lf 5973385241) (lf 7600977392753112088630) (lf 5973385241) (lf 5973385241)) (node (lf 8389615675) (lf 8707691939896383438856) (lf 8389615675) (lf 8389615675))) (node (node (lf 12282159251) (lf 79170474704912) (lf 12282159251) (lf 12282159251)) (node (lf 1441222253865320480) (lf 117653515894824) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 1827031) (lf 117661166649428) (lf 1827031) (lf 1827031)) (node (lf 17249050817) (lf 990899676335603724) (lf 17249050817) (lf 17249050817))) (node (node (lf 1269911) (lf 1134986279256752144) (lf 1269911) (lf 1269911)) (node (lf 8634058124478226456770) (lf 131948912214056) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943819) (lf 122608834625548) (lf 16040943819) (lf 16040943819)) (node (lf 3359023) (lf 81371645935636) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13745036271623) (lf 3178857) (lf 909828286778523704) (lf 13745036271623)) (node (lf 11745419407) (lf 1116998268757737496) (lf 11745419407) (lf 11745419407)) (node (lf 51132995625029) (lf 963865983540953134) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727329169461) (lf 122608835002438) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10035172900632860393480) (lf 131948912214051) (lf 8117540285406610391122) (lf 10035172900632860393480)) (node (lf 66524279136309) (lf 900818891990007836) (lf 66524279136309) (lf 66524279136309)) (node (lf 67626072694811) (lf 918844287629230138) (lf 67626072694811) (lf 67626072694811)) (node (lf 68727329366109) (lf 7969939270536971042824) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 84628054252200188107194376) (lf 7600869285471334072336) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11953868503918561476612) (lf 98961684070440) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1876163) (lf 981896874993287244) (lf 1876163) (lf 1876163)) (node (lf 3211529) (lf 120954064437260) (lf 3211529) (lf 3211529))) (node (node (lf 270361) (lf 95660598951960) (lf 270361) (lf 270361)) (node (lf 6241755205) (lf 98961684070444) (lf 6241755205) (lf 6241755205)) (node (lf 110016382146554406048989228) (lf 122605479559188) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3506487) (lf 120957419880486) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1006739467) (lf 3457393) (lf 13154189380) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 113255335444504) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632900) (lf 918844287226576948) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16712130791) (lf 129757338304620) (lf 16712130791) (lf 16712130791))) (node (node (lf 14161207443) (lf 1080943082922508304) (lf 14161207443) (lf 14161207443)) (node (lf 66524279021593) (lf 927851484870721564) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956933029675162) (lf 7600977398250670227520) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 828753594659684364) (lf 1007735) (lf 1007735))) (node (node (lf 1286173) (lf 8855274904083629555728) (lf 1286173) (lf 1286173)) (node (lf 118211393167559) (lf 927843783054671912) (lf 118211393167559) (lf 118211393167559)) (node (lf 1876165) (lf 8855419053356566134862) (lf 1876165) (lf 1876165)) (node (lf 3326229) (lf 7231952420594004721684) (lf 3326229) (lf 3326229))) (node (node (lf 15302295684) (lf 105557411594264) (lf 15302295684) (lf 15302295684)) (node (lf 129756131049668) (lf 963875879145439276) (lf 129756131049668) (lf 129756131049668)) (node (lf 1135039063399366860) (lf 14966669354) (lf 1135039063399366860) (lf 1135039063399366860)) (node (lf 3178821) (lf 7748434245155675324458) (lf 3178821) (lf 3178821)))))))
set_option maxRecDepth 524288 in
private def p36701 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x490c21b883b107a22cc4538845106a46cc923c1a70921491639884bd0a3648dc0ec8851031a1e563fe8794a437079490d524382ce1b0c920c43709c948fe365832086e300cc1b8523d8c2a184c2b5523b82d6007a91cc849112b225c44a523783b2146c2a45235a46a48dc4f382e513c548de17e82eb16d148d617f82e905f628da68ecd1d1a2548ce0eb921a9a3b346421b8d1ca4633a5474381891d9548be0178070a45b0f541f78f50a37715fc8dd522b8f961ffa914cfa9218e117485f52279f7a433423390e6a4230d2c016811d237e0d8a228c64f08a132ce6599210a44b14fc344838509553fc67bb8ff108ce3fba911cddf1ce2119c72952219f3a426c233908288a30414228521f97822a3c03289bca43b2e8c53680651331486e39c854922ea445a90cc165086e138a90bc3570b8e15aa191c33306454856018804d00e10dce1f98372996732cc17c82e316e932ce5ca82e71965484e01c8372a423290c4fb82e114bd483e07d8452a41b00bc094920b803601c2904c53f0995481e14b801f047205dc1925205809a0862901c53d0a7e1132900c5930b1e1c8a13fc1f304fd47fe1ac80fb08a147f63658322a2d71cf48b551fb8e7e0d228fcc35908a147de51c82e114a547d62be81faa3e7161c02085a500d647c6432876390861d8a8f7c02f00ed47b6169814300ed44ee7a384091ea11efe89d87bea3d702d412b51e983ce14bc8f2432586660c928f3c3330d960c928f2c16f033d478e2e3809504814786393865b0dc9477e0f7803f041947762b985a4a3b7188430e856a86bf0d2c1af51d983e2020c11b51d7931e2bf404f8c08a38f09148e34f4b93b2240404f8a0c9df73bec0aa81511de53bee78e814f1df50f667a583d91e7e0f547ae43d99e960f641e98f42a3ab15cc1b143d987b23d2e7a78f4b07d63ce28e9c5b303e2020c8ae8237222744c43b34c6da226474c8ea8c6b05fa31b28eac2e305d631f28e9d1131462288c1728a26a3a300d409351cf8e521b928e6c3db07ae432a8e5c02b239315dc1b251c787de15dc2d9834b03e2020c01582370f660d92403c843100d47162bf803903f91df6421877ca3870bfc33251c186960fb40c4914322ce46fe404877f8fde1dfa8dec7130e0e15f431c51bb807207ea770cee11dde119476b51b987d60fb474851b78ac2158c36b511d8b2a44728dac115031946ce25e8548a36314344f951af8e7e1bd219fc72b0652079419f51ad8e5a0cf28d5c34b07c215dc1b0515d810645723bbc7cb0eed46a68be873b0e45469e1aa85410a7e0e4a8d2c15108ea04723e5c89f0f95468e15691a1806a07f28cfc0c701c94676082845485730cb415c519b804e0d8403391998ebe20028cbc4b1097229ca1a0c329068146560138360a3270d5402980d10725464602c918f84c2085a8c6c2bd2239462e25884b9152146260b8816d0781461e2188427133946163f8918391661efa8c0c1bb039603928bfc8470f23229c3c851718ce645c28bec6c70d8a15aa8bdc5bf0c4945e6364852d0de92f664a0826717b145de0b284e6883b1504068841ca2eb1fe4426c84f109945ce19682e1068307941a05171865a080c3038257035e0aea8b7c6c302ce0c4a8b6c3330da645ae3098722a2d314f419986d50e45068e3278105052506860d081b5034545562ab91550bc5459e14f847d01d2047a655c2f905ce32aa8b2c58b008e0df23afc8a10ebd14e60bf84d30db214e235cc6cb0e451ad635c87090d69458e39e86eea2c320cc4598780a2bf1b7c1f885e2a2bb008c1f480dd0155456e3a587fea2b316cc1229144a2af155c8aac869113e214a8a9c5b3048a177a8a8c80310db2244436514f8c4e09ca8a6c55b047d451e31785a28f67451c3d9514b87de3c723a9c753111a199a8a4c68d028e0b4240ac815228f227c3ff51458c5e177a8a1c579005a11f41b2514188d203ac08f513f8d1a051c254513d83b206cc2a48797116621123bdc8770ef5179609d867102ba1a9c098c789109e226a095c6c909fd01ee0988015025501e603d801100f1001e1e780068bc30d5c89e454d8bca15342f0513d8b8e02541e151338da60c8207bc0f701ea073a896c5a50f4344cc3d0441d8c46107237cc5410c4610821b6c35306d91bde37b87070df1001e003800322591e9e2a0841c8eb71d6c3d348139086204a89dc8b310f144e644f881490170d4c1b9474b8e96202a89bc3530afe0dca89ac80b2267227c42f5131913e1eca406c80d102d209e3a988268003001c000912f8b0e0dea430c3f906e51d363a688608f9f1d4c3e7480d8e9a2032896c5b1075944ae15681f6a2530d4c1b847a391421e8a40dc57f0afa433a3abc7571035449e44f87a0a24b15fc7a0512390961dd644087748bff05040a2801e8bf717fc2ad85faa243050c09f801ea23f1b240b884fea23b016410c511b8a7a0ec420e41b1836206ac35f83150dce44663f188b31145445e194833ea22b027c06f5113a226445417b82df146d44568898cb305ba297a889c2f105b20bbc5215111897e12f42588a94a21f06dc0df819ea0bb443c82883d720b9443e1ed83ed209544360b681710789442e0dc81c1033d442623b845f20cd441e8838f3507da429a883c3ef07d63cc2882c70f0e0e05bc1915103a08a18bc82351018862263a87fc42f132d) (ReplayFast.packedGroup 6 0x325c20c88ad06fe1fbc9218c9aa59704ec0ae52c98e5a445a963c57d03f14b160b88500a58716541c852c18382039295fc1650a2a1af427352bd8fde22b295dc3b10a014ae625f8a30a56f0ed404b52b587621072946c87923061f8c946825483631afc37381b11146460c12a52b3876205ec36a8500a563076429081650d7a1b9c456884d0fde152427384b9074e326c957c37f08354ab6088818ca5570dfc20f8719095521060ab878b8f162102954c1d7254f1cdc88b52a580ca28c2951c6190c714a8639c9116a53f1074139529d806207fa94dd17f031d4a660639278a52f058c0c752958a36325a949c7fb11094a463a487fe833704240cd528f8f121fe2946c1ab06294a2e0b286bd2481220e4268882a513183c12b52878d7a1392942c87710b94a0e2a486e7250321dc423524b900e1e6a924c40507fe0ec429a51d3a3a6326a91ac857108948a60b88c9ea3db023404a87a6a3d7012402581cea3ab1d543cd51d38962325a8e6c1b310b5472e30b841ea39315e493751c190ea155a8d9c6170c7146b61bf84aaa34b1af48bb519b806207da8cac72b22e714842a447ed8fda21428b8c1050c9e0a528b5c6e50aea1b9a8b3c6712491457e19a91eca2bb0d2c8cd512f85d245c22f2c4bb0bc944567f49228996700948d248bb8e6246ca45cc57522bd22de0ea9114916b14f492548b387ba4732458c24523a5229e1f791ca914b009c8ea43738d8e45aa1abc35706e5228619791ea913f48d46594897865246b2448c34b239122361a59194910300b48e0484f848a4572421c34d225d20fe39c91728ffb00b48b34255865e095211bc1f1046d08d60f8823486f30d341bc437d869a0df215dc32d0575082e0f7820a841307bc104420783de081a106c1ef0419095e197825684a30cbc12843ad869e0eb215bc32d056d0ad619682b484a70cbc129428183e60a0213ec1f304f90cf6194833c86770ca419d436186960d821aec34b06b90d961a5836488870d44221437b869a0dea220c35108811e5e3fe87968ff71ff43fd47ed8ffa1fb23f0c7fd0fc11f263fe87c88f7b1ff43de47b18ffa1ec23c5c7fd0f1506ce42781b29063213c4184793909e1e4a40ec84f10391fbe427883e8f13213c3c441698fde05a2007c7ef001d1db63f7876c8ecb1fbc3b247d38fde1f4a3aac8430ea9208e42188228ed7210c3b54829908620a243fc88110fd1f1644087c48f7322043dc47ad91021eb2417c897105d1f5e44b87d6906f225c41b4877914e229241ec8a7107920b6453882c8fcb229c3f247b7914e1eda42bc8b310ad1d664598758907722cc41d4833916620ca3f1c8b30fc51f6645987d890eb21dc44648219122208240cc89110311da644887688c232284308481f9142207a3cfc89f0f3d1d2644f8748904b227c412470591761c1242ec8b50e09216e45c870490b322dc382485791621c12308c8750c21155e42c855690ab215c2ab485390aa155a3cfc8530aad1e7642e85568f37216c2ab41b38f3a06ca3cbc79f03651e363cd81b28eb31e5c0d941698f1a05a2007c759001d1d563aa800e8ea31d44007474f8e9e003a3a4c749001d49fe01b880a86270cac189431586560c521d5c34f07550ebe1a783ae888b0d44222486186a6218292dc1e524b548fe199923e86e30d4c1b8412b8a7a04aa8fdc33123f5484e1a99212a3fb0ccc8fe520f86b2483a8c6c595231949f639c8340a3130d5c8c4519d8c9e46728a1c34b228545be195916ea2cb0d348b25133866644ca88fc52d223d49ee01a912a84cb0cdc13244218a8210821b7c35306dd13ee29e84fa86d70d4c1b543c786ae0f1a1e0c35707810efe1ab83be8837150420d44198a82106220fc541083d0b3e19a82ce85a70cd416942d5866a0b52226c35908990c9e199832686430ccc190431f86660c7a22ac35908a9113e1ac844e87230d541c844ad8a7e12b2255c53f095512a629f84a8859b0cd416642d1866a0b421c9c35507250e3e1aa838e87170d541c5438d86aa0e321e1c35707850f161ab83c488a70d6422944a58a7e1292253c53f094d0d261988348a4f3185c88d45038a7a140a27fc53d09fd13f629e84fc8a0314f4280510d86ae443292fc35524bd480e1ac9202a27f14fc89f5149866a45223bbc0e904fe1ddc08f527782b246464248785912e1e127f7c59523213dde77f8fd7048a3f0a3ccc79903653dae7b58f771fee11cc7f75275805a0d8a939d1bf06c51eae44b87aa9073213c41c47db912e1f6a938c16f033107f61098215002215640fe526f8cca49b61b1926b900e223a7f8c0e924213dbe7b78ff0a4d3096c933c08d047d49968c187a8a4c706640b885308efb1df444748618af62182930c5e70bda15aa92fc0590b2a0e4a066c0cd0192007a92ed17f246d0d8e1a583628abf005c2af81faa4b71ce42a45187885a461a92cc427184d47de39c84bf0a36044491b917f24a53fa67f4845b08ea11c47cf4fe99fd211a42328fa09fd33eac23e90b89ee33dc47f489e905c62daa7f4c2f923ed3f9e364852d0de53dc65298ca905ce2e1a228c35908a13dae7b58fe908fa3dc27b5c47508e23daa7b7d2591ede11f47f3525988d211947b552578a36486a92ac031240a15640fd525383ae49460b1818ca49f11a485d524d88fa11a485e524b82f203040e752498e62)) (q (ReplayFast.packedGroup 6 0x4e760f3819ea73700fc013806b273346641af539782f61b5427f532b8e564caa9cac0c10186007a9c9c1630d7e0c4a9c8c68b05a94e3e33d813d05754e3611792faa71714840c75389827619c424853878fb61f9a9c2c52723a528162138a048fc31f844285383a242007c14282d0a70335342138d3aa6ff109c582537d83b20594286929ba5361522914c1d924514dee17581390ce60aea9bcd37920de1a7487e53798d321a7c8395369a6d229b261dd3791876143456a53798a1614845674567a3c6140c04881750482159c00f5377828e12b29bac1df02b9352e9b98d4b098629a29b9c4b7097229b286dc6710d4505ae0b58198a1670f6445990b307de436a07fc10301fe073a86bd0d71eb60f5c8624c418bb2175462053718a3a147c2848b26a6df4dbc28e852113a54dbe53e851f13b54db60cf91e502da09029b5c4bf1a894da625e8a66a6cf147428f85171649473e35e850f239d4d960ee872d05de0cf24d9c42f084626ca9b1c33302de073a98fc0cf0c2e4c7a9b0c16f06494d7e0b883b70a014d7628c84bf24354d6e39a85d70d7a142c3735359827a19ec97787f493874d644e184291b014d66218842713654d5e31180d1083d4d560b6935381964ada96ac13d25a9468615591a0a543079411786c302ce4a8418a93518fca1fca9a3d3471ad928c65188360a69f16f411f534da30a09529a5c1e525414b3636192cca5d714a49755349884610bc4c85347885a34ba9a2c16f23f94d0e969817b25ae0c92914c1630d86143418a9229031d4d0609e867b03661f7c15c533f807e082a99ec1c705a94cee0d48314a673043c0e9818ca66f1af437353358fca1e0a999d22903194cc6290851d162901ce0178072a65b14640ef932ca65f051c255532d897e4cae2a492810dc94ca611781b0a5ab19ec15c52d3877205e428052a587624a92967cca502b94ae60ba81cea54b1c1c38592958a0207043d3523b8f2a063a914c7930fd5474e0b186bf25a6063a652c7850f19328696a818c993f07042804c9b80560d84645c0ab190b1db44044a318b4a25a63a68800919f031c0f3919f0342443c0cf802f038605b4914477192d21dc40f38a31119e321463ec1a12216067c64d80e492d332844b48c7d254a329263ec9690ee2474c0dc81e9191631f2649c4bf24b5322e65081e325421fcc43b87f90fde213439584291926185c2178c8b24f21e9c64f850b259e496a8e9d1d312d148a62a0841f039e0e0c91d51d399421dc451884291926185c64288cf0342442c0cf92291e62107c0b5816d01ba0e0c00f802f1d953286650843112d2109c649877103ce28c44678c85233e06840cf8c9b805e01b49894a31a52a326c4b4826d18fa28c464585050846324c0638617083e486c8e98c84a52b28c4645842d1941326e518842f1915325e01791eb003d2d8e93d81989463325c28293290ee214bc652852b193e1af464b850514623284136874512d210a4649861716c618e2638d0a31f2a11f483d4be3a3d601c25b1c505192e14bc652852b193e1af45188ca104da25a42148c930c2e321439588cf0bd217bc1fb8c9b0f4e106463881c124d20e0419286cf0ad528c639592b917c628c42eb81df25052b9694085488ee32b9494a877118fa1ce45b1532998fa4ae490d53118f0a1fd419e4b63992e2b943b88c7d03ae4ae42a488510ff60d049888b628deb1cf42f886f4a5771b2495d52a58e7a4a92993c38308354ac62fd80a71e691dc63b8826d194207ac5728735084e324c8cf805d14624ac465291fb05ae325c984c1d9097e04449849236a5631dc41368ca10e5607ac572842d084e322c6428c93018e467c5f18a310bae4ac464f83b1192e01ec20d84bf02220e647ca477192d22b94993877119494c9e2188ca10e8a4a96214842f1926322c8d2c617188b17c431c477197c6027c3b885211e611dc62828431194209a462280b517c6027c0ea8429085e1cac6428c931916185c952805d116e1dbc3b8877510761e4442591a50326152420c83971e4e11cc64b52a597c6027c5b192a51d0d4c96017812ca5af08fc11d85c725ad4c8e0fb81f900264532990c0310afa07fa98fc383083d4c763638240a6370dfc1ce46f58dea1c4c31c53198222062a98bc83d108d4c5688b818f0f9f1e4c3fc47518c921a3a09ac137026a09fc3e78750a62705ac0b6801ea6230be4518530f82720572986c171033d4c2e0e782c704c94c268c8815ea60f178c439c76d10e54c163428722a607192439153018c1e095297fc1e923c94bf601580aea45314142859229033d4bee0b186bf06294be62de823ca5ef1cb497ad11725e71b9c43b87f2a5e308bc18a52ef906e124a976c76d0f394bae36492e982e24aea973c74d10d54b9619e92e3a51e0572970d12105a54b6696c84e6a5bf1b5428152dd8a76140233cc67b027a124a306c6bf02c60cac290872b03b2211442387e30f2221dc18a8313031a063c37386e522d6020c2d9864101d202842ef886922621f2c3cf823504fe19e43068856a5b70e9c200428d8d9e05cc1468326a5b320ec3c752d782f6140296ac7910f314b4e37387958f2a22ba968c1670d860c52967c3a70762327c35e84e10dca116c64b52cd82ce139a8e9c37f23a546961d383b1234a327a921c04d042d326e35f85c90a0a14ac1fb86e7193e) (q (ReplayFast.packedGroup 6 0x14fc2a08df724be397a1d4c3a91cd239e4235944f0a7a39c4382c4d51b2103ee29f853d01f50ea638a870d0a7a11dc6c8850b0de636621bbce7d1cca38f4a278e6d06ee00ac0118e4d1b6215fc1b887051ce50dde73e944f1cda18fc71e85711cca02145b88d691c2e49fc726846507ae14fc29e85411aba357c6a88365087a0ea41bb87fe9ad3513c7368e3d0e3e1c3429f853d1cf60f7431c862f1ad2359c21b8d6096e339f471e8401289e39b473281cd037a15048d08e4d006e15ec89487051ce60dc41ca80e516e11c1622d8704a3430d6c1fe4e1783e6385c72dc57d234137ce29f85410b12161c6f9925f1cb50dde89c834f075a1d243cf803b06ee5312a41c5bd0bed1c16042834f0a7e1504a4187051cb5520e0e6853f037a14f42a0925f294e37cc0728db103de00fc11094830046037403489b90eba10f43a454cf8eda02a2a55c4d5039a06f429e85411aea150c20484291cb252ac4dc54cd9cc6532e2a18e6496e336c45b88e5aa9931354a1254c78e9a1682a62c581234e396aa38c3f728e1530e9de8c8511215306350889510b110360ef840c9a93109c6a454bfa8fe01a2a5dc487081252eaa5ec4c30a7e12e46c554bb8a7e1504a5cc4bf1ae52dc606e8409135a26aa382c487081235ca2a2cb8d05c62dc2206c797081a151438254b7808e162c1bd54b58a7e14f422792030036158c8d3474f8e9e2064a1949ad8a7e14f42a089ad086e26baa59c1df0e62152491c86a6a96304ec0ef84b90e5652be93b85488bcb0bfc2f254ad809e469aa55c0e5294f14fc2a094a6a9531d4c40253ff8ab24ffaa53c04f072e0e32a52c0dd081226baa51c3f924ff15ec93f54a187ae0d9245cc245117150c6a188808964b14f4592850d1b25527e29e8541293b02542e383c6a9330fcca4c5485805203ac1a88467290a229aa4dc6d90a69526629e854107820efc009855b1015525638f870d0c725254a4bc423084e29e2a4ac541292729c42168a82a92329fc2138a8c817b02e405e8748a91f0fb41b2548d81f204b208ec11d29171df43335489837a07140cf5487817e4c02a36c39928d952168df8118a90714fc2a08d73085226da9a6c739068202fc307934ca90314fc2a094811342108c4d654818a7e1504214842f1aa551fe3b4876081f703ec22a486390ea218aa27c53f0a7a513aa3ec0f923a151ee386871b0d624822a3cc47d1b8d51de0cc8532a89f03ec227526f8a7e513c937547586b24672a39c03123e936fe34892089b7336fc92f8db8a8e314f42a0946f8b760efaa36c04f071951ae39586e8a8d32c94a33c50b163d519636a817b06494bd639686bd25e9505e2bb9416a587016496154638a32196445d92390d454dfe9bf8afea8c31d0435b46b98e7a1ae2a2fc9690b45504634f821f0b494b060da92c087b702141ed9410a8bb190c3228312a8b71594120482990521f42a2cc7190c71515e221800b06f951568ab914489f710d428284fb09aa0f6c6af54538b7a17e2a28c259269d513e34884caa89b158c10c544b8b760f0aa24c4c314e5511e11f8561042d51162e383c4a28b0fa48a25443802608faa20c53102e214eaa1fc1710a0550f6268868109914f862d8862f27c150ce04285b1286550ee2c3804106f520362c3880c902311144088842a3b316cc12291d8a8730af410c54378d961bc2a1ac589267d50ce1ee83aca8631dfc08e542f8e221c24378542d8126025419253778d1a4ddaa15c38b0726013c1d2542989d2483aa13c1d72629475635388950fcd08ce118823323a9509607986450889508e2dd85fca8431fec44e486f90ea21baa0fc2810fa61e72a0ec89d0ff60cf2021c1ef010e010c007541b81f604a23adc75b101150662d985dea82f0d948a885dea82b15742b285fca8271a6c332478b8f16057213ac337066209d245cc5b31171504626a83ae901b0104406540f8b0e451aa06c06923e2168aa05c409075950261d19128901b10241bd400782a60472000c409000e20340004de5a7c63792a03c5870b455016438876b27d5500e40683aca803009c1b1919900d14ff61118027101220043b2874d00d60bac8ee53e3866a0cdc9f193fca7ff15842fe53fd866a0cdc10993fb802207ea9fcc5590ac217e29fbc13102b14fd643a8664a7634ec45a94ff188fa3fc29f9c01127e3006c09653ef86660cd419b821300360a5c2b18214a7db01040a7806aa7d7020c05553e986660cdc9f3c5c7012a090a9f2c83910b54f8e2ac8214a7c30f3c2ef53df8b661e7a1b7c01106dd4f7619a8331113d4f6e2da83aca7b34f243be8cb2a79315c414f93c89023209c40853d7817e06ca9e4c64127914f562ca805904354f4e0278076a7a31f3c0c653cf8d2213429e6c0dd00d14f2e04585b5075d4f2634c84750cc94f1e082864f052d32c669082eb19614f1630382530f931f2438253c3847a08ec9e0c55b002607ea9dfc333066e4be28e1d1c302394ef604180aea777161c020837ca77312548ff53b78c8a03cc22153b581f604b21b8c39b06e14ece3208664a7634ec417082e7144d4ec64f082e316ad4ebe2ae801503fd4eb619a833727570134109538989764e229d4c32b0d7e215a9d3c7d90fe14e969d28431084e26429d2c997085234e29d1c44b09594c0e3269302a7431afc37344e782c2139a9cfc08f07fd) (ReplayFast.packedGroup 6 0x23646bf8d7d102e1d5c3a6879b1aee168431d843b0caa480c7d8436f8a7e15046a98d2506de368c1cd8dd9096235421b7c1cd037a150402e80dd01ca267207dcdd5017238f40e681bd1ba603ec1d48dd1294e368c1ed8ddd0af60fe41b783951bb2039406e83d111ea12e4a40436f8a7e15041b7838c87b7150429f925f1b92529c6d1803f0442008ca5a8dd703de02141a783770ade16c41ed885f228d0f6e3a4843f0f3d0ea605c8dd501f6150429f8dd324be37240f7834f1c7a0ddc2b9802b07ae0d8440383db1bba16c4206879b0db218ec9018dd708720ea21edc57300560d84400874d06ee150429f925f1b920f6c2d286911bbe1a649048dd8881b200c43683d70ae616c431785dc87b70884a398da2875302e46ea8e3d07ae00ac2b983650ffe44e404283ad10121db41ad853d0b920ffc723853681f706f40e281991ba614f407d8dd1294e14cc6d18e3d0e3e073438681bd0a7a0fe40728ddd0c72037431789c081f738f407d8dd91c7a1c3438d853d1bbe1abc34c84711b2103ee2a0853f1ba6497c6e48e7b1b4603ec6e883d71bbe15c401f822100460d844048765279902e605c8dce86ef14fc2a085890b0e372492f8dd2830f36442868b2281f707340de853d01f6061c6e994a71b4603941d441878a7a15042048d3681f707340de853d0a820e541cd8dd31b460394a5240b9839a06f429e854106ee02e4a2780fb030e0f6c2098395073603942068e571b5a102406e89ab0a0e26ba206c377017203ec0c383db082610342308410882714fc2644411839a06f41ca839b1cbe03946da840901ba26b2206c377017203ec26a818707b61c540e681bd0a7a150427d8d75080215ec1b880e5085226e21edd44f0e1a1c6c35785430a7a39e473584610e09061e1bb80b901f6513c6df8186875303744ca41878a7e14f40c38e791ce2115c6d841879c7a1a6473584612955049e093869b0d323892093ce790d3e38aa07dc0fb030e049a1bcc6992412398a0c3ce69289e39842308d9f039a1c3429f81bd0e3614f42a086af09920e541cd8e551b56039406e89ab11f226e44db840f02761b0426c84890819049e29f94cb0996398a07dd4cd289e3984734863f1c7a15c42308351030e00dc38a870d07ce03ec3cd88130ec6049c2bd86ef1cce100436f8d64824f367c0e6853f037a14f48948371072a36ac0728e55004603744db80412876122c244840f00ce26e426c84d7081903ee0f988d11c26396c20040b986ee38f438a870d01f6513c717834b0ae600ac1f680b9024e3984734845f0c7e0d943ff81870f3e07cc7098e5b0dde100c73386df11a9061e29f85410b12161c6f6925f1ca9049e1f6802b1c7a15cc1a5944f0a7e150404283db1b4239c421e8477114a0de43ff880910021d2c89391390eca1db43a683af075a061c26d81270822395c92f8def0b1200fca1a8209273616942d186730c0e04e434b83a88823161c020841108260df21edc3ed0056117c1ed881506c910f671e8573289e39c46d684771cf60d9472b87ff2272502a05cc0b9289e38d2209c5a500d61a4c34b93e527110de62b9803d01ae5004093c22324f6388205cc5530a9e0ddc71783ed005638f42b9853f0a82117c1b287ff104a38346cf8e69024e36ac05c942508821114006800b01e20de42098ded24be10f20c3c3ed0056061c06d80a8887b07340de80dd07fa03941d0898e88271ffc89383ed00560884a1a820909ba4ff405f934086f314f42a08d548173367c1f6802b0ae6117c1b288010e9a1ffc893874b0a9e14fc2a086c109b202e4a1d8e5524be37b401f8221286a08249cd85a52802168c339860702721a5c06b80db239902e66cf860909b21b041f6802b0ae6117c1b2880510ea20243b687ff104a1d2c2a9850b0cc21a4c34b885b103a02e420985470916391205cc0b91949049e7068e691b3e0ddc07d8e2f07da00ac71e857308be0d9440288750ffe20943a585550aa6153c1a581270d82136473d8e5506f21824722843d0912122c05e850b0cc21a5c42d85478a8e06ca722c5530a9e515a652c3ed0056143472243799cf6395402e8d9f095e15041bc837b091601141fe8a710a8e32940ab4e7b8a7e1504a36412787da00ac2b9845f06ca201443a88090eda1ffc412853d0a8250942228e13001a039c0938d5587fa3552093c02f1cf61a6c70f82a9024d38361bb8e2f07da00ac71e857308be0d943ff88250b6253247068e7f1cb6386a73dc6650532049e0938e4782fe391621480a89c1b0ddc717845f07da00ac71e857306ca1ffc41284d5227202141d588010e9a153c70684270b41383671e869b0aa6135422280e7299206f40e28e0d033e4742706c2ab055a38326f8c57d234535a629f85410b12161c6f4925f1c8913760c380db297e02a207dc3771c7a1c3438d86af01f6391c7298e4b0d3211b426e84d5289e392226ec53d1b210ea626e84db239903ee38d870d0d5e0ddc71e8573005635a4a4787ff0e9603ec1d4869b0d3238946f88e7b1b5e088401f80dd280139ee017912a9be338f429f85411be2497c1ce8e171be2398c739880d1b5d385e29f85411be2497c72c40fb9c7a39e46b48e690e361c3435783a90d3e38ac70b80fb0aba468a739c02f1ccb013403b4e179cf214fc29e8e711b63135425b8d869ad311dc2358e7896e3)))) (q (q (ReplayFast.packedGroup 6 0x106a6fbc04f073247ba6fac68d265d37ce25e94629bdf19cc15c4ded82e213fa6f5c7190e26194491e4de980ae0e326f1c5bf078d378629584529bbb16341c74ddb80a6073a6ebd303052937562a080c7039d374e0ee81589b9f0d542ca917c9b9714342a44d91896e36426e4c4bf0a363eca56ecadd1b9231e40878a589b9304540888a2695bb273c56e811315ed36e630d856a9b6f076439c93149b67024c27883c49b631c2c38986ee9b5b1cec3574dab8a7a4ae26d0c1e7233d367e0f483489b3305946cc4d9b83b206326ccc1d9031d364639890da9aff0f3c2048d569afb15fc90945478a8e39a26b4c64104fd35562138c0a994b03ac0748e14985300c403b4bb19762109c5df4b71a37e047a540c427156127064198892935f1cc49be47639aee10a44dd41ffa37626bc084853f0a7a27043b1847d08e6488c6fb8e79089e07fc90147638a7e14f46f48e531c9211d422792031c9607fe00a801b0ac615743b181fe9383072429f871b0a7a27046f48e4906b24674227920305a2006ca2649c188fa11cca3d8e78935f46ec23384691ca526b601293ec932b1bc429a48d98afe00e4a0448d593e212c44f748b98ab2215601881fa800f03ac22e8006903b11a433244dd88ce5282057c5e30b0e16245b880af09ba0a642c0829f103a215400881f690ab469ca1c8dea903b14fc2a0881c90270a648e2476384320c0c26544dd8ec6161c2c485e309ba11f45b844dd8b0e16245b885e3005a161c2c484dd1c2e152c2a8926e8cc300b41b187ff0f9603a413f937b2421137633085870b122dc434c84af0e361c3435784dd151d198638d84af0e1a1abc26e94bc8cab200c43685dc89bb161c2c48b710b0e162422d847509ba204a057c5870b121984057865489bb513c26e481d9c22497c6f04661a8f6161c2c48e170cc2054c38d870d0d6e1a7c29f8a9509622a3a409c53f0a8237bc92f8e568ec746ec6b447578212178a382c6b109951b06718853f0a82497c6f346618a7e150470e925f1bc5195629f85411b711826893875c8bc702bc6de455583e215bc9ef40f981f20aac14a855d03fd150e988815889bb02bc6db44db8a12366a05cc03503f502be29e8541017202bc2dd83a9078d122e00e8013025110e62148c28815f02e471e8e41087202bca4f8dcb0ade52646e8802b07de1372057c439015e376405c949f1b9639046ed8ddf09b622e46e888710afe0dc43b5884f1b4502be21c8e41017238f438a870d0e3612bc6ef86af0d3202bc6ed86ef0dbe11b46cc40af9bbe527c6e5856f2932374401580af08e20d8a21cce3d1c8202e42458439289e527c2aa85e30c12150c7024609a93e18fc2a18e0a8bc7513c724863f1ca51556a27856f293e15547008d691c9207c412285b306a251522aad49f1bfe150e1f7802b0ade13761b080af8b66091404183ef005602ba21cc48b1c7a15bca4f843909ba3824700834b289e381422f88a7100a21d42a3863f0a85151ea4f8e0a8a871b7c33044fb92d20d8226ec48b1c7a513c26e8e531c7a122ca2784dd0a8615bc73e84fb0c7639c422f8645238e386c18880f905560a522a1ce3d0b12161c5b844fb87de00ac1a585b3048a07c442a879f22aa1da43ff93bd0a4a229a26ec5b303e215bc26e834b09b637cc73684650c7e492c45344dd8b6609140f8856f1c9235a426e8e4c8873122c71e856f293e513c21c8e011c9235a47268e5303e209142d984dd86a20fc436f863f22a910e6a4f84391c161a6c93d8dfc887316cc12283ef005615bc1b084391005136e1a5847711724544453448ba89e38f438f87150e1a526437786391c8638d471c86df08c218bc6cb4489806a07da21ec8090eda4faa21cc86d2289104e2bf837086cb01f4206836488231024a5b4365810a020c70140af8a7a02ba097d4c7100103ee2048869227250ca05cc0fb0822104c21e8e3d025e15bca278035237638bc1b280b9100a3984734887524f618fc2328e1f0d3610e205cc0b901f61044209812f0b620214a2791bb1c5e0fbc21e8e3d0ade14f41b280af9012200c3b6886d015e178c21fc17f293508262c4803f0442082221ec02b087746ec717412f887604bc01591c51c9d04be21f8db3087a399c21d8085069e12243ff88090eda00d4245812f02fe02bc8e283d71c9d122e07380f90e9207cc70c44898876513c01a81ff238a15b41b28e4e887f399c017843b27e238f4017808500e201dc06a83d101561db4404843f1c9e11062b98360887f513c737853f0a82529c1cd8e5d1cea52ec2048487150110ee156843a887b14fc2a08041007e397492f8df488771c3438d86b11c52072438681bd0e360aac1a482d1113d104e2088e411c66091420944398cca0a640fb441387ba104405c85051c7a1c7c0e6870d0a7e06f42a0862f0c7246ec1ff8d671aae102c21489a501ca0174a4a813b03be12e40ab921b0f02340c8c1826726023162208c3db01f510362de824087b700d48fa436586ca0f6c73084651cd10d961f1836487b70f5c1b0436f83ca1ce419e917524b503ee05c8e3d1baa021407d836f1ba215cc01583d706c21ffc3a59139081252dca1983ad1b9237742da8dcb04b24d3c1d4c01323e90dde0de81c50a7a51da1b7c34f1c7a0ddc38f870d0a7e14f42a083d108120dbc1fc8ddd0c7215bc2d8862f2866) (q (ReplayFast.packedGroup 6 0x7940ec81df139d557e2e08242aabb143428d8d40aab737d46a555598ab25562810d0491efa0a7c81046a98cba53ec548435986b21aa20c9d5390f9e064a684cd09084e10b467f55598ab61892aabc57722cd380e2df83c29247380c4918423124155562e0823eaaa7147c5d455518122073aaa7c4b7151155360df82d0a9e353c4679554b8e4e130c28e8548aa930bf426195478a3e0dbaa8ec1110a4a1cac25f951c9c9f1afc72744c185fa130244bd119274113062608896a3c3196c39891e0a9af14340b2913c9cab1484a6b8e54aa8b170411e5543827619c4a74c4c105ee53a29fbc67102764fdc353554182222d7aa9fc42714c9111e223852909fd54f693b81a9248945561449154a48b04449225315827219cc98a542ba8560e72a9dc203271d52be39594aeaa73075c19e5537888e1942a9ac51906dd504e2b185650c49225e08881dd0a4a225c3fa87f90f0a1e4ca09553385de1dc2718c1631c61050e16882cf0286085aa98c3211cb7396c191552b8e56043c290951caa2354ac16a54f98a4a53e2a3dd51128f62832a97c13924ed46d60b191b4a95f077c25f81130a3252baa96d1910a9154ae0df8326aa53077c6f955278b6e17daa92c58d0741548e0b7952185060c8aa8fd2390d4954760e985491092211c3c287912827504c0ac51e1a3c21522a8dd39302c64ccaa8cc5b70bf136e630f8db8aa2f0a24191551585de54528a5d06b2296413aa8ac1dd2a2953a6089865d29d15456087854286b30d641aa84a4aa270d64327856aaa2312f4a3d8a06aa1f0a1c168550d85ca02b293bc4bf03be044493b9236aa171b0c0b384e4aa132f7c4fd8a07022a2722354c5ff09551a9635486fd0d49541e2948500aa0b197c08a8480aa07080c7b751e19092211c44a88770d461bfc8f054c78956531c2525501a3f2140a646cd710cba3232a7fc113156553f68b09374a9f7196432d8a2ca9f31b943cac79503194b9609d92e4a9ef197c3b85285a50a4cdaa7ac7e50f3153ce531842314c953c62118cf495cb2b949d054ef828e22d2a76c1df1be6196437f8e4e832304440c854eb8a5a4b124a8c42312a153a69fb86a298ab10a42178c548dd31cc42ed865b0a3a1ba2a73c0a1158953961419148a9c7051c16a4e03885e380aa70c1d30e4e148426194df95ca51aa09ec13d09214676a6f919d15c5537e0878111192946760898b2097bf2f7c8ce8abc97bf043c0888bdea9bb1c2c38c83070d61536621894d8a9b70c1435854d9884e24f2a6bd17f0a9153563988bcaa9a71cac28c8548a9a310dc24854cd85fa0b8c66a54cba2c20572a64c52106dd531e0a08452a98b0a0c8fe54bf814e147ca5554bd850647f40df82d4a97704e46f754ab83b24a5aa53cd81084635b2a52c6710925528609c8158a3834704333543ba8761e02a4dc7db057552661d084c524bd525625c8d88a38f01048e39406a91f03dc0a454818ce60bac353547b897e130c618547786fe1892a36c1dd021e4c440ad54638202073aa2bc17b02e6114aa2ac4c30e62057409886a2a89f051c169544d898630daa1dc7d9057550e641e87f2a477059491d9336a86b108c5d54191832206940c954258e26057e38586f082b7057c0d3815aa82706a40c6540f886a1202648cc910852259a4bac975281e23ac16f88eca81f0bac17b895492eb25d43b882dd1201502e4958427124550262138b8aa8030bfc52e53f180aa08629f6c9f517260b8c5b952e583ba4b929f2d17105a94f8602584aca7bf27d425f8bbea7af35842eb8d64910b14a437747bd8f7a22129b4d369153a12fc6ca4d099a06108c68453cd82f60c9a9d3c059042d4e8e01f9166a737162410487a10b45480e39981dd240526c64d8842313494e2e0ee833d28421a9a9b5c65d022613047dc5369898612f4546535f8cb6436a9a1c6731be54cbe02b849d07214cb62618d4c9c5338a49b453158f0a1f6c44a8def02b20a7c35149af898626ba980c113130d4ba61018bdaa57708fc95cc013003201da945c67302724732937c04d00960b5291ec2ef1669486625b8a08a4270bdc5974c37941a12e461b520987aa2232901d37b274e0cf28f8c2eb05fe2cc28f7c11302b147465988b4305d627728e3d1f100d1469e34d90f6a34303fc22a519d82262b2a058c9dd09722cfa056c6730d4d000e05880030159459e0139166a333492c8a15175885230928b3c069233222328aac16f0645451e2138bfa90fb225443e5145900e381286ed0d321ba0f5c7b24609804e00fc104860900d144ae0f38198a23f00b423e8641239139f6027838e9ce3190407482809cdb517c1b0475b9c0a1d6c1044e63854e0c8a730c0e91ad1397e00c823e9cb7024411f45698d0a15a272bc5712825137601684dc9be71c9c6f94e5583b24e2a727c72b2659393636a93429c9712dc8b34dcb83b2372a6ccc50d1b3139262b992748d730ccc35c4e478ade503a722c56f27c138c619793d69c53130c9b54e218a224a2a70fc511243108d612282349c3b0884a1a4e178d0a4e8a70ac52b26bd384e0eb92c89c2314a495d4e0d8a564ba2453c34b114d22961a588a49c17031c8e54e098a7a447a00bc017247938162b9888c9c0710a45d34235810616cc11a4e0189d20f122b4c5690bfe007c1c384aa9927141c6494c7d83ce31f26fec3b50196) (ReplayFast.packedGroup 6 0x3efc86856138ab215842fb407580ea0124027841eac1b013c03a542185f65082afac1d5013e48eaa87c03706d94f9638987070c7104860a38df5227e4e9c9f2411b8242001408d5441a88244ac29d4e4b8a0e392aa3ec2ab28f953ae343950ea9770baca5d51558d9e4552a27c6c929d55136346944ea74f16549d34e178282385a70ac6d11c29507e0f9941ea78b0cbc9e2530b866e4c2a09ac13902694f8602793e0a46757d491982e905f632a2919ccbd05c233ea90cc2f905f62a3a7a7c3e9079e3c6a61bcc37289a486279ccf391e9d341691996132c1a3412b09c2fb05fe2952b08d61107c20fa478b5611a0aa0f8c791560f8e62152221ec43d06c1583617c8a7aa223005400d80769b1744446c5954f8986553ab05ca07097230aab04cbeb04062f5a504c4b1097e2822b03cc17084e307285ac5bf077d3d3e7a783d107c642d27a7cf4307963d3a0afc15f284937760278ddcac0b109c6bc84c314fd580e1bf8df4ac0344547f4847308b23ec2affcaf70a1a3442afec04d2ba557ee04984f502f957e679684651e6d3cee2348f3a9f7f43a42338fbe82bf51cc0af55b7801a02a2936c047041919a62bc802d08fa49b43345435a86a10b4adb55df8c82577a758d1bb0749057e75887130c6a057a00bc01703f557de2c78214a5274a4caca4d1989723462a4ad495151a12c45495495897e5252afacb8717460b945b555f3970e2e8c17e89e8abe30a0c91f55efa22257b64f784c317813ac675894249d1f12f492b4d559aaa3042741ce8f043e3a0aaf4c9eb17120b8c5b655e5966a277417e8b429ff3088c10e8ff8ab9f573c5a05435a86a2ed2ae7c42716753ce61e783e907c23ce2adbc427174d444e427911304693ac6af495dd0e323ac4af28dad2b6e09c4ae786232b7e57ae75b8fd104424112af4c7192bca36b4af481eb2b6e57947588719211a03948cf80c31bba12ac6a58fdd213e3b2411095beabd31c6484695b7061a562e15382d4a5274a4cac555cfa11a573aaf3cbcb17260bf44fa55e59d625794ac384d0aab35564a8c55e5abca0c1c75884d0abcb09c431184af1d62565c67a95db8a0a486aa9fd53f14d532ee65d8d2c9d633ac4aed9596a7b7022c9ed55e388ba11bc8734fad88ea11b422d8fac9d633ac41d255e188ee117c7714f8b884e2b22758d5b7258242342db80d50e323ac416995dd04e209343108623018a47d42af91bb0afa00d40728011002615ac2fc81e71f15577e23b91c89f1712bc389870b0e321ac41d0889f2ace12542238de307fa14147c58eb7208a18247e855dd83d647ea758d5b7211a16dc38c91f50abe46ec2be82a72b2e00542fc82d50a52577413381eb233e3ac2aeec7130e3209c48ed8651089e131418655db87f257662bd9518abaf30bc2138c22abab35842138d50ab6f163cadb826103d609c2919c9eb175a0bf45c44f8ba0a63f4c82690571d723dfc234822124653e0e7bf8f8b08ca3e0a908c0eb08ce4842ae9c58f042d463e2c7918eaa4b009c8e44eb18b6e549431246098442182274ece9d08fa119c8334e9da0ae11a48264e998c7e19047584e97aba63a5c74c84651d39574eae9847d08ce3b8aae9cedb08d23b4a919cab324662e32ae8c3e12aad573e169889eab9b1ffc89c83aeab9718fc33355c99a86109c69954218b3e5082ae3c4231735571690d8b34ab8733cc17c8a62ab833f5483482211d7556fe5d095bd884e2e6a69cc42d084634e2addcb99085a2e82adccba3097a2e72adbc26104e2085418091faaa0732dc693950318a156d61728a3cab6715bc2bb90c2ab6310548bd55af88b211c477155ad8c7e56ae016847d239104163278104a60f16cc1228083260e02aaad4d183290d569e2868d5e995b0bac65650619e460f448304ce382ca058c67155a5983e130c50155a38fd21f14a4355a1961a12fc4e954218e66508419e559f81fe113aacec22f290d566e7d684651f4556660b2850d1b3533d667a8cf8ab2f1c4c38586f2ab2b1cdc19e4cbb884e349265cccbb084e32e2ac9c1dd02ad5646117825299eb109c67a558f8a5e4b049ce4dc98222372298cc1d3263121f643e8632ab1b21fc319558b8e6e18caac4c1511ef9561e38587190d61362e6c584b9151d56161d8841aab071cdc3199293254d55b626184bd2a9d42360db81c701c90f7e1d0956507490f3684683df079a41da846d08d079641f2aafc6bf02c61e52a3bc71302e655b419347958f2a1b9a859c58d28ed37be390871f0b82090caaf808d039d22ce6f781a906250fb632c84bd0a324caa1ecc3d9216622cc1f883ed21695086a1086a4a2e345c49bb5581808e082a976c66d0cde4bb2956c525255945ce39384c322e555fe17b84c32a55225e44b92faa44b48942b5557d86fe12b2abdc7c50fb9064e08781928beb16dc2fa557990ee1b824c4c989085a260a082c10508a555deabb957913160bdc478557985de0bc448055778ee2256417e88eaaaeb4d244c7557390ae1b6c350554d850655341914d03886210bc6815571850e1942ab7c32505292b962908ae4aadb1c8438f80fd28c5557e048955ea8ab077ca2a44dba66235c499884daaad715ec1d05569892a0e82ab3c58d072555961bf84caaac7031c20d4d7fa07a35fc81d55618a1a347aa66ca4105ca2972658d4cd19614e2e399938a939f))) (q (ReplayFast.packedGroup 6 0x6ae2cf90ac82430b5c33987b515221c9c37d8a731436281c0d78a8d04da04844f788f91512553c10181e3271e06ac3ef8a4d109a10a42a48a7f0a0a142c9598a8a835f281c16b87b515221c9c50d85d70c0e27bc101859f035e1efc31946fb8df6281a3e4c7432d2d1bee0f486fb06921d142168a8c835f19cc10181af016a0aec47c87dd04da21fc54686072d2906ae35f822f267606ac0d78315270e0aea37dc7b51522176c4f78a1b2aa2293411786fb0f922a32aa8c1e92d7d1f26136842f11f11ed60f491fb2aa223e41368a8d298e1f2237dc607048e1ed43db91830fc621ec12a82530356080c18a8a3f0df60c14319859f151d531e29794c6aaa355442178a732d8717c4a4d56c182e214b40cf555188622a32a63d27b0341526e29786f68f9310b453946d3885e29ca128c23b011a5542090ca9113de09a4090825129f6466c0fb81f91da2004485685590442085c7f242518e8a367c16b8269143609b447c80b513de281c0f4853f0d220c0451f867304064cec526816f0da61f743e2825704a2190c300822d14fe4d84a32831f0e220414b4c46d382de0adc15d827902660c8c18f93630da649a2090c7451b3e0b5c548872704d2286c13688f9016a27bc50381e906621a440908301147e19cc10187c9149a4cee11786bf04a21f0c3e087db0fca4cec15d47c9816a05bc3e4871126c20c8c116827904a24556abd82b68f9305bc05a853f22da1f24116926904a2073c3e1813329351f268aa80b526c2519435d94c70f9229fc1bf8a6682430c2c34681212d7f49ec93856bd860251327c1c3070d693a7674e8f82aa07540c5cc56b98ac2159414a8142ac875ae47b283e11e893236b2194f719195aee08293768453167c11453fd82b64c460ee931087cf0f9c1f28f4281e703cc9fe56b987c60fa486956b787c60fa486756b58e3257f416956b38b760f12a47d48f039d412e8258f1707963c6a825c3e307a2412a642c3e300560d8464280a8ad630ff4b0d8404ad5f15dc2b9857921f95ab61f483e11e79500617d9400ad572a7417c8d20ad5317642ed8d969883310461e85db1b39438621b90e0ad4f44fc88e56a59bea4e9ca265463866a04fca3196a38d060b42b50c28505995a7e989819886db00e41b6569d8b12168a992c0f7264944d626187f5112a20dc3c282fd08621cc4a52813b2c763644b1b93750ae2010489a5659961a14846b24e5786ba49ac72b420b8b120acc10f85a510be449c3e5820b001609faa6fc1f101061d22894c0392251322e00c96589167322c44647d58e56537a222c63f08890a9616f827b0d7e196c45987d5054922ce3ec87e311655a6e29081d926554a6e34084a48dfb1bf437d84370922139441e88348c430cdc310872282f3076494d417582f205d2b4cc4d109960dfcb3fd67f083d5a5e1828d9ead2b167c319568386fe5a0ab48c17b25be1144b48569382f65a4636a8322ad1f22bc3fd9116ad1b0ec4200419385de064ab45c681098a46b2b38d67107395a2627583fcad0f06dc0cc56858c3e0e2420f5671ace2202a0bac175003d0ede1db85290bd60feab41c4a7094a071c38c841ea5e74bcc19e47cf8f9e0cf2b40c41908361c64b3fc1c70959327e20c841b0e26327a96fc17b25bd59f62e483feacf70c1c1a446d18d9a1b442b556798c2e1e9ab3bc6c90de559d6063841e9c0312542748e010aca1132b39c259274d59c601983a2acdf04443ca48219042203ab36c6350e455236155948cacd7126c1c9566980624f4a40fc2a11cad205e40f8816accf185cb32c7410c71598e3a096618d021aba912c04f2449597e00d8128acbb189c13b565b8062013c1cc8076ac1b0e64b065659802601c2b2bc04f073948961cb807686a70d4c1b39224a7fb191413f43af8b620eba034c02300d14cfe2c4803f0ffe4ff4893933ea3db185c8f6934eaaeb4a742ac9242a69355d49a484291a494f9eaa293e70f4d1ec610180ad044e1ec444e5655866a1a0c39145e583b601942f25445812a5112b28c0592ca1594e34086b0a9cf028ca7356518b2a0e3ab27c689095559369818290ac972ab403289d0ac932dec0328a48a667058c99992faa9ef1964a7b56478c96191c39156458d0a1c8c32584acac873594643865b1ac5446688c8314931f298c4c7806517314a264108802905319040798d691052110a712c6bd0a1e1b82711c123024a0332450c0bf251120467128e23039d190e3078203114118b639c81e5067a1fd444a86710d4e58cc09d964105fa19c439c81e50652109c316836f067a1fd43f88785106e215c6e994a52712190c26b80eb00822042b20c2fd2c6944d63fa8837294a10a4a039135108558fe33f867d0ad5150e39c81e30a8558de17c9636ac7b1d0c1838d9eac7719c425d86a6ac731a041bf91ad038e107ab1bc0652c6b4dd4947d28f24f958ce09d86710e660cf43fa8785106e22546e9938908d21a8aa52c13b09765292b0bc0d10c46585c20e5631a51e5652b17c711098a36b2a0ec73105e250746c8562d8e761bbab15c37f26ad58a617e927cac4f079c0725625a8e60392b11c73d0c71588634084aaa9870fbca61561f85de51b2b0ec1250341586e2dd83c6ac33164439151298afe44a2874c45f08ee43a2b0bd1e304c958560f091168f7f1efc12b47c9865e183c3e482569f7f) (q (ReplayFast.packedGroup 6 0x53e608a865f29f15bde86f90c108ca43c2b7ac61708311be606886f8ade70a0cb5156f1895e0dbab77cf911f2e13547c956ed8c961132b75c4c52cc55ba609d8785106e374c231848eadcf077c8b987e12975276e59582ff13b55b9618194e4adc71c8c279930eadc31bb43758722adbf130c51456dd87ee1e9a944d28908655b6e55794c9175d5b66141830e82f3058c28f80a702f12c7e284851f0a2e2c7ab04d60916795b5e04983c6adab13ac36b56d38a3a145c5e14ddd8c2e3772b68c2ef05ba2da2b67c5b70b721c8ab66c4c302720bac9ba4b5785ee2d5aaf6c4bd2bd95b2e8ce89d7022a28bab64cb211a2653246cb56c78e0e1942b62c4e90a694d8620e9360a2eb45d44a24d199a322972b5fc429176954d62589534ad7310bc4b351a7a34e43cab5bcbcb05ee2d82638cc712d4f5a9c7c684711f395a9e23984752105032619b80c90126073ab4bc6810d1a0c2ab4ac73f286d3f06826845b20ad3e8e7d4846d1f453edeb4a8fb708e23f02b4ac47308fa43dab3dc23f047617141915551812a0ffaaa7c5910d020e4a7b0c3e300560d827a0d6b71ec25adc1f08f40aa471a0425455179f4a11d4868444b805a0d821aac355070a0504225495198aa2542225c4a9089615aaa7ec02b29f715cc2c48e6ca9cf0f2c1f18f4894b3048452c4b7196e20d82a71c4291505532e25d813b29965292a4bc4b705fe04eca7e94a4a9271d04b3191b30725521630b9566a84f031cb3c54118a5e1012105c641053a082a939d27302354ff659b893900ca28029f3c68d29c54f162748104a71f0dfcb3a53878b1250429b0d6a724bd4ceea7389388b8f02542e3823ea61f591c229530589d2114a977d0a908fa41f291dc515247545c68b89148a5b308ec06593e6a5670b8c98751a58e724ff2102c7cb03de1904074879f0e9208146b44b638aca114a544c53f26092306180821891574c0c14b482d814e509a3efc25f042d06760f3819c8fbb031c84692aa8f8332c454e4797865a04e43cb47bfa92e524a369c1bf0645120e2a484830d5320b442342b78e5a059428a942683571a1c16982d5050e0c3a090c1ab11f204842148a7e824304840d588f9056e2a343548a8f0e8646cc2f886d2824306ac47c8a070242275404f82b7151a1aa4547874303aa2304548872b0a4210a453f8617085e29cc31c85c90bde17a4afa91d32c7e2a2c8b48a4c8f6f1edc3e046a98d521cfc0d588f9086210bc2148a8d14e6469453f47b5843a088435346a99522281c15b8a8d024227540d588f9013e1484217842914e629fc53386170d5210641d383b11516059435e92d91b311aa609089d50a42281c39381ab11f2027c0ea837506fe2a24aa786710a92395442481a925dd0ade0d587de84a71b3ca8b41ab940e099c3da8a8f04a608b450d822f149a09b4a328a8d15161cbc30381ab056e2a443df85d7266e27bc455859f2b190ade1368a8d0c0e1ed4547872f04a608b40f5873f2be21b2c91f91fb147e09e416b89ef040619cc378859f056e1724ac687dc8357094c50d822f149a06ac365873f258e1bc20d5ca2d04da2a343da8a8f0d5206ac4f747b583d61d0cb3d82670f6a2a445038253045a07ac50d822f149a479c91f91fb02e60c1414987bd8aba07e23daca070f6a27bc0f58e5f05ae0c1451f92b316c6080c3de52b38bae1ca43df8253045a4e8499b8a4d28ca2a2a72fc743119f07ac1a447bd9152228c3d59183044a22844674253940e099c50d826d151a181c72f8a910e52094c0f585d725660d243a187bca5670c143deca8f13de167c3de5155847608f400e96b89fff0dfcab14e5f84da2a3412981eb23f60c040f5842714fe466c8cf48cf80ba467c53f47bd848e1ef4319425384a61ed61368a8c84a71ed4548873f147e233c72f82530cd619ec5448a67098a1aba72fc73f03d659ec516827904f6293436591fd247e0244133934f0de1094e3da8a91119e27bc51f873f03d659ec51682db04a62d8e1338a1a84a7181c101915504a5233e54787b515221cbc51f86730e7e099c50d89ef0c0e080c2cf825323064f1443c86bb0c66172437847b58f6a281a3dfc1210a4227523dac26d151a175c51f89ef04ce286c101860704a61f043db82468df71d0cb3d416ba8b21ac2090c7b5151a09a437d8a7302422a3cb1e8a2d13de281c50d874303d21f246cf8a3f040605ac3df428f842a084c2b08e5e82d705fc93d91c503ee07e45b181fd034205ac7b48fd90026156c2ae816f1e023f946f0828f290a08fc122829f1ffd1efe4f78a1b147e080c0fc81fd0afa3f8a3dac7b5084e29fa3dac121151e58f421888f9233636820d8c7431b3d0486959933b149a281c50d822f0f6a2a443df87271182048451f83011b3e1c2c3a28a8d0862175c30388f90362109c2828a7f119e299a090d33b149a281c50d822f0f6a2a4435f87270ce604846cf8745151a4f1410189eea6771efc3da8a910e4e05bc99d8d9f0e0e1d149b09523151a08b451f86732566286c37d843114e623e49ce89ef0a56080c54586bd27894ace99d8d9f0e8a4acc546533b8f7e0c0451f933b04d2048299dc7bf151a0c0451f81212567099c3efc43111f11efe3da8a91145a53ec3df89ef05ea41223dfca070f6a2a44a7d81e903ee07e45b180131e6e156c2be816f048206be85782452035) (ReplayFast.packedGroup 6 0x1d948cd82d71ba21b046da4e1b8bc60a6c15087571c7a0a6429f853d1c3651d48e292231ca6466c6da933f114938ae12294c29bbf0a7c7f846c18446009403589ad0d8137467158dd11bbd435e3ff82eb21ad36a68a187ff0f9603a46d44dd1829e36d26d4c6411cc215e48a1977d100a0bac9fa4da39b5200b40138da29b5337440128da8af035e0417982ed14a55e064f482ef170d519e0e681c9037a0714a33577f85620a4a939c02d24e5121e2439164916703744594e6f8c820faa70cc53f0a7a3864a3a8e6eaefb450c0169430a8cf20446d7814f1bb135ae99f8e04964b1c3438a85050de635acbbe946716495df6283853d164f146c28c8b26a8cf35ac29e852128cd5dee2148d06994b14fc29e80e7089e3292a7ac013003a04b2a44c0bf0c1e5d3a8cbc32b017e53d497846c1807e1b026b5c505291129d68cb8a75097e35726afcd5f0a32141c6b55779aeee2c5c2858b109abf35942858d5eaeef14342908d6a89ab13542318d5eab4f5ddc28d95a6aeef2c442838b0caeeb15942ae85f8aee700fc02086c0aee319442b55717897a48da454d7170c71195e45687ef115220dc32b56fd86025bf4aa682d10e0e5c62bb7c7432e325a8ab36c6372cd95db62f485ef0ad55dae29e815f0e761b2437787232ed317ac2f9946ea97312e421394b8aecf0c1caee55edabda2f0425f89f69a7709b444f48919a76130c532444381d6119c22143eb8af211dc1f586df2952224212ac2550e024bc2bb2c6c911094b9625d92e4ab4708bcad1938cac1714ac0b8819c94132824b054ddb80ae376aafac5152be95d8e0bd86d5272e11441915761a4362e3abafc73f1fcd5d76067801eaeb7078c1f654f98d7e53e2b4fd3a7083a5942b0cc6c90de116a635e850b10ae21148cc45a7806e4ed22a5c5a90a96169a923c58d2c311b4625986710a0e10dc92388ba8abf157c36841758abe05d2b1fc55f2d3d4c4e2af9312a8df157cb1f4e238abe388a970c55f25c136e62af8db89bd7157c6f54c7d8abe31f29cac55f27294e0e2af9382a3b7157c8ed4c978abe325a930c55f24c1481e2af9206a353157c8d4517d8abe45f2890c55f224117fe2af85fe803f157c00f456b8abe15aa8f7c4bf23dd470e1fb946e8ef70a8443a877b23854b9e97385a0aeaf0ec4abd52358ce248d48b9529186963d8401592908fa35d5c3e857598aee45726dbc50d1b6d5d5e4118432aea35d441ff57558d021314a3047cd83861f328dac4cb07452b960ec8ae49cab076472a50bb83b246d2236c46d217542c62bb90b0adbb031cb6e533f843a4cfab1cc4c52c715bce18196f2aa0f1b24a8356a1827e5a82ba9c67d1b5903362af80cca5170cb49454ae58e562b9298ac2df262904d60f98134a55b074c956419383ba064a9c5c2fd271554f6398953ca6830cb49a055e388ea578a8b9c1d322e5111e3668446a4070b8c901550d8e665432ba8c4050a560f1aabdc0c70f4d0ad6abd82b4ae9f4d2c8c28256a5ef14348bb51198d7e1cb49d0911925ed206640c93daae9b12fc1b753bd80564ef2ba5c22f203153e60b194f8a61b07a4986514f849a453aba4d3e709955d1e25e94d2988b1cf462257458a564c32ba1c1c704c95d06032815aae7f0b3c16687092e315cf639485d70dc55bfe39496fe8c3b187413251e189864782b9dc3011b3d4a361178607251a18caa8dc1d3272614843f5951b109a054c8cc56fd8e221c24b7e8322ae7304440898ae0ae6f1cc405654a79ab2109ca535735925a12dc4935733892a4b0a4e0d63b13825292b87c4b92e1d456e12c827090bf15cc023885f0b46109c216884322b60d8242fc85f10ca1d2c40394b708460d8288ac47908ce418a85fc7190e161aba7f4c431085a24ea7dcc67f0b2d3ad67f491152c023ee274cc2211edd191674c8eb50c8a3b8a85dc47108b642ea22bc46d08d6115c85f57319aca5324680572f8a421b9a27ec50309fa1b2429d572d95662e34a648bc2ae5713446fa572984da0c32b93d2c103315c9625684c8ac630774b188dd2ae4715e41b157218a0a0dba33dc7410d5d04f633d813ca36b146c8da571f81661082b8ed65309921ad2b8dc73b0d615c660db8348aa531a0c16951998e56152286ec7ff06c1195e21b849103524a1a329c6570ca6466285bc6732a510b9633982e50d453c7e82e8f1ea12b41f42329094905b1c44379451382ca144c41643dda1ba48b485b83dd1e8944660d29118aa530baca94413d886e04f2b8bc5c925ed56660879598a49715cc724858724955c563988dcaae274644b07571185e249f2b87c13b1ba55c3617982ff0ee1552e0ef954aae170beca6457098e8a367ab0ac1b5064955e6abc8846aa770b6ca9d4fc19f8211c422c9066a7a34f44b0a46e58d7a1cb437254e7a6a24e4a3e6c1c50e450ace15987cd01e5435e89395808f9b1f343d19580a16310247b0881528653cf60b7831e87a3539c85883d11e793d2686b8f4921620f7479e54d78e56535a7a4c3d51e9139563958e549e930fbc7a446d385060b3c16687110da53bee06e8efaa41315dc90457078aee09142ef915111195c160ee82f92b2956062c59580ae070ce413b4fb99f72119c8715601895e5802710c52103b21cac2588e21262e1522b80c2c504315bfe2eb93a0adfb06d41a456fb83d247eab7cc0652461))))) (q (q (q (ReplayFast.packedGroup 6 0xffa433d337257a4a1a421c6590a4a51aa409c0cd04c91e6612c85c680ab015402881ce8ed307048c4910d0c36107a1d5d0af07560a9c8168641055a3e6c0748299006230a48dd81fb215642042b695ab005a11f4652869906c61ffc40287cb10ea0a04333876902c639521d5c05d07551da685780311c7e46ec8cd81fb24f642ac84082a70ada3e6c1f18f61205a2204402804510ea42249e4839921410eae8cd8ece811303a4320829f0af2450cbbe87ff101220143e591390efe21d4730828127b61ff49d986670272058c97d81d30e4e1fac91d81b301120eaa3afc3e3008b15e40158641069a03a423e9143037a0a7c65287ff100a074c8e481810f9621d473082810cce04e435f87270dce225c43b94df008a1e62221c63f08851d7601383e311650d5e7cd8ecf0446422402087610eba1d943a5880910ce210c3af908106ae23623afcecf1c0a15cc212940686af15fc1ab83711d9d0d5e3af881306ad1d7e3bc875f22520e5485590890ec3088c4d64357804a053c01c857f101644a41e48395215642241118041135a1d743b0874b0ed2210c204909106ae3cd485380dd031256dc08b4da381c6073a6b3c317039d35662bc92749a7f0a7c7304ca588fa1ff48df9722992f325c6528fb108ee3e7a652c45f08c23ea264bd59b1f792f8e36586f2977703448e5413189861cc4a4081312d992c9604881ce94d31a0ca6d49b38d7e5a6a4cac1e924e11ade34084c50d6d02be0578dda91ab02bc5f148ab815e491a431c0af2cd92186057964c819302bc064481f815e5b3a408c0af2dc51f3e057930e8f3702bcb70478b815e523a128c0af04a11d5e05788aa8c4302bc3104755815e4c92391c0af28c51c7e057959e8e3702bcb224715815e375a386c0af2c8d1c1605796548d7302bc35c46c1815e4c0a2f1c0af26c503fe05780fe8b4b02bc64b45a3815e4c2a2a9c0af23d50dce05783728a8f02bc9004541815e46a229fc0af22d903de05780f68a7b02bc39141cf815e073a26ec1d70f9e494a220c0af2c8e468221fc2fb097a0dba21dc4b114b50eb646a84bf09722eea1bdc0af1bb60e3a002c00d000a02aa1bcc5710cca218c2d24365a6e25de20ffc5630c8e490c16a40af815e178a093c5530ccd02be2d1843b005a2c9471c8e3d0ae61b042208809100a200c3bf887510da0d941d3949f28e207fc10f837908fa049c21f80ae86f310ec2b9837883ff0d945928e3928e20e9c21d802d1c7a1b04220880310da15cc0ff83799cfe371c8ac854683ff38f40ff8365164a38e4a38949f087600b43608441100621b42b985a306f2049c29e80af815e167c34c8e751c0e454c6e14379887600b471e86c10882201443a869b103e18fc0574127895e049c6df80af964a38e41b29471087600b471e86c1088220043a68573015e13742d095ab0c5e190470c412786ca0e9c21d802d1c7a1b04220880510ea20243bf87ff104a15cc093805d09ba03ac31f9141088a572c908844303a64afc09d878a86cb38f421d8573015e00b4360844110021d341b2837b1cce18bc2d0869106f239a21bdc365087600b471e86c108821ffc89c874b015e168c26e853f0c5e167c2a0840906f639fc00495ab0aa60eb22a0c71f0e1a18e421d835b024e1c6c2a08e5d1cf61abc1ff94a68a7f0d9438f870d0c7210ec0168e3d0d821104400874d0ae602bc2d1835b024e017429f85a10e0a1c541ff94971acd1c5621d835b07fe29e2382c71f0e1a0d9431c843b0d820d6c2a0840907fe355a360c43b07c60f2c6e0843b07c60f845928e3928e237122d1c43b005a168c71e85731ec251e41b145a38d8220043a6843b1c7a02bc2b985a31c7a049c31794731cfd18b617e862c8d8320043a687150d8210ec29f8e3d015e477472386910d32132c38281268e2b10ec2bc81271cf652b42c08e3d0b46169431786990e0b51cc73a46c1887615e4400874d024e38f405785a30c5e51cc72e453d887611942b98e49101220143bf8875087f10ec23e802d09ba2c9471c853d228210fcae543779366356421489a686cb51cc09341cd81ba0f8c8ae41c9896212fc53441c59a7e12e453341bd8af2377a093c3650a7e06f40e287570996362c6ec94671cf236bc0128e3d0ae2049c11191f3151e396423494b51cd507161b2870d0e361ac20dec3650e1a14fc38d870506ca07340e4870d0a7e06f40e2871b0d66362c40843658eae1b043ab85e3164a38e438a8e2f069636f46d181bd038a06642be85410a7a470c71e83770a6a0f2422081f903f61ffc15391fd002632941b2840d0eaa5dcc6d347558e92537c0f98df88e2b00e443046c1837a07140cc8b251c721c54386853d132913767218dbd0a7a14fc6e894750bc638d423480eb0c7e0d4471e8571015e0a6401484dd1bfe07c404186c10f3e1e6c3ff87552ee6369c8e293211c5e229c72046c1964a38e429e85410b6616d472091c31c65137614c84dd238a38ba26ec53d0a7e3744a3a85e3293e38cc04280291c6a38f42b8829909ba1b048cd8da68d835dcc3ff853d0a7e1b046e894750bc638d4075835105321d240f78de7057a09640fe4dd19ba2383a70dc01d04811b0638d870d0d621b0429f81cd039206f40e28d8b099620426e8c5e3053e390a6dac011042d1b0614c8e3d0eae178c1508e1b03fe47147298e491012) (ReplayFast.packedGroup 6 0xa9c72dce5b27850006313826b04da1d0438480010b8e3d348cd88550ab23ccc2c38fcb1e2a49ec1538ff19e4e0d3478681f10b663cdc77a8ff11e213f2e921919b05ae227c0a182ab1e4e3c041f0821f1c793d3613585c70c4e091442a85590ada490c80b8f03a01a02762c3919b048a00ac7b08e0f10021d342d08f032f0a3f1480d927b054e07bc0238f79013a3ff2781c69b043e3f2a731d243048a171c1e1807d201a466c1f482451a0a5e147e2927b054e07bc0238f791ffa03a4948400181aa0ffc79c8f4d10aa15642ad92431cc63cac00088211e05398e06a8e63286641da731c245233642c468290110e0e4f0c11f80911cc640f27f5cc5119e634c4a439185067d3d3642a855924863fac78388211e993fae921908f216220847f54f05878e13c42024f039e063c142049288af4b024c0ba83c6a5130f8494491aa902f1024219881727b55e8e17f82f915f55e861e4880aaf3f448418654b3898652ca410c41108122082a01c2ff05f233ea045c3cb0b6a022c204940308215e762689012af37080c65b4d299a5212e453155c3ab862e62bccd797048a3de47e2900d1ffa406c0f7803f0aee02760748ca5013a4a42bcbcea92f2b0914743404591020112bc9d0551e2e091480157919d4e3afc1228e84a69b2e245d3934d169150ce2049433102e10ca830c9ef13ce495c4e34f4f9e9e4182128c23b248e0942bc6c68d028e5e32bc7d013048a3cbabc6c2d3054e4f9abc5d0af21023e6c0de902caf130e2c1c693fb8ab24feabc3cfe31d9e08848555785a08e0914800578383f207dc2ad801307854f061df93c107815df64f089e705e227da5b2cb6513f20bdc5e74dff8a1637fabbcc73d0de15dce2f385ed22fa5932695cd2b18a233cc9508cdeae5f16ec3d3570185fe0bac48c56fda6420b42a5ad32105a94a0623e977c9c2f0244120456993d22ab45d18ba522e61cc4940972e86ab15a41aa8e168d4f1cbc3534fbd88de3ef229fc3330a7a14fca5a56e3a8de1abab67c73d2d9e14f2b70c81f0bed2be64e7815d0f0a21248ca8af8a79b1b549e652478032491ab6fc0af07255b3e45583910d0a4982b65c70d23f15b161da87a6a3c3077c8f0569ba33a5b2c5464a698e8629a2b36c0af0721595602a8212ac9b4c8429e564786061ac2b22c07100660e72adec3a1074a1314ab355b78d060c0cb8d559f8e761c1273fc1f703f2004473f559b8c320cdc3a0946f0a7956461718b76aab712bcaad55898a8e0862a9bc53d0a8e4c8410c54db858a14f2a66cc9708fa489aa61c5b9296b1b3c2b554ad95121a242b5549f89a2594c264443b8876296425c8d0ea91f24444c394c9137d522e1c28596a8f310bc67fc42919fd10ee25f843aa8eb50f43e78eb4a8e3078cbad86ff1be551ae30c83370bda38caa33c1df11e1494e2b09252a8c7109c4d551a7a6f2469aa2fc55f2a6d51761ff852b29395036274949c9eab119c23e8f54a80f03fc8fc4ef99dee3bf42328ef8a7eb3c7434c8f20a6e314ecb6283fea6c7344c54682e319994cde23e847b218111be239847508de4332992c8ab071d4c8634586870ad54c3e24d925ea61709042b282969363461c4d853038b8614f24d8c42f136149d67db90c4a4a715943475247803a052291dc6ab0d5a14f2915c49b0d1d39d60aa8e74a37f057ca93469f9156498234ed1bf0d3e42b434e909e8d3f1a6c34f90a2a44700ac7174e3d9e663bd471e8f26a42f522c08f5211804e15cc8e352018bfa1b142b5435786ae411a8f9d55d160147ae3a091c9a8de1ac28e1c0a70146242a8dfd049208a1a64820420b8d3615c41054fdb9fb211947ed4e539d423f647e68f691ca63f928aed15d1f8946a640f879b0bf946861d0849d074946262f08f38a2ef39248b6c7112e3545767bc9017201a162471e4ff188fa19049254e619dea3c9c79b8f111cc211f491597229f63053c7674fa9803255527cfc57d290539fe2ac82189cf7164cb804e799c6617da73ac14f1f2939b675b9589208139ae1008de50d820b2440f856a9cd3126472c435786ae42aa733cea9029e3de272ec4951cb313f429944d5a0ee41f47c684d520f139568218e9d2cb1394e0138ca49c931cec3784e4384324c4c89081ce83271ce40c94e418e221c1c3584e3d805a38ba410c821086538e69448e049ad305240e747d18fa235a271ac4d118e138cea3785409c5f15cc7364e198b12383e2b9945f1ec1381e01f8589281937e679584091e51086e2a3821a891b212442288371076123424786ff1bf137fe35e91991092211441b883b091e37e60d484e49bcf379c6fc88eb022a238a6fcc111022624226f3c8f912c2043c4884ddf8abe37026e2cdc51271376eb6f87709bb317fc2564dd78126073a6e8c17509fd32c607e81488f8332c4a6687c09b8f342c1718cc89b8b10a46054dc3a7d6537c3b34dc18b860f1a27bc4f70f992e6e48f8429173536fe2af85009b7b05d41dc8096960714842858b029b5f05dc6d3c173003d366e04983c4820f04fc08349ada72a039246cc6072b211f4e06e8ed080eb59d403a41359742247cb3a95bc81e70a0cb7e40438d860764261960f108a20ec8bb834f02ca139442387910fc621243ed832b0e6236646cd83150626517499c8085021a042c09a93b7227a20ac02187d326f603ca459d2170b7a)) (q (ReplayFast.packedGroup 6 0x39a66b2972d1a022c34b858d629cab14d4b584e198666073a6eec865160608847294db590ca2c0c1108fd91ed23f3488f8fe4960741fc856902b223e3e62432ced11d823a5488f8eae815f02bcade837a902f2c0caae8b088e1f1c3c39086388a63509c1c944dbab165ca21b9cfd1102e40e2000c00109b61d048d986390a620dcc1358001274e189c8dd8f3521565e1c7f18e19210114c60278ddd2dd6559a26dc3731cc609ac00093a704da46ec29884db24f65ca418782a72f1a0b540df81c7211a015c09f912b10aa00c4a42801f0ab218e41c9873d256e14ec79a9081215e3e6c8168881214d136e29883731cc609ac00093a704da424444f944d05a60b3c0df81b7038e423402b813f233621540188c29290a007c15585592c7e0e6431c80970726469c39e92b7077a14ec26d90a68a6346ec1b98e6304d600049d3826d045a171c9e18865284e0ffc79c908d1a0a0c9c1868ebf1fae41bc110934c86e7398c1358001274e36d41b991bb0a621a443a091b30c72185435886af24f63a441c98011003607ec0fb855d053239548fc8e689d2349ec34891bb098a12541c7801103ee0a6472a8e699e4e3cb479b95ad1de914c66da908d1cc609ac00093a704da34ec2984e638e12516269dc2d305aa0a9c187453186e609b469d43739b6a46ec000826b0b8e509c73183a50a6239741c984c506e539760088019229a07ea298c5590ac2510c0fd4373a37609ac2e38f3904da0ffc6828db51cc60e94257932327864b048c08001274e5e3424d8495061a4b7c1b9823f24ce004c07281fb03ce46f472e848b22c639a21b9d1bb0ab60dcc0fd8531006a0674734ce9d2e622c32731d1bb04d6171c79c83ff284e4c8c1168db5230200049d3826d2f125e34731874127ca18e47d493249cc734149a694f129e631446978cb70406480a6dac001009e36d442a855900624f4c1cc949310ca362cbc74db590aa1564000804f00624f4c1cc949310ca466c13593a704da5e3469dc30d1a76337ebc28f1490cb21542ad85592336000402780e101c646ec13593a704da171c9e1823f284e0ffc79c8333012239f41c981cf07325e34b7584a32e52227c8208fc1079f51246b1432785a65b6416a409d84423f12000c0010c72382c136826b0c4e02741e7908923760e84193871901aa2194afb860f02be591c6da4865a37642ac4328f091e8648447484865a3763b3c43285732101219601180412376471c7038ff91fda3f247eb81cd07c60d840f8808324f6202494893731ee90f3e04e80010c72382c136826b0c4e46ec1d0832720220e843898719079e57dc307964702be337a1e7c32701aa0f3c799856f10ca49ec78080471d0e088470395d1004a3bda432d08d0e320b4c7b88f14879f423406a8245202e15bc2c383cf24f639540fb8021061e1a442d08865100e3d847558e071f8d3956153979700465e621e7c71901aa0b4c7b897911f86008c7034327845a171c99183ff1e72057c7f5409da37602741358627064d02768dd809d04d6000431c86130e2609b48cd8f4d2b0e0a9c72d9010813b46ec04e826b000218e4afe86271caa466c42a95870ada49ec15383ce9cab09ac0008639013a5d3c07080e30e421c64705826d045a171caaa83ff1e7202447f581cf073a13149239647233502768dd826b04da382c00086390e265d3cafe86150c26189c8cd88550ada027493d82a71cb60f3e1e78e55048a3fc272acf031e190f3e7998143848a405a04ec8550ada1c64afe80e101c639541e7809d02860f247a085871cc63f2a04ed793013a091478a409d9e1602748044143a336227c0a182ab1cd2091479985871f9539a68ae9017043e3f121e7c0d507fe3ce468297931cd209141e78f1a9cd340148588f0a9cab466cafe87210e2608b42e3955527860ffc79c8019012234140e78feb073a396c36982ab196249c473484991ca93fae7f58d24ae9f000431c815f2335533e1588308902f009c70343cf879e205a908c221242100068dd80009c0f0884703515f93da2edc17e8b8aa27739948af400184d609b4384873d0e82189c0008327211236d61d0908d01aa36d493d913b0b8e3cd480c8ecf215642047cd81f10106010401185731ec20f8c94881cd10124dce08594cea2770ffc79c8d2f19e634c40f2833f0ff22134ba38d269b6b0e846da92331d7e3c8c83790550ae63d843ff874b277612149b984cf20d536d616882d30c1e0aac1ab432790aa156492183270b8e36d4844919b212249ec153913b1e6950ce036963ea277420471f8f9b215e40b43afc8810ebd4246bc28f229b6b490c8558f35211242047f18587043e383a193c0d51e72422484888211fc50006135826d1c161c24383873d0e82189c00092c1064e171c8088cdfa5820c9c2e383a101aa337c6da8f1524f65e5c7938ef500820f84bac815109a23cba6dad7971e663c9c111921099bf171c1d0908d01aa091466f978524f65e5c8068f7900820fa4bac81512f39337e12282d724660b4c16883e90c1e0aacbcb8e67201a0104bac460f83f207dc2ac8db4864f0e841ff8f391a5e31446798d311732349405f860f1fd608b4122822f2e9e337c1018327196e0a0c63f865b22750006135826d0e821c1c0008f4d9e9a171c808cf29048a403a7a6c3ff1e72341479488550ab6466c122903b201e) (q (ReplayFast.packedGroup 6 0x4e9c4508e0b1675306e3388c1a980b418460282f91419418617d82ff13fd40465fb8be71fe228027fccb3513ba0b8c5984feba72e11449e64de5840208542a3cde50a8d1a7e39e8e0b0d3e46ca7edc73d0cf65d4c31c867f24c139b69f393a726ed3776455966c9a5730545008bf726ba3032692c6392366378a5ffc001186d2fe61fa942296f70dbc5a389ff17fa04445614b4786de2ffc4ff94b1180d1b5e5018c1b027615a6501963517f1135626a836f08462fea26ad21b17f1000600085690be2179c26a9473230247d4009826b269e18dc13680110c6a15f48dd8b470e224c84b678e0b28961b5ca379589246640ec81e8fd12072022c80046d7800215f42b485e7168e4c8436b9728968f0004a3991bb0afa4b048fa801304d64d3c2b491e70be213548c0863704da18d443191a90d925acc5bd46d7800215f40fc82a728e646ec96091f5002609ac9a7856923ce17c42f384d5230218dc1368299006a004431a86912b6e5b8c109923b0d922d1c6ee8d2a8ad3135400094730c6e09b4135857d23ea00d400886d7042e15842b491c909a239b22b4c6d7000247d4008826b042613542be81f906061344135800123ea004436b82130afa07e4181863728e6460410b85470d764e9c8dd8035258244ac26a826d0b9231c47d4856919ee2c046a2970b1a8d1b5e000947309aa09b42be81f923ea008431380d50dae34947ed84cd2f1a227c7e890451d6e14c48244fdb800247d4a398d250dae135413680351cdb1a745d18cfb14da0be47364e3da806294c17d8a6c9a4b1b5c000947309aa4b048fa801304d64d3c2be81f9054e0c7c69284cd000215f40fc978d2e5134960009473237647d401a92c122561354136826b0b9231c46a38cf718a62c0467085211fd51b5e000947323761354846826d23ea008431380d50dae54a47b88fd1208a3adc81c85731c0d1b5e0008d2507921a44a3991bb230218dc2be81f9053247d401a80210c6a189c06a82a710ca2c0c36b863b0e1a3f6c2c48fd91fca3dbca9246d7800215f431b8d250bd207e4b7191f5002609ac9a7947325820a9c18f918128de218c1e491bb09aa00d401086350c4e0354bb686d70b023ee494c8fdb092a5e22692c00128e64b048fa801304d64d3c31b857d03f20054a0a85fd229a16e42dd8325284e0a5c348800128e646ec8fa803509aa09b4135857d03f20a6471e8d2518a233cc1ae94889c7b571c6eecb0310ca377411080a71e0114c62b88e0689ab09ac8dd800128e60e849d39181258218dc8fa80350042005400986350afa189c89585310be238f42b1858121220e142c888ab289646a436483cd08aa2c7c26a8fdf1d9642941108e2e9c7b38f4298800128e6460431b857d03f247d401a863524c25dcc3609729055d38f600085310be2179c8fa803528e64b04895826b23760e849d383a5230218dc136857d03f2008400a80130c6a189c71984c50cfe158c2c09091235238f4a2583cc8a6300048fa947304d646ec1d093a70042189c06a853107923fe42c09061202241fc7668fe1254300fc8b392798af242b2808ce2f1d823f648088e06a0c3189c000947323ea005401080350afa07e413691bb074a09ac1d093a7258244ac29883c91ff2158c2c083851c7a164484690611d9a3f8410e84db20894186313800128e647d400a8021006a15f40fc826d23760e9413583a1274e4b04895853107923fe42b18581070a38f42c8908d01aa48ac2b9906105a6227c1b98eb6a0c300048fa8021237651cc13583a1274e14c41e48627002a00d42be81f904da0e94960912b1ff2158c2c083851c7a164484684da9c7b12bc8dd80d50d2247e47ed92791c7a418495092231d9a3e640a79044a5433b0481c814f1f1949e693c8ecd1fc20874822527989f648ae76082211fb13f6e3488299054e21945818fdb0442381c71790118ae2420a7edcfd91fca3f6c0974ff9800214c42f4826b237651cc1d093a7074a460431b857d03f247d401a80110c6a15ac36082af1ff20e4cbc684c52e513fe600091f5006a18dca398635230215f429885e90ad607e436082af05ae46ec1d283a1258244ac13593a7095e09b414c85c9018e49e4b6e9565139e1a4491d8ff910ca2c0c35d8fdf04424042298c26b23760004a3983a1274e15f40fc91f500224ffc2fe922b0b765e342984eb99fa6088475c522ba3760004a3983a1074a460431b91f5002215f49ff94150bfa16ec40f94272a9e48aa941c19f034200bc9894ff9964e57fc7fc9468964f141c5935011a4364042912c1bf012e4482908d3130f152dee1e68d2a968f2dec5c38b4725422e7a901c4511d69471e18d8101052d46f62f685e70c6e47228aec3352242007c0e7810105a945363419646a23f14845805119972e0b9c65a50918702382a808cb97200b1cac9414ff98a1a53246c9419da582067227dc57309f616827f8c1392c693fb69609181233e5b7a7f5c22f22313f2e6808a7506dd3f2607b81289ad3154c6b44fc78406228258fcb1f2b4d3f067e08aaf0a2e2aca7e0c51b2aa53ea625783a32ab53dd68d084ca9e9b0e142654f43876a509a1aecb992f363142097c573025e0d72781d70d1e060bb417a8a5e9e073c0c3b84033806648927a0c6890b2d3c26344948a9e070bfc17d8a269def080ca444eab8c3257f2748d6db1711) (ReplayFast.packedGroup 6 0x34b221ec02b0879524e2799688a4df30a4267868d24dd523658984271615522e71e95f2a9132c4c2cf8b14a8d70a0c1918711064d516604a801ea89346dc2a354439ac62ea42cf8d60a86308442b554278b3e26f42158d78a41700549055423983a2ce42cf8c1ea83b24fc2148c22a2b315bc8ac4da9853e36a2a02c5252a09195e2878656a3df077c8f7536787de4d9a9a6c1dd26994cde23a9336a807179ca3551bf800246fa652c02d19494fee28f977685cb1ccc1724e2b81820392367c02b1c5503e601a80f885131b3c144519583b246529e9c73f17c54f463989716a38f0c14bb7464d8c9a471a2a3c2010a8d4e6e000826ea71707549e84e578af2395a3d8c2e90f614dce25a96e8a6cf16ccb83534d896658ca99cd70d2d6d18b625d862ca5e70794a0e52e584424e6a95bc41d274d33fe67f8982a31324ec2148c16a1831834b074fdb861a322c01892152f3e34ea4c5c2ff13153ef61e491889f475ab486283e31eb5301660295e488d711ac7de4fa19aa210a44cf446f9f4211bc7d1435f805a50c41af4fa1a182431c23d8fa09f7b11c47de4f059e0a0ffa655ccab1fb54a660b19338a49f0be45145233a2420b42913c0291b853a466828e90a30b158400c8216a2332f045c682fd13dd42d617d82f915094246bc08b58a0c30bdc68a501185e20bbc5474ff18202073a144c289064115162a289ee9fb729541708a3a947f0be41708a3e9e871d043584a61a2322982705d59113f1372632c92209a57075c39692f29a1b1bdc64bd6190a65303e2ff84a8981702441214c07a44e53349278c9697ff4d9c5ff4c0181fe1f3a5ffd6590a32146c58b4af59a1a341c52b8af50e564c225bdc4af14ca34cc6e48afe951317b439e926122fa2a22021c50d00852d1ea56853c941f27fc50794c913912cee01a948c966b08549fd82128783024c1e046d780aa085a26dc5e304810eae17c82e113f90dce398865d2a3e5c5a19dd3a707410aa6364853c84db45f437941ffa37a45da0b5c10503fe114a058c123024a007a000c16b00022774000826d02d62cd40588b430e660aa41d5862701aa077417e91170fe2460c59d91bb06e502c6000826d02d62cd44ee82a90162571459e851726ba2ce45a2958718890aa6000816b166e09b416b800102d6277436b830f061a2d0c2618b3503ba0cec3f8918316761fd441b83ab2b8a136c8dd850507420dd4a528b3f092a4f9c59e82a91663325c23d922089b71b5c1d584db07451b5e000816b166e05ac000826d05ae27741d591bb166a077419d87f507420e941ba84af098a571459f96e916790eae000816b13ba0eac5a38b4287570eac02e800104da05ac59a82fd09861ccc36b92e51fe21fc459f8b3123062ceca264b47800209b40b58b3513ba0eac3a080b116f60b8c5a34b7b80ba3fc45a3cb310d061ac21d5c05d168e05ac000826d166a0b5c4ee81dd06761fc48c18b3b0fc62d0c18684c30e66590419a92e5026606a459f868d27ce0c9c13c8b3306261aec35f88632ef22d12135d40522a505ae1d5800104da05ac6028f1504d603548228b7b237640e25bdc3e3005615cc7b088090eda02ac9f580852002171c81e416b97fe05ac1d5826d0002189c06a8bf716f6280417c906097ff0eac135862701aa05ac7ed8b7ba3760dcc34fc69f1d9a08747f0469f8446087c7504373a08a40e475b857306e505ae1d5874128e605aa1d5cb7b04da0c3c14c830d0d3e0eac16b800120c246ec93d978d054e2ffc6078d2b17ee2804338813b0e6607741a0938b2c6a58cc3fa922b0b3a08843ed8fe51ed23f34320866097a311f423490788daf1ccc1a0469f875636d41d58b7b09b71a7c846826d061e0a9c13593a7061a5e3426d93911cc60e4c00891f48d3f09ac9d38381211a509c136830d066a0c3c26d81ab0e22398c34f976d0ad316ec1dcc57d0bf90eae60583ab16f613421d5cb7b04da302c187830d095e15a470580e101c6017416b800104d601b4037839b28e6215493d82a707564f9473185590ab658fcbbc92431cb65e3416a915d02660ee491244d587c20fa479343b989aa10141dc850506de2f445fd8c071586300419780bf29ad135636b83e509a9302e2b48e0b01c2038c000826d04d63d0ca39919b10aa00c41538e630ab2302c921926f257245727a1c5691def46ec1ce456996f615a41cc84d08ad32dec136830f2cd2013c13593a701c2038c02e8b7b05ae0004136806f072e0c34a398855054e0eacbc68e630ab20b545ff915d072604ccb568f430ad1302e5fb8bd317ce3bdc6054b7b8d220b5c136826b168e2dec355901120c234ac96381f703f24c8c184908d25824f9400a855d2ade0b52830c26d04d6000410093a71c16302c5008bf720c22f4a808cb470e82404484891b30c7246ec0fb80112b7942465a392c720231a441358d2b1fb74e9c6dad1bb074134ae14c91bb24f60a9c6da4b7b968e00041368d2a968f2d1c181919a968f01747ed82d7000209b4808826d00024244071805d0e8201b403784c507320e6c70594730e1e4f9431c86f1216a10142828b7b168e0424b1f50b58dae3ce470190b5248e22d27edc00104da12bc8c28d2b9d6242fc7ed8d2aa30b12bc848c741217e51cc31c4b3b800209ac59d8b2c8163000425794610d0202c2830c1dd1142461419d4b3b8402)))) (q (q (ReplayFast.packedGroup 6 0x407080e3009e5e342a993571e0a481a064c03115ea038c93d806d2c7e0f048dd80e1000201d4186826f233621542ae947305ae03241e386f7285e5094a5e83370a6605d436481cf027e051c16191f90ace09921e3d44107ce31c41e78e68819300c457a80e324f601b4b1f89cf078246ec1ce837501c2000403a830d04de0cdc8cd82a710aa156ca3982d700ba0ffc2028c7f285e509429494bd23c6099416180c9003e0f1c07f962b1d6a362c70196aa98ff10147ed95230a692bd61e091bb218501d61e0919b054e49ec16b830328e600c43578e4924aa42fc137833710aa156c8dd805d15ea01e495c8c2901c2038c027804b04ca154c03a96212b8a0904782816f18fd2bd635790bf04de0cdc57a800101c2038c0368265073a58fc7ed853b1b4e09047e591e3012214026d3c3230472369a7edc3ff080a59648f14af5a17e599413b43c195ea038c07083c1061a09bc19b919b054e21542ae947324de3f6c37b84cb028e57cc0e780ff2b1552f6af8915b29793f6e07196be992f40b47cd90af210238fcb6d8f3495eb0f04a3982771cc63f6a1e0d65b10aa15742ad8031233646ec93d94730d5a0c0c57a8d1904de4a8c9ab83c125720f0c79c8cba8783038c070833700da1314b1f83c1280e3ce4aea8b31192e510257ac6ad2cb609bc19b88550ab646eca398d1926ae038c57a92b9185235a6782855295eb46eca3984050a0a0ffc01886ad1a32038c070826f2546596c9ab919b060612bc19b88550ab649ec03684c52c7e5e946b481cf003a04ccb6c8e4915e9481e6c594071f46481aa91c1751b7a5b3a7e5d63f2a4614dc1f38fcb06fe31c4aea4fcb9f961c7c75a56df87c642020b5c14702d657cab5fc0e12d7e132ab6dc75f21112bd616b805d15e909c619b826f84e209ba235c46b08dd13d68f1841c89db13b427a83fcadb310141ff84ef1b815b5e365959ea10b1594842537199f6167c67c510786de33da865d75126e13cfe30c85e92eda4c8410885969c074284317909e87cf441c1f34985885e108c4c243e787ce432c1f48f3e98ab18e48d98e02929f31544a749c58be209da4c3c36f2ef6261a4dac9c5084e10c44da5205805e065c0ca88d495f31a040af873b2c5e14f21e0c5e1078248140e7924707852bd61b78af515f10f060ba83c0ada313146fa56cfaf3e073ab5fc06d00021a340a395f327ce1d1c0e7918f09ed08a6114859f0f5a226435352058ac2481430e56b7822a044c4e94d23a90a18e268cc26f254609da57ccd191a462be452e4271800209c2b56c8f509722682903ceb52ba9462e07e92069b1b462c6c64d878972361ab55cd89151a532c6ca56898e8e207ab43c7472dc159b669283fe8493029c1245659ad2614d25fdc42917f5595e478842914ad57f60df96869a53107492f4c7f9a5233cc0008afd197631fca64967502be34c2a71c62f1041504e0ba850291ef23dc21894e2a2bb1a0c8ae4fcbacb23f2a9b0d3ed084e28fa57ac42715e947c69b093a696a71dc4afe877116a60bac4f04d83ad76132a38ac29528261c524e2c9c50852360a5f7d1f105ce2fbab26c4231849591e07e801e9fe317fc2548399095903f607e8ff08947128c24c839cabe744fc1cc9376a0bb0004ad685fa9e3f3c248be43fb87f6107cb6b4c07881e1d62598cb31180d0b664f182d913cd0f4e82e8f1f2be60f4c78d55fd85fe57f25accb5905ee27a2b20cb371826167c608563585e65b42981ca2f0972326263ad30318e92f762c386410aa90efe2df83be89ef13dc6004b2f97ba27ec17c8b2e98eb28ac17c8c749c33040407e8e190521290e2df83c485b70b6c52149ffae1a0b745ba42ed85e60bb44ff553385e60bb416d8a36a4272d0c90989dc9903299c640810f160154b652b842714b94c0e17982ed14a90aa639f82a88b7f16fc98155238a6a10125b1cb63078d51b62249522a49f2efc218892498ff298c6968c7f15fa1cd4a36518789d2113a4d2d187134a10a46ab4c91885e10b4495495f992210c4213895ea47b48f44ee509182b6077ca964f03a1225e049278c72991f323c2138c9496af3c0cbbe8b5705fa54ca5abcb57172958ceacf83088e0b1c14ac448f791fe109c47b4def883610649ab81b9038e37baaffc2ed05e62962afec2e9144557de47a843114f1322619a8683103d2576644843112b92f965f285c6abe7417478b55e98e764722af3c73b0de5579619a964cab8f0be41708a44ab8b4d5c7de45f582be17d2ad6c15f0f35569e8fc8eb4ab2314b40d04ccf85fe0b9c6674e0b9c1629826d4c47d1b51562e27684529ff31a0c9c143ab87563fe2ab7cc032acf282caaec2f9168122ce2b0855b0aca22caa00c4cb22924f149bb50f5abce5004b554be5a6ae17821d5c3ab17ca0b9c4ff50c38062595c0384fb5a1863ed423e90f4a847146c28c8b08981705bc60546af8e221c1c3574fe99fd23072098d423183e280c0988be8a6e34dc4202540d87fe5034202445f88be438a51fc9ed16de0b8c5c545458a8a28fc65782e714b132ae65595e8aab7267caa9c4311ac1541658e84b913a906ee0dd8198a1475c6cb0950858aba17da71bcf95204e428c71b8f2f0ebe4212a79d07b1f2a409c8518881213953c658d84291225502ea0596bf0862502aa6bcdb9083d53365d58431124152b65cc8d2f0b3e) (q (ReplayFast.packedGroup 6 0x41ef81ed1f7a08f468288c6919732c46b348c7ac2207b411e95eb1d2108f61d283ff23c65274b4983171eea073a0e8ce630c4e09a43a283491b3e07440da81b705a608f446382db1eb1231e9f28325236618e430983a1074a3ba414c94251196231c1e193c10032348c24a853b09fd231e77483c9080a141446680010c4e2fc459788c697e32fc408480b90ada308465394e11cb610a404f8ab09cb75c044964ca7a97a3d2c1738cd9194e2bac625822f266530867438f331e4e3a2c7804bf198422fc4a5e89851e9530867418bf1930a5382466c0010c4e337c4638ebf1d4e3c1c75c85b31f86177c8a88f6091970c940008f3907fe14ec28088cb2a46337a465c0010c4e2b1c4658c1f119a30845f8893b27f6430211ec7450c72184c8d98d9f04d20e849f283a50002171c11e8fbd1cba396c1ff96951a462cec29d849516622ea4586899f1832027c7834fd5a08a3adc9728fd09eb70dbc5c64f599d6e40e48238f1526ce40027a4c1e303b2238a77dc8930d4126167348fb11cd2053cbcb42db930a0b6c5a94de99bd22ce26efcddf168d19562bb865523553ba625781f0879f0f3c25f84bd14f53afe75f8fd7044241ba773d1192432296417f8d1499ff1c34226498b99fe0be44c54cff91e20bec48049e3a16a295a4c2c9e316a507264c28cfe838b07240e242e188f20dba16cc2e105b24ec2705c55f0a69298653095c71c153b2676480a701462442764cb0d013e267a75dc91f013e2ab2756c2e914750e2eb28838a9cd33de477a82451f3536e63a291b29667083c137405b870e016a0f8c6b503e22ccc7588b3697df52941ba83a2966739a446481f11d6236e4b20906891931ad45f748c7918e232448a8aa3168a2ccc306c60d23292fbe5f7800103e23ac49fe8ebb166e36e650082ff18252fbe0f88bef1b725182751d56f05f2451a73aca05141537a660f82ff1405309e613894689ef13dc0e74bef83e251ea4fecbef141a0ba44fe4b2f97de52f450647a58e9a18bc2a541f1a37607c47348ec923ea00d4820909f04461e941d289e88f4b410473a8ec8871751341c58de90b220b4a3add4532a320992304c2090c121e940519144843b247c2188ba083e339a45978ee703e203545978e69043a46ec3ad8ea321e63ba48628ff51d5a15cc745824d1e92171c8094ea39cd246ec597821d03e203543ad95b320263a8c7ee909f1d9241ec1268e8b0b8e3d223adcebb20d6452c8278fd5007e56cc8b341f1965e39a40f88273049a1d6c773d18520251d6e73491bb0eb63a8c756d0f31dd243147ad8ff50ae63a2c05186089d4756cc84f8fdd1d924b9410487a5100e41ec2ec888c9d174cfc446475b9d7641a48a5904f0eb63f5210ec21d230a3ab482082231d16571210ed5c1043a3fcc7514a398c4655520f8c6b5000239a459791bb1472461480986370afa47d41d28011004200d40f8948b04d231fc10b82130ac23b9cb8c96fc9dcf480c6a28b9d05fe299a0f8c3a51d7641a478e904f1f0a401cac5857307c6112c0f8808301ba2024479876d00c202a408592909d173d64122901e947346ec7348a3923ea008401a8e8a843b087c10e8ee69d1700041d294fd0c4e3bec7738ed51d163a8c2c4821f07c638ba77dd4fd1fe627a477d891e9fe7088c10e8ff2aa6710349a782690da6227aa7ecebb1faa41a4110958a947339a45978eb12026189c8dd94fd0002522c3a282691b3e4f0c0798a3916d72dac4f44a399e0e28e465ec2e705fe32f2a7ed14b29f9548ea919533175a57c61758b6ca9fb3aec7ea90691e3a413c11094fcab8b43cc1118ee8ab1b09bc44f91f104c9404e79790a1048a404a756cee91d160914756558b9d763c7406e891eaaab0344132491d91ca24b417e891c96d72dac1758ba2a3e351340e391930d160b4a51cca391e953c1e8f88e839d06088c10e8f06999f333c0905533aa460bfc662c2e71989548ea918a7aa30b0964147826f01e608f48c2823a94730ba451c5523a97a5386472842913d952f617f82e911da10a451e4eb99d72414aa20d1fb036a479a147c259051d29b651c82e914d94fd629e88ab0d1d4fc6008965ea56f397c137435f80160d7a937c26f04ee0314132523da6ae09ca909c5bd0e860d2464496150ead481e01380669f8715cc2bb906e9cd31ad47344ea7a0123a9c1108fc2a3e33c8474282211dfd430e8f883a29cd346ec7344fdb838209927e5c0fd052d39a61d28e289ccb4adc92f4c278852309a701c269274d376e9fa8f24965f3ac459749ff84de212e0f380c501c91c062eb81df0e6214848b994e1200a212c34d87012b19278e4ff89f705be278a4ffc2f713fd31aebb69664944f099413942d9ac6a0b62511c25d2aa90b86a998c6b144e0b845114c6b85f20b9c6354db98d0228226d3cdb92af52cbe35a8af50d6a2cbcadc9040965f1ad45978ddb15ea4102597c6b51b322cbc8204d998d6a38a257acaf52e1a29b417a8a28894f44fc88e84a5094e164c9f84271866209c263fd6a504264e9c10a81452c9d2d6604f8d9893f7484cb868a0d05ea27ea597d70d05ea29b257acb591745159e3a1874104ed0f1e07e829485db2cbc176923c85b75c3417a82da878336e420c40c9886224b203ac03128e649ec42a91bb233609bc2ad855d066e0f0403a830d019201e495c8c291cca) (ReplayFast.packedGroup 6 0xe5420c526181a60fdc94f524d87fa5ac48f18013003a322c40985950741489617f9740a4335af42654ff5837e071c7fa5213ab2e549a487d4f10862243ca7852118bd617cc3759770a41b088c77450cd9386048486682ff2089480e76b80dd1d2d47c6989819ea3d73cc4765907d1fbe182485251e787fa478c04a85c7272e586c00f838326ad475e04f8f30a3271c2c1a450439efa410c0c48f1481eb03d42564d9ba212415a069cd9b232609dc6cd927f258e132c8eb920d01a60e828ebc5fb0e7e0cc4bba81e9024a3f9c139920f1c46475c416910f033e12b41c39312a3af48148d0900681a7034c26551d18f660b428e1c431120d0286050893e9b37366c8dd8fe9a8e60e926cdcd9b258e4fe4bba85fb0afa46eca39951922fa0e8413b83310e7e0c048e186f29c37386c29e4d039fd210bc21689449313340c4c451c38dda1bac741879a9b374b1c157857d23ea005413b94532a324fe42fd83310e7e51048fd87570372366c13951b980264d3a7a4c105089a114c9f3825f01fd366e735875a8523077c7a4410185260a4408091e684c7098c93348c79b36231cb5951b7ac56132a38ec7090e39464e93f839d074a013c9175021a9860c92770cbff2435117e22f8ee0853b0a748105151897a2f1425a89f690fb167c43e514b9e6203747655147a326497c1324ebf83723afa8a2c3810c3e106288cc16d012d1f4e3e98f36a1bf1e9c20d861f0721256e4ad8c82a16b10749d390b49f673ecc878846921bd0cce19994c3247544060f49282a1ff51941e240cb8196107a87cc1750a05303e245941b181d43ce00f80cb2d891d462c887509a8b350c2cf8d448eab1d540cc50e99f1a054476040d386fe2692029c05301a5439e19a86c1267a1e9a76fceeb08ca3b7a872ce2321294336a13876295c70194a4b4909921210c457150c983d258fa863cbcf0a422ada862d06f085a43fa860c12524213c7e78f8b46943b12dc2618a1c8d471cc435142438bc6090a694cd290741336e66d8cfca17b56b4376871ca173401c9f84d399a7232ea66dccdb15e142d620d8419019e574a4d8c49524bd26964d889a4a12b07040dc819886370afc160831b0f9a073a69ecd4f084e34f275dc3b129ae3aec8db4415882a0e82648cc912999032e065975ca0df4404696428b851648fa416c7091059243e213890ea0d70e247a050698c0e18145a5495b8862256a80fc33504be0b0c803c197032a073a325c6eb0c965b5243ec72f10fa1a9a66dcae519b53fd604b85fe9fdf44747f795e48637073c18d83c69fe71b24b764f1f8e263c7a7edd449042d3f5638691fe88b343a47ea445788ae11627ead0bd08c243427dfd0f9219211948724f07a12a42a222fd5e11da6118476d445788ae117c23b8f0688bf115c22f90c69f7b1c247aa446da8ca04147de4459adee11b4866845921cd3ef6190831f0c96515a7d7d2ef1f2d3e96ba4830c9eeb0a2418f91db1fb53d662168ba88c9b4fbc32648618d9621827aac7110e322d1a326c2152caa19342a34103820657ea38ec7110e321c745a34d9b8b76366a70cce1905253d4e9ab911d14713d2e18080749e7728e488e86f89e0f118485c495d93c6257277cc3c92d6614cc1e64ed9886212c425f88fa93c710b4b5c44f7828e1a3427b93768d9b42d468582ff13c5177e36685de87e346e476c83f11d113ba67df924d1f5e11947d24e1b8b8a0c6470d87568a07157c2814ed79df23d5479d8f449d7f07040e58ddc931b486c802898c9d77070418f4ea797122abc92b8ba892df32fc214896e9d233aec59b46a18e621a8214ece9105420a747bd4e919f3a0a6e14d902e964b00b40138e94951f146c1b74a2d811a2c924c5c98b23ad0bc65478a5905e228b2745c0152d953a0e24d93f493fb2eb4af889ea8f8727f48e8419b8f861f1c3c281b302b205840cd498ba3864cea48ec98b1239396e2328f529963132499284ac83a307449638cb083a309c40e84d6787020e2426441d19ace32c40e887410d6a09bca4f81d10e821ac433f96532b0e0e848c982650b7a15f48f54e558e5655e48cc4d6783a2561c3a08cb11c8247d42be83db002a472490982ae9a47241c2148ac899630744653d5872cc930860f1919897e30fbc76b4b2f9f7a3412466c905125e2b9448d48c98b66505a0e8c1d109a22322366d15106c1074636692c703a11ece0e392248d9b07443d983a10c6a47d400995332b1a1ecc0e8857d23ea004c31a863704e20f6c46683a100020d246cf81b90d3e1b342f892610702248a366c0010d9a17f4b9789228d9b1b341d248c7811e073a366c4cb0bd20e841bf8385168e3954366976c8f670744963862703a20e843d988c70c6a18dc1388269069206dc8fa83db0026005446682af269e4984a20859105a61d5a3d9c6270f66231e137824d118d1ece13881d107420e9431b8635069206e48fa857d00221ecc9ff85fd0b76207c3d3966a8f67074431a863704e20f6c46683a10f660e92466c6c1055d231e82290390ae63f523d9cf4d2ed91c3e3d98f608a7f3c9c806824521010f7e2cb853e847b0ffca168f05064907460e883a10002189c68c826f0e1608f413291f1113e3d6211ec1d104de09340008d190e7a0e841d2825b047a55943138fbd0e1e34141ef470fa8ba10121efd0391f863f5211ec70f1dd2))) (q (ReplayFast.packedGroup 6 0x852616cc2d27fa117a9acc36f1725050e0a190aaa13b5e1c3d08245013a405a7cac7092d8d352639893b49a6b352469a45c58b8a08fa091c1e7033e048c09293589e5f3e54797818921394ed639a8c3c8a6f47f4b49853687b314ec1ec83ce90c31ceca1288611c914ec62fc85bb1b4d4eae265838709a14e66a3b801ea72f079cb9341498b1a56c202bc05702914e56b5493d6a72318bc7035367abfa178a7b7c2bf1ede073a73ad5072c2636fa347c0250a61191e265956909a116460008e7489fb1e6c299849709f9128625085910c8e1a3a9acd395200d4d362118d76a61714d46de853aa423385c13248ab91560e42769d3e727220e4a22dc45b1da53efe9088ab68f9b024c7df87cca4a71b2c7244aad955a2c1c2cf8b049a8b35145ce44f589ea3d4a903d6bb2291480e28d851915a9463681f904908ca40e2899c059003d332e665842719ad3486a3296950a69342e68584271a41449668384271a2543462138b6e9f0f414488a8f86a19f15f4a29420b9d423b4475b820b1d5d407e83f901d9fb2420c811820b20713fa604983c29fbf15f42fc4fbf89f20f1218bc09101fa0c5c9854fa584c2536a7b7c091062e516c1e34f5b8e3a12b27a6c29f21593cf6582842d15f93c7eb578f019e0243442ba90ce9e0315bc2b890d29c1744cc7054ef9804e4e64903481ba24a206c122901c9dd3429476582211fbd027604e8ea89d0315e4a544e0b851215aa6f5c0e5018a09ba2edc57b28a509262ed82489bbf581c216964c973f2e7c2868aac95f7558457d433583ca0cd25c0c16d221a494c52149878b220e4a38bc56104224e44120974289ab135438b483f813e1e8648d8f328e2f5b7c79a454b80563a0221cc43912910f061bf83c0866b078ca3342099ed20a7c7e641aba58e06ac183807507420e9426286ad04120cd40d5830700ea15f48d191f52bce565c0d08013002a1c5c364917d2d963be41c096b117010cd60d58303060e01d41d283a1098a1ab4104827723ea00542be91a303420dd4257807505ae20fc13896cb16623efc19a948f2462019454894c914b1082618186ad0d560c1c34882770c4e141488e84af00ea0b5c2be91a323ea20fc00a827104de46a4b65824d07ee10744c38f5b1d2e3ba47b782090f42152a4c3c5051d32261a4c6d357134906ae6e481ab258d24be1388b4683573fa40d585ed0bce1cf41388635131a3d2c1868269275624ba4c6c3a10c6a06ac4c6830d1e9a371a5c0cb3103422c34539899f2df22ea24c6c1ab0e7a18d413885e70bda09a41d093a7125f3c7c265491b9d0e0884780483fa3ea0a9c0088dea8ca3027c73041aba8e606aa19acae915ee2c749ac883e83574b1c48d83a507420cd40d5830d09963e941c282872ed906ae48d830d066a17bc2f4932103560e841d2918d0b2a5db48fa801309960dfca2f96b0866b246c18683a5066a5e342654335866a0b142be85fd0b72218a0d5c50512360c341588299074a12bc1d082d70b9224bc2f485ef26422e04265838506fe468424a976d03560a1c32893a70d76407c8fa80211cc2261c74b80dd06de595c0ef898c9703246c49783a507420a9c18685ef0bd24c847d284cb0a6a1654a2f976c925f246c16b8505074a12bc1d084cb06fe0dbc0e4491ba69a17bc2f483a1060244743a28331074a12bc31385c923ea0a9c8d18011002600846f58269269e377c2828e0b09963cf41bf8b47092a1aec48d892f240604845c09367178524be74c812103b624bc795842919d124be2148d7a92374e5c74b8ee91ede3a64298891b125e393c4725397824226fc0ef90049bbf1d1419883a507420ff4265838506fe377a705c3a1074a17bc0088deb0bd21d1419884cb070a382c5a34e999d2e3a64774536783be3cae35f9004811302247954deb9bd61254a42534d86021d1419883a50742505431a83b91d0716e4741881e8c431a2c310533dab6a295a998c46320992336b9a88cc96574cc45958d708dc31c9c3704fbf85ae0ab47df46e78e561b9a4d5c423085e26aa595d3310a3e2caa2cbc53d0b2e157a7dfcb312e5903d609693b501e9116622c8fbea6771cbc3948b2aa6670fdc2818534a64f0e849d381d0a49b142428e8d929b8f0cd49264cad995a371a8f0c2f723c111ae257846a8beb00042fa4ff986063fe28acc3e922b14bbe17e934ca53f033c993506b8c3e41aa325c5b90c950aa619882a88b830504a3642638b82098a390c70928e9022623e8088815f1c8405752618e4e55ca102c29f04090d562ae835490bf162c42f46538696194a926c73d2ee5492e294976aa4270d349254373897a0dca8d3c2d7234d2c9e59394689b9346eca398dc9074948462868bc88ec71d8c2189462a19b188c7aac38321e530b66198acb185a2ff428a8d2a995b0bf465643838706032a6e4c57d1b92484c93082770662034c7aa873f105a4f4c37982a922fa09cc8dd924c9eab37242be80d30bee16ec8dd83fc9b934984a39857d04ee0cc496380d307f237242f5873f0dd6132c5a38f5504e60f6ca05862104c20e8424a9211054e4334948ce9d1dd2087c7b74dc9a4c2270c06983f928e615f413b83312c2626d48fa83db281600441d0839309361254b7083451b9243328bad4d922e949862be827701a64984909927f0b7617dc39f86f322fa0e0491e527f87fa) (q (ReplayFast.packedGroup 6 0x4c02b934e959f05442399272959b265403a4acb84263d2caba4ac981c2368a455cb4711552b1e3a2830e8a970d84446854a958b00b40158efc9587290c00e87ce958351349d3917085e30bc4560901120c12b063b882fd18f12afe9cb8abd83ce01bca1941c3861e531418641bb838606ea32ac3e10ca92aee6c584cb20812a8e4ac930111e12726409827290e721cc9de49079c821bba20ac741082902860508c1890b31c2c6cf483d838205bc908431b8636386241ac1a11e5e0a323c1c62f0bbd0daeb38836a8c3f079c5228cd1097e077c0008cd70e6a0174037806d04e203849898b77039e04cc3c191bb0c3d1e0e5bb8a45196a298497184b08c3f291425f81df0002335c39a842d198e187c3c288490a92332c282850707fa0ec4669461fa6ea359c17f8c6f2c7a336230dc165248112362758c00872f000403c428d8c362b442168ac7072e0a3448343978c3610c4568428d958a186c568848d051a109c5648397018e446c61d461b80020a3456294571a462b1c94a839689af19040749216891b123426b44df82720b748f744d7920e0a34a2b8431158e3114568448d958a123456544b185f20cf2246c00115a20a34a2b8427158e2b241cb80c70a0e446c56744158d6218e433e867f2ed906b633886bd086e4e2441a8837107a21640d69286851b0a3420a8ad0851b2b148e1800115a212342138ac9018e0dfc9579457158e56145678acb0a0e0a32246cf8b159a180430b862315a22aec197873528ae10c45638907018e27242468ad3154619c42cf82ff2c7652cc4e0889b11260dd441c88572b0a4e2426b8ace891b2b2c25f81df0e162b14a2b8ac7082a2b442188427120e2b24063848d02be2b5490194d3051a2124ab192af106e0dd45668679229a2afa246c41515a210c4483842715921cd4a2b8ac7158a1c4c55e848d09621414963962c89632a8c17980c7097e077c2a4828d10924abc3c28acd027647ba246caa3157a0bcc5ef80c715aa480ca58828d255e2b3220ac0010c2e348a146c3b1159e188c2e383b5074e27240ef80c70c2e2b4439a84bf0a92211441d92cd15820a34037806d01c64e62146c3b1159e185c56887350c46187c30d83b5082a171c1d389c903be1c4c1b38369159615ac25f8549108a20ec9668ac1051a007c03692c106490e5ea2b8ac709620ec4567839709be2b4439a8431120e59d49c789c906ea2b340ef84b90a92123421b8aca872f515c56383b1159e0fcc1fa8acb072e0e54b3a890708622b44b328c4515a62b5435e975a872f515c56383691eaa006c56589c9097e3d5c87783972cea241c06e80711dc90e5e1cb8ee521da037431794528963515c563957b0832241c1ba81e308622b14568914506fe137c5668395072e2b2c62284b115aa466442488370cf22afc4e4813b294a124c2478ad30cd610d43a08c6b2186439a26fd45709be2722373cb071089137e0008d23158a4c6c0008d230c2e241c0f18ac5158e12bc551806528ba10641d383b1159e137c56684c515a62b2c39882ff0a0e22ec1b79091109221145618bdf0f0a20ecb6692cd157e03cc56044df958a00046918ac728ba2eec55d832f0c2e10641d88acf083e02cc4838aa300ca12bc0f1813b2c6e2b0c3a2946115a60bfc96587810f0631148d988330eb221dc56a8c3b0b924e2426f86e6a8c32b1456396650bde21541d0545d954612bc30b8001120e0dd41bf8381159a04ec571963715a62b0c3a18c6b2cca15942ae81ab2391516e89a9628a637516c98d8acca8b70e7455186170002241c1ba8ae315a659940d586b4a52b141430b945b07620ff494a914506ce157aa2dcacf0a0e2b2aa2bc42d085e514e5688001120d51261b78cf8855320b415454278002573aa0bc73529a9505626181df2e2605629fdc0012b7d4fbe0f5849b1fd945eeb6c83ff22f614f28f5c1eb233d342637896d91a1931d60008dde971300043df82f91a112d6e63a8b8913d60bbc5ad51079d3a575a11bc5b3046d3a8e3cd83fc9ce3000475185909be30ce41374dd983be055c3c288490a92466439a8bcc9acf0bcc9ba4c15a9ce384a583c83b2599198e3408dd88b33166433148c780f207c2390c419083e071c46346b98cb2547ca6944559332027c58343df8e1a2d1c22a4333853e39c218ec259230a4c8a02bc2d7066e15f42de8df1258e46ec8fa9473002600542068721000218640d58c150e820c1c18196e328de0cccacd828f0d720f7c18e92690bfa015c0e78563095e00540f6961d0a0a37846b390dfa20e3a645cd4057893a015a60ac57d0b7a37c48dd9473258e0a9c8fa8013081a1c8419b800103561864b49863704d249a412c90df182a17c435c91fd0e3a06d4220898b1dae1e845ce4c159be24b1c8fa8013081a1c841348259182a437eafe816f28d60c3260ac5bd0afa47d4009840d0e4209641348637237651cc96382a7000206ac30c96930b920b5c86f86bb102e47ac5fbcac5182a34ac5fb51eb902e093429a91eaa1bf57941864721a3ea004c00a8011258e0a9c8dd8df10afa1c8496391f500261034153857d290647f40e081b52c491c86206948323fa070436594532d2616f419b81ab04ee09741a293d30a7a2d1c1fb872121be1d8a9ebc52f03414f06608843112714ed624a8f40951341ac5444ca9865a0ca46544215858a) (ReplayFast.packedGroup 6 0xc441958425153622d409981b3077a0964b3980951bde288405f86cc877b05d417d8dbd012e0ef466944258fc60cac44f86c322de4b4413c822d084a1ecc1d38e1f1dcd109644f93dd05ae073c16880930cd642d442b86050d990c4e3469149028e4e0c13c81cf116a05849898a9b062627620b9c06f00da03840718297059e041c5ab800121ea227c9ee82d702e6279c21289f10d1a45240a3938304f2073c45a8161262627cc4e383138d864aa49a88312884b000414b90f502e627dc4f3806f00da038407182cf020e227c9ee84850ce209bc12c8211180a109400f91211c8636ac4e389f325521fe442695ef2e2910964f38425138e57bcaed91f0884b00744fb872f13ce4aa43f8842513da10741de90cd13e6144c682442593ee1cbc1958605084a215c68286c31b7a27ca0bbd4ef240d05ce0ef82cf0002456c14b90f502e62e54397806f00da038407181070656227c0bb81332242051c3d98b8f0ce218f46828dbd076a2e445c581670d8618148e6885b1072103ca52463d852e000421690f482ef0a5c036806f01c603849ee81cf02ea2d5c44f82d729d609bc0bb8f492be505de037806d01c2038c14b82cf020e05cc9ee81cf02ea2e443619313155601745c795ef10823b9a0b9c06f00da03840718297059e041c195800121ea227c16b82fd0e6e05cc0b081bf02ea4c4c5e48ab70d864aa43fa87f1106e1f8c189827922920b445e2866b0d1604ec42b92430c0a2edc9ab83752bde124a0b9c29700de01b4167889f01c603849ee81cf028e0b1c165912100020bf416b915b23a205ccaf7921a82e7000487a80e30a0a4a0c7df8427077a2eda083c10702e62e145bc82fd13c905ce5ab8001113e0a0c6d7881a820f2d5c44f93dd0c7a0a0c0bb801f01ee03fc0b9810682ef2d5c44f8283000205dc40dd15b063d18f631e82f905fe337231eca5105f6291a167c297000243d41bc82cf052e09bc00090f500de0b5c44f8b572d42433430fc4270d99180e35f81d302c61494b374585a1ea0de62168d04859f0a5c44f8b5700de0b5cb50806d003e161430f82cf179e0de45c24585947e09ba1bcc9f7172a077416b889f289a2f1409d800121ea1ca45ab829900ba1afc88b87f50fe21fcc3c2883710ee30142eb973d2dfe228c31e83792b061804302926f10362eda1bcc72906f2180c2c293a88c7b2f144fb813b0c7e18f4af784909147454423d9592859f01bc16b8297113e2d5cb50806d003e187c1678b9705ae227ca268b8f0ce22d5c00090f504de30142eb88a3147e1b8c5bc4a3f98f208e414187190e265442451c0010c0218149378b8b10370254abd46e38d7e1cbc9d48879114618cc34d86e2859f000414b90f50e5e01bc16b889f16ae5a84036801f0c3e513417e89f913e219c4167926f012a1c8eabd8b68859f0ca438c8601059e09e414189e50d7e4ea442e87f10fca4b240d283128c3f0a5c5ab815f000249bc14b8b5702be01bc16b889f2d4201b400f80952af651cc8dd8b2e852f0b5c07180e100da0004138861f0e762c1c35b82d92e36057c33e8d59155249bc07e88cb052d187e037806d01c2038c30f872304de28fc8cd827105ae51cc8dd81fb0d6a15741cc84c5280e4d5c53080951035298616b801f1ff203dc9488544947f1c8c16b80012b0e49ba391c72324a9206e1ff8b888e470b5c000915b04de01bc03680e301c21c8c00f861f0d6a12bc1cc839b098a4d5ca398a3f19ae44648c380e119ae141403e800101aa07ec2b68b891b7a39c4530921b1b46386440d862f1a3a41e270cc17f000203546428f2d1a3a11943178f629b4705fc8408c851cb63d926b3c0012a592986000921b224928fe2028b888c3f09c416b80e301c201b40378a3f231e356430f8a610e46007a530ca3f00da09c48c78a611ab30b5c39d916d0e09298616b8a6100de187cb6883ad003a28fc16b86b50736348c8fc947303ee07ec2b6855b07f709bc9ab807d0002456c13884d507f6122c0bf800101aa573c5d8853f190a57e21fdc06d01c6463c070806f055e2af416385a319ae3a9c45a83fa947f0b5c5308a3f1a47157442a4a6187321ad251fc2d704de28fc583944d00de01b407180e122ba1c8c00093570d6a561c8fc83ad073649bc04a8a6107fe50d2530c06f000217ec8f3850514c134364fa8b69884e27b2530d21b28122e4a51fc26f04e20b5c07180e100da01bc16c861f2e362aa4388867d2315187e2a2800127da09bc53085190c3e279c213921b147e58ac1d6461f85b21514530851900024fb41d585d701c601740ef84bf0c3e2da409c8dd91e5604240888b7924e22aaa554c27101c60384036806f0002057c57c926f19a2007c07b82ae8c3f12fc13880e301c201b4171925715524d7430f8af921822af266bd30b2aa214ea597c3ff165d334e0008d0521ea10943668bb699a3491c51642158e221c242a38214903b18fc40e4ccb8e763432420c13b03a6144430d81111081202e745880a894b3ef42524cc786ee072417d89228b7316e49004cb58a42401263cc01d002608e44094c6f88fa3562635c3ef2aad30ee15382bd1cfd3006150928097bf16f493380e503d609ba5bbc57b07ea17e21b8c57b06e101a602080688e1f1c3c11a4b078d065c6a56ac0dd109e51fc0344ad381ba4e42568d1bb03a10d7e1af8ef880af)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc942e3957b084e2a120b9c72902f104fe123816b012e099c19882d701c60384036806f00020bd41748173153e291451980f3027e007c0bb8a970b3e0d2438584b70426109c5434213883e0e6484f417382d6025c133833105ae038c070806d00de00040b989fb0f86282c079813f0b2210b417d8de882e7025c07182d706921c2c3838727048e0ba40b5826700da01bc00081731426290430385d70b3e084c3198a3510f236bc1929183045a171ca43957b147905ce123816b012e099c16b80e300da01bc1bc82db049258fc0b982ce86f303cc8cd4177812e099c19882d701c65a941cc817684930ba404b826706620b5c07180e100da01bc0008379143e275c5278a41045e4e34ad1813f0fd22a0c3dc82fb049229e21bcc72705d2025c13385d70b3e0de450a89cd0c0e18cc43d8877108629321bcc5d7012e099c16b82131426272c57284af2d4a287216dc2f5000227ec5088a2f04262892123c16b012e099c071806d00de27dc4fc800113ea277c4ee82d706921c1c385821313ca36bc19285c70e45084e2eb872f0c0e1afc1bc416b812e0b5c071806d00de084c17f82eb02d647ec123826706620b5c07180e100020d24383870b05b62e0c5b3813f085a2df421382fb16fd0b6e0008daf01e60c945b985c72af64342123c0e3012e084c17f82f702d60cc4070806d00de2d546d787550426000499c82ff01c60b5c04b82f723f62d944fd84c30e022a9a0b5c0970426130c16b95dd02d6084c17f809701c60384036806f00ba091c39386bf05fe025c133800105b62ad41468aa50bae181c1bcd28d0d2a1b8a16dc0970662038c070806d00de01740008c7d2c7e1414084900702663762123c33100022ae498981cf23e258fc0998505021237620b5c21302c6130c922800104260bfc16b8097048e5774a0b831104ce0cc407180e100da01bc16d8bc306f204fc3468147270622d40b5437985d60bfc00087c30e022dca16dc2ff17860cac17f86bf05b62d045968b3f0c0e48d216dc6bf02c60bfc3808b4f22e61fb4978424782c6084c17f82f7248a2d7a109c001048e084c16d87712e1a505c5e08313897e497485d42db8426091c04b82d70002577416d8bcb16862f3c2eb87290c062f0216dc2d7012e577412382130622099c19880e301c201b4037800105ce0b6c1898cd9027e10b46b882fb084e3612189c00100de01b407080e305ae025c1988267048e084caee82e705b60c4439483130f8604fc1bc8de91882180c6184379812e099c3e1821306220b5c036806f05f64962189c72903a60b5c2eb8603199e0de41888331027e0c4a1bcc5d70e5205fc595829723a6029c62d431386220bec6bc95a318c90b6e1888c3d18d2367466a938d045e04fc3f487b90f8a0924a438d6d05f63602109c0970002084c99c8bcb05ce0ef2109c247012e0cc416b80e301c201b403782130ee20b6cb868b851b5e073c0998147062647ec5b24313821e074c02e95ef02ae1e1442491948427025c19882d701c60384036806f04260b9c5c28daf06921c1c385842d06462eb421380fd1eaa2eda109c2d7012e5774133806d06f20c4c10987c316ea175ca3990ab043e3f8a189c09705ae57741bc824700da01bc00080f317ea175c18992b119cd0c4e07080e305ae0cc413395dd01e604fc17d842719d50bee96c82fa827f0074b50813f1b564e0c3848fda85f7007c87983b50f665ad2123c09705ae038c070805d0002091c17d970d05ce0c4c1deccef01e63352189c097048e017407080e305ae0becb8682e7066201b403783bd15d6367cb1f87070e1603dc18943bd812e091c02e80e101c60b5c17d970d05ce01b403780f315de367c0b987070e165a84189437999e203cc66c4313803e10b421383132af643cca168ce6862733240798cea85f700045c28ab72df64bfc4ca85e30a0a042409995ed1bb1091e04b826705ae01b4000824717962d445a18ab72df62f3c39482970a0a4402123c311012e0b5c036806f02e6091c3e1828d059e4322123c2d72bba0b9c18882670002091c8648d9f22021c9428282fb16765cfc625829719a90bee16b82e719b20b3e07c973e852f181c2eb9328848f00045948adb13b64cec0bcc22f0d7e175c946821f048e1edc46c4173812e099c45c9242820f074c7184097852e05cc08382fb05fe025c0008d0a820f05cc17d82ff012e01bc03680e101c60a5c1678107231e000487a93dd083e4e3c85a96730b2a346c0bc93131c864d4c1bc4179980a0e9c17f800121ea5e8c0e98735097205e4682911b15f6347c373854885f7025c0b9806d01c20a5c167918f000243d452f859f04de0becb15841f14b60e6425b909e85f7359c04bc17300de01b407080e3052e0b3c5ab889f27ba0bec17c831313b24c4c0e79121230a025c14b889f00de038c07093dd00da05cc17d82f90626276498981cf2242000487a80950c3e0a5c44f806f01c603849ee806d02e60bec17c831313b24c4c0e79121000243d49aa8378862705cc17d829705f201bc03680e101c60b5c9ee889f000243d45ab82cf020e1cdc19592a90ff21fc43f78313003e44849c18dab0cd61a2c54d92430d86215c3028a85083a0e9c97b431380020a5c87a806f00da038407182cf020e4aa43fc87ef0fe2075c0b1817305f60be416b93dd113e2d5c1898a950e6e) (ReplayFast.packedGroup 6 0x4822112d02d0dbe40a210ac1971b3e5c2438589c8832f09dc137861904c906560ca8197042a08940199111257209c42d2422584ea481210ac00104e24812109c221225a38720bcc02d16e105de08d877d276504c670b8198825b46242178423127903de20c82630835038eb2e85a081c300049fc80332376433c8a383a0812f15ec1d2406f8af2199a036c0012761011e162821504ce0c32019d473237600cc03a826700da01bc02e80e107322b2c93d81fb23360a9c2b68f4b060e025c02385c707fe3ce4071404781aa135464b80f71f1a41d48118fd9201a3c9c1a6804701d2489a07bc0f71dea3ccc786802d02ed03de00080d51ec2326c3ff880101061f2c3a6900f1f8a405c80d8ffd1ef234fc723862f25d1025e019807523360a6403781fb0ada0a9c93d806d04ce2b2c07083992376025c2e384d5015714fc7348c9701ee0d2c3ff880310da03fc0a19159201e3f1480d8ffd03de190405540ff9e523cdc7998f1117ba3c3207bc53f089639a204bc00101c246ec1ff83992ac650d48dd8f3901c20e64ab183ff006601d48cd83071e96099c04b805d000203fca53872f0b3e03da07fcc591aae330c101822524ca228207bc4af04561eb444c80ad197e109c66140e3800204c2070c03301c23d2c8cd40e1806601d48cd830701ee51ec8cd803300ea0cc407180e100da01bc07f812d027f43047e4412da33603dc07f803300ea0c1c13391bb073a4e9c1a2833101c603840378001106a3f74096814903f615749fa84ef08823ad4b0440ffa37600cc03a80f723360c1c1ce837f18ea0ffc93d8001006601d413391bb073a05241bf83450662038c07095d71d6a03fc250881081ef00cc03a919b060e46ec1ce834504ce0cc407180e100da01bc000927b03f60a9c55e855b027e3e8c80985c701ee4f0c11f809107fe42ccb499695003a14dc1b287cf21da115ca21413f806601d48cd83071b1600cc03a806f03f6156c93d919b060e46ec1ce833101c60384036800106fe04fcbd281cf09465804b029368827f46ec019807523360c1c1ff8f39079d04be0e9928a825b0ffc79c8be917aa080c59c40f98d820c6a07bc25119a236bc465967a806751cc019407d8b762dda019d1bb01aa01bc03680e101c6025c09f961100fa00cc78780f91e2e3c84791862f1dfe0d2c2c481f30ae636ec000812f1e4a0e643208f1910423c6c07e8f0b012a171c5f2801f26ae503407b8ed72bad03f62d99157283103e678b8f211e4618bc77f81f31b76466c14c812f1e4a0e643208f1910423c6c0558ef301ee516466f40ab8ae6112c23e9213100a173c3a9407d812e09c4b088033027e038c070806d00de466c15780f7003e01f480f919b00660abc03781fb0ada09c407180e101aa00ac1b088090eda02a40bf8fc8806704fc04b80e301c201b403780d501560e64019947301f204b466f817900fa007c07e8dbb010637ea0bcd611042608a40bc8f210c5e3c8a114d0550c5e414a109d611025e05e482a900320a63f4c8278f0120ae45642c4869925cd05e67e18c9a825f3c8477f8f1d1e2e376c792858908e204ba07cc0ab01c601b407c8179083a55ec8c9826e82f322e41c940f980de01b407080e3012e09c407e801f015600cca3983ff073204fca26837f01f23fd40bc823904de4c8c15591fb1cbe2af41ec904082f309c407180e11a463f2a07cc1cf1b5e03e4a26898705a503e67e593c70ac6192425483928157025c07180e100da01bc00080ab025a03e482583c90bb63d3a07cc0ab027e025c036806f28e603e2096d3e9012a591a07cc0e301c2035413891bb01fa007c04a956307fe03e47908f191e463bfca718f1a81f3000482380f920b2414c858905e81f318bc6bf40aba8e6025c0559611079235f2055c097208a025c66f80e101c604fc036806f01563c646dd8f0b1e463bfc2c380fd0ade18bc00f941900fa21a4438886b22621d2c403874d046e45942d08311096e03e478e8ef30736112c78b40ab812e400404b8cdf01aa0384071813f00de020c109905b1c4e3f5c1a6804701fa05e40558dc30ece1d2c8b28485025a3e24075845120c904b6155812c82f300ac014905502f23e22109c0830ade18bc8ac886910e221ac898874b0ed6201c3a691d901563d84188802901f23d9c7c08f7f0b1245941cd85a1096e3e120bcc2ab238905de2d98782827f4eb4071806d000204fc8ad8259230a511c516828f0692490c16382cb0e0e1584a989154827f04fc03680e3231e4eb404b80e100de4954a398cdf02ee46ec20283ff0402452461b817924be50041ce420181fa0b1c6eb801e82f3107c1cc904082ef025ca398cdf027e01b48c7820100ba00040bb961118ea2ce460e8c1f2b4a4e3c60d822882ef025ca398cdf00da463c07080010066107c6ef41738432158c7e5413f9a46397c037806d01c64eb4100809701c20174000826f22b604fc8cd9473237607ec92a86b519be15b42ad8ff9095e0e642629357280e0fec11287af0f1205cc157810902b616420b9ce5f04de1ad41cc9357233649543418e412a9a00048ad809728e6337c8dd80f9220d04fe5839254812f0b5c04b8e5f027d05ae0b594ff154d05ae0879540827f025c16b80e323f605ac04b826705ae038c036806f0002091c09f8a9d14422834550817314a236bc1a487070e16)) (q (ReplayFast.packedGroup 6 0x166618e8f690b1246ec7c68575004e08842e28ef5014616642eb94fa8c07199c93588a48b33009c2cc8e2e8b530ab42d445df89ea09ca2ccc34b0aea17642e68e050ffe20143cf88750b31171601f8221004e381c2ec91668b5317247344457800235521bdc0011aaa099c19881eb068a0aa42e2845706f60c0459a82a7053246ec78f927b07920ffc1fd85c701ca02ac06180c12db24c921bdd27b237600040fc919b03ee0c2c2ac855d258200541bd972b09a2569cae44457825e0aa413383072336183c991909c825f4fec0f58267006646ec154834500020cc407280c3018204bc0fc83a10ab20e4cb4b917b286904be0f5803301ca030405992c124f64e5c133860300020c1c18082a7063e509c2ef812f084e16a2097c267068a0aa48dd80010de2586422b86bb1b825b6479c8b7d175627ac5d68aaf16da058c8348631025d180e99180e525820a9c060967a88af115c0f58e2b23760d1415496192d2a1bc4a1382671b823ce4b6c8b492e962df22efc2a90002177c3018bb9293650d2301c001176a175c2ef8267169649ec1549019045e26545bf45df84ce2d2c1978001176a41a44f6927b05522ac42ef8bb90bae1ca480c8f9b045e043c5bf8b5d28ca0c1c1808bb3176e2dbc28a86bd0ce64a122efc26716960aa43019019045e177a301c001176a49ec154834503d617642eb8ba717724f5c8dd83fb07fe03940478d088bbf5a545bf45db83a64e8444b88af045e1e5c62342a9a37649ec1548001258e0c1c71a95c88b8b000469c42a9a4f607ac019834504ce000419882a927f255642e283312eea46ec963857d07420e941808e830bf10aa6019939703d6039406092c104ce000419891bb258e15f41d08307237e4e9c2ed83fd2d6216ec15485f68bb746fc01983a10a6e191c2658f09093656b499945c58066039406180010716171435584c5103e3fb4ab58e788b8b025c1d18e792a9e207a2dcd1830fb244ba2dbca01142e299453789d12b4629222d4cb4f156a2f34ad18b8284af04e410180b500ca22dc3b9876f0fb6460c15d870304ad04b66ef800102590476074864102391696296810486ab15941aa44b183ba12c2288c5110c35164634395708b1b145c926453780660e92289c0330fb913be2e292d6866f146419b405180a21f7a276c0332c4d13860198e2a827f000409f44cf8ab23aea254d43d196102be2c680ae894315dc2ef449f8bde3cfa206c0191b790eee39585a8870700441c143b9ab5e3b7a13ac56304e90ea635e850b09c10cde0ef84bf23310a0e216934c84a710b42118b1a827f51cc09f805780ae47d209fc13f03e1090e0198267257508fe21693ec827f04fc1d4840c827f090c19b825d1f3e1b2c09f85bd247615f4af4413f8486099c7cf94732582070c365825904ba0cdc09f85bd0afa4b1c8dd83db2a42094c8fe889f0ad608fc3cd90430506133c835937e85073c24265423f847e1c743a883a084872f7c2de8033257508fe38e946f099d04fe2de81e704864efc1dc8c0b047e4be4933912b039e004c00c91e9268a4794a7a905d0506127c09f43b98772079c2de936c8773090c13386ed109600cc03a949e8487090c0f385bd0bf64214b09936d018a079c07283f70066107495c911109a2132473e840d1bc2198c01793668487079c12185bd24d20392121c033237216f4264835d03ce0064061814504850d76019807684372d6c68295b71955033e067821b20dd033e10d9349019e34c41ae898b043601e44c78e8686bb17b42f386170e8a0cc40f496c104d21c849d38a8906ba218caf28ddd1d7e51bc5c087a686bb1c44375910b033e1f343d340cf819e086c4c7807906ba58f4963435d93163a1a067cb99043634bc067970914c601e44c7898b05fe3a12067c21b2692185c36c835d04364d2436c93ff0c2e0d0c13487450662070406787df0772105c1b6857d258e468c8fa85b90602425400a92dd0f9e540a1dcc6d906621c8420c83bb07710d762b487a6843700042fd826718a22e6419895dd0e7e4fe45318d2d0afa4b1ca3991f507b645f4bb383010022086c69794ad196e0d7439787b11d4a05447b942978e520a5a0e2c033000234e40e283fb00e910962f9917d168d0e2e2db8624838b0714019827107160514614438b871610940e28001006634e456486810066000488892b9094212b49f0838f0ac2428c78244a189da114c5b185630aca1574ac38e7907fd0e2e0e2803309420e2c6fa84a380661342250c033000234e402e83fb00024e04a9f8cf5113e1cc40ee833d0fea1e1465c81391c520572212c033225107160e2803309420004a9f842519e9128601980012a7e071416b845705fe397c9c0445780664fea212c2f92b7d07160198001084a33d402e953f03ba34d40e28441a51e4b2a212c001006634e41fdc1eb066200cc42a947318524ae48dd855b1ad10f6614692030a4230ca1dec57b17f10de630b9667035617bc2f483f507f251bc93f867a86cb308c2eb8d7a863723cc2188a6a85f71cc439c8cfa85b7578c7d9426b87de15dc13542cf88522eda165c001191608fc1348074858f03749d1428f81ba14c213ac68528bd098e35e850b200909468a48e6b289909262ff8f5a848f21540e842378ab2085a116c22d1b3641b2116c22d20c61194828422da21211848264229902a) (q (ReplayFast.packedGroup 6 0x465c4a6431f855a0a9c2e4857d2376056c2f480010356015c00b82890be218dc13886350e1a02240e5856323ea0044002831f060e0c0c355923b043232a49fe80470b2e1aec67180d908490c7e00081ab0999072eb7184a5063d02260ad8635002e46ec13886370e1a015c14480010356158c2f491f5002a004c008805d0afa001415382ad07220e3c45582750d7605f40448c71094e1152044c271000206ac2f880250b920a64997808904de39b4183834327fa011c04181cf19c60cac059841701b20ff44cd899911e6141439385da811300040d585f100ba172416b8269083a3d4c1fb82b106c230b43288046802f46ec0ad800101125db40d5805700ba0a9c15680170b2a0e2451c939b07ea127a00bd76d0afa005c2f8800100ba1724b7a841f099e0fdc1d881cb0642218c40b867f0b261a248a58ee911990226044815b000246ec0d5805d055a0e3424fcc7108ab264c6068b01107e2e721c6c089054e46ec8fa801102b600040d58455071a5db42be8017000a0ab49da849e895b017474c87a101ba264a24fc4af00ba0a6416b804709a21a441838b031736437c0c4891a88ab02240ad857d002e46ec15382ad0b9200040d5976d1f723d04266831f9a9638dc83d408982b65db48fa801127c639ec2ca886303c24e6c24f80890d5e0c32044d1bb02b615f4bb68595054e015c9f191f5002239ec43187070d76005c00a8013000a0ab418f824b011107861808269166902262e480010be206ac02e84250fa60224b58914b166251946068b0119c2060c19580d8811300040d585f10792172416b850507ee0fd49cd8bf7093e32a40f0809f1e4e3c446fc808883c32bc458481e11151109616b890b13360d842828d2b13020fd618384cc86c32cc44c9431f88a6524c431424ba376056c00081ab23ea004473d80570b92001415384ad26ee06fc59a831f27fa011c13480831952058c06c8993022223ca0add1bb23ea004402b805d0afa0a9c0ad91bf049603848c0926f04de39ec29b83a1223a1654181836113620e4c1fa856b0bd65a221fac565210a3e542124361a36e14da140ce812e45092e8dd857d02b646fc153805705f647d40098011000a009402e82ad05320384937826f050210747a993572dba16ec15883030e2e092c2fb856b1cc2373c2c8864729e50a0607091bf24de39ec8c082992ca209f415883031f523984b43879b09a253ca13ed1bf24de0c3413e82192c36492cb09424b82a25a9c533415b854e46ec02b857d05f600140d5827304ee0c1c1808f5301c74ff40d585c905ae020c195804702c603644798997123e26644b6899102a219cc302887c81b3017404f81d50fa63c9c788824b037a1eec06c814b0365011eb25890a800b0ab47cc8047060e01d41568e95055a001477a408383560d82002c2ad1f3a15c4023800500ae15f4183807506061a44041815b23ea004401c826f049a3cec13e81ab04ee189c9728f8d05020f5c2a5896901c50a062c0858704320e3c7b6427d84e200048df926f043239ec9fc8ea32c25020e011800501060014023830706061a441568f9d054e47d402b826f1ea6004c14c944b07ee3dec7c695df1f2d056e1568f9081070fd46be4005855a0012023c2ad008e00160028f9a808f03b42be91f50072015c1388047035600048df80e124de0c3404182c52b5a5a1a070c343233e0aa2041d1f50072011c0d582ad01da0e941d0857d237e0a9c0008057053249bc137830d04220ac404183fd0b7617dc2b58dcf0c8e1642041c26f0afa00048fa80391f3a5dd403680e1136212145988f9310523dea023c2ad01da3a54023817f055a47d401c80571dea3de47c68f99010615cc06e8c84808f0ab415380ed0afa47d401c8057000a3e74023815b04fa0c041408e9527fa3bd47cc8e9108aa03742cf899685f748fcb098e0a850347d4010862704d22cd474a8ef51f320a3c7b4427d938a3a5477a8f791f1a3e6474880dd010615cc64289991302266c34c970a82b70f247ce829900020dec18682b11ef63a547c68f990c8238142b98aad05f6273c71a87ff0c061f2c290955f04f9011e138828102b600048df905d008e49bc1bdc343233e0dea1f5d23f27fe382a1b0d64912ed0a06077815b93163bd2077c001237e17e42dd957b079a32ea076c2ad000a00c48fa8f9a81b715d4333926b114d00161568f99055a3e742ba91bb1f1a3bd401583ef06c2200c43688010e9a001402e8dcd0b320b5c3c1862f22b2153c2d585ad0b5e15342d08f790dba1a6434988570f02056c1658a0a800b0ab477a8e9501ba0ab406d8f8d1dea00147bc8e951f3a0a9c7bd85991f3215fc01c80230c8203b47b480ef0ece5e849f540efa26208d412693a71f1e0d342c3855481db00fc1108ad481b70ab477a80051ef23a547ce8599010615d43ae4005855a3bd474a8f9d0b3215d400291bb1f1a478c7c880850eb900161568311000a035e8dd8f8c800b0ab477a8e9500463e741538f7b0c8237342cc829907de0fac0028e051f3100163ff88090f961db4140800d01da001407792fd01ae036c6504599855a3e641568f9d23763e342ba8ef500560fbc1b082ad05323e742d482a71ef607cc32085991d2a0c747b4858923763e341a585750b921ffc402879f10ea16c42e7806f1f2231c423285c72cb63e4c9ab940d17c9) (ReplayFast.packedGroup 6 0x3b0213ed12901fe005c840427586de33ea125c3072439090e16b94252936588c556830706de2bc20c7c0ff225241fa07fc0450792001415380fd228620243bf87fd2056001407e80450792450c404877f0ffa0a6401691410ffe005cb57835b0696008415382ad1d5e40b4812862f159e06148138e5304860c74b9980fe81fb005cb578005005a0f24010844b10121db48568ed1215e18bc0c28fe5063a406c4278f36808b008400b8005054e0ab414c82d72252011407e4185844253ea022cf1f07920ffc0dd824b08961ffc40288030f9621d443680450309049e0938654808b0f2478f844b100a21d43ff87cb0696011479a8f371e2211f40de83330c824ecc0e9831100de1a4c34b91e3031e155478640458792112c404876d005a037402290af0c5e213c703822ba0360c747f2404581ba0f24225880510ea1ffc412847d06be0544115902d008a42849d98691099a121424a93b7213108ae06e847d06be05440a5810b0302112c402887510121db43ff802d069618bc427828f1c7208ac3e581f31a7e4ecc05e832d0d2e44f20c2c8651d0e3b447678eaf0d3206148ac847d0c8206f469f833300de04e40ae933525f5092e7668f1f111a1ffc40488050f961dfc3b68875215a40ac8558f33160611f432080e91a7e0ccc427867300de32cc97d86dd23a908c607493d881fb092c793400f8c5e07cc1a680410b0e0c7480685b301fa1e74a0f8231001d092e00b8f1f0792008400282a7053200a476090232102420c83f80dd03e603a4320862f051e3f6412590750b0e0c7429f900d069a03f2125d11d2ca20ac420387d08487001423e83c9228620243bf8299005a047c00687fd02361db401082a701523abc0328b9c84573f3418e8ffc831f058c0c78f330f1e072e2c193a8837706240b08f271e6e3cd47378f1082ef42940c48f3282c300a4012802d1d11056e5e89220826707a40cc40ef8f2e2274a404045a102422479a8e3f008a40b2071c5750af24202070c0890739036616d95e308f6118c87140ab88de4cdc235847921e1015e34c81768043015c03a83070946008402b807506620d141a1965b095e00c40fd855b23763d2c92a805d002e0a9c156829905ae01e40388c8b11aa058405580d91fd2315491e40d9a53e3ce45f48c17140624ec19680b70272076c96740ab80ea322c1a280d90596315479c80aa81b3263413940ab9e3e02aa02bc075011200c40fd855b2376015c121839d00f1015e02b8075060e005c8098e2901123bda02bc08923760e7402b40898062013cb348083806601c2010c03103f6156c8dd80170042015c0198075066201c4645804900960d0c0e78083263e3c12041c07506860cc400b8031237607ec2ad802100ae00cc038804b0092073c9058c8b04e64334782405780f23d2c5f38b3700ba0b5c0008c1100ea0c1c133964118262f4c11585b90f5100860108033006207ec2ad801723760a9c15680751916482c02b8a2304823d54b498acd2d2a527429a840280af00cc0188071009e0f2400b91bb1e3e3d2c92a82a7055a0a640554021879200c40fd855b002e46ec78f8f4b24aa0a9c156829900ee013c03a8079048602aa00bc017000a0a9ca3991bb008e46ec15682a7000a15f400b947300ae47d40088013010606ac0108089060e03647668ed11d8211f46a240d9855a0a9c002857d002e51cc02b91bb23ea00440108013010602240d5829903c23b3475081ef0b1248c40bf8ed11d823a1c757847d07c6262c32083f701c1022691881ab04e2172414c827704de18d431b80e3235203641e48e0b1eea16541088ca901123b42071c26f04e21c4473d8a39264a3b446d28ec11d0e3abc3af8ec281b309dc76686370c6a48c413885c910c646a432583c907ee3a5c32280d91d4207bc2c480e19da23b0475488651d8a0a042da865281b35a7c7688da501133b047438eaf008a3b0a041c271000246fc070926f1cf6011c918905d2b5a5b7413e96e106061d1a023ced11d8232947574017855a15f400b808323ea004c0449095008e46ec0d580d90bf659e49a440d9855a15f400b808323ea004402b81bb0342425402380d92a321e6c73d8a2681b3005c15681a10dda1bac2be808323ea004c044944f002a004402b81bb212a011c8dd81ab0bce218c31a8e7b264251bc38e83df04ca131c6a583d12a0502262dd96b32b2217f2041c2ad002e011c8dd857d054e015c8fa8011002a068429583f727ae06ec84a81ab010617a431a86370f9e02240cb84ad060e38d45ce4089abfa06ec0d585c91cf65a7cb9281ca8107584c2fb827304ee230430e4047802e01741569396802f46ec02381ab00ae000400b857d2eea01b415491f5002217d402e82ad04e249bc73d905d000215f42fc85bb2eea01b41d083a5079a26c459895d4808f005c8dd857d00ae011c8fa80110106546402e827106f649bc73d905d01dd020e2be91bb008e005c2fc85bb054e015c17d800504e609dc20e83070602038a023c057002e46ec2be8005054e0a6400083eb131617247938f371e223ccc23e8573037a19046529525029a180c3938083270a263a00bd1bb00ae005c144815b000206ac2f885e90afa172400282a70c6a18dc138870d01120c7c38d871d168e09d412593fd008e020c09981c72cfe1aec671832b04ca16dc06c814d1322)))) (q (q (ReplayFast.packedGroup 6 0xfbc44688090eda213c7bc831d1ed23e640348f9b0aee3bd41f7888d10021d343ff91270442162499f8e1d23ba3df41588691000a0c2a102c0691f3608141f48ef4840b08140198e9501aa01a47cd91bb1f1a15dc44688090eda3bd44278f79063a3da401f8c6b04423e62109c57f10a908168dd800100d23e6c7cc862f1a5a00040348f9b0c5e30447c680d51dea39a41ff802b0b8e4a2412c840717423da40e282211d2901a603494731d2901a677a805d1f3215f48dd8f8d0ae603747b083e30ffe20243e591390eca47d40e592c700263df40f88299044635ac8b380691ed200240058f8f28a24e9c1308c85223a16547bc817f056208142dd856b0c760a1c13f8f7a840b16547c890b51cca4f2c4d8825109a65bbc376853483e70f8c77a4037806e10120f0cab5013e2d020e5c005258d06f659189d515660bfc0008b210b3e1cbc57b84b10fea2254b1d8b1d0986109c21681bd2e6e2c0458c8b0d061e2ba41bf80c72b0a481a0dec9d505fa130c0008b21084e0dbc58c8b01085a4e3c06392af161a057c1d88b26837700cc846418f85ee4d7a050cec901420a320c0c589042505e674c812785065752090c121138e04544f0411fa622374a08ec34f010a1d3a07fccad267a2a1207ec6730d4503a62bb824510e65062071c5731461021e2b98f6080df03a408b40578b661282022c04d1ce600cc91740398e824a8a010c0052389005e002919a801f00044fa40058072003c00b90af21060f840078f37001e00e4841806f215a3814404876d002e42bc002802500ad003e14c8005010e01bc01c8179037a41fc0108299000a0114043806f031e00e400b80e302f206f4320802501d208c483d84d50c5e0a3c7ec800f037641d483e93a7023e0934234911320f2403424a80fd1cc9008601c801709aa00e414c8005010e01bc0bc81bd20fe078400b803901c6021c3208299000a00840888667111621b4444874d111e208c3b5804500de063c0bc81bd02a2052c0c481810c5e072c2ee8697024d00860f08039053200140108045010e01bc0c7801701c605e40de818920fa0094156811d18e2056c83f80e301ba18bc98380ff051e40341d08fd901fa4e9c24a8d2883c31b6401c8299000a0114043806f031e05e40de818920fa05fc29d41cb9c5a0374317884f0866403489e84070816178483b41bd88fa00f20bcc039031e01bc0438017000a0a648408881210211f41a58e3f01c6190401280e909aa450c94081790ffe05340a595ab05021f2c39381e10665063e00b818f1e6906ee2ba80250a0a11ec36f83e50dee04745d78d6f00ca00044d4418f808a35f400281bb08fa063a0ddc087000a01bc14c8f27007b15d43208025050231bcad586dd0db61ffc40488010efe00f208fc00500de009404380e900420a643bb811f05621de488e874d1fb248acb4e418f808a35f4793415d896e583a06dc47d005a0d2c32080e907de036c453928102f21b7436d87ff100a074c0c087cb10ea34fc19993b302724bec33987e70fd61f943ed81b310ba0aec03f85ad040901be00b80211d9e01146be80211da215d4043800505320b5c760806f18dd049e2a785a081fb13a4a224087854e40bc0228017000a0a64043902d024e40ac23e802d0aea0d8c4028875044a03f2043c087054e0114093cd7d204503fe6988d2d01df5094b1140398072011489b4087810e0a9c817800508fa011400b80ef1a4e0f8c78940ef87c2349a043c2a7205e001423e80172d5e00b4022829918de1ffc4048805104a1dfc43a80ef010d03f6317812681df03acae584450a724502043c005054e40bc63787ff0e960d6c01083a1074a11f40228017010e40dc7599035031e03bc8198e6507963f3c1108ba881df461c00e8e00810f0014153902f06b600841d283a108fa005c016804520563abc81283e10c5e12540c28d611f9a26c4b3384ca808b0a9c16b8299000a008402280fd01fe005cb5781bb010e3abc1e4902b005a0d6c1d0862f030a3f349d3831d049a02f67fe91131e21021e1e4844b00df201443a88090efe1ffc400847d0c8201bc36d93b30e4e1f2c69f8673037a04e465281d30666058c1a5803d1d9a4f2405e815d062a1e040e58554807b32940de81d30f960ccc0b18d3f0c8203a40f9847d005a0d2c65980bd062a16cc3cf803d01de160c945403d807a021c3a440bd8ce60cb409c80e903e600b41a587e70fd61f943ed8895036621743309481017a160c31485ad049e18420ddc3c9002e03fcb5780050896201443a87ff0f9603f423e802d06b60d2c01082a7055a0a648168e3f1d9e5e2c0748ca50c820ccc9d981d3029601bc39381bb03c3058c9d091d3112e22b4a6f803d0365063e2428495277640c20b0d1bb20fd03fe8dd80051e4e41fc00b908100423b040b080fd008a0e8431780dd0a623f649d3824d22260c7480640fda37603f484140578c5e213c0c2822a808b44a402280ff210501168948299055a0014010804501fe063c153902300ae0a2413e862f0496078436f80170485015e2b8847521d2015a121d07b279e090a125c0ff008a2c14793800101ba242a121c2d7272e092ca24827504de1ab495141e1831e09f407f862f00420a9c8118005051200942b88045002e0a6416b84d708f611d41218d4f174a0dbc91581e119f90a2607f80212252) (q (ReplayFast.packedGroup 6 0x12bc0f8830d2c06130ca484063840a00041ec85750066016c36c83391dce079493e87f5112a1fdc43f811f0282167c03187ab0e6e508435380ad037a1c0c336866f0c6617242e985cd1b624e3ca488145084e235a0a2c14510a61e7c3d188870cce587c8ef8226828b07bc11341418b3e0ce477381e50e6e55b426594210d4e07c438186710cda19bc187863311b6237414c85d30b9a470208fc20506723b9c2ba805b006631942168d63023e132c6c581f106de0c3c0c3842702be5d5c6bc411fac56109c6bc4063840a0ce4773857500b600cc2828deb211a06e41b784af1b164aacb02405b8002318c0628205151a0be42ba83d90672016c031949509da5b22031c3d9040a00042ba8c6300b6031454682f900660ce4276843b098a07c40318303233a09f2031c575006613140f88205067200141844061806612ac1cf81b7028a05041b484e1003d016e00080c5151a0be4019833900b6333403084ed00c612bc9b481f108e20c22031c001151a04e417c927d0fea22543ed87850e720b2c08f919d08e236549bd86730f6901860008a8d027249f43fa88370ff21ce406281dd065252546c4836f023e19e41ba93571aee103c0d984ed03062c8202dc001151a0be493e87f5106e00cc02d86830d1a36546c484cb17dd016e000805b095e36b49b4405b80022a3417c927d0fe21f8c3fc884d0fea1f5c41b87850e7203141b780611aee0a0c6b084ed1642372c6c7805b02be323c8ce824b1b120a8c130827927cd016e28286c925a6000406284ed164200cc846927d0fea20dc3c287f1151a0ce4acf8d9500c6362402d823306d20edc20292c1027e17cc223943124dd08ce00f84491ba1016e107805a80c70774194813b2e1e52940c18c0680c3000454682f903ba238446f86232c564d5c6c48375070204ecb8794a52596124c2478d9500c2018c33a867701d60d7cacf856d0d961b246768d8f04664b422bac0011a8608140f2857505f2299a2bac001040a0f6462995c92b2a1fcc43b87f90c4615d46a3857f085a349a2bfc6230fde1cdcbab957b1a8215fc311957b074e5d5c6a08339000249bc7a9858123e6368402293d68b030dbc9668e292dae33822bfc84d027e478c36591e91602372c7248e288aeb10b49ad8d272eae35021ecc20517ae303459e8001185e1cdc50384b10fea20dc3c282f9018a15d427683d906de2824b1595d68aeb281c0008c2f2bae58ac61585750c5a30c22bac0c5140e58ac9ab8a0918560dd4b87867917d613b4adb95088a9b093c586443ba6d25b22168cc530002318c50d8205006610ec16b82ef05c6310c62486832b6e42341688c672de609e4626951b084e2b646d08c5c887700cc102800118c61cdc50d81dd067a1fd43fc8785109a10ec62f813b09725c3c1b781090a0a067456c94c91b9654546338c6107ea310a21dc00118c61314289854e840b15340008c63040a07ac21d919b233e153e2138c5c8a9b099c102c43b040a313a2a5c65b20e108162a5807b15ba08122a5c0c50b0110ee2a7854b0aaa313c000854d224a10ec0008d130aea15fc67b86232cea0dd41fa8d110002344c39a843b018a58ac2768d0f15ee372c42495b7106e19e465745758c4615d22c0c4ed19ed15fe2168d008aeb00046898d170bae29640ef842d04c63404bab8d108a9b153c2a5855517f910ee000843b0a9a33da2aac3071cbd153e2a782670002318c0f5842718ba314c2a9c0c7006603922a7cc4f19ee1a442a78d0f1dce2e3452c80011a261cbc2cf89c106ea4d5c00091248a9f00042a6cd132c56109c683454b9a2a099c63243e58d02188c8d6837f0df205041f2929a84e32fec49b40d984e203647d68f9c84e303647d98f9d08c23eaa067c0cf2b8505ce1388172840309c4100454184e2202a246c271091914f6138917a8a7309c4561412384e2048a27ec27110c113de1388f6e81f309c407c44e984e213f218bc271062d135e1388fa4899f09c436b44cd84e2386a263c2711fa912b613890b8895309c485e44a784e213da252c27119fd128e13884a8894309c4b6543c784e20f1a24fc271148511c61388af888df09c4a03446b84e21c5222ac2710b7d10ce13895ac877f09c41df442584e21c12210c2712b11107e138923a882f09c4b2a440b84e238ca201c2711cf10156138805487eb09c492543eb84e2218a1f2c27110210f7e138879a87a309c43c543cd84e21d5a1cec2710e3d0e46138870c871b09c46ea438984e21b021b0c2710aa50d7e1388540869f09c429e41cf84e2073a1a6c90d069710a4585433182ca36da196c2712a6d0c866e78fee856f363c6cb8d13056e2c8218fcb270a1a146c2908d92862b09e408480f685f71224002834885b7084413742cb83ba4aca157d10d2cf10ab69b88b86854f34e40009348851f074ca50428980f6043e0878068850f52ec13fc27901ed09f603d820484eb05fc03d824f191a3e72127c17f049e29ccb5b8a2a849f043c0888c86849704ec39c84b92a29015e0158056848716c4ae64231937a10c46ca422b87621082112c47108e63e7207bc005055d03b6002929c81af4d5c2e380f680d3035c0348f9b01da3e6477a8087100621b48ac831d1ef107ce2bb870e81db3e6477a80691f3618bc7b4858903e6089474a9223043e3df4076919a844b01a47cd85771dea) (ReplayFast.packedGroup 6 0x2c4c585837f2dea13cc23d8ae689e70dfc30b868d26ee2c7c5ff84f30e7a0d3a23dc253121a123c579834b13a658a43fa889505fa130c1b7813905ca150c23d8b0c891f123c3a28253121a0d2c55789d300ca0d3430b837f2c565bd456b84b115ce1a349bb834f09e614e2258c2ff0ce65b3409c82032875123e589825308622432129c001091e1c2c9c78252891f2abc0008253271e1c4c300834b13a6130c0ef8b130e5e00cc348948905fe12c4b0785050a8a2bcc24792930b921bba2a2c03323d512c64e9834b10a21fecb1491eb15e50d2ead089d3155e157c1a5854505ae15d4579825315fa0dbc2b6890d162a12c458796032c720c240af8bfe89630d2c2ba8af304a615b44868b1309622c322afc56d121a0d2c589857515e62bf4129855f162915d62b6890d069607ac57e8033233e094a2b6c34b08622c4a2a2c545162a0d2c58984311cbe24322a2d5a10a8a2bcc58a89d306962c4c12984311e7a24342afc4c5161a2c3c55784b182761cd425882f90fea0dbcb18937317fe5ce41ba815f2ce915161a58b1308623cf448683bd806607c21a5c9d3162a0ef41a58aaf0abe15145858afd2cce4c7c8de93ff1e8609a43418ad7042e2b9c173820328e63a7a2afc001121a01944e9434b8abe000448686170695157e000890d162a274c2af84b9161e2bf4b1c834a8abf2bf4000890d077a2c5455789d300ca0c14573813905ae4dd43c087d9162a0ef4557830515ce0c1c5708001121a10a458582692c722b5ca9d8b0e877b2c542a28b0b0abe15b42a28b0b15e62c54b3391bd1dc10b463a09667263e09bc5dd841d07023d0ca0186b50e221a0c1de839905a115b658a84af0d6a15145858b150abf2bf42a7c0012cce06ac1378bbb083a0e04a0183bc8a8b0004214890c895b51bc1ef448f83ba0bf4aca87f9109a130c5ff854888af39fcbc3444f93a60bfc55740fb81f63912224c35f088f1d0ca4f443b8222045451444218222044c56f440f8b1649b2206d62b04e50f66024804b09590ede3588e410d0637921d6c34f0abe127a143c947050e24ca1cfc73b1fcd094e129948c8477096c11d42db85b60b4a1c3c25d2a890de622793af08990d9602a821886c74d242f893a486bf3724268433f895e366215dce4108490a1e39888e70986077c09c82eb050e0aec424960f067e25241af828d24ee24fa1afc1e92d82250c283893e867f19cc19f42bb8ce60bac09c873109861e143ed889526ea0aec3da8914850f1cc426181df050e24dc3fa9628850f0bac09c87850fb64c540ac893102120a1a19fcdf3127d0ca622b8dc4861b508c88f8d4685a310840e842a38ae60d8a13ec391098e483c24b84eb069d092e53a9755079d08e611c82ff1d5908e66628a7a830f061c11c803303ce00c403b804f06c21da4ab182a684730b5c0c3823907f6022442c96748473061c0198e3d030e0b5c01982390d0600c489d4239830e00cc7b84205aed25c6a0c3c1870d3d06f61ed9396830f061c0f381bd1bd507962c990a2837b099c96084168247048c099418793fe099c84682d703e246ec0c3952905a61c2434593ef2e760e8457a4187a3764e9c30783a12c7a13420c1c5e3078d05163048fd082834f948b14063849a007a030c279238d016e00f89531436076c02d8061189e1d0c218842f0852314c6318c5718ba018c0a086170b9217a42f785f118be51bc633837909720d3c35d8cb51b3e2b62030cc5300c2317c0a0c05b003e254c218842918c63174056c6172c71018e02d801f12a610c42148c632cce3172030c01f1436254c09d84b92c6e2d3202dc01f12a6016c0ed8a1a80b7286c0308c5f00b6314c632801f12a6132c2148c5d263e2d3457183752c8a46d2030c01f12a6018c424878500c201945a6406398ca314c02d84c3003e254c214960f085e31742828c570c2e0dfc20c83b118c2142c37a8c6680c3016c6f88c4f0e8a314c632801f12a65b342148c4918ba580c346861706fe5a641a796f509e6481c0e591b280b709cc00fc205003e2d340008bbf1eb200045df89ef03ba4a9c3fc884d173a1cdc5d880c509da2accb1592b5075a372c5de401f80c608141ec857500b6079439b8339030610b400f826f0fe621dcb1581451b1a29d49ad92b51b0e2a2a00fc20500b602b41ec806303061fcc43b87f9109a15d42a780c5085a1cdc0198001084e57541b28d7b14fe46549ad8521274212bcb0294b91aea33a42e0868100c20e1c1d28369003e08e420640ad8aea016c0a0854f018a02b20a0c06300b615d4102833904de060c0f28737067258ac0a0814483071cdc258833f1521051601987f9109a15240a28da117fd051606284ed256a0c7a0a0c11f2a0902b621384ed1631018e0a080ad00c608142ba805b03ca00042168427028a060c0c381bd26ae107431183810766102c2f983670dee14dc119c505095e486a0decc8f1ae62c641258a7e830f1cdc19c83f52b6e1514aca87f9109a061c6b98b1914fe35d425c8dca830f3d4c27a813f24a5060e2168b0d2baa29d45398d5d25524d5c12587f506ea321c41b86792b6e33020a2c2d118ad05060318575098a1a046d6411f83ce00cc6f540ad83ce08142ba8033067237aa031c2050aea00cc19c89ff040a0ce4773800107b215d402d927d0fee21fc3fa88950db200cc08f814100c6))) (q (ReplayFast.packedGroup 6 0x27fc04d40e9a58e440a056ca55013a29e439b8b5b06821fe43f787bf0c46107424783a70d761b2497b8a76813b02b40b4800111ea189c13489eb1406086c8e2919b0c1e4c8c29f87a103565e1c074809c843702b496341ab813e183c3d040ad94e605a400088f5015a29ecb1e83070136146c501809f03fe14ec79840ad815a05a43a2800111ea086c190830113d628ec53181ab0b2e21148c18269236628643218a708b2f1cc40f185490a0a11220d5d1bb03550c8610d8731015a05a43a2800111ea367c1a48a03013606e4134851b013e48dc4238791295610a45258a712cf2171ca20421b800223d40f181690e8a29f428c821b1b3e280c04d853b23ad086e16b8301268628ea0b4c16905ae298c52a8a730496086c53e85192435086e10d816994c6000447a80ad085229c430b81692c4646ec2f685e70356410439e826f17760e6419081d082d32954056816906dd02b61e78a7514c6000447a8429015a29c20b4c16914f9163e0d0809a8b0b29e42138a708b0741042398f7c877b15cc1de445b9daa116c76d4581a4ea3edc7d3847521a515fe1bd80748aeb59d40e2456d80260064a7a963e81e3460c3f180f080c7018c1374563aba618e2049d39f0126073a127c09b00f6093c034438f871e13141c9455f8d064b822abc0210749153e4d58fa08a8f4314b7a934881ff03fc21387c0807b0a7c01e4541a322466229bd3c12c5645d2274c4d1208107f6396968f0dc9050e99181fd258e427204ec09d02850dee002919b06f512a62b1855d042e52d2224d3e5235d10ce487811111ed0d761ec8083810601da1a6c031242a01341ae42d99b9209cc16c873f069a16f42dd8c891e750d3639f857d23910b6615482d90be6269216cc43305b247ec15481b904e61d6c2f5873f069910ce15493a485b30aa416c84330bd6269216cc2d904e510ce4d2827304c2096439f85f30ad645f41c4832d0032006c22483430de648fc219805488931cfc19f86f285530aa4aee42d98e7e163c2a386cb04220b6496344338a5214bc0be43df834248c404d43bda70e25a41514295803a31e414a438b8862353219fc5f101a60cfc1c58449118d0e2e2f885f30bd6034c376834da392372219fc5f101a609da13ec7350a92220c31940d38dda0a04a4f86b501a616ec14085eb0aca156c6d382a681a715f406995dd067e577413e80d2867f4c8444f428185020ef216cc3db23ea03dc00a83cc8503577406982810bd617ccaf484cb09520b62140c0330002034c11f86ed0a664fe4140857b00fa5764960850309d21502140c00127f25dd437580d3047e14cc01986ed07424b0414084cb0afa472403685bb0726006ca80428181a6577424d827d88660b62080c34d1901034e2a786ed01a617ac2f991c90202372408086ed01a617ac2f991c90a5e0fe42a786eb006614dc1d084cb070a0dfc254892f071601ec126855f003d040637680d30bd617cc8e484d11c524102069c0d302020cfc82040d382021ad42a783bd01a5040678a86ed0202594c268854f0dda0404b2982810aae5dd429683df049a007c13e80332582157c03e95d909d1157e3238e9c8a5b00cc036837f2ad50f7e140854f0dda0404b298557006655641ef849709364b0472c807d074109f637585330dda01ec9f8848b02be4e3c13e944b006a504a140c6ed0202594c2a7828103ce527c019852d157e528c8cf83a12ab2126c1ef452da93e00cc42542818a9e0d7a080c1010a5a5bec2a78d7d04ee15f4bba844d00da049c1ed8e9c8203132c583854f2eea1b64140807b0abe0a7486781008abf01ec7be86910abd0a0626595870dda1b6414c856d294609f4824903f231a40e431f802b050115b614c86910db23df42afcd7d209219a481c455781a6262a2a7c54f0bce17b437583eb0e3a46f4265454fa082179c2f686eb07d61c748de8d8a8a87542403d8f7c8047008c2b78ad28a733e1c88a933089e7467426cc07b00d112ce4a8894e85b30b645ab44a7868a1d1a1e9cbb916fe0a5c5a5436d872a0db21a5c3d30695123eb19830e88f71c1c6f6446387fe3ce404d4235a2a6453c11a4071806239740384461901a102440c880e889f01ec7ce44458cbe3e7221dcdc92d29108625e86b8869b108421d89d08697410c04d425585ae09540ff823e85b32c1c16c42db8276534211fc25505ae2c1c16d96fb043609dc0c3823e85b70b6c2f985eb04aa0b5caf442db8a5e095439d82d7120d095616b96fb04aa0d2c5ab852f2df6587441682d126264e7488794eb05b609dcbb6949a86970b5cb7d834b1a0a10bc48e434b85ae0004b7d858485a3004400c8b3325c1095616b96fb113d094e1bf80d10c46129a0b4c51914e504ae39e8fe681e3058c117825481bf186439e96230c42371a059c54f05a1026e14689d30696094c58784bb08c600044868aaf00ca113c0ed92cb0f0220cc9c484350f0a21243c3877529960dd409d8671118623141a6960f23962eec28280b303822b5c06f832f01361e34398945508c203c42f284d90c7e11142cd859d162220ac413812b02d2155c58b860b2751118e1298b0f069611ec589844f0696094c58786710d222abca4486a7113620e439789d32712077ca5993f708c62c3223dc4b31619113e227834a84a72bf41a58253121a123c57989d305fa130c218836f0852) (q (ReplayFast.packedGroup 6 0x282c09d94af185d0e7e6018a0b073e55742cd439f8b52137c61c839f084230fa2d4c28d0b2e146c6174597980609fc61a8a0b0972486a29bc461185d09fe13f8a0a88431464617427f84fe14dc13942e385fe2d0213fc2e3187a077c13f8597180616a41bd96fb187e2d04b2082ff084230ba2d4c5a917da165c60182e3187a09fc2768c2f0b3a42dcb7d8c3e8b5309fc0a38597180613b40e0812304ce1a342ce860f05a5167693d90948b2f09fc19c811f18210b9628b8c2e85970bf409c950d05ca0b2c9bd868f1ba50b8e1718c1089bf141c61742e3985e0b8c39d8743187e4d7460142e3898a598213fc28d0b2e30fc26f8c0304fe2fb417185210b3509fe2ce8c3d0b2e30fc14684df1806384c3f887e30ff21e4c617827f2dca13ca2cec597187e0a3426f8c03098230ba26fcc2f051a165c61f852103a60cdc25f81111092211c3c2882f0f2249445f9859d17c255fc26f9405187a30445f68435098a44fa2cec28d022203cc5f6828f05ce2d022cbc28d0b3a2f842d485970e7616b460183072ece1acc26293c08b5b2f8461784bf151e47dc16b82e317e653945f64597987a16745f0828d098630bc08893d1109221443c287fb2c52300c2d58bed060257742cb89448b570bac14745a98d1a2fb4340828d187a0bac09c8d4924ee30ba2d0c2f31681167614c84f284ff0a3461f852518061cb40eb8bf324a253e49c9810904fe2f822cdc36f185e12fc5054599a5aa1f840ae4597a44a2d022c2d473074114fe00e801303d600cc4d6450fa72a30cc2ea8c18896f23fc48188e711de0a5c474416ba3764c9a090c16b024112d68e2919b0c1e0742095c4b52da604ac39f81e905f614140d084b4825712d4b6985170a122ef4031812a85ef0bdc05644b587923f02250c34500e912367099439257d11d61d88ffe825f07ac09744618a221bfc16d445b8a42183404f9296889310d470443f187e2112222ac82d1b590ee61dc845a88933a345f88eec883312dc86d923902b9105614f806887af01a41c8cf4d20550e269bc91a720810e0e1f094fa86c3186440940239fa2411475b8023208d0b46168938286ab3adc81e9001208a118481d42db896a0b6a0c2c027030902ae08480aa844f00ac113434188aa1f32190c68506a908ee0ac8074811b023411d423f800208fa0fec1c103f90c5e00d838284d714acb4641ad8a1e06b2113c24504d507f60da8316819318dc31a839108a6032425041abab0e10520d4ca691b9105661bd8078819313ac24b83ea815b056405680c9172a06ac0d48001175a10bc49640c9815a056455b80c9179600044968b43013e431c1348b51016a07f45c294ab01e21e3a0fec22701922f2c000892d08522edc3a2826903fa03245e580ad179e056455b8001125a2d0c2148bb70e8a1cac9e68bc907ae57d2113c0c9179602b45e78159156e00044968b4308522edc3a2842f175a2e8c30b872b071246cc2e4976d2bea45141d88bc883fb47b48d940c98192109c0f58ba30aa62eda0d4c159015a431c5e78ab703fa089c5e440ad82b22adc1b081a9179603240d494171796056455b81d906422144056854886431fec9548b95059f1cfc0f588cf025f0dec2a9812e835300044968321035105661678bcb000224b42178429175a2edc30b8159188a2f3a0acc15906822e52167c1590c4e0b3c13b4159859e03240ac43d78b9246ca0accbcb02b25c221d1c25d04821b1c1a742cf80022f2c2138ba302d22eda095c12b04ed0566000892d02b206a62178bac82b30b5c0ac8b9524fa1fe44268001035224b20acc2cf0002056449642cf84d22d445a18001125a2f045c2822f035221148c187e32b3a0b3c5db92d925a240542958bc882b30c843a28bcf17820b5c4fb95ed035221243c281590ee253dc08984891f3905660f1973b16ea04e40ac810913290b3e28c85170a0e2f3c5d68bc925d60b3a0d4d5ed178227dc16b833708622f3c5e5873d0352145c2838bad179217c48bc41a988622f2c1b78b95085e2eb42f8852f0891062e42488470f0a1e440ac81a903150d8628d8bc086832f049ae89f6864317c439e8001125a10a48d98bb683fb059439c8001125a078c0fe921b271611d45e04227800224b490d842917462edc30b83b108320dfcaf741ab97962e548638431125a486c056c4af2b7257bc2138513176d027676d83d71db901b604e8a7900da06ac52a80ad26de10c447a921b0f7e12bc531803307460dfc53a40ad8642079c056421b86c2020a0d5c09d2bee07ac056c09d0f7e154c5314097a8ca1784b48406d94c6027453c81ab00da29ec04e8a79015a295404b809b25521fe442693d114e502b64f5809d14f202b42cf8a7b00da298a056c21b0686089c53d86fb0159089e056809d14f2086c16b830114760c841338a190b72080c3d48226812f025c0b4c1e70aa5025e04e858480db05a4190806d2ece02b2036ca55064200cc04d809d19965dd42c2806d012e12bc92b8a7286430274afb416984aa1cec04e8a73015a58f452a8fe714ee141c1b78a7508e257da056c0ad01d34b1c37b40ad815a280c10d8343238a03a439f92c7091207dc03486f1002605a429f824f212a29cc246847d2441086e04e8a792bba06ae21888f482d31cfcb4a931d0de103a69639424815b027453c827704de2d6c0748075015a) (ReplayFast.packedGroup 6 0x3e0958ab501da2f340438b93001e035405b872b047e397c05682672afe130c8b98b4f16c2212442287850fb622543f1938d170603cc5b986730b565b349bd948105d61a8c0868530847f03b45e6812b156a003c16b951d177d04ae0768bcd010e2e4c007812b1cbe233c05681df047e2e0c35f83ed177d08fe4ca8b3b220904ae0438b9306f600cc93d939681db021c1678b92810f2efc00784bf010e495c55a4087801e021c11f935d1799021e076812b0a32146c5d58bcd010e2ad2076d74d001d021e007823f03ce14bc88582cf01ca06845c9805d02124f7c8d2407785ce095a024c3e3058d01163a1965280771c2c4674029a1fa00ec1a68ffb0062012403b804f21aa08ec7b29073043e27a40228f9d005244a410f8f650b12434cb21808721ae038a024c34d1ff6005c154403b806207dc87e803b000a41cc1a68ffb043e0114145403b9f3a00ec1cd90d3005a0e6486a90fd069a3fec00b9073043e217a01dd0fd069a3fec87b82e321a616047ce802d011243542c580310106012401d82a3077a1ffc839874b01da01d41be84870aba0d0c242846f21d50b8e1a68ffb00420aa687e83890d6a41cc10f80ac85170e2435a80ac808b01147fd802f21fa020c1ec84131eca087c87d812b0b12434c2028e0f1732189c0198c9084ff109c1e9407d8afa00cc0e581f10516000403e961304fe17dc2dd91bb05520f6c1fe93970a690aa601992c10c8e140a145d1bb006609fc1d081cb2b0e07c4262800100fa421409f8e5f023e0a2c13f813f00020fdc732926e85170004937826f24be093495a801f089a0c7c783407d80fa09fc140c5eb0be6072caf4407d850200cc03e81eb233e0aa2140c15d04fd01f60e5803300fa07c207fc36906420d4a03ec1cb0502132c13f85eb0be6565c9c7828b00fa0b8c1ca83850ad645f407f859100f62cc417840ff800203fa03ec4cb04fe072c019864700fa0da48a4941b01ee31b2145c2e503960a04265827f0bd617cc09f9149289a01f41718395070a373c116856b003e0a2c2c8824d158101f613f80330c8e01f408242e584fe00cc09f82e50c8e11b49e38369283603dc8e242e583960a042659597027e0b8c1ca822d003e09349ea800124dd0b8e13f85eb0be606ec7ad42cb898a1ad213fc1cb006607c40e580010bf60a0413f873b105a1ac213fc0012eea132c2969435000217ec0e595dd050200042be80b91afa17e42dd818f0c3e43d20c7c1a106950576019958e80fb00042bd807d07f24b0473a40d3905a034ca1740b782ba02dc60e818f185e148c0bf827f186a282c09d859705962d041718be105e647bc2a18781060a1f641338bed2a762f6a171c2cb016e30740c78c2f0a46165c2aa815c859702dc681415d816e30740c78c2f0a46282c08881d304fe30d409d8c3d25de300c6a4815d24ee550c42382eb17c21e445f680f324a22fca0c7ca0b04fe30d4146818f187a0b2c601963d17c20b8c61f82552ebe5bec61c830517da30bc25c813b23de458409e42e3851a063c61e82cb180658f45f08a0b0b421084505828d031e30f41658c032c7a2f84617811304fe52c461a42cbaace02dc60e82e50b35063e146827f186a19c4505813b03be1cc40c78c3f05962fb41718c030e7e5cec5f094e9185d0b8e0c78c3f04aa02dc60e8a0b04fe30d4b14859b0fea142441b8c3908924e22165c27f186a282c25d82e31806516cb1487f50f0a1f6c44a82ca85c7063c61f82550e62282c0ef80b7183a09fc61a813b2ebe30e42849415083216640848279053e03dc5f0418f8e62282c0ef827f186a12ec05b8c1d0276552c28e8849112a063c5f082e317da0bac2cc831528290b8e50580b7183a552c42887fb2c52300c13f8c3509761cc44248895031e2f8441b94a506ea211441d851d03be04ec079973b17e61c2c19582e31872108c9668167184a0e9cb8f875885c709fc61a8a0b09761cc405b8c1d2a96212444a818f17c221443fd962918065cec3838301106e52941ba9389086a1a446f6943f28020b8c82040b7941609fc61a81df097202dc3388731062630fc617833725de196485b95431be621246018bed17c20b5c41b80f327120b6c5f98435187226cc1468d9f0a5611ea189cc2f062602dc505827f186a4bbc601873f2cee282c05b827f186a4bbc60183131872392c9e98bf2862709fc61a80b70ce2282c25c81df0a0a14a4b078c2f1872212441b82da816f09fc61a8a0b097204ec61e839f0e86137c14685a9187e02dc5f98be30a0a14a46178c3902ca1bf491b8849108a20dc41d8460816f16a461f8c3d09be0a341cf874304fe30d450584b90276058c05b85ad185e1bf461c85292ced02de61e84df051a282c05b8be1062630ba05bcc3d09be0a340b1832b0b5230fc1cf874304fe30d450584b903be04ecbb386fb128a06d42d68549227a212442280b7106e20ec6128e110a6e30e22d6c5050a1a1bcc3648c388b5330f426f828d073e09fc61a8a0b0972077c1e4872b232a148442288470fc61e4443b85a902c64a6435f939313662b9494b92fb255a45ac320866510de454a2d4c27f186a282c25c919510921e143a1813b17e616a45f0830701e6233c5f6894516820b9c03293748b5309fc61a8a0b09721684a9544df873e58f45f081b109be30fc074c52f01d1137e16b827f186a))))) (q (q (q (ReplayFast.packedGroup 6 0x2dc031852b0a522c846cb9195108a1f8c9c68ced017e35dc09c8c952bfe54aa05fc17b006642341c6406383d602dc0078a8d03be010ca4a84e11b1204ec00f824d006613bc7f58ced00c6467c6bb4063803e0cbc54680bf2b3a1f1c0838b21030e066a021c4751aee018c03e80430a0a03fc0b18b20808702dc00784751aee010c29585291642365c0788139951a007cad18ced01e65a4c666827902720b9c7e38203056903c65908a8d05123252021c07d0066046c07f8d7702d2344c0c180ff023635dc0b481531a262c84546925b008621146cb96c90fc603c20a9cd13151a2c840e9801f00fa00cc25793690e721a040c1815302aa00dc60741539a26054c0a8833d1d7a1fc41819183001e3f1c66641559d3605540028f7c83071ce45908a8d003e325403d969b03260bbc74d8fbb2a7213743f888b12b5105a607f8b21023635dc03e81638282365c00f824d016e3934ad18cec82831b248d740ff80fa079c276960b1c2a13840e380c3080a03fc05885a706ce0e547ad40439a26007c1268a8d08e2365417e80431c9a33b2021cd130e72075c242954900860cf41b780471b1e1fc428291831a86046c6bb8763003e5674617411b86fe0ec464f40f185ae344c17e93631b2a4524b728279272633b205ac6232c71018605a824d003e09dc05a80b7151a093400f89bb2df603cc8fd8b2119da06d404f80f10fc6046c6c789af22de01846ca411b849a007c3b1824d003e26ec708842f008d03c6126801f13761e3ca5f8b590ec6011c95a8d8e816b016c6f88d132df603cc8fd95dd164233b40da89bb016e08bc05a809f01e210a4914878f1aee363ca5f8e11008d045e19c8062820b0be400740e7839607c2071ca53182a2922064c58901c5021e183808681670dec13780c500ea589a051ce5f05b245da050c73b01665bec1a18305014203bc2f886350bce0d8c051819f22160aba059c2772d860a9c30b80b3028217b42f384552216102cb4284c881670a9c30b9623014717b42f384ac81434e94862852f17c6177a03bc6770b16124a023cd270192005c05080c900ee2ea405181e902fe01b4059899f00ca0a648dd81f924f657f42ae90950306011c03440c980ee028405180b32e12556a059c001024e151405040a38532153426c407780ee0286137824d003e09dc5d4806d049a007c4cf8d0105f249f42a780b32c56358c89a8d5c80ef3064643806d1752032439f80a3000209a44cf805b00ee3304180973b03fe02846b182ff1e2901de03284b100ee0412051cd6117521cd4aa9899f2ece057c6b194430145032660c8c870192358428780e70862267a082cd632c7a026a073c5551ac2007c303806d03be0f3ca21842704fa35440b48bfe81932ea4134805b0002267c05a806d00ca1d143138d65190e234446980c91ac60f3c2588cc101e65cec672810d01350326b1e830701362ffc12588b722463082055d62b04dd028eaad81272cea349c036837506fe0bfc4e08d5c813b1074137406f835e3cda035ca230c7100a61c58998801b1dfc08d847d005a01bc817802d0efe045c005800d023611cc23e876502120d6c01480ab1d6a4f1408290d909a601aca398fb707aa0ebc89c87ff235501ae084835b08e611f40168eeb03e230ec7da8ff7044201aa014c02d0efe045c005811b08ce11f43b2810900520274064835b014630ec74c40c988ce11f4771802d00d5028e833835b241a3b8a04ec029005a1dfc08b80e70016003408d81630eda1d9408284d308a2125423e835b013a3a4c7a38f5f278a3d440518f6507ba062a051ce9303963c943b08f62813b0414269847d005a0d6c0ea809d0152028c06493c5215103260d7831d01923bc47fd806b044243f2064c5771da2424c121888c814704242be80d508a2125c32781051f5e13ac064827304ee476c1a7874306bd02761ad80a300ce3bbc9e2809c83ab0f8c97e418b84520eba014c02d0efe045c005811b02c6062c23e8451092a51cc014802d03aa42a484593c52162424a0eac451090a15dc7a38f5f1ec6161c1be93c50e9648b486e418b88ce11f484d416388f2046a07cc34301f1021e00781e9000215b4244813302e2021c30b86351bc6248c095d1bb07fd021e0078741258e18e2007c08713ea2efc0078b730272058c5b082dd295d003e5a089f5010e058c5b08bbf066e21443fd93651726211c3c88519001e24ac8f0812b015a1f2455a4163810e27d45df8163031602b432c935d1c9e2e4c0798b82831702dc04389f5177e003c495833726ba211c5c987912c7a04ac55a4163816e021c4fa8bbf001e24ac0b180ad03164fb4b1e8ab5066e45fc095418b82c602b40078277010e27d45df963d2a3a2ad20b1cb73010e27d485b8bbe8257149404f8190810f021c4fa8bbf179a04ac55a8111001e24ac0ed93df0a36062c0da81d5047e02b445d8849108e1e143c885ab16e653145c1816303c24c6211fc00f060e45dc18382d9088e3e0a0eacbcd025613cc4fa418b979a04ac39f89f50692062c05686fb09e5062e16b8bcd02562ad45df851b27be27d4088800f1256076c45d81e1031504ae007812b0e7e324410e940b0a5e20b413993570c460e041a7917d0be61bda095d3df04aa2efc007892b26b210bc2838bab28164bac5e3410d83aa46548bf845a81db142c610408784ee) (q (ReplayFast.packedGroup 6 0x814766947307fd0816020907f07fe07fe7f0805d079203540e590450d3e4a82020c2250082423c0ff8205079241fcb3e90ab027e405c9ed91390ffe49e44464205880e1024b28908683ff010403e967d21550106020803303fe3b32020c001008242ac0e585bb208a15f42fb95dd040a522a020c041044b0d3476641ffa0fe009c02e807d074242ac8d588090eda07fa020d07f0aee0f8444688090eda017402081fface6405c0ebc84f1e65010683f8ecd004e46ac404876d0ffe449c3a580d5210e0104ae881d71d9a3f8434f8411208a423c002837b06123ccc158884f081e405c12685c683af3b3483f8027235620243b685c91e660ffc4278799202d07263a0819e809f013cb84834d03fe51340ed889e809f013c1a681ff072e5c24000809d20820e6c1cc93e51cc600c442a855b0aba09bc9058c8b0c3258ac1b08ff1107a5d445f2845303925c84280404f800207fc2578c8b013a00c404185ff009e075a0ffc1db0426132c0f0c0e1072d076e04e8ca683af398c25541d5813a398a0e9c09d2cc906ee04e91b3054d06be04e91b2833f000404e8d1881df0274077418b96ae227c64582d083070014563402f805e0d720aac07b02a902760d7819f0306062c04e81bb06e20daa0ddc183013a16120d9d1bb0b0906be0c1809d1b69067e0c1809d0af616120c1c183039618dca4f409d813a06bc0c5819f0336072c00081b30a765c2411981c8836706bc0c581cb033602741cc839503a226c4000854f08be11641168223124506be0e5809d2ca251cc568409da8e6027430b81cb0c6e06bc2ca92c3223a15f412841af83962b4204ec1cb03360e540e8819f0316380c2b4809c833f066c0e585ed0be21cf42f3836d033e185ca3981d100b2373c196419f833617c41b681cb033e51cc0e8419f833617b49878dcf07d5066ea3980e68327569c023418b8bde07e48dd85ef0396091c8dd85850c6e18d42f78595223a39ac05c80f6830700040e588c682d322ccba8415b82b601a20b1cfb5044a545a0afcf710abe522a0abc659239d0556080806882a71a6c0564139897e5122058cdf70272079c6f58139016207040e38123091104e66fb813904ee49ec0a981d100b24474137815509962cec8a441558c32159c15d415386da0e540d584d0827349ecb8480b104e6388c24440b183d2054c3a18139039e05b424493ab0161054e0f482fa8273127426541378be201f40e582d9138904ce1a28343099a096c18084f6824f0af41a183450c9901ae3a2806a823f561cb2984c6823b01f46e440db853e036a08dc1cb2ccd045e0898444821b00bc9f88082820f019459c40ff84ba1332071c0e314dd0186030940a81e30064009808281db08e44fe40a5800a0c3a051c56507660f02031c5391ef9018647b82ff1385016e02d806100c624fc18380611222028c4df833914b20a4402185d7085a1d8c02389930e860d240db968b136e12e4572826312fa26e41d896908147018403183070146264a031c07b1bce01a2030c05b124a016c021963d127e1d0c0d887c90396018c4df85d700c2017422b406392e22584a1b949b09fa25f4023827b0bb240b2030c1cb002e3b3a02dc4310087029407880432e06344c02d8d9700c602940868b2080b7018c6ca800f008626ec546970300ca344c0308ccd0ec612c46a1805b087613d2030c30100c1018e08b8d13060e018c6cb80a31a85018e02189bb1a861d8c3958063008e029459080b704e6027cb1592b5292a4df46c740a580860294b818d12814b350c08d8d97008626ec07f800f014a2a3403287632c56107495a9495074e363c07681070a161af442281091076139c099411b808626ec217811b008e531cb7d411b822e344a086c299151a365402189bb11be23849b4810d22e633b442480f30f0a3334b7382eb062a0a3a08bc0432e05042e295811a820f010c4dd81e32c56362495a813b1b1e055c285854081ff010c13940a5808e018e021842f1375010e0318d430066010c0238da10505018e03181171a25018e05b806305ae2c846a1807d0086011caee8d97272a149c29d90a680c7010c0318d131a86151409340639642010c0238063292a551a031cb210086011c28f96f10086350c28981268087010c052806306f65772031c0a5008605740319767017f01ecb4d806880c7010c0318d8f014a07ac0ae8b211b2a4da4b8a8845230602fc2a98d76817f010c03e80a5016e007cace969519d902960528d4281770bfc00740a59b2e029464a8a8d03be010c019807d00c6363c28580bb1b2a4da4b078845107602fc0dd92c1024502fe6c78d97164214d496d92be8177010c05285551929029654680430532350c0318d8f0a1647846ca84f309da16740d880438086079cba280a4808702945468d1303ba2c840218d9725921fe442680bb2329010e68980b7014a007c54686c90a524b4c9a587f1230603fc6bb959d19da350c02180be81ff5d5c0af84f2817752540218d42814b344c5468d8f01fe2c84052850d2696486c3fc949526d21e4c6a1959908e23252052cd8f1642059468980b7003e2a340ee832f11be365c15b92c9091a145405287f90fe24bd43c99183048a0634a43810b023a04dc05d81b281ff047c6a140bf803e093405f84ef1fd502fe6898505292a486a031c043151a007c0f59495001e) (ReplayFast.packedGroup 6 0x1fe04e869f04ee06a488e407783963adc04e807700fe1a7c1398277063a4e940148a691ea501fe04e821c80ef001c0e58eb70d363b42039c09d07920f2c7ef85bb1d89017e327942880ab0fc41ef403d813a4f9201cc03d007200ac0218a6b097e4104a1e80552e36353a02ac03d14d6015402f8b052a3a010a02fc0390e8600ac6cf4055807a00ac0218a6b097e410401c81390a32353c39d949e807b29ac01e803900561d0cb8e403d820a33e201ccd4d14d602ec0158a6b265a13a2015c00514d600f401c8b05008600ac1bd80551a9e29ac641927b022d015605084d0805729ac015803d99f2015401e8d4e80ab072c16b80430dee141409c403da6ba010a015c043190629ac01c8b0503960dec4cb803d27e601cc02a8d4f0cbe00ac35790bf0e86003c1a780650cfa5a5c89491ff077100ae1bd8997265a00ac7754055a9360284696950f265a3e8a01ec043022e4dac6a780a11a9900e60218c83022a05fc26c402b80ca003a013c0012b9e09fc00740238a7a5b6486580410742128a005c00b00460b5c0138033211a002c0159529180900ae1d5800b804e0b5c019908d0072002c019908d004e00e416b8e5f007a01f434f802a8083126c4c3403985ae0b4c38488ce804f0d6c16b803325824234000831d004e07ac133919f00aa133c20b860f274e0cec11b856101e6048caee80b90bee16dc03483571cce053cbca8328804f0d6c011803305ae4b04846800103e237ac13780b705da0eac60284af03ce5a8ca3e802700ee019c034862f1f622802011c02304dd00ae1ad802709aa017c0158d6b00721a6c7f2402b80663b3c7508e87005600ea01cc5731ad622347f187a5100100b601981bc8047008c01980c501ca079c02081f1095e0d6c9608001004e00e409f857d07b64b1c8df806924de019ca4582ad155a00b478a40678afa46fc09f85c90066000406a81e5007e408420185fb19b616ec1e4969f083a04d41aa82f92a7d00e6019908d00be3dc4781948b2a525a8cb7995b7063a09e4a3e89850071017e0198066804700cc020835b00fa017c26a802700ee01fc040889f0045020601980c501ca079c84680011a761b4c16687090e221c64a3e86f124de478c1ff8d050a76063a03fc07d0066000418e8cdf21ea18bc7678223015a1a6c857407780660e8403e80c501ca079c0f8824d211a45dc262801f00ee4474b51947d08a2056a03bc033211a54a403b802380463c5203bc4d50066031407281e700021a7c9b092491955017e020835b03ee07e4008855900fa00cc02f8b5700cf337c78a831d0045017e03e84d500660e8406280e503ce07c401f8049871e4924127404186b600cc16b800524f609bc6f5824d03ce01a408083a5095e007c1708adc807f034cb8d403981c62742019c0330afe00e201dc62f070500e601c8089007615d201ecb6b197a29b201cc1c504de02249ab402d83120dba012c07d2251002e72f87c28013242c2188b04800f46ec00490ab20fe0f6c79983e3000e42b2004d07f0012411402085c90aee0f8400580311e6600943138e631ec2200c4369153202e01c401c826903150096005804100f2002c070804104e6002c1cc907f07c201049ab82770082482c0188009208a01840d890ad0252001a005d07f001241140059017063a3b342bb8fe10d3e0124799400b8aee0f84766888d10121db40eb40099e6649ec85681cb21560fa4003802120fd001e0348025000e425c1ad847d00160a841c8904503960022005cecd0af200b48228095029e002c0e68f32805b3b3423e80411e66001406e8960804b0094109907f00d23ccc003909728e642ac1f78da9205611f41ad80098012042420281770b1d002602393c507fd001e0048ecd042641fc01e90ab07c2001c012c0172089001e01280091d9a084c83f9143100a21d4404877f0ffe449c016803108d203ac31f8041054230043bd8007103a427c175834d1fc25604b069086807b0024a398ecc804b15e40b040099e6646ec004803f07c641fa004c009237641fc234814f208a072c79990ab07de011a004d1bb20fe009423480eb06a20f248a187ff224e025482281cb000a42ac01f8151029a052c799800900ca017c01e94df2056405c61d932303f23f840fb824d0aba0054bbf8206801341140e590ab000a0f248a187ff104a110c404876d0efe449c23480411c76019c3fe86cf015240ac80b80090102021403f8c3b2682423c3c68fe10b8e20dc12680770419019e0bf8de6807f03ac83f8095208a450c3ff88090eca1dfc012846906a24a0408c839118763f840f7803f0e92019c04c8f32812b053c6004041a376009e000907f0082009c76680330afe3ccc82283e300da2e64ae182ff1cbe4d1a013c04120fe009c0e5807d208a3ccc1f180ce804f42ac020907f07c201b47998027235620243b6857707c2017406a8e3b109e405c18e8fe127461a7c822800524f607dc0fc9323215a01a4009855b04ce097406d8151048208941874041a0fe03541e480411fc208140af8ecd004e00fc0ff90ab23565744bac87ff10121a7c3e5876d208a0014799884f202e02548f185c7144649ec1888267215a01a4187833302a20896815909f0632107a0afd473006642ac83f8f33005615fc82280411fc200c404480f1210e46ac3ff874b296e101c1fd815e840b))) (q (ReplayFast.packedGroup 6 0x8d6000895a84670004862422f80022572116c00111ed08a600089e2844f000476c421d80020872112c0010521088e0008b9a841b0004259420b80020dda103c00113890816000898e83ff000448e41ef800226d20f6c001249d07ae00089a483cf00044af41e580025ab20eec001121d075e000920a839b00043b141c5800232420e1c0012e010706000940a837b00046f341a9800245d20cec00127f9063e0009576831700044914189800225d20c3c0012749061600089c28303000490f4179800209da0bbc00104e505a600088be82c3000445e415f800207b20aec00111f1054600088fe829f00044b0414d8002255a0a5c00112d505260008958827f00044aa41398002258a09ac00111d504ce0008914825f0004493412980022482091c001122d04660008918822f00044824105800224fa080c001129103ee000893081d7000447340e58002251a071c00112650376000897e81b7000449a40d5800223ba069c0011295033e000897a8193000449e40c78002240a062c0011325030e0008980818300044cd40bf800224e205dc001133902ce00089a6815300044b340998002239204ac0011341023600089408113000447d4085800223b2040c001120101fe000891280fb00044714079800225ca02cc00111e101260008978808300044c14033800224ea016c001135100ae0008964804f00044944023800223f200fc9a30003009c93d8033272e009c0028033004e007c84681cb000200ac253830f03d6099c1bd812f0a7e467c07280c30082008417d81f9074a00b42ac855b1fda008c24a81788083009c03f802b8066009c00f81cb008200ac01084d5005a0e942ca8059009101063488033004e072c0058007008218bcbc38079025e533a03cd0af1fc615c40c0401f81021cec03c807d004e072cb0c8e490d8a008493d81f70c1e0054126845302b6007a040c07d00f2009c03fc30f04ce183a03cc07900fa01fc0198027000202040f58267068a467c042846b002a07da042c03300fa01e403f808103d60394061919f004e0dec846802103f200b41d285591da60e3c1854081804e072c000830f24de1c4c724407f806642340138001011a0e1c07281eb04de456c184848f0e221c1c36282d5052a0e8a03ec005004d01e601992c1004e072c36596951c92070a016c033074200ae0138001005a00aa020c001017d00b6013837b05ae0004016953f19ea077439b95950ff22134213800100822bfc03c8891246e572203cc2a7000201e469e8041004e0dec67a953f00fa34dc6498d3280fb2bfc01382d70a520fd4699807b16f62a3a03cc0012a7e0cdcae440418166009a01fc3a7075100b60138005006636840aa4027806600fc000802d03e212bc01395bb2b7e467c0f58b8704de486c95a8b9e804f01e48dd802d000200cc84692c103d60e34a1a81cf0182030c133807d03e20e841ff84052db201040a485c70a0a0d3c39f8325004d01e6016803303e200fc03e80790002003c2168427095e09bc03f8a811716495c5d8407f8e6a12bc9ab962b072a3a9c20e83a726ae0dd40ef92b5080a141490d85492ec22aac5c88849108a04ec41b883b09261bfc97b4079800200b4007842d006600fc0f884af13d2271c03680790aa607ac13789e7256a46c490d40798002343201fc03303ce03940f3802d006607040e38deb0246122401f4077a20a367a01fc001018e50d4adf815d0066079c6f580c5033a26542828026805b01e403b803f030e00cc8dd83a100fe031c06082a7005a05a466f407f83ce00cc0724079807e00cc03c81f080ef00fc01981f1237601dc1d0807981624e5a03bc0331b420ca2039c073099500fe01f803300cf001c111800a807f000403b8079027e019c01f857d1cbe549c937406780f201dc03e803303e212bc9638e5f2582019c95b4079a20601fc0008079016d01fe01991bb01023ae203bc077006646ec75c807f010300cc00596111fa2001c881818480ff00cc00092c700fa04fc2be8039237e49bc0f5919f2702167c0034077806607c403b807d09a101de03b8079863a337a03bd1bb0002035405b807720aa3f0c18e900b085a10f47914077800202dc8dd80d50c5e414c18e8fc307c2402421e8f2080e70864346938280771b348af4025806601e2005d1bb00ee3b3c76083e1000e15bc03980251d5e369400582d724f63b447438069164a11f465280db1192027c113400b80ee3b3c76083e1004a3abc75b800b091201a46d48ed0801707c475b80771d9e3b041f08007004a3abc14c800b01723b44105855d0c820c7472b8ea908ee11947658ec728524ee47438ec51d86091407d400b80ee3b3c76083e1000e15bc0348b2508961ffc4018e87001644c443682351d524614750869f007501de01292c707b603da039c02500e6001c3178ecf01ee4b1a039c0070c5e0f6c76740259676001c0128ecf0c5e01cc03b8ec1164a0f848d5880310da3a1c8ac8ea9063a3a840fc81f72646162401d855b0aba004c00a825d09f6087c12082930d223adc15f82c102660c9a03bd1c500e7009476782991da2001475b80070d3646ec003862f00d23b0459283e12b56154427d402583963adc039802500163b02039c1cb1d6e02748dd8ec1164a01cc03b83a100fe02043488dc88103027400380c91d42447413b8a690159) (q (ReplayFast.packedGroup 6 0x10141ff853509e200ec0ed8abb01c20744018811a8077007c01680ab05ae06ac01d4041803e027401691bb080a0ffc01980ab03a606ac29a815f00ea13c405783a0806746ec00f809d005a101429583ff015600cc3a081d304e2006407895bc8067007c0168047074a0104019809d07fe02ac202852b293a132c8d08049273e024c1a181968093007c04e8405006614ac0c180c4808f00cc00f809d080a14ac07884a10189010601980411d56128409b4041805a00cc1d08e03014900ce016804f03a207c410b932704d2018a016c02d000a00ca016c02d047100ce8e2801f013a07e40fb855b002600cc3a281af2ea20552019c033005a0292019d1c5004a00b404e81d1063a09dc134948b19be015a016c1c9005a09a43a081af02b20c14183822302860ca2016c1c904d20e5c3a091bb076e074200fc071040a007c010927b03f207dc2ae80150066060c00f8017004200b425783a5037500ce01684af2cc6064a016c107013a00b479c8021003d00b6036801f05ae03bc019802d012a010403280b329da011a020c01f05ae04a40569471175100b60168429009100ce020801f0116026c3138087060a0c1c0198095803e005c005403384d201740a18032808303bc01e801f020e010416b836f0a0a05c2045c0950392022a04ac08b02fe007c183824e8117007c077800504e901c6002801e809334c40558d5a803f041c04e801f23763ce200fc1cb0156062c00f81db04160bfc036401f83b646ec06f81cb04d24c9c0e580ab0416027408391bb009e118c02e816d0366037c0e580ab04d208340778745026e180430a8eab025a50ac1cc801f1e363bfc78c807101163c2a00fc4af065e027c05d8095005a0764ad186710776012404b801e836746ec06f81cb015609a4106818b0e8a0274baa820b264e04dc755812d289a0a54174820300e23dda06fc1cb0156041c04e82052376010406f805d009e118c10381b32eaa082c399806d261209020d9c207040a01b406f804f139e017402081b303ca110404a41b3840e081403680df009e273c02e8041039602ac93e84290fea354c3c284b92595037e8dd81cb020e2b4410381f107424c9c0d98e6501be038210bc0ab2931081e10281db1a090816083809d1afa3ce20e5c107039642d415341cb804a07c4083802503a20db413e4107839602ac0838c09085e02fa0e5c1070259015e81c809d0c4e400478a90472c22015a08dc15f0435041e08d81072f060814009801903f61564078800503b646ec04e81d1042e09a40e54205820e5e0c08d83c30ac2156c0fd801123760014123821704d202740ed81cb84ae337a083c617020e06bc0e98182820f02ac0128617237602740e581d3020e002cb088204823746ec2f085c7015609a4012811b04b2074208dc00502360c3a0ffc58302d9018e055803b00c506ce1ca911d03a100ee0ff8429007505c65ff92c5040d014e047805282db40e4109800a824b0a64244404d80125af418081cb03661d141348563009a05aa028c30122920a14b5e81470d1a07a40928051039e05b40b891331b060d620e5c1cb046508e6268824a83971d140dd41b384660a0c0f540298e4e19c416d80290cae389441986291df501060208cf328f202ac11c414998e60524214843118ee02ac63d419f8e7622120cac101014306cc0e580a10e760c1c13940a18012392472080210141056e077819b045d02860508009033e03bc02d8e492c5e3fcca178dad0dee056c03d819501620e82050c0a102a9067e39d819e84f71cc420c4277896a05da138c09d1a4909b60049410840f16346af40df807a037a0d9c00922ed06b6147969483370024a4d4137813a18e208ec0090ded039e0049248818b0274b3640c38aca12a2022c4c507c900a639381ac801304740d9809d001204dc04e8039052206cc186819b095e039c0e585c90862076490d87d5018a030c32c8045005106ce96382712c7a51cc04e81cb04ee07c208ec0e703960b2c08e413784f6081c0e591fb037209ec39f85f3067e039c1369685026d039e04e82811f3e15f4a9396130bee16ec0738177083a451a073c1b328e61324073411d813a0472140c2810996066a140c28104f5037605b8aed013e037208fc11f09fd0a4621880c0826f027413d8137030d0a3e0e5833f27a50a1e7a9818684f70274119809d0bf602740e5827b02f109c604e8178833f067c0bc423f87324d5a0f9d35703810386070834d07410386031809d01c231fcb39824d208e400481c81f31e290386701809d2eaa02ac25780e12ce6337a070c28f052208fc1388a0f09820a32031c09d0156013c0e883a5074212bc4d88e032ce602c4031850519be0dbc1384063880a018c12040ab815646ec07083a4815702746dc96670156132a083cd05085e07fa019c06d020e00ca000c001050d00260008008852b00044b7429380020c6a148c001184d0a3e0008438851700042194071800201c2014c00100510186000806080a70004029405b8002016a141c0010819028600080a084ff000425b427d8002151a13dc00105b109c6000827084ef00041af427380023462133c0010acd08c6000823084bb00049e042578002331a0cbc001032d0856000821484a30004551424b8002231a121c00106690906000854e847f0004a0e42398002262211bc0011211) (ReplayFast.packedGroup 6 0x12f402f8071109222540128065006e481c16b94710d4a028c089405f818e017c423887700ee041c0af803d00fa042c03686e901d501de04881570045017e0638519007a01f4048805f086a12f48cc81a5020e057c216806d0216008c94392bd02ad017e3488037021200f425e865d00be019416f80fd1136213403880c700fa0a949a180d5132a090a038c1e308625d1c0204065810a10c4032405fa6ee44fc268837f020d00de25e865d015a00dc12188bb1092214441788950ff61204012843500be01c4b88805880e31a44b888a37008e1a340a3913f09a210acabe8a5680bf1a44038803700be02b412188bb10a21fecb888431008d017e14c80c700b2063ca9a8088806f19743488071001212f40588091018e00dc26590f70bae03aa01bc0710162031c14c865d0d223e7403d84bd006e02140c482a50ce603f49a180d51126069c3ec82b904f20c2c03b403781220a640a3868d27e60024083815f085a58ac1bf957d00da03d42d3803707fe50a402f80c28163197425e80ad03c622ec4248895004a10c4032882f090210d414c8f9d00f602ec89f80b126ed02ee21881e3015a1974035827b01670bd400740ad80e2146406384310081028e2cf89f880e300f403885070a2e01b4017807f80c610c403e402f820e4bac0174075aebe00ba038c65d0532002425e873100a6120c1ad8f9d00f609b4b21806c80a7078c1128091033600fe216806c807b197414c817f022a113a017c02308620122012c2df01f9000e01d80bb0006003c03f8129004a4d5cb15803d06ea01c4017877115c601d2017c00300e201fc0f180a100a602cc6ff8437008500ae00e944e804b4ad408d400d805e0092001c431029e000c3b8800d0142052a006c00d005604a40018771023602ec1d8803f2d16071c957403f8236003401580bb076200fcb48814c807f0034015811b01764ad428c80d3052e03ea006c0bb0d7a04a40018771026a0cdc25f8849108a20dc41d800d005204e4288813d025a1f2409f4029898a5a2cb41837f038e10d401f841a801b04d419b88510ff60524b828122800710c4094811b0e5e1a440a784bd015a00ac283800306b60da41b3800d02961af4a7b8029027219c421b865708fe1b84418862f11361a82014c0bb0252046c1bf80a31bfa092421a813508fe1aa419b400d82b602ec348814f025a4f44422883b019a0e9c0b84003825210c4078810d000600740a54003800610c40a780ad0056141c25e80bb02521a44a7b813500520cdc85b8139109204fc1bf882f281e4dda001c10d074e03c40bf8431015a00ac0a784bd01de046c004816902c21cbc348826d02961af4a7b81510c5e18ac2eb85d10b9600347288f4529824bb4001400d82122b1423391ab0752202441d800d108a0cda0a8c6bd0a0e434c3708467115a1fbc1d4410d82e202ea078c431029e02b4015811b00121cbc348812d27a2211441d80cd074e0ffa066c1650a0e02ec0948e1f09c604e421a837f26ee04d45a9952f027d02b6218814f0176046c00483b107fe04a405d811b07624a7c8a284bd00121a441ad836906ce05d41358dbf21f2541c0968505086a052c9e894f7109220bc23f408f86ea2702041c62f0c56498202eca690799005e00b80248097122c07b40318b3e152a00bc017005e1a74047802f002e1ad4109805d006202b41a6810d03fe058c10f8f6a8063005c01881fb0ab60d3407881d7010600cc01d80cd042a012c0f484da811f00bc00b86b502a100be0b69473002e023c1cc839b00764d5c01788550aba0ffc202834d03ae4c1494880aa805f51cc017840482db0e640b6803a8197093401d408f818a08fc01d401d801200cc0f4873f2ebe066ca179425077e0d0424f83170026007404790c9019653d41bf973b07a105660ac80aa83074d5c01d4179800a39fa0bbc0c70bae0242060c0c10bae00e209ac135086201d2060c0c1086200e2089c0410226010a08bc00f0862045a0b8c41d0075056603081591ef9037621880b6803f007c06e416d803e07ca0b5c01f050d00e600f803882bf007c1494159803e0a2a030c01f00c1016e00f805a8087007c021400f803e003a0aac01f04fd02de00f80b682a3007c1184143803e097209bc01f282d04b600f82368253007c11a411b803e08ba083c01f045903be00f822881c3007c0f740df803e07b2062c01f03d502ee00f81e68167007c98140af803e0772055c01f039902a600f81c4814b007c0e0409d803e06a204dc01f26d1025e00f9494812b007c0c34093803e0612048c01f02a1022e00f8a4e810f007c54e407f803e02a203cc01f00fd01d600f8a2e80e3007c64c406b803e2a4a032c01f1481018e00f89d680af007c03c4053803e328a027c01f1635012600f8a98808f007c52e4041803e2a7a01ec01f193900ee00f81768067007c0bc402d843a007e0778041002e007c016803b00820d0c3a281370c261854134803d015602740198021000a0ffc1d0823d03ee07e4029801100261574ade839321960f1c736830a8067007c016803b0e8a04dc309861504d200f4019809d00d6171caa2809108020ffc19183672a264b7c29a4041805a00ec134816b237600ec00f802d013a1d1409b8613015603c486581e1008206ac265404181e200b40ea80311fe100ee02080a5237600cc00f809d005a)))) (q (q (ReplayFast.packedGroup 6 0xea00ac0112d7a0a240014013ac56024a003c019000a58f414c81e9007200bc0098199039e132c155849d093200ec00b8011049a46ec01e800b002a001c78a8145203900f681790490022426c845806705663f92009c019000a367c3848011037e05bc70b82d30ab607f405c8012805f00e400c80051b3e1c2c008802e80730064872803a8033000c0f4800903f212242ad855d132a425409883c7003201ba00dc01b007500de0089616806b58ac0554023a6ae0e54073401b805a00cc00d80090022025451c841d2d2a478a00dc0c10035004e14e80128037005c00480112f0d006620a8019205a09147fe4019882a3c42008c019001200440954019802242d406240118f32006c00882670012005c00c401b801200ec12680170f3230ec93d800500de000c20a800b017a40b2008c0090066005c3cc80111cfe29a400cc02319bd00460088009237600ec13080330f32367c1a48cdf036e006c00b8019042253ac01b803503ea15ac2e183b3084a056201bc01703e20aec03083b500e5006e00b820f003344741d0816a802703dc0014011802e00440fb800503f6156c01c803b04c200cc004879919be004c1a481b5007a028472082bb064a006400d8037078a03dc29d811e807b0024011c06f002b001c0338152802700cc00881f7000a1e640048cdf03f6156c2ac80390076097c38483470026083c100804b2465004e0198267068e46ec00483651b660f9c0764011807200ec12f8261006646ec00b87990022004c00a8035007e0d141a38267004639fc10c80f70ac243fc0b940238012337c01d80330046010407b80f30b46040c0be84f1007a015459881808083010c001403f806a005400980110076097c130803300121e64011803f042201040fc855b008a0b0c26b83c5068613e40e74045800600ec1308cdf0576010eb8682f6808300d400980f703ea0b241d6403f9cfe086407b85610b260f348b483c48073005c01c81f1006607a40d8803f091202e42ac855b099644340288364807f00e401981e92df6498c0d0403d80de1a6c0034039806607a401d8261068a05e4162927b0682066201bc74329ba0172011c02300d900be132803a805710c4007402981e6000a012c025008200a40318043004601b4083815f00764ad4b1580491c4201aa014c029005609bc023921b020e057c04b80b5013500ae0128041004601b4015963d000600bc35e80490a564c32017c043004a010432f8743003a078c014932b012e00e401d8045020d00ae01280410052008c0368043010e196400e81e307da1af4024852b215100a601280410a32010a012c043004601b4012851b0a0e00bc0314025804601b405b80a1004a012400e81e30086021c45d88470f22066c031809f06624a5c02381ad0115008e217801d803a00dc01185330055008e01f803d00b200dc011801d00fa00a400486d9091a14d496d403f82ba020401e8059007e10fc04c403d807a03aa01fc03700460074286807c807b007403e803700461434048873503b200240b2803f02ee18ac317815d00be372c422884710761e440c681bd01420204038801d00fa00dc011850d06561b0ca858469007900fe00e807d03b2057c01f80c7020e057402f806480e35a5406a40658012028485080530995017e0af81070122089c029d62b007500fe00e807d006e008c28680910e6a059435e8867200a1e5422e815c806f024401f80370d920574004801d00fa14a40cf814101023a3c02c4037803a01f40ae851b012210b4083815f00da0ec495a815502f61b54192969106fe035a015c00901d6007403e809100da029c2ec851f1eb900962948009020e4a94bb2401d82be007401580c7001200dc001809101d605dc0ae865f0a3243ec295803e803b007401280298142031a012c0290db20092014c02302ba041c28586bd003a057c0488735006e000c32f8e25115a1fbc0148089044e10dc72a81a5250d007601b8003010200740ae4037806e00ca01ec0910e5e12f4a6086730ce2041c0af808501120c041bf9206806f00ec01b819b01d605dcb1e81e9000a367c38380090102057425e810702be58ac70680d10112132c1ce90e1004500de01f8090804b05dc075401d8cba00dc00e805f004a10d4228829b007a014c218806a80a7197400e805f004a10d401b8451053600f40f1867104f610bc6f984310a0e01b40178040807b02243388091097a1a8c44d842d109a20e403686d1092200bc0d38df3018d009602f84bd0e62009401e81e300e210c42a48e090a0e012201ec01d0cba022401e92f300b100f600e80890122009402f8691099600dc0848009097a1cc432e803d21b6226c41c86d1004601d406390f701b21754295806c807b0bd404c402580be1a4400e84cb001212f432e8849108a22540128431011219c46c88255018e43dc73b8082804b007432e806b0166364200ec03d00fe0094029810702be0dfc00e968080a7009402f8053023a16949a24053804a017c12a8435006e12f414c806500ee10c4029825109a60dbc017851700d901de12a84bd0122011c217836f00da141c0174065aebe014c0f184310092022c283950b262e22ea029c0d50046059c28386c309ca20ec42280531175017e01e807e804b00f402f80250862018a012c10700be057c1bf8025021610bc03640258cba) (q (ReplayFast.packedGroup 4 0x28e4087801880230f5c005822104123f92004c00505321224019800907ae39fc182800f002202dc146859f021e2832004c12704be09840044005800a000a011c25b09ed003e017800f00462d12007c025005a02a401581df001e04cc2eb803b014a58ac95a812f004e12e4131402f8152066c0198035005e009408b8307026e0c0416b800f0862037ca978118806b00b4019800f006e001c01a4037802e07c2017c03301d200ba01ac431026500be09084d8804b00ac00e4023802e006c0098eb0803f58f4001401586fe00540264019940a02da00ac22b240d004e003803280130d1407c40078026132c00a80a100b61d0c0098007002229a400f853b0a6a002401196932d22006422883f30d562cec94880a4803f005402d8013000e5d8c00f830700f60de40108b30803f005400997630e86561c2528743069206d4720832300b62cec8dd8b3080335194b49969101fe171a00ac013099602840098007095e132c112805b007600dc07094d30a32211c3c888770032009400a80790852013a00cd6ff084e10c4067401583220444928801e8013002429a8d210b8e5a42009c0070026014c0574013802600ecb158106802707642628007095e00ec00a8013006a044428d88bb10921e142d580190862070ca9e4019801e489402b40138026) (ReplayFast.packedGroup 3 0x167c39a801d00020bfc21380c90016003c0018183011e023200fc0030995005606e8101006612bc00f828d232a211c3c885210266076400e8143098a016c046811124a252c406d82e70052038a001c0150005005e90c800280230a64a84400f81a200ea005c62300750016002823b000a006c004c19d0015001600b80210012001414c848900660d0c84a8995001e00443de83c68043002400282990aae00cc0108345068639fc3e484cb00260cec129809c8033098401d4009801e0084019800505321224004801100320c1402d81a31d310066002800900660a642ab8489001e0044009803b05320d0c185828d0046))) (q (ReplayFast.packedGroup 2 0xe01980dd0266032c000874300061adc5ec801d00b604ec17994ae8007000c05b8001005a304c002800985ea00c2001c033000200140d88125002201a2000c0050002006c0098036800300dc01980b7000602848fd800d001206e406e8001084e005c0648019003d000e00a80dd026602fc01980b701ca) (q (ReplayFast.packedGroup 1 0x1c01b400380360006002803301ba04cc05b800100060404b7d828d0012039417a859f06e60412004c0dd032a000e06e8133016e0004001800901c9) (ReplayFast.packedGroup 0 0x1401980010006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36701 : (runProg 6 (evenMask 217) (s36701,get4 s36701 0) p36701).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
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
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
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
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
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
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3993 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4277 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 61] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4649 := (m.poolC true [41, 42] [16] 0 0 (by decide))
  have Z4651 := (m.poolC true [41, 42] [32] 0 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5985 := (m.poolC false [3, 29] [30] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [30] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 43] [30] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6521 := (m.poolC false [29, 51] [30] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 53] [30] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 57] [30] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6685 := (m.poolC false [43, 57] [30] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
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
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [18, 29, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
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
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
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
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h30 h36 h40 h48 h70 h76 h82 h84 h86 h88 h94 h104 h106 h112 h116 h122
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s36701 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R (R Z7423 u30 30) u94 94),(R u1 Z3 1)⟩,⟨Z917,(R (R (R Z4942 u36 36) u76 76) u86 86),Z917,Z917⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5368 u86 86),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨Z2806,Z6312,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z199 1),Z3830,(R (R Z7695 u30 30) u94 94),(R u1 Z199 1)⟩,⟨Z1260,(R Z5030 u76 76),Z1260,Z1260⟩,⟨Z2159,(R (R Z5544 u36 36) u106 106),Z2159,Z2159⟩,⟨(R u127 Z3050 127),(R Z6713 u70 70),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4749 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1421,(R (R Z5150 u36 36) u106 106),Z1421,Z1421⟩,⟨Z2345,(R Z5718 u106 106),Z2345,Z2345⟩,⟨(R u63 Z3238 63),(R (R (R Z6921 u30 30) u70 70) u94 94),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z676,(R Z4849 u36 36),Z676,Z676⟩,⟨Z1797,(R (R Z5251 u84 84) u106 106),Z1797,Z1797⟩,⟨Z2594,Z5835,Z2594,Z2594⟩,⟨Z3432,Z7109,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z35,Z3691,(R (R Z7567 u30 30) u94 94),Z35⟩,⟨Z980,(R Z4964 u76 76),Z980,Z980⟩,⟨Z2029,(R Z5389 u86 86),Z2029,Z2029⟩,⟨(R u127 Z2850 127),Z6472,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z262,Z3868,(R (R Z7725 u30 30) u94 94),Z262⟩,⟨Z1304,(R Z5056 u76 76),Z1304,Z1304⟩,⟨Z2229,Z5584,Z2229,Z2229⟩,⟨Z3092,(R (R Z6768 u30 30) u94 94),Z3092,Z3092⟩⟩,⟨⟨Z485,(R Z4775 u84 84),Z485,Z485⟩,⟨(R Z1495 u94 94),(R Z5175 u106 106),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u48 Z2364 48),Z5750,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3261 127),(R (R Z6979 u70 70) u116 116),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R (R Z722 u70 70) u94 94),Z4870,(R (R Z722 u70 70) u94 94),(R (R Z722 u70 70) u94 94)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5274 u36 36) u84 84),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R Z2668 u36 36),Z5930,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3498,Z7132,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,(R (R Z7638 u30 30) u94 94),(R u1 Z92 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z4988 u76 76),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2104,(R Z5417 u86 86),Z2104,Z2104⟩,⟨(R u49 Z2921 49),(R (R Z6528 u30 30) u94 94),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z328 79),(R (R Z4096 u76 76) u106 106),Z7759,(R u79 Z328 79)⟩,⟨Z1371,(R Z5076 u86 86),Z1371,Z1371⟩,⟨Z2258,(R Z5618 u106 106),Z2258,Z2258⟩,⟨(R u63 Z3138 63),(R (R Z6829 u30 30) u94 94),(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4793 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1631 u24 24),(R (R Z5205 u84 84) u86 86),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5769 u36 36) u106 106),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3295 127),(R (R Z6998 u70 70) u116 116),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z748 79),Z4895,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1919,(R (R Z5296 u84 84) u106 106),Z1919,Z1919⟩,⟨(R u113 Z2739 113),(R Z6072 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3538,(R Z7172 u122 122),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z149,Z3794,Z7665,Z149⟩,⟨(R u88 Z1162 88),(R Z5011 u76 76),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2142,(R Z5489 u106 106),Z2142,Z2142⟩,⟨Z2986,Z6608,Z2986,Z2986⟩⟩,⟨⟨(R u88 Z385 88),(R Z4663 u106 106),Z7835,(R u88 Z385 88)⟩,⟨Z1399,Z5106,Z1399,Z1399⟩,⟨(R Z2316 u47 47),(R (R Z5665 u36 36) u106 106),(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3198,Z6870,Z3198,Z3198⟩⟩,⟨⟨Z618,(R Z4819 u106 106),Z618,Z618⟩,⟨(R Z1735 u36 36),(R Z5232 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2530 113),(R Z5799 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3353,(R (R Z7034 u70 70) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z4923 u76 76) u84 84),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u40 Z1936 40),(R Z5337 u86 86),(R u40 Z1936 40),(R u40 Z1936 40)⟩,⟨Z2777,Z6244,Z2777,Z2777⟩,⟨Z3579,(R (R (R Z7350 u30 30) u94 94) u116 116),Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3641,(R Z7431 u116 116),(R u1 Z8 1)⟩,⟨Z940,(R (R Z4946 u76 76) u86 86),Z940,Z940⟩,⟨(R u40 Z1978 40),(R (R Z5373 u36 36) u86 86),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z2820 63),Z6336,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u1 Z207 1),Z3843,(R (R Z7703 u30 30) u94 94),(R u1 Z207 1)⟩,⟨Z1268,(R (R Z5036 u76 76) u106 106),Z1268,Z1268⟩,⟨Z2203,Z5556,Z2203,Z2203⟩,⟨(R u127 Z3061 127),(R Z6721 u70 70),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z459,Z4754,Z459,Z459⟩,⟨(R (R Z1441 u76 76) u84 84),(R Z5156 u36 36),(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u48 Z2350 48),Z5729,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u127 Z3249 127),(R Z6930 u70 70),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z689,Z4856,Z689,Z689⟩,⟨Z1808,(R Z5259 u84 84),Z1808,Z1808⟩,⟨(R u49 Z2598 49),(R Z5840 u106 106),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3437,Z7116,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3704,(R (R Z7584 u30 30) u94 94),(R u1 Z40 1)⟩,⟨(R Z995 u24 24),(R (R Z4969 u36 36) u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u48 (R u40 Z2039 40) 48),(R Z5396 u86 86),(R u48 (R u40 Z2039 40) 48),(R u48 (R u40 Z2039 40) 48)⟩,⟨Z2860,Z6488,Z2860,Z2860⟩⟩,⟨⟨Z269,Z3876,(R (R (R Z7729 u30 30) u94 94) u122 122),Z269⟩,⟨Z1317,(R Z5060 u84 84),Z1317,Z1317⟩,⟨Z2238,(R Z5598 u36 36),Z2238,Z2238⟩,⟨Z3097,(R (R Z6782 u30 30) u94 94),Z3097,Z3097⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4779 u84 84),(R (R Z507 u76 76) u106 106),(R (R Z507 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5190,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2382,(R Z5755 u36 36),Z2382,Z2382⟩,⟨(R u63 Z3266 63),(R (R (R Z6983 u30 30) u70 70) u94 94),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z731 15),Z4875,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1885,(R (R Z5278 u84 84) u106 106),Z1885,Z1885⟩,⟨(R Z2673 u36 36),Z5992,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3508,(R Z7136 u122 122),Z3508,Z3508⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3760,(R (R (R Z7642 u30 30) u94 94) u122 122),(R u65 Z115 65)⟩,⟨(R (R Z1100 u24 24) u30 30),(R (R Z4992 u36 36) u76 76),(R (R Z1100 u24 24) u30 30),(R (R Z1100 u24 24) u30 30)⟩,⟨Z2122,(R Z5436 u106 106),Z2122,Z2122⟩,⟨(R u113 Z2953 113),Z6548,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z4191 u84 84) u86 86),(R Z7763 u116 116),(R u79 Z340 79)⟩,⟨Z1382,(R Z5080 u86 86),Z1382,Z1382⟩,⟨(R (R (R Z2290 u76 76) u106 106) u112 112),Z5630,(R (R (R Z2290 u76 76) u106 106) u112 112),(R (R (R Z2290 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3153 127),(R (R Z6834 u30 30) u94 94),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4798 u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1655 u94 94),(R Z5213 u84 84),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u48 (R Z2477 u47 47) 48),(R Z5776 u36 36),(R u48 (R Z2477 u47 47) 48),(R u48 (R Z2477 u47 47) 48)⟩,⟨Z3317,(R Z7011 u70 70),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z4905 u76 76) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1924,(R Z5305 u84 84),Z1924,Z1924⟩,⟨Z2753,Z6108,Z2753,Z2753⟩,⟨Z3543,Z7305,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3810,(R Z7679 u116 116),(R Z164 u36 36)⟩,⟨(R u88 Z1217 88),(R (R Z5015 u36 36) u76 76),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨Z2146,Z5506,Z2146,Z2146⟩,⟨Z2991,(R Z6628 u122 122),Z2991,Z2991⟩⟩,⟨⟨(R u1 Z414 1),(R Z4736 u76 76),(R (R Z7841 u116 116) u122 122),(R u1 Z414 1)⟩,⟨Z1403,(R Z5120 u106 106),Z1403,Z1403⟩,⟨Z2326,(R Z5680 u106 106),Z2326,Z2326⟩,⟨(R Z3203 u30 30),Z6876,(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨Z643,Z4824,Z643,Z643⟩,⟨Z1751,(R Z5236 u84 84),Z1751,Z1751⟩,⟨(R u113 Z2537 113),Z5808,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3375,(R (R Z7057 u30 30) u94 94),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z787 79),(R (R (R Z4927 u36 36) u76 76) u84 84),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u40 Z1940 40),(R Z5343 u86 86),(R u40 Z1940 40),(R u40 Z1940 40)⟩,⟨Z2782,Z6256,Z2782,Z2782⟩,⟨Z3594,Z7357,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,(R (R Z7436 u30 30) u94 94),(R u65 Z19 65)⟩,⟨Z961,(R Z4952 u76 76),Z961,Z961⟩,⟨Z1989,(R (R Z5379 u36 36) u86 86),Z1989,Z1989⟩,⟨Z2829,Z6416,Z2829,Z2829⟩⟩,⟨⟨(R u65 Z237 65),Z3854,(R (R Z7710 u30 30) u94 94),(R u65 Z237 65)⟩,⟨(R Z1283 u81 81),(R (R Z5041 u76 76) u106 106),(R Z1283 u81 81),(R Z1283 u81 81)⟩,⟨(R Z2212 u47 47),Z5563,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3071,(R Z6729 u70 70),Z3071,Z3071⟩⟩,⟨⟨Z472,(R Z4761 u106 106),Z472,Z472⟩,⟨Z1447,Z5160,Z1447,Z1447⟩,⟨Z2355,(R Z5733 u106 106),Z2355,Z2355⟩,⟨(R u127 Z3253 127),(R (R (R Z6960 u30 30) u70 70) u94 94),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4860 u36 36),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1815,(R Z5263 u84 84),Z1815,Z1815⟩,⟨(R u113 Z2634 113),(R Z5845 u106 106),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R (R Z7120 u30 30) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3713,Z7603,(R u82 (R u65 Z64 65) 82)⟩,⟨Z1031,(R Z4977 u76 76),Z1031,Z1031⟩,⟨(R u48 (R u40 Z2050 40) 48),(R (R Z5401 u86 86) u106 106),(R u48 (R u40 Z2050 40) 48),(R u48 (R u40 Z2050 40) 48)⟩,⟨(R u40 Z2873 40),(R (R Z6500 u30 30) u94 94),(R u40 Z2873 40),(R u40 Z2873 40)⟩⟩,⟨⟨Z273,Z3880,Z7743,Z273⟩,⟨Z1341,(R Z5065 u84 84),Z1341,Z1341⟩,⟨(R u48 Z2243 48),Z5605,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3119 u116 116) u122 122),Z6812,(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R Z4785 u86 86),(R (R Z511 u76 76) u106 106),(R (R Z511 u76 76) u106 106)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5195 u84 84) u86 86),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R (R Z2395 u106 106) u112 112),(R Z5760 u36 36),(R (R Z2395 u106 106) u112 112),(R (R Z2395 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3270 48) 63),(R (R (R Z6988 u30 30) u70 70) u94 94),(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R u15 Z738 15),Z4880,(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1899,(R (R Z5285 u84 84) u106 106),Z1899,Z1899⟩,⟨(R u49 Z2706 49),Z6016,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3515,(R Z7162 u122 122),Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3764,Z7648,(R u65 Z126 65)⟩,⟨(R Z1150 u24 24),(R Z5000 u76 76),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨(R Z2133 u106 106),(R Z5464 u36 36),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R Z2961 u122 122),(R Z6565 u122 122),(R Z2961 u122 122),(R Z2961 u122 122)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4593 u106 106),(R (R Z7767 u116 116) u122 122),(R u79 Z346 79)⟩,⟨Z1390,(R Z5085 u86 86),Z1390,Z1390⟩,⟨(R (R (R Z2294 u76 76) u106 106) u112 112),(R Z5637 u106 106),(R (R (R Z2294 u76 76) u106 106) u112 112),(R (R (R Z2294 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3164 127),(R (R (R Z6838 u30 30) u94 94) u122 122),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z580,Z4805,Z580,Z580⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5220 u84 84),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2515 49),(R Z5789 u106 106),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3323,(R (R Z7015 u70 70) u122 122),Z3323,Z3323⟩⟩,⟨⟨Z758,(R (R Z4911 u36 36) u76 76),Z758,Z758⟩,⟨(R u40 Z1928 40),(R Z5316 u86 86),(R u40 Z1928 40),(R u40 Z1928 40)⟩,⟨Z2764,Z6132,Z2764,Z2764⟩,⟨Z3560,(R (R Z7332 u30 30) u94 94),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3816,(R (R Z7686 u116 116) u122 122),(R (R Z188 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z5021 u76 76),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨Z2150,Z5530,Z2150,Z2150⟩,⟨(R u63 Z3024 63),(R Z6672 u122 122),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u1 Z424 1),(R Z4740 u76 76),(R Z7845 u122 122),(R u1 Z424 1)⟩,⟨Z1407,(R Z5138 u36 36),Z1407,Z1407⟩,⟨Z2330,Z5707,Z2330,Z2330⟩,⟨(R (R Z3225 u94 94) u122 122),(R Z6883 u122 122),(R (R Z3225 u94 94) u122 122),(R (R Z3225 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4831 u106 106),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R Z1762 u106 106),(R (R Z5240 u84 84) u106 106),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u49 Z2543 49),Z5816,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3393,Z7063,Z3393,Z3393⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z4931 u76 76) u84 84),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z1944,(R Z5354 u86 86),Z1944,Z1944⟩,⟨Z2793,Z6276,Z2793,Z2793⟩,⟨Z3614,(R Z7387 u122 122),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,(R (R Z7442 u30 30) u94 94),(R u65 Z24 65)⟩,⟨(R (R Z967 u81 81) u84 84),(R Z4957 u76 76),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R Z2024 u104 104),(R (R Z5383 u86 86) u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),Z6444,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z249,Z3862,(R (R Z7721 u30 30) u94 94),Z249⟩,⟨Z1288,(R Z5048 u76 76),Z1288,Z1288⟩,⟨Z2219,Z5574,Z2219,Z2219⟩,⟨Z3085,Z6742,Z3085,Z3085⟩⟩,⟨⟨Z481,(R Z4771 u84 84),Z481,Z481⟩,⟨Z1491,(R Z5165 u106 106),Z1491,Z1491⟩,⟨(R u48 Z2360 48),Z5740,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3257 127),(R Z6973 u70 70),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z718 u70 70) u94 94),(R Z4866 u36 36),(R (R Z718 u70 70) u94 94),(R (R Z718 u70 70) u94 94)⟩,⟨Z1853,(R (R Z5268 u36 36) u84 84),Z1853,Z1853⟩,⟨Z2652,(R Z5852 u106 106),Z2652,Z2652⟩,⟨Z3462,(R (R (R Z7125 u30 30) u94 94) u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3722,(R (R Z7633 u30 30) u94 94),(R u82 (R u65 Z71 65) 82)⟩,⟨Z1063,(R (R Z4981 u36 36) u76 76),Z1063,Z1063⟩,⟨Z2089,(R Z5409 u86 86),Z2089,Z2089⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z6520 u30 30) u94 94),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u15 Z315 15),Z3885,Z7754,(R u15 Z315 15)⟩,⟨Z1364,(R Z5072 u84 84),Z1364,Z1364⟩,⟨(R u48 Z2249 48),(R Z5609 u36 36),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R (R Z3123 u116 116) u122 122),Z6819,(R (R Z3123 u116 116) u122 122),(R (R Z3123 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4789 u36 36) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1606,(R (R Z5199 u84 84) u86 86),Z1606,Z1606⟩,⟨(R Z2399 u106 106),(R Z5765 u36 36),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 (R u48 Z3274 48) 63),(R Z6993 u70 70),(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4884 u106 106),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1906,(R Z5291 u84 84),Z1906,Z1906⟩,⟨(R u113 Z2731 113),(R Z6040 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3531,(R Z7166 u122 122),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3771,(R Z7657 u116 116),(R u65 Z130 65)⟩,⟨(R u88 Z1156 88),(R (R Z5005 u76 76) u106 106),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2138,Z5478,Z2138,Z2138⟩,⟨Z2977,Z6584,Z2977,Z2977⟩⟩,⟨⟨(R u40 Z360 40),Z4637,(R Z7811 u122 122),(R u40 Z360 40)⟩,⟨Z1395,(R Z5095 u106 106),Z1395,Z1395⟩,⟨Z2302,Z5652,Z2302,Z2302⟩,⟨Z3177,Z6846,Z3177,Z3177⟩⟩,⟨⟨Z588,Z4815,Z588,Z588⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5225 u36 36) u84 84),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2525 113),Z5794,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3327,(R (R Z7028 u70 70) u116 116),Z3327,Z3327⟩⟩,⟨⟨(R u48 (R u15 Z762 15) 48),(R Z4919 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨Z1932,(R Z5321 u86 86),Z1932,Z1932⟩,⟨Z2769,Z6152,Z2769,Z2769⟩,⟨Z3572,(R (R Z7343 u30 30) u94 94),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),Z3826,(R (R Z7691 u30 30) u94 94),(R (R Z192 u76 76) u84 84)⟩,⟨Z1235,(R Z5026 u76 76),Z1235,Z1235⟩,⟨Z2154,(R Z5535 u106 106),Z2154,Z2154⟩,⟨(R u63 Z3036 63),(R Z6688 u122 122),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4744 u76 76) u106 106),(R (R Z7850 u116 116) u122 122),(R u65 Z440 65)⟩,⟨Z1411,Z5145,Z1411,Z1411⟩,⟨Z2341,(R Z5714 u36 36),Z2341,Z2341⟩,⟨(R (R Z3229 u94 94) u122 122),(R Z6895 u70 70),(R (R Z3229 u94 94) u122 122),(R (R Z3229 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z659 79),Z4840,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1786 u36 36),(R Z5247 u84 84),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2549 49),(R Z5821 u106 106),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3413,(R (R Z7071 u30 30) u94 94),Z3413,Z3413⟩⟩,⟨⟨(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R Z4936 u76 76) u84 84),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z912 u81 81) 82) u84 84) u86 86)⟩,⟨Z1967,(R Z5364 u86 86),Z1967,Z1967⟩,⟨(R Z2802 u86 86),Z6300,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3618,(R Z7395 u116 116),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,Z7424,(R u1 Z4 1)⟩,⟨Z922,(R (R Z4943 u76 76) u86 86),Z922,Z922⟩,⟨(R Z1975 u70 70),(R Z5370 u86 86),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u63 Z2811 63),Z6320,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u1 Z200 1),Z3831,(R (R (R Z7696 u30 30) u94 94) u122 122),(R u1 Z200 1)⟩,⟨Z1262,(R Z5033 u76 76),Z1262,Z1262⟩,⟨Z2162,(R Z5548 u36 36),Z2162,Z2162⟩,⟨(R u127 Z3051 127),(R Z6715 u70 70),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4750 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1424,(R Z5152 u36 36),Z1424,Z1424⟩,⟨Z2347,Z5722,Z2347,Z2347⟩,⟨(R u63 Z3241 63),(R Z6922 u70 70),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z678,Z4850,Z678,Z678⟩,⟨Z1798,(R Z5255 u84 84),Z1798,Z1798⟩,⟨(R u49 Z2595 49),Z5836,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3433,Z7112,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3694,(R (R Z7578 u30 30) u94 94),(R u1 Z36 1)⟩,⟨Z990,(R Z4966 u76 76),Z990,Z990⟩,⟨(R u48 (R u40 Z2032 40) 48),(R (R Z5390 u86 86) u106 106),(R u48 (R u40 Z2032 40) 48),(R u48 (R u40 Z2032 40) 48)⟩,⟨(R u127 Z2852 127),Z6474,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z263,Z3873,(R (R (R Z7726 u30 30) u94 94) u122 122),Z263⟩,⟨(R (R Z1309 u18 18) u30 30),(R (R Z5057 u84 84) u86 86),(R (R Z1309 u18 18) u30 30),(R (R Z1309 u18 18) u30 30)⟩,⟨Z2230,Z5585,Z2230,Z2230⟩,⟨Z3094,Z6774,Z3094,Z3094⟩⟩,⟨⟨Z491,(R Z4776 u84 84),Z491,Z491⟩,⟨(R Z1496 u94 94),(R Z5176 u106 106),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2366,Z5751,Z2366,Z2366⟩,⟨(R u127 Z3263 127),(R Z6980 u70 70),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R (R Z723 u70 70) u94 94),Z4871,(R (R Z723 u70 70) u94 94),(R (R Z723 u70 70) u94 94)⟩,⟨(R (R Z1869 u104 104) u116 116),(R (R Z5275 u36 36) u84 84),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R Z2670 u36 36),Z5960,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3500,Z7133,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,(R (R Z7639 u30 30) u94 94),(R u1 Z100 1)⟩,⟨(R Z1075 u81 81),(R Z4989 u76 76),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2107,(R Z5424 u106 106),Z2107,Z2107⟩,⟨(R u49 Z2929 49),(R (R (R Z6532 u30 30) u94 94) u122 122),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u79 Z331 79),Z4153,(R Z7760 u116 116),(R u79 Z331 79)⟩,⟨Z1375,(R Z5077 u86 86),Z1375,Z1375⟩,⟨(R u48 Z2261 48),Z5622,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u63 Z3140 63),(R (R Z6830 u30 30) u94 94),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4794 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u88 Z1649 88),(R (R Z5206 u84 84) u86 86),(R u88 Z1649 88),(R u88 Z1649 88)⟩,⟨(R u48 (R u40 Z2465 40) 48),(R (R Z5771 u36 36) u106 106),(R u48 (R u40 Z2465 40) 48),(R u48 (R u40 Z2465 40) 48)⟩,⟨(R u127 Z3297 127),(R Z6999 u70 70),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z749 79),Z4901,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1920,(R (R Z5297 u84 84) u106 106),Z1920,Z1920⟩,⟨(R u113 Z2743 113),(R Z6084 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3539,Z7295,Z3539,Z3539⟩⟩⟩,⟨⟨⟨Z155,Z3797,Z7674,Z155⟩,⟨Z1171,(R (R Z5012 u36 36) u76 76),Z1171,Z1171⟩,⟨Z2143,(R Z5491 u106 106),Z2143,Z2143⟩,⟨Z2987,Z6612,Z2987,Z2987⟩⟩,⟨⟨(R u88 Z396 88),(R Z4733 u76 76),(R Z7836 u122 122),(R u88 Z396 88)⟩,⟨Z1400,Z5112,Z1400,Z1400⟩,⟨(R Z2317 u47 47),(R Z5667 u36 36),(R Z2317 u47 47),(R Z2317 u47 47)⟩,⟨(R Z3199 u30 30),(R Z6873 u122 122),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z621 15),Z4820,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1736 u36 36),(R Z5233 u84 84),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2531 113),(R Z5800 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3357,(R (R (R Z7035 u70 70) u116 116) u122 122),Z3357,Z3357⟩⟩,⟨⟨(R u48 (R u15 Z767 15) 48),(R (R Z4924 u76 76) u84 84),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u40 Z1937 40),(R Z5338 u86 86),(R u40 Z1937 40),(R u40 Z1937 40)⟩,⟨Z2778,Z6248,Z2778,Z2778⟩,⟨Z3589,(R (R Z7351 u30 30) u94 94),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3642,Z7432,(R u1 Z9 1)⟩,⟨Z941,(R (R Z4949 u76 76) u86 86),Z941,Z941⟩,⟨(R u40 Z1981 40),(R (R Z5374 u36 36) u86 86),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u63 Z2821 63),(R Z6348 u122 122),(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u1 Z213 1),Z3845,(R (R (R Z7704 u30 30) u94 94) u122 122),(R u1 Z213 1)⟩,⟨Z1274,(R (R Z5037 u76 76) u106 106),Z1274,Z1274⟩,⟨Z2204,Z5557,Z2204,Z2204⟩,⟨(R u127 Z3062 127),(R Z6726 u70 70),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z460,(R Z4758 u36 36),Z460,Z460⟩,⟨(R (R Z1444 u76 76) u84 84),Z5157,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u48 Z2351 48),Z5730,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u127 Z3250 127),(R Z6934 u70 70),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z693,Z4857,Z693,Z693⟩,⟨Z1812,(R Z5260 u84 84),Z1812,Z1812⟩,⟨(R u49 Z2610 49),(R Z5841 u106 106),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3439,(R Z7117 u122 122),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3706,(R (R (R Z7585 u30 30) u94 94) u116 116),(R u1 Z42 1)⟩,⟨(R (R Z996 u18 18) u24 24),(R Z4970 u76 76),(R (R Z996 u18 18) u24 24),(R (R Z996 u18 18) u24 24)⟩,⟨(R u40 Z2040 40),(R (R Z5397 u86 86) u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u40 Z2862 40),(R Z6492 u122 122),(R u40 Z2862 40),(R u40 Z2862 40)⟩⟩,⟨⟨Z270,Z3877,(R (R (R Z7730 u30 30) u94 94) u116 116),Z270⟩,⟨(R u82 Z1322 82),(R Z5062 u84 84),(R u82 Z1322 82),(R u82 Z1322 82)⟩,⟨Z2240,Z5599,Z2240,Z2240⟩,⟨Z3107,Z6783,Z3107,Z3107⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R Z4781 u84 84),(R (R Z508 u76 76) u106 106),(R (R Z508 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5192,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2383,(R Z5756 u36 36),Z2383,Z2383⟩,⟨(R u63 (R u48 Z3267 48) 63),(R (R (R Z6984 u30 30) u70 70) u94 94),(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4876 u106 106),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1893,(R Z5282 u84 84),Z1893,Z1893⟩,⟨Z2700,Z6000,Z2700,Z2700⟩,⟨Z3510,Z7158,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3761,Z7644,(R u65 Z116 65)⟩,⟨(R (R (R Z1102 u18 18) u24 24) u30 30),(R Z4993 u76 76),(R (R (R Z1102 u18 18) u24 24) u30 30),(R (R (R Z1102 u18 18) u24 24) u30 30)⟩,⟨Z2125,Z5441,Z2125,Z2125⟩,⟨(R u113 Z2955 113),Z6552,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4277 u86 86),Z7764,(R u79 Z341 79)⟩,⟨Z1387,(R (R Z5081 u86 86) u106 106),Z1387,Z1387⟩,⟨(R (R (R Z2291 u76 76) u106 106) u112 112),Z5631,(R (R (R Z2291 u76 76) u106 106) u112 112),(R (R (R Z2291 u76 76) u106 106) u112 112)⟩,⟨(R u127 Z3154 127),(R (R Z6835 u30 30) u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z567,Z4799,Z567,Z567⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5214 u84 84),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2509 49),(R Z5777 u36 36),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3318,(R Z7012 u70 70),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z754 79),(R Z4906 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u40 Z1925 40),(R Z5310 u84 84),(R u40 Z1925 40),(R u40 Z1925 40)⟩,⟨Z2755,Z6112,Z2755,Z2755⟩,⟨Z3553,(R Z7306 u122 122),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3811,Z7680,(R Z165 u36 36)⟩,⟨(R u88 Z1218 88),(R (R Z5018 u36 36) u76 76),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨Z2147,Z5510,Z2147,Z2147⟩,⟨Z3018,Z6656,Z3018,Z3018⟩⟩,⟨⟨(R u1 Z415 1),(R Z4737 u76 76),(R Z7842 u122 122),(R u1 Z415 1)⟩,⟨Z1404,Z5125,Z1404,Z1404⟩,⟨Z2327,Z5685,Z2327,Z2327⟩,⟨Z3211,(R Z6877 u122 122),Z3211,Z3211⟩⟩,⟨⟨(R u79 Z645 79),Z4825,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R Z1759 u106 106),(R (R Z5237 u36 36) u84 84),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R u113 (R Z2540 u81 81) 113),Z5810,(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3378,Z7058,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z792 79),(R (R Z4928 u76 76) u84 84),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z1941,(R (R Z5345 u86 86) u106 106),Z1941,Z1941⟩,⟨Z2787,Z6260,Z2787,Z2787⟩,⟨Z3595,(R Z7359 u116 116),Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,(R (R Z7439 u30 30) u94 94),(R u65 Z20 65)⟩,⟨(R (R Z964 u81 81) u84 84),(R Z4953 u76 76),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R Z2003 u47 47),(R (R Z5380 u36 36) u86 86),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u127 Z2834 127),Z6420,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u65 Z238 65),Z3858,(R (R (R Z7711 u30 30) u94 94) u122 122),(R u65 Z238 65)⟩,⟨(R Z1285 u81 81),(R Z5044 u76 76),(R Z1285 u81 81),(R Z1285 u81 81)⟩,⟨(R Z2214 u47 47),Z5564,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z3073,(R (R Z6730 u70 70) u122 122),Z3073,Z3073⟩⟩,⟨⟨Z475,Z4765,Z475,Z475⟩,⟨(R Z1470 u30 30),Z5162,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2357,(R Z5735 u106 106),Z2357,Z2357⟩,⟨(R u127 Z3254 127),(R Z6969 u70 70),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4861 u36 36) u106 106),(R Z697 u30 30),(R Z697 u30 30)⟩,⟨Z1817,(R Z5265 u84 84),Z1817,Z1817⟩,⟨(R u113 Z2635 113),(R Z5846 u106 106),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R (R Z7122 u30 30) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3716,Z7610,(R u65 Z65 65)⟩,⟨Z1032,(R Z4978 u76 76),Z1032,Z1032⟩,⟨(R u40 (R Z2053 u36 36) 40),(R (R Z5402 u86 86) u106 106),(R u40 (R Z2053 u36 36) 40),(R u40 (R Z2053 u36 36) 40)⟩,⟨(R Z2881 u24 24),(R (R Z6504 u30 30) u94 94),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨Z300,Z3881,Z7744,Z300⟩,⟨Z1343,(R (R Z5066 u84 84) u106 106),Z1343,Z1343⟩,⟨Z2245,Z5606,Z2245,Z2245⟩,⟨(R Z3120 u122 122),Z6816,(R Z3120 u122 122),(R Z3120 u122 122)⟩⟩,⟨⟨Z512,(R Z4786 u86 86),Z512,Z512⟩,⟨(R u127 (R u79 Z1595 79) 127),(R (R Z5196 u84 84) u86 86),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R (R Z2396 u106 106) u112 112),(R (R Z5761 u36 36) u106 106),(R (R Z2396 u106 106) u112 112),(R (R Z2396 u106 106) u112 112)⟩,⟨(R u63 Z3271 63),(R (R (R (R Z6989 u30 30) u70 70) u94 94) u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),Z4881,(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨Z1900,(R Z5287 u84 84),Z1900,Z1900⟩,⟨(R u49 Z2707 49),Z6024,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3517,Z7163,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3765,(R Z7649 u116 116),(R u65 Z127 65)⟩,⟨(R Z1151 u24 24),(R (R Z5002 u36 36) u76 76),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨(R Z2134 u106 106),(R (R Z5466 u36 36) u106 106),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z2966,(R Z6568 u122 122),Z2966,Z2966⟩⟩,⟨⟨Z349,(R Z4595 u106 106),(R Z7768 u122 122),Z349⟩,⟨Z1392,(R Z5086 u86 86),Z1392,Z1392⟩,⟨Z2295,Z5646,Z2295,Z2295⟩,⟨(R u127 Z3165 127),Z6842,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z581,(R Z4806 u106 106),Z581,Z581⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5222 u84 84),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2518 49),Z5790,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3324,(R Z7025 u70 70),Z3324,Z3324⟩⟩,⟨⟨(R u15 Z759 15),(R Z4912 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1929,(R (R Z5317 u36 36) u86 86),Z1929,Z1929⟩,⟨Z2766,Z6136,Z2766,Z2766⟩,⟨Z3561,Z7333,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3817,(R Z7687 u122 122),(R Z189 u76 76)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z5022 u76 76) u106 106),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2151,(R Z5532 u36 36),Z2151,Z2151⟩,⟨(R u63 Z3025 63),Z6676,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4741 u36 36) u76 76),(R Z7846 u116 116),(R u1 Z426 1)⟩,⟨Z1408,Z5139,Z1408,Z1408⟩,⟨Z2338,(R Z5708 u36 36),Z2338,Z2338⟩,⟨(R (R Z3226 u94 94) u122 122),(R Z6889 u70 70),(R (R Z3226 u94 94) u122 122),(R (R Z3226 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z656 79),Z4835,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1763 u106 106),(R Z5244 u84 84),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u49 Z2544 49),(R Z5817 u106 106),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3394,(R Z7065 u116 116),Z3394,Z3394⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R (R Z4932 u76 76) u84 84),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1955,(R Z5360 u86 86),Z1955,Z1955⟩,⟨Z2796,Z6280,Z2796,Z2796⟩,⟨Z3615,(R Z7389 u116 116),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R (R (R Z7443 u30 30) u94 94) u122 122),(R u65 Z25 65)⟩,⟨(R Z969 u81 81),(R (R Z4959 u76 76) u106 106),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R Z2025 u104 104),(R Z5384 u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),(R Z6448 u122 122),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z250,Z3863,(R (R (R Z7722 u30 30) u94 94) u122 122),Z250⟩,⟨Z1291,(R Z5049 u76 76),Z1291,Z1291⟩,⟨Z2223,Z5575,Z2223,Z2223⟩,⟨Z3086,Z6744,Z3086,Z3086⟩⟩,⟨⟨Z482,(R Z4772 u84 84),Z482,Z482⟩,⟨Z1492,Z5169,Z1492,Z1492⟩,⟨(R u48 Z2361 48),Z5741,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3258 127),(R Z6974 u70 70),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R Z719 u70 70),(R Z4867 u36 36),(R Z719 u70 70),(R Z719 u70 70)⟩,⟨Z1859,(R (R Z5269 u36 36) u84 84),Z1859,Z1859⟩,⟨Z2656,Z5868,Z2656,Z2656⟩,⟨Z3463,(R (R Z7126 u30 30) u94 94),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z88,Z3733,(R (R Z7634 u30 30) u94 94),Z88⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z4982 u76 76),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨Z2095,(R Z5411 u86 86),Z2095,Z2095⟩,⟨Z2912,(R (R (R Z6521 u30 30) u94 94) u116 116),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z317 15),Z3886,Z7755,(R u15 Z317 15)⟩,⟨Z1366,(R Z5073 u86 86),Z1366,Z1366⟩,⟨Z2252,(R Z5614 u36 36),Z2252,Z2252⟩,⟨Z3124,Z6824,Z3124,Z3124⟩⟩,⟨⟨(R u15 Z519 15),(R Z4790 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R Z1627 u24 24) u30 30),(R (R Z5200 u84 84) u86 86),(R (R Z1627 u24 24) u30 30),(R (R Z1627 u24 24) u30 30)⟩,⟨(R (R Z2400 u106 106) u112 112),(R Z5766 u36 36),(R (R Z2400 u106 106) u112 112),(R (R Z2400 u106 106) u112 112)⟩,⟨(R u127 Z3291 127),(R Z6995 u70 70),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4886 u106 106),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1911,(R (R Z5292 u84 84) u106 106),Z1911,Z1911⟩,⟨(R u113 Z2732 113),(R Z6054 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3533,Z7168,Z3533,Z3533⟩⟩⟩,⟨⟨⟨Z139,Z3773,Z7658,Z139⟩,⟨(R u88 Z1158 88),(R Z5006 u76 76),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2139,Z5479,Z2139,Z2139⟩,⟨Z2978,Z6588,Z2978,Z2978⟩⟩,⟨⟨Z364,(R Z4649 u106 106),Z7813,Z364⟩,⟨Z1396,Z5100,Z1396,Z1396⟩,⟨Z2303,(R Z5653 u36 36),Z2303,Z2303⟩,⟨Z3182,(R Z6847 u122 122),Z3182,Z3182⟩⟩,⟨⟨Z589,(R Z4816 u36 36),Z589,Z589⟩,⟨Z1712,(R Z5226 u84 84),Z1712,Z1712⟩,⟨(R u113 Z2526 113),Z5795,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3328,(R Z7029 u70 70),Z3328,Z3328⟩⟩,⟨⟨(R u15 Z763 15),(R Z4920 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1933,(R Z5324 u86 86),Z1933,Z1933⟩,⟨Z2773,Z6156,Z2773,Z2773⟩,⟨Z3575,(R (R Z7347 u30 30) u94 94),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),Z3827,(R (R Z7692 u30 30) u94 94),(R (R Z193 u76 76) u84 84)⟩,⟨Z1236,(R Z5027 u76 76),Z1236,Z1236⟩,⟨Z2155,Z5539,Z2155,Z2155⟩,⟨(R u63 Z3037 63),Z6696,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4745 u76 76),(R Z7851 u122 122),(R u65 Z441 65)⟩,⟨Z1412,Z5146,Z1412,Z1412⟩,⟨Z2342,(R Z5715 u36 36),Z2342,Z2342⟩,⟨(R u63 Z3232 63),(R Z6896 u70 70),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4841,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R Z1788 u36 36),(R (R Z5248 u36 36) u84 84),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2573 113),(R Z5822 u106 106),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3417,(R (R Z7096 u30 30) u94 94),Z3417,Z3417⟩⟩,⟨⟨(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R Z4938 u76 76) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z913 u81 81) 82) u84 84) u86 86)⟩,⟨(R Z1971 u104 104),(R Z5365 u86 86),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R Z2803 u86 86),Z6302,(R Z2803 u86 86),(R Z2803 u86 86)⟩,⟨Z3619,(R Z7397 u122 122),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,Z7426,(R u1 Z5 1)⟩,⟨Z937,(R (R Z4944 u76 76) u86 86),Z937,Z937⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5371 u86 86),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u63 Z2814 63),Z6328,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u1 Z201 1),Z3832,(R (R Z7700 u30 30) u94 94),(R u1 Z201 1)⟩,⟨Z1264,(R Z5034 u76 76),Z1264,Z1264⟩,⟨Z2189,(R Z5549 u36 36),Z2189,Z2189⟩,⟨(R u127 Z3056 127),(R Z6719 u70 70),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4751 u84 84),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1427,(R Z5154 u36 36),Z1427,Z1427⟩,⟨Z2348,Z5723,Z2348,Z2348⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z6924 u70 70),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z682,Z4851,Z682,Z682⟩,⟨Z1799,(R Z5256 u84 84),Z1799,Z1799⟩,⟨(R u49 Z2596 49),Z5837,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3434,Z7113,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3697,(R (R Z7582 u30 30) u94 94),(R u1 Z37 1)⟩,⟨(R (R Z991 u18 18) u24 24),(R Z4967 u76 76),(R (R Z991 u18 18) u24 24),(R (R Z991 u18 18) u24 24)⟩,⟨(R u40 Z2033 40),(R Z5394 u86 86),(R u40 Z2033 40),(R u40 Z2033 40)⟩,⟨Z2855,Z6476,Z2855,Z2855⟩⟩,⟨⟨Z264,Z3874,(R (R (R Z7727 u30 30) u94 94) u116 116),Z264⟩,⟨(R (R Z1310 u18 18) u30 30),(R Z5058 u84 84),(R (R Z1310 u18 18) u30 30),(R (R Z1310 u18 18) u30 30)⟩,⟨Z2236,Z5586,Z2236,Z2236⟩,⟨Z3095,(R Z6776 u116 116),Z3095,Z3095⟩⟩,⟨⟨Z502,(R (R Z4777 u84 84) u106 106),Z502,Z502⟩,⟨(R Z1497 u94 94),(R Z5177 u106 106),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2367,(R Z5753 u36 36),Z2367,Z2367⟩,⟨Z3264,(R (R Z6981 u70 70) u122 122),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z726 15),Z4873,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5276 u36 36) u84 84),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2671 u36 36),(R (R Z5985 u30 30) u94 94),(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3505,(R Z7134 u116 116),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,(R (R (R Z7640 u30 30) u94 94) u116 116),(R u1 Z101 1)⟩,⟨Z1086,(R Z4990 u76 76),Z1086,Z1086⟩,⟨Z2108,Z5429,Z2108,Z2108⟩,⟨(R u49 Z2932 49),Z6536,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z334 79),Z4155,Z7761,(R u79 Z334 79)⟩,⟨Z1376,(R (R Z5078 u36 36) u86 86),Z1376,Z1376⟩,⟨Z2276,Z5623,Z2276,Z2276⟩,⟨(R u127 Z3151 127),(R (R Z6831 u30 30) u94 94),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4796 u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u88 Z1650 88),(R (R Z5207 u84 84) u86 86),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨(R u48 (R u40 Z2468 40) 48),(R (R Z5772 u36 36) u106 106),(R u48 (R u40 Z2468 40) 48),(R u48 (R u40 Z2468 40) 48)⟩,⟨(R u127 Z3299 127),(R (R Z7000 u70 70) u122 122),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z750 79),Z4902,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1922,(R Z5301 u84 84),Z1922,Z1922⟩,⟨(R u113 Z2744 113),(R Z6096 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3540,(R (R Z7296 u30 30) u94 94),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z158,Z3799,Z7676,Z158⟩,⟨Z1181,(R (R Z5013 u36 36) u76 76),Z1181,Z1181⟩,⟨Z2144,(R Z5492 u106 106),Z2144,Z2144⟩,⟨Z2989,Z6616,Z2989,Z2989⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),(R (R Z4734 u76 76) u84 84),(R Z7837 u116 116),(R (R Z401 u70 70) u104 104)⟩,⟨Z1401,Z5113,Z1401,Z1401⟩,⟨(R Z2318 u47 47),(R Z5673 u106 106),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨(R Z3200 u30 30),Z6874,(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z622 15),Z4821,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1737,(R Z5234 u84 84),Z1737,Z1737⟩,⟨(R u113 Z2534 113),(R Z5801 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3359,(R (R Z7036 u70 70) u122 122),Z3359,Z3359⟩⟩,⟨⟨(R u48 (R u15 Z768 15) 48),(R (R Z4925 u76 76) u84 84),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u40 Z1938 40),(R Z5341 u86 86),(R u40 Z1938 40),(R u40 Z1938 40)⟩,⟨Z2779,(R (R Z6250 u30 30) u94 94),Z2779,Z2779⟩,⟨Z3591,(R (R (R Z7352 u30 30) u94 94) u122 122),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3644,(R (R Z7434 u30 30) u94 94),(R u1 Z12 1)⟩,⟨Z943,(R (R Z4950 u76 76) u86 86),Z943,Z943⟩,⟨(R u40 Z1983 40),(R (R (R Z5375 u36 36) u86 86) u106 106),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u63 Z2824 63),Z6404,(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u65 Z232 65),Z3847,(R (R Z7708 u30 30) u94 94),(R u65 Z232 65)⟩,⟨Z1280,(R (R Z5039 u76 76) u106 106),Z1280,Z1280⟩,⟨(R Z2210 u47 47),Z5558,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u127 Z3063 127),(R Z6727 u70 70),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z470,Z4759,Z470,Z470⟩,⟨(R (R Z1445 u76 76) u84 84),(R Z5158 u106 106),(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u48 Z2352 48),Z5731,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3251 127),(R (R (R Z6935 u30 30) u70 70) u94 94),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4858,(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z1813,(R (R Z5261 u84 84) u106 106),Z1813,Z1813⟩,⟨(R u113 Z2632 113),(R Z5842 u106 106),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3449,(R (R Z7118 u30 30) u94 94),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3708,(R (R Z7586 u30 30) u94 94),(R u1 Z44 1)⟩,⟨Z1023,(R (R Z4972 u76 76) u106 106),Z1023,Z1023⟩,⟨(R u48 (R u40 Z2044 40) 48),(R (R Z5398 u86 86) u106 106),(R u48 (R u40 Z2044 40) 48),(R u48 (R u40 Z2044 40) 48)⟩,⟨(R u40 Z2865 40),(R (R Z6493 u30 30) u94 94),(R u40 Z2865 40),(R u40 Z2865 40)⟩⟩,⟨⟨Z271,Z3878,(R (R (R (R Z7731 u30 30) u94 94) u116 116) u122 122),Z271⟩,⟨(R u82 Z1328 82),(R (R Z5063 u36 36) u84 84),(R u82 Z1328 82),(R u82 Z1328 82)⟩,⟨Z2241,Z5600,Z2241,Z2241⟩,⟨Z3116,Z6788,Z3116,Z3116⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R Z4782 u84 84),(R (R Z509 u76 76) u106 106),(R (R Z509 u76 76) u106 106)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5193 u84 84) u86 86),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2384,(R Z5758 u36 36),Z2384,Z2384⟩,⟨(R u63 Z3268 63),(R (R (R Z6986 u30 30) u70 70) u94 94),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z733 15),Z4877,(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1894,(R Z5283 u84 84),Z1894,Z1894⟩,⟨(R u49 Z2701 49),Z6008,(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3512,Z7159,Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3762,Z7646,(R u65 Z117 65)⟩,⟨Z1129,(R (R Z4995 u76 76) u106 106),Z1129,Z1129⟩,⟨(R Z2130 u106 106),(R Z5447 u106 106),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u113 Z2956 113),Z6556,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4279 u86 86),(R Z7765 u122 122),(R u79 Z343 79)⟩,⟨Z1388,(R Z5082 u86 86),Z1388,Z1388⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z5635 u106 106),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u127 Z3162 127),(R (R (R Z6836 u30 30) u94 94) u116 116),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z576,(R Z4803 u36 36),Z576,Z576⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5215 u84 84) u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2510 49),(R Z5786 u36 36),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3320,(R (R Z7013 u70 70) u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z755 79),(R Z4909 u76 76),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u40 Z1926 40),(R Z5311 u84 84),(R u40 Z1926 40),(R u40 Z1926 40)⟩,⟨Z2757,(R (R Z6125 u30 30) u94 94),Z2757,Z2757⟩,⟨Z3555,(R (R Z7321 u30 30) u94 94),Z3555,Z3555⟩⟩⟩,⟨⟨⟨Z174,Z3813,(R Z7684 u122 122),Z174⟩,⟨(R u88 Z1228 88),(R (R Z5019 u36 36) u76 76),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨Z2148,Z5519,Z2148,Z2148⟩,⟨(R u63 Z3019 63),Z6660,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u1 Z420 1),(R Z4738 u76 76),(R Z7843 u116 116),(R u1 Z420 1)⟩,⟨Z1405,Z5135,Z1405,Z1405⟩,⟨Z2328,(R Z5690 u106 106),Z2328,Z2328⟩,⟨Z3217,Z6879,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z646 79),(R Z4828 u36 36),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R Z1760 u106 106),(R Z5238 u84 84),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2541,Z5814,Z2541,Z2541⟩,⟨Z3380,Z7059,Z3380,Z3380⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R (R Z4929 u76 76) u84 84),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1942,(R Z5349 u86 86),Z1942,Z1942⟩,⟨Z2790,Z6264,Z2790,Z2790⟩,⟨Z3596,Z7360,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R (R Z7440 u30 30) u94 94),(R u65 Z21 65)⟩,⟨(R (R Z965 u81 81) u84 84),(R Z4954 u76 76),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨Z2015,(R (R Z5381 u36 36) u86 86),Z2015,Z2015⟩,⟨(R u127 Z2837 127),Z6428,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u65 Z239 65),Z3860,(R (R Z7719 u30 30) u94 94),(R u65 Z239 65)⟩,⟨(R Z1286 u81 81),(R Z5045 u76 76),(R Z1286 u81 81),(R Z1286 u81 81)⟩,⟨Z2217,(R Z5569 u106 106),Z2217,Z2217⟩,⟨Z3080,(R (R Z6737 u30 30) u94 94),Z3080,Z3080⟩⟩,⟨⟨Z478,(R (R Z4768 u84 84) u86 86),Z478,Z478⟩,⟨(R Z1471 u30 30),Z5163,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2358,(R Z5736 u106 106),Z2358,Z2358⟩,⟨(R u127 Z3255 127),(R (R (R Z6971 u30 30) u70 70) u94 94),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z704,(R Z4863 u36 36),Z704,Z704⟩,⟨Z1846,(R Z5266 u84 84),Z1846,Z1846⟩,⟨(R u113 Z2636 113),(R Z5850 u106 106),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,(R (R Z7123 u30 30) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3718,Z7621,(R u82 (R u65 Z69 65) 82)⟩,⟨Z1046,(R Z4979 u76 76),Z1046,Z1046⟩,⟨Z2083,(R Z5405 u86 86),Z2083,Z2083⟩,⟨(R u88 Z2889 88),(R (R Z6512 u30 30) u94 94),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u15 Z308 15),Z3882,Z7746,(R u15 Z308 15)⟩,⟨Z1362,(R Z5070 u84 84),Z1362,Z1362⟩,⟨Z2246,Z5607,Z2246,Z2246⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z6817 u122 122),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4787 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5197 u84 84) u86 86),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z5762 u36 36),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 (R u48 Z3272 48) 63),(R (R (R Z6990 u30 30) u70 70) u94 94),(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z742 79),Z4882,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1901,(R Z5289 u84 84),Z1901,Z1901⟩,⟨(R u49 Z2719 49),(R Z6028 u122 122),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3527,(R Z7164 u116 116),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3767,Z7650,(R u65 Z128 65)⟩,⟨(R Z1153 u24 24),(R Z5003 u76 76),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2135,Z5473,Z2135,Z2135⟩,⟨Z2968,Z6572,Z2968,Z2968⟩⟩,⟨⟨Z353,Z4617,(R Z7796 u122 122),Z353⟩,⟨Z1393,(R Z5087 u86 86),Z1393,Z1393⟩,⟨Z2300,Z5650,Z2300,Z2300⟩,⟨(R u127 Z3166 127),Z6843,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z585,Z4813,Z585,Z585⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5223 u84 84),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2520 49),Z5791,(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨Z3325,(R (R Z7026 u70 70) u122 122),Z3325,Z3325⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4914 u76 76) u106 106),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1930,(R Z5318 u86 86),Z1930,Z1930⟩,⟨Z2767,Z6140,Z2767,Z2767⟩,⟨Z3563,Z7338,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3820,(R (R Z7688 u30 30) u94 94),(R Z190 u84 84)⟩,⟨(R u88 (R Z1233 u84 84) 88),(R Z5023 u76 76),(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨Z2152,Z5533,Z2152,Z2152⟩,⟨(R u63 Z3030 63),Z6684,(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4742 u76 76),(R (R Z7847 u116 116) u122 122),(R u65 Z434 65)⟩,⟨Z1409,Z5140,Z1409,Z1409⟩,⟨Z2339,(R Z5709 u36 36),Z2339,Z2339⟩,⟨(R Z3227 u94 94),(R (R (R Z6890 u30 30) u70 70) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u79 Z657 79),Z4836,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1765,(R Z5245 u84 84),Z1765,Z1765⟩,⟨(R u49 Z2546 49),(R Z5818 u106 106),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3395,Z7066,Z3395,Z3395⟩⟩,⟨⟨(R u82 Z910 82),(R (R Z4934 u76 76) u84 84),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1956,(R Z5361 u86 86),Z1956,Z1956⟩,⟨Z2800,Z6288,Z2800,Z2800⟩,⟨Z3616,Z7390,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3686,(R Z7450 u116 116),(R u65 Z28 65)⟩,⟨Z978,(R Z4960 u76 76),Z978,Z978⟩,⟨(R Z2027 u104 104),(R Z5387 u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),Z6460,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z255,Z3864,(R (R Z7723 u30 30) u94 94),Z255⟩,⟨Z1292,(R Z5054 u76 76),Z1292,Z1292⟩,⟨Z2224,Z5578,Z2224,Z2224⟩,⟨Z3087,(R Z6747 u122 122),Z3087,Z3087⟩⟩,⟨⟨Z483,(R Z4773 u84 84),Z483,Z483⟩,⟨Z1493,(R Z5172 u106 106),Z1493,Z1493⟩,⟨(R u48 Z2362 48),Z5744,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨(R u127 Z3259 127),(R Z6977 u70 70),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z720 u94 94),Z4868,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R (R Z5270 u36 36) u84 84) u106 106),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2662,Z5872,Z2662,Z2662⟩,⟨Z3465,(R (R (R Z7127 u30 30) u94 94) u122 122),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,(R (R Z7635 u30 30) u94 94),(R u1 Z89 1)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z4983 u76 76),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨Z2096,(R Z5415 u86 86),Z2096,Z2096⟩,⟨(R u49 Z2914 49),(R (R (R Z6524 u30 30) u94 94) u116 116),(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨(R u15 Z318 15),Z3993,(R Z7756 u116 116),(R u15 Z318 15)⟩,⟨Z1369,(R Z5074 u86 86),Z1369,Z1369⟩,⟨(R u48 Z2254 48),(R Z5615 u36 36),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u63 Z3127 63),Z6825,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4791 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1629 u30 30),(R (R (R Z5201 u84 84) u86 86) u106 106),(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5767 u36 36),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6996 u70 70),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z746 79),(R Z4887 u106 106),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1912,(R (R Z5293 u84 84) u106 106),Z1912,Z1912⟩,⟨(R u113 Z2733 113),(R (R (R Z6060 u30 30) u70 70) u94 94),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3534,(R Z7169 u122 122),Z3534,Z3534⟩⟩⟩,⟨⟨⟨Z141,Z3774,Z7663,Z141⟩,⟨(R u88 Z1159 88),(R Z5009 u76 76),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2140,(R Z5481 u106 106),Z2140,Z2140⟩,⟨Z2981,Z6596,Z2981,Z2981⟩⟩,⟨⟨(R u40 Z366 40),(R Z4651 u106 106),(R Z7817 u122 122),(R u40 Z366 40)⟩,⟨Z1397,Z5104,Z1397,Z1397⟩,⟨Z2304,Z5661,Z2304,Z2304⟩,⟨Z3188,(R Z6862 u122 122),Z3188,Z3188⟩⟩,⟨⟨Z590,Z4817,Z590,Z590⟩,⟨(R Z1733 u36 36),(R Z5227 u84 84),(R Z1733 u36 36),(R Z1733 u36 36)⟩,⟨(R u113 Z2527 113),(R Z5796 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3351,(R Z7032 u70 70),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z764 15),(R (R (R Z4921 u76 76) u84 84) u86 86),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1934,(R Z5329 u86 86),Z1934,Z1934⟩,⟨Z2774,Z6164,Z2774,Z2774⟩,⟨Z3577,(R (R Z7348 u30 30) u94 94),Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z194,Z3828,(R (R Z7693 u30 30) u94 94),Z194⟩,⟨Z1257,(R Z5028 u76 76),Z1257,Z1257⟩,⟨Z2156,Z5540,Z2156,Z2156⟩,⟨(R u127 Z3045 127),(R Z6700 u122 122),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4746 u76 76),(R (R Z7852 u116 116) u122 122),(R u65 Z446 65)⟩,⟨Z1413,(R Z5148 u36 36),Z1413,Z1413⟩,⟨Z2343,(R Z5716 u36 36),Z2343,Z2343⟩,⟨(R u63 Z3233 63),(R (R Z6900 u70 70) u122 122),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z669,(R Z4842 u106 106),Z669,Z669⟩,⟨(R Z1789 u36 36),(R Z5249 u84 84),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 (R u82 Z2574 82) 113),Z5825,(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3418,(R (R Z7107 u30 30) u94 94),Z3418,Z3418⟩⟩,⟨⟨(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R Z4939 u76 76) u86 86),(R (R u82 (R Z914 u81 81) 82) u84 84),(R (R u82 (R Z914 u81 81) 82) u84 84)⟩,⟨(R (R Z1972 u70 70) u104 104),(R (R Z5366 u86 86) u106 106),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R Z2804 u86 86),Z6304,(R Z2804 u86 86),(R Z2804 u86 86)⟩,⟨Z3620,(R (R Z7412 u30 30) u94 94),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3639,Z7429,(R u1 Z7 1)⟩,⟨Z938,(R (R (R Z4945 u76 76) u86 86) u106 106),Z938,Z938⟩,⟨Z1977,(R Z5372 u86 86),Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6332,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u1 Z206 1),Z3842,(R (R (R Z7702 u30 30) u94 94) u116 116),(R u1 Z206 1)⟩,⟨Z1265,(R Z5035 u76 76),Z1265,Z1265⟩,⟨Z2191,(R Z5552 u106 106),Z2191,Z2191⟩,⟨(R u127 Z3057 127),(R (R (R Z6720 u30 30) u70 70) u94 94),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z455,(R Z4752 u86 86),Z455,Z455⟩,⟨Z1433,(R Z5155 u36 36),Z1433,Z1433⟩,⟨(R u48 Z2349 48),(R Z5725 u106 106),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u127 Z3248 127),(R (R Z6929 u70 70) u116 116),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z686,(R Z4852 u106 106),Z686,Z686⟩,⟨Z1800,(R (R Z5258 u36 36) u84 84),Z1800,Z1800⟩,⟨(R u49 Z2597 49),(R Z5838 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3436,Z7114,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3703,(R (R Z7583 u30 30) u94 94),(R u1 Z39 1)⟩,⟨(R (R Z992 u18 18) u24 24),(R Z4968 u76 76),(R (R Z992 u18 18) u24 24),(R (R Z992 u18 18) u24 24)⟩,⟨(R u48 (R u40 Z2038 40) 48),(R Z5395 u86 86),(R u48 (R u40 Z2038 40) 48),(R u48 (R u40 Z2038 40) 48)⟩,⟨Z2859,Z6486,Z2859,Z2859⟩⟩,⟨⟨Z267,Z3875,(R (R Z7728 u30 30) u94 94),Z267⟩,⟨(R u82 Z1316 82),(R Z5059 u84 84),(R u82 Z1316 82),(R u82 Z1316 82)⟩,⟨Z2237,Z5596,Z2237,Z2237⟩,⟨Z3096,Z6781,Z3096,Z3096⟩⟩,⟨⟨(R Z506 u76 76),(R Z4778 u84 84),(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1499,Z5186,Z1499,Z1499⟩,⟨Z2368,(R (R Z5754 u36 36) u106 106),Z2368,Z2368⟩,⟨(R u63 Z3265 63),(R (R (R Z6982 u30 30) u70 70) u94 94),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4874,(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R Z5277 u84 84),Z1871,Z1871⟩,⟨(R Z2672 u36 36),(R (R Z5988 u30 30) u94 94),(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3506,Z7135,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3759,(R (R Z7641 u30 30) u94 94),(R u1 Z104 1)⟩,⟨(R (R (R Z1098 u18 18) u24 24) u30 30),(R Z4991 u76 76),(R (R (R Z1098 u18 18) u24 24) u30 30),(R (R (R Z1098 u18 18) u24 24) u30 30)⟩,⟨Z2121,(R Z5433 u36 36),Z2121,Z2121⟩,⟨(R u113 Z2952 113),Z6540,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4189 u84 84) u86 86),(R Z7762 u122 122),(R u79 Z335 79)⟩,⟨Z1381,(R Z5079 u86 86),Z1381,Z1381⟩,⟨(R (R Z2289 u106 106) u112 112),Z5624,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨(R u127 Z3152 127),(R (R Z6833 u30 30) u94 94),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4797 u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u88 Z1652 88),(R (R Z5212 u36 36) u84 84),(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R u48 (R u40 Z2469 40) 48),(R (R Z5773 u36 36) u106 106),(R u48 (R u40 Z2469 40) 48),(R u48 (R u40 Z2469 40) 48)⟩,⟨(R Z3316 u112 112),(R (R Z7008 u70 70) u122 122),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4904 u76 76) u84 84),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R Z5304 u84 84),Z1923,Z1923⟩,⟨(R u113 Z2745 113),(R (R Z6100 u70 70) u122 122),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,Z7297,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3800,(R Z7677 u122 122),(R Z163 u36 36)⟩,⟨(R u88 Z1216 88),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨Z2145,(R Z5493 u106 106),Z2145,Z2145⟩,⟨Z2990,Z6624,Z2990,Z2990⟩⟩,⟨⟨Z406,(R (R Z4735 u76 76) u86 86),(R Z7839 u122 122),Z406⟩,⟨Z1402,Z5118,Z1402,Z1402⟩,⟨(R Z2319 u47 47),Z5678,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3201 u30 30),(R Z6875 u116 116),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z634 15),Z4823,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1750,(R Z5235 u84 84),Z1750,Z1750⟩,⟨(R u113 Z2535 113),Z5804,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3372,Z7056,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z786 79),(R (R Z4926 u76 76) u84 84),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u40 Z1939 40),(R (R Z5342 u36 36) u86 86),(R u40 Z1939 40),(R u40 Z1939 40)⟩,⟨Z2781,(R (R Z6252 u30 30) u94 94),Z2781,Z2781⟩,⟨Z3593,Z7356,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3645,(R (R Z7435 u30 30) u94 94),(R u1 Z18 1)⟩,⟨Z960,(R (R Z4951 u76 76) u86 86),Z960,Z960⟩,⟨(R u40 Z1984 40),(R (R Z5376 u36 36) u86 86),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z2826 63),(R (R Z6408 u30 30) u94 94),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z233 65),Z3848,(R (R (R Z7709 u30 30) u94 94) u116 116),(R u65 Z233 65)⟩,⟨(R Z1282 u81 81),(R (R Z5040 u76 76) u106 106),(R Z1282 u81 81),(R Z1282 u81 81)⟩,⟨(R Z2211 u47 47),(R Z5559 u106 106),(R Z2211 u47 47),(R Z2211 u47 47)⟩,⟨Z3068,(R (R Z6728 u70 70) u116 116),Z3068,Z3068⟩⟩,⟨⟨Z471,Z4760,Z471,Z471⟩,⟨(R (R Z1446 u76 76) u84 84),Z5159,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2354,(R Z5732 u106 106),Z2354,Z2354⟩,⟨(R u127 Z3252 127),(R Z6959 u70 70),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4859 u36 36),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z1814,(R Z5262 u84 84),Z1814,Z1814⟩,⟨(R u113 Z2633 113),(R Z5844 u106 106),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,(R (R Z7119 u30 30) u94 94),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3710,(R (R (R Z7587 u30 30) u94 94) u122 122),(R u65 Z63 65)⟩,⟨Z1025,(R Z4976 u76 76),Z1025,Z1025⟩,⟨(R u48 (R u40 Z2045 40) 48),(R (R Z5400 u86 86) u106 106),(R u48 (R u40 Z2045 40) 48),(R u48 (R u40 Z2045 40) 48)⟩,⟨(R u40 Z2871 40),(R (R Z6496 u30 30) u94 94),(R u40 Z2871 40),(R u40 Z2871 40)⟩⟩,⟨⟨Z272,Z3879,(R (R (R Z7732 u30 30) u94 94) u122 122),Z272⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5064 u84 84),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨Z2242,(R Z5601 u106 106),Z2242,Z2242⟩,⟨(R (R Z3118 u116 116) u122 122),(R (R Z6807 u30 30) u94 94),(R (R Z3118 u116 116) u122 122),(R (R Z3118 u116 116) u122 122)⟩⟩,⟨⟨(R Z510 u106 106),(R Z4783 u84 84),(R Z510 u106 106),(R Z510 u106 106)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5194 u84 84) u86 86),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨Z2394,(R Z5759 u36 36),Z2394,Z2394⟩,⟨(R u63 Z3269 63),(R (R (R Z6987 u30 30) u70 70) u94 94),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4878,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1896,(R Z5284 u84 84),Z1896,Z1896⟩,⟨(R u49 Z2705 49),Z6012,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3514,(R Z7160 u116 116),Z3514,Z3514⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3763,Z7647,(R u65 Z118 65)⟩,⟨Z1148,(R Z4999 u76 76),Z1148,Z1148⟩,⟨(R Z2131 u106 106),(R Z5457 u106 106),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u113 Z2958 113),Z6564,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u79 Z344 79),Z4416,(R Z7766 u116 116),(R u79 Z344 79)⟩,⟨Z1389,(R Z5083 u86 86),Z1389,Z1389⟩,⟨(R (R Z2293 u76 76) u112 112),(R Z5636 u106 106),(R (R Z2293 u76 76) u112 112),(R (R Z2293 u76 76) u112 112)⟩,⟨(R u127 Z3163 127),(R (R Z6837 u30 30) u94 94),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z579,Z4804,Z579,Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5219 u84 84),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2514 49),(R Z5787 u36 36),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3321,(R Z7014 u70 70),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z757 79),(R Z4910 u76 76),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u40 Z1927 40),(R Z5312 u84 84),(R u40 Z1927 40),(R u40 Z1927 40)⟩,⟨Z2762,(R (R Z6128 u30 30) u94 94),Z2762,Z2762⟩,⟨Z3559,Z7330,Z3559,Z3559⟩⟩⟩,⟨⟨⟨Z180,Z3814,(R Z7685 u116 116),Z180⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R (R Z5020 u36 36) u76 76),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨Z2149,Z5520,Z2149,Z2149⟩,⟨(R u63 Z3023 63),Z6668,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4739 u76 76),Z7844,(R u1 Z423 1)⟩,⟨Z1406,Z5136,Z1406,Z1406⟩,⟨Z2329,Z5705,Z2329,Z2329⟩,⟨(R Z3224 u122 122),(R Z6880 u122 122),(R Z3224 u122 122),(R Z3224 u122 122)⟩⟩,⟨⟨(R u79 Z647 79),Z4829,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1761,(R Z5239 u84 84),Z1761,Z1761⟩,⟨(R u49 Z2542 49),Z5815,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3392,Z7062,Z3392,Z3392⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z4930 u76 76) u84 84) u106 106),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1943,(R Z5350 u86 86),Z1943,Z1943⟩,⟨Z2791,Z6272,Z2791,Z2791⟩,⟨Z3613,(R Z7361 u122 122),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,(R (R (R Z7441 u30 30) u94 94) u116 116),(R u65 Z23 65)⟩,⟨(R (R Z966 u81 81) u84 84),(R (R Z4956 u36 36) u76 76),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨Z2016,(R Z5382 u86 86),Z2016,Z2016⟩,⟨(R u127 Z2840 127),Z6436,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z244 u70 70),Z3861,(R (R (R Z7720 u30 30) u94 94) u116 116),(R Z244 u70 70)⟩,⟨(R Z1287 u81 81),(R Z5046 u76 76),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2218,(R Z5570 u106 106),Z2218,Z2218⟩,⟨Z3082,Z6738,Z3082,Z3082⟩⟩,⟨⟨Z480,(R Z4770 u84 84),Z480,Z480⟩,⟨Z1490,Z5164,Z1490,Z1490⟩,⟨(R u48 Z2359 48),(R Z5737 u106 106),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨(R u127 Z3256 127),(R Z6972 u70 70),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z710,(R Z4865 u36 36),Z710,Z710⟩,⟨Z1848,(R Z5267 u84 84),Z1848,Z1848⟩,⟨(R Z2645 u116 116),(R Z5851 u106 106),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3460,(R (R Z7124 u30 30) u94 94),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R Z7630 u116 116),(R u65 Z70 65)⟩,⟨Z1048,(R Z4980 u76 76),Z1048,Z1048⟩,⟨Z2084,(R Z5406 u86 86),Z2084,Z2084⟩,⟨(R u88 Z2900 88),(R (R Z6513 u30 30) u94 94),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u15 Z309 15),Z3883,(R Z7747 u122 122),(R u15 Z309 15)⟩,⟨Z1363,(R Z5071 u84 84),Z1363,Z1363⟩,⟨(R u48 Z2248 48),(R Z5608 u36 36),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3122 u116 116),(R (R Z6818 u30 30) u94 94),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4788 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R (R Z5198 u36 36) u84 84) u86 86),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2398 u112 112),(R Z5763 u36 36),(R Z2398 u112 112),(R Z2398 u112 112)⟩,⟨(R u63 Z3273 63),(R (R (R (R Z6991 u30 30) u70 70) u94 94) u122 122),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4883 u106 106),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1905,(R Z5290 u84 84),Z1905,Z1905⟩,⟨(R u113 Z2727 113),(R Z6032 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3528,Z7165,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3769,(R Z7651 u122 122),(R u65 Z129 65)⟩,⟨(R Z1154 u24 24),(R Z5004 u76 76),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2137,(R Z5474 u106 106),Z2137,Z2137⟩,⟨Z2976,Z6580,Z2976,Z2976⟩⟩,⟨⟨Z354,(R Z4623 u106 106),Z7810,Z354⟩,⟨Z1394,Z5093,Z1394,Z1394⟩,⟨Z2301,Z5651,Z2301,Z2301⟩,⟨Z3175,Z6844,Z3175,Z3175⟩⟩,⟨⟨Z587,Z4814,Z587,Z587⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5224 u84 84),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2524 49),Z5793,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,(R Z7027 u70 70),Z3326,Z3326⟩⟩,⟨⟨(R u15 Z761 15),(R Z4918 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1931,(R (R Z5320 u86 86) u106 106),Z1931,Z1931⟩,⟨Z2768,Z6148,Z2768,Z2768⟩,⟨Z3566,Z7341,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3823,(R (R Z7689 u30 30) u94 94),(R (R Z191 u76 76) u84 84)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),(R Z5024 u76 76),(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨Z2153,Z5534,Z2153,Z2153⟩,⟨(R u63 Z3035 63),(R Z6685 u122 122),(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4743 u76 76),(R Z7848 u122 122),(R u65 Z437 65)⟩,⟨Z1410,(R Z5141 u106 106),Z1410,Z1410⟩,⟨Z2340,(R (R Z5710 u36 36) u106 106),Z2340,Z2340⟩,⟨(R (R Z3228 u94 94) u122 122),(R Z6891 u70 70),(R (R Z3228 u94 94) u122 122),(R (R Z3228 u94 94) u122 122)⟩⟩,⟨⟨(R u79 Z658 79),(R Z4839 u36 36),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1783,(R Z5246 u84 84),Z1783,Z1783⟩,⟨(R u49 Z2547 49),(R Z5820 u106 106),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3412,(R Z7067 u122 122),Z3412,Z3412⟩⟩,⟨⟨(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R Z4935 u76 76) u84 84),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86),(R (R (R u82 (R Z911 u81 81) 82) u84 84) u86 86)⟩,⟨Z1958,(R (R Z5363 u36 36) u86 86),Z1958,Z1958⟩,⟨(R Z2801 u86 86),(R Z6292 u122 122),(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3617,(R Z7391 u122 122),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3690,(R Z7480 u116 116),(R (R u65 Z34 65) u81 81)⟩,⟨Z979,(R Z4963 u76 76),Z979,Z979⟩,⟨(R Z2028 u104 104),(R Z5388 u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),Z6464,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z261,Z3866,(R (R (R Z7724 u30 30) u94 94) u116 116),Z261⟩,⟨Z1298,(R Z5055 u76 76),Z1298,Z1298⟩,⟨Z2225,Z5579,Z2225,Z2225⟩,⟨Z3091,Z6767,Z3091,Z3091⟩⟩,⟨⟨Z484,(R (R Z4774 u36 36) u84 84),Z484,Z484⟩,⟨(R Z1494 u94 94),(R Z5173 u106 106),(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R u48 Z2363 48),Z5745,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨(R u127 Z3260 127),(R Z6978 u70 70),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R (R Z721 u70 70) u94 94),(R Z4869 u106 106),(R (R Z721 u70 70) u94 94),(R (R Z721 u70 70) u94 94)⟩,⟨(R Z1866 u104 104),(R (R Z5272 u36 36) u84 84),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2665,Z5922,Z2665,Z2665⟩,⟨Z3467,Z7131,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R (R Z7637 u30 30) u94 94),(R u1 Z91 1)⟩,⟨(R (R Z1072 u81 81) u86 86),(R (R Z4984 u76 76) u106 106),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨Z2102,(R Z5416 u86 86),Z2102,Z2102⟩,⟨(R u49 Z2920 49),(R (R Z6525 u30 30) u94 94),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z320 15),Z3995,(R Z7758 u122 122),(R u15 Z320 15)⟩,⟨Z1370,(R Z5075 u86 86),Z1370,Z1370⟩,⟨(R u48 Z2255 48),Z5617,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u63 Z3128 63),Z6827,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4792 u86 86) u106 106),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1630 u24 24) u30 30),(R (R Z5202 u84 84) u86 86),(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5768 u36 36) u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3294 127),(R Z6997 u70 70),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z747 79),(R Z4888 u106 106),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1918,(R (R Z5295 u84 84) u106 106),Z1918,Z1918⟩,⟨(R u113 Z2738 113),(R Z6068 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3536,(R (R Z7171 u116 116) u122 122),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z146,Z3793,(R Z7664 u116 116),Z146⟩,⟨(R u88 Z1161 88),(R Z5010 u76 76),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2141,(R Z5488 u106 106),Z2141,Z2141⟩,⟨Z2984,(R Z6600 u122 122),Z2984,Z2984⟩⟩,⟨⟨(R Z374 u24 24),(R Z4661 u106 106),Z7833,(R Z374 u24 24)⟩,⟨Z1398,(R Z5105 u36 36),Z1398,Z1398⟩,⟨Z2314,(R Z5663 u36 36),Z2314,Z2314⟩,⟨Z3194,Z6869,Z3194,Z3194⟩⟩,⟨⟨Z591,Z4818,Z591,Z591⟩,⟨(R Z1734 u36 36),(R (R Z5228 u84 84) u106 106),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u113 Z2528 113),(R Z5797 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3352,(R (R Z7033 u70 70) u122 122),Z3352,Z3352⟩⟩,⟨⟨(R u48 (R u15 Z765 15) 48),(R (R Z4922 u76 76) u84 84),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R u40 Z1935 40),(R (R Z5333 u86 86) u106 106),(R u40 Z1935 40),(R u40 Z1935 40)⟩,⟨Z2776,(R Z6168 u122 122),Z2776,Z2776⟩,⟨Z3578,(R (R Z7349 u30 30) u94 94),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3829,(R (R (R Z7694 u30 30) u94 94) u116 116),(R u1 Z195 1)⟩,⟨Z1259,(R (R Z5029 u76 76) u106 106),Z1259,Z1259⟩,⟨Z2157,(R Z5542 u36 36),Z2157,Z2157⟩,⟨(R u127 Z3049 127),(R Z6712 u122 122),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4748 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1414,(R Z5149 u36 36),Z1414,Z1414⟩,⟨Z2344,Z5717,Z2344,Z2344⟩,⟨(R u63 Z3237 63),(R Z6920 u70 70),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z671,Z4846,Z671,Z671⟩,⟨Z1796,(R Z5250 u84 84),Z1796,Z1796⟩,⟨(R u113 (R u82 Z2577 82) 113),Z5829,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3420,Z7108,Z3420,Z3420⟩⟩,⟨⟨(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R Z4941 u76 76) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86),(R (R u82 (R Z915 u81 81) 82) u86 86)⟩,⟨(R (R Z1973 u70 70) u104 104),(R Z5367 u86 86),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R Z2805 u86 86),(R (R Z6308 u30 30) u94 94),(R Z2805 u86 86),(R Z2805 u86 86)⟩,⟨Z3632,Z7417,Z3632,Z3632⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36701 ok36701)
