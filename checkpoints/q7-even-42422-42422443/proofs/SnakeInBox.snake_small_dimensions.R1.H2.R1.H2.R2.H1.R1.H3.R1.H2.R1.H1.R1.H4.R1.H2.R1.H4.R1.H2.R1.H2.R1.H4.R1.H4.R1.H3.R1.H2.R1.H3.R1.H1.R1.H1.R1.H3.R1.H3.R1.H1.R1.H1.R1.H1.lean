import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s36846 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309861) (lf 7231790284410349322248) (lf 90117)) (node (lf 1400995) (lf 117658683621440) (lf 972888581192892452) (lf 1400995)) (node (lf 109964384813188) (lf 918844285615931420) (lf 109964384813188) (lf 109964384813188)) (node (lf 16040911015) (lf 131955086524528) (lf 16040911015) (lf 16040911015))) (node (node (lf 79790579942186610048679940) (lf 3277139) (lf 9002893888271801679880) (lf 79790579942186610048679940)) (node (lf 16040452263) (lf 7895909104260166680592) (lf 9002839868166017318962) (lf 16040452263)) (node (lf 1062970472097464516) (lf 138552156323880) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16175194349) (lf 108858027065356) (lf 16175194349) (lf 16175194349))) (node (node (lf 12013707411) (lf 878287698908119056) (lf 6789140490831622602772) (lf 12013707411)) (node (lf 103916265447589) (lf 1134992876326060056) (lf 972892980850081852) (lf 103916265447589)) (node (lf 12617996332616565440534) (lf 1671288) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16846315739) (lf 891817740720455718) (lf 16846315739) (lf 16846315739))) (node (node (lf 51131384569877) (lf 13087211560) (lf 972886381095862292) (lf 51131384569877)) (node (lf 67623924949035) (lf 113257751363608) (lf 67623924949035) (lf 67623924949035)) (node (lf 139103322218653) (lf 8265123232001670463546) (lf 139103322218653) (lf 139103322218653)) (node (lf 1958079) (lf 108858027147334) (lf 1958079) (lf 1958079)))) (node (node (node (lf 1204363) (lf 3506479) (lf 738665111048454152) (lf 1204363)) (node (lf 30239321546759) (lf 123158994116704) (lf 7231889380094826070054) (lf 30239321546759)) (node (lf 118211393151111) (lf 8855364982673246896156) (lf 118211393151111) (lf 118211393151111)) (node (lf 7181262891) (lf 1008923972329013334) (lf 7181262891) (lf 7181262891))) (node (node (lf 2885787659) (lf 3375457) (lf 9003001974662858768392) (lf 2885787659)) (node (lf 32439284424723) (lf 117657408552976) (lf 990910677223440434) (lf 32439284424723)) (node (lf 131405532717199) (lf 12080119860) (lf 131405532717199) (lf 131405532717199)) (node (lf 16577880275) (lf 860278798225293332) (lf 16577880275) (lf 16577880275))) (node (node (lf 99516339626117) (lf 89619862323216) (lf 7748380189865518874644) (lf 99516339626117)) (node (lf 1499191) (lf 524312) (lf 118760409792580) (lf 1499191)) (node (lf 123159866687688) (lf 15033368672) (lf 123159866687688) (lf 123159866687688)) (node (lf 68726792364093) (lf 118760074985514) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 990895282853224596) (lf 1671331) (lf 1062968269248233492) (lf 990895282853224596)) (node (lf 1548349) (lf 85766202261532) (lf 1548349) (lf 1548349)) (node (lf 1843297) (lf 981897974504865856) (lf 1843297) (lf 1843297)) (node (lf 141304157569248) (lf 1004423676739420234) (lf 141304157569248) (lf 141304157569248)))) (node (node (node (lf 4630814725) (lf 3408193) (lf 9002776794681489833992) (lf 4630814725)) (node (lf 31338833174565) (lf 1080981571400237142) (lf 882796791798988838) (lf 31338833174565)) (node (lf 13490512009) (lf 12482723880) (lf 13490512009) (lf 13490512009)) (node (lf 1639371844329750628) (lf 134153237332063) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 1171471) (lf 3342701) (lf 882795691481792524) (lf 1171471)) (node (lf 8929061901273685835922) (lf 918844284810625040) (lf 8707746009480191049784) (lf 8929061901273685835922)) (node (lf 62128917192721) (lf 123157516910646) (lf 62128917192721) (lf 62128917192721)) (node (lf 138554908754100) (lf 1004418175557320724) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 14429905047) (lf 117660831105048) (lf 801722102901522452) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 927841584031383576) (lf 1098987168514834502) (lf 7010591510958326464662)) (node (lf 138003542139083) (lf 8265042160611307880494) (lf 138003542139083) (lf 138003542139083)) (node (lf 141304224522429) (lf 101161445752888) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 1269911) (lf 878301994572759086) (lf 765702101975515172) (lf 1269911)) (node (lf 103916332548252) (lf 117658213859356) (lf 103916332548252) (lf 103916332548252)) (node (lf 876645) (lf 1008918480139583560) (lf 876645) (lf 876645)) (node (lf 3244301) (lf 122610043732050) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208302727) (lf 3293511) (lf 7231970428395444469768) (lf 11208302727)) (node (lf 129205167022219) (lf 79167521751056) (lf 6936804527508742930474) (lf 129205167022219)) (node (lf 129207314784459) (lf 1135009369000722472) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449927727) (lf 122610043125768) (lf 7449927727) (lf 7449927727))) (node (node (lf 18143082815497) (lf 3187075) (lf 103359462211596) (lf 18143082815497)) (node (lf 64325255864357) (lf 8265123208911926280208) (lf 1062968271664152632) (lf 64325255864357)) (node (lf 1089988771729391762) (lf 14630469696) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 66528440393785) (lf 1004406082002976804) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 10537361555) (lf 927831143905607708) (lf 7453331363877431509012) (lf 10537361555)) (node (lf 66524279119897) (lf 112163608395800) (lf 1062964968028782672) (lf 66524279119897)) (node (lf 8389369947) (lf 100063611715638) (lf 8389369947) (lf 8389369947)) (node (lf 974943) (lf 1004413780731969604) (lf 974943) (lf 974943))) (node (node (lf 4362346521) (lf 981891933365026870) (lf 9002839860469435924516) (lf 4362346521)) (node (lf 11806492703664705601568) (lf 9297969746852769595420) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 7852630117) (lf 1135017065582624840) (lf 7852630117) (lf 7852630117)) (node (lf 3490073) (lf 1099000919389798492) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548871) (lf 3309863) (lf 7748299118475156291592) (lf 548871)) (node (lf 10773348921001831055364) (lf 112163609141320) (lf 1062939679261327396) (lf 10773348921001831055364)) (node (lf 56630687948871) (lf 900805695434719260) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175128777) (lf 963883578008715342) (lf 16175128777) (lf 16175128777))) (node (node (lf 79791760605869320014209028) (lf 3408215) (lf 909801896888844296) (lf 79791760605869320014209028)) (node (lf 8781505959233624260750) (lf 9297861653864642740240) (lf 7453367409167124955186) (lf 8781505959233624260750)) (node (lf 1062970472097464516) (lf 1008926169741606952) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 17248952557) (lf 115455096930316) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013756563) (lf 878297594512916496) (lf 7453223277486374420500) (lf 12013756563)) (node (lf 134702591025317) (lf 4295295000) (lf 1098997068951617596) (lf 134702591025317)) (node (lf 135804250415315) (lf 13825409102) (lf 135804250415315) (lf 135804250415315)) (node (lf 16846119099) (lf 118760074952742) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914386186389) (lf 13087653934) (lf 7748542319452104507412) (lf 103914386186389)) (node (lf 138001394393267) (lf 117655797940248) (lf 138001394393267) (lf 138001394393267)) (node (lf 1135030266232520860) (lf 1135009369001230394) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658067569) (lf 118760544133190) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1597587) (lf 3309875) (lf 9002749773083725561864) (lf 1597587)) (node (lf 56628540137479) (lf 13691805816) (lf 9002812839971183280166) (lf 56628540137479)) (node (lf 8486466154191170060422) (lf 963856090218020892) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15906726059) (lf 9298167939321234718810) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3490145) (lf 801722100888010764) (lf 11476787339)) (node (lf 92487031301390908245950482) (lf 138548129792016) (lf 9003074055346641010738) (lf 92487031301390908245950482)) (node (lf 1071978770998050958) (lf 117659824472116) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16309182643) (lf 860290892853379092) (lf 16309182643) (lf 16309182643))) (node (node (lf 98966046916740) (lf 13086556184) (lf 6789167512429386874900) (lf 98966046916740)) (node (lf 65424633258023) (lf 14362001432) (lf 972892981386952772) (lf 65424633258023)) (node (lf 123159866687688) (lf 16912449656) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672121417788) (lf 1004406082942500914) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 221207) (lf 13826023502) (lf 6272640672762163413028) (lf 221207)) (node (lf 35738221977629) (lf 963856087935942684) (lf 35738221977629) (lf 35738221977629)) (node (lf 12987084341976450695200) (lf 981902372551442496) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3227907) (lf 115455096930384) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074183301) (lf 3522881) (lf 972875385174114312) (lf 11074183301)) (node (lf 1333096278779019272) (lf 1080983770423492698) (lf 891803991053746214) (lf 1333096278779019272)) (node (lf 14564270217) (lf 13825065000) (lf 14564270217) (lf 14564270217)) (node (lf 139104396091627) (lf 860278797419986952) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 5301985295) (lf 3457393) (lf 1098968476816801804) (lf 5301985295)) (node (lf 31339638579221) (lf 9298059812248247402512) (lf 972886383511781432) (lf 31339638579221)) (node (lf 12396716473473078771728) (lf 109963645616186) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 2023543) (lf 990873288258060308) (lf 2023543) (lf 2023543))) (node (node (lf 84626873552489231146975240) (lf 13087211544) (lf 6936804515414115024916) (lf 84626873552489231146975240)) (node (lf 9076653868811560468630) (lf 102258876825624) (lf 1098997069622706246) (lf 9076653868811560468630)) (node (lf 120410684874907) (lf 9297978767246163886132) (lf 120410684874907) (lf 120410684874907)) (node (lf 139104127525053) (lf 882810542942093372) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1237135) (lf 1135014320159031342) (lf 7231925407792333471780) (lf 1237135)) (node (lf 138551150149788) (lf 10469965852) (lf 138551150149788) (lf 138551150149788)) (node (lf 942187) (lf 8043708267617806041160) (lf 942187) (lf 942187)) (node (lf 3375377) (lf 1098993765584724050) (lf 3375377) (lf 3375377)))) (node (node (node (lf 11208417415) (lf 3244363) (lf 7748479262460251439112) (lf 11208417415)) (node (lf 1053944578863022218) (lf 112159849906192) (lf 972878685990748202) (lf 1053944578863022218)) (node (lf 120410416439435) (lf 117653516058664) (lf 120410416439435) (lf 120410416439435)) (node (lf 16175194319) (lf 1099000913752653832) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389081661512728584) (lf 3416479) (lf 118760409694220) (lf 10035389081661512728584)) (node (lf 64325524299797) (lf 1080943083460100112) (lf 7305793462074738245692) (lf 64325524299797)) (node (lf 7852499027) (lf 16912449600) (lf 7852499027) (lf 7852499027)) (node (lf 1693419988264583224) (lf 90166329475108) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 12550627475) (lf 1008895937198424092) (lf 8117414150532183326740) (lf 12550627475)) (node (lf 66524279021593) (lf 109959216431128) (lf 1062970465587003472) (lf 66524279021593)) (node (lf 6510321693) (lf 8043708257722201391158) (lf 6510321693) (lf 6510321693)) (node (lf 2105591) (lf 945863680263340100) (lf 2105591) (lf 2105591))) (node (node (lf 6510092321) (lf 1135014320695902262) (lf 7305793448880598712356) (lf 6510092321)) (node (lf 581699) (lf 7600878299267658596380) (lf 581699) (lf 581699)) (node (lf 7852564517) (lf 1135020369486250062) (lf 7852564517) (lf 7852564517)) (node (lf 3473693) (lf 738665108095467528) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1138821) (lf 3162411) (lf 9002677715489687502856) (lf 1138821)) (node (lf 12080947362) (lf 1008916278633300040) (lf 9002956954059747770404) (lf 12080947362)) (node (lf 98531217821732469624815622) (lf 981896879422521372) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1884360) (lf 9298140911126400680014) (lf 1884360) (lf 1884360))) (node (node (lf 900799099506311300) (lf 3359067) (lf 118756383260680) (lf 900799099506311300)) (node (lf 16107552912) (lf 79172890591248) (lf 9002893911361545863218) (lf 16107552912)) (node (lf 61028331806795) (lf 100067235512366) (lf 61028331806795) (lf 61028331806795)) (node (lf 7852679219) (lf 14967046156) (lf 7852679219) (lf 7852679219))) (node (node (lf 1220629) (lf 89619861864464) (lf 8117306064141126238228) (lf 1220629)) (node (lf 134702859460757) (lf 117653515862040) (lf 8117459212916736180292) (lf 134702859460757)) (node (lf 135804116164807) (lf 131955757547606) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084797) (lf 1062954526560845862) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121506840682645) (lf 12215148598) (lf 118757188567060) (lf 121506840682645)) (node (lf 138001260109995) (lf 1135026961187029016) (lf 138001260109995) (lf 138001260109995)) (node (lf 794719) (lf 109959216431168) (lf 794719) (lf 794719)) (node (lf 8658034785) (lf 1098987168514752575) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1409359877) (lf 3506487) (lf 747672310303211528) (lf 1409359877)) (node (lf 88859811120682653817520134) (lf 981897981551394894) (lf 7748461264554416341030) (lf 88859811120682653817520134)) (node (lf 40136939708425) (lf 8855446047466539712540) (lf 40136939708425) (lf 40136939708425)) (node (lf 16846250155) (lf 105013293342740) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3228003) (lf 909808493555515404) (lf 13624500363)) (node (lf 100617462112403) (lf 837748699823554576) (lf 972880885953560632) (lf 100617462112403)) (node (lf 62127843434569) (lf 12080578612) (lf 62127843434569) (lf 62127843434569)) (node (lf 8389599349) (lf 882786897200971796) (lf 8389599349) (lf 8389599349))) (node (node (lf 3691192343) (lf 107214597963800) (lf 7453250299084138692628) (lf 3691192343)) (node (lf 101717107957911) (lf 983064) (lf 1062968272469459012) (lf 101717107957911)) (node (lf 67626206978131) (lf 9297969756748374245422) (lf 67626206978131) (lf 67626206978131)) (node (lf 139105067180253) (lf 97862910869554) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 778263) (lf 15033720928) (lf 7453232293481722200100) (lf 778263)) (node (lf 11658630518499585720348) (lf 95667980976156) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 123709890961569) (lf 1080987063388209216) (lf 123709890961569) (lf 123709890961569)) (node (lf 3326211) (lf 14967046224) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3227973) (lf 7305739390291907379208) (lf 1105927)) (node (lf 58827831894059) (lf 123156242038880) (lf 1062940778772955174) (lf 58827831894059)) (node (lf 12175328519692063694914) (lf 16107044904) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 138554573168874) (lf 891817738707189768) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 13892722831) (lf 3277173) (lf 882803388063301644) (lf 13892722831)) (node (lf 64325524299827) (lf 1008918476381487120) (lf 9002920936257845018680) (lf 64325524299827)) (node (lf 63228026216531) (lf 123157785346106) (lf 63228026216531) (lf 63228026216531)) (node (lf 8121147447) (lf 1098983322371915796) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330428900450345598984) (lf 10469531676) (lf 828743700665794580) (lf 10330428900450345598984)) (node (lf 35737953558569) (lf 13690732568) (lf 1098989367538090058) (lf 35737953558569)) (node (lf 8191345281055680184474) (lf 1135019268364009524) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 9445872513899808129212) (lf 1004418178241675324) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 1826959) (lf 1008905283517022260) (lf 6936804524210208047140) (lf 1826959)) (node (lf 516151) (lf 783712101364776988) (lf 516151) (lf 516151)) (node (lf 1892547) (lf 8043744296414825070664) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 122610312216668) (lf 3522833) (lf 3522833)))) (node (node (node (lf 1122313) (lf 3457359) (lf 9002857859474782650376) (lf 1122313)) (node (lf 61026049810471) (lf 79172890460176) (lf 118758664962090) (lf 61026049810471)) (node (lf 8043708269824413548682) (lf 112163608395816) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16040911055) (lf 105014769303564) (lf 16040911055) (lf 16040911055))) (node (node (lf 1204243) (lf 3359103) (lf 120952453726220) (lf 1204243)) (node (lf 101716973740181) (lf 837755296490422296) (lf 9002893916859104002108) (lf 101716973740181)) (node (lf 7852417045) (lf 123158724870216) (lf 7852417045) (lf 7852417045)) (node (lf 8389615707) (lf 1004423674189283364) (lf 8389615707) (lf 8389615707))) (node (node (lf 14698373275) (lf 1335336) (lf 7453367392674450538516) (lf 14698373275)) (node (lf 12416630964) (lf 123158993305624) (lf 1098997070428012626) (lf 12416630964)) (node (lf 123709890977997) (lf 1008906380142968886) (lf 123709890977997) (lf 123709890977997)) (node (lf 2056439) (lf 990899676537126980) (lf 2056439) (lf 2056439))) (node (node (lf 123156108116112) (lf 963877535123947578) (lf 972885282657959972) (lf 123156108116112)) (node (lf 1630403) (lf 837755300651417628) (lf 1630403) (lf 1630403)) (node (lf 7986798663) (lf 1135024767532761174) (lf 7986798663) (lf 7986798663)) (node (lf 3408159) (lf 74772159496200) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 6936714436824497684488) (lf 1138823)) (node (lf 1368103) (lf 117661435977814) (lf 9003001990056021557284) (lf 1368103)) (node (lf 113812943986823) (lf 1135019266753396764) (lf 113812943986823) (lf 113812943986823)) (node (lf 7315742763) (lf 8265123247394833252438) (lf 7315742763) (lf 7315742763))) (node (node (lf 109960827576452) (lf 3178845) (lf 8117513223126915891208) (lf 109960827576452)) (node (lf 1466419) (lf 9664200720) (lf 945853783786258482) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 123156980039726) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16577896691) (lf 129755190755340) (lf 16577896691) (lf 16577896691))) (node (node (lf 3556974613) (lf 963859940119330832) (lf 6789149498030877360148) (lf 3556974613)) (node (lf 9002857885867424759956) (lf 11677319192) (lf 972888583340376132) (lf 9002857885867424759956)) (node (lf 9076798002144061571222) (lf 131956025983066) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 70926889492541) (lf 882810541734133802) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 990879889489084564) (lf 1335360) (lf 972892978165727252) (lf 990879889489084564)) (node (lf 9224227824150620029098) (lf 138546787581976) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843423) (lf 131955086458944) (lf 1843423) (lf 1843423)) (node (lf 8657838145) (lf 1004418179181199434) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 6936741458422261956616) (lf 2483134469)) (node (lf 1035927981531652258) (lf 1135020368882270286) (lf 9002839861568947552294) (lf 1035927981531652258)) (node (lf 13490512069) (lf 1134992876326813724) (lf 13490512069) (lf 13490512069)) (node (lf 68727060930667) (lf 115461539487826) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 1206973497100812292) (lf 3195245) (lf 1062930883167813644) (lf 1206973497100812292)) (node (lf 6863008549520194945170) (lf 112159850233872) (lf 882806687403638840) (lf 6863008549520194945170)) (node (lf 62127843434513) (lf 109963377180726) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566517) (lf 1004413777510744084) (lf 8389566517) (lf 8389566517))) (node (node (lf 12282159251) (lf 13691805720) (lf 6789203541226405904404) (lf 12282159251)) (node (lf 135802102669463) (lf 981883680853491736) (lf 7748542346939895201862) (lf 135802102669463)) (node (lf 104576584825608357357895706) (lf 8264961095818015064110) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 141304224719069) (lf 1004423675128807474) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 1319063) (lf 1335416) (lf 9002758795676143108132) (lf 1319063)) (node (lf 103916399665309) (lf 10469507100) (lf 103916399665309) (lf 103916399665309)) (node (lf 9445746397716005191840) (lf 138546787582016) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 3293449) (lf 134148203995216) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2617434119) (lf 3162439) (lf 972878683709046792) (lf 2617434119)) (node (lf 10994736881380117200906) (lf 131954482544752) (lf 1098997067475222566) (lf 10994736881380117200906)) (node (lf 99740291233317385788735498) (lf 100059853537320) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1957999) (lf 945830694914506760) (lf 1957999) (lf 1957999))) (node (node (lf 13892706439) (lf 3424633) (lf 101160438923276) (lf 13892706439)) (node (lf 33538930286629) (lf 8043708236831480463376) (lf 1098979471933440056) (lf 33538930286629)) (node (lf 133605092909203) (lf 13422362688) (lf 133605092909203) (lf 133605092909203)) (node (lf 16577781975) (lf 1004400584444756004) (lf 16577781975) (lf 16577781975))) (node (node (lf 6107144219) (lf 878304192388087836) (lf 8707691946493453205524) (lf 6107144219)) (node (lf 66524279136297) (lf 123151745286168) (lf 1098997069891141706) (lf 66524279136297)) (node (lf 1810525) (lf 112162400370742) (lf 1810525) (lf 1810525)) (node (lf 1056863) (lf 1099000917242314812) (lf 1056863) (lf 1056863))) (node (node (lf 2214830097) (lf 107214598045750) (lf 7748461263454904713252) (lf 2214830097)) (node (lf 1564847) (lf 810733699129049116) (lf 1564847) (lf 1564847)) (node (lf 1925283) (lf 9298140907827865796680) (lf 1925283) (lf 1925283)) (node (lf 3375385) (lf 134154915053663) (lf 3375385) (lf 3375385)))) (node (node (node (lf 22541666230281) (lf 3244369) (lf 7748515291257270468616) (lf 22541666230281)) (node (lf 11745452199) (lf 702640711002193936) (lf 7231952437086679138354) (lf 11745452199)) (node (lf 121509793849541) (lf 117661435084840) (lf 121509793849541) (lf 121509793849541)) (node (lf 1657395039200723052) (lf 107764957872140) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 3422773267) (lf 3506559) (lf 120960775323660) (lf 3422773267)) (node (lf 134702859460787) (lf 927827290380009496) (lf 118759872921660) (lf 134702859460787)) (node (lf 7852302357) (lf 13826097230) (lf 7852302357) (lf 7852302357)) (node (lf 16980599027) (lf 860285396503117862) (lf 16980599027) (lf 16980599027))) (node (node (lf 33537319477269) (lf 13086752808) (lf 8707745989688981749780) (lf 33537319477269)) (node (lf 33539064487979) (lf 963883575726948376) (lf 1099008065946943596) (lf 33539064487979)) (node (lf 121510733389981) (lf 918844287629197370) (lf 121510733389981) (lf 121510733389981)) (node (lf 2023663) (lf 1098986074036666436) (lf 2023663) (lf 2023663))) (node (node (lf 352291) (lf 1080971125435793466) (lf 891802891542118436) (lf 352291)) (node (lf 11953940559313576148996) (lf 981870486714056732) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 2023655) (lf 1135026966556016730) (lf 2023655) (lf 2023655)) (node (lf 3178789) (lf 6051198663690790535176) (lf 3178789) (lf 3178789)))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 7305577260705321746440) (lf 155653)) (node (lf 1466531) (lf 117660831105088) (lf 9002920925262728740900) (lf 1466531)) (node (lf 112163408068740) (lf 7600959364060951412764) (lf 112163408068740) (lf 112163408068740)) (node (lf 16577781959) (lf 138552156323960) (lf 16577781959) (lf 16577781959))) (node (node (lf 79791760533807327459983364) (lf 3342675) (lf 891787498379329544) (lf 79791760533807327459983364)) (node (lf 96218744414351) (lf 8043483056850111528976) (lf 7231970451485188653106) (lf 96218744414351)) (node (lf 120960038027460) (lf 1008919572671741992) (lf 120960038027460) (lf 120960038027460)) (node (lf 1974511) (lf 111063492804620) (lf 1974511) (lf 1974511))) (node (node (lf 14161191059) (lf 10939924496) (lf 6936714443421567451156) (lf 14161191059)) (node (lf 103916265447573) (lf 327704) (lf 9002956967253887303740) (lf 103916265447573)) (node (lf 12618104422856248672278) (lf 16913105020) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16846315707) (lf 909832139229970470) (lf 16846315707) (lf 16846315707))) (node (node (lf 51131384569869) (lf 138551552344104) (lf 8707754996888236507156) (lf 51131384569869)) (node (lf 94905178124558541550665754) (lf 1135020364117164056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 139103053652125) (lf 8855446063959214129210) (lf 139103053652125) (lf 139103053652125)) (node (lf 9445859000902036996286) (lf 945864779774967878) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 1335435) (lf 3522863) (lf 7748371176069194350600) (lf 1335435)) (node (lf 30239724199943) (lf 131955086876784) (lf 765703201487142950) (lf 30239724199943)) (node (lf 8486466157489772093634) (lf 927827293198991388) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16040960235) (lf 9298167937122211463254) (lf 16040960235) (lf 16040960235))) (node (node (lf 5033271307) (lf 3408225) (lf 9003074032256896827400) (lf 5033271307)) (node (lf 63225878470707) (lf 123154966773776) (lf 1062968271261499442) (lf 63225878470707)) (node (lf 131405532684431) (lf 109963242962996) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 1004400583371014164) (lf 16577880243) (lf 16577880243))) (node (node (lf 810733704834072708) (lf 1135014318145765392) (lf 972868788909555732) (lf 810733704834072708)) (node (lf 31339772796967) (lf 13422362648) (lf 990899676335702084) (lf 31339772796967)) (node (lf 123159866687688) (lf 138553498501216) (lf 123159866687688) (lf 123159866687688)) (node (lf 114852675792889672658419804) (lf 1004423674591936554) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 270363) (lf 1671235) (lf 1098997066267262996) (lf 270363)) (node (lf 35738222026781) (lf 900805692213231644) (lf 35738222026781) (lf 35738222026781)) (node (lf 53332555735073) (lf 1008919572671742016) (lf 53332555735073) (lf 53332555735073)) (node (lf 3162371) (lf 1098989367538040895) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3440961) (lf 6789203534629336137736) (lf 10000343173)) (node (lf 22542605918217) (lf 1135024766928781398) (lf 7748515307749944885286) (lf 22542605918217)) (node (lf 14564270277) (lf 524328) (lf 14564270277) (lf 14564270277)) (node (lf 1639378441600868458) (lf 105012487356424) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 3154255887) (lf 3285391) (lf 90165322481676) (lf 3154255887)) (node (lf 1482805) (lf 7896107262643771342864) (lf 9002893914660080746552) (lf 1482805)) (node (lf 12396716473473078771784) (lf 131953610063926) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 16443654324) (lf 118760074805268) (lf 16443654324) (lf 16443654324))) (node (node (lf 963870385950048390) (lf 119859854393368) (lf 972875385979420692) (lf 963870385950048390)) (node (lf 9076653869361651925158) (lf 1008906378532012056) (lf 972892981521170502) (lf 9076653869361651925158)) (node (lf 121510733373595) (lf 8265123225404600696878) (lf 121510733373595) (lf 121510733373595)) (node (lf 139104664527069) (lf 118760075100216) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1269903) (lf 112163273687086) (lf 972870989006585892) (lf 1269903)) (node (lf 138551150198964) (lf 119857237147676) (lf 138551150198964) (lf 138551150198964)) (node (lf 942181) (lf 1080976074177642568) (lf 942181) (lf 942181)) (node (lf 3260685) (lf 990907373118521426) (lf 3260685) (lf 3260685)))) (node (node (node (lf 13355786375) (lf 3342663) (lf 7305757404690416893960) (lf 13355786375)) (node (lf 837765199679471754) (lf 9663873040) (lf 7231952432688632627242) (lf 837765199679471754)) (node (lf 120410282221707) (lf 109955995140136) (lf 120410282221707) (lf 120410282221707)) (node (lf 7449731119) (lf 990866691188293640) (lf 7449731119) (lf 7449731119))) (node (node (lf 44531361882121) (lf 3219847) (lf 118759872757772) (lf 44531361882121)) (node (lf 64325255864341) (lf 981863891657768976) (lf 1098997068683182136) (lf 64325255864341)) (node (lf 1089990970752647314) (lf 15033172032) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 70926621122617) (lf 882810541331480612) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10537361547) (lf 927848736091652124) (lf 846758099175309332) (lf 10537361547)) (node (lf 35737953443865) (lf 927851479636181016) (lf 1098993765584617552) (lf 35737953443865)) (node (lf 6241869853) (lf 1135007169977516086) (lf 6241869853) (lf 6241869853)) (node (lf 909407) (lf 107757508788287) (lf 909407) (lf 909407))) (node (node (lf 6509830169) (lf 1008906383028650038) (lf 846766895268331556) (lf 6509830169)) (node (lf 11806492703664705568800) (lf 6863008536317934354460) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 7315693637) (lf 981897982155374670) (lf 7315693637) (lf 7315693637)) (node (lf 3277083) (lf 1099008059235991647) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 155659) (lf 3424553) (lf 972858892499451912) (lf 155659)) (node (lf 88255274414891845003001860) (lf 112163609403464) (lf 1098968476817162276) (lf 88255274414891845003001860)) (node (lf 98531217821735768226848834) (lf 9298059818845317169180) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16108011720) (lf 9298122896727891165262) (lf 16108011720) (lf 16108011720))) (node (node (lf 110510650499207) (lf 3424599) (lf 972888579313844232) (lf 110510650499207)) (node (lf 16174669969) (lf 9664004112) (lf 882803388868755506) (lf 16174669969)) (node (lf 129757137707204) (lf 1135026961187029032) (lf 129757137707204) (lf 129757137707204)) (node (lf 2105585) (lf 122609640030220) (lf 2105585) (lf 2105585))) (node (node (lf 14161240211) (lf 819744752043212816) (lf 738671708118220820) (lf 14161240211)) (node (lf 134702591025301) (lf 109955994943512) (lf 891820483728162884) (lf 134702591025301)) (node (lf 119311441748119) (lf 138552290541646) (lf 119311441748119) (lf 119311441748119)) (node (lf 9298289549712696230074) (lf 122610043371558) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 121506572230805) (lf 12080930868) (lf 972888580119150612) (lf 121506572230805)) (node (lf 103916399583387) (lf 1135024762163740696) (lf 103916399583387) (lf 103916399583387)) (node (lf 1135028616763637916) (lf 112163608395840) (lf 1135028616763637916) (lf 1135028616763637916)) (node (lf 8658067553) (lf 122610043633734) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 6789149491433807593480) (lf 7158066364012550996100)) (node (lf 88858040197222780681601030) (lf 138552156905596) (lf 6936804525309719674918) (lf 88858040197222780681601030)) (node (lf 8486466157489704943750) (lf 9298122869240100470812) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040943819) (lf 1080983765390327898) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3514795) (lf 828743699054886924) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 819734301314039824) (lf 7231970454783723536440) (lf 92487031319405306755432466)) (node (lf 1071978770998018190) (lf 119858847760436) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 846758100181942292) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 810733704834072708) (lf 1335320) (lf 6936741465019331723284) (lf 810733704834072708)) (node (lf 93696104730989123407855638) (lf 14630469656) (lf 8117513256112264724548) (lf 93696104730989123407855638)) (node (lf 15034163400) (lf 918833291707449390) (lf 15034163400) (lf 15034163400)) (node (lf 139105067245805) (lf 882810542271004722) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 516123) (lf 14362632278) (lf 6789149506826970382372) (lf 516123)) (node (lf 68723839311925) (lf 981870486713860124) (lf 68723839311925) (lf 68723839311925)) (node (lf 106390194929471084095471648) (lf 1008923970718318656) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 3285391) (lf 122609640030288) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3547567) (lf 9002812823478508863496) (lf 13221666949)) (node (lf 1333096278779002888) (lf 1135026965952036954) (lf 909818389563260966) (lf 1333096278779002888)) (node (lf 972888033719779464) (lf 14362001448) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 132507057873101) (lf 860288693024784392) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 9731956875) (lf 3482023) (lf 828753594659684364) (lf 9731956875)) (node (lf 64325255864371) (lf 927853683088670736) (lf 9002902921859335503928) (lf 64325255864371)) (node (lf 12396716473473078722576) (lf 13691732026) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 8121147507) (lf 1004423673115541524) (lf 8121147507) (lf 8121147507))) (node (node (lf 10330320810210796666888) (lf 138551552344088) (lf 7231952420594004721684) (lf 10330320810210796666888)) (node (lf 1515577) (lf 112162668757016) (lf 9003002008747719229510) (lf 1515577)) (node (lf 138003407855771) (lf 9297996781644673400884) (lf 138003407855771) (lf 138003407855771)) (node (lf 9445872513900345131228) (lf 882808887433527356) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1564823) (lf 878304193998700596) (lf 801730898994544676) (lf 1564823)) (node (lf 1564735) (lf 138548935098396) (lf 1564735) (lf 1564735)) (node (lf 106994141370981130044981282) (lf 8265069196502723313736) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3440913) (lf 1099000918718709842) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13355901063) (lf 3293515) (lf 972880882732335112) (lf 13355901063)) (node (lf 8633913991695749628042) (lf 927820693310210064) (lf 972880885014036522) (lf 8633913991695749628042)) (node (lf 129206509461643) (lf 119852807749672) (lf 129206509461643) (lf 129206509461643)) (node (lf 16175194287) (lf 105013292728332) (lf 16175194287) (lf 16175194287))) (node (node (lf 9731956873) (lf 3473789) (lf 1098986069003108364) (lf 9731956873)) (node (lf 64324987297813) (lf 1134986279257047056) (lf 882808886426894396) (lf 64324987297813)) (node (lf 6241804309) (lf 13691846728) (lf 6241804309) (lf 6241804309)) (node (lf 1693423836756623416) (lf 1004418176631062564) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 14698111123) (lf 1008913529384468508) (lf 8707709960891962720276) (lf 14698111123)) (node (lf 94300641436780481776877608) (lf 113263388508184) (lf 1098999263142838352) (lf 94300641436780481776877608)) (node (lf 68725987057693) (lf 8265069186607118663734) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105583) (lf 1004418178778546244) (lf 2105583) (lf 2105583))) (node (node (lf 10805813393) (lf 102265520652346) (lf 7453367401470543560740) (lf 10805813393)) (node (lf 614467) (lf 8855256896282189807644) (lf 614467) (lf 614467)) (node (lf 6778560549) (lf 981902380201885782) (lf 6778560549) (lf 6778560549)) (node (lf 3490077) (lf 828737101985054728) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 6272631650169745866760) (lf 1204357)) (node (lf 11074289796) (lf 109962102505544) (lf 990910676283916324) (lf 11074289796)) (node (lf 98531217821735768159698950) (lf 1008918477186793500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1966280) (lf 1008919574282502222) (lf 1966280) (lf 1966280))) (node (node (lf 900799099506311300) (lf 3391835) (lf 990866690986868744) (lf 900799099506311300)) (node (lf 16107552912) (lf 98965710602256) (lf 9002902918560800620594) (lf 16107552912)) (node (lf 61028331806791) (lf 102266258800686) (lf 61028331806791) (lf 61028331806791)) (node (lf 7986896947) (lf 120959097602060) (lf 7986896947) (lf 7986896947))) (node (node (lf 29138736029715) (lf 112161125957648) (lf 8707601874500905631764) (lf 29138736029715)) (node (lf 134702322458773) (lf 119852807553048) (lf 9002902928456405270596) (lf 134702322458773)) (node (lf 118211661586583) (lf 14362280022) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727732019261) (lf 1098983323579875366) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 121508719763613) (lf 12214362166) (lf 990873288056635412) (lf 121508719763613)) (node (lf 138001260109979) (lf 1080987063388209176) (lf 138001260109979) (lf 138001260109979)) (node (lf 778331) (lf 113263388508224) (lf 778331) (lf 778331)) (node (lf 8658034753) (lf 1098987168514957382) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 2483101701) (lf 3277113) (lf 8707610875103090622472) (lf 2483101701)) (node (lf 88859811120685952352403462) (lf 1008919577168183374) (lf 972878685722312742) (lf 88859811120685952352403462)) (node (lf 44535120453641) (lf 1008892086491807772) (lf 44535120453641) (lf 44535120453641)) (node (lf 15772246187) (lf 105014501302310) (lf 15772246187) (lf 15772246187))) (node (node (lf 909820593553129611) (lf 3309923) (lf 81369229328396) (lf 909820593553129611)) (node (lf 133602945179827) (lf 8264979093723850162192) (lf 8117414170323392626744) (lf 133602945179827)) (node (lf 44535523123217) (lf 138550545711156) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727597867061) (lf 1004410478975811604) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5838675991) (lf 107214866432024) (lf 7748398204264028389396) (lf 5838675991)) (node (lf 135802102669491) (lf 16912449560) (lf 1098997069488488516) (lf 135802102669491)) (node (lf 67626072694859) (lf 6863008546213539004462) (lf 67626072694859) (lf 67626072694859)) (node (lf 139105067180221) (lf 118760075051058) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 778255) (lf 15033983072) (lf 747687703466000420) (lf 778255)) (node (lf 11658900736126696767540) (lf 98966515908636) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 141302345474209) (lf 123153356161088) (lf 141302345474209) (lf 141302345474209)) (node (lf 3178761) (lf 120952655151184) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3260741) (lf 7453313342881852227592) (lf 2617319431)) (node (lf 10994520702000933650442) (lf 123158389522528) (lf 1098969576328790054) (lf 10994520702000933650442)) (node (lf 12175256455500754599946) (lf 983080) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 131957302051020) (lf 891787499385962504) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 11745222795) (lf 3252619) (lf 1098976173398310924) (lf 11745222795)) (node (lf 29140480991253) (lf 1080976070419546128) (lf 945857082321141816) (lf 29140480991253)) (node (lf 102158438020456222074355730) (lf 131953878499386) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 7986667575) (lf 1098959680724262932) (lf 7986667575) (lf 7986667575))) (node (node (lf 10330428900450345582600) (lf 13087506460) (lf 7748461254658811691028) (lf 10330428900450345582600)) (node (lf 35737953558553) (lf 113254932676632) (lf 972892981789605962) (lf 35737953558553)) (node (lf 9224371956933029675162) (lf 8265069185507607035956) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 9335178535360133824700) (lf 118760075132988) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 8191210140627507527822) (lf 1135006070465912884) (lf 7231952429390097743908) (lf 8191210140627507527822)) (node (lf 516143) (lf 918829991964557340) (lf 516143) (lf 516143)) (node (lf 1892515) (lf 8265105225299742343240) (lf 1892515) (lf 1892515)) (node (lf 3277077) (lf 129756869156972) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271623) (lf 3490127) (lf 7305793433487435923464) (lf 13745036271623)) (node (lf 11142328850567594852390) (lf 1134986279256260624) (lf 1098971775352045610) (lf 11142328850567594852390)) (node (lf 8634004080183119200394) (lf 981894675969933352) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040714415) (lf 105015306240012) (lf 16040714415) (lf 16040714415))) (node (node (lf 3422724115) (lf 3383707) (lf 134148203872268) (lf 3422724115)) (node (lf 134702591025331) (lf 85766202163224) (lf 891816085681651772) (lf 134702591025331)) (node (lf 7852499013) (lf 131954818023496) (lf 7852499013) (lf 7852499013)) (node (lf 8389615675) (lf 1098968476817285156) (lf 8389615675) (lf 8389615675))) (node (node (lf 8043618171440365453450) (lf 548904) (lf 882786896194338836) (lf 8043618171440365453450)) (node (lf 1515702) (lf 131955086458904) (lf 9003002015344788996178) (lf 1515702)) (node (lf 139103322218715) (lf 112162668806202) (lf 139103322218715) (lf 139103322218715)) (node (lf 2056431) (lf 1004423676336767044) (lf 2056431) (lf 2056431))) (node (node (lf 1335331) (lf 981891933633462330) (lf 8117450188125295378468) (lf 1335331)) (node (lf 1663171) (lf 900805692213428252) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 1008926176989413466) (lf 7986798631) (lf 7986798631)) (node (lf 3440927) (lf 118756382703624) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1204359) (lf 3359023) (lf 7231862342004387381256) (lf 1204359)) (node (lf 30239724216359) (lf 119860458971226) (lf 9003074047650059616292) (lf 30239724216359)) (node (lf 127008023060679) (lf 7896134290838605381660) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960491) (lf 981902374564741206) (lf 7449960491) (lf 7449960491))) (node (node (lf 1138699) (lf 3277149) (lf 9002956938666584981512) (lf 1138699)) (node (lf 32439284441139) (lf 109960827043856) (lf 118759201833010) (lf 32439284441139)) (node (lf 100949364644899552838074382) (lf 11677925422) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16846332147) (lf 134153237331980) (lf 16846332147) (lf 16846332147))) (node (node (lf 3557007381) (lf 963877532305375248) (lf 6936723450620822208532) (lf 3557007381)) (node (lf 9002839869819446395028) (lf 12080021528) (lf 8117477227315245695044) (lf 9002839869819446395028)) (node (lf 9076798002144061472918) (lf 14630715482) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 68727329366109) (lf 882798991828877354) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 8117414157133615939732) (lf 1597504) (lf 8117513229723985657876) (lf 8117414157133615939732)) (node (lf 9224227824150620029082) (lf 10469310492) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1827035) (lf 13691191360) (lf 1827035) (lf 1827035)) (node (lf 17249050865) (lf 118760813355082) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 4630618117) (lf 3277117) (lf 7231889363602151653384) (lf 4630618117)) (node (lf 1035923583015338118) (lf 981902379597906006) (lf 7453331373773036159014) (lf 1035923583015338118)) (node (lf 110514274869385) (lf 11677319208) (lf 110514274869385) (lf 110514274869385)) (node (lf 68727060930661) (lf 14497079391) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 1206980094371930122) (lf 3244397) (lf 1098959680723648524) (lf 1206980094371930122)) (node (lf 8929061901273753084066) (lf 1008885487811166224) (lf 7748515317645549535288) (lf 8929061901273753084066)) (node (lf 62128917192777) (lf 13691699254) (lf 62128917192777) (lf 62128917192777)) (node (lf 112434676557187077582389300) (lf 81370236452884) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 14429642899) (lf 113260637044760) (lf 6936777493816350752788) (lf 14429642899)) (node (lf 100617327796375) (lf 1008905279020367896) (lf 9002920943954426413126) (lf 100617327796375)) (node (lf 121510733439179) (lf 9297978763947629002798) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719037) (lf 1099000916571226162) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 1319055) (lf 1597560) (lf 6789167521225479897124) (lf 1319055)) (node (lf 139100906021045) (lf 109961632350236) (lf 139100906021045) (lf 139100906021045)) (node (lf 1153045214564941984) (lf 927853686846767176) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3326217) (lf 134155384815696) (lf 3326217) (lf 3326217)))) (node (node (node (lf 4765048839) (lf 3211591) (lf 8117396129536604045320) (lf 4765048839)) (node (lf 102816082649227) (lf 1135039060579942512) (lf 7231925411090868355114) (lf 102816082649227)) (node (lf 120410416455883) (lf 112162400288808) (lf 120410416455883) (lf 120410416455883)) (node (lf 7584211023) (lf 1004418174752014344) (lf 7584211023) (lf 7584211023))) (node (node (lf 13892968591) (lf 3449251) (lf 118759604289548) (lf 13892968591)) (node (lf 33538930286613) (lf 8265069165716397735952) (lf 972892980581646392) (lf 33538930286613)) (node (lf 133605361344659) (lf 1671232) (lf 133605361344659) (lf 133605361344659)) (node (lf 16577781943) (lf 860288694903832612) (lf 16577781943) (lf 16577781943))) (node (node (lf 3959644179) (lf 89620667170844) (lf 9002839851673342902292) (lf 3959644179)) (node (lf 66524279136281) (lf 131948912050200) (lf 9003002010946742485066) (lf 66524279136281)) (node (lf 6510321755) (lf 927841584031465526) (lf 6510321755) (lf 6510321755)) (node (lf 1007735) (lf 891820484734795844) (lf 1007735) (lf 1007735))) (node (node (lf 4362346525) (lf 112163273752630) (lf 972878685588095012) (lf 4362346525)) (node (lf 11806208975238779568160) (lf 918833290499489820) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 1990851) (lf 8855446071655795523656) (lf 1990851) (lf 1990851)) (node (lf 3408153) (lf 134155385634932) (lf 3408153) (lf 3408153)))) (node (node (node (lf 40133852274697) (lf 3342673) (lf 972885280778911752) (lf 40133852274697)) (node (lf 11745452175) (lf 7379400270195359711248) (lf 828760193340211250) (lf 11745452175)) (node (lf 130305886871749) (lf 123158993305640) (lf 130305886871749) (lf 130305886871749)) (node (lf 13577380161132323242064) (lf 107758515421196) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 5570453523) (lf 3539327) (lf 129756868476940) (lf 5570453523)) (node (lf 99517816152213) (lf 1008892084880637976) (lf 990895278289190972) (lf 99517816152213)) (node (lf 1531287651155066900) (lf 14362968150) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 16980599019) (lf 860288695038050342) (lf 16980599019) (lf 16980599019))) (node (node (lf 33537319477261) (lf 13691543592) (lf 9002893894868871446548) (lf 33537319477261)) (node (lf 33539064422427) (lf 981897974504865816) (lf 33539064422427) (lf 33539064422427)) (node (lf 139103053766813) (lf 8265042167208377647162) (lf 139103053766813) (lf 139103053766813)) (node (lf 2023647) (lf 1098986069003329604) (lf 2023647) (lf 2023647))) (node (node (lf 417827) (lf 1135009371618508858) (lf 972886382169604132) (lf 417827)) (node (lf 112713432342661) (lf 1008892084880932892) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892551) (lf 1080987069562355808) (lf 1892551) (lf 1892551)) (node (lf 3195173) (lf 6272559592575707807752) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 286725) (lf 3162407) (lf 7453151213295266594824) (lf 286725)) (node (lf 1351717) (lf 13087211584) (lf 945846087204864036) (lf 1351717)) (node (lf 1630279) (lf 8043681221830785957916) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 8265105228598277226574) (lf 16577781927) (lf 16577781927))) (node (node (lf 79791760605864921497911300) (lf 3424597) (lf 972886380290555912) (lf 79791760605864921497911300)) (node (lf 131403384971431) (lf 8264843985735028801552) (lf 972880885550907442) (lf 131403384971431)) (node (lf 129756131049668) (lf 113257751363624) (lf 129756131049668) (lf 129756131049668)) (node (lf 17248952557) (lf 6375997452) (lf 17248952557) (lf 17248952557))) (node (node (lf 12013723795) (lf 9664225296) (lf 7231862348601457147924) (lf 12013723795)) (node (lf 134702859493557) (lf 98959536488472) (lf 990910677894529084) (lf 134702859493557)) (node (lf 12618104422856248573974) (lf 123159127523406) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16846250203) (lf 105014501179430) (lf 16846250203) (lf 16846250203))) (node (node (lf 85837127663781805736280084) (lf 11678277678) (lf 9002902902068126203924) (lf 85837127663781805736280084)) (node (lf 94905178124558541550600218) (lf 981902372551442456) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1135030266232520908) (lf 1008908579166224442) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 2105473) (lf 1004418178912763974) (lf 2105473) (lf 2105473)))) (node (node (node (lf 1597579) (lf 3162419) (lf 972867688592605192) (lf 1597579)) (node (lf 56628540203047) (lf 131955087138928) (lf 6936777503711955402790) (lf 56628540203047)) (node (lf 7896134315035445444742) (lf 8043744272225569259548) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16846266603) (lf 8855446081551400173658) (lf 16846266603) (lf 16846266603))) (node (node (lf 2885902347) (lf 3440993) (lf 738671705165299724) (lf 2885902347)) (node (lf 92484965266054652776169490) (lf 131951059927056) (lf 1098997068280528946) (lf 92484965266054652776169490)) (node (lf 1071978770998051014) (lf 13691682868) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315731) (lf 1004403881905946644) (lf 16846315731) (lf 16846315731))) (node (node (lf 85771907383428) (lf 107212852920344) (lf 8707610881700160389140) (lf 85771907383428)) (node (lf 65424767508531) (lf 1671192) (lf 1062957271447371844) (lf 65424767508531)) (node (lf 15034163414) (lf 16107110512) (lf 15034163414) (lf 15034163414)) (node (lf 114852675792889672658419772) (lf 1099000916034355242) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 270359) (lf 1671363) (lf 9003001981259928535060) (lf 270359)) (node (lf 68723839311931) (lf 112160655343644) (lf 68723839311931) (lf 68723839311931)) (node (lf 12987084341976450695248) (lf 113257751363648) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 3187075) (lf 1098989367538212938) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3473729) (lf 6936777487219280986120) (lf 11074084997)) (node (lf 31338833174537) (lf 1008926174237950042) (lf 972885282792177702) (lf 31338833174537)) (node (lf 119310502109321) (lf 13422362664) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639378441399517284) (lf 666607518017028104) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 5301739535) (lf 3375473) (lf 945846087204503564) (lf 5301739535)) (node (lf 33538930286643) (lf 8043681215233716191248) (lf 891813886658396216) (lf 33538930286643)) (node (lf 12396644407632502259728) (lf 12214796342) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 138554908754100) (lf 118757188689940) (lf 138554908754100) (lf 138554908754100))) (node (node (lf 31338296188949) (lf 123156241842200) (lf 8707664924895688933396) (lf 31338296188949)) (node (lf 9076653869361651925142) (lf 100063611633688) (lf 9002956972751445442630) (lf 9076653869361651925142)) (node (lf 138003542139035) (lf 6863008549512073887796) (lf 138003542139035) (lf 138003542139035)) (node (lf 139104664527037) (lf 122610043519032) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 1564827) (lf 963877534318641198) (lf 6789203550022498926628) (lf 1564827)) (node (lf 1135011022429913244) (lf 123155772080156) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 876647) (lf 112163608789064) (lf 876647) (lf 876647)) (node (lf 3293453) (lf 1004423677276291154) (lf 3293453) (lf 3293453)))) (node (node (node (lf 11208351879) (lf 3162443) (lf 7453331357280361742344) (lf 11208351879)) (node (lf 1053944579064422562) (lf 819734300642705424) (lf 7453313361573549899818) (lf 1053944579064422562)) (node (lf 129206375243915) (lf 13690732584) (lf 129206375243915) (lf 129206375243915)) (node (lf 16175194347) (lf 1004423672310235144) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035172900632860393480) (lf 3375485) (lf 107757508788236) (lf 10035172900632860393480)) (node (lf 33538661720085) (lf 9298140877041540218896) (lf 8707854095871248138296) (lf 33538661720085)) (node (lf 8929206034056095482002) (lf 16107044928) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1693423836756623476) (lf 882795693293994020) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 12550643867) (lf 963877533110681628) (lf 7748479269057321205780) (lf 12550643867)) (node (lf 66524816023593) (lf 981894675969933336) (lf 129756868477008) (lf 66524816023593)) (node (lf 68725718605853) (lf 7600959378354602573878) (lf 68725718605853) (lf 68725718605853)) (node (lf 115457138689183988937637950) (lf 107758515519556) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 4362346513) (lf 1008913531129298998) (lf 972880884611383332) (lf 4362346513)) (node (lf 1597507) (lf 819740898383806492) (lf 1597507) (lf 1597507)) (node (lf 7315693605) (lf 1008919579919646798) (lf 7315693605) (lf 7315693605)) (node (lf 3375389) (lf 1099008066416705644) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457321) (lf 8117233999950018412552) (lf 77978150488493595035746308)) (node (lf 10773348927598900822020) (lf 927851487487967304) (lf 972892979239469092) (lf 10773348927598900822020)) (node (lf 98530627489893313900199942) (lf 927853683893977116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1966310) (lf 8265123242996786741326) (lf 1966310) (lf 1966310))) (node (node (lf 110510650499205) (lf 3490135) (lf 9002920909869565952008) (lf 110510650499205)) (node (lf 1425552) (lf 79169132494864) (lf 972885283597484082) (lf 1425552)) (node (lf 1695823) (lf 138546787581992) (lf 1695823) (lf 1695823)) (node (lf 1990771) (lf 14497079308) (lf 1990771) (lf 1990771))) (node (node (lf 14161436819) (lf 878301992559493136) (lf 7748371182666264117268) (lf 14161436819)) (node (lf 103915996881045) (lf 13690535960) (lf 7748524331441874059332) (lf 103915996881045)) (node (lf 135804250415303) (lf 119861129461846) (lf 135804250415303) (lf 135804250415303)) (node (lf 2072701) (lf 990896932522786854) (lf 2072701) (lf 2072701))) (node (node (lf 121508719730843) (lf 12080144436) (lf 9002920916466635718676) (lf 121508719730843)) (node (lf 138001394393259) (lf 1008926169741606936) (lf 138001394393259) (lf 138001394393259)) (node (lf 1135030266232406172) (lf 981894675969933376) (lf 1135030266232406172) (lf 1135030266232406172)) (node (lf 8658067521) (lf 990900776048754758) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1089541) (lf 3359031) (lf 6936723444023752441864) (lf 1089541)) (node (lf 88859811120685952419553314) (lf 963883580894396494) (lf 7231952430489609371686) (lf 88859811120685952419553314)) (node (lf 1646665) (lf 8265123215508996046876) (lf 1646665) (lf 1646665)) (node (lf 16040943787) (lf 9298239996915272777818) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3539297) (lf 846758097832804364) (lf 11476885643)) (node (lf 92487031319406406267060242) (lf 918834389205827600) (lf 7453331383668640809016) (lf 92487031319406406267060242)) (node (lf 8781650092016033906830) (lf 123157382692916) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 1004406080929234964) (lf 2007157) (lf 2007157))) (node (node (lf 98966516703364) (lf 1597464) (lf 7231889370199221420052) (lf 98966516703364)) (node (lf 93696104730989123407757334) (lf 15033171992) (lf 9002956971651933814852) (lf 93696104730989123407757334)) (node (lf 1794139) (lf 7600869301964008489006) (lf 1794139) (lf 1794139)) (node (lf 139105067245789) (lf 882803389875388466) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778267) (lf 14631067738) (lf 6936723459416915230756) (lf 778267)) (node (lf 68723839311901) (lf 85769960357916) (lf 68723839311901) (lf 68723839311901)) (node (lf 12987084341976450596896) (lf 1135024762163740736) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 3293443) (lf 14497079376) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3178821) (lf 6936804508817045258248) (lf 13221798021)) (node (lf 1400875) (lf 1080987066810892384) (lf 945847186716491814) (lf 1400875)) (node (lf 1663051) (lf 14630469672) (lf 1663051) (lf 1663051)) (node (lf 139104127639757) (lf 860290892048072712) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9731956871) (lf 3506545) (lf 91264834125836) (lf 9731956871)) (node (lf 33538661834789) (lf 963882480107700240) (lf 909828285167910968) (lf 33538661834789)) (node (lf 1728595) (lf 113262180548666) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 1062930883168165908) (lf 8121147495) (lf 8121147495))) (node (node (lf 10330428900450345598996) (lf 10469269532) (lf 7305739396888977145876) (lf 10330428900450345598996)) (node (lf 31339772813337) (lf 1135009369000722456) (lf 945866977925791818) (lf 31339772813337)) (node (lf 138003407790235) (lf 112162266153012) (lf 138003407790235) (lf 138003407790235)) (node (lf 9445872513900345131196) (lf 1004410481660166204) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 1826967) (lf 107214463828020) (lf 972875387053162532) (lf 1826967)) (node (lf 532543) (lf 6641611578635998052380) (lf 532543) (lf 532543)) (node (lf 1925351) (lf 927851482454802504) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 120960776134748) (lf 3457297) (lf 3457297)))) (node (node (node (lf 13356032135) (lf 3342667) (lf 8117414143935113560072) (lf 13356032135)) (node (lf 1433647) (lf 963849490866044944) (lf 882798990822244394) (lf 1433647)) (node (lf 129207314768011) (lf 8053588008) (lf 129207314768011) (lf 129207314768011)) (node (lf 16040943823) (lf 105014366601228) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715081) (lf 3506557) (lf 945866977925742604) (lf 10805715081)) (node (lf 103916265447603) (lf 85764591550488) (lf 7748515319844572790844) (lf 103916265447603)) (node (lf 7852417093) (lf 113263120072776) (lf 7852417093) (lf 7852417093)) (node (lf 1693423836756607032) (lf 118760074936356) (lf 1693423836756607032) (lf 1693423836756607032))) (node (node (lf 12550627467) (lf 1134996726765027356) (lf 9002857866071852417044) (lf 12550627467)) (node (lf 12416630964) (lf 117661435084824) (lf 1099008059235991632) (lf 12416630964)) (node (lf 8389369885) (lf 927841586850152502) (lf 8389369885) (lf 8389369885)) (node (lf 2105567) (lf 118760409915460) (lf 2105567) (lf 2105567))) (node (node (lf 15100813469) (lf 112163273785402) (lf 882795692287361060) (lf 15100813469)) (node (lf 680003) (lf 918836589034422300) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1008923977966157910) (lf 1892455) (lf 1892455)) (node (lf 3522845) (lf 846751500762972168) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 6567779555349635563528) (lf 1335429)) (node (lf 98967120789636) (lf 1135017068199903304) (lf 1062968270321975332) (lf 98967120789636)) (node (lf 118211393167559) (lf 1080976071224852508) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925227) (lf 9298167932724164952142) (lf 1925227) (lf 1925227))) (node (node (lf 109960357789828) (lf 3440987) (lf 1062924286098538504) (lf 109960357789828)) (node (lf 16107552912) (lf 100065222246416) (lf 972888582132416562) (lf 16107552912)) (node (lf 61028197556295) (lf 11677466670) (lf 61028197556295) (lf 61028197556295)) (node (lf 8255332403) (lf 120952655151116) (lf 8255332403) (lf 8255332403))) (node (node (lf 29139004465171) (lf 112163273441296) (lf 9002749779680795328532) (lf 29139004465171)) (node (lf 6936804533563976614036) (lf 8053391384) (lf 909834882237677636) (lf 6936804533563976614036)) (node (lf 9076798002144061571270) (lf 138552827412566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 70926889558125) (lf 1098969576328912934) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730837) (lf 13087719478) (lf 1062930883168305172) (lf 121508719730837)) (node (lf 138001260044443) (lf 123153356161048) (lf 138001260044443) (lf 138001260044443)) (node (lf 778327) (lf 117661435084864) (lf 778327) (lf 778327)) (node (lf 8657969249) (lf 1099000917913403462) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 4630585349) (lf 3359035) (lf 9002758780282980319240) (lf 4630585349)) (node (lf 127005875364007) (lf 1008919579315667022) (lf 8117396146029278461990) (lf 127005875364007)) (node (lf 44535120437257) (lf 9298167905236374257692) (lf 44535120437257) (lf 44535120437257)) (node (lf 9224444023324234301610) (lf 105015977697340) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9887580933094851559428) (lf 3342691) (lf 945837291111350284) (lf 9887580933094851559428)) (node (lf 102816485367955) (lf 9297996761853464100880) (lf 8707709980683172020280) (lf 102816485367955)) (node (lf 62128917192783) (lf 102266795671606) (lf 62128917192783) (lf 62128917192783)) (node (lf 8121131109) (lf 891794096455729172) (lf 8121131109) (lf 8121131109))) (node (node (lf 5838659603) (lf 13086752792) (lf 8117333085738890510356) (lf 5838659603)) (node (lf 101717107859607) (lf 98960341893144) (lf 9003002007648207601732) (lf 101717107859607)) (node (lf 104575551798932480008470554) (lf 819750793988456494) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067049149) (lf 118759201955890) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 86441664369572614215221262) (lf 16107462768) (lf 972868789983297572) (lf 86441664369572614215221262)) (node (lf 11658900734477227950108) (lf 100066027552796) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 1153045214564942040) (lf 1135030259721961536) (lf 1153045214564942040) (lf 1153045214564942040)) (node (lf 3211529) (lf 122610311200848) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764803079) (lf 3293509) (lf 828737103596027912) (lf 4764803079)) (node (lf 10994736881380318601250) (lf 1135030262339436640) (lf 9002956955159259398182) (lf 10994736881380318601250)) (node (lf 12175328513094792527882) (lf 16912449576) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 138554371817676) (lf 105012487913480) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 13892706443) (lf 3375481) (lf 846777889042399244) (lf 13892706443)) (node (lf 64324987412517) (lf 112159850692624) (lf 118759604486200) (lf 64324987412517)) (node (lf 133605361377491) (lf 12483231802) (lf 133605361377491) (lf 133605361377491)) (node (lf 16577880279) (lf 1099000914557960212) (lf 16577880279) (lf 16577880279))) (node (node (lf 1269787) (lf 878301993364799516) (lf 972878684514353172) (lf 1269787)) (node (lf 66524816023607) (lf 117653516058648) (lf 8117513259410799607882) (lf 66524816023607)) (node (lf 9224371956933029609626) (lf 8265123228703135580212) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 9445872510601273245884) (lf 122610043551804) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 1318945) (lf 1135014320561684532) (lf 7453313358275015016484) (lf 1318945)) (node (lf 1564859) (lf 6715425576528734748700) (lf 1564859) (lf 1564859)) (node (lf 1990891) (lf 8265123239698251857992) (lf 1990891) (lf 1990891)) (node (lf 3293461) (lf 129757339123820) (lf 3293461) (lf 3293461)))) (node (node (node (lf 22541129293831) (lf 3178833) (lf 7453367386077380771848) (lf 22541129293831)) (node (lf 11142328850567594852366) (lf 85771570872336) (lf 990910676686569514) (lf 11142328850567594852366)) (node (lf 8634058123378647646346) (lf 109959216431144) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1974385) (lf 105015708942348) (lf 1974385) (lf 1974385))) (node (node (lf 5570207763) (lf 3408255) (lf 118761349333004) (lf 5570207763)) (node (lf 103915996995749) (lf 900805692213133336) (lf 7748542341442337062972) (lf 103915996995749)) (node (lf 6241689621) (lf 13422755912) (lf 6241689621) (lf 6241689621)) (node (lf 8255332443) (lf 1099000915631702052) (lf 8255332443) (lf 8255332443))) (node (node (lf 1286173) (lf 100066497314856) (lf 7748515297854340235284) (lf 1286173)) (node (lf 1515700) (lf 13691191320) (lf 1062970472834891868) (lf 1515700)) (node (lf 123709890977949) (lf 1008908577555349562) (lf 123709890977949) (lf 123709890977949)) (node (lf 2056415) (lf 1062957277017636932) (lf 2056415) (lf 2056415))) (node (node (lf 303139) (lf 1008908582051905594) (lf 8707745998485074772004) (lf 303139)) (node (lf 1728707) (lf 112160655540252) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 1080983771027472474) (lf 6912794663) (lf 6912794663)) (node (lf 3490079) (lf 990866690986311688) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335431) (lf 3408175) (lf 7305649318299359805448) (lf 1335431)) (node (lf 25841275035655) (lf 119860459233370) (lf 6789167522324991524902) (lf 25841275035655)) (node (lf 118210990497927) (lf 8043708243428550230044) (lf 118210990497927) (lf 118210990497927)) (node (lf 8255266891) (lf 9298140915524447191126) (lf 8255266891) (lf 8255266891))) (node (node (lf 1006739467) (lf 3342685) (lf 1062968268442927112) (lf 1006739467)) (node (lf 32439150206995) (lf 13691387920) (lf 1098976173398556722) (lf 32439150206995)) (node (lf 131405532717255) (lf 100067638165556) (lf 131405532717255) (lf 131405532717255)) (node (lf 16443662547) (lf 134148203995148) (lf 16443662547) (lf 16443662547))) (node (node (lf 83417800140907063963435012) (lf 981891930814890000) (lf 7231871355800711905300) (lf 83417800140907063963435012)) (node (lf 9002857884217955877012) (lf 12214255640) (lf 9002920942854914785348) (lf 9002857884217955877012)) (node (lf 9076798001593970114710) (lf 138553095848026) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 68727329366077) (lf 1004410480452206634) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 990895282853224602) (lf 13423108168) (lf 9002956945263654748180) (lf 990895282853224602)) (node (lf 9224227824150619963546) (lf 810733698323644444) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827031) (lf 138552156323904) (lf 1827031) (lf 1827031)) (node (lf 17249050849) (lf 118760812568650) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 2483200005) (lf 3350935) (lf 765686708812726280) (lf 2483200005)) (node (lf 1035927981061849222) (lf 1008923975214694486) (lf 846767994779959334) (lf 1035927981061849222)) (node (lf 14564270279) (lf 12080021544) (lf 14564270279) (lf 14564270279)) (node (lf 13429788193594314408036) (lf 122610311200831) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206980094170578948) (lf 3260781) (lf 747687700647411724) (lf 1206980094170578948)) (node (lf 8929043885775664726162) (lf 79172890787856) (lf 972885284000137272) (lf 8929043885775664726162)) (node (lf 53331750363153) (lf 113261912113206) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576181) (lf 122605479264276) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12282159239) (lf 113262784528408) (lf 7231925398996240449556) (lf 12282159239)) (node (lf 135801968418983) (lf 100059853537304) (lf 945864778902536262) (lf 135801968418983)) (node (lf 138003542139091) (lf 837765192497971246) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224653533) (lf 1004406083345154104) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 1564833) (lf 16912769148) (lf 6936741473815424745508) (lf 1564833)) (node (lf 139100906021021) (lf 13691486236) (lf 139100906021021) (lf 139100906021021)) (node (lf 1153045214564909216) (lf 963882483865796680) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 3178765) (lf 118761350226002) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9597689991) (lf 3227975) (lf 8707691939896383438856) (lf 9597689991)) (node (lf 129205167055019) (lf 138551552344184) (lf 801734197529428010) (lf 129205167055019)) (node (lf 129206509478091) (lf 100063611633704) (lf 129206509478091) (lf 129206509478091)) (node (lf 7584210991) (lf 118760074706952) (lf 7584210991) (lf 7584210991))) (node (node (lf 1187857) (lf 3506553) (lf 990893079265738764) (lf 1187857)) (node (lf 64325524332597) (lf 8265105194513416765456) (lf 8117513249515194957880) (lf 64325524332597)) (node (lf 1089990970954113218) (lf 13825065024) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16577650871) (lf 1004403882979688484) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389979) (lf 900827138327379996) (lf 7231970434992514236436) (lf 6107389979)) (node (lf 35737953542169) (lf 8053587992) (lf 118761349333072) (lf 35737953542169)) (node (lf 68725987057755) (lf 1008906378532094006) (lf 68725987057755) (lf 68725987057755)) (node (lf 1007711) (lf 909834889686761540) (lf 1007711) (lf 1007711))) (node (node (lf 6509830173) (lf 927841589735833654) (lf 8117396144929766834212) (lf 6509830173)) (node (lf 11806492703664705601592) (lf 8264952078723155656732) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1990819) (lf 1008916275747618888) (lf 1990819) (lf 1990819)) (node (lf 3424537) (lf 1062972122370768988) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40134926016521) (lf 3162451) (lf 8117450172732132589576) (lf 40134926016521)) (node (lf 16040452267) (lf 918820095554453520) (lf 972878686527619122) (lf 16040452267)) (node (lf 130306960629963) (lf 131955086458920) (lf 130306960629963) (lf 130306960629963)) (node (lf 1657395039200723024) (lf 122608700391436) (lf 1657395039200723024) (lf 1657395039200723024))) (node (node (lf 10134659219) (lf 123156241842243) (lf 134154915053580) (lf 10134659219)) (node (lf 134702322573477) (lf 1080949679992307736) (lf 1062952873400860732) (lf 134702322573477)) (node (lf 1761367) (lf 15034056800) (lf 1761367) (lf 1761367)) (node (lf 16980599003) (lf 860290894061338662) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537050976269) (lf 117658683621416) (lf 891794095449096212) (lf 33537050976269)) (node (lf 67624059232299) (lf 1008919572671741976) (lf 67624059232299) (lf 67624059232299)) (node (lf 139103322218701) (lf 112162669264954) (lf 139103322218701) (lf 139103322218701)) (node (lf 2023615) (lf 1099000917779185732) (lf 2023615) (lf 2023615))) (node (node (lf 1351843) (lf 1135014320964337722) (lf 9002902910864219226148) (lf 1351843)) (node (lf 112163609419970) (lf 85769960554524) (lf 112163609419970) (lf 112163609419970)) (node (lf 1892519) (lf 123158993502304) (lf 1892519) (lf 1892519)) (node (lf 3227941) (lf 6789068426640514777096) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 666607517010395144) (lf 90119)) (node (lf 10773132748219717271556) (lf 138549404860480) (lf 118758262308900) (lf 10773132748219717271556)) (node (lf 47834058006599) (lf 8265042150715703230492) (lf 47834058006599) (lf 47834058006599)) (node (lf 15503777959) (lf 8855401038958056620110) (lf 15503777959) (lf 15503777959))) (node (node (lf 79791760605869319544422404) (lf 3359063) (lf 9002902895471056437256) (lf 79791760605869319544422404)) (node (lf 131403384971407) (lf 702640714760290320) (lf 9002857882564526833714) (lf 131403384971407)) (node (lf 129757137707210) (lf 1135024762163740712) (lf 129757137707210) (lf 129757137707210)) (node (lf 1974509) (lf 115461539381260) (lf 1974509) (lf 1974509))) (node (node (lf 14161207443) (lf 13087408144) (lf 7305649324896429572116) (lf 14161207443)) (node (lf 101716973625493) (lf 100059182333976) (lf 1062968271932588092) (lf 101716973625493)) (node (lf 119311441748167) (lf 131955220676686) (lf 119311441748167) (lf 119311441748167)) (node (lf 16846250171) (lf 945860936248999974) (lf 16846250171) (lf 16846250171))) (node (node (lf 85837127663781805736280076) (lf 11677491246) (lf 909808493958610964) (lf 85837127663781805736280076)) (node (lf 103916399648939) (lf 1008923970718318616) (lf 103916399648939) (lf 103916399648939)) (node (lf 1008927827197264028) (lf 9298167921729048674362) (lf 1008927827197264028) (lf 1008927827197264028)) (node (lf 8658067577) (lf 118760544919622) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 1335443) (lf 3227955) (lf 8707601867903835865096) (lf 1335443)) (node (lf 56628003266567) (lf 13691543672) (lf 801731998506172454) (lf 56628003266567)) (node (lf 8486430125394151096454) (lf 8265105201110486532124) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906726091) (lf 1008926171352268890) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 3473761) (lf 765693303332175884) (lf 5033517067)) (node (lf 92487031319406406334308386) (lf 9664659472) (lf 9003001997752602951730) (lf 92487031319406406334308386)) (node (lf 999912930287337614) (lf 113261777895476) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 846758098034458644) (lf 16846315699) (lf 16846315699))) (node (node (lf 98966516703378) (lf 10939072536) (lf 9002758786880050085908) (lf 98966516703378)) (node (lf 30239992635415) (lf 13825064984) (lf 1098986069003206724) (lf 30239992635415)) (node (lf 14564376776) (lf 138554572243056) (lf 14564376776) (lf 14564376776)) (node (lf 114852675792889672658288700) (lf 1004403883919212594) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 778273) (lf 13825761358) (lf 9003074038853966594068) (lf 778273)) (node (lf 68723570860061) (lf 927827290380107804) (lf 68723570860061) (lf 68723570860061)) (node (lf 12986944728738600452128) (lf 1135020364117164096) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3219847) (lf 1099000918181838922) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 7231925392399170682888) (lf 13221568645)) (node (lf 31338833158153) (lf 1008926176385433690) (lf 9002893904764476096550) (lf 31338833158153)) (node (lf 13490495625) (lf 1671208) (lf 13490495625) (lf 13490495625)) (node (lf 1639378441600868452) (lf 860277697908342792) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 3154239499) (lf 3441009) (lf 118758261948428) (lf 3154239499)) (node (lf 31339638579237) (lf 8265042144118633463824) (lf 7748524324844804292664) (lf 31339638579237)) (node (lf 12396716465226540187664) (lf 12482773050) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 16913440948) (lf 122610043224084) (lf 16913440948) (lf 16913440948))) (node (node (lf 31337759285257) (lf 123158389325848) (lf 9002812830075578630164) (lf 31337759285257)) (node (lf 9076653869361651826838) (lf 1135007169977434136) (lf 1062968272603676742) (lf 9076653869361651826838)) (node (lf 138003407855819) (lf 819754092523339828) (lf 138003407855819) (lf 138003407855819)) (node (lf 139104664395965) (lf 1099000916973879352) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1826971) (lf 1008901984982138926) (lf 6936777502612443775012) (lf 1826971)) (node (lf 138551150198940) (lf 131951865233436) (lf 138551150198940) (lf 138551150198940)) (node (lf 942183) (lf 1135019269706186824) (lf 942183) (lf 942183)) (node (lf 3326221) (lf 1098993765584617535) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13355835527) (lf 3195211) (lf 846751502105542664) (lf 13355835527)) (node (lf 1053937981793255562) (lf 79169132363792) (lf 828755795293700138) (lf 1053937981793255562)) (node (lf 129207314800843) (lf 113254932676648) (lf 129207314800843) (lf 129207314800843)) (node (lf 16175194343) (lf 1098953083654496264) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512728588) (lf 3391869) (lf 945863679390810124) (lf 10035389081661512728588)) (node (lf 64325524299813) (lf 9298167898639304491024) (lf 9003002001051137835064) (lf 64325524299813)) (node (lf 6241804357) (lf 983104) (lf 6241804357) (lf 6241804357)) (node (lf 13872528070710259515448) (lf 1004410480049553444) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14698127515) (lf 981891931620196380) (lf 972880883537641492) (lf 14698127515)) (node (lf 66524816023577) (lf 1008916274136809496) (lf 134154915053648) (lf 66524816023577)) (node (lf 8389402717) (lf 112162400829494) (lf 8389402717) (lf 8389402717)) (node (lf 2105595) (lf 945863686705791044) (lf 2105595) (lf 2105595))) (node (node (lf 6509830161) (lf 107214598504502) (lf 9002857874867945439268) (lf 6509830161)) (node (lf 565315) (lf 918834390011133980) (lf 565315) (lf 565315)) (node (lf 7852564549) (lf 113263388852302) (lf 7852564549) (lf 7852564549)) (node (lf 3391773) (lf 666607512983797768) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3522857) (lf 8707529810309797806088) (lf 1106053)) (node (lf 98967120789636) (lf 981894680869027912) (lf 8117513238520078680100) (lf 98967120789636)) (node (lf 98531217785703672605851654) (lf 963882480913006620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16108011720) (lf 981897976518230094) (lf 16108011720) (lf 16108011720))) (node (node (lf 79174032212100) (lf 3539287) (lf 945830694042075144) (lf 79174032212100)) (node (lf 1966254) (lf 112159850037264) (lf 8707746006181656166450) (lf 1966254)) (node (lf 44535523139655) (lf 98967723868206) (lf 44535523139655) (lf 44535523139655)) (node (lf 7852679251) (lf 14496292876) (lf 7852679251) (lf 7852679251))) (node (node (lf 7748434236364146507923) (lf 878304191582781456) (lf 972867689397911572) (lf 7748434236364146507923)) (node (lf 134702859460773) (lf 113254932480024) (lf 972886384317087812) (lf 134702859460773)) (node (lf 119311441649815) (lf 123159664394326) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727732084845) (lf 1004423674323501094) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914654638229) (lf 13087703092) (lf 945837291111841812) (lf 103914654638229)) (node (lf 138001394393243) (lf 119854821228568) (lf 138001394393243) (lf 138001394393243)) (node (lf 1826911) (lf 1008916274136809536) (lf 1826911) (lf 1826911)) (node (lf 8658034801) (lf 1004423676470984774) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 872488965) (lf 3424567) (lf 7231871349203642138632) (lf 872488965)) (node (lf 88859811084653856798556166) (lf 963883583041880142) (lf 828753596270444582) (lf 88859811084653856798556166)) (node (lf 44535120453701) (lf 9298140883638609985564) (lf 44535120453701) (lf 44535120453701)) (node (lf 16846250187) (lf 12818571276) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 3162467) (lf 882786895388639244) (lf 13624369291)) (node (lf 102816619602099) (lf 819734305072136208) (lf 846777890384609336) (lf 102816619602099)) (node (lf 53331750412361) (lf 131953475846196) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121131123) (lf 882810540257738772) (lf 8121131123) (lf 8121131123))) (node (node (lf 1237015) (lf 107214463729688) (lf 7305676346494193844244) (lf 1237015)) (node (lf 101717107957927) (lf 16107044888) (lf 990910678431400004) (lf 101717107957927)) (node (lf 51133398278219) (lf 8264952088618760306734) (lf 51133398278219) (lf 51133398278219)) (node (lf 139105067245757) (lf 1004410480989077554) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 188431) (lf 14631329882) (lf 7231871364596804927524) (lf 188431)) (node (lf 68723570810909) (lf 1134992876326158364) (lf 68723570810909) (lf 68723570810909)) (node (lf 141302345474265) (lf 1008926169741606976) (lf 141302345474265) (lf 141302345474265)) (node (lf 3318163) (lf 14496292944) (lf 3318163) (lf 3318163)))) (node (node (node (lf 882795696851320965) (lf 3195205) (lf 7231952413996934955016) (lf 882795696851320965)) (node (lf 32438747488267) (lf 1080987068958376032) (lf 118758396526630) (lf 32438747488267)) (node (lf 58829979639883) (lf 15033172008) (lf 58829979639883) (lf 58829979639883)) (node (lf 139104396091597) (lf 882780300131205128) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 11745239183) (lf 3539313) (lf 118758396182540) (lf 11745239183)) (node (lf 33538661834773) (lf 981896878617214992) (lf 972888582535069752) (lf 33538661834773)) (node (lf 6107619411) (lf 117660227125306) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 1098959680724000788) (lf 8121147479) (lf 8121147479))) (node (node (lf 10330428896601853558792) (lf 10940022812) (lf 7453313349478921994260) (lf 10330428896601853558792)) (node (lf 66524279136309) (lf 109955995140120) (lf 118760812445770) (lf 66524279136309)) (node (lf 9224371956933029675210) (lf 9298059832039456702516) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 9445872513900345000124) (lf 103360469008444) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1564815) (lf 112163273736244) (lf 9002812838871671652388) (lf 1564815)) (node (lf 516155) (lf 6862972507520915324956) (lf 516155) (lf 516155)) (node (lf 1990887) (lf 9298086864632337252424) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 120960775348316) (lf 3490065) (lf 3490065)))) (node (node (node (lf 7305658333200028598407) (lf 3408207) (lf 8707709954294892953608) (lf 7305658333200028598407)) (node (lf 25841409253391) (lf 1008885487810838544) (lf 8707746001783609655338) (lf 25841409253391)) (node (lf 8634058124478226456770) (lf 138546787123240) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16040943791) (lf 105014500835340) (lf 16040943791) (lf 16040943791))) (node (node (lf 87970662170760) (lf 3539325) (lf 14496169996) (lf 87970662170760)) (node (lf 101716973740197) (lf 10469212184) (lf 972885284268572732) (lf 101716973740197)) (node (lf 5570600981) (lf 119860189937736) (lf 5570600981) (lf 5570600981)) (node (lf 2056315) (lf 122610043355172) (lf 2056315) (lf 2056315))) (node (node (lf 14698111115) (lf 1135014318951071772) (lf 7305793440084505690132) (lf 14698111115)) (node (lf 12416630964) (lf 119860458373144) (lf 990910679370924114) (lf 12416630964)) (node (lf 12839492374438441861148) (lf 8265123229802647207990) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2105535) (lf 122610043617348) (lf 2105535) (lf 2105535))) (node (node (lf 15100813457) (lf 927848738104918074) (lf 7748515306650433257508) (lf 15100813457)) (node (lf 1614019) (lf 8264979100320919928860) (lf 1614019) (lf 1614019)) (node (lf 7449927719) (lf 117661435363414) (lf 7449927719) (lf 7449927719)) (node (lf 3359007) (lf 882780298318807048) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 6789140484234552836104) (lf 1597573)) (node (lf 98967120789636) (lf 113263389466702) (lf 1098997067341004836) (lf 98967120789636)) (node (lf 127007486189767) (lf 112160655999004) (lf 127007486189767) (lf 127007486189767)) (node (lf 7315742795) (lf 1135020364117508174) (lf 7315742795) (lf 7315742795))) (node (node (lf 109960827576454) (lf 3490139) (lf 1098953083654373384) (lf 109960827576454)) (node (lf 1966224) (lf 102264245534736) (lf 9002920932959310135346) (lf 1966224)) (node (lf 100949364644900102929465358) (lf 13691633710) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7718199347) (lf 122610311200780) (lf 7718199347) (lf 7718199347))) (node (node (lf 1946361877) (lf 927848735286345744) (lf 6567788569145960087572) (lf 1946361877)) (node (lf 9002857885867424759972) (lf 138546786926616) (lf 7748542345840383574084) (lf 9002857885867424759972)) (node (lf 8191327264458147414166) (lf 123159932829786) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 70926889558077) (lf 1099000915765919782) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 846764701413228692) (lf 12483584058) (lf 1098959680724140052) (lf 846764701413228692)) (node (lf 7010609527555859234970) (lf 1135030259721961496) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 778319) (lf 123158993305664) (lf 778319) (lf 778319)) (node (lf 8657969217) (lf 111057050402890) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1409392645) (lf 3391803) (lf 6789167505832317108232) (lf 1409392645)) (node (lf 819750800901554310) (lf 113260637388878) (lf 8707691956389057855526) (lf 819750800901554310)) (node (lf 119310502125765) (lf 1080949680529866780) (lf 119310502125765) (lf 119310502125765)) (node (lf 1941613) (lf 107764958093380) (lf 1941613) (lf 1941613))) (node (node (lf 9887580933094851559428) (lf 3178861) (lf 118757188075532) (lf 9887580933094851559428)) (node (lf 133603213615283) (lf 900799095143661584) (lf 9002857885863061717048) (lf 133603213615283)) (node (lf 53331750412305) (lf 12214337590) (lf 53331750412305) (lf 53331750412305)) (node (lf 8121131061) (lf 1004411578487455764) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838921751) (lf 13691543576) (lf 9002776801278559600660) (lf 5838921751)) (node (lf 135802102669479) (lf 963869282075574296) (lf 9003074065242245660740) (lf 135802102669479)) (node (lf 104576584825608357357961242) (lf 918834391219093550) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719085) (lf 122610043469874) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1319067) (lf 16107724912) (lf 8707610890496253411364) (lf 1319067)) (node (lf 11658900736126696718364) (lf 102265050841116) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 1013431976714764448) (lf 131949449314368) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3227913) (lf 129749620613200) (lf 3227913) (lf 3227913)))) (node (node (node (lf 2617368583) (lf 3342661) (lf 7748461248061741924360) (lf 2617368583)) (node (lf 10994736874783047434250) (lf 1135030264486920288) (lf 1062968270456193062) (lf 10994736874783047434250)) (node (lf 12175328519691862294538) (lf 98960341893160) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 138554573168844) (lf 74773166686216) (lf 138554573168844) (lf 138554573168844))) (node (node (lf 11745222791) (lf 3408249) (lf 882806686598234124) (lf 11745222791)) (node (lf 64324987412501) (lf 1135019265948090384) (lf 1062950674377605176) (lf 64324987412501)) (node (lf 120410953375891) (lf 138550948364346) (lf 120410953375891) (lf 120410953375891)) (node (lf 16577880247) (lf 860278799299035172) (lf 16577880247) (lf 16577880247))) (node (node (lf 3959660571) (lf 837759151358033948) (lf 8117396136133673811988) (lf 3959660571)) (node (lf 31339772715033) (lf 119852807749656) (lf 9002956974950468698186) (lf 31339772715033)) (node (lf 9224371956382669815962) (lf 837769590544482358) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1056887) (lf 990895278490615868) (lf 1056887) (lf 1056887))) (node (node (lf 2214830105) (lf 878304194132918326) (lf 828752496758816804) (lf 2214830105)) (node (lf 1564855) (lf 6862999529118679597084) (lf 1564855) (lf 1564855)) (node (lf 1925315) (lf 981894677983346760) (lf 1925315) (lf 1925315)) (node (lf 3326229) (lf 134154915668084) (lf 3326229) (lf 3326229)))) (node (node (node (lf 40133852209157) (lf 3211601) (lf 882780299124572168) (lf 40133852209157)) (node (lf 11142328850567594819598) (lf 6862891436130552741904) (lf 6936804531906789441586) (lf 11142328850567594819598)) (node (lf 8634058124478159274122) (lf 113263388508200) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 70926084186193) (lf 105015977410572) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 3422740499) (lf 3441023) (lf 1098993765584617484) (lf 3422740499)) (node (lf 103915996995733) (lf 112160655245336) (lf 972888582803505212) (lf 103915996995733)) (node (lf 7852498965) (lf 138551887888456) (lf 7852498965) (lf 7852498965)) (node (lf 8255135803) (lf 860280998456541222) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944730714125) (lf 10939269160) (lf 972885281584218132) (lf 15944730714125)) (node (lf 1531963) (lf 138552156323864) (lf 1098999269853921372) (lf 1531963)) (node (lf 139103053766861) (lf 102262634971194) (lf 139103053766861) (lf 139103053766861)) (node (lf 2056383) (lf 1062957271447494724) (lf 2056383) (lf 2056383))) (node (node (lf 319523) (lf 1008913531397734458) (lf 9002893903664964468772) (lf 319523)) (node (lf 1613893) (lf 963856087936139292) (lf 1613893) (lf 1613893)) (node (lf 1958119) (lf 119860458618970) (lf 1958119) (lf 1958119)) (node (lf 3522847) (lf 1098953083653816328) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597575) (lf 3440943) (lf 7453223270889304653832) (lf 1597575)) (node (lf 56628003282983) (lf 123158993854560) (lf 6936741474914936373286) (lf 56628003282983)) (node (lf 127008023109831) (lf 8265069172313467502620) (lf 127008023109831) (lf 127008023109831)) (node (lf 8255266859) (lf 8855446079352376918102) (lf 8255266859) (lf 8255266859))) (node (node (lf 1812045835) (lf 3318163) (lf 1098997065461956616) (lf 1812045835)) (node (lf 63225878454323) (lf 113259361976336) (lf 972892980178993202) (lf 63225878454323)) (node (lf 113813078204559) (lf 102266661453876) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443662515) (lf 1004392886789505044) (lf 16443662515) (lf 16443662515))) (node (node (lf 99516339626131) (lf 1008895936393117712) (lf 747678907372978196) (lf 99516339626131)) (node (lf 9002857885867424645268) (lf 12482723864) (lf 945863679390908484) (lf 9002857885867424645268)) (node (lf 123709622509769) (lf 131956428636256) (lf 123709622509769) (lf 123709622509769)) (node (lf 68727329235005) (lf 93464864358442) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 990895282651873428) (lf 13423370312) (lf 990910675210174484) (lf 990895282651873428)) (node (lf 9224227823600260169882) (lf 837755296490520604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827023) (lf 963883575726948416) (lf 1827023) (lf 1827023)) (node (lf 17248952545) (lf 122610043666506) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 972870987127537672) (lf 4630683653)) (node (lf 8486322024707295297670) (lf 1008923977362178134) (lf 972880884745601062) (lf 8486322024707295297670)) (node (lf 119310502125705) (lf 12214255656) (lf 119310502125705) (lf 119310502125705)) (node (lf 13429788193594314408036) (lf 120959097626716) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1206980094371930116) (lf 3309933) (lf 828752495148040204) (lf 1206980094371930116)) (node (lf 8929061900174174208146) (lf 1134986279256588304) (lf 8117450199120411656248) (lf 8929061900174174208146)) (node (lf 62127843385361) (lf 117659958689846) (lf 62127843385361) (lf 62127843385361)) (node (lf 16913441010) (lf 945837291984273428) (lf 16913441010) (lf 16913441010))) (node (node (lf 14429642887) (lf 117658683621400) (lf 7453286327881157722132) (lf 14429642887)) (node (lf 135801968320663) (lf 112162400288792) (lf 118760544010310) (lf 135801968320663)) (node (lf 121510733439131) (lf 1135002771931004974) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224653501) (lf 882810542673657912) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 1826977) (lf 16913031292) (lf 7231889378995314442276) (lf 1826977)) (node (lf 139100905971869) (lf 113260167282716) (lf 139100905971869) (lf 139100905971869)) (node (lf 843877) (lf 981896882375311432) (lf 843877) (lf 843877)) (node (lf 3195149) (lf 118761349439570) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134560903) (lf 3260743) (lf 9002839845076273135624) (lf 10134560903)) (node (lf 129204361715851) (lf 702640708586242064) (lf 9002812842170206535722) (lf 129204361715851)) (node (lf 113813212455051) (lf 102258876825640) (lf 113813212455051) (lf 113813212455051)) (node (lf 7449960527) (lf 118756383383560) (lf 7449960527) (lf 7449960527))) (node (node (lf 9346855575561) (lf 3539321) (lf 1062950674377408524) (lf 9346855575561)) (node (lf 31339638464533) (lf 9298122862643030704144) (lf 9002956965054864048184) (lf 31339638464533)) (node (lf 981902380672499858) (lf 14362001472) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1112522164304265398) (lf 860290893927120932) (lf 1112522164304265398) (lf 1112522164304265398))) (node (node (lf 85232590957988797898440714) (lf 112163273539612) (lf 7305757411287486660628) (lf 85232590957988797898440714)) (node (lf 66524816023605) (lf 138546787123224) (lf 990907372917112912) (lf 66524816023605)) (node (lf 53332555816989) (lf 1080963973643763766) (lf 53332555816989) (lf 53332555816989)) (node (lf 974959) (lf 909834883244310596) (lf 974959) (lf 974959))) (node (node (lf 2214797329) (lf 927848737836482614) (lf 8707691955289546227748) (lf 2214797329)) (node (lf 96718788228421268288241696) (lf 8855247889082935050268) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1089999768120737954) (lf 9298167929425630068808) (lf 1089999768120737954) (lf 1089999768120737954)) (node (lf 3473689) (lf 1098999263142862940) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134926082057) (lf 3227987) (lf 8707745983091911983112) (lf 40134926082057)) (node (lf 11745419407) (lf 7600761199080276983824) (lf 8117396152626348228658) (lf 11745419407)) (node (lf 130306960629957) (lf 13691191336) (lf 130306960629957) (lf 130306960629957)) (node (lf 16175194349) (lf 108864469516300) (lf 16175194349) (lf 16175194349))) (node (node (lf 10403094675) (lf 107212047581200) (lf 6567779561946705330196) (lf 10403094675)) (node (lf 134702322573461) (lf 85769960259608) (lf 1098981670956695612) (lf 134702322573461)) (node (lf 12618104422856248672326) (lf 16107798640) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 16980598971) (lf 882810541465698342) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237020685) (lf 119859854393384) (lf 7748524305053594992660) (lf 51129237020685)) (node (lf 32439015923739) (lf 1080977167783411736) (lf 32439015923739) (lf 32439015923739)) (node (lf 123709890863261) (lf 8265105217603160948794) (lf 123709890863261) (lf 123709890863261)) (node (lf 1958111) (lf 108864469598278) (lf 1958111) (lf 1958111))) (node (node (lf 1368227) (lf 113260637044800) (lf 909817290051633188) (lf 1368227)) (node (lf 918844288368394372) (lf 1134992876326354972) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 16040911047) (lf 1135030265090900064) (lf 16040911047) (lf 16040911047)) (node (lf 3260709) (lf 6936642379230459625480) (lf 3260709) (lf 3260709)))))))
set_option maxRecDepth 524288 in
private def p36846 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x224c47988e911422224a5d85a88fcb055c2ca94b9099e224444988f311d21f9444481852977069428147ed90961fb2a50c1e9294152e60ae86f7099e14daa5bc6ff073152d612e83988b5b16442d64401808e1002a59c5fd0c2152c633386650bbd52be0ee8569295716443c885a90dca316645288d991b6236259ec59103ba15a42d44b0792f22cf45848355160d2cf61b3835b18b125e61b4835906ca2cf2494d4ab12520d9c4bc54ab86d20d9449a4ff5a9563fd40c081831fcd3fd6806817d1fe952b62fe860ca9573ffc7f6817f20d952a603094a78086023aa52c825109946968d2933509de4dcaa51c7690ee21d2a270c6a909c12c5662e8b149ac335845e453038b3a1b6420d851aa4ab449c92a84ef248d4bc68b6930309de4bc2270c10d09c126064c08a0506c62522a50c5910f3216a4a0a83e0a93f0fcc31985de9ac3339c1d18cd487370f541cd440388f2100a62ecd6106c60d4c62e4d6198da0d5c6b04b45809a100a58acb45162a0d445ae549d8206138aa4dc017003e023aa4cc043024a525e00d808ea92b483427391f0a92716742cc8524a9230b04015825b02da0e72a47c061047952362cd859d09b9522e30286010f050aa60fd82a8a9130fd408184e0a90f1bfc1cd54859b36305c1d18d7ca8171e6ca05548387ea13823dcc89f0f7152060218094a8ff0fc421e85fb084d51f6989931d091e4c9a9dac1ff0bfa08e240dc67d276a206aa3dc0c304ed0e761ea839ca8f30f5437f839ca8ef05940ce54758c6602c41345473a8d651baa38c1f700a608ca129c1f90142094aa37c1f9014209622dec79f0b7951b630c81f90142512412c946ba7621ef2a34c7890e4d519e0fc80a704b1215644f8854842b013410a47d5913e1f52a32c68b0d061e0aa31c7470d8d1f5e41e87d6a8c30134109545fa1324284276907ca8bb17342e7870aa72f181c9cb545b82360612254c59901a212a2a2cc65d28af229ca2ac8cb119219f2a29c65d07a6030c13a54518f1a0f7aa27c5910f2a13042d5543d83fa0c4ca1e544d87ce178c1fc544b81c62b42a24c0a127e5511e2f0871d0c8951162f2861903f202849f6825728874ec43fc544187e2167c2ce842aa87f029c12b482591c22092a1ec049042950ee06880eea87350e41238245235d50e6916824323a54cdea1c85e90bca4cdaa1cd1f50bc247daa1bd437264a179c9b654378bc2178c9935435821a1392195c3d10655020e01a83f9010650ce3da884ea8230f34a085431806a0fe2a17c3f100ce036c215525d83f207ec92e423b83fe01b4140823aa85b0cbc9cb542b907e50a6479881aa84f06f40e780ee8fcf23a43f354258df61be42ef542383fe08ea9cbc1ff272d5086317847308de008c38085dea83f090c904541d8dfa15ec3a8541b82b214e23aac59f01b61d52a0cc6270ca5505e2c881e9282216aca0ac847115322ac454541387a20d44a08c1e907c5503e1e8821b0cba09dc0d7832ca81b0f54383940b8cca1e0a0d0c59b07aa1c243c1419f833e06dc0d053ef8b964fbc32254098bea016c2085407848650161049403810a1fec3dac8e30f695006173820ca7ff185c96753fd84da037414853fb8dfe1e0a9fcc8bb0ff94fde44388f30fb14fd638d8644a7e700bc07180b8a7e31e9442653ef916e238445753ed83ea00e410653eb8c2e19029f4c6190c814f9e38e8642a7cb0fe432293e190a222ee46988ba90234f8440853e38dba05041a2486590ca4f86470884c812700640088092a7bf00940088400a7bb1a1433f8782a7b717a4175820ca7b31b740a085188fa7230c3e953d790ca23843de53d582661b3c9e9c15127a31bac9e7c7e1115623729e6c449012d4f2e1e881310da20cb4375812d905a23cc46a41278dfa154a04cc12d0026049a04bc099001e025a9e4c5990b794f0e1f993c28c8f17f419a80690479190e32385c10c854f1e9dd8122a78b185c32253c38c6602c423953c1a78245b41849148a7830c3c180915aa77f0fbc2218400a77b1c1c1cc53bb81fe03f40e947558ce612a21ffc3ef07fd1d4e3a987670ea94e4e10182ff27254ee62cf84a890c3227c43053a7a74e20429dbc7650cfa23c49dac8f31189216647088648f4b1e9442c53b387de100a9d8c8e110214ebe181837491031e9c4334005800a000430c82568f571eac440485b88fe100a3d3c7a710b5083e0fe8307041d4eb61f78400a75719149d4c865274f238445b486b8f1219f2409c10102551ebe3d7886a900f201c4718812900b2384402421383fa084a9d2c827102b234c40a421783fa085a9d1c10302554e8645387cd91961f329cfc1eb03314e7609d813f00554e6e09e813900554e6637e81670aa54e5e036823ca72b166c22d84a887c30f341f0539382021a7c15e5391837207040ce538f82c6059c23a538382ca058c9c1538d8ede1db40c5819103a54e2e0dd81c303394e0627984e725bd49de1978370841307d410451c7a70249dc8e391e7058e4a1a9c0d38105ba0b1416c91cea71328749c3c4cf1431471e16582e1238d4e162978a1ca4ef4e0493b5383820200ac2ed82bea7034e0416882e723894e068f082cd250149de8e8927705aa4ada9bfcdc109822b029bec35d06be2522852d37d26fe00bc01990a4a6ff4df47fc80391fcd4df60188037007a3fa29bdc1e907bd) (ReplayFast.packedGroup 6 0x54c64018856aa5f4e842d6552d87be54aea758150aa534e6c1a3552781921262a92c7090aad548e08b814c8fe31f9c3f847ed8fda23ba29cc15d0a7154862fe80612845547e2fe9422aa3b04cc0a8551b8f1a0f82a78d4f1029554660b38554aa2f181c2145515838603baa89c1590aca54463788538aa1f116c2aa550da9ba4fe4322550b88b61d52a84c1ed0afe16eaa83c1710e121552a82c415094d540e08b8184aa031e5c1f054ff8aea16eaa7ec65904e953ee3e78846a9db1604a7654f98f320f82a7bc0d129b553d6a77867c919f212446754f383de16eaa78c7e70fb553be46685aca9db07b42dd54eb8fc2211aa74d05f209e13e47fe54e782b21bc4a72c4cf0a6d538e32d867c919b22a446654cf8cc609daa47c5fd291d52f62fd86108fa303a43e8867ca9771bc429b54b9918622d2a5ac8c31145524642388a9298951ee0f693c8a8a3012410b543f8916121422d8588a86322bc450405d80ba017c0e95421836a22ca3e8c7d1119d506e33484aaa82f105428d5413818a03a2a05c78b280f15aca6f53f5801e006c09553e5840652423f2c5630fc94f6e1f393e4a79707fca6753838d9e52ea041c3e701054dee0199406962b491499945a98f2216a24c0c5e127e924a61e6941691f70d6c9e548f984064e0a47bc59b297923d62c994b891e70f64a5a48f18df6502a474c9291301100e1f9840291cf0f4ca3d48e3960e2c52470c3cd28a1236e1f3943091a71884a1f48cb8b26506a455c03d27b5227e3cc9412912f0fcca1042a583f60a92103c1f5040d0f8e1e683e284eb0f4c13a425583f2095212cc1f904b1095e0fc825688b30fac22c45ab8b2216aa205c3e9081510461f48410865b0f44196423183ee08c2116c1f7045908be0fb822e845707dc115423383ee08ca13bc3d304ed11561f5845484e70f4c139420b83ea082a106c1f504190ab60fd82ac855707ec15542a783f60a9a425c3cd26f50f7e1e683de87bb0f341ee43db879a0f6a1fcc3e707f110361f4840c881f0fa4207441387d2104a269c3ed09a514d62c985348a73164c29c44978b2e125a3f7c84b0fdd212642588489047212c411480f9096203a3e8c84b0fa106d645581b48fd722ac3f54873915621ca41ec8ab112d1f3e45587ce8fc322ac3f0400d907a0032401c83d10051f1e41e87c68f7720f43dd482b907a20aa3d6c89f0f591f1644f87c49193232c4644871919621c2406c8cb1019221646d88849117236c44548c391d2239a449c8e9112520de4748836915f23cc45747b191e61ec2448c8f31121221e4798886906b23cc41a482d91e620b20afc8c302bd234646188d09137230c44d483b918620ea419c8c3106521e6469887890d3234c43447c191a61f0243bc8e310ed1fde47087f68f4723843d1487d91c221f23b2c8fb0ec922d647a8764916723e43b248b191ee1d92457c8f10ec9172e45885ca8fef22bc2e547f5916a172a3f9c8b30b9506d63fa81b48fdf1fdc0da47e38fe606d23d8c7ef0369057e3f1815e801b1ec400647ad8f5a00323d4c7a900191e8e3d1800ca9c3122c23a540183ea1784a004383879e0e0a1c2c3cf070914de2c9853689ff165427f45038b2a140a280c5950a0114162ca85048937165c24d44998b2e1262229c3eb08a5115e1f5845688a30fac22854df8b2216a22d2c5910b49169e2c885a6a9970804a65485b87de216aa62c1e9298952de1ea94b688030fbc20041278b36049a2dec5990b79523e0ff948e968b0fbc5a2549f8402527aa43c3d5290d52761fa949ca85b181ca16544f83ce513aa08c7992821519e3109466a86b1aa4a1a54dd8bca4fb2a04c3e928114ef61ea93bca73315ec9cc420f8092083a144c3d9051108460fe8210895b167c25642638402098a133c20104cd099610082648a9f166c2a743fd87de0ff223bc3f308ed11c61f9847088df0fcc23744a78b3e129a252c59f094912ae2cf84aa86870f5c1a1434787ae0d1a1a4c3d7069113761fa84dc873f0f541cf439987aa0e621cbc3d5072d08f60ff823c847307fc11c423f83fe08fa134c20104d10ae610182b8857b080c15e44e587ea139226fc3f509bd08de0ff823688530fc4214451d8b3a147228dc59d0a3514662ce851886830f5c1a0434587ae0d12160c20305810aee10182ba857f080c15f426b840209aa215c3f10855109e1f8842688470fc4211442587e21092239c3f308e511d61f9847489c70fd427145158b3a145228bc59d0a2d16e62cc85b8a9b719a49ca45578b36155a2a9c59b0aa515462cd85508aab166c2aa538f87e64e3a2dbc5990b6d16d62cc85b48b7716642dd54c987e25322a46c3f5291951d61009474842b07f410a53d98b3a4f629f1c3d727c5191e0ff8646a9b3012c9d954d780ca508aa6ac1950131534e0a694d1914a1f7646d87dca99f17f411e423b8c0e08ea3f8c7f1036949669219258a99b183492ac5cf0d81202e46d880a911b22ac446482f91b620ba890d12124a9532e13d80a904cd532603686070855035e06b80d30055531e00b8212a98b16443cc85a8a48b491427884ed22ed49168cc84f9265113861fa84e0a487491427c9122a243531489084f92485531627884ed2239530e2b494a0a98307f42fe8213001e08f2a5fc1db0746055c0c254bd82de032c0e954bb8f221654a5c84cf1122)) (q (ReplayFast.packedGroup 6 0x3c44b19847f064958ce72496191dae2c1416183d72bd6091c1b98efaac53110c309562587aa0f64314885b002209aa1dbc3a7198d09ceb0c8ed7076e179478885e91e2609ccb1296290e861d1478681811df958a60ba96191dae179478885e91e2617ac77f82730ede06f4b178f0d08fe58a49e4858cac5f05fc7375625876e09cc08881bd038a5894b1781992c323b5c1db85e91e2609ccb129630ac5f586476b85e91e2609cc5ff96310ede06f478685670b762feab12d6191dae0edc2f28f110bd23c4c1398111037a07143a1874503362ee21dbd6191dae09cc01e8b05058608343ff883b2c4a3c4cb19962f2c6a0edc77e83bf177158d6b0c8ed7160a0b0c01e820d0ffa22ecb1a8efd02fa39bab1ac7451e22584c32256338e1a58beb12962f1e2558b6277962cac63072c3c081cf0efa3c2435f869d1e0e13bc77f844307fa149c9d684790a3a003c9dc947eac5f58a4784562d9e0e58ae34e86beac5309cc35f85cf0d3a3c1c2778eff2c4f110c308562584e6589427b8f0cac4b586476b8b05058609cc01e820d10021f1427c8eff1def3bdc78484791cde110c7828f030802028c9f98e48ac4703d40798f071aae3be277bc4f91e123bfc719c44307f9355e1ea83d71a7b043435482c0864b111c02383fe84e73a8469e8f112c323b5c582827306223c4c2f48d57064a39ba6abcb0506223c4c1ea870d0e360f1c0ca8f0c9a7b0f64411c687051d09ce1398ef907aa0f5c08082c10d523c1c58282ff1e2613b47848eff0ecb012c9df4325ac26586476b8b0505865432139cefd2c323b5c58282c31c660f541e583d707b2208c78885e51cde00e4a6e87f90ffa4ec445d96130c8a584432094470e261c6477b86751e260a5418580dd1df61d946ab8d3d064a09cab09c6192c263bdab10c8bb0c7d208e4118efcac3f583405c55ff8002000c12c93a50555208e1ea8cc72a7e57fa3b2d6191dae2c1416185e529ba584c40087fd0f8a22ec05f83a70c8909ce32e827310461d92b0dc01104255866582961b061a3a8418796191e25586e7378efd2c363bec0de81c507ae5874750819702fa2ed45dc8351173558760248212ac372c1418483071e263a84b0cc4f928c23bfaa9fc3d507b254fab0bc69f0575585605080bcac270f541ec86150c2e09ac0588f02ac230de4b07c61928dd58363e087fcac171d0c3634089885a02240718f0497c3065c0be8bd917ae0e945f0560987aa0f0ab03c47f07f9581602a8410ac07141ca4456018a0e10f4afcc5fb085157de2228400960b57e477c95f7160957e61088ed707ae57e4582c3d7160a3272affc3791ded57ee2238400960b0f5c1b695fb160a3bea62bc69d29392c16582835106ae2cd2582cb0506a6315aafec3d706d957eeafb8ef907ae57ec76b95f9858e57e2afdd5f71df20f5cafd8f13059657e2afdd5f71df20f5ca1e8ea1059257e61b68efaabef0f541eb82bb0572566c34f80131d42085c78982eb1dad57d61e786f3115d57ce416883eabe354c410455ef89b21472351c6a70d4557b68a892d905d6475aaf5c03d040d57a63cf94f2abcf07bc2de55e583764ee2af1d4df18b21bb2af0c0ab0909577e0f5819cabbb1b3c099879103c6576e9e8814cabb305c43848552ab2f1e2cacb55d78196033401555678f3a559aa7dd4fb07c557560ab86f30705574e36d8348aba307b42dc55cf83de4f22ae6c6d3026e0cb2ae5c1330d9e140aae4c4b5164d571e1ad81310da20cb2ae2c181030642daae1d5c11a3a157c5e555c18aba15ac5e155bf82821472adec1e302a156ee36786e6997f04c40998cbe820f042c08381d2ab7305941dc8196ab6f0f540b281d2ab6b05941ce55b380f65582ad8c4b71b4956be2b394a0ab5b19cc06d84aaab57012c09455a98c52099aaaec3bd2ab953e60f494f88a731bdc29c55a782ca521aa2dc69f0d854e860ac856328b5231645788c481cf4e8407355a580f60542ad1c63104d120e641c8184ab4304e41a0487190e2229aacfc133036956762b381e32b2d566e08082b8ab33050428d5597a9be52d4393559587ea0fcc2a8559388c605bc2aa559188b6563e3b3876b0aaa56360e193b890731fac41c47e38fba1f8a3f8c7f10309562e3f68726ab13056429b558783861552ac2c0b92b071f1c42b55818f5a2062abdc0d10cd212ac0f5864f2876067c245804308824eb29c5c19f27160674abd80eeaaff07b4aa0557d80c65202abdc04301160582abcc0d10cd21054255552baa560f8aabbd3bb0251553e1ea954eaaeb010c02e802aaae74c248b384f925dd55c63ee884307c5543e37e950eaadf073c9dc54d183ba045ca688b3caadb010c094556b82ce15d40ce55698baa1b0aab3c57d0b75559644988a2aac707b42bf9540830f0f840c394ed8fd6211a0b1c79d29d905860b0816300555586098815090df224c43748c5918a19eaaafc07d0fa155760b29478a9a353440a9555b8ed21dc43a85559817a555e32295558f8e2302aa9c79d0dfe1d42aa8c6d50f05553e381839b0d471a8c3c142758cc609d2aa6c847115216b2aa5c7af0fe5552601d80bcaa8f1c1c1ce55458dfa15cc3a8551b875a546aaa1c7790511514e1269452aa831e7c2dd553f8c520992a9ec3e10e5254ee4618840aa7321cc459553782ce543aa9ad4ef0cf554ce3ce857d29e5) (q (ReplayFast.packedGroup 6 0x79425c9455a8aa0f8ab4bc7950982515ca275455a8aa2112b4ad53b0e4d5a4e2ce859b2d195a4634e948cad1f065c2c3568d8206137aa1ac3f528695a2e3a481950b115a261808210ad0f0114109568585d6082ab41c30d28a15a062cd859f0c4e11baae8c79d0b025742b3fc3672cfb0f8cb3dc8432cf3236437556778e1205c41ce5675875a0e9c5a4553d8f1a1bc4a9e551780da545ab39c5910ace1ac42d48c590dcd59c61dd9486a7f71e6c9fd5515836e5452b27c37704d139ce2fe8e72916b22d441b8382a74b0aac9d2960e9c93028c30b8e48ac8b17ec21355bf85ce0832a31c6fd0a9d516e36c85dea75718cc23a4e9b84f2508a74cc07301693a4e07180be9d0f028c05c4e8382ce155a73fc793284139de051861708a939d60ba858a9ce70cbc11e4e7189fa149a736c6dd2b7d390e020820c9c5f028c30b93ab08a9358e01c80331fdd34fe07d82cd0556327e212820c97a30bfca2d471986220f540ca87188fab1a7422cc53b2939057e0af8e78884b20943fc422d81120904b1b8f3e82bf057c736964b011201042f58e731cd60b4c079822d1ce2109473a83230482082c3fc8805104a0aa42e3868d0d2e08c4743805100a6016c7218e7f1d1a0f541ec843f0a0e10a4a4185cd004209aa212c4f509f23a4c1278e9a845b03cc16985eb008213bc27a84f91d0e3a4c7468e9b0d3a08b473a824f860a518a116c0890646090410587f9100a209442c82a9054a17242e3822d0462093c028805300b6390c73f843f0a0e109426e848d0a5a14ec22c8e82830f076c0c347198e8e0f120afc15f1ced1c4e3a186c482bf39b4b2581bd038a39e47398e6b032e01042f582cd01e608343fc88010ffe1ff440188250faa20ec45d8713062a0c7438c82ab0d1a057c74c8f110d7e3a4c38681810769057e41280f305561a349d88e2f02be59149e2870d0d7d1c6607983e707ae0f641bc8e712c8a327c27784f51d0e3a4c34e8f111d324f141d28bd10e322f9264fc3792c8a39c407983e707ae0f640c083a707463a4c9e28e990e86358c69f871985461a5604481f707aa0f6434a471381122f5419195fd1ce91a5611282230fea1e8c30a809b04d505e61ea8c9f19420e8c5d9415f90760d2c079808907960de430c817905560a9412a82590e321c4c3498327043609c413780a51166593c0da81d702bd05e6079808907960de430c825504b20aac1d983b5054a18fc138826f014a1a4c34a879702f20c9ca10566f80160aaab36c6270ca9057e1bc883b076207843c683e3108e20fc0da88af01f20294378815eac9f0b0c1ea964f023959ae42488deacd302240fb87770ede0f5c1ec86ad0e3a1d3469893ef044a3522b33c2ab10561fd25f1cbe304362e7ab32c7932cc71b9c46f884907c559863c983e2acbf32d4649cc930436310266bc3ad19ad59760ba83c0acb70c441e25659820604926a3c3d5078d35162ea86be97ab0f541eb8d451a8e0e8c5ea565787aa0f5c34f82fd05755956402822eaca70f541eb82fb2b3559462208428ac9f0eb462f564bac9639ac73c8d5709de3a1ab25d64b1cf1593611282510fed592e1eb93931aae3a1c2768e9aac93173c30849818c322602b23d3f90c81223e3f7888f2b95206e05087f910021ff49d887c51176095c05c93f30c82191432e87891036239aaffc3792bfd59167388ef91d05590e45f87c51dfd22064408454ac83003c9d6563fac222064b1ac7c52c2958ce105953107f13dfe21884351efd58c605080a31e323be47ae562f90c21fcab16c35b06ce32dab11c195078d586607d87a2ac2f0f541eb961382020b02abec1332b763c4e9e7814c9e231d0c35f4f0d8a761372784c7452c113c1e007801b02513c163a286c49e070aec15c85cf003608fa780c3d507ae3de4b0b8f2a9dff028405c4ef987aa0f6477bc633016209aa2e1c88d116502262e180889daf188422a4ea1801e4eca737c597019206d2532ca6506aa299a3d6c7ad1001170e1eb83d9276902260448f110b863bfc1ec8687052a57eca134b0588761002044c0891cdd0c962f2820d27f24f12044d6132c323b5c2f283251e1a02247508b05058653743fe88bb0c8a26043908ef8864b022475096191dae2c141618f051dee0c9477f4efd80c6025277ccefd06223c4a77bcef7011253647504ef79e0a022475096191dae2c1416185c31dfe012c42d84791e223c0c73785e52c2600e4a6e80a31c931fe440087fd10b21f1445d8455017212e432045c39e0a022475096191dae2c1416183258bd60104106880110aa0fe4216842f086a3c04abe8e4884e720043e280bc8113022478984f71e1a13e477f832510021f1477b4089ac46586476b803d160a0b0cb1880891e1a13d477f8f092bee58cc40087d52c5e0472044d6312c46586476b803d04e62c1416183250ff2200441287d5023a022418282f31dfa3be41d183ad0556170c34696350d7d3bee031842881133bec0889619160a022477f84ef1e0e355c18a87472c5958f6053862108ad0226784832510021f143dc96312c323b5c01e95f71cde3924123808907fa11e47818f052c77028c9f95639814602f2b18d6312c6f0f5c1b95631822258645828efb028e392478495f71dfe13d42778f0d1e0e58c46ab8314ac631d1cb184325ac323b5c01e8b05058608342f585e51dfe) (ReplayFast.packedGroup 6 0x54abf3c4cf26c556760f196730d621d6cace457b8af65462789cf130dcd5f961c38264afc712cc67c57e18a3e16f2befc2af27c55f760a08348ae6b1684b9a57db826e140a5efc11702322f7abecc1170d6255f2bebc11702322ecabeac78b0ace537abe9d59906e55f462678502af9f15ac1d6975aaf9b147cacc57cb896233e2be4c13b09c55ef609997bcaf8f0abcb3857c5855e59c4be1c1c106915f060989724af7f15542a7816b29055ef620385058d9e1412bddc8c311ad5ee63ca85acaf6f04c40a657b58f2a1692bd9c5730aa95d662579758af631b441ad86eaaa6b1e54a9a47e38fc60532bd7c10903a55eb625884bb1a095eae368813127a55ea60b8816909c55e9e0a893cf0dcd5e960a08346af47236437257a1acaa1fe2bcfc01b01215e7635886ecabe30104af85621ac421ff2bcdc1b90a355e660dc93c8865b20b4196579783b60eb4470579591262102af8d5f112b55e4e25a8c4eaf1f00e4bc78efeaf2300e4000978fac1a0822bc6c3870635054e37688dd0fc2053e0a981a5029d5e2e0d48184af131564245578780d208f2a96c1e12a595e162bb874aaf0705c41cf578180da508abb3c0692ecd4f4636893d12b655dfe0299752abe71e4c0f095f2aefb0784bbdd67b07bd5d8e810976323d95de6035850f08515dde0f186d102621e442d688a52eeb1f7441788d92e4a053416b86e6aee71ecc04257718ee61dac2be874aaedf099cbb6c0110032025202fc06100be0d22bb5c7912ed3078c2d64807a4160b2c8e5422f900e08ba404c80910c25022bb3c33504795d660f49758aecb40a421891fcaec710c48fc55f3ab8e57cc1ef576186aa2c72bafc8d511be20b4424832d034a0f7abaec38b04d15d6ea62941510955d663cc954d10955d5e37b9430ad67041c27240bfad6616b205dc6d10dd5000605f800101755d4e01a9752aeab11040319644aea70214a19d43311b55d460b2839a918f2364463574f8d660d7c95b574d988631541d28c40ae971ae435b8d28ae932e6cba3c1eb032d5d160318426ae871a4407982aaae8303ccb7f573f98aa2e6c1d68c42ae7b22bc46a86e6ae7702b41335739ac9e213269fc6971a7d55ee2c1957aa7b7178c9ed45a78ab6169ab6dc0a12db559ce3c396729d2700bc749559d8f165672ad9c1df2b6525060ee894081cf079c0735737807208229fdc3d527f557f62f193c49cdf0f4c73754e78ac6539a2d4c5910b5157be3c888fa92b717ac4ad4d638082358aaeac6d52bdd55ae1d395d4aa6f0c2cafe54ff83da53faa8dc1db2a35543e0f6956aa73315dca874a078af254da479c70711e5234e0fc88d2915707d4455484b8f32212a4fdc0d1283525b62cd939892b701041fc495792b6255c4fd83a312d9255e1d283ad12ad256e4f58a07074e256ab9acc77096e31eab99c0a10c32095ab98c53b08e95cbe0248195061a04aab96c55b29894e2e0f5938aae57117c06a84a6a903018c21f9480ab331b74acc57298bee17e43c157278d3e0bcc3614e9b8bfa3a6ab92c6d106555c8e2ba957eae43059c2a9571f83da16dab8ec2df05c640a2b8dc07f06ae56f2842d085086a10cc9875085a10a10bc83d5719ae322b442598de4ae3312f42578aca95a75c6425e84bb15a55c6656884bf1bf55c5eb8b9143059a443ab8bc2e5059e4732b8ac1eb019a074a40dc61910353fc681e8ff1212a511481057138d460afab88c59f01a2074ab87c1e1029925062af94de927f24fc4a085de9c43076c0f281e114bd2f662c885951c412cd65ec811b022e2cd25eccaf302322f62b86c66d0bbd5c2e2b8845b2b2216ec0db81bb0aaa1dcc9dc40e781861304073944e92531e644945709818a12e432d8498ae0f1dac3b9874aae0b1bfc15783bb073607041a0556583d650ea2d3c8f52aca169ab81c1dd03092e561aa835317295c063c895baadff1a4415456fd85d60b5c76c56fb896a33b2b7cc69f0d815bde1878210adeb221c46a56f3860a0dd2794d6f31db20b9479456f385a60b3c77056f18b3a166c26f801327595a9623d96a4addf13ac7e056ed8e9a1622b75c02108ed5ba63a28650ac9f20940fd87f705561854b2756e786120852b72d62110a13c9e79382c705b23ca2793cf3d059a3c9ab71c32f05755b861808216adbf00840088124adbb12dc68556db830602f29bdc05326f55b6642b87c71dfd5b5e1618098adab123ca4656a7832a16642cd96a6ada71b4445756d186060f22b45c5990b365a2ab67c62904d11c4e34f82ff0e2552460f4879929220f8ab66d58307f15a3e2cc859b2d1e1d1c2c25539aa721262b65c5990b3a148aa97c4b7018a079ca9780e8ad9316742cf8f0b29923e2a78bc59d0b3e3c5ca648f94ad8f3c3ca648f8ead8b16642cd85630ad237ca466c6290ca119ee466867aad871a7c08082ff057d390e2f58e42ad8311f4b4056bf8dca2364458568f8b3206fc0e3859b29b25a3ab5ec3090421523602d85f5081d51062ce859b09be523400d85cf28815aee4348e76ad73078cb5bc7912d6b537cb59cc590dd55ac609981e30f16534ca6f56af86d24f52b56c47f29b15aae2cd859f2d5302c43198476ad4f1d1c2c456a58b36167c238801127655a8e25a8b72ad4316742cd9434ad3f0404094569d965615745994275819209d2b4dc1dd28ae16aab4cc7970cb6)))) (q (q (ReplayFast.packedGroup 6 0x41741219236a36f091c12291b6a4a34944a0f9094a4af427492b824324295e4ebc98c48b10331ec25a8c76a8d75124a359732af23014cbc84d899b12338a467c8cf31013b5e0538ed6b1a341ecc67d09f09f2402ac66c379176d632e5ca8ce4b19312d45df58c789f2413ac62c2452241630e27b92c2a04740a480d84ed204548e612382432471630612291b8b17f2c3463f836718c9454e8a5915b09da454aa98ce432a62256ac44c31f31120c5ac5ec31f065e0c72c5dc601284562e688291f709ee47ca96fd8b909f213bc96f58b9a58613c495d509ba136400480484ed2021426ec5c84f909de426ac5cd08109e241e2c5bd6d5221162d627792108417090c10558b390ca1152c58d1ef220a13c48fb58af899e045c8c754038486500ac56c34906e562ae092831cb15341648ed82432465629e35e94b0b14b287c25d8a22a49f42449038243249d48be8d9922eb143362c1b18b60a36746ccc509020a367091412391b2a45f48bc8eb824320a9628e1b982ed2fb962861209030b13f0d545a0420b80a6082aa01c05328050a16142984ea8071794105c0332806082ac4ec6172a19626e34786bab0df1aa4c375899807a4002c4bc5e50415625630c80a12aae02e2192c03d0649624e2f19336a6fb015402992489993332466c4afb95f64df2c48c79528ad33265dd83a319915d861ad8d5a98bb3174bb08b30b0af0d6cc17537da6fa615ac47c3a3199562363c9987907c5622e367977a99a717949bd4b9599a62f1a5a1c1e11289279e5ca89e706ce2d0a4a4c9d9129161963cb83e2abe317acaf84b3f86aa0d9c59f49d9b0ca0d9c4ec554daa9a5042c44c1010249621ea148276918f5454aef4679918e19e2c42c1e90f3216b4a0a94f8b107232433c4d899b122f12c40c7970cf161fe22d84a6af5f1e5c33c88cf2a01334e1d18cd29b130e8c6684d87837207240774d7187462c7a61cc3f107de112a57dd37d03c2076c57d4bef98720e941d68bee9873361c1d18c348e531bcc0ab87288fdb1dcc0b497af073d1ca63f6872893cf2e546b8494993ce25225f8cc39074a0eb45f84c3998720e8c6c4508594ee2afa135c7810efe18b413590850152074ac3ec6b10ace565ac3dc57d091561e6b3586e8aa07016c11854078ada540a558c787280d29de53b8a79074e2ac2c3bd3030bbd29de1d283ad14ed6076457981cb0eb07840eb8a78abc71ab42ac95e2b0e7046435c84fab0e31e4436780beb0df0434271586d8ae61d2a9a0d327268210c484b579bae322b02557d79b27912aae36883552ef529965578a6506ce0d6c5554aaf957a29c41a98aaeb0d706dc2dd406f884201bac34d025086647ea49ad091126a4b52c33c5272bcd5fc63b987792fe161964ec83551261618e0ed977a940b443c01c90b693cf28141a989e6af5f1e043bf81052f5d61863cb83dea10b02b4842585f8f260f7a6bacbfb1aea0e9c6da585d81a2129ac2dc7910f2636c2bbdc7932ef56166066806ea80b00cca02577d8f265df2bc8c0332806081a9bec1e903ba078c579533f82fe5e42842c62d04d527368429091264210c499f4935828e464209ec0cd027a01ba3abd80b0ead24be49a937d19620d9c4974935939a28141b08934b0af2d640eb8bfa9b3336646cb84b51b2561562f19752ae9f0eacba7423f8f021dcc3bf876b047d614e3158472ae6b5cd4547585180ce109ac27c62d04cd613605681d2847f522c11f584b8bba138a59dcafb02362ceac04c14130120d22c24c1c3073d60fe1ad983eb08f1604af4583386ce60cab92c7730ef21354b92584586ce60c2c1ad8350fb15dc63279770aeaf1644bab8940b0870fd4aec8a4ab08318b4132580d82661b3c1b0980cb07f1e1c0eb81170d6260bac0ec8d53025548e0eb9522a9731bc4a5c575187725d42bbac4d50aee154aba8c2b72ea15c9615b86aaaa4f04c43689774a74315a4c0e49d9926a0d6c4ec484bacd6212a418d725106220b445487e111aa16a40a684f70dcd267e1d493a0933b267c4ce85de90e355746204407895e101c2d688712a4d60f625e97f2b07704b405d583989aa1aaac1bc1e7096e16b2470c1db11c160d60ac87b0b0671b3c0f088e18f260eb4b3d88e0af17075cbc583deb063045c0f083ad0ada2384bc5c843108e1f743f5978ab05f04c43688f12b05b0d74658582b868a0d0c09e9422ae770e64b9d839a8fc704cc3f158298c9e1d2ac13c1e32ce5609608b8f12b04705941dc82af073560860ff82030685607e62c86e8b03b075ca6f88a511461f743f3978baf160532c0dc5f70c1960662b68839aad60e9c0ab8838b02f17dc305570d8ce25c32c0ac2b70735604e3c386b10dcd60461d78bb8b01f4f3cb87580d82321adc789580b87ea0fc428a4c5dac5a3172c04c20307ea1aa42ef492d925624b42ef5807937226ec2ef49b3936226cc2ef580585660d12c01c355017560061749216afff0b5c8e657fd83c6045ca698b3caff701ac1a457f9afae2c6c08d8aee8eaf4e7428d46ed8d3a1b0a374c6ed0eae1ba2bfbc3a50de61ac439357f5819611dabf9ca9f095e2a6abe4c51b2f9214526f0c0a904cd353e6f086b71a9d5fc62ab81c10a395c6e098971a8fdb1fb40c257ef8d7232c2bf6cceb19fa12bc67c57ebafd60d9c1af8b1aafd72c841b08ca0afd30eb45e24153822e) (ReplayFast.packedGroup 6 0xbecb4f545b8b2e164c2ca85911c32105470653dd8f3a573a7f1c6530caa19a43cd86fd0f063bf636a945a808b011477e4fdf88465d1472f85071cb13f667e185071f9d3f2600d81249f4b127cc284f938b2616442bc857f1ba93dee0ca82f701313c560228063087e025274ec011011d399e71786b929b9390606e80e31c9e025c2248f6c9ba3010cb2c486788fa195a229c5970b26114a3d3c4f11d61130e3d2840c8817165c2c9861708a1056e2058e6732ce165c2c888670816399c0ad8f7b32ce165c2ca995d32ce1654a5986111e2a17eca048f928817056cafd8f7a82b73f64261815b1da600fccb385970b2a16443d383f90b7e10f42248f931cce102c433ce9d10ba038c43c84c48f4f130ccb385970b2a21343d2843d08926582261cfd902b63b4c26184f51fbd130e0ad8ed332ce13bc7e48e410b2e164c2ca85910f4e213442787a510ee130c33a88671f4a3e4c2838dd30ae237427d2c5970b2a102c2f6860e90cf164c2c785911b7e370429e85af3225114e05184528f4f056c769996709de3f2401f8e410b2e164c2ca8591289a0fe47f185c10b7e4f7423e8fa51d3a114443387a710ee102c2628f9301c617ec2838efb1ccd4f762c9858f0b2a16446df8dc11b7a14f42d7850927ba644acb3c15b1da610b4cb38f7b086a10bc7338fd91f2617ec77d850709de3f22cb4c0450129659e216815b1da6165ccb38e67086600c47c98fd90bf64eb400784291d3a141c0718fc909d60ff47ef847f08f23f8c9eb8fa4b2cf10b4200595d88726572cb2c47929b161de1f798769de70d9c789415b9de6056acb1c79f0b696586733995d9f26656e02a840ca903012c23d93b29de7587477994811cce656c2cb859112b6213c43b995d09895206a4080432c3a3bcc2cb859112b6213442787a510ee131406e808f0b2e16540288063081a3e4acafc69709a552062178fd929023e4acaec0e31d39656e21a815b9ef61d947ec40a5a762029412c815b0f45656634b82a8b2af185c22b5955805e0212a0cc47b2831654e21c847930b935d632d8569096a35d231fc71d0bc218faca8d79b1b8212dc6dd594f83be01e4b5753ab81624eaaca4c06d329165361df8752b2971e7c33485bb037612aaca2d94505d60b5489e59498c0e109aa21d4430419651e36c851aab470e34ad15945a20a0b5c8e44d4f8b9a184215dc6a305752bd6bf78d4e94bb2e8c03c8af493ab5fbc52e86b713a95fbe35897eeabd71a943508782a41f1b543c186a50a3947be27491eea22313b4907411389e613e488840818102044caf5594396c22b0403c8c70b283132cc9fc87910a164f634d86990f0564ee37885610e45533e71183a51afd3d1606494ce9e873d147a181d2b2731e640f4993787c664d642188d9325d4fde08b814d27ee140a0d7c3e3035e210c3ee95a4b2671e640f39931aae20532074c1e501d14b6e96d92e309da4af23e8c65b09721f42c97c6cf0dd564b620a94173257072425553d79d0e4f5c73b54fb83ca01e4074d4fb01d164a609986cf0f260f8c42187dd11162364b8795cb09e21b9a282c1330a0956960ef95a4a9d753acc3259258f2a6492c93c4152b5919f63af867cb24b079c26085acb2470d9ca085921ad0e03bac8fc749033164664fd9919297964760118474b23707ac077591981a227ec0f5844101dd645e2e685d509c6006c21359158c4e11dac89d7290c15644618283c2b21f07fc144590daa860d22c85c57f2e3d641e32e9906b21307941f05879b0f20f72c83c78f0cf964162b084cf26e5640e0f2988cb2030fcc1f785d70ca21202c7fc69d09b963f62e7860ab1f7173432858f9884610a403393b8b1ef0d94c46554d80960ffaa80c6250ca153d63049424906f1e3c25d94f4903b1e4c1c2c1e92a99068e40e9429106e20fc1c281a32a0163d63438612b1e717ec220860eb1e31734306569b83ea090c02987ad8f5a081a6bac7952d352e7e1d28b9e8bff0fc42ff4c5f974231bc1d38c5e97df2fbc6ba4bf98ad2156c5fc58d39bbe363c1d68c06a707156c9c158938c6e624ac3ac1df30e9616e3c7985aaf671bf4bd958058dae6012be0c35b2f815e962f29736aea31c0cba8457b8dfa15eabc0c6dd2f4959a63039780abab04ecaea55a7877a569ab33c5e12cd1557e0fd96669b3712fcaaf4d678ce619a41474d59b1a6359c6ac8d9a9acf0d441b28d66b1df076cc464d5986b23562c48c6830c255ee6c4897b8b1db19fcc0b45ff8bfe177ac5fd8bf31de63b46cd58ef86ca0da45a856d9adb20fe2c76c36316e963ae009801b012963a69bc933109f24682c47ccf919fa12d467f4a498492202c4214a419482133c524580999b6623c5de480db0124f623efc80d0fbd639e20a9598b1cb464499084f926cd638e0a894eb07b558ce2f580412c655e4ebc98c50b16b13c4873510da21a62d488a510d89da13e4886423380b608cac70d88118f9637e341981ab1bb12bc66e58db85de0d22c6cc1ef287518063008238919f233cc32523fa47e41ac12191e498eb48ac826824323a12c2e6318c7506ce2c2a33dc2af296d16ae3ca867b0b55635e7368524adf733ccb7d8cf0b1ab0bcc1a4578b822e5e2ac69cc7f18b731941aa8c5aa83f310c581836718a546de83f900f09f2428a819d03323be46dc8135033a83e46dc1209032a83f)) (q (ReplayFast.packedGroup 6 0x59aa7c1c5970b2a3854287845b00e638242c88e0502b6163cbb88f82acd70d9caed4e158a1e116c039815b0b2e163c70a997d0a3e5dc46e68e172cd613cc27484f70ada1c6c7228c231eee5c8cc7d860eacd738542cb850f08b665f451b851f08c201cc0ad858f1c7e59ac7e189e30f3e184acbece150a1e116c2cb85911c2559ae27684f11ee21d9476449e387e6151c26a89e29c2b143c22d807302b6165c2c8966b1c2a110c5be982932e765ccaed582989f213dc7b84e158a1e16442cb845b2cd601cc0ad86b11c2a1bf4309879b305159ae287845b08c201cc1f9851f1fb3163cbb8815b0b2e1ac4b358da71b9e0d9c72c95db08663f62bb8d5670f3a1bf40de9829322559ae2cb858f170624ecab3879d0dfa3bf40de87832ee2644a287c0730b2e164c287966b0a3e65f4cbf8b7ab2fb056c2c9997d1bb2375c6c6816306ce301408b95dab2fb165c2c9997d1c1e65fe30986110bf6652acbec59332d665fccbe8e58b2ff65ac0ad859308663f64aed997d86ce31aaaedc761034e06c43ac95da9fb313dc2788fd91f1965ae03f996aacd7164c2c88e27148a01cc1f9815b0d6238a42958b8d2cd6193c3cd94f50e9559ae2c885931c4a36bc75fc761034e1d641b386eb2cd6619275ac0d109551f9e2c885931baa165c70687e71c493916afb87651c8a3afc21985071d6965e602593ac8a1f16542c98da902b6386c2c985910b2a38643b081b10eb21ac470e8163170a309408b8367301e1baa039c15b0b2616542c880730a1e65e470c857d1c3a65ee3588e1ab2f3165c2ca85910ae2116c702596b86d239629e9ce091f071ac47054f2d8b2616546f5450f80e6164c2ca8e810a1e37aa740c5950f5716446f6450f80e6056c2b98595098b37c43588dee884717ec21141f38bf63bea039c5930b1e1644cb581f300e61eac262846f08ea00440558e8107fe38dc79684ab0a1e16c46f94f2d8b1e1dac3b98e898cd2644a740c5930b22147c6f944c580e6165c2ca859108f239ec740842d087a11247ad8e4f01c60154262887908193a0674086128fcf12fc57080d10fcd3a06039847903e665ac0ad85930a5615f46ec86110bf63d6c2198e4f2eda025c4fd84768f5701cc0f9996b038602bc23a847708f21eac6c0c7e70cd2355425547e7b02e182c2fd84aa8f5739ec2c985910a3e1124727951532f101ce0f9996b0fce1eac0e180af08ee01cc28f997703e601cc28f996b0fce1eac05784771aab107c308407383e61f9c3d5815b0bce165c2c985950b222e346aa8071086a236ca8a8dd5109a2b84a2d87a500e610347404d558b2616440f98b8d0fce1eac0e0815b034e06c43ac8d810216138c27c814b0fc2237471386b71cb25ec46aa834b300a35ba6c0c1f332d61f9c3d580af08ee070c0e08d808fcf07cc2cb85930b2206e40dd85b11c1a1f9c6c0cd810956516c2954e598ec2069c0d8875927a536063bc849d0a391f9e0f985970b2616442d88e0d0376141cc6f84aa8f5707cccb5815b0b2e164c2c785910f56142c3f384771c1a11bc00880ab0afe13e4b2c8e3103a51f9e3d585070fce073c3c084aa8fcf07cc3d5986f0a1665ac2ac815b0b26163c0d381b10b22074cb8880ab09420364b988e5909f22e3471386b10d6e38a46aa85832ce230b46c087e7029a0d2c1ad93e31add1f9e2c985910fb61f9ca5f8dae9d033a0422480e31ca5396628385930b1e147c2d7857d2bd6138c00980911bb210bc21a8e529bb337643588dd68f5707cccb5815b0f5611bc27685930b1e164471c850f1f0637cc217851f1b7d1eae79681f332d60fcc0ad85970b26163c2c884ed1c723a243d58a451c1a3bf422f850f0a3a4e740218d871cb265e60718ae08f570fcc28f857f2dbe1eac23b8efd0a1e14740e49977895665d633498168a1f143c24f81d291fb13e475f41f3b2d614ec2a081f332ea23f428f85af0aea0fcc0ad858f1e5a1eac77e9977322619a43c1597789da38e2c52c7ab1dfa4e74092851d020217ecc524f2d82b613e42768ebe91fb65d4234815b32d607cc79685410a7613e42768ebf07e6164450f8efd1c72163ca328e8907e6164450f8efd32ee23f420a844904a123f62c88a1f11fa370402184351cb165de2c88ad3289637042248e58b2eb056ccb88f2d8b2e164479658a58d56177a0f9c15b0b2e16440f98f2d8ae215dc22d8f1b9c2a1ac470949e3ae52177a0f9c5410a7665ac1f9815b0b1e38cc71b8f6909e23ac40f9851f0b5e15d4c8996df08e619a43c18efd0f570054013812483e7056ccb881f30a7638cccb583f30f5614aa4e3d8a5142123f61f98efd273a147442fc5fb0c151eae20a842d02b6165c2c985951ed23d6c224868f1c9e0154206885f0f56134c07d8f2d04063bf428e81c9303612aa128cd870a3907cecb5815b0a5665c421685430a8214ec1f987590b2a164420a8e6d2b5a506c0e4851d0daa1b64a4f85df002a07cc1018a5111fa25144e389e308060e7c35a86af11f63c6c7ad89f5044a5024128962eb2d765ac230846732e2056acb9c3671b4565c62cb85911bca15cccb7cde90d62379acb5c15b32de65ac2c985911be565be2cb85930b221174706857d1c23383c3588e10b2db11746f9596b8a3e353acb3c2792cd16586081857709bd657627b8ec490f321e442e58518076114c43283f885f7) (q (ReplayFast.packedGroup 6 0x6ec9e4879f0f3a376456c80d10e03102c25f84d99c561ac4716440b95c61ac4572423f80e6056c2cb85930b2a164470c8e0d047e37542058421083e1c0447e80d101aa127c57084bf1be6389450984d90026138c2c985910fcd13662c88593148a165470c83f5005613642ef864b0909284e2c885931baa4eb42c98591008e397c03d8b8c91fb164c2c88df30b2e164c2c88e0d0e024ee42ca8e190816107c11f8a4507ea01cc0ad845d0bbe183c3f3ce270b2616442c786b11c5238ec3cd95ea8e03164c2c8823f0b2e65d4706440b8b22164c11f85971c1a0fd4cbb85910b2629142cb8e0d0b2a386403981c9328e146c3bc86d5094a65b42ef423f8b22164c039815b1be616442c985971c1a516cad68d430b2a3864acc8d6f148a0fd4b95840b03924e7409f84ab07f608fc22580431912086c921440bb28e505c3bc86d5094a11742ef40738b2e164c2ca859100e61c042058e191c1a1d543f38507094a617433482908fcf01cc38085970b2616442058e0d0eaa1f9c9dc80d105191e9e3d388fd1ed11e9e27687a68fcf164c2c88701081601cc2ca8e190b2e38344fa945b0cd21f9a4fac4a5094e1de4355c1c90a39102e0398b9108161aac21e84a5094e1dcc0e185568d572e4403989f5094a01cc5c889f51b920fd438085910d5615dc4e884d5143e5c324fac43d081527462ca859110723722355cb910e02056c2ca85910d56251671186b117b11aae1fa84d52e1a29443588a5488172e4438080730b2a1644355894507ea27444fa8e2314aa102a4facb9100e61c04355894513a219a41fa859113ea37242bb8e81138e102a4fac07317221c04355894513a219c42ca85910a0e10a400793ad1bda15dcc76848093a316542c893b9094a070c2838e23273237b24a2c6ab17221c040398591128a28541f889d12772284c0e18a550dfa155a4e8d975172125162a885950b22388c41cc5771bd91aae380852300e63854394815b0e022e446e786b90b2228541f886ab1426005450889d113ea4eb44a28a1f1aca15e44b446ab80e62e4470a8a150a1a0fc43948701034e16443b98e83107228446038d7b2e1a1aac5b38299022e606241cc701172201cc6e785591c2a1ca450a83f10a1a1dcc74188390aae19a425f8ab3036e63cca1d48398cd21dcc0d38591149a360c618970d10722e4a559c773034e164448f8a8515665c3453788398d56045c41c4e1580e61c045c8859107ea148c28384d5094a6174334970d1422247c25f8a4c9c231294c2e866915ba12fc70f4dcf8aa2372428385229b93129425387732b0d15462a785510ee656325c8c70102b6165c2c88b911e3535962b68077822e01da640ce4929b91ca60b8952480ef06b40d381b10eb20e9c394818500ee53c25c8c70100e616442cb857b183e16442cb8b7d022e65cc7094af58b22164ccb58c88825b5ec409697c088171354b864077886a01dc03f8f5f1d623d2c205830d10da3b9440198968e031c040ad85930b2a2bd470d8b850d6238740b18c25022e576c1b38da895eb1c04039815b0b2a283457a970b09892bd62cb859527a528363ce8af48e03147c309815b00e6147c3808a0d19022e446b28ad90b2e3734abf879f0b7606dcaca85550aa21c1426685071fb22e046118e17022e15b47228f71085e3e326b2d3b9094a06ec20f85bb19171e7c3054b9182b601cc28f8701141a164c2b88dd91722164c68d4c818a3e62425c8c15b0b261ac45c8996b19152b662cb85931c2128362c7857d2a66559c0dd9771141a28a6cba93b8941b165c2c98dc915b2383c5bd8da100f60d9c72c47018a3e01cc0ad87010f3a28345148af58ae661acbd94a298b2e164c2c78a1d1bc6286c25293b90a1a107c0e78a27a84a1e0a506c5970b26605cc7686692e0e65c46f147018a3e01cc0ad85970e021dac3cf860b0bf61294cb747018e0201cc0ad85970b26069c38d94ff141a379c5ba8a271452305c70181172fde15b450987790ee65c34b9284d50d5635f441cc2991071284e25293b90a0e107c0e18b6f0aad28363588b7732d6320238dcdf70d6237e2380c51f00e6056c2cb85931bb23734380958f0e3657942dd470182b6147c2cb8dcd0b26376457a80730b5e15d438d956f0b2e056c6e68073141a284c380871b1aca1294382841f0bbd37366e686b11b9d3596039858f0e3612942868782941b0fd41f88a0d142b5fc425247018b2e163c26a86d50e021aac3c182b30e3635946e68b631b9e60fc6014a13942a1ac45094b6f8e021c142ef471b8b1e1dcc3c08e888a1f19a49dc407380e6143c70a871b0a3e0ff40ad98291c7e0fcc2cb85930b1e2dbc5b58b75126e119c3588b770f3a1bf42dd874b037a3f8a71fc5971c7e65fc6f34e3fb17e576a38dc50f1c6601cc0ad871b1c82165c2c8850f1bca164c6f98469143e385403983f302b6163c28384d70a921354b86982909e612ac7648e3f1d2a06ec068944b2aea398a720c4ed09e63f0a38dce7b02b60fcc039850f1c2a165c2c88de50b2637cc2338f712cfe3ddc38d84e91bfe3da4b838507095603447208ad0acff38dc2cb85911bca164c6f98a1f0b1e3f8a7c1c5950b2236ac3b081a70eb259fa70ac52700e6143c0ad85951b2a37bc5b683672bb6110cc14450f8a1e116c2ca8e150b2e01cc6cf815b1c123e0c2218b793052) (ReplayFast.packedGroup 6 0x1b9c46a9429105a503c644415b80e6164c2ca815b081a08fc346869f0d3a136424e8f9d1f7e3cd407d84d310fe21a42298e8e847f1de4c05866d2f921054210823f275a00542ff423f847e5c32206c4ab082a355211fc5930b2200545078a4511fa573c048415b9ace4ee422d84ab082a0ff42558421083e10549dc846708b60fcc039858f0b2208fc0ad85df14221a640e5851882b7164400a815b143e2824af3809111f908fe1f9869d0a76177c2da8a1e82b7287c5118a092b9e12fc489407382b601cc11f840d084e1f9c9e481bb13a211b4509d3b9094e1054cba4a1196de1e0c9dc86d508ce177a4e8c40d00e61f9c11f85b50ae615c450947e7884e103411f807302b61da43b389d10fce16dc0db81b90aaa146c21c8a108fcf08fc20685710fce1e74509c15b0b2e65ba4e8c073081a1f9c3ce815b0b2e27446e68a152eaa23f24e8c073047e103421387690fce0ff49d68571001e16dc0dc96450a351f9e03984270fce25163b5876932591f9e039823f084e1da4c0587a7191610323d3c5cf0ba6107c50d4427881a08fc2cb8595084e382426dd70b1bdd13560d681a70b2a36546078b6d075a546ca769406884f103411f807302b6165c2ca84270d6213542da93c90ae606ec705846d277113560ad86b1081a08fc2cb85950f3a382cb858df088db13545084427881a08fc039815b0b2a1dac2da85710ae61312206c40d0b2a1644213846d082a2e1c5ec840d084e11b420a8f8288db10340ad8073047e11b450884270b2a164425284a70ef20724a0b89d1128911b621384db088e11b226dc15b00e608fc20684d5084e10e425284a70ef2072406a80d9282e10341f78427047e16542c88a3d2e1a136c01583fb1bd911b60ad8073047e103426a846d0aa25364747840d084e01cc2ca85911cbe10e4ca980e309b22b7226ac45b2766012ccae8fcf0a7611b676284f11f7d103621380730fce289c3d384270872165c2c88073047e16547028a33146a1f9c236842d0b262dbc50984d50bbe18547c48e5f1f3a0154206885d10d21142509c557038210e428b416b82d600aa236c7a70fce165c2c88a35146616547028427047e01cc0ad8a1309aa289c2ef846d08c23a82513c5950b22165c70293031b0e2df46418adb00f2397a509c4270f4e10e43f385970b22165470280730a2e361c56d8e5f01c63a3a236c4d709aa14ec2ef846d0056012ccae8fce8f4f08fc039815b0f4e28467b684ed09e63efc29d8fce8f4f165c2c8815b1e3616542c885971c0a08fc3d38a33146a109c03987e7089617ec26a85df093e37923d3c5970b22056c039823f0fce109c22585fb146628d45b787a70a9d1f9ebaa815b084e165c2c88073088e165470295991ad62df43f398291c260d6caed47e78b22165c0ad87a79e3608fc2cb85910aee379224fc4610aee1934240442780e6165c2c8849f1b96109c50a84011f1210cc72f44278bf616442cb849f1b9601cc0ad8427001e1e9c9d68fbf09da3db23d3c427001e01cc26693ad1fbe10d47b6449f847e01cc0ad8763034e1d642c8849f07ea1f9c26a8a1314225c3450d8511083e2dbc2ef84670eaa4ee46a081c3039e03442aa8ac70f4e376c6e08f932732363cc6997af321218dc41f86352852514a3d3c58f0b2223c43d34a1bae1a129425584670392651c2ef4a13893e08fc3f384d507ea01cc5098a1507fa4eb422d80152e1a129250acf6d085e3e22509cd550fcf08fc03985950b22374c740845b14261f9c2fd8efb11f91f9e2ca85911ba608fc740845b0fce284e2ca85911c211f9e2fd96410851127e11f849f0fce116c74048fd9eda10d472f47e7847e1f9c2ab81c314511f9e11f85950b22127c51e8a3f0ee62dbc2fd84a48f4f37743588dde893f01cc6aa84d88817070c24f8556847f1644205859300e608fc2ca8e190b2e383426c945b1aa9136628b851503921de425544a986b64f42205c5930b2a102c25484d91c3912a6205823f00e6056c25483f115b2105420f87e70c1616f43cf8669037207b42da93b90a32162c22e845f08f21dc477e87a7002a6292289d91d0bbd102e039823f02b6058c3ce85b5279215f40dc8f2d27b212a428c86d908161054308440b8b2e164c6d08c1d16f635a4707811706a6576a11fc0730b26165411f840b0a2638743ce85b50e0315f46f545138b2a164c20584d9b2f6056a205c073047e102c0ad84a9082a2b642c985970816056c039823f095210543ce85b50afa378a254c5970b2612a40dc81bb03da146c3bc84ab1b42383c5bd8c1d022e59aa254d3c90ed21dac3ce851b32562b62205c23f0fce01cc0ad8593081612a426c947b0a26162c2da45138b26102c0ad8073047e1f9c254851309b24f240de87010b2e164c6f1470187ea164c2c786692bd612ac26e8511083e286c51345139b7e2b3c25f8df48953163cae781ef0ed61dbc3ce85b7020e2b642c584df09c612a425585d50a264e3c0e9440b847e1f9c039858f0816573caf381ef0ede041cc7e84e2881708fc039815b0b26102c2da84d98f3e1e743808dd8881708fc03988fd279206f42be87e702b6164c2c78dd915b2102c25f8a130cd21362509c3f52bd612ac9dc84dd09c6107c22e80270bbd23f611f857d0fce056c2c7876b0ede16cc3cf8ad9020e12ac26f841f0c151f9e039815b0b26))))) (q (q (q (ReplayFast.packedGroup 6 0x109c03b876700e61ab43ae81ad034e1d642ca85910e0256445038739184e388c6d5823f170d1c062ca84db0f551aae3cd86be8817136c21380770ed61d9c355845b094a102c28385248d5701cc03b84db08d216446fe86bf0f36365c6fd8ebf16e119c62958525082a154226ac36709a9109e03b86710b22164c21386ab1b5e0d9464446ab89b6109c2c9859109aa36ba338c79d08d2182e35f8072884f109c26dc46900ee01cc3ce86be894707bc2db446988d2128c26d46038e4e54ecc2f44db8b2a164c70d8da911fa135603986ad0ec2069c3ac9662894701dc251879f00e61a742e7876b0ed2154420a860a894711a4039869d0bba176c03b876f0ed61da42c985950b2238642a884151baa13542518519038206e40e4813b171a4ee422f84db0b1e3efc72f8b052aea19c226dc5930b2201c403d8d8715c1128e2c884690b2601dc3b4876b00e61a742ca8e190946154226ac59108d2164c6f9446989aa01dc3b3876b00e61a74205845b08d2154c0e081c309561da42ca85911bda128c28c44d580ee1d9c3b580730d3a102c22d84692e42154c0e184ab0f3e1e7426a841531f911a603b80730e721d9c3b5869d0816116c3ae81a70eb216542c884690c06163471186ad0d8e36acba894cf09b5102e252840b2771180eb85807700e61ce4234857509ab165426a8df088d301dc039869d0bba176c2e7876b0ece1da42a8841508164ee4234845b0c0614649ce8c8b00e60ff439c858d0d3a1b1c0908fbf0ce33db42778ec48c0716bc25145518d5612aa251c4150a5501de03b85510e4a058c33880770946154403986ad0c061dcc38085bb036e20e4aca85530d3a520c013970c90731d842c981a703621d642ca88fd304a2e12380c5510e4a01dc2c985950ae61c02301c7250aa2128c03b85930b2a180c48985731071244e03b85510b6a16ec0dd84ab087a149a47ec5930b2a20e66d483671709180e392855100ee01cc2c9858f0b2a20e46d48a03140215cc506846d08ce16ec34c85df0376180c25548398ec2128c3ac80730d5a1b9c46f8849034e0f8a392c5950e4a01dc2a885931c3a53fc61584a300e61ab43b081a703621d645c581171e260d9c6d647258aa201dc41c94ff0e4a19c2477c8d9302521fe1aa88e08e4b154441c970b094601dc2ca87249073128c2a880770b26165443f9509107219c243fc0771e5920e66d4984517091c966ca8df1308a2db2338c5930b2a3094b858c0e8aa301dc03986710e4a15423f3c69b0d3a5c822a8c5950b22164c70c8ded08b658ac2a8472580e619c403b85950b22388c2c98e190d5a1d740d681a70eb21afc34e8ded08b615e43948c271afe0e9c47e8b868ce3164c2c8859500ee386403988390ce11b963728c268ce3164c2c885951c321bf433846e5822e2e1a338c67108b637b2338d7bf0d3a15422ffc1710e120e6a26dc4db11de21241f044a380ee128c5ec44db8e4e1c942ac86371bda116c24344a380ee164c2ca84db1c3511b637e85730f0606f42dd423f875a23f20adc47d2cd901de03985930b1e01dc0dd81cf01a2056c11f84272792147c2dd8dd715c637dc25f857d1c5619a42ff44278b261644713423f8b22164c03b815b047e109c6ea841501a22b8403986ad0ec2164c0d381b10eb216445c684a31ade0d6c23644a38d5a39b4c3793e3069611b6bd380791911109e0ad823f0b26164457a8b8c847f01dc0dd80732792147c2dd823f084e0ff423c857d2c5627d2213c23f00ee06ec9e4851f02b60344213846d094610bc04b8e528947025c727446d886a10cc7ad442780e61ab43b08593034e06c43ac8b65158a109cbd3807918e508fe03b81bb279216ec0e780730b1e128c286993d0f061cb435f415b80ee073c0dd80730b1e08fcc9e815b0b7615cc35f415b847e01dc23686710dca129423383f30db2073c2c78073327a056a372c7710a22102a338c1cf0392163c3c1867107e2107c2c88a1f16dd19c628e8547094911b611f807703864e640e787e6847f1de403b81c909461474039869d038608fc9cc86be847f1de403b81c909461474039869d07ea146c334823f0a3e605a11fc66d0ce2056e2c88a1f0bbd01de2c8823f00ee360420a84a708b633f203bc15b00e611b403b851f047e53fcb8586ad0ec21d740d681a703621d6443f93b9094e19a428385510e52156448986e513a265ac5d246e596ee2d2c57b8b73074e51a4bdd86e490ff056c2368077047e5c2c28f94ff0ec265d4255887f14122ddc57b8b5111c22cfc1eb87e6941301cc3b0875d035a069c0d8875913a230645f68bf506ce0e94bbe49d18d5a045c78983671b3a23f41d38d7291fb15b447e49139b8e30045b08d790ada0e9c47ed58b280d11b611f815b0a3e11b203bc23f02b6147c03b846d8ae616ec0db81270a0e65da03bc15b047e53fc03b851f08da65dc43fc50d093a0682236c15b047e53fcb85851f07fa65d4255850700e61b1c23687e780e6163c2ffd93d0d7d11b60398e391c6e13bc7189485062238d203bd70b0a3e0ff42538a0d0a0e1544394855900e61b1c1618b751b8a305c70180771af908fe509823f02b6164c2c883f31b02147c20a8a452e1a12aa213c3671b1910360b186be847f056c03986ad0ec2164c3ac85910d3a592428f8415171a389cad6941b1cda350c7128d6f06b6) (ReplayFast.packedGroup 6 0x53744118f7482bf58c41eb815f196e0f64648822d1e560b0c43f87a91dc60f543fc87fd10b222ec11080f31d5e238478c94752a7e09947ae8f750c2a179473b950d32ae190413a83a50de2068a470c3d702be08b4795887f0f523b8c04483791e920c0c79f82a3848230fa110c7f90f523b8c01c963107ae057c4c983d9192202240fb87a3043a30fa0afc22d1e560b0c43f87a91dc602241ec82a106463cfc1518f4906060c14757815f1ef200f4b1888ab0ff208844c388b5843625ca110c08903ee0f643d18223044230ea151c87f05460a843d48ee307aa0f641bc8f1928ea54fc1328f5d1eea39e430a83eb0bca537401c950d0ff2200c1d28695192908b6161887f0f523b8c04481f707aa0f5c1ec8d3d2c963d9c01c83ed045a3abc17882f72c2e0bfc79f8f490d1a17547bc824104ca17a41038f190ff21ffc46888b511c2593464a48e1874a0d5435d48b585860f5c65b83a50d7658b458e422d87ae0b0c07a8c3f0f5208b477140f58f523b8c11683d707aa34f47b383ed0f523b8c044964b007258c407a81f707b2081c3fc87a3044630ea43fc87f01120f541ec8c9290ff0f541eb8cb490731a4ca10481b81120f541eb8be28f570b3c0be8bd68f53073c0de83d932420a323d3c03702fa02f23b0c5e52c8e5e923aed3bb2ad90cb60f081e514dd069642188d906ce1e44c9740bf8f220d6410d80bb017e23540d2832c89ab186432240a5814a3bc43ae8f7309aa08423aec0a528c23bc20fcc1f901421e8a26ac0a51de213547f083132d223b2c2778fc48d1f01349d644db8b3a167c21c8422814b029426d8e648cc3006474e458f91764fa226dc5991fa2112429544d589f213b43478eca814b3a5c26a8fe10bd21e9c7d080a52d563c8c3b0978e814b5aac79180a109b617a43d5803903ea38f42ce858f0b3e090c78794c91f1e0fa43ae8f730ec220e423d87a901723f747da87bd0c32625440d946d28d602943fb871d0e2a1c3ca6e829d0cc217c445a48398bfa5aac791859b0b3e5a042388fdd0032508c136946b1f691d76b558f23014217a401c875c8fcf561446d47a789aa3f842f48e970072028c3d382431e1e17f43f3875d1ee51f9e22680711d2e1d843f384431fa11f9e0e88599037e167c30786871f6a03bc243979a8f4f028c01c820910021f143d344d589aa1eae2ce859f00a60154b6344d59d2e1dd40e387e71f425aac79180a10f563dccb488fc507da1ea407884d501f620e476547e79d2e0fac05187ab1ee61ea426a87e690733ce402596c30d3e0bfc095839d077a1b123d4c03903ea1ea43e087a68fcf01c474b81d1037e167c765804b275a10e47da80ef1f1e038c2478a9e8f5700e42f5875d8eba236c42b87c70f4f02e43b0c0e31f691d76216859d0b3e10c42118f8e8e4b0c4404c4701b166256a34dc44329651a3eb498fc48c1718a42dbc6870ca1135607a80f309a9136e348868f09ab3ce4b508fc488db4d242769342845f028423685c10b7e08bc12b446d841211a43fc85c52762095a234d7a10411102e0f685bc847f6494a0a98648363158447a41ad8ac6562203bd835029901ce2cb84d50c16102c03b80730d5a1d842cb81a703621d642ca84db0ae206b428f8d9f1c122de41b398251e261b9c60d811111be07b4b9181670336212470383a130c106b603b859719ba102c26d857100e61a6c2db807700e61ab43b0875d0b2e06b40d381b10eb211a42368c23047e2e02236c40b09b615c403b80730d5a165c0d3846d15f20d9cc46446d80ee01cc36386ad0ec21d742cb81ad034e06c43ac823f17060eb4470887f0ada0d2c5a08f5705f24f8a11fc23f0e0111a620585b709b601cc37e9567036e5dd4361858f08161e7430585b709b6559c0db84690a1211b450683f32a6601dc03985970f4e1c94601896114fe629c25f8c208f4f01dc039859716c624ec53598a7097e2dfa392c5b7022e102c26d9567036e11a40de8a0d08c21e7403b85970b1e278cb358a368b6f149c30544db89b6102c03985b70d3707b40b181670d8e543c18881988b6f01dc03986ad0ec2165c0d381b10eb230345b58d930d36379a26dc073081616543ac81a7035a165c3ae86ad00ee182c2ba857309b616dc6018af9184665ac5d345b7881615cc2db47019c2e369c34dc3673049136e28f84da8d331a74788460b8c16165c26ac0770b2636845bd84d51c1d16de205807700e61ab43ae8597035a069c3ac85710b6d182e20586ab0e0201dc039875d0b2e06b40d387590b2a182c34c8d9f0d36306a355c5752e3d1a6e70586ad0d551a6603986990d3a1a6c205870100ee1ab43ae8597035a069c3ac85190382154c2ba85710b6e3032305c40b0c161c063ce85730b691aae11f8b788b6f364c6f4823f16d5136e6cf8e0b16f208fc60d44698ae6049a0b7d3c90e4a16da0b5c16f02d5109e02581248817164403b8597084e307c03986ad0ec2069c0d887591c262df408b840a884f165c2c880770b26383421385791bc9109e03980770b2e164c2c88e0d0ec2069c0d887590fce2df435686bf1c261b0c1df819f0222102e7798da285fb0bf41cd4077881601dc3b487013016251426d842708d21dac2c887a70f561aac4e385df08ce4ee40688ad31b811aae03b84690d5601ca3d5c077084e11a403995910e4b1ce435f470189b6)) (q (ReplayFast.packedGroup 6 0x5ccc1bf838104de09c411394dd2a1a20043fe870d0f8a215445d83c5017a02e41fc8641060a07643c48d9b1e860c8c004422783ee0a7c14e87f7044e1e8a112c3d50ff222dc10684d505861c341e2421dac220b349d887f929b90516746803b00b23c8410f8fd70bc605140ba821d1ea605f4a1e8ec2843b0f5418783c0828b0f54b0a963f0f8e3d4c460830f09aa1c341e1405980b200ec746405980b23d4c1ec83d51dee3e6c10f8fd70bc6051474681a3287a3bb20d1c0a30c2e0b34a6e950d0ff2200442c87c508ae02f429683a718ae34fc7de414580b23d4c1ec83d51dee3e6c76180f3059e178c1f3808903ee3a34051817d017a1ef43e387c50f46215c400805100a60fe41068e5d085a65a4776405987b20f5477b821f1fae17bc76180591a8e1d1c27a8fcc80b3087c7eb83d907aa3bdc7cd80891d1a17bc7618225074238ec0e581cf079606f40e2817503321d1c1148f43064617cc164832301e6028c01d86170bc60f9c0fb80bd0f7a1f0c3e3882510b21fdc3d187d31066230415284571cee1bd4349805900ae087408e95fd02ba198c0a281a3284108a63a383d5322108961ec83d51dee17bc76180f31d1a0e8410f8fd70c6e0fdc04485f51f0e08943a38d470e1e08a411385f28e1f0f641ea8ef71f36028c01d86170bc60f9c04481f7001a215c43684ef07f2115c73b8fbd085a14b4246991704c917ce2ac83d507ae0f6469b8d331a7634d42bf86f31a7207a4acb42259d863a3404481bd038a0f5c1ec848903323f340bf8bd3044a2f9a2f7c21f1fae1ddc0e287190aaa3f3462b84e71f79087e2f183e7011207dc71d83d507960f6427684f909e63ef47618fcd1aae040c7998691147a29447768041043e3c8477b8f9b1d1a185c05184c529ba54343fc88010e1e1c5442c87f70f8a39dc2fa85f30bde02e40629538843f2944776804109f23b0c2798fcd09da3ef40818d571e6628f434885e307ce02240fb8619041a1fe49d888250fee2954b7f800b04ae087c1eb8c3e94ab022411297331d19294674684f91d8613cc7e684ed1f7a040cb978f530e3a355c79985e314a23e6c77c8f2109aa4e9cb084a5189f23b0c2798fcd09da3ef4081972f1ea600ec38e87770c6e1dbc356874d1aae3ccc51e86910bc60f9c04481f70396073c0de81c507ae185c05195fd1c5e599c9f793db117e123418385ed0bea10b43e28f431f0e5d1405c83231cba01ec5a34a3d85aa0b4451e8eec949b20940fb869101e61fdc3d182292dfd28f6b978f5294670bac16a8ec32b363cca514c4ed09e63ef429d8fcc944f1674aa84a1f8d460b0250dc27f284521162f495be8cfb1e3c421884511b2232433e86ea942b0f4409887ee94272dc4b518b6a942307041cd41878f1a05642b2818685671b5c1a3834905660dd2507c2450dd528263819814940f63ec30648ebb10623aa501c6ad0e9d28062c1994c8153098c054984c93c71a441bc82a693a319743ca99250982515a4e3c53d09b913162f284c493274b7c8a9498d843623ea4c3d86f1cd925ce2e7860c92730bc41ba4937927224dc0154961829e244e0f0957091c303eccac475d81f61094cac46ab8892018a236cd671d690ec60f099288217120cc8a848a80c707b42cc971f27921aac3b4876f076211b4031818b11c20504b4386ab2e3e018c0f681632bce15fc9e4878507621da423681950b321dbc0c588e1025e07243ae810b06e604ec02e980b0ece1afc18b93e5051d042eba88cdb00e2042c68183a519951c6ec378c57062d018e355971f0afe07b49e48769076211b43b787850b32018c0a081c1025e01c40cb83a10217336c5928c5d2a59018ec0585190a36018c38d810b30960582470c51911c21774a4e48e1b01614640e981032bad21fe102994525220b4c8bd4839ab0600023d4c14111c511b6b8f857f2bce058c32b846c816b00e4106960d016911b63d484410f520ec40f693c90ede1dac3c2971f0afe579c35581630b3211b2262c039190111b63fa808b1046058422396871d6a10b443f80210196137c1478913317e20e41ba88e12e8e0c2c67c846d098a123c990936709da4d72262d353098a4d62236c46d261d23860ca88e092274eac47ed4ad051123861d098bf1072093c470924526ce491458a846d091e4d62470cde71bd2364c358987890ff1fd4045882302c2111cb438eb5085a11c401598bf10720dcc09c871a9073436c8ed92e125aa4af496492cf0146185c24787009047174430647f58ba6183238dc0eb03a5131626284cf0e351eb6144828e8f53579c30945c78402643a1d8d5e7011a184a1b5d3d9272d0aa6acc96692f010a6e1ec879f0cd61e0a118c2b1068108b62fd84390c21088e3c98133301e64ba110c161032d081e02683fe801300e410387f927625ccc13786190bca1ff445d8825100a200c0fb978f27d207643c482210462002402c88390fe908862e385f3055222cc07b81b483471e343c3836a82bf0ed405a83b10e2e0794a1040f58f523b8c1eb887f02be39e4b18803904463abc0d18f2b1e020bac07a8c9c834702241eb82d30346088464e42238f523b8c73c80392c62057c43f808907aa0f5cacd8f2b0346088464e82d5058e3de4a9b8f3e844307dc150829b0436088c4c687ac83470f5c1ec8c8f053632420afce7905861ea477183d902be) (q (ReplayFast.packedGroup 6 0x15f42da425986f259bc12c425388d64ee2114c03b014202e43de87c72762215c12b85c107f1089e068850e844b160c245421f91d61c8a0dac1b5043e2a2c03f8a62843f01f403d8b02836b311454d8079164506b636e97dc834721fc8fb417b8a7661ba0bcc4151d6905de1b594c882bf18bc2a0847482b702c43198266828b57ac27140e58d3a02d629d84e280b303142cb8843108e1f743e781b5029205dc072405786a65582004ce8d00b23c8405081451dda05ec01c8273028a3bb40048fd300ae02240e581cf037a07141eb97a504820dbc7a1405980123f4c0a28eed007217940bc817b00b23d4c02b83d507b23bdc7cd83c301461c34aac400980ae002407a815b00b23d4c02b8f092a7e3c840bd8057001203d43c081cf0ede06f41ec8fd70bd2057c0d185b9035a34ac697847b1d1a4ee47d680a1016a12dc69641ad9fae057c2f480591ea654fc790805701120f5c1ec9609194a3274327821b05263a3406e978e834701647a98057043d05ee02c8f5300ae0f54b2e417987aa0f6430c86171e423bdc7cd415f80ae0f541eb8a3280b306f40e283a100b23b0c0cb815f02fa3a320afc05702be2f5404483d9179a086c5ce415f82be016476182e5059e3bb4b2b8f3282bf01647618fd705d2057c3bb83a10ede1d343a780591d863f5c1748057001203d41ea81bd038a3a340cb817d17ae13c47de8d571e6658941bc8f2082bf016476183a100ae0f540de81c517c23a3202cc057001203d402c815b842a3bb202cc3d500ae0f5cacd8f33001203d4025805902b63f34b5684031fa63a347cd85e50072068a0adc55907aa015c1eb959b1e660b341d081bd038a06740bc405987aa015c1eb959b1e660b341d087770ede3f5c02c8fcd0e9e1c7c6594059801203d47eb85e907aa015c1eb959b1e661a4416683a10eee1dbc1ec96ad1fa61d34746871d1a9600e4422821d13a6352469882a10ff2200c34a8f2080af015c7998d571f7a01647e6815f1d860bfc0ad415f80b23f3402b8f331aae13ac7de415b89d23f5a02cc0571e66072c0e781bd038a0f5c02c8f5305da057a02cc0591fae015c7998d571f7a002407a8e8d02b63f4cb5684f11d85056e02c8fd700ae3ccc6ab8fbd0586002407a871d0bc213c4761804b2ca63bb4201989d1f35016602b8f330586002407a83d507ae1a7cb2b8e8d05823bb4009885b08063f4c02c8f9a80af015c77681458012518407a405785860f541ec80571e4254fc77b8fd31f363a3402cc4c51f59015e02b8f5301120f541eb83d906f2597a02bc0571dda02240de81c50396073c0a2830300b1051600480f502b63f4c0a283eb1f3611ec4d141459d1a015c776815b1fa654fc79080a1001203d476180f3007a0b0c04481f72d3639740238145060a3f5c45585e90ff21e8c526805b0c423e1c7cd843b08f60ffa0adce8d00ae3bb4761803d058602241ea83d929ba17943fc815b1e423bdc13282631f36185404d83eb028a29341828fd682b7015c77682c31d1a53743fc88250bca3b0c079803d01120284a228619028a0c147eb8a4d116a5bfa0a2ceed0112072c0e781bd038a01661eb8f4306460a8a02bc1cb039e06f40e283d70602057a004c05700b23b0c0ad8009061e13e47eb4009828a3ccc02c8ec31d1a00247e9953f1e420f540de81c507b23d4c0cb817d06f2206c5e7415f91c63d0a0adc05900ae0fdc0ad8f332cae355c9228fd682b700247e9805902be3d4ca9f8f2106f2056a0afc3d5037a07141e0991f0785056e02c8ec31d1a0f540de81c51ea6065c3d5405980ae51440048fd300ae54fc79096831ea6594c79983790112072c1ea81cf037a07141eb83071e860c8c65a40579d1a00247e9817b02be1d1402b82c32c11015e0048fd302f654fc7908eed02be1d1402085eb041a20043e280571f9a13d4b0a8ec302ea016202bceed00123f4c0bd953f1e4217ac020820d100221543e287f910b24ec4050815f028a3ccc1f3808903ee1c6476180f30f46016c02b815b0c42519c4698ed709de115c77f83f92c2a0e0413884b3093221bc0d6415b8e8a056c7cd417b82be3bb40a28f33008217ac0048fd31ea63a340bd8227059a08343fc8825276202841bc82591a7e519c2e48fbd1f360aac34e853b01e2138a0bdcfcd1dda051479982cd02be01042f58777038a083427384f510023ef476187c518ae5b6c2aa8ef91e41057e77681451e6601042f580091fa638ec04483cb1fae0b543488e8d044a3d4c42287f90ffe4ec441288d11076057c38686bb044e1a441bc89e328de094c15583b507660c9c194861b0c3e09bc07c817b1cfd057e0048fd302be089ea9f8f2082bf0104422880109e63f343ff883b0f8a1fe441293b1028a3ccc34882d500123f4c71d8089079602841bc89e328de094ca3382ab064e0ca430d861f04de3e6c07c815f08fa28a473a42259fae00247e983d509e63f343a484f92c463b0a10fc7492c1105166ab8fbd028a13b47eb41459aae3ef41ea96c3028900261ea821f1fae00247998d572d863ef40a2c4ef1d8501661ea965a8013016479086190bc60f9c0448e8d007602840a28eed001205d4b0a87bd0f8a4ec4400960f2e66089c106400980b23c8474681451dda08747a980a10076186410f8fd70bc60f9c71d808903960f540e783cb037a071411293b12c1e) (ReplayFast.packedGroup 6 0x246c48686d10fde22bc4508955096a27d448b47ef8cb6197448b84ad1211169e0ae86f7079e079c26085a71376649445085930ab61fbc4e086d1115e196c32e8a2f095a27124e0cb652d2d1fbec9288ad1142079c1f883f516c62d9445786c90a3a04bc3f780c3018a27025b2c65b0cba27064ef84ad13812d8e0f3899b06aa08fa5b0c8b5079e26ec1f883f516c628845128ab3143a24549c185910ab61bdca278b6114312d8e5268a170b2e22d41e789bb07e20fd45108a25156628749c1855b096a1bdc50c97b516c339b445096d313b52d2e31b8484962b123c58a4b47a98a266a40dc64f10352d061f783f5263e13e49b14b3fa32e13b48b94b1587de0fc48c284ed22dd2c161f883f307ea46248c7848f22fd24a64cd8949125120ce25a883295eb075c0ef890093a30fc41fa86cf13a1212e42595ba95c704ccb874add8bb6175c2e883f107ea1b3c368893f1cda24c2203c663080d268e1f883f50d9e1b444d14a3b8b2a164c51d494387e60fd44a1497f86d225fa4efc3f107ea277c7368a2e921b0fc41fa890c95b70fc41fa81330262294a54fc79107e20fd4373970113a31b4452949c187e20fd44e08e6d1389216e1f883f50d9e1b4442d49cfb246266a4d4c3f107ea55f4c178a3b1cda27824c7c3cd1335262606280c3153d241e014801f004a005c492857f126d23e6bcc851690cb071c3c147c387de0fd443287c309d613d4994487f861604a2432c3ef07ea45dc8cc84e7233d2066217848f053e219473b42a1a98e0a822bdc2d91c850a86150842d15b2007c00b809489a30b9c17291a2859f1ca42c542a1934a0b3c1d082a1120e176c01485d70ba20fcc43f88192ba20ef42bd8583057e263c4d989af13361344163855b2eb520662ed86c50052005c40c487f920e176c0148017025621fc3628a6a90ff241c00b8029025629ac16783ef07e61d143a384888e8749f416a92e2859f0a8448383ef059e4bbc4ad885710061d0c43f88f907ea4c041f792ef0052005c09584ef22cd23e61fa930107de4bbc2ed86c50b06139c982487f8052005c98488ab0252459a3a1c3ef25de256c42888bb07ea4c043a184ed26111d0e2ed86c507ea4c041f992f707de4bbc38695fd260e1d0c982884527090b3e483898f059e254c1d4899a89a30fcc1fa92a1253e14bc94a42cf8542241c01483ef002e0fcc26882cf2632256c42b88031c860b94094918a89a300a41f7801707ea4ca44ad88571006390c172812923310b3e15089070bb600a400b82cf09a2273c2c186c5103304a453544d183ea176c01483e507de0fc41f983f505b20b9c172881910fe45dcb8b9155230217ac4ad82bf057a213442a87291cda0cbc3d28a1d1432448c26885f5291a113c3f948198bb600a400b85830d8a04a48d142cf8e460b3c29789ae859f2b6400f83ef002e4cbc4ad88571006390c16682e52542467c47c95df29350a8648380250bae0fcc1fa9201241a0a848e182cf23ca263c4d2826913361ca41d583a9135e26fc4a9852f0b06484a167c90700520fbc00b83f5292a0b3c095819524250a861fa83f324020fbc48385db0052262440c946706ee0afc8e6837923ca525490982a1059d26261f992010c42029c1f891fb0f5e11542479206920f2b6c16185db0bae17441f883f32a6248048fd9207091e26a42568a4d145212942538989120e26dc3b581bb13a24f244d94adb87de0fcc98c83f1261e4c8424789a9095a29345148290845f00e41174a11855e0d0c1a0877114212b6661c8acf8ba21842150c029002e0a82563c1e131192ace32e865b153f270c2568a1695370fbc1f983f5263213b49a94a7f8bc619049f088da810f50cc0434a6f8bea540a535c3ef07ea29669229333234613bc9b84a558ee21d32529c9e91cda290a528ca4f004a0fbc2c1810a949f15dc4224a4d87e20fccc2e4a3d8c9e1212519c57f0e3128a61f883f30e3d27962b988448fa31e3c06287d093c70cdc11e49d380f2077c3c396ae9287250c3948932934727947368a3e92bb39b44ed490d921a39b448d4955aed623fa475c82f2b8d234ea2b85a4916b22d4529879514b122d63c78791149d21fe0148017025121be4c183ef07ea526c4a5807928bd216e4aa8e6d12c921161f983f528c520ce32d95348edf1dbc4ae481b87de0fcc242480d87de0fcc24145758aea1c8a256c67307e20fcc06d84ac8fa707040dc819a8f9f4dbc99784ed26ed1f0e1f783f526de4cbc277919e8edf2494216801f07de005c480809100f61dbc3d5907d09de40323d5c4eb09ce40023b7c3ef07ea402484c84f520f11c8e0b395948e3f19a42524719aac6640238ac2e723991c3e36783672b965bd437346f5af1a0c7a34acc4318aa314cba78c3c8d270e94c3e4625a5b2482c16c92fe8c47004c008818d02e5187e3c185470289186e39e87310f0517cec9f84c68bdf15c427145b9855e0dd205fc6d1017d12660578476834765140d1446b8c4618943c1445782620d6cade443b88361b7440643cb8d3a1b121e2d1a3221e0b548a143b385c20b64984436f86160dd21b5c53b0b110ca66278c4317365f3c62a41778eaa05da193c63309090c8e45d8642859f47c490684ef221d094e06a8252854b468427c937885470c4c36242a1832a04aa14fc03b07f10a4e01d958484e71a4415542638f3a)))) (q (q (ReplayFast.packedGroup 6 0x1afc4dd83ef07e20fcc1fa891b1442263c52384810ac2641431b9373147e12444fa89069237234c47687190e4623ac2ed86bf13760fc41f983f50ace4d2c9b9848f120e28a4c2e89f514821304c808914920f254c2678a3091db0fbc1f9848314551c66469815d13761ac438c89fc91a705d442289bb0ab221bc469857f11da1ac427684f914ae252c4e883f107ea078c56d85a9114a1f74445814d0a060d6c52948ed82ea21bc469857f11d6176c35f89bb07e20fcc1fa88ed26e24d14247852509fa27d44a948ed82ea21bc469857f11d6176c35f89bb11da2474267891a91db15fc2ac83ef07e20fcc2478f91090a18dc4d78491892201cc29988ed13a2295c3c8943112a923b60398787327623b447288a9115e2d1c4d148d391d601cc2ed86bf13760fc41f983f51456161450e87870d621bc446984cf143239b44fa89db142e241c1e886d106b61244b9e48d380e626ec1f883f307ea4d147e3848f142e28a44fa8a251432241c469888d2b9521be0ae83f307ea2572422c15d07e60fd4422886f12ba21bc42288eb13760fbc1f883f5136e1ac45158a4b0afe295c4df930d091e28e45268a291246130452d49bf8d62156427884cf1262290a4dbc86f108a176c35f83ef07e20fcc1fa947d265a247426789b7142e27d450c49b78bb61afc1f783f5265a211443783f307e251f448e84cf137615fc48dc91b1452254a48dc9bb1236254e51c89df146a26dc49e491b87e20fcc1fa8a4d13ea246c4a98a3e923b0fc41f983f5143a28c42bf8a4d145227d4523891d12a71304520486f908a23ac2ed86bf07de0fc41f983f50e46271438c933528fa4cb42978a1d146228a4c80471982ca176c35f89bb0d62275451598430772577c38c892314ae156c437484591d6176c35f89bb07de0fc41f983f512a626fc4e289d70d6225bcc21856326564c44267848f108a290a4ebc3ef07ea4cd4996852f12ce15b4c2149c58bb61afc0ae89bb07de27f44f986b10ac24cd24dfc5db0d7e05744dd83ef07e20fcc1fa87291b9227f44f786b128f9254e0ae83f307ea254c167c2cf13d9254e2ed86bf137600a41f7801707ea254c99686b112de04944a5811722e9254e2ed86bf02ba0fbc1f883f307ea254ca3e89bf0b121ca44f789f713832934514890f921e13044fc49bf87de176c35f895307e60fc4a3e815d137600a400b8571136627042678967024a26fc4a149c187de176c01485d70ba2005c4b28125127e26fe08b917a93670fc41f983f509fa27d44ef8a3912c660fc49e495391d6176c35f815d137600a400b83f107e60fd435884f113fa1ca452584cf148627d451c8125162923ae2ed86bf02ba26ec01483ef002e0fcc1fa88eb262e4c7435884e909e227f4515895322e21ca452584cf14860494498c3f107ea39b44f4857f14ae252c4aa81e315b60d6ca6948eb8bb61afc0ae83f307ea26cc475935709ce254c498895d8af21ca44f649318bb61afc1fa83f311d64d5c273895307e24cec2179359136624c42bf8a1d1416133c28f8a189263176c35f83f311d60fd49ab84e712a613bc1f8933b1f464d641f78585090a18dc03989bb07e20fcc1fa85251cda27d44ae87871262268c52389bf146924c64dd8787138224c44f081e3327652d42d449c193761e1c039815d0da226dc49e8943137f124ca5c993a936f1b444df495d94ae252c4f4879103c6615a475c9b30bb61afc4dd83f107e60fd435886b509e62a6c2768a2b12a64ce42bf895d085e295c14f894b0a4a213427e8e6d12aa1e944f488a5281223aa4d9c029002e0fcc1fa89b309da13e409291889367176c35f8029002e0fcc1fa935709de04948c6495d87e60fd427690ec92a70fbc1f983f526364d54276935a8b4b1e442d2490d87de0fcc1fa931509da4d32411c6d106aa1b9a2bac3f107ea27c473689d6879f1dc43a741b1824a46920aec9bb12ba1e1c1f883f5136e254c2ba89c1143a1ac40ae8e6d14321b3c0d897a3112905764e0895d136e254c2ed83cf121a1afc4dd89db02ba24544d995e9104526ce2ba8a1d13b61b442b08787120e0d6cc0988d7118626ca0aec575143a05742b085930d621e1c1f783f5131227148d289070da2077c1ad8a1511be604a4e2c029003e009400b8111126e077cc2b49c1879e26dc5198953921a254a150c525054126fe1ad9826936f26ec4ae85a713361a4e37981e90d2526cebfb899a92bb0f3c4df49558b52078c4a54917947228a452d48f5907a23d2486c3cf137e0e9c4dd81750bb60f3c35f837700520fbc00b83f50d6204941e392f0908b27d451c43cf879e279452788450ab224344cd83a329422882486c3cf07ea25b4527895e916b0784c3243cf916a0f3c0b1881b121a266a484c793121124364dd87930052007c012801712be24dc2b183a312130d9cbc548d38f1e0fc41fa8ab311661b3c368895d143122d61e78a1d10370fbc1f9857d09050f3e1e7881b07de0fcc51e8a1c9037206c45a899b0ab626ec1f883f52706286473688d313b522d6510881b90360f3e4db8b61135e0f3c2d347ef899e5f6a2d3c5db0bae17444d943cf916a26ec2d387ef149a0f3c32d93830ab6266c4ef88d386aa52421e7c8b50b4e1fbc1e784b50ab6234a1e7ca4d079e26ec9c189df0da25d5c52889628fdf1bdc2c983cf13760fc41f983f52706) (q (ReplayFast.packedGroup 6 0x5c1f883f50d8604a415e98d714d50ef6012801f139e26ea150c1e30f221b44098883082bb066c00f802503c626ec3c8813501ce05741f883f513da25641508a4f0b0627cc2ad85a9114a1f7446c88e9029a044408c87c3139614941df84fd0fa615d428e86d10ed21dc450186e6859f0d9c4cd42a1803e057409881330ae9066e4dd801f13360d9c4dd80250f22007c09a83f107ea2cf445288d92ffa5344097807115b2149428e86c90dd501de2c98076804b04d42d3401f826a251c4dd8791004a007c0738a4d14a2249459e88a511b2077409a8a4f036200a400b812515ba0fbc1f883f529561bac92285251cda2522012c15d126604d44a380e7033600942eb955d04ce266c25686ff054223fc49e84b712525244c11892e854305742ad89428337039c00f8a4f026a066c0d8c1b10ab615a44b341b192d6158c523419b826a26ec0cd89470f2216a459e81e71201066e0d8819b02ba133c4a141b1914a23644dd8135128e1e442ed80290bae174400b83f107ea06c20cdc8a511b204d44dd85db0052175c2e8801707e20fd40cd89470f2206c649f8add024a39b40d889490dcd06c6356837307de0fd44a48992833705744a188a5111626ec36785030352228444885350a6e18740cd84ff09fa2b3c21681350a4a0fd4a63935d241a123c38080a321e9021e01a8086833713f409a83ef07ea1494994401f8052007c0128017126d04d60738029003e009400b8135103624da09ac3f107ea04d4073879d0362066c28f88f88363039ca9989a483370fc41fa81351cda039c4dd819b0afa160424889db122a2bd44af859307a204c41ad898900ef045c03b419b81ce066c40d8a0a8337007c00b80910362039c0ae802907de20344f68915033601ec09282a10f56045c80641b181ce206c0d842a18052005c092876e83371bfc3ce83bd0b02569c0f681650e9e2f440cd41b1826a039c1f883f307ea058c4fa82a0826b039c40d8163026a06c4150ca1712be00a400f8025002e24dc0928117160906c6073881b0922058c4af8159026a28644f28a3b137600a400f8025002e0fc41f984ad30ba129c4e1891501820f4c0ec89370266223a09ad3870921039e150813512de039c0d885db0d7e00a41f780171296049408b8b3f160904d609a82a114ae28cc51542a1854226ec35881b10bb61afc4ec837325b10a8615083f107ea39b416742a187e20fd473689bb0d6204d40d885db0d7e05741f989f7147e1ca4bf38a46826b04d42d083f107ea39b41504135937606c409a85670b4a229446c89950da2604c1aa899a826b04d44dd81b107ea0fcc0ae89fd0e52292c2ad85a5114a236454f85db0d7e0fc41f289e91cda5f9c52143e586b2260a09ac9bb0f2216840738597036205741f783f107e60fd435886b70d6a1abc4ea89fd13a21ca4525855b0b4a2294454888b121a113c09a89e907a21fbc52183e509da14cc985849511650f961fa83f302ba27f43948a2b0362176c35f89bb26be2d044988588826b0fd41f989fd0e52292c1f283f11cda0abc52184cf267a140c94c8409026a557a248c15d07e60fd44f687291439039e24881b10bb61afc0ae89bb07de0fcc1fa85c301ce4c9c9b1936709ce16ac3c3871913de28d439485a51462228c46189068e330fc41f983f513ea14922d5c3f107e60fd44fe8a390e5227d452584cf1485039e24881b102ba26ec1f883f307ea1ac435a890d13fa28e452b8729095a293451484a5149627244918a5b0cb2156c07381e71c5e16aa2e1c1b10bb61afc0ae89bb07e60fd44f68a2b14421ca435885670b0a4daa248c9bb07e20fcc1fa82cf13ea26cc50b95630afe1c8a167c1b102ba26ec014801707e60fd416786b113fa28ac521894b0e5228cc5258125315e25ba167c1b10bb61afc01483ef002e0fd4993936309de139c59f936b024a21bc2bf93888363176c35f89bb11d6211424881b111a60b3c2e184ef11ca15c438c848f136623b43c78787122d23b60ae89bb07e20fcc4768a311286617457a897f135123b62ed89bb0bae17442678a4312ca24fcc22899a8e3313bc014801707e21c62472c8450b8613bc46981b1092223ac2ed86bf02ba00a400b83f107e60fd42c4872913ee27044f7848f0e3304948c245c391a606c424888eb0bb61afc0ae83f107e60fd49a2848f0b86162439489f713de28a4c2e890e8b8726ec38c83f111a6176c35f83f5268a23ac247849103620b3c4d985c2859f05741f983f5059d170e1fa8029002e04948ce89bb0f0e0fc49a2848f1f8e15640ae83ef07e615c447686f10b8614dc44888e5120f2d2cc9d48ed92ce045c4a145c38f0e01cc1f883f302b21bc44b1892510b6259425295cb0cb2170a38cc3f111a6176c35f83f5268a23ac247849102ba26ec1f989fd12de1ca452581590e31234e24889bb0d6225bc1fa83f302ba27f43948a4b02b2211427c84ed0052005c38c812516091c664b7807307e20fcc4d98a39148612b4c2e84a71392248c06083d303b2252c56d888e8363124442285db0d7e00a41f7801707ea1c6446984e70361234e014801707ea4dcc27a812523391c66014801707ea13cc27684f9024a466a248c84511d6176c35f83f107e60fd44698719092207b4abf85bb0ed61294391848f268a139c9a54723b202285a248c8d311da1c6439188eb0bb6) (ReplayFast.packedGroup 6 0x15e423b4149a446090c81e4027804e26c4ab189a0804f266401380c3074253e442388a903d25f544de402781860e8400a85dd0406009c01185d903fe1b9cc239919133226c44d3866301920e0410d8991035a52842ac89a10c9e0524243414b8bc618f20a4c477290625b2061c6e70186061c4d085832bbe5454038819f0222058c4d880150bba080c2ec81ff0ba625c449581e3029606b44c8821b06ae04c40a487d9105a571cc03414b92561b9c06181871342160caef951500e226ac09980c3030e1ad40b189b103c6080c10094b7132e01cc373801507a607fc2c195df2722067c0aa8167022226b40a586f70fb21f743d880c9134e55ec4da865d0f2a22c436486d304dd1ad637380c3030e26842c195df2a2a1ad431b861c8d6b030c37381871342160caef8203040252dc4cb86b502ce26b437b953313621e542c89391002a19741e985dd0bb207fc2e988c50d920d244c886d1300d1ad637380c3030e008c2ec89b50f3664644d0864f0b06121ca0e84768b8703449dc44ad840607fc098813312ea06b44be426f86922642061c94f04de061c06195331341030e48184ad1332170c0ac859303b2030c10181ff0e0226440d686b48e0304c449544ad895a09bc0c389ad0ba2193c4d046b5935604cc49540c3802a030c1e987b1107e64243c989b88ba31e74aa245c38b860e8c4cc45c3840608040c394b70b8627aa2d3c0731e3d144e0398f30895b4ff400a4381a9f250ac13b426f84de080c1008187296e1742137c9b1129e07741018201030e52dc4cb8157095a07fc373826f244a0e044a78015133253e4423883f107a50a47a289a701a21fd4113844d0a2626b4a6d89a08a27157c465426f933225c4a7c826f108d12b61018201030e52dc00a826d03fe26644d88971051a0a3c2e18799243e1c04256821b107e40e44c89429035a09d438c89fb134d09c60398f4e830f25c437389a1030e09c40ba8957137a1fd44cc89970d6a1e34a8d81db0de6055caf48847108215642b887eb107a230c3938185135a13c429b4271937a061c2d389a10dce144c2268187002a09b44cc8997051e253c3c682272ac61c044d3883f0cc6032413898868b4f169c4cc46e7802a09b414645138e461b9c0c38999137a253c4cb83a5040607fc00a89710e52086c4c881ad135609b414780170bba009c2ec85d30f3e558ca7f84e30a2626b426792f48e53005c00a826d0bba17640ff85d324760a3cab197230a251c8e3738187002a09b42ee82030bb207fc2e98999137a25c44a7899713621e341d294f9108620fc3ee94290fea0a341388f45134e27ec39181ad082a26444ce971b12591c8eab28719803a174cb284271a8520054101801d03fe174c100821b132206b413884ad04ea40e44d3965113f509c610181ff002a086c4c881ad135626c42c885dd0bb2174c13895f50d9e601a380c3e129f22d0a373c18702ea255c4de86e70d6b080c0fe8999132e26c43c6951b0de6055c2b58847107e21043f5883511865c0c35a956a8dcf26f40c3817512ae0054136820303fa26644cb878d2a361bcc423883f10821fac41a88c32ad61fd414695e90ab252fc35ac72702220b5c356831d131509be00a83d3040607fc10d826f132206b44d5892b0b2a567a357c26d051d19be2ba8472830f26f41018201072e05940c3894e8baf00ecb0a4187830e0eb44cc42cf8d2e57fc69f4187802a0b3c0c3821b12e10b3e2eb8990830f07fc0fe91ad04064894100921f072e05941cc86ef059e0ddc4cc8971135a253c1a8856503b6061c1f7953d00720b542f494432c1d175e10181ff04020e641cb87712f85140e10d95ee895b07f40ff8201243e090c8de41a5835a149200ac01512e1030606e8296802b00544d884ad034a26142eb899903fe080433582890f32030428185db8bba17642e9892c895b26142eb828b120506964c285d7051600540d2891f0516244449083652822210c46c8799040607fcc978919300606b448541a5930a12b42eb81ff0cd6080414481c90bb612dc4ff820303fe19bc0d68341145a0d2ca088a37034a24ea337c9ff13ba24ec44f88430fba01e422b8a368baf175c14b461dabf6122a2edc0151361175e4c280cf31be171a2d3c3a5132d00564c284ad004617644d080150b4e54cc0f780cf0ca2171c3b594f3279215c423b80ef2bee12122e8c9990b87253c1d189968b5706b429345a79342261400a82968b4b174c30745758ae211da00ac4ad004617640ff8201002a19ac3cf82890376559c2dd857108ee15d49d685b7090915d601185d90f3e16ec2b8847727921a1c22184848a6b174c3084533a19642fc1218fea8a070d8ca7d44ad81b619cc2e344958dfa1d3a167c171059d12463378288889f1e4c07444099bfa379c25a8e0087eb141ca8b43f3b25e5bd428243f184f20a3a1f7c78d2d2a0f721f2c3ab18310f4601a93da877b158c2b685691c510e1687092fb02fe458a167c20304021c241cf41b18a5656620cdc79728a90576a8a8196826b0784a75970e81cf1e641c240298da61fba012d54b08a1007e3c594de802f26ec00f82cf07ea0fcc0ae87290336007c01281e313761e4409a801710b606c4b5a401782ba039cad382990dfe0fd41f98729003e00940f189bb0542005cc1183bd13c2211c2ad88a90b51005e09a85db0052))) (q (ReplayFast.packedGroup 6 0xb7c1708ed4884f0d2c3bd81cd04320d1c0fb82c306be02942cc859b2d260b144a4895f084e1d944b382e105b23f2c79d8f951efa3d641f681012b3617d42f581952d160af41c385891fca1a34792870d0c324fba4b3c2c512cb5a4c7758ef512c713b4773495f86961dec0e68219068e257c162c34b06be02949c996a71e4e3b641628ee092bf3f6c1708eee92ab3d1c4aa8ed492bb038c52f4959904a23824abc687140d25560a38e6892a7254c4aa8ea505b23ab24aac2df05ca3cf24a9cedd1d3e0b6c77049478b3a167c4a3494b85c23b624a4c2cb058e3bd24a3c5fb08550ef60e881cd037e071c1de493d9cc210c47b749319dde0b7c763484b9cc210cc7d841238086048a3a2c5fd0c1d0b3e1bc82ce8e4b1a1c30644238b3a167c211452f9ede3c2c73082432be1136e07187e68973166c2ce893b286a24f476044278b3a167c21e8422877b3d0c73081471d8d0d7e25c83bd06be15643ba876d0b321674213875109b613ac297872508861482392c7251d8d14be26d84e709d61dd41de876d0ab2109c3a884b906be1c9475944db8eea0ef43b68559084e1d4425c969106be136c7b584f50a5d136e25c9691077a0d7c26d87750eda156421387510a5f1c9476044db89720d7cb4896ef2bee396c7d58e8b03a216640df859b02fe038c0778a850ab62a0a213c35f128e12e4b488931084e14bc7b5847b1f323eac24784db1f0914be1de84b90e8a5a442138f5106be1dd40e384f51d8214bc5e8839a8a5f16642cd8d890ab615a45e1442786be251c27584e71096109c009852f1287524c7b7452f89b64efc7cf8fb1091e3e2a213c4eb09ce212c1af89470a5e136c2138ebd1d72123c75b452f89d6139c42583bd09721d141af859b1e9a3d842978e7d03062f0a425c3bd09721d141af8775038e5aacb52839d1e3a3d347598e7d2d86060cc668f2e89730ef42ac87750eda16742cd859f0e9612e4c8a96a50042137c4258fcb09ce3df2425c4e910950ef61af85990b360ef44a1855b0ac230d24a1c59b0b320ef46178567185912e61af89310b32166c4a484b91286251c2478953129625541de85690c9e38924aac5990b3630b42578c049297156c2b08563186a193c61849479296158c4a349439f4e13a44a149478b32166c2cf8c1d0ad2383225cc9490b32166c2cf89550ac615a470684b909622b844a38dd492a7254c27484e71f2a3f6c21b8f7c92ab25241af85990b3a166c4a584b50962309c6168c07099e254c2478fa712873e64b49894292a7254c27989432d263f047c284371ed5254e7e594411f29252e2cc859b0b3e307c2ad8c1c929325247d596931f76250e27b8942929313a47dd4947926215640e881bf0906111c07749439d8e3b5427484f31d823acc22196f0825300440108128909713cc7b5435f86be15640df81c703310d7e1af96931286524c7e0435f928e166c2ad884b195625241af8ce0929316742cd8d0c90970efc4a4435f8f32156c4a383a10b36346c35b835f109525262b3855b1a39251e0e38559037e06724a1c5990b3a166c68784cf1a2d24fe2b38ae4926324c4a4996931f8253642738f6e8abf157c60c855d182124c62ac81c7037e0664498455f8abe15ac6fc493d9f960bac775493b92763b5474f82d51d4524eeb7e8f3b05a63bd2498c59b126224de2b4855b182124ce2ea865292631664b628c12925f15cca79492bacea2bc41d28af285fb0c3c17e492983c21e4cbd54925acd25662491c2eb2271243e37e97848acb15944874127824e11da490c02712f5247e26a93a92c7924760138970923715e40b3939e923305840cc491786ce207248ac0d9005524460f3987c85070e7c0e9828329ad243e0ac94bb2f2a5e5a486d6690eaa6522485d62f081d0d8637e874c86ab1e4c1b083550da25d7a483c8af1142007a404c80914dd1c3e267870e802f005c5b74903802e3bf20b5c01702d5088600b822082c3005c0b04901802e54a247fc01729e923e600b98a691db005cb8648eb802e4e2a474c0172bad239600b957491a7005ca5848cb802e4f92462c0172849177e00b939a8bb7005c9ce402b802e00aa2e9c0170bbd009e00a826d051a176c2ee85d90ba6009c1ab892c8fd710f43074027918a176c06183a1002a09b42e9828f1332009c4a798df03b60f6c421883f105e50a4ae68f451356269c0bc86108c7b0f6c31e88468bb707fc1018991035a26ac2ed89b90fea0da4013894f1332075cc94463d8fd618f2462c203002a086c4c8826d0ba624ac462982b0d92030c4dc83a10e4e2662462c1ff0406005410d8991035a26ac49580c307420d2c4cc89b903c2622a459c0f30d22557a451c1e131c5061e0c38484913f06b41b94865838a219240cc5e3103121fe021887e847f07a411f488fae326542437c31129a919ee35289c6865b07a4196429b8b320a6a118c139046119b61dd867a84a719b4129485b80e63aea422c0731ec920c60398e56905b01cc7d9481b80e63d02406c0731dd11fbe0398e848f8701cc7db47b180e63e5a3d5c0731f511dbe0398fb88e9f01cc7c0472980e63eba06bc01704da005406b434f869e549a393c3672ef91c8e216983c8e331e34bfb47018f0e5e7237bc1d715611b4e1ad95b28d6b193cc3d463d83b6267a1c0c3532be50d863c9980284df0d84bbb41878916) (q (ReplayFast.packedGroup 6 0x40dc933843524c5276e04d964e93b3030c3cd89d791fe1d324eac60513c527460a39166939f08f40b085df03a5272e6a782689393178c2f9c5f311b516fe01a80530b7d271e4d6910a8b7f0214ba987b30b7e595243cc879098d271656a86b115ad270e34f949e9383050c0e949bfa56e0bac8a449bda5e6419c21892ea93771cdc49e42e385c6479a280c16103a513fe45288a11116224427f85010eb626e60d48536936f51cc77f49b583d605940cc49b38386072408749b1918a1d2a4d5c01713291c8e39189aa935f1ccc49849ad85be0b8c90549a79b4a0d4c6b647238e46269c67647238e4612cc68249abafe62a8a4d4c61106ea0dcc2fc98d4934f12dc67849a58bd200f4b4249a38bca17a48d349a18bb6145a4cfc6292fc9267601c8e868ec3185c3b0499b9dfe07e43de4999933215ac2578bbe9333338c5e28d21165a60cc687499785d64c2215ec6a30579265631784768a97152c432499194920f8a4c7c0170aa9166600b85989317123c9eb498991d200ac272816b08c602ca4c2c3c505d60b4c9524983a1b64b8421191da92ff05b40b4c169005525f609c810e92f712f4073497583d6212a4b8d5e713f617ecbbc496f82320d743cc83a9274125b6a4f8629090925ae06b828892cf09e40ad496580d201940e944db806a136a4b1c2d72e811db6021876c92bf036ca0d44578f225ec49e7845692bb0da43744283b1fa1afa052c0a505050aee05282ba88d70294235461f814a187a0a2c0a50289186e052861a92ab0294abb40a9814a02a24a9c0a5143d252e052920e92930294b894947814a644a4a1c0a52bd524f6052993c92770294b8a4931814a5ca2478c0a528c9239605293fa8d470294351484b814a56da083c0a5020d1fde05288e48f730294aa7405d814a01723c1c0a511e11dfe052948a8ef70294a06476d814a4f1a31ec0a52775167e052878283a702940e9459d83b60ea431e4599814a57acb59442786ca5242001c00b000602e210bc6c32ce21afa052c0a50b32524c777412b8b8a1152052c2170bd6167401d812b292602941fc88571006390a052c59f014a5d542138217085e3e2a2ced4931d21166e1b399388b335a1c05244279f62109cb658fb08a47379c56a84b71bf9109e22480a48847537401c961e86bf17d43fb4217928657ec05241d1adaa123cb5d885c8107038c04141c799425d6c65640a5a92602920dfc1e30d9e5ada052c1d1037e03bc10b84231ede3ec42138e61038e3bbc019812b06be02942cd859f1d22038c2918f9f2d8211e42388fd5013602e4b0694dc8a47038c095835f014a167c2628fd508fe5a3c5658fdb091e17a410596c888473ec42138e61038e3bbc09583f70bd6112c20296c90a46082a10bc1c71dde04ac1af80a50b32167c7d884231002085c447859d1ede11fc74894dd1fa916760958e4288473ec40e38eef1cc2109c3dc8423048652cc785442388463e2c02a8033010a148e0718e90884f10b4211884b1f150ef622582c58bf6183210bc1d1037e03ba0e6c2f50421071e0e69451038e0b143b689550b3a166c0e683bd0b32148c10b801309be110c4c9909b084e051c2768eb28edb16742cd81cd077a166429182170026137c22181c70eda109a1dec1cd038e3f6c76384f9042a3dba0e6c1c7058a0ef4b0e81cd0ef61dfc17a834511c51dfe2ce85990a4a3f6c763859b063250d42788fc08eeb004c10944279f963b0427c8f6a877b0b1421341c7a926071cb4882c51f821db4a1e83bc8edb04ac2ce859b1672133c59b41c7858a0c4ca4983bd1d8e39841878f55037e07440e381971d2203bc7d8817d12b914be18083c889731c341e442c9a95a0d22162c21106021dd40e382ef07360c24107877f03a206fc16282130d0e0044c7894ad04d20a240778290858b06fc0e3819706be02943ba876d0b32166cb76424f8b9e1b0a095c2c505925a24a49893105920b1412782c306be029479b8eef09723b1c0ca81010256003c02589471ce63e2c49e852e92630b2412782c306be029425c8f371d8e04040ca8122897312e47ed82eb1ddd0b2616484b9858a093cb9394931e6d0b2616494931fb50b262cc859d059214947aa42c989720b24173896305ce0ba474f824f1db2040416195aa89730b2425c8eeb1f960b9c7a844b9899a5a44b4984b88d8b008413442c5858a109e0e381d1039a06fc362424f8586093c166949304223bba127c2990586109c12782111e51093e16281d1039a06fc0e3824f0d8b524c7a1424f884e5a24088829906be093c052442785320b141af80a5084e1b147529689049f093c49d46c586be02940ca96d6884f524c7aa42c5858a0b261618210858b0b14a498930858b0b241a581cd0ef60b145e8834485930b0c4af86c5020255b44af86c502020b24161835f014a109c77a82dd1dc20654095804b12c9109e17082471cd10b26161835f014a109c4af82c91dea0b74a6a8ee08593109c4af86c502020b2416182e105b23c5c7ac835f014a0654ab6812b1cd2012c7be84312be11b164a4894b1e75109ea498eef06961dec0e68427068a1a7c16182d90d8a0d7c05287471ea9109e162893085930d2c161835f014a109c4a9895f0e8e0b2416f82c72df23a8a164c34b084e254c1af80a512be1d1c1618e9f05925be476c495f92be3bd41718e9e92bf) (ReplayFast.packedGroup 6 0x1cca4bed51501de013c4be88e8986b01ac51f852b18430dcc190837505da0c0418182c32de6579c61a828b044e27ec0ad9669184114a61ba82ed06020c0c16196f306e628fc0358c5d0a521b74c51828b03d60f5c2fe8b8298bb579c1909565186b5fb490393672122464494d85e92e8200cc64f4c1b964201fc6214b9d9a06336cad78cfc947f57ec1ba82ed06e62e74035976d05161a1c242815b147e1a24440828b2a42353c0d6847703e627ea51fc28b173a1a1c242815b09160dcc1eb80eb01da01c41a595e7147e1bce2ac818d0de6074a5cec06b0516306c1e482ed06e62e7429395210359306e07580ed00d60d2c1458b9d06ea0dcc17683d70a5205040d681d32cd206344fd95e919d6336c67c975919f914a6c338528973b01c41a5828b06ea0dcc176892518211bce0978bd917ad01ae03584430de52d1ea8a8c35090d2ace6918b2d1a4261145e243ef973a0ee42ac83ee8de7579c03586f306962f5c3438c1b123a0a2c341868b0c122acc1e38afb130a0f6c36488472ef622a469097d51a512ace1b98d8707ae0dd41818b9d1566063423c893b2a3e2d1a379c06b08860dd4176837305161bcc492c92503591bceaf3891d0d061a2c30486f3078e261461cc6c9185d30d60ad839e985f2c9466d87271a011bce60d951506ea0ee40f58303069606642ac81bf07df52446918d2119a21ac437983ee983757ec0354bd799c6339c590959d19d129aebad8a6b1642045c5dc4a6baeb6337c59096b119d101ae1ba82ed18361824035843d06e60f5c3458683123a54546c38bd730b224ec19b8a6a97af361ca8a8373123a0a2ca8f81ad14560acc3b889ed17ae25b45e78a4697af361c1b98a2b0d920d2c5928cdb2efa3402035c28b1836112cb3495e70c120bb448e837307ae06b4617806b14560acc3b889ed2a2a24ec523896d1a062f5c67e856b177930be14596690856089c0ad8c2186e654546c3956514561dc45234c1b8d0e0d2c038837308921104af395991822122c2ac81bf29222f6459681331a1d06fe6718cdf19ce06fc5904c11964a33ec0998be097c702bc0154be1964a228c66d4bd9a922228c5964bd799fa528466d46218c422d3c1b28b6897ab16e41b94bd383de03ba2aac41b083a15525e7d5630a492f360e080b30bbd2e9e1eb85df0056074c0848348973b54549cf4b938262228a4e0c05d138124de49b8df30ac6304a5c8c38928ba0f1c1e182f712352e366468b1718de321c5c3c36707612e0ea11951512c92dfe00c842a96fb24f435f4733878e06842c545ef836217bc7364689aac614aa340c3d70d121a04324873296f341c483084f91ffd2ddec6d837296eb0d1c1a482ef06e92dce21a89c88703086c1c04b6f878e0f24157839e8b730d1c2dc834896db650414f4a3585ea28d25b5cb0f190a0d9c633497f92fe0f1a5b3c5cf0d7d2d9623b854309152d8ec51837496c361a49034b4b886a2d0a5a3c3730a8a28aa5a1c5eb04865dfa5a0d4a511c12ce62ed8b38967f177c1b94b398bbe2b7251fc8810b1121e6b6a848f10f118861b483631b21029e31080a691030f241e382ed147d029e053848f11025b5259bc94314b12c56c508c708c47188c9a34b0587ae174c4f686a3305514be15797c730460d04297839a8717144452c42658dba1492130d095048e48220b4c20107160dd413282af130a1dc44f6839b04c205a2580cd4f2edd2bd6056802a94771b740a0834705de06b21b0c58706c216321c6d61b08e10e2e13283d7071a0e2c51d4acb959601fc5ba8b71103a2d42578c3d702821b740e983950b3d28e60d699492b3109961eb8265015218c451c4ae5801e547a56ec5f90dbd2b6e4958b0095b31e6c3a64acf927a1a8c18e4acb9b16039c6e04ab383d60ee405449c78886120a4d6c9c7135a0b848cb4ab1815a5d7254fc6c92d712a6e24585712d512a164f6834894df14442cf4a6b930a0f1a523c3c9148e0f1a52dc1eb078d26be50389af0c19295e498860c94a752ccae949cf8bfa25944e74a518f1e1baa527c5e70bd6624c90d46c1927a1b02526c6b7295d292e15783c68b3316642cf49e193c24172524c5fb328d26161ea859f0efb1dec4c241cb8efa072c28d4a418c6a240a311c433213915163b88a40871f0e3c2a28622948f0bb41cf4a43a2a24b6427c92b888d711ac328438d8c620e32520c63513d928fe3849782947b121424584610b11193632689ec9477074c51cc3390b3d0e361c68264946f250ca414a35873e0f1a519c45f277127fe39a89fe8e671ccc518c9ed0b3d28be3b883890689029615780a4945b47848e282d7220128ae1a3834905da0dd2514c77f0479289e19b859e930b1c0c2e946d9944e1b642e943c5878a2614bff9216944b13e487e4a21896e364a488c1e712221d6cb3949e39aba278c6d9493f8ab624fa50fc1e314cd157e2af975a943b005cc1c4a198a765aa250bc4ef09f243da50ac9431417041ca414a03a15e42ec27690b493ff1d042cf49fd8b6207c24fcd5ad2d5127de2c6836b090927ce4f984f5318527ce95f84f925cd27c6279915693df13e427b932e93db1b6c36b85d28aab005c0b5855493d718bc2cf49e984ba174a4f2c7330e7e167a4dec9bd13ca418c217906093cb10cc21a92e893c70d6c5ac49e1a58210d496b49dfa55e413421a92aa93bb)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5e041a385f93152149c299842d08862c143bf861500762f3c25c93da817f1a1c0e78211012a01ac14593b52066085c5c986830cea037429980bf0e1a190c45b88bf27621f1442a800102ea0f041bb88e52c1e17e43998611088662a2399c53320660a2c3bf84850076056c4ee944c817f1a1c0e78211012a01ac14593b5206648bc10b8b930d121a2c34180dd07921b040ba95632aca000405f87c7315210b422188570efe624c14f4217972601ac0e78211012a1a2434586830d0e0a2c61a87330bfa2e0ca8a81d503de07ac1e483c111ca1bfc36b86dd067a085c4cc47339b0e30e41a3409585165484038868b0d061a1c0358b930462187404a83d70e665e04a9987350e8e160c49240958ab21a1cafd8485172601c414580950892579c5264231972608c2399c0eb01da01c40e783c90786558c42581390de655b44da46898112260c12282411c8d073e03581cf0b472c0c6298c430f260a2c61d836707ba210c41f88d9285264bc62597b1187e5e04210c2192cd23d144fd8c488703312cbc08c3e839f01ac14581cf07025184afd822d0c2252cc4fd85f9245e0ff45c98983084202fc6c3834688431a2c49894610d06579ca99876516fa2e4418d40bf817e168a1c0cb9307010e3e21991e887030e3c1c081cf1a9e1a1c21098d92bd215c40f784852fea03ba210c06b039e0e041c7852b0d0e5e24af3905925aa4af421a8a3e871f0e040e78d4f0d0e01ac14595210c3a12141c7978103e627ec5c9976d08ee15c42bb85790e650d464bc8ce706a233121c7c1cf07021a1c30e8485012b1564145952101da01c46a7868b0d0601ac5c9976d12361a242938a4d2a6615c41e3847707aa27ec21089712e22143404a838f10c929365268bd90b4632dc22b8b2092372e4c14595e717b248cc65b821b19290e060e7806b05162e4c48d838107ae296cb3485fd170627ec0f797ed1596415252dc28b00d60e04bc08c2f1a021b3c67d491b972601c4a90823187025e0460841cf839e110cafd94610c121a2c3418687058601ac48e828b0cea2e4c1188b050c2a476c970905907df00cc132c5e52c8e0832118cb93088657eca3093b53151073e0358231039e09941f74355a0f2238482342658c122474341828b0d162c1430a83d7085a2e4c1aa96692a3e112c066891b2a6609943c1491b8516246c5e9852486ab1a1c33a835520661dfc2f18641093f22fc42a88db12b6405a1f7c609123a1a0c035828b0d16073c58283d707de30e43c143ef839e0f5c118860900d60a2c1f797812fbe296c5c143ef97260e2e66d8d01164a0ec467d435585ea361c1a041cf986a0a2c9da82310c121a1c035891d0cea03745c9838b077e54cc47f83ef06aa23c40de81cf3242260a1aac5a30d92240c24f8b7306aa2fe25b9caab29425ae459043ef8a4a2dca1c5cb93186a0a2c118868700d60fbc1c5851f0b462f5cbc4975a87171a0c1f7817905164ed43048687123a112c51a96f7061a084ca138485002226ac1c588f0946b2e4cc5443ef97260a2c9da8609085a1a2c3418687123a19d406e8b73087a27ec1f782132a2a1214008815b13562f3c51a43ef93f62e4c48e828b0cea03749179033130614945be85a12bd2558c2b8989309960f1c43b83ef1172174c9f493eb056e0c6cb6f826708ee49925b9c44b25aa4af4c5492e120b22dcc109848d001e10aa61ac28b0701260e0448e4b04863b6a3bfd439209d08c634382c300d6247414580dd2a421124b43808b011a2e4c3bf82310056026c4c1477f8d0e01ac22495e72d0e01c414580dd0efe1874242855902b630d495e92e121b649a438687470076624cc4a4c3597b22f5a48dd7812cd24f8cbef8e6d05ee0f1c48d986e98430d9c5354b939726339c1b18b3097270d941b48b209557339ca508d2094d7310c6298b030762312a4bfc16112fd29366738b31172633123bfcc470703325c66d8d0119760e045924325ac42083205fc0bf064a28fa1aac35503d2530c5e48aab1769168e67183559932313c6608d2104360d5205fc0bf0b461dfc2578cdd1a122aac65e477f99b233d45558cb88d03086411c852981121dfa035c06b06e90c96bad98dc80d701acc6f891d06e61a041eb82ed06020c0c19296f30a52293436e88f113fe23fcaf4852a949b149c3cd837307ae0d2c48e8449088623fc2cf86d7124a07bc49784dd12f9249657d8998838f15642bb81c708522494671986317892496bad8a4d177110a66738bc90b3a346a192c5292bce2bec035879b0e1a0d2c48e828b06ea0dccb7982c331be0c0c18082ed07ae1a0449289990ee223fc37d87350dfa10a44fd832509160dccafd8d87296628aa192d7ed08de46449039365064a4d3a214d6690bf65fec21449998e96167c2ac86c9037e5dec3bdd4911a4114a603583bf06e90fbe2e685d50dbe1dea05fc0e7196e339c62180bf192901ae035828b0a520fbc1e483c707aa2664af495e70f3e15c41b985270dba628cb348e6d0d06547c00d8144933301ac295852906e60fbc1e482ed00d60d2c14589250e671ccc5eb8ab314d6039cbac95c329ee26646854bd9a9222f645968131198128fe66c949119e10fbe2948a3f0696558c1ba8bd706060fba399ccf719b256bc67845298a520dcc1eb8375147e01ac1458c21186a57a40f7879f0a4e1b74c518b830cce) (ReplayFast.packedGroup 6 0x6c45dc856b074e331c13b8cd904360dcc4b886dd02821bda13bcb210c122e4c6738a9f130906c65c9808904ee336460d8ce303d61e2c59081e305163254673855d131a4f5465b8cdf07ae050449d97112c8a06c213bc1eb011201ac1d0891d12fa20841b9837507ae0504280854481131a2c343806b07420ac45c9808915f60d3c2ac949104ee3624399c6ad0be71bfc56c434f87421d443a986ff0d5a62346b0408985626464343806b074202244c181e1069e3484c4686ad0ea6160c67e434fa922039c2ac97ed0c3a231a158c08900d60ac40b4868903e601fc3cc836312c252440738181095e2f2c5de8bbf29ee5702158cb9303d602240358733069e33c403f82b0869f14142f9806a81131a2c343806b074224745c9808911fe1d4456c85590d5a09dea488b2d158e3482044c06b04ee02243444277972601ac1d0891d069e25e4304868b0d0601ac48e82771a460dcc1d286dd130a33421a7cb9300d60e8448e8979069d26661b180e6880f039c690421b83c60a2c64a806b07421e2ca0583af074e071c4528ca1198e33743ee89fb2e3659a45088cb6838f078c25784072ed2337c450821b038d260e5968b23164e12bc07345f3874252442ac88c72bbe4e440e285f28e670e845968733292205942ac95de8463326c6898d09179208c468d4971972606fa410cb2119c6078c67387910516325403583a1123a25f4abc8cdd04363d1441088a912e2537a10dc21904365e0465b497d9642338c0f18ce71726337c36796728cc71dcc3a8414d997e0532044cb932822211c45481e90f32022213bcb930516348464c8b2d069e1e4c0f0957907c6341441f8663019250a413b821904365e046604979a92225c62ac88ea924b07ac0e980eb0a8915760f1816719c2157400f88a51237236438046f7851632545908ce700d61bdc1d388a1198e50a42dc82192cd23d144fd8cdc8fcb358408b870117951cce59983a5163d1a26bf48d228be707ac1d0807101d6074c0b382b129221564b4e819f02222582158cb2d0562348a280c1eb01d6022c04685008b472f041d68d148a8b361ca8a80ef032e24ec065852f823e048401545058f261e346944421879a2ca458c8b31164e2ccc59585950d9e1e4c33186f130390d3e1458d2119322cb4687834f0f26078436783e3108620fc44588d92852141450784051e8a27ec68243dd9ae22bba1a7cd21165a343c3c981e1026654aa158c3ab075a1e341d28cad178a25840e78cd084630324099807683e72ccc1d68aee839f0444adc41c7a8523d120b4ccf7075a2eea0abc3ab07522f2a044cb3d2faa2f2a035c08900d6168a09ec6cf0f2659ec1ee406b81120d2c6218c53069e20fca1481c7106a210c46c879300d60dcc1ba992f18961bac0a086dd035a1d6c2dc829905e231041c1815502ae5d22066d0192a624182044c13d011201ac14586751726413434392b5019a51848e88243245652cc22192b0819b41344ef92ab006a178ca26885111764fa49f580cc827b01c4044806b051619d406e8b9321aa1a1ca9096872bf64ad411891d12556178c242804102b64984b2193e8819b49840ad92ac812b025412382452359025680c82412059022604494b30112353c0b4806b012a48fc6a780952c920dcc1ba891d0a56149caf481ef035a0ac417898d901de03344749645009e17bc1fe409586ea0dcc48e8d8713da2dda044c169012a2474145821901124ed419b88f111fe01ac1ba828b2a3e003c10980cd0036006410c8089276a1a2c341891d16fa62f409281eb2a2a273a04ac1f302d20254a30844b1b0e5454107806b04265d1c009821106125184343834b06e62ddc51d82b30d921dc42978ad900d61494a4195e925e21084054c4f909e24bb204ac06b02d202540f98609123a0dcc05486dd035a39b4478801730dd02a60b481f313f601ac04a81cf08860dcc09e80a889733ffc88d824322050d3e3c983dc81531a2c34186872a2a361c1ba8373069601ac48e828b0a4a57a40f780ef01960d3c08882f106160d24364877107362b64054854508422f3ca878470884330bc2b8838108421c9c66f8cc717721f94670442196522bbc58f87e516550e066738b31179260c4694434f83de03bc065804f00560ac418e897d16fa1744c7f42178ee229020f9c6090d0e10b40b4806b051619d406e843d2cd208b40f982110426003c1b98a3b25f241ac98392ef0856178c24685f283e710f41459669039f05a4035923e82d30a2c07680eb0d061a2ca90816903e6073cb1b83730a4e1b740d681411cda074c2a5986e839f05a4343806b05160374b438b01039d07ce0b4828b2a4203ac07697550bf607cc11382172c6e5de428681d306e65db4c7588f10b721534c8c8172842f0a2cbaa822702b65a1c343806b01ba073e0e7837482d35a1c34586830d0e03ac076806b051603743048449011602341b9837502d2073e161926b21c6479498380a1084502fe67e988519b502560448e4d04863b7a035c1cf012a30f4621806b160607841ae83db108620fca1481c718a61e4c1a780bf0701071e1458421187502fe3c9835d03c264d41ed4095851601ac0e78095042e02fc25c951f019a361c5c982110d121a0c343951501de24ec0f783c90782239437f86c9067a071c5a344b9923a361c5c982110d161a0c343828b2066)) (q (ReplayFast.packedGroup 6 0xd5c6624105820a042221fd3d9087e39b2580d7310baa02d21a9c54b06a52bc6315847495972d4c5ad84b516b127ae4ef895a8c5718ac4f54ac798e231f425d8c7a956723b475a44df8a76137a54fc619136d0a4e149829e84d7129c25295ad037607241354a7f940e63c4131865293f727ec0ad4a5ba93251ec9c6971e82d305a466c41cb83960a2a518c3d71461294e97d90f102fa464a526d0f902fa467a525d8df0c352906a418a58947f63c43294a218a4a4f8c0bd8e6c943317343074a1192e61afa507ca131b320d8cc7046db8db61b744f6845d085527eead693c293cf0c7c525831a904f4644877817d25f10c8e191882693c727dc24549dfa7e252324eec4851432122a4e7c575091526e62739370936b4bbca9891e4935b06f40cb498da64254c4903498391da12aa4becc15181a12d460946218c422c2a4bcc2af07361dc42dc4975837228aa4b8c013292d24eeb1593d88c9b1934c6f89e4925f281401b90c68b030b9ca98405f8cc2010c04785811272017a26dc43509b5020e21a80828e1f1e4c387492986ce24a2150c35b054108860618220918f075c46349258bca1352411c7931045032e06580ee84470d9c111466f8c6619ba2a2c7030a8924063c88b3c91d70bccb7c47898c9200a437385d28a530864294405983be016210fc789043d1f9e01a87e691d3186453f48c782664fda443c78f29c510ee21d959890e3030c475484b957228846cb4821ae6a31ea40fccfd153a336c67c84b701cd1f961b48abc8fb30b94173915a838f071c673478b9a0233f454e8cfb19f2079c25b98708e672e4ca0f46f7a65e4ccc27b91768aeb15d424240a7a3d646bc8f491ed014e46fa337c0b10cdd1b664d695ec8d132d94242460394a61842300c019284517be1b283631701168e3c386028b036084480442188424ffc970456b928614622aec9e713c5042608481d28a8b0adc1cc453790324b3a27dce872aaa4faa210d2bd21b64b8496785e300761904aaa8e8687bb030c47443ab8756317c1d683a318c10eae5d78b9f17410e066ff983118250dee0f18b5086a7041c0a2434f8ace15a460c42fbafd62cc4c168ce685632cb4690836719c50a2e36c859e834332cc0d08ca084ef09dc596415782ae6044674427796422cccbe78aee84eb1e6c3a8424da47a478c1219066844f1a2467141f380920bea0e7c66b0c010596057847081932f5cbad8ab2811307cc5904077879225d41e1406b88ae090caf7402980520224621806b160601dc62a879b01922e6c1d183a9188230f433697c731be06dc0e18af11842314a064c089188601dc62a9847189e0324c918c528193022403b8c5531be611c627879b1886078401483d7108e20fc4549429056204cc62586dd0b3e1bf4b968c4c80ef00a40448c43051630ec03583a107560eb41d28c3d173631040f5816530460abc3b387730e121c1c1cb8c4d299609340ad8af12b7251dc425822718960444b0e8559025e31242678275103e1f74442970f09f60d2c35683168053022461f828b18760f4c621806b160607841a9813104ee57a4af3879f039e31544978581189a2e6c1d18077022e3104064970f31be31243ec88e513f6221c28680291895073e0f781310112310c1a981e100d60eac1d6878d074a30f45cd83e31882210c3ee81cf2e1d09de0448c3f160604c4621835303c2313c3cc9411108e20fca14827705625ff45cd42b18516022461d806b3232312413a8e6f049a0dec43842778112313c61f8b0318860d4c0448c4318aa504442388a903c25f52118c7910d6e607c59e421b927a1b0a0e3cbc9075a34a20d8c3a319ad06861d68bb2811302240d881a12a66336a0d0c28b0362325459080892bce57a4345868300d633a45c98ce70f0e071c5dc81d7074e331c10d8cd92c92306c4c693d5196e337c36e8141034216e42c596692a3e006c2f7421b83ae1e1c28f97d919bd071eab18cda83630224af395e90ab21a2c341868700d60e8448e81b1125e16045c9821b1a9e149c0e381e1046201fc13b8793311a0f8c4b086ad1086211c56c87dd107a1bbc0a881a9022e13c429b8bc284ef358448188e484630e8467a8cc90e6662320e3c3a107ba1ccc0e3421b923a01ac1d086872bce57a42c0868b125e0f3414588ff087a147c56c89fb0d5a071c0f0988d0461071e57798ef166106c6044806b07422e4c28281b1038e05a40f9807f03c225841f1811110861f7440588d902a2092c124812f040a08641c097d70fca1ba437586ad0d922f5418f41c781122e4c0d885052bd215640f7868b00d6558ca7f8b2503c20f8c42188470fba236441e81c719ee34a468e807f0dd21bac4b081510eb613c44dc41c783c20f8c42188d907420e940e3807f12c2044410d8165032d086e3808cd4838f1c0467a41b18a0a579c035828b087a147c4fd81b103e6168c1c081e1326d06c628295632e4610840f083e310862364680988d325e1ac468a40898d161a1c03583a1123a02245908ce3036233a410d8cd918362e4c6738791038e53445dc41c7811206c46748ce3123a01ac1d086870d16086c67387910516325466c8b21131a32dc1eb81e318362e4c9ea8cdf0282646466e81c706ea249466d81c30b061874c8d421b9642078c47f8b9319ce1d4456c87912bc506c60448ce316421a2c341806b123a) (q (ReplayFast.packedGroup 6 0xa223e8c3bd0c25177e03c81df0fa1163ebc3851a84df09b4146406b8bbe09bc01482fb20b2246496a892710fe0bec43382050d0e4b842f298a920b200cc0148675154e298c549879100d6078c54a858f08725664c068aa08b1f10b495e844b07f2659c428858f24d1249e59680791545246617d905904de228e0148a8b25aa21fe07190da901312dc68442e785ce4aba137c2fb04de0814433426f85f609bc43f8b0284df0bec137887f18a109be17d85df085a21fc6298c3d189e078c306981b295a17ec91992c9114609bcc3888089147313cbc984c11d6a2a2a43fd4ad3151219e10891da90270a34067991a8f5b09f4c27478ba5b20b548eb4751973635d462446f3963601e454946aba0be198691c91e08c3b23b42e14605819e0a322efc2fb0bbd0aa69ec93970a2a145c3029786846f0aa411b9669047204fcca345dfa0b215961c081b48a93033c6f04077851a033c6c3807687670ecc8f282dd242d14068e38157102612b64df91d08943476c95882e725c5041608282be88e318ac23985490942074a223c8ed0949017eb43805e887f2cf46bb83a71b71017e02f842787b20a365a3828c866b32cc65083351635017e02f83e5812e0e0601486128693050473681d309c614fc2a484828673122c242854113290cd6c188bb2837f56b4085412f8baa194206bcdc12922362a05fc4cf0ac9017eafd844100be035c014828d06ea04bc14782c30cd656b4330842d0d1624f40df996306621afc2b98471017d0cc613186be837f00a4146834b2b5a06fc014881e837f0dd41798029051a5bcc1a58373051e182437385d311e6566416180290dce1a2c21686bf11fe1d442ac858314d626d40df8d89084e3582147c029279905ae0c389e2825f1a1c06bc05f052e03ac076808b2de621fc06b95fb06e60dd417983f1051e5bcc061816b011a022c07680eb069601c4c78860d13da574c5d3812f0162096c2428866846b2a6c242416b8c522334c6f8b1881af0a5c075828f01ae606c14440d786e60a3c11a860c80bf017c1ba406387022dc202fc05f06e6018c22093cd2b3102b627c920a80bf018c14680ad0d061a2c3048449088e0dcc031897100be4f242da81b9037605ac1598a5b1481017e05684412b5a1a1c22380630696017c245878a80bf02b422095ad0d061a2c3048449088e0dcc03189710cc21b9c1a5816b0662017c06b86d713da25b43c543318d0e1b9c19888f10dae2902198c60911fe26ac00b84850b09088615789850ee227b412e9849092105ae373833704fe0cd4a5498bd130a27fc0c683c682cb4434c5840bf817e263206bc9710cc21b9c02194a905e2177c06b990c817f02fca989201242a47ec40c90c6817f47c498c90e9098a4cc2059c64f052d02b614b806386ea02fc05683a1011a022c07680eb06960dcc0318141087e0cc40e9810717c5018e1b980bf011a022c07680eb00521104147826d2b5a005403193c302ca26bc0e9406380520a3c1b980ad05da02cc046808b01da03ac0318445091605ac11095330a4905ae2bf852480c702cc05680bf00520a3c046808b01d6018c1dd98df28ea0a244ea89ff0c39018e014828f04da00541b9830305da0e8407680eb069601c41108063123105960b58164817f02fc1ba433180e2009c4bb8927095a228a05fc0ad00520d2c18180bf051e0efc1368015011a022c076891901d611241d0807100c7018c37940bf86e602b417683a10166023404580ed01d600a4198828f04422d9422493dd017d0cc61b980ad05da03ac046808b01da00a414782210892637c1b980ad05da03ac22084a7074202cc046808b00520d2c038959906620fc49ee83390ab2121ca518d9914260d2409788a2867302cc01480eb08820dccacc808b011a02b4c6f8331051e09b400a82c301da03741f281d30672177c4ff809b21f2484c211937487cb63c4558433180520a3c136801506e60e8407680eb069601c45e6828903a62754585848718210886136801516b60f1c4bf825b167e074a056c3750a02030c059808d011603b4075802901ba11041a582c307ca00ac04d80ad0162074c253833104420dcc0a086ab022201c43d68b6516551eb629287ac96cb57ec24247ada6ca481c21190ee8a0303ac06187ad0a0200a41478373135f0cd4c6f828892c31e4c4b04867b0122f82059c9af0166219c1ba8629077e16da433c9af005202cc147826d002a1404046808b01da03ac1b98375179a0c0c1df8867123121c699382d5251502ce4d78029018621c428080b306e60ce452588cc8167023404580c301da03ac4d782210c7a00ac4388161016611f431380290ca526be4d7833096b709b400a83c712fe0e7c0e98773066a0a224d7c029135d0cc6046808b01da03ac3d680c306e60dd419883e531551eb604680eb01da0dd41f28373024a62f401498df0f592cae5958d9930b61e5c70043af875e35345ed83ad1aa121fe04682210c7a21fa5a3c029051d0f9631e810506390ebe1f28d9d075e2fd21f2c3a907c9238694188e125d92cf65f88bfc965736644b08a1296331cdc3958a30961727fc4bf4af5a7561d52198c331020a2bd40e94193896e33720c6c193031a074a257cd1f095e341a582c16b0aad26bec78873f935e1cfc32845538e5e24c21abc0170aa50b961728e4282ef05dcb344109ac5a) (ReplayFast.packedGroup 6 0x122c2b8814513250cd600286b52ac61e7c3418427072a2df416180990792013c19a4395800a122c09e85b1090a19d43418427051a14cc6a785270aea296cad680db083e51d4bbc850d03a60e5414d4575891608d42ba95e1051114ce2d0842d0a3e14cc535461f8a12187a48cc42f20052046c62909a8e9b313c0738c42827f2f1453a84b7177d01be09f806e8e4f10bc84346958c320992037c0d900dd14164f9914b13e2456a004c90f2d510016002852b001110869f083f8873f038c545435190220a7a160ccfd19f212dc54e425d98866214627423183ce077452f4005800a04f44b28524800b109c343813d087a1824345868300520014109961d0022004c0168525051a257c12e96f704620a240e4894b103e122c24280b5132508c61d086870d161a0c01486e70582568c24288f10d9208c4521425d851a1a1c21386090d161a0c21680290dce0e7c144881f038606ec2458339032e15641a888f105160e7457d870d0e9a1b2430a825d0d5a3584a558d88873f00a437382c1090a207a1a8c0290dce0e7c2c68a3d0515097695593db256908c64258523065a5dea002c4270d0e04f421e86090d161a0c21680290dce19d411883a1051a257c29280050e1a23fc478828b0d92185412e877f123200d40209016800b1a1c1d0868b0d0600a45eb832d0a0a0f8c42388a9000a313cbea8c54800b0e845eb850500520cb41f1884311b204f4292828d04da19d4819877f06a2178c5ce8421056e4fa445b88bf2762215400283f888430e8421380290dce0b0424085590e022aaa160c633016226ac145425d98a6310c3938b02846304f429286870c121a2c21680290dce19d4118870d11fe1d341a886ad18a6310cc818a8a84635e0421386870d161a0c33a8b7d0462249c34a4231884e2df414680290dce0c7c18b81010d460b042e9870704ba56d457d86750d7e10844938c53187a313c1188b9a924f0d44bf786aa88431afc01486e70ba610844c28a3d0d92340c67e96731a012466819877f0fcb178cb72944c8a671dfc819922f0a66178ca98892716d915ae52485d3120615aa37ac4f120ad1b6e82f82eb1ff9163e4a184dc8a0314041b187e48a03299c1b28a70893f17bc5a942cb893e0b841659014893f412c1639028887f49e48e982d52585108618b9613063d0ebeacc858e873f182401486e711fe005c2c44359ac4208221a8d0330efe190c2f1849e85ef24ac56d8b5f07462d3215bd1bb243a090c81b42b597e210fa09ec13d00121a1c53f42178036246209ec13d06b2184a09ec009051a0bdc09e8009084224743998439084e51843cf86830c1216f4cb1947b03aa06e4a6c8351073e0e8410b89ff0d923404bbd8cda842f0f241e389e70636261415b82b5042e1b7c05a8516873f0d44004879f123a275c2109461027a0024a6c8351063e1e7ca3d8733075d0d4609e80290e661ab454e8d013206336a09ec009051a04f417bc78b052d04f6210800904c60fecc85891d0e660a34213843928c200a43cf86830c1216f4cb18b7d03aa06dc23c833507420f241e38985042e0bdc3b881112dbe59641cf89a104f2088409e8cbf06a21414c98435186a2310a09ecb31164204f4594421793ce0c6c37a82b7042e2b7219ad8890a020cd2250ca9d188e01e459244218012112c14687330f160a5c25086db164a108462346db8b7a06ec0dc81b70f3e51ec34187330bf60a3448e8427085a098c242857116fa1b6c144949f146a250c1e489352c3a2962531c79307e524d6161859a8db71a0c2fd939700da1b6c1a288f1130a18ac49a4a35a93e1ee4a3a43af875e4ac24e4d5cf052d2656146878b819e2f4a250d963052d115e3c5927a87670ecc2504351852e1a1c146826d146a09e41a88456926b1a8c385425f84be0a22496d23104864762004c009052e002430685fb303652b43098eb50e66112c96a9461146a5e4a004c68700111d4634382968843416403c8a9c80130024309800906b300a40da873320b108de39190908213313c3a88c5080d7045c805400980d6518422585fb0c1a01aca30844b0bf61014b0e842d00121a2c3418109082a0d6449a842118a6313c6258791046d108624686750e66416497092bd00f227221accb25090a1174496893d166d0426341868b005201aca30844b0bf6084c008800f2c3a10b421583590212313c5818a8b189212dc49a435980525184109801100121b7447887330672207a084c0290cea0d64084905925c24af403c88e9084249a44ca949e86b32cb45988a63164e2c7425b835925a902ee59695c9165d01ae035897f0e660a3482c92e124d24b5413680ba901334844048aa68b37476ca9892bc80d701ac51a8c53189e2c0c625859b1885228ead6828c846f2c0c629873307e501ae035897f114608da1a9c35303a5228e136873308af4164970926925aa02eea3590da80d710b403582c3146a5e046298c4f160630fc3c8962d017623ec22b92e123b62374a0188a9324a228c6284b1989560364a8f4b0ba4ce511486c4aa19262174a54dc8e3152b27b41a34a918ce6296a512ca25216d296e06d8288942729845488367151926feaa385d2935f0a24146499580521b9c2ea86d5130a09a24bfc279051925de03c8ad092cb5e04471492781c6405a48cc01902e6259243fc00f1f91219e1468297019e)))) (q (q (ReplayFast.packedGroup 6 0x542bb95fb00521504a808484802b57ec01484830916189c32880eb2bf6109c241848b0252118c07680290dfa0a34136801502c2184c4b989a7011a1d5c505854e82c31da452b4129914657ec241848b2d5203ac01489a70519034e21380d2824b5db450c8476821700ecb66954881a703b4075863d008657ec014828d04da005408598df0702022c015812502c2523c4e0828901a6240c058812911990586136801511fa18b405888cd13da04a630d8482824b0a34136801500860584092410b851a09b400a80ed01d618f402188a32bf61214094810b2eda1a243fb410b808657ec109805f02160b0c21684490e66166a1bdc2a92a861452094c02914321194045802a821757ec07680eb0052042c213876d032a120c24586270e7d042e45195fb01da03ac0618129084e042a0c5c42f2a61042e31e876d0fee059c0c5810a83d307a46cb81e116e107a60f4837a8cc71dac3314b37812e04f2595c6b1303e5f5215dc59f06660aea16bc2d72e852ca634387510422084c00896cf05de2334b3881c3036e648256dc583033d043e0e1810e84730cdc11c4489a8ea1222419d8cb1b1220cc56d4b278976362258ec63104cd0f760f5819d023e04841ee4a4d963a57145264b1da2ce438c0bf930495c32b845dd4af5982a12ec6094ae189762f1a3f6c7ed005503262b380c882bb07ac0ae470f8d621c3a105d0cf1fe6082c8634407880e339a05dc02901750ede1db8ce895bf25cc36143dd832a0f740c8442b835a574c21547a195be36ca3a0c7410f4121968a692cb09e24b1a2a6c0af0a9a21924c3c993224209040b2456d930e4f8a2b4d7ef2e9632ca2b3c56d0ad2159c5e54a4f949e4cda2b6cd230ada2f1256fcda5096a36da2a6c54d08e92b6e66e8bbf07463332513c281144d15169de8544834310c48be415782ae0682569d5f913992b4693a930525424dd4909936f059f1864167454fabb251d413487050a9d15162a285d2865b181407742bd865a0af2555c32d1556077c55d410f8392043c48a441f930a107a55ac68b0c552aae19682bd16b12aa655c949115a12a9e6708ce92a262ee2551ccb7292233023efc07904961f7c0a84a9780763f9a53fcd232dba2aa253bc415088d287e56f84b71c150af60f38a1e85730ae415e41938326338a349ca9715462a645548693154d29c67108af294d7627c5a941cb920629ac0e54a53860a53324d0c3730009018e1a780631b2d0bde17b8079134126ce984930109e2459a4d3c725295a17dc144496d851226cc4b54417882e260a055c0ab13051eb602598888c5b17544b6438f8f5a269a12fc38f2ec5034e069825e850f18b41434a238dce00a451140a587ae0292485c3e9121525b62e6896c91670b5c45942cf859a0b3a521c43530a928ce20c8a328fb3541c37e95932d9d1eb61b39760883310644384231846216a20c0c51b0306060485546258f5a167a1c2c38514a5146e8a492b302fe4352272d381258512b68eb953125711256680890916490ba628d84e481cf2c840738b2c85c72bd45484107b0de137427181ad04fe041a118c1e304610b763ce857309290a1e1438de085b7173c36b982a85b30ba416c82db05c6440a16dc2dd05b64452174c4ad0fb24784174910085cf0b9c31282dd05c2478a173c62505ce475a16cc2df05b20b848b6493fa0be413c276905689a324fc2689801221d26868428a77156a0e8c5444997a85e5324144493fa2ce265c8f240d98eaa59a406c438594860e122b0d19f26ee13c49b7418f927e15820c4c103134101760c7818900b929be009979e86a7142c284835294d71a9428a4871922a12aa1eac87123d90ae61ea82b8946700ac48a8a3294b706ec9e44a498f3a53ca07ac0f5149210bc21a8e50949303d47bf8e54837f10f40df422395722b541118acc8cf31b3c33c426b9dee09aa521c181030642ca51ec72b0e6e295a4a3c72b0e6e251a2edc1210bb60642195c13106551586573856115c1285e26e8a589373250c4dc4a13806a00fc7fc4a0389c21f3c18e49f3832221fa4f8ca8506e5279e1978f0281b3129c25280d93175065e0e181bb032d245606a891493af2b4c9bf8dc2879f1da41e741918322062c0e949bf8bf2186a4dcd49d0a7a29bc3e749aba3da490412190768cf31e3c33c8a5092cb090c81d45ab9b0a36cc1d18c32872716ac1b9410583a60e4c082467d8cfa22d24a5c965129626aa3e7c94329111b1636287ce935747bc8fb4965a43244448f942c993da0b22362c96509e61b124b2c9b926650e66b3b986f07320e5c35297a8834b06941b9495fa3ee42041219246929713cc2739210926b00ec8614715926a252c168871492974a941669216926b4c2494282d523c91b1627493288bdf050436e83531cd9127e2f78da506d2127a210c4210c810e4631883910d8a254a2abc0170aad24ae0ca94a292531854132492799b6039c67e45759406285cc5a90ea8aa72a3c25e8c7a8a67154c30845018f7226fa1c7c501071e406a280c42f086a407220fc10112910ec666d8b25177a340cc228d00872b004c51b425384a62dfa1c5cc6518e231fc586851f076231e2002c68700090cd62808a12800b1ccc19a8029027a00141c585272f0206d466d8b251a0224a465d438b8a3e0e2a19ac335000a58743cf86b50d06109c5be82130026) (ReplayFast.packedGroup 6 0x315ca4e86f90e95055eaaa85d682ab5854aaa84d482a32c6c0f18151195e5facc3884c1096a2a4c6528ca701a21b3c0f1879127aa0fcc3758071080a2374ab2987f115201cc4a08caa82a32c6c3c880291526653c61e41439526328c03e8c3c827f0664181819c8253067c5268072824b1e6c39586490cfe26ec550408d811a0552052c15929c901ce57780a5178a01cc0928bb913322e6a092ca75014a050c5e24073814a2f140398125025101ce0528073025302945e281e300522f1c3ca85ad115a21245dc8b9b018f0d8c1f1407380522f1c5e28073096a2ef45df813f01a2156c9ca8bc2814b031c53a8b9b00f22ee41b181e1014a2f0409981510fba210c1f187931791031e5dc80a5178200a45e3879717360d8c45a884311b264bc5e440a5979202945e3879f018e2eec28f95cf14ea077c0398155129e4f242da8bb9037206f42ac879306ce0f8c421884111b2230c5de82630ae204a45e58bc30d921c6435885190b3e2edcc9d8943028a1c1c31b802130ee273a094cbb906ce04a2052c0a51779055628f8415128a296c25540a5814a2ed43688bb906ce22d442188d9018e2eec28f812984c6604c5e540a597720d9c45a88411186211c439883d108622140638bbb0a3e5f34c73814127b2101420d841d177e1334b848a752b9e07bc3b3879d09462f2c2ac8bbd0ae22f0cc3798730e3252ec2158bb3176e055405240eda12e13e480340c7818e03b40948bca81db03b45e384bf14ea54cc5de40ed81da2efc5de857d329608b435a412997721e4c0f0836707c6246c42140c78252031c53a412980522f1c5dc80e986ce19f2063cbb90117077c03d879306ce06bc07440738cb2022c5dd8bc900e6031c5e380290cd219ac53a8bbf17620314577807b03be504c3e587c90fba222ca1486d32f7a239c5da8bc104325e041a5844f1771031e5e480730cb22bbc5dc81e106ce066a039cbc901162eec3c0876b0cb225444a68073024a03b45e28bbf0cd219cc5e38bb1097e1e3c1e98a75177a07bcae794f32a66149c2b8855917962f0c35886f12d7e087c36686d10d9618e431d8bb50fe605043d7971102aa04a446e88d5107a50a4a888ed708aa031ca7e41299792022c0928bc5177603b45df8669178e2ef425f8a752a662f2c35883a515dd03b625984b10251022e3b5865915de022c0768bbf0b2e2f240ab8bc70f1e0dec5e5839d14ea573c28f81e7178215640d58bc30ae22ef21d2c95d173506ae36786f1099e572c444888b112622c40d594ba873b2bbc04580ed177e2f240ab8bc70bbe2e6a1bdcaef01162ef42be81e682af2ef4577808b03ce15c45e1857d15de079c2ac8bc917961ac43788bb9179600a453a81df0cd619943b983672cca168c36883a1074a055c5da8bb7055e5cea0f3cbc915de022c3b585b51772147c5c38bc081db0234076408b97922f140458bc70cd20e745df408b83c6196441b8bbb011629d426081e706f5022e0f18029178e2f245cd836907c2118c5df80d1082a54145de987f1786156c04544638f2a12d4a77888687c32f0407698c930e103b65e085950cb219a43398bc717620f4c0768bc50f2a0f842608bbd14ea03445778bc917361b3c1b4992f2d720fcc46e88d5080a2234457987f2b9614c45e143e1978e2f243678aef2ed622945cd88d906d22942076caef0cd22f1c5e08bc90f1e0f8453a80d117360da41f9840501da129a1f0c78f329e2e6a046c41501190dee5778bbf0ce62ec43348bc70f1e5164bb541e783ce0f84a09837b15dd0f863e688a72ed62bba1cec02914ea1e44a97837b80f22e6a076cbc9093a2bbc0468bc1170e2ee2046c76b0ef2147c557408b88b62f0c339815b08be113457781e301a219a45e38795129e537c45088910a722edc1bd808d011603b43f6437b88b62f0c2268669178e1e5457781e329be22844488539176e22b4424867302b61dcca8a839d07420f845dc412597762b8425e8124827f2f145de837b08b62f0c09f8bc70f2a130453a8eb502f22bbc2028bc103c6537c26784fe86f72f142e18a75028713045e3813f978a00a453a84bd15de00a409f8bbb178a050c014813f0cd22f145dd8bbd173610f4252845b17862f241b4855b29222ee20a1cb9b02862f04c9398e717922ec42818bb482872e6c0148a7517921e44ca74129978e04960148a7480472c742cf4015802a11041c04015805252b4c0d8129024a008c00a95fb0052017c43392e125aa436c95e92c913f614da094c015005228fa092c015317d03ae0148a0e81a7568c31240238052008a00ac029002a008e2248612802b57ec0148427002a008c24298f10e4a606c2fc861b0ca1008e45181292d5204941bd802912e60234011808b31e211dc0108989084e03b4075849903a6050c00a80d308c611943968739303628c2232d5fb14b1118e45181292d5204941bd802912e60234011808b31e211dc010898901a657ec24140238bb2008c23b4125805204921bdc8a3025200a44b998f108ee008427188a302525aa4075837b051904a600a81290a82118c29d851708ca14522a0c0150aee57ec0148a07090904a609480150aee109cafd80ed01d600a42a084850b6e17542ec8a19141602340458b0488cb00a430989730fea11922a0c0150a7615dc06995fb005225cc241c6bf14b111960468b388253)) (q (ReplayFast.packedGroup 6 0x1114048409f96222c4c58b8aed017e2c2204ec033007a401a042d1a3010a463406091a70c7245ec8cb84630bc614c480888db10ae1f1cb1d90ba810b021421e85d6810b03048d3863922f6465c2f18463230a14c480888db10ae1f1c3dd884d0f4a015401a8ed31d9e42ec071808328924fcc7498085226e027404f81d712ce449c12287e32811030685d82d9018214c4808863922f6465c071821300220e7c8ad83c3226e25fcad4912704da09142df43c384de08a21cfc0c1042214c4808919701c60b6431c917b006a0d2c17793c11652020489b8379014214a43f342d98a62404431c917b073e10b4218885f23090306298863922f6465c23191150bd64044060915b048e58cc16c82c7010242ec07181472f1e449c89b8279133d0306808839f0c7245ec8cb84630bd60f0c893805304860304ba94639873e14c480885d7085a10e48cb918500aa192433286cb0786449c85d80e332aa1ecc3d286388d97192429890110bae10e48c28055085a0e7ca30911513460304a02467d888604f2332c5d7088614c409e46498a62175c221813d0a624044a30911504860f0c89345d7873e184a227c0a3005e038c0959772873f113c2989011005242ec1cf9196889f14c4808844f22b6091c88a867d232e1a1c8d385312022113c8ad8245224e19d42f184630c921992227d1970d0e469c2989011005219d41e191270486445485d802f01c6175c89b946104260844482917b00220b0c17785e309b6113c231944d0102002c2e285c92e71175e298901121761a1c8d3802f232e19d430c85d7089e45ea33ed46122f50f0e2989011051a09b413c83c3226e1a1c8cb91a728d642ea1e1c67d06ee14c48088ed104da09e414091370d9602041bc916d0932469cb448297222a00cc4d183c30586511485d43c381ba0f0c3869895217519f61468279226e42ec2fe853120221c9433e91a68d970cbc739801b12a61a2ca5645d78a624044a3680e3289251ac3de826d0d96445402685d68d974ec41bb80a10a62404401786190486108c89382c30bfa279c040966904ae0a748c283e903f1175eb7085d706f245b233ed46d232d19ce55a98f08ccb25fc89b4463886a14c480844138826118a324c61908261082298c5312d0e4452298c0150a62192424695fb22f617ac0209197230a56b4217952107f2277c893464980be1922328c9dd278519261d391a72bf645ec8cb9755230a10bc02085eb07f221349d88649224e54840308e9b04da44dcb9990ba8c93456c12095f08c770b1c0404639885a506421c918d2daa4612316c0e32efd189636a8a1c897b0e14039440f99fa2a7425e8cea825721643d28055091e04ac2074343afbe545c1a145df83f658622ecd687000913962ec84e525cd17662ec92dd09da4afa2ecd38109d24aea144c297051a19ac14445d7842a5b9c17780808b8304944a3446b8f021dac3bc867f08d516b6296986e894f10cc4324287894a0a1c25345a3a0be0b54821455b805252b454d454f92ca48822a0c2cd2a6114e601c8efe8a5317044db4151996232b40a88ca88a3300a45654257800e014412b826d284508e63b887690a5208e2281c76906660ae21b2c79306ca59f21cac395276513fe291884b06ca2082260c613010f52cc00240818102021c949414781c62d2a040c4c1245213fc8258053028e473c121803301024a7421985192522140c04287b30f6a1e943fd96d5252e520495497a521a5140e27f904b0a064a7228cc4ff20964a7421984c12452051c8e785031685021e260922909fe412c0298147239e090c94e8087252217ac21a97530a07038c8694087810210e4cbc40818a06451c94e84c12452051c8e7824300a6021c29c84c12452014c0a391cf0486451c94e8519252e434c07180808a3313049148147239e090c94e847b0a3114e6260922900a6051c8e78243228e4a7429c8087a52210d42f58087023258ca29cc3fd08864a9229bc68710bd14c622080968a3311e486992a9254e038c2f2933e81030fac01e81f5014626743de87bf0f8a1e8c3da88010101145e00a82968a2b10d414f44c18982140e82584ff802a4f34952435186a25cca260c5fd0e4a4aa486984c10519133e3e293f2893b1a0c438448388f60ff2231c3f9017a21420a3c483099e434cb43904b093a4aa423192810bc6051cb0e9146828f051c041929c899f5a1c82590d3093a4aa402a8053252648a4b3484c184da4a74a35897f24bd12fe00a93cc8947014c521449d88c64a04b43961d2096451c0a38b03048a48a424cc5fd0e49118e1088301250e0c1c8a3846321a605f41d3849902ba01ca24cc75108c708442318483a5224a94232c4430d1d118e183914706024a1c869817d25525a1c82592a508c610c422a929288c7178c46d88570f8e3a4c94e44558bf610f4308444f8bc610d421043a7802a1d4205ec0a1102a1f0445d960f017a0e9c26a441d843e1afa1dad61106f2205c41d83b488370fe446d8a96882700fc01d90ba87e7028cafe95552a910f8688091d309de47621e9c9152a090e962f1810a873b1da452a437b86ea5f1c1b94251802a094429241c5838a26b21acc7390e5a295a10fc7390e5a24f455041e7af92285a0dec41300aa016c81741afa13605941219120835700a4a59819d812e00120cdc07b151d06662f2835882b3) (q (ReplayFast.packedGroup 6 0xc1c0058045054a51848bc4135809a110c1ff4045808a002c1838135303652b4b14917908361d4209ac30700160114343846522f1011622a84bf060e0114070c3ed086a0682022c30700160c2404285e708aa0c0417780e1026a011424987512171124ea56981b2172106e0848866826b0b0c09a82678ea20966343810931be095ea568866826b12fc04285e70836213c43b885311a221343d2885b07ee0d2c807914522d63b348c1919501c607ec348805501060964a56860d224a17e412b948d2812197c09a8d87315904d60999195201e038c2f3841b109e21dc13381350cf22af2133c4cb2bba2ba212cc34b0cea00a44ec84c70996271424985a103c6122c292855909fa10442f896b90d761c5c388890681c3115425f86132966106c42687a50d0e460c8928e712811011634390b880170c2418380850bc2002c38e825904ce00ec0228643117e21541fc842d0c2203842fd8029012e0fb407c81a087db246480340458cea0c24183808504b2099c01d85e1008a0fe4070c42d0c25011633a8309060e0214005871d04b2099c01d85e1109a21443d288bb017a19142e2968704b20c24183808509da0fdc022830105de25cc30686130bf610b417480e1225e44cc7fd805506bf1044155c4fd1e19099e022830705860c24042800b05de42a412c90b301ee429c058863307ee1c742f086370aea194485b82ab0c8622fc42a80f91fce3c54ad6826685570c1c184808504b2011431b83f70586002c17790a901ee429c155848b0aea14ec735867530361dd428c42ab85de011418080b884b3518418382ab08aa0114184808500160c0417782c304b20ba6a3a815b0bfe27e2155c30728c245da05cd3ab0bfe51d2022c309060e0214005871d0bc20bbca3080450b921a4432290a9227e44f445f80a31c5e00ec3e2885501720fe42599140808b0c1c184808500161c742f082ef058601141f382ab216244fc8c3918b01ee44c4174884d10ae21443e388bb0c8a171425f8213200a004407180032c9d0ba628a84bf20090aae02283e7060e0c24042800b0e3a51842f086172bfa22fc45d885505d212fc20d842d05550ba6afe88bf10aa1f1404285e131ca42dc14f8e2f007612cc7434045860e0c24042800b0e3a51842f090af22e245cc71793c5091e22fc8b787c52c76011480042ab85de0c1c30894b30bda172c0fb81fb222d096689e912d01ef1c742f0861909aa22dc9d8882501ed03e621a88da81ef1a4412c40e1a26a13cc896400b80be0c1c18080e122ba42b4005912b014218647ff802f06120214177913b0d2207ec2f080f727625ccc13680f92236095c8af84390d1d095e1f4835e81f34ec418083071d520bbc89d81fd0bfa191c12b83ed276a52b4b3482392a3e4594301868b0d0623c400d84431286005c17440f78f7a51248b140e186020c1c856800b22563ffc184808501421784070400b86020c1c8568fff061202142f0800b28c24574a3a91610146038626d916280170c0418383770016037ea30915c80170c0418390ad1ffe0c2404282ef22761a447538eab0bc20b0c1fb84f30016106cab9843108aa457a005c84d10ae20943e382ab001603dc00180f92a92037c07087f08a37123c30b890a8a3315d40a284e30a071a2c4b9450189f241fa04ec09d221600c481043d787ae1b743c1444f80aa113a26bd3b30022004c58042cf8bca0b3a160d88f00520b021f6c3ed0bbd10662f193ea818f078406340a58ac6029200ec01d083104163bb8104888b177422243918ece0e4216cc79d05b112be3bc850280cb019450d42bd9556168415e40cb802a032a022c44100890426014810886930f5c1a444718ef211c20b5c9cf02d508863358220820f0f5c08344758c3e28da237c73b0a6510862f1842088c7030c2804419801e1062082c6a7020911162e78624887717ecc7c43918ee60e421ecd0bf2be2435a195c66904350b6637e986c854300e413242518d66101a100c04b274502ae23a80ab08dd06fe0eb81d903b6299a0b0c297021318a408481ef002a118a084c0152a7e111415088cd04a205843148549037e042410086370c1a184c4b994ad0bf20ef4c8d82d91496506457d83730fb2361ca8a97c708761374ae9883305e226ca150c1090279094608481bf2a7e080409e88cd0c9a0dca0b0c16102120db409e41619b0e0a34314820104f20dd454a41098c52194c305953302c20a3406784af040218343098973082e04220dfc6290ca5060604a8c7482c30a340b094750c1609f41ec86290ca6183430989bf138d0586305828d07b21bfc0b0879d14ad058600a8d872a2a12bc1468afb04b6182c37f827904fa033c1ec8629040218dc1bd855b0ca61834b1481610c2610f44b98a5704a22a5430d89e5082e1494c2c8785037e521c26b82991196146c0c08111009248bc19585291abe14646d882a11b6d14a61f188430fba02ecb87813119850cae29483e3119e210c3af865b105e23643758d6d06562e02294c5190f4214a46ae84b51ab514a6c1d97c08a372bec294851b15e62f945fd82a117f914a661b8beb18620a8457e451bb0ca233c421865b105e308c57c97c117d106060c0851b21ba05f48ab44af83d600543148463a99603ba222c6290b6e54fc395873712621c921cfc687147d0b66a0c861c81835eb42574091808e) (ReplayFast.packedGroup 6 0x4594269856307fa11e48b4434980e2037ca5984b881bf0a2c06f43078bc60d42145d167051612fc7ff428b86920c1c88181ab22d6178c85688db10ae1f1c8b180e309b65124003912b148625fc145911a872f01c409e4307840a00d403881ab22d6178c8b18435289a214445d83070cea1a0c34595f1048e12e48a4802327d244aa011c4271d3609e400c823900450e3e4ec85f31395086e213821a860f06ac8b59163086a00d4a26884d276257c41028071060e06ac8b584b9052209b413c912b2e6642b21bcc4f301090d2621a916286470c1c8a4824713a2298218ac5fb0872183a183d16301ba0e0400a8fff085a0c1c88181ab22d617949bd911b061300a4a564307870200547ff842d01ba06ac8b5946122ba178c46d88570f8e42b4a24912b12fe446c02998550517091404f91488357458c856828b22ba0e9c7ff843501c60a2c0d591491ffe45743438309051a09b42df830686131a1c1228307a95a446a145d5fb1ffe63d421c915f0516518485691630d0e50648b0844f0e4a17f425c428babf60a2a141c4270b820a0a145c42d1ffe14dc8af843322c506aec7a81ab013e440a0d5d15d085a1d44084912b01ba256c42b87c70a7242b20acc4270ee21dcc37d86f90e5e174c10d94b30bf6149c4d4851d035661bc0ac868f0629098e213864f04c61e7c50686fd121e118429388f905150c06334843b0e3d0bbe489970e85b70e3c5358b80837f06fcc3a8a70858b11e426b41578bc6055c9f4429d936e0a744cd42578c321082103c1ff11a619ac16d81ce80c301840fec015294d04d6882911d097e090c800407f8016085203ed94300fa01fc534409f8016084201fc0290369002e04f800b007e128204fc0292d0e0bbc0fe804db1e252b404f400b801600fcb43830106120134103813520e213e48304135ad0e0c241838301001600fc09a804d04ae0b14191820720820de484d839919950c8e10382c309f21a44079903b06f24e947f742c5807e0134103800b2d0e0c24162832309f213dc83e4323a10213d485042c584ae00fc026820700165a1c1848307064642047fb909b058a42340be85e301461e9c08587bd0f8e21644608e77083212c484b432384ae00fc02682072d0e002c184830709f2426c1629075023a3fba12bc30904ae5a1c851800b007e01341038500809b095cb43804d007e0c241838b45236d013601f8b4506125a1c180804d060e2de2152c32106e5013609a803f2d0e002c161804d054a1c7427c8b451fde05f41da84f7207641f4162811d20e90a96026842d001600fcb438309060e3fdc0be8b452102104c82085e309ea042c85080a3058a4232026c3092d0e0c1c026909a826b00fcb43800b05de0c2409a8b45010213e48234135807e2d14191800b006204d41778309010200fc1809283054a05f4868432380160bbc18484f901010b1629d93aa826b0bbc1848081007e095c00592a3026a13e494742a58e3a17848688155023a496c05c9288809b013401f93b2838b41b423c9064823b185c05194472aaa1e9a07ac37728e901163eb87c7023a3a64006403f808a17ec308804508720c1c184830108aa55cc0228439061203d418082570bf61154b43800b05de0c1c0fe89d90916121401f85ff0a8a527c5049751036e16f42c4403f93b210b433a81c502ea0dcc19098e5058a4ccc01f8a25054a513484f80e310710b1627c928d09264cc41918962838b00a41d582f7213e13e483d40f5858a0112054c4c721c5027e6c389f0808b5184b43825706020bbc1a483bd008a10b46a796490c22071435a879f0916121407a857112620e5c3854045808a146418383090602002c12b83bd069602a404f844509160c1c18483010016095c0548175090a27dc56c86f90835111628c82570a3e122c242964908371dd405a409f815205d420d809f09161214b248f0c883714844ec89e2815315d40be80a925e1027e24589d9022e00a42b88175013e106c5cc8b5d171202fc5c7441b837e106c5ab8b5516be539c36788ef1129106e1b286cf14da2e2c3589902808b146412b83bd005208141a581c52ac61ad42458571008a147c20d8bad013e2e845d58baf0e1e2ea220dc44515fe30a45439875083511162228a5f14f22a24540870f150511162228bf717fe274c57944459c420d94c8186cf0d6230aa022c029040a0d2c6048ba318161ac437488df101e011412541c58a3207f4183830905de0c0412b83bd0a5627643048525091612142228589038a0dcc73686dd0a621a94478453183fa19cc2e9444588c211142e94519860e0c2417796870a3114a633d8a588a33112cb2483732b32180c09c8a4089274cc438e93328827178c20943bd8926184ca56968706e628ec29283bc898f43f438e90fa872f0ba41cb449386925a1c12b830105de07f4c7889730c1a606ca5686130896122cc3d85af0ae20dcc5428a310392517420b8235072d0d2612b8349015e121220dc1330fbd0d260e182570692173c2ea8689095619a43064349ad0e095c24584850a86070c0fe89830d121734308844b31e20c04b5482ef277a0dcc3ba81c3036e05cc1a48bce87ff158427b84eb26e1076e0ed966087db1bdc4f784f526ed023e00a808e84af2ca43a898df0052095a022ca5d14f5002e022800b2d0e518434387d08343637c433400b8612))))) (q (q (q (ReplayFast.packedGroup 6 0x1f0c097885b0b2e164402880b7183e046c0be8d5329ba09c4187880c816f11e409780b72a0a105406884a513ea1b9c34e88ec816f216c2ca85910dc901462c985950ae201440468c25022e2e12028c5970b26307408b8b7a808b011402880919c661ca2028c5970b2616542c88f9308f215e42bf83fb148a383470c945b07a6575453b404587960b0c0ba87ef10b600dc097819f061e0be41dc880d0a2607d4079846508fa158423d886d0f621f1c1f580a3001a02dc022805101ba20c4048872888fb1fbc3e1848729ba51d440096350b4d11962cb85950b2233f467c8ceb011a33ea1e5c17510b61ca41e5882d2bee20c423e88990f4a1194116874e88fb04bc2c985910ade1c34275847c879704bc7198f9308f215e42c18437079615fc2cb85930b2a164470689f51c3116eea1e880c88fb0f2c3d544658b2e1654cad412f8fde1dbc097882d0b7613cc100c5dd108904be3b7812f0f86177c3d5872908ca2034100884509f2216c081847d0f6205ec26f85130a0e0b543a79531086310b4218447d8b2e11f2100c5df0f560b1410087b088cb1dbc39485f109f2119442245f18ede04bc3e185df0f561ca42f0859710b6040c2f782710e3a38bc3d8817b09be144c28382d101ee0ba42d345ef82065cba100c5971cee21b440187c70bbe1eac01c88ab29ba58e4100885a8bbf13b442284f110b617763b2872884030b0c0ba820088fb39dc43688030bc2399a097c76f025e177442285e7085a1fbcc2887b10bbe11f4279882c8bbf179c21698510f62189c27687ab0ca61954304879b0f1219fc26345dd825e110c394456188f6114c3d842dd898e1704a4e85090a7a106a097c5dd108a1dbc279882d0bbe216c2b087ef0ede179c27698510e521eac16e8687025e10c43a7412fac06141ccb0812e886310c41f2883085bb1dbc27687ab0b221a1c32b89330e92527416e8cfc8ac315843d845df8bba1dbc27c88448bbb1dbc2ee960710591776cbc85bb89ee216a2b0c76f0ac2120c42245618c4e13cc416847d0d0e194a1a2c7630b26069c0d987590b221c840c1856f113a226c3e3880310a622f400097a512b6366c32141058ee204141a245359a9e592406186bf3122087a18cca530e760c62237d04f2be2405a1c8d76523ed098e13186c68257028c095415f8ee6057c9dc436d887a110c0d5844900090d960f283648657002c1b642d383d60aee00a832c84eb147cae7415982b210e405982d304ea15642c1874708f21cb439c85990e3e0aec18586ad00e600a41a58827037e0cac0c9c19315310caec46877a85a7193c2e8427584ea0c1456f82bb8d06098a13ac66304c60c2c094426395be086e3cd821a82b365e46a786110c2614d433385f90f36087c20d872f0251049e1c382ba816715f43ce85dd0f3a15f42b085bb037206dc05985b50c9e54cc37393ad090e0044093826302b211bc13a412786561bb4ab4812681670b4c2be80b32a661b9c3ce85610c9e1d2c4d885b50b7617f43b281bb06e6518414483910635177622185b485a71584a9986e70afa1e743278753294626c42dd85fd12e9020651685dd010a0b4c04045dd85aa248a213c5e5084d1586a998296816715f43ce81630ac20f0437f874b2a6602ca2b0d5330afa02cc3a944278bc247821ffc3ff0ac2021427491988657109c19545db884e19ca02ec42700b90e562138394843f109c10f441d884e1072092c42702490d66213835881a7109c06943dd884e0f7215dc4270575175e2138a26883f109c20f4353884e0d4a2e8c4271479172e21385da8b83109c3e745bf884e27ca2dbc4270bdd16be2138a028b3f109c4dc4191884e064223ac42708e916662138a568ad7109c2b5458f884e163a237c42708dd0e46213839088e3109c238455b884e28da10bc427042d15262138af0831b109c0c64545884e18aa29bc42716f914ce2138ace8a63109c4ff4521884e1b0228cc4270b3114062138a28828b109c0a244db884e255226bc4271291131e21389428973109c49e44a1884e24c2249c42711e1118e21386a288c3109c47b444f884e1e0a222c4270c79106e213859e83a7109c0e94419884e2852209c4270f361bf449843bd951a318c2598c66876f592435f437989ea0de21dac2e10109015e0f08056873359dc2e8950f036301cc0d883b686a31dc43be43498cd61ee430489e908c50c8e5a8807918c90c760eb97b68633109c52b872f14a50b360f181d718250ab635e85d2853b0b349f6428b863a002c18c4287ab5a056c14341ab8cd256b458c40df92ee31ea001c28b22ba42b400195fb1ffd000e8b1828b22ba000c116915e8007038c06f9103035645ac00197a5048e452403884b900720a7489582ad13164582156c5fd055a527a14ec05507d2038c0d5916b01be440c00197a5048e4524a6e82c300e212e401c861928da51ac14e837704da279c89d42ad884e17f413c8ef704721c0c478860c800701c40d5916b01be440c01c828b22ba17943fc8801104a1f148b180e31c924fcca24800322c2001c8958349085a110ca0284b9064617f413c949f276a3bdc3468321065e0ddc156913a869320043e281ab22d6458ca24912b01be440c9f980070bca00e4724916101c6000c74987f910fa0a2c8ae8349280a459c219915f0bf6527c346964105164574afc960109fa) (ReplayFast.packedGroup 6 0x502411a84fd0a4903e62f18ffd11b6215c4018037295a4462042c0830cea145a041d0ab04ea3ff421a80e301060f0c894408384ea3ff4071843507ee020c8808b4312b6051c88c8857229217f43e385410b02267489c80851386453a041c2751ffa038c21a83f712fe04f41089119000a014c125914d050e17d443c914f28ea056cb54826d02e21c2417e860d010a12842f3878501f22db4041884d0b421e94402841128e204dcaee82ef0f4109d61f2844922a9051e16982cd2252051c102914b006a0b6c8ac944d10ae200c13a8e4285b7051c4ab87490a090b364bf911904860b34169d14b086a4542166d5f12295051e8a5803500e2051c33a80290d0e001434586830dce45642fe9151008a10d430a8420828f452ca5691512232051c8554283892625ca13ad101010a17a404089930a0a09d40bd914e84eb1ae44c985ad123d09c604c8084849717ec3f54249807600d40208fe88183030413886da8183405cb8e8ff880eb030403a423f850610d439341e592fe2dba003c0e30bca5cdca028801000e133a0efc1e503be2c820f0c4b705b506a6292813c818f04f42218004811b06d47f8407b82665f42031c2d3052d015e60b806300f600a453e8af703be015c6078ba500f254743ee88432cc22fd203dcc1500c6305c02b8c0f0d9e294446f884917ea018c45a8af680c70c4c60b4057982e2fd402b836715ed015e60b80571802018c6098bf5103a25ec57a802914f9018e60b8bf50f26018c5f386dd0282015c6008af703c20d9c1f18843107e1f744058835011a00a43cf8a7d00f6022cad284b303523034334841b0dde2e941248219035a16e414c8bed30120e0a046c0570c25018e02b8af7182e1b44600835b00c6305452888df109222d45fa4063982e018c3c98bf480c7305c01484a914f9015e60b80c714fa015c6098bf515ee0d9c48b823f292212dc60a8c0d082a1c7c031808d17cd018e20a86690dba39b449b80630a8e1e6c20d408d818e29f402b8c1317ea305c57b9923108623641b394910262208c27b993280af031c60b8bf51c421e4c57b836707c6210c3ee82cd011a5f3402b8be6811b092c04697548497031c5fa8c1715ee0d9c3c982cd04ea5f840dc8e2107c6210c405842d174a08b41258249040a0864002837506e60b0c36e85b91456602406642cd818e2bdc53e8079174909d65fa80c7182e2bdc1b38a7d011a3034b4c8c14818f00a460a8af7018e09d43b58179068a25f213acba5018e00a413a897d02f21dcc32c8c1715ee304c1668c150f1e0da41da85a90ab22fd41a798f70d5a233c31b874a876b2bdc60b88ad1092648c5fa40c7982e00a460a878f15ee0ed4609976b115a21240638ba4876b2bdc0148c15068b147c9ee8c19068a2fd21a7c1e106ce619442388a918260d3ca6f434583c2305c1b3986510862364358895d1749031e0638bf486272bdc1b48ba4861f5a1c09e42338bea08ca17cc2ed113d0b7e88784f9242d0a8e20d80170a91072e2ea81ca853b00ccc4c4283a64e4c4c219908084fb11d42ad8145131e14242a5427185be0ed210dc62326c9085610d86c684031a7c17c86c2836702dc14641a780521b9c469417f84fa6102092c72b0e6e04942cc400d801a4eda0aac73b0e5e106a097c92b0739045697391dd05aa49fa085c1630a5503965ae807918d902de2eb837281231bdc1f68379233d01d639180292df5011625c85d2806f00cc1218208801b04bc01b885b001a2f44289400d8fde02443e18075025e00dc42d800d0bc6165c05b80f101f61eac34e80e50f62614471780450e1a0a8a05bc7ef01221f0c03a812f006e216c4378271001a178c05b880d053a15043fc804510fa042c3ea87aa8217164c2ca995e816f04bc01b943d10b5024605b80910f5502de03a8699025d024601b8075012209c4097885b0e26144c00685930b2a03ec34b84d31106200cb05830b0626206c2bd880c812304bc437885a80eb01d43e1882d006e216c006812f09ce1eac34e809106223c12048c271105a1fbc0c1800d09ce1eac394803710b604bc34e96030e9e10c42dd800d0fde165c2ca85eb12b6042c4268007098501d6416800d006e216c3f7812f09ce1eac34e943d0d862034188834504e100de0068075025e00dc3d587ef001a02443e185e30d3a00ecb15870d0e5a1ce43a384a1018609c42e9817d02aa0fcc2d386330f61024609780370f561a74788800d00eb13d4416403789de0036422800d085a1fbc01b83fd090665e423c885b105a1f0c0bf86130cea04bc2c98591012215bc2758074812304bc44d88bd09d6190c03ac7ab0e1a58aa01bc00d085a00dc0618075025e1f0c343828280eb2114006842d0fde1a3c0224037908a04bc006842d0fde00dc03a80458f620114406407580ea1a1c3e14075825e1f0c50c96e880a3128430840458b2e39dc42c88b710da200c3e38763034e06cc3ac85e52f4a26746cd93ea806f0c3c10a400d84021fbc422885b008a0034416817f0122165c2c985950b2200dc1fd8051183e25a46168c2708b615546e44051905a04bc059962b09d61eaa01bc5970b2616446018c072e163012006c85b006e165c048847908fe1ec43e183eb0146114c43687c7100601443478401101a20c40fa94dd2f4a58e49eb811500ea0032028c4790f62114c436880308fe)) (q (ReplayFast.packedGroup 6 0x15a413841db82da5c9c00241d78a7a124a0b8d36d21e6482c3b0935082db0d64508408facd206aa02ed4990279010e021808f00ba4fd2091cff909f240a208dd8bf071503161e781230739018e6928ce500c634445c38b2e80c72cbc0318d25018a349c039984519c903166928073022e0314661835b02e21f7442181db19c903160eb8d1f0f3a349408d80c5195e01cc0b68ce5050a158c1698d18850b2e54484416d8dfe5f1cbe2866d083605b414242d383ae347c3ce811b0dfa637c20d41d79a4a01cc48088ad1092648c672417186b60c7208dc0730dba330c692813106b633940ed88430fba548a062c073018a347c4b78ce4818b0b0c0628cc3069a0dc408d40c5818a10bc67240c585860b4c0a086dd0f3a01cc0eb8ce507820d741ed86ff0b3a211c20d8d1910e619642b981712f66576422683a9154a33fcb858d07018a126c24b840509665f3467943a983de54cc2308418842f4824a98932483bb115c10b8806814b5a1ca30800515ca084a03dcb0918d601ec634401f8ab20ea4623857718aa313c03981dd003e22b4424951b188501ee052875b00f50ea62c48c4f0ab2310ca508c4300e60ea41d18c3d188252441a588e3051a5c1413c866c877f0efc4ec42d191c60dcc04042538b9a094a164d8f10591080e1788101095e080a0a8c71502a10626010818881ef0b4407b44338baa2b742a244318cd625aa217c3a900e50d463b38350883f15142a6429d80820a72187c09f061d007600d801c8407080c20f44198ed611c21a1c2af06850f761ee9746882f10b456944118b9e105a1a9c3530831078653281e10ab9100647182b9855e0d02135c2b9067a09aa1fdc55318e10fce77d951700090fb605986b487d700544ca43e382121d420f6c1ed00ad0f4e08a83fc8797340467d8cdb170e2c921a7c19f069d0f0e9ef95a2876b112406343b38bd217949b643a7b01226d21d2c6090ba50e5e3418044842f085c22b43898712010401c90e4871324d48f642498492358c80d802f21810da648a802b06d24ee201eca05007a24ba1c1c66b0cce19a4300985284af00142fe904f0cea1a1c82e905507063fac12b842d0c210e0e4b3996720a6414440c8fea84af40dc01d825720b90da605781d2869f0e1402b434593ae1c7c44743158a5a58f2138d7f904e10bf60098144858f1e4c3c78ce4808f011c047426388ba111a0a3c567028d019eb0185cf04c6580403385be840b141c21e960100365924a4140cd88860ff43088b67016614aa04ac205012a091c18a8345019a0b1c17e9044868b091c1028095062a41c417080cd893241bc1a2867520c2010410280cd0d2a26f4cb39038868b0814309842d01990cfe279906c862b17f4308834b02290bfe0cf8ff500ad0bf634f86c309320bfc001803d058617f4061869f0ba61854837860d0cea099214fd8cb164e3322091c02902450a6e295808082af026459a807082471cf4398859882375fe404c807081030e5c82c80812bf64af2040c39720b2005414b839720b20c3c8ed804101024b8400a92d50cea436c14d92690c32055c34a8421023605d4161842d00e229bc091429b8d061a2c33a91db0082178c1fb829b053e10842cd88510c2e0b0c45d92cf0c8651d4386852107660e1c3a1429b885a10bca5e92c881030e5c1d3905880d3005c2c740618bfa18442fe8069295a08f419f84930d1602040a081b90c8e547c335806100e207240ff88ff0886146429b92de810352b401480810c8e0c3c59b842d022a166a030d4ad00d2547c14085fd047a050419f80610c8e04f414d87652c3a0cec1908081039206e4343868b149e1064293842d05fa0b6a14dc5fd03fe1494a56879f0536231429b4313aa62498c960944521ad0bf61248d6323a50b6e16d91d323b247145a083f885b70834a9887f924f2256495d4263887a5de209cc5a3202d0456afd867c810317f4034823d0676547c16186470502098c08a82110101045616180692a3e0a0413181390bfa08f419d8647039206e4a2884db0132471c8f0804b032a10fc2798114827317f4034823d067604e40a0951f0586191c0e481b9040a0a0413191c70102535426d804b09ca156c34582c328a22b7c16d84e5042e252a16dc9732911066e0208a1280fb650c03e819b161908fe11f934085a72f7c04c8002859b5174250427598fe2c340458c6484d7106c1c484d6845342342479086842f0b8431d4161a46a4b948ee940320b5051e9ba93770bc22b4209bd5ad04d504aecba84a481f3085c11e4085890a015a041d0d924ce4b5c95c80a1074901c68a890ab00e23ff404195fb229501c60429159025644042f280f9229e020c8a5802f00e204f422181372252056c136897f2232014c12184690bda184209bc08522b204ac88085e501c65124bc787c70486230488c93e90cea1d12095c08328c2452a07cc08522b2020c8a580f928c2440207cc0e3005e020c8a585e509f64f5c33a848f062a4532042c08501c601c4041914b0cfa1a1ca0c914f28c244043a2911900a6090ccaa87b70f822672042c68708664554125914c810702148ac83a71ffa42ac0718435010619d4146826d045205848944085810a3ff421a85e311b6215c3e3884d0f4a020c31b867507ee03e48808213061e003c855824b28924534894812b1d360a1c8a7911913f6) (q (ReplayFast.packedGroup 6 0xbcc16185bd036e182421696f3018600d418e85d506620e9c383839a80d7003c02696f3018625cc1ba837305e60b240dc816e809b027c03580292e4e0054b7980c3009901ae007834b04ce00d4b79804506ea0bcc14b860901860c7409480bd0c2a19d418582c300be0dcc146814b11e601ac98391e507de41aa035cafb0ab21ab40b6857700f601ac2d586e9311a03ec46e8abb1b561f8403c951c80d752440af8bfd16ba2af4072806a82db0ad40af8bee817b175405e86be8253003c01a96f306ea0c2c1a586ad0252156467e8d0102bf1ba462c8230819b17941924045ade60f940228613001e00a40da853532c608da022c6110bf6228a01ac375060a00d429a803529660c2c18287d3135100d6182830b032e067c022834b001e05b40148609006a102c1b9868b0296033421c941b103d033602f85d500520d2c2258253103e00a4287815f293e03320a5c3d71275049694d927126ba4d9497c82cf240d01161858305008903360d9828881572d9c6a2831d0c19011656d8b671a8a183401ac30501860c72007c0cd006a003c0b6819d0915003e0a580ab0dce00d4304800f024a11ac342864b0089003e0a5860901561b9c00785d50639003e0a58609019a003c25f8035293e120435f857d12fe031c0ed81a4829712fc06684c10c2200d40078d4f0c2602ac37385f72c921074133814b24aa0c1447594bd05d212020a5c5f70bf22394244400f83d202ac007860d142217e40a5400f897e07a40fc80050d0e1a0c345853701561b9c304831d0df618d42278215087a00d400783112ab6160c2be887f14421402007c1e903f21a0c345853701561b9c304831d089e085434386fb006a12e400783d707da1492007c4bf000a0b0c0f48609085a1b7c28086810a12003c136821311c60c4c1f041f98d061a2c29b80ab0dce182418e844f0d0e1bec01a82152e4e0c14aad857d047206920f4c035076e099c1b8848a82b318bc3458493067a10ca0a5c6e7052e23fc24940ab805200d4b14816d04b2122a01ac0350c2600d4308824f0bfa02ac1798392815700d430885fd015503ee374988d11ba2d245ab88f516a901ee62986e9311a23745d0888d107a01ea01ad8bf029600d421e86ad01f600a4c0d8eb503f2102207dc0fb089205540a586ad164a07a40ac807906466234629415995aa623455c414b8296056407d8449085a147c52482008297056407d8035089210b4356855902da00a41b6814b0a3e08060b18b25317e046c02b8155022e01e4111414b8052148c27f814a82b3284433a86091446351418e40fb81f6056450841f983d262346cc415981f60c640b694ad06de099c0ac97270349056659281632aa6015cc04835c81f72484b5e836f04ce0d2c01a8449087a110c21686ad0cea00a4341868b0c12011425c861501f614dc38688ff02b2103428f8b250472015c852838b022e04d411187e500f2403a0acc55900520d2c451852302972aa4c81884a81f7099c341860912421a2c0229569060a14dc05ed55b089d00d601a80bd287a5bdc1a7816d2d7a0db205ec43d006a56b41cf8921017a03ec0a5981b1d6a0a520a5c14b06d902f6490803508920d2c1b694ad0c1a46cc2fc841118a607241a38c5a806b62fc1cf8449087a110c21680fb02b205549628055017a4b3430b8035255e5bdc0fc40358c2e4ae401a85e307f2215c3e381f9287a436403880a30f4d07e695c80350bc60fe442888bb07a21904256870d0cea0b0ca6641599242052c1b7816d06320d3a0a5c36f0892110c33a86830d16182402286152d7a02740a591ed2ad20b0c132414b8bc60dbc224842d013a0fe442888bb02961c3429b40fb888610b496b932506de4654b79809f2412256c42b880305ca4bf205ec443257200d41f393c324ce10b42f188db109a214445d81590e1a58ac96990d903f202f407d92af040249ea0acc4d524cd055610d813d02aa087c0ac80cd091505660aa868b0d06056429b811506e1087e1e9825682ab25cc35f821b027a58a40b6848b295a40ac309842d0c1a17e41259051209e606c82a905d02aa0a341368feb05fe07441838bd120a602e481b421b8d0e06762e8895682b3095c0b6412ba0ba4dec91b402d805a10b4a59401980320ce2091c6c9153a3404623836519b5042e091901a80c31ccc03040ab897e0ff4002402d805a00a421680ab07da14ac0ce95fb027902ae216802d012700a41fe819c805b10b401683fd005210b404b842d012652f44e64093805a38cc055842d0052025c22a89bd01261a1c2f9802d02166022055c42d06ea0be42934093805a10b434180290dce353cb2486870f36087c0228051082617ec39780ab02560dd4179830b033e0ff404283852fda0e4c2da402d8d061a1c049879b085a014437e8771045a01fcafd83ed0cea1c349d69979002600b40a2852b02b22d8410d838f0a620ffa1c7c5e509a2190c9fc820c812700a421680970d0e1214014868307da122c2bb809308be10b41b88d4f073a17ec7d289af071e09a4558837a873b10b41ce4093885a353c23b8019012659141cec52b13990e5e1dd85f281c313e407043718e8e14d21aec117000507ee0fa81fb239508e620d80b704710d6e0cf84bc86b311d42a396ea869b0fec0148ac6863b1a2c1cb42d389ae5b8c01095a305110a16233858a84e3) (ReplayFast.packedGroup 6 0x90c10c84bf035e131c10280a7814e13e4807900d200651342fa805b13d6213424787a506be4012053c041210e428c85085f500b651344f5884d04521e941af40538066008410c807113260204093811d09f2081400286830d1604949658a6f08ea27ac24792d08067008412198e5097e03b2010c21902ca056c25f810b021a10b40108053015a00ca029c4bf0336099c053944d109a1e941028052814f444c27c921a80a7014c05384f9316e441a053d1fd2daa480a029c379014e486402991fc814f13e4089910700a714ec2fa960509fa137433d86a105050086086842d02b612fc085805304ce293c0b281f723ee62e48fa8205004e47a400685f5014e63c44b9818509fa5814431885d10561f1c4348197016a14ec0bd90c101e200840d191c9289211dc13991bf06ee04da0cbd1eb0c2e123c28d84510d2214b4c3791c8814f47a42fa800d04ce47d421681f704321a0c34584c7074a029c284818589c23c348e491eb02df1a4428d40a78926176c31880a6821b056c25f810b00a6099c527816503ee04348fb98b923ea081430991e92c92003412f83e90bea149c27e85092c0a124c43188610a7a20acc3784e30346472407882730d220ddc3f9851b0c3247aca3a91be821b056c25f810b04ce05941bc819b021a486c90c8205072247f4b24920b289a17d442687a52daa58141559202821b056c25f819b0216014c1338a4f02ca07dc27c811322260814309910702de592412f910b0bea0434a2690ff109a1a443d2851b2c0a0aac884416f86f206140b79218830b044c0b7c6830d16058e2ad81450a12075a0adc2df23e104ae1209034824f261c3098973024e04ac4718149810211243bf412b930e049c471807109f20492093d78109c25684a41412581021984224905e823b01c400a877f09f21aaa022c04500e1043e01d96d881e700a4be58062819b04ac8ef407b813201ec03840a184b6034a04ed61d051501563cb82c719cd01460728a4e8087058cadc870a804700340118051275e010a028c023001a01443b2804300fe099c02a82f132f210e4a568373066e566404e897f0249027608194830d4a124a02ac37500850146011800d0eca010cafd807f249d010eafd87650279008e0069461004500c692e807120aa4b5c962926721b249ec01883e900aa03cc0504023801a57ec01140378bca0832011c28d04da003401b922f04f2099c07286d90086008c7f882471615010e91794b30886481a01bc28d001a00dc1ba8051240a039490582672412442c04e90c30086478c08e91ff058a0d6a021c2ed239603cc0fd90c304ce4824810826d045a47e41f48055014247044bf80cd0d16010a028c0e5241613c48854043a40e110c1e18050806f099c006828d0086494401980e504da043c0a48127048600da093d25305d65114866410f84da039402180cd00521a2c335822d0066099c1d981f5013a09ec0b790312492494c9be83e905d622ac3fc810f024e489c0ad85ed2c4e493a093c46305da0e1c1698126821f43349299251006609341ad810f023a0b14925416f845a090c84b908311561fe440282a50465056e079869113b61e8a066d629249d00de01b9096808709e434d80e504da0dd413383b3013a0b0c10687f927624d94877973324e100de1758ff08067401c8858243223d008e13092d6801b003425f9320801b05bc8f680e5264e17a483b8033001a17b42fd85fd26fa49044d5804304da11a2006c16f23da41dc0198037264a0394993860d0cea1a0c3458023001a49040028053051a09b406692eb275e45cc4d287f9100a0a9411540cd8bd21c7423485c503310036006897f24d9008e83b800d24da05bc8f682471356008c95c4043806e0034936815b090a311a01bc00d07c649b2006c00d04ce4c92006c03725d600340b791ed21ca0e24b0793b10ff250040664037806e41dc0c2800d02de47b4872960f27621fe4a6e82c3008500de872816f23da00cc00685e52c1e4ec43fc80370412537492082470586039495c927707a906168b9800d0c3205bc8f680e5264e22ac3fc93b104de0952006d0e5001a03360729326801b0ddc0b791ed0bca065c8b980cd2516040400682f1095e0afcacd86a7065e490402f90771356014c117826d09260a44c7e80dd085a5012006c0cd2516065c8b9816f23da00e430c85e51ec64ae4170820d288a1fe43ff87fd10b2234445d898126463dec975837d0e3a18fc32e800d3136067498f400d8dc21b8c00640cd82de47b416a821d25d6065c8b980390bca08343fe88bb13024c8c0ca807310021f141bf80cd030a076429c40cd8072179416a820d0ffa22eca2286910c321fa446480cd0c82197443540cd8bca08343ff88d1019a641c35d419d82f661bc18a9314832f05bc8f682eb04de5112050c0a12b025cca0b7c09f0e664ae20b6d8c10cc1057e03c8c4682971bcc61e4129827a10f414341198c661242087d11f249a13c492940fb8896184a072c035001e02f639980808157127c6334083972e01e4573407b9676045c08c8bdc80d73fe47f39005098a403a026c3e50279011604190d902fa4aba01ec10f283500d604f807b006a0134b7980c3016602aa01ac00f008a01ac1b7803d06ea0b0c30486752de6030c01a8267164a015c08b831d234224a4887407b80d6003c026804506ea)))) (q (q (ReplayFast.packedGroup 6 0x3b6c6f85c3002a63640688d872a2a0f740618cdb19b24e6422e841102f21c6c15680ad0a4a4b6a074c02900c61e541d188b51086211c3ee88a915c603a46759399128233ba074d8df02f2333c15c814c81cf637c75a840519e22cb467181791a42298c687405d802a361ca8a83dd00e600a40318055097603a4c6c8b2d022e017407340e980aa00a403184b1085a01d4079953319ba0eb468540e780aa00a403184bb085a00546c398d9165a0a7c67182b90f2e330409882ee81c3026c18480151b0e54541ee81810189017602e8054818b005409e8995003f00a403180552f26007c62784bb188e3114146848b086e56b2059c055022e02ea04dc373005263c400a832d03de361c184951512f20154050817f28ea09a42e182c101361832050c0290341026e04d85f70bf63ad413380151b0e54541ee805500520b0c24296290c2602842169257016647ec90091b503a2431a059c01501ba108c2f2820a815b1eb418f40a5a35618b48e940a180aa00a46289881003e121a03bc0a1298202841958211057607ac050807704ce00a418698df077651844339475090a02146ac8b25022e01c2050c09f002a02b400a8bd30422005417a93e3035101de00a80a11b0e545403b82f50c0a03bc0f583c7014a28bc0f28340814b238c05240ad83760cb2053c05501ba128a052c0a104ce015400a802907420a34b419461027a0cb43c5824b03d656b41e380a5090a16346cc95070abe33f2052c029002a04f412595ad04260044067946101ca0c2408c847302d6264a050c00b00ef005403b4097998212d465e408d81ca031400a8d870052238ca568b7481173a1c30b955680ab1ccc014806300aa0fac20380e701d2338c6738b212ed6078cbdc88a50ebe59e202ec02900c612ec15840458e660a3c04040419bfe37a4c1b8ad6807f369c55f84b71b6900c60c9880914fe5984421884711b222a435897d510463302011c79b121d003639984bf010100261468031007e00241fb802318a610e422180e50d0e19d408a800d32c60dcc62384792b3202cc0b886b11719003601f8009022a0d2c1fb80230e990026343803f085a039402089d907420114224843d2b5a00243cd860900521b9c4d8866b024614c2004c79b0e1a1a1ca1b8389001a19d41f68225121e00241fc808b10a2097445d8643042e098435b8428808b0104343879b007e182401486e701ca26c44ec98e5275e065402e400980121212020c03f008a10f4ad680410a3e11240068687011a08d41e54045807e010434580e5085a00a4a3d98e5012e0172020c03f085a0114020813d012f0dd4161898c808301140068041011b00fc21680e501161a2c335826d0d0e19d4ba584f909da13cc7f8808d26d2465416e9360811b23a4a9891c081171a1c33a936d212e23a49394041807e10f4ad680450d161824072866b0d0e09e4063834b0e9a0104493848513ba527cb549475035e118c2bc96d10bfd011601f842d01ca1a1ca1b8389001a11241fc8851117619d49b29207131a4d9c32182e104a101062458926807f00fc629802915163114621808b160500fe014809700460fdc022964901ca19ac014922f0d16010401f81430149011602f804500460fdc01f8374808b3114053879f005a02b4b9f802900be09b41ba82c3011a011405083c6811b1a1c014808c8143028405bc5f90c2102b6014956304ea2a3a053cc530696310c40e8c4e807f0b0c018964901ca00fc052c389001a1a1c33a90952042425c13284f90c2e13b427990072112423c22c9092808b06d48334031813e0294343826d28c2027cb0e85d912fe029c21680310e660112018c30f013e029c21e868728c217644bf961d2d0e07343998030814f027ca3094b30bb101a62b8848680b706ac3094053a136038c2ba404185861b640ee82e7020209aa019c52501010096345806909250086298818d0b11006e02f802124b200cc02093b527960a0400d80250ed21dc405b40258bfa29641d780250a06520a020c091066e5664294849301f500cec688a5900da181ca16939713aa5d9c1e2823b00ca00cc014868b0926131c0a58091005207fcc5e8531031a0f1c38383a5036900ce3039767272e59a452c809100ca00cc4b98375317a1d042d981d30a7e041a019c60700ca08ecbb3806d13aa4e5c52c8091083614f41ba98bd0a6206344e48588804b296404884c7083614f40f340218042090c0198041004a017c83d402584ce293c12181f7043212fc09a81af053a257c83f820509ee41cc83e800d0bea016c012861312e610b402984fd0a125024431880328022d8c830405389c23c34823816f20e90096121820520e617d41f4800d20fe07dc341868b098e014c27084dd1e1a411c29690750d22185c247802480a7090c341868b098e0814839805b0bea07dc10c84fd0a12124c29e986f208e1a440298377014e0b3438586110c5e10b428d9074814f00b439a940920c2218c401940080a70fa445982d70c32185c414854f20ea2184b54848d037901060198219132602042828127023a05243bf86830d1629bc0b140338042090c10c8033085a01041f298ce808312fc0d7820501c208fa019c0330042014c133804106f2090c10c80ad01da12fc30981af12e610f405340ed8a2e633a056c2430d061a2c056805f319d02b6133804106f2) (q (ReplayFast.packedGroup 6 0x508c11e866b04fe16da036cb2502be007a020c06d06ea0bc41b985270a560e4c0a085fd00ca01040c8957e808301b41ba82f1072617f4181806506e6149c0a0852b2c92353c25f87652dbe21fc74d856500060e64a4e8e6d28fe243402094e10296074a043c1cf0cd6081c19d98051e0e508a036c4bf0eca021a020c7650cd212fc00781c301fe12ac28785fb015e0104044800507e6023c1fa806d272e1b74086834302e6542c2a198bf09c9022602081c30a1e02bc2268669095612fc3b2811106960c0cb24868b2c06149c286841f0ce2122cb8580e907da15940018089038e04144b08893154d04163ed88d7029e2cc43808b3280830dd40e18669095617ec0e081b7097e1d9400283f3272e1b740828492802b0054020403f802a00fa018c0150061058e00a840e804b24740124161802a287a0aec0151011055e00a8a7e829b24741ab4083802a020a01ec91d0079052e00a89fc829300540f04143923a062209bc015068904d648e83a482632474131412d923a0da2095c015032504a648e81ca824f247413e40df802a037a092c91d0545048e48e8348823b00541de4113923a0d42087c015037d043648e852e821700545544109802a0a22083c91d0939040648e89b081f7005415e40f3802a1a4a078c01505ed03be48e8a3281db00540c740eb802a088a074c91d0b95039e48e890281c324742b540dd923a155a068c0150a45033e00a882080fb005403e40cd802a0cd2065c91d0441031648e8a30818700544b840bb802a212a059c91d130902b648e89ec802f247400b40ab923a2312053c015052d029600a81f080572474015409d802a2a3a04dc01514e5025e00a8ab6811b0054564408b802a2b1203bc015158101d600a8ac280c70054556405d802a2b5202ac0151599014600a8aea805f005453d4029802a2af2013c0151571007e54e8015802a204c00f802700a20fac1a58328804f007c04f8027003e00546c3802906ea0dcc16482ed005d014602e805100aa007a02ec05d002a361c00f8029051a637c1e080cf0b8e0bb4164837280bb0054a8a837b003d0156005809a80a30dd400fc05d002a04f4007801f00ee58740ae8381087a228c08a825907d60154028808d01d61214245836b0612204202ec01f00ee0054b0e815d070204f421e88a307d601c4059807280a30fac04b401f814a00a439983eb00c6005409e8381087a045412c807500aa121424588a30176022c3c7801f043223ec5108aa2803f0e0400a813d087a228c08a8259014a12141f5809d003e1ccc21680510ca2017204ec02931e2005409e8381087a045412c83eb00aa02740f580152aca032c0c340a5802a04f41c0843d07d6015404ec46d0581022e68484b51a4101d62ac807507d60154045809d0581022e00a813d00ea10f40688eb504b21564007970707d60054c8d856680eb005409e83eb00aa00a42d2808b00e9028e27b8070813b096408a848a812f00a4628805518a60ac425a8097161d022e01498fd04962aca028c051002a03747f590df217e334c865407b82ae524403d4051802a0374028808b013a0adc087877e8143127c5b5409d80aa005423783d9000e029204bc3670155022e00a80dd13c2033202ec05d0efe13b4072892d127d0176072805d20be04ac814405da47205b2001c05d00064064072809d04210176001901903e603945bc800328c24062001c08b20c20174826803520e20cfc045906100ba413401a907109f2000c050904505aa54c427689bd012e41aa050c08b20c20174826803520e213e449c8002812b1aa422c405d80ba0254045906105c258cc27984ed09f226f4835906d20d2019c001409780ce41a2045c08b04ce41ba045c0e520e2022c83394d901ca41c400182eb012d022e7f690670bca00e405080031156392404581c481431d94835409780063fb42629065011641b423c82c51c6603944d9408b89ee01760729070806f00a437388fe805f0c240178109014100be070809b061200546c3951507ba0374161805d012e00bc072808b0492014401b901b204e3fa481483f90526043c38e88530146404c9ed88d1203e1724a3a86bb05722c1a01bc015006e40ccaf8907e806f0054124803710022154a268015205e0904062408b81ca02b2017c097013600546c3951507ba00bc12380c4805f0c2404d80151b0e54541ee802f20660312017c0970612026c00a8d872a2a0f7401790bd01ca091405380ad218100be04b83090136038400a8d872a2a0f74017808b048a0312045c0dd01ca46e42f0871d011662548d891a9080251d204bc3090136038402e80151b0e54541ee80730052018c02a80dd0586039c0c1817d02c201c406180e9005e03b48ef867701ca0c5c21391e105321c74045989523aa46ec33794752d524f0c05d82b90aee025c09681c681db03b4a019531027a1d9491640e9a02e4174a9884c5209e659482940c38136038400a8d872a2a0f7403982c301ba0c2402e80e70052018cc6c80c302d206c4044822706ee1e54a68801501ba00bc07491df153e04a48dd40e9aa6203a4076d23720665e42074d403022a48b2073cfeb217e432ca0190de81870c2404d80e101860444072831e8187017400a98d92876039cc6f85c303aa03446c3951507ba01cc061807101da0e8c0748b1f16462824a3c8411293d) (ReplayFast.packedGroup 6 0x2406780df01a201e4a0887992bde210c03188d9004264bc02a405d8012007c1f2809301b2025200fc01f00ba00441f28070803f0174036834b002215941468ceb188e007c66d802d03be340c3c6899104320b8cb9183b080db002402e801102c50176004805d19d60024160879f00da4f0c3438609002a225c2de81bb06e61a0c20d8337021101c6399807280db01b4049800d018d01b600685fd070601b40388009013a225c09e8027001e0c6c160879f0a3e106c231833d0dbd0276004809580fa336c592802b06c62c5463b84b3013901b61ba800d06ea0bec036803680e7159401b40718d0e0e34187800f00120b04b9182d90761000e6a79649006a0dd41b9828b055e0ccc249870b0ae2000cb91980880df01f484d400380fa000a033c0cd056212dc05040338536007401940299b6656c4014405dafc6007a025c073092a336a024c15d00e604ac48494a1165900ee358988c806f4154015c02b209e017401b8765010100de01b905f0146416a01bc05d007600ac827804b0092019c161969f006d019e02490171fd600ac827826720ba1314829847907a500ee7f5803b009300aca30904e807701c482f802b209e099c82e90170182131482982c50de900ae015826720b900ae015905b09e602aa015c03b20aa02040568feb0056414c40c806720a100ee1fb805d127d00ae1fb803b015a4154037897f009200ec31b943d127e040c015406f87ee02b480b80ab0d5a24fc0408067012a414401b818a805702c401584df00de1942056c3f700ba53a201dc0ab1fd640dc82784f320b6631c03880af202e00ec05680050d5d02be356893f03e617bc82180f7000500ee7f5803b0cea039482f83f1206e1abc056d733288a4ec445b86b9124900ee01d8fea8157017482f403ba09e00ec4bf90370c32108421682570e890136295804c81330f4c00240698d0e01a2048c2670449023e008830081131a1c4ec40618d0e0e5a02ec03502a9013e1338a00808f099c1b04037859604e2018c43b139900960ab815d025609dcc228072803b004400480bd0a3e007401080fb0061008621e86090041007605e851f087a1824008801d004315b436e8036803b05240044011808e0dd41b9801d013e182402780110cd20094cb1840b0f3e16f40dd850f00421b5c29980b3078d0086343813500420a12012c04706e6013c02e98e700c202b401a8609002219a40128a5880c30174343804f008e00d41b998e7013e00441ba801d0696175401080910ab21634294801b0216608c629974d171a244463d401d8c1219a400e879b0156031420d828d13aa1d5406d811880bb013c343804706e6017c04f8375006a004433a822d283606ac38f90a5038606ec0e482b30b7a04d4010861508ce01742c283bf0b0d0176161813f126e484c1329374808f013c02e86870cd20204c5f848b003a011c09e405d822a19a4027813d08821c7c072868b0186004402e84d9025202d202ec55b14b1013e343801506d9009e343806080231a2c343866900c2007401386692c3a01840728609003a27640fe813d04060044116804b28361c7c17481070376035408181430b7a05440868403028d0046334860900c200740fe813d040603944ec961d085a112c20a85c1009e0044146837306ea1d54161812100ba02e409289d51521017619080e5001219d4044943e809f19a4030801d03fa04f4304828d0eaa013c0e080fd2ece28d4218404f8cd2018400e81fd027a0dd4161837306420a3406d80e5089610542e08609040658740048675085a013c02e811f0112029202ec0ef0795013e222812c804f4ebc0fe813c804304d4098845d045a121200ac00f0c12018401383750042149400a8509051661bc01bc017092500861ba8027001e0d2c030851f09c20a2c1d080210f3e13343048683004a163c36494ff021e2c9402b88c71b2a5dec6f7401580420dd417683a1004e10f41a580090a4a069407d8509035602ec068879307be210c42388d911521ba43588493006e0052010c0270d06013c010828c809f003c221879f0a3e558c26384dd026a0b64193888080431a0c1b9837505da009c22186090a4a069428481410926005c010403d82ae04ac0ae86b1320603ca010c27f0042122a013c375001e110c25f806121361a0c1b98061001612fc221804f087a003cc6b879f011e0bb401e8e6d0c1210b41468099164a046c03c805d00aa2e1c01340998f3e0fb4ab18235078e25b419b80b2811f002c1458533066604d42ed848500d9018600780090cea1d9425f8041085a182421e8061041e0dd41b982c306060bc4190868b0d060264c6b80898b4209245278089011e038c5b684cb10ea21ec43b8825100622e4470820d23ea4f9c8fb408f949e023ca98820d21a21d74873408fa192430427690c48113092452790232a6208342128354810f03c41d540618d16010430484bf0eca00140438089011e147c07d873306da10f4007809900c1021e04381a68133040c16e812680c301840048e6d0a3a04bc018408f8e6610b425f87650222003c292879f2ac653fc592811b2d1a03ac03c893e811301041b684bf0eca0014304842d001e02243cf851f10fe5b7c04c9423047a0b0c33583210b8258745278249079612144e781590e660b6a044c4bf0eca0014020843d0c120294345852510fe))) (q (ReplayFast.packedGroup 5 0x1214245909b0aea264c22f8373013e0dd40018a4f02ca0b0ca6e85150dba034c29c926e803f19a411680e70aa1003e26c822d001d005e06683e5000e0064b2480e52e16558c1f6808f0a4e137400b996308f2105c43f8a588033006400dc0b7000e1e7c9e481b932c615c416896491a9e0fb4249870b296616e200cc527003600643d4801e8037353c0734019800e1a1c020852707da0edc00d83e50012124c00f80190282142c1b984a70055007e3418d4f000e1e7c3438493003214741ac848500d20bf49d64019800e1a1c11680192c89006e00380092ac60fb467b862100362da46c898311811006e310878700362d3c04b8bf3023a1ac403c815280371884087803a802f025c017808d011602fc03a400fa7b20aa44d0400d8d0e19d484e8ff32116409430b82a0800f00340108017001e658c2ac8035081616f40db801f0c12001c341868b06e608b4acc839501ba162c04483a10095001e016800d0042005c00783750586027c205805f085a002401a834b003e1a1c0428b25003663a40ad98d1022e58cc00390ae805b005c0068021001e16f40dd81b906e6658c345805f0c120044341801f29b2080c22585bf0b3e05dc2154021802e1a2c341800d0696007c34383e5005a009caa6947b2792043c042837506e6336c0dd8b2500fa0bc42878a39004100b61fe801f00fa2c9401696491a9e0f9400b8009001a00d4343809f06ea0dcc161806b006206ecaa085270dba01bc24981170a7a010c02b4031803e0f94006809f00fa1a1c0048375058601ac01680170d161a0c01a8b2500de045c0f68352805b0f94006803507fa01f4c684021879a00c403b8dc51b7636f4b30813300b1005e0068375001a008418180370ab200d41a58017005a022406b40178042003402f82f106060024341801f06e6005c09b890d035a10ea00bc021006e5364013868b0d06003401a801f0c12112c02385850b3e005c74140378042536401b8163001100de01b8021004e1a2c341800d006a007c36284c7026a527438284932a3214446e8844a806f0084013868b0d06003401a85c10d890086006809f0042015402e402180424ecc009803708861a2c341800d006a0ffc02a855a80bb156401b801100120344067800d06962c9405d810b0f265244ca78dec80ab003401b8021088610e4be9403787fa008601080090d06003401a801f006e04dc1a6890d08760d2c00d8507035d00de004800d006a0d2c3438011019e005400d402180be0032007c6870029003600683d300ba026409e98bf0c12003c01380210f3e264c282868300ca16c41a9402180ba0264c5f813d006e2c9410c8cdb0022) (q (ReplayFast.packedGroup 4 0x18240008687019201243cd85590201001604380018006001408a8003000e558c01a8375009e0d2c004801100020ee401e40018006001cab18005088610e41b99599006a0dd4027807f01f657ec304834b02ea0024008842d0cea1a2c341800d0b5e003c07180010f7e21dc2658013002e52445958028802f156407681670299004e0039563000600240088161007e01445c3809a801f001cab186870006002400880a921fa43d45c68083007e13a4a484005801e000c0038687000a00542258485091615e41b9868b00060044b54868300061824008828d132e1b740a085db01c1003e02f80058006001c022813d012200745e74003800a000c1b9400b800e1a1c01140038aca003c02f800b000614ac006c32105861a1c33a800d1fe6409484e801300721a541579475207d004e3438675001a3fcc812909d2092537401c82650d2a1fe42e4903f104a03d4153400f86ea0016026800387ca00646a780e500121a1c001800500360104293801f00a500163cf80070032353cb858669000a163a001c79f000e00646a7970b0cd2005c0018005828a04ec070879f000e0064b858669028a004c9d6986f07ca081402d83930009000e00b80070b4219d40048019091a132443b884f10f6200c3e380cd07ca1e7c6a780e507da1a1c0078041003e) (ReplayFast.packedGroup 3 0x5380e5000618240008007001200443438005002a0ed421e8443090a122c2ac800d014a019c0198a2100f6018400580f8801b001c3438003000a110c2458027002a0ed4072879f0ae2147c006986f040e163a006c7331325001605e80030c120004003800f07da00141e38113079216f40db879f06e6291c0018609002500160008007001e0fb42de81b70f3e658c07282710586000c399830f000e0024216868701020b4402f828d001a048c00289b521c647949838479098a4bda007c0e500060004004801100ce003c0448024801f0e840074013851a25fc065400f80060024008806701ca)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36846 : (runProg 6 (evenMask 217) (s36846,get4 s36846 0) p36846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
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
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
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
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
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
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [25, 61] [32] 0 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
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
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5911 := (m.poolC false [29] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5951 := (m.poolC false [57] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6125 := (m.poolC false [9, 29] [30] 0 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6161 := (m.poolC false [9, 53] [30] 0 0 (by decide))
  have Z6165 := (m.poolC false [9, 57] [30] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [34, 57] [30] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 57] [30] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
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
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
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
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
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
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [18, 27, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  intro h22 h38 h42 h44 h70 h76 h84 h86 h88 h96 h104 h106 h114 h116 h124
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u49 := Z2507
  have u113 := Z2508
  have u52 := (R u116 Z2647 116)
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s36846 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3495,Z6738,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4530 u96 96),(R Z7267 u44 44),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1762 u106 106) u114 114),(R Z5148 u38 38),(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨(R u113 Z2633 113),(R (R Z5814 u38 38) u124 124),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨Z162,Z3703,Z6847,Z162⟩,⟨(R u88 Z1162 88),Z4762,Z7577,(R u88 Z1162 88)⟩,⟨(R Z1971 u104 104),(R (R Z5284 u38 38) u84 84),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R u88 Z2889 88),(R Z6067 u70 70),(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u65 Z440 65),Z3980,Z7041,(R u65 Z440 65)⟩,⟨Z1325,(R Z4920 u76 76),(R Z7718 u44 44),Z1325⟩,⟨(R Z2211 u44 44),(R (R (R (R Z5388 u22 22) u38 38) u86 86) u124 124),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u127 Z3162 127),Z6258,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z690,(R (R Z4248 u84 84) u124 124),(R Z7140 u44 44),Z690⟩,⟨Z1465,(R (R Z5034 u76 76) u124 124),Z1465,Z1465⟩,⟨Z2390,Z5698,Z2390,Z2390⟩,⟨(R u127 Z3261 127),(R Z6575 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3542,(R Z6757 u104 104),(R u65 Z28 65)⟩,⟨Z925,(R Z4608 u38 38),Z7297,Z925⟩,⟨Z1809,Z5169,Z1809,Z1809⟩,⟨(R u49 Z2719 49),(R Z5858 u124 124),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3758,Z6880,(R u1 Z200 1)⟩,⟨Z1247,(R (R Z4793 u22 22) u86 86),(R Z7623 u44 44),Z1247⟩,⟨Z2019,(R (R (R Z5329 u22 22) u86 86) u96 96),Z2019,Z2019⟩,⟨(R u113 Z2952 113),Z6106,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z502,(R Z4042 u124 124),Z7062,Z502⟩,⟨Z1341,(R (R (R (R Z4941 u22 22) u76 76) u86 86) u96 96),(R (R Z7749 u44 44) u104 104),Z1341⟩,⟨(R (R Z2289 u106 106) u124 124),(R (R (R Z5413 u22 22) u86 86) u124 124),(R (R Z2289 u106 106) u124 124),(R (R Z2289 u106 106) u124 124)⟩,⟨Z3197,(R Z6330 u44 44),Z3197,Z3197⟩⟩,⟨⟨(R Z723 u70 70),(R (R (R Z4278 u22 22) u38 38) u86 86),(R Z7165 u44 44),(R Z723 u70 70)⟩,⟨Z1500,(R (R Z5062 u84 84) u96 96),Z1500,Z1500⟩,⟨Z2454,(R Z5727 u96 96),Z2454,Z2454⟩,⟨(R (R Z3316 u96 96) u124 124),Z6616,(R (R Z3316 u96 96) u124 124),(R (R Z3316 u96 96) u124 124)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3615,Z6792,(R u1 Z45 1)⟩,⟨Z972,Z4684,(R Z7355 u104 104),Z972⟩,⟨(R u116 Z1854 116),(R (R (R Z5196 u22 22) u84 84) u86 86),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R (R Z2776 u22 22) u38 38),Z5951,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z300,Z3817,(R Z6907 u70 70),Z300⟩,⟨Z1287,(R Z4859 u38 38),Z7650,Z1287⟩,⟨Z2050,(R (R Z5348 u22 22) u86 86),Z2050,Z2050⟩,⟨(R (R Z3013 u114 114) u124 124),Z6148,(R (R Z3013 u114 114) u124 124),(R (R Z3013 u114 114) u124 124)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4100 u76 76),(R Z7100 u104 104),(R u79 Z557 79)⟩,⟨Z1388,(R Z4983 u76 76),(R Z7781 u104 104),Z1388⟩,⟨Z2329,Z5469,Z2329,Z2329⟩,⟨Z3219,(R Z6467 u104 104),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z747 79),Z4320,(R Z7195 u104 104),(R u79 Z747 79)⟩,⟨(R (R Z1547 u86 86) u96 96),(R (R Z5082 u22 22) u86 86),(R (R Z1547 u86 86) u96 96),(R (R Z1547 u86 86) u96 96)⟩,⟨(R u49 Z2510 49),(R Z5757 u38 38),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3375,(R Z6656 u44 44),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3649,Z6829,(R u65 Z117 65)⟩,⟨Z1069,(R (R Z4734 u76 76) u84 84),Z7423,Z1069⟩,⟨Z1905,(R Z5257 u84 84),Z1905,Z1905⟩,⟨(R u63 Z2824 63),(R Z6012 u44 44),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z364,Z3866,(R (R Z6985 u70 70) u104 104),Z364⟩,⟨Z1303,Z4894,(R Z7680 u44 44),Z1303⟩,⟨(R Z2133 u106 106),(R (R (R Z5368 u22 22) u86 86) u96 96),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3075,Z6192,Z3075,Z3075⟩⟩,⟨⟨(R u79 Z645 79),Z4158,Z7120,(R u79 Z645 79)⟩,⟨Z1410,(R (R Z5012 u38 38) u76 76),(R Z7821 u104 104),Z1410⟩,⟨(R u42 Z2354 42),(R (R Z5606 u96 96) u124 124),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3242 63),Z6540,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z764 15),Z4452,Z7237,(R u15 Z764 15)⟩,⟨(R Z1630 u24 24),Z5114,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u49 Z2546 49),(R Z5788 u124 124),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3437,Z6700,Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,Z6742,(R u1 Z11 1)⟩,⟨(R Z887 u22 22),(R Z4554 u38 38),(R Z7276 u104 104),(R Z887 u22 22)⟩,⟨Z1782,(R Z5155 u124 124),Z1782,Z1782⟩,⟨(R u116 Z2679 116),(R Z5826 u124 124),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z167,Z3718,(R Z6856 u104 104),Z167⟩,⟨Z1181,Z4767,Z7589,Z1181⟩,⟨(R Z1975 u70 70),(R Z5303 u84 84),(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨(R u88 Z2900 88),(R Z6079 u70 70),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z449 65),Z3992,Z7045,(R u65 Z449 65)⟩,⟨Z1329,(R (R (R Z4926 u76 76) u84 84) u96 96),(R Z7726 u44 44),Z1329⟩,⟨Z2218,(R (R (R Z5395 u22 22) u86 86) u124 124),Z2218,Z2218⟩,⟨(R u127 Z3166 127),(R Z6274 u44 44),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z703,(R (R Z4256 u22 22) u86 86),Z7146,Z703⟩,⟨Z1480,(R (R Z5045 u76 76) u124 124),Z1480,Z1480⟩,⟨(R Z2397 u106 106),(R Z5707 u124 124),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3266 63),(R Z6583 u44 44),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,Z6763,(R u65 Z32 65)⟩,⟨Z937,(R (R Z4616 u38 38) u124 124),Z7331,Z937⟩,⟨Z1815,(R Z5181 u124 124),Z1815,Z1815⟩,⟨(R u113 Z2733 113),Z5865,(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3762,(R Z6888 u70 70),(R u65 Z232 65)⟩,⟨Z1259,(R (R Z4798 u22 22) u86 86),Z7632,Z1259⟩,⟨(R Z2027 u104 104),(R (R Z5334 u22 22) u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2958 113),Z6126,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z509 u76 76) u106 106),(R (R Z4056 u76 76) u84 84),Z7070,(R (R Z509 u76 76) u106 106)⟩,⟨Z1356,(R (R (R Z4946 u22 22) u76 76) u86 86),(R Z7754 u44 44),Z1356⟩,⟨(R (R Z2293 u76 76) u124 124),(R (R (R Z5417 u22 22) u86 86) u124 124),(R (R Z2293 u76 76) u124 124),(R (R Z2293 u76 76) u124 124)⟩,⟨Z3201,Z6408,Z3201,Z3201⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4284 u22 22) u86 86),Z7173,(R u15 Z731 15)⟩,⟨Z1512,(R Z5067 u84 84),Z1512,Z1512⟩,⟨(R Z2477 u44 44),(R Z5738 u96 96),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3321,(R Z6631 u104 104),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3619,(R Z6813 u44 44),(R u65 Z69 65)⟩,⟨(R (R Z995 u24 24) u52 52),Z4700,(R Z7363 u104 104),(R (R Z995 u24 24) u52 52)⟩,⟨(R u116 Z1864 116),(R (R (R Z5200 u22 22) u84 84) u86 86),(R u116 Z1864 116),(R u116 Z1864 116)⟩,⟨Z2781,Z5966,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z320 15),Z3829,(R Z6916 u70 70),(R u15 Z320 15)⟩,⟨Z1291,Z4867,(R Z7655 u44 44),Z1291⟩,⟨(R Z2054 u38 38),(R (R Z5353 u22 22) u86 86),(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨Z3018,Z6155,Z3018,Z3018⟩⟩,⟨⟨Z586,(R (R Z4116 u76 76) u124 124),Z7107,Z586⟩,⟨Z1393,(R (R Z4991 u76 76) u96 96),(R Z7790 u44 44),Z1393⟩,⟨Z2339,Z5520,Z2339,Z2339⟩,⟨Z3223,Z6494,Z3223,Z3223⟩⟩,⟨⟨(R u79 Z751 79),Z4368,Z7217,(R u79 Z751 79)⟩,⟨(R (R Z1552 u86 86) u96 96),(R (R (R Z5086 u22 22) u86 86) u124 124),(R (R Z1552 u86 86) u96 96),(R (R Z1552 u86 86) u96 96)⟩,⟨(R u49 Z2518 49),Z5763,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3392,Z6671,Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3665,Z6833,(R u65 Z128 65)⟩,⟨(R Z1074 u86 86),(R (R Z4742 u38 38) u76 76),(R Z7429 u44 44),(R Z1074 u86 86)⟩,⟨Z1912,(R (R Z5262 u84 84) u96 96),Z1912,Z1912⟩,⟨(R u127 Z2840 127),Z6028,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3875,(R (R Z6996 u44 44) u70 70),(R Z378 u24 24)⟩,⟨Z1307,(R Z4901 u124 124),Z7688,Z1307⟩,⟨(R u42 Z2142 42),(R (R (R Z5372 u22 22) u86 86) u96 96),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R (R Z3095 u44 44) u52 52),(R Z6207 u104 104),(R (R Z3095 u44 44) u52 52),(R (R Z3095 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z656 79),Z4174,Z7124,(R u79 Z656 79)⟩,⟨Z1414,(R (R Z5019 u76 76) u124 124),(R Z7828 u104 104),Z1414⟩,⟨(R u42 Z2361 42),Z5627,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3249 127),Z6547,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4468,Z7248,(R u15 Z768 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5119,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2550 49),(R Z5795 u38 38),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3455,(R Z6714 u70 70),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3517,Z6747,(R u65 Z20 65)⟩,⟨(R (R (R Z912 u84 84) u86 86) u114 114),Z4574,Z7282,(R (R (R Z912 u84 84) u86 86) u114 114)⟩,⟨Z1789,(R Z5160 u38 38),Z1789,Z1789⟩,⟨(R (R u116 (R (R Z2697 u84 84) u114 114) 116) u124 124),Z5831,(R (R u116 (R (R Z2697 u84 84) u114 114) 116) u124 124),(R (R u116 (R (R Z2697 u84 84) u114 114) 116) u124 124)⟩⟩,⟨⟨(R Z189 u76 76),Z3733,(R (R Z6864 u44 44) u104 104),(R Z189 u76 76)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R (R Z4782 u84 84) u124 124),Z7596,(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z1980,(R (R Z5314 u22 22) u86 86),Z1980,Z1980⟩,⟨(R u49 Z2921 49),(R (R Z6084 u44 44) u70 70),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z459,(R Z4006 u96 96),Z7049,Z459⟩,⟨Z1333,(R (R Z4931 u76 76) u84 84),Z7737,Z1333⟩,⟨Z2229,(R (R Z5405 u22 22) u86 86),Z2229,Z2229⟩,⟨Z3184,Z6286,Z3184,Z3184⟩⟩,⟨⟨Z710,(R (R Z4262 u22 22) u86 86),(R (R Z7153 u44 44) u104 104),Z710⟩,⟨Z1491,(R Z5050 u76 76),Z1491,Z1491⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5715 u96 96) u124 124),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3270 63),Z6597,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3578,(R Z6772 u104 104),(R u1 Z37 1)⟩,⟨Z941,Z4632,Z7337,Z941⟩,⟨Z1822,Z5187,Z1822,Z1822⟩,⟨(R u113 Z2744 113),Z5883,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R Z6893 u70 70),(R u65 Z239 65)⟩,⟨Z1264,(R Z4838 u96 96),(R Z7638 u44 44),Z1264⟩,⟨Z2036,(R (R (R Z5338 u22 22) u86 86) u124 124),Z2036,Z2036⟩,⟨(R u42 Z2977 42),Z6131,(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4072 u76 76),Z7074,(R u15 Z518 15)⟩,⟨Z1370,(R (R (R (R Z4950 u22 22) u76 76) u86 86) u124 124),(R Z7761 u44 44),Z1370⟩,⟨Z2301,Z5430,Z2301,Z2301⟩,⟨Z3211,(R Z6423 u104 104),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4298 u22 22) u86 86),Z7180,(R u15 Z737 15)⟩,⟨(R Z1521 u22 22),(R (R Z5073 u22 22) u86 86),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2493,(R Z5747 u96 96),Z2493,Z2493⟩,⟨Z3327,(R (R Z6636 u44 44) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3635,Z6820,Z88⟩,⟨Z1038,(R Z4714 u124 124),(R Z7381 u104 104),Z1038⟩,⟨(R Z1892 u38 38),(R (R (R Z5205 u22 22) u84 84) u86 86),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R (R Z2801 u86 86) u114 114),Z5994,(R (R Z2801 u86 86) u114 114),(R (R Z2801 u86 86) u114 114)⟩⟩,⟨⟨(R u79 Z335 79),Z3847,(R Z6961 u70 70),(R u79 Z335 79)⟩,⟨Z1295,(R Z4872 u38 38),Z7666,Z1295⟩,⟨Z2095,(R (R Z5359 u22 22) u86 86),Z2095,Z2095⟩,⟨(R u63 Z3025 63),Z6166,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z590 u44 44),(R (R Z4127 u22 22) u86 86),(R Z7111 u104 104),(R Z590 u44 44)⟩,⟨Z1399,(R (R (R Z5003 u38 38) u76 76) u96 96),(R Z7802 u104 104),Z1399⟩,⟨Z2343,(R Z5558 u38 38),Z2343,Z2343⟩,⟨Z3227,Z6512,Z3227,Z3227⟩⟩,⟨⟨(R u79 Z755 79),Z4406,Z7227,(R u79 Z755 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5091 u96 96),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2532 113),Z5774,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R Z6676 u44 44),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z141,Z3684,Z6838,Z141⟩,⟨Z1142,(R (R Z4749 u76 76) u124 124),(R (R Z7469 u44 44) u104 104),Z1142⟩,⟨Z1919,(R (R Z5268 u38 38) u84 84),Z1919,Z1919⟩,⟨(R u127 Z2849 127),(R Z6042 u70 70),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z406,Z3880,(R (R Z7018 u70 70) u104 104),Z406⟩,⟨Z1317,(R Z4909 u76 76),Z7696,Z1317⟩,⟨(R u42 Z2146 42),(R (R Z5378 u22 22) u86 86),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u63 Z3127 63),Z6220,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z660 79),(R (R (R Z4190 u22 22) u84 84) u86 86),Z7129,(R u79 Z660 79)⟩,⟨(R (R (R Z1443 u76 76) u96 96) u124 124),(R (R Z5025 u38 38) u76 76),(R Z7836 u44 44),(R (R (R Z1443 u76 76) u96 96) u124 124)⟩,⟨Z2376,(R Z5648 u124 124),Z2376,Z2376⟩,⟨(R u127 Z3253 127),Z6555,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R (R Z810 u76 76) u96 96),Z4492,(R Z7252 u44 44),(R (R Z810 u76 76) u96 96)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5136 u124 124),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2608 49),(R Z5806 u38 38),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3462,(R (R Z6724 u70 70) u104 104),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,Z6753,(R u65 Z24 65)⟩,⟨Z917,(R Z4600 u38 38),Z7289,Z917⟩,⟨Z1798,(R Z5164 u38 38),Z1798,Z1798⟩,⟨(R u49 Z2707 49),Z5853,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3742,Z6870,(R (R Z193 u76 76) u84 84)⟩,⟨Z1235,(R (R (R Z4788 u22 22) u86 86) u96 96),(R Z7612 u104 104),Z1235⟩,⟨Z2002,(R (R Z5323 u22 22) u86 86),Z2002,Z2002⟩,⟨(R u113 Z2940 113),(R Z6094 u70 70),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u42 Z475 42),Z4026,Z7056,(R u42 Z475 42)⟩,⟨Z1337,(R (R (R Z4937 u22 22) u76 76) u86 86),(R Z7743 u44 44),Z1337⟩,⟨Z2238,(R (R Z5409 u22 22) u86 86),Z2238,Z2238⟩,⟨Z3192,Z6310,Z3192,Z3192⟩⟩,⟨⟨(R Z719 u70 70),(R (R (R Z4270 u22 22) u86 86) u96 96),(R Z7158 u44 44),(R Z719 u70 70)⟩,⟨Z1495,(R (R Z5056 u76 76) u124 124),Z1495,Z1495⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z5722 u38 38) u96 96),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3274 63),Z6608,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,Z6782,(R u1 Z41 1)⟩,⟨(R Z965 u84 84),Z4648,Z7342,(R Z965 u84 84)⟩,⟨(R u116 Z1847 116),(R Z5192 u124 124),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2755,Z5931,Z2755,Z2755⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z3811,(R Z6899 u70 70),(R (R Z270 u22 22) u38 38)⟩,⟨Z1282,(R (R Z4850 u38 38) u96 96),(R Z7645 u104 104),Z1282⟩,⟨Z2040,(R (R Z5342 u22 22) u86 86),Z2040,Z2040⟩,⟨(R u42 Z2984 42),Z6140,(R u42 Z2984 42),(R u42 Z2984 42)⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4088 u38 38) u76 76),Z7095,(R u79 Z550 79)⟩,⟨Z1377,(R Z4974 u76 76),Z7770,Z1377⟩,⟨Z2319,Z5439,Z2319,Z2319⟩,⟨Z3215,Z6436,Z3215,Z3215⟩⟩,⟨⟨(R u79 Z743 79),(R (R (R Z4306 u22 22) u86 86) u124 124),Z7187,(R u79 Z743 79)⟩,⟨Z1532,(R (R (R Z5077 u22 22) u86 86) u96 96),Z1532,Z1532⟩,⟨Z2503,(R (R Z5752 u96 96) u124 124),Z2503,Z2503⟩,⟨Z3357,(R Z6651 u104 104),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3642,(R Z6824 u44 44),(R u1 Z102 1)⟩,⟨(R Z1048 u22 22),(R Z4724 u124 124),(R Z7391 u44 44),(R Z1048 u22 22)⟩,⟨Z1897,(R (R Z5236 u84 84) u96 96),Z1897,Z1897⟩,⟨Z2806,Z6007,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z344 79),Z3860,(R (R Z6975 u70 70) u104 104),(R u79 Z344 79)⟩,⟨Z1299,Z4878,(R Z7672 u104 104),Z1299⟩,⟨Z2125,(R (R (R Z5363 u22 22) u86 86) u96 96),Z2125,Z2125⟩,⟨(R u127 Z3061 127),Z6184,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4144,Z7116,(R u15 Z622 15)⟩,⟨Z1403,(R (R Z5008 u76 76) u96 96),(R Z7811 u44 44),Z1403⟩,⟨Z2348,(R (R Z5599 u38 38) u96 96),Z2348,Z2348⟩,⟨(R u63 Z3235 63),Z6532,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4428 u96 96),Z7232,(R u15 Z760 15)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5104 u96 96),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2536 113),Z5782,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3432,(R Z6687 u44 44),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z158,Z3691,Z6842,Z158⟩,⟨(R u88 Z1156 88),(R Z4757 u96 96),Z7568,(R u88 Z1156 88)⟩,⟨Z1955,(R (R Z5279 u38 38) u84 84),Z1955,Z1955⟩,⟨(R (R Z2881 u24 24) u52 52),(R Z6062 u70 70),(R (R Z2881 u24 24) u52 52),(R (R Z2881 u24 24) u52 52)⟩⟩,⟨⟨(R u1 Z423 1),Z3885,(R (R Z7027 u44 44) u70 70),(R u1 Z423 1)⟩,⟨Z1321,(R Z4913 u76 76),(R (R Z7713 u44 44) u104 104),Z1321⟩,⟨(R u42 Z2156 42),(R (R (R Z5382 u22 22) u38 38) u86 86),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R u127 Z3151 127),Z6242,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z683,(R (R Z4212 u84 84) u96 96),Z7135,Z683⟩,⟨Z1452,(R Z5030 u76 76),(R Z7848 u44 44),Z1452⟩,⟨Z2383,(R Z5663 u38 38),Z2383,Z2383⟩,⟨(R u127 Z3257 127),Z6566,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4504,(R Z7258 u104 104),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1735 u38 38),(R Z5143 u96 96),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 (R u113 Z2622 113) 116),(R Z5810 u38 38),(R u116 (R u113 Z2622 113) 116),(R u116 (R u113 Z2622 113) 116)⟩,⟨Z3488,Z6731,Z3488,Z3488⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,Z6739,(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R Z4532 u96 96),Z7271,(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1763 u106 106) u114 114),Z5149,(R (R Z1763 u106 106) u114 114),(R (R Z1763 u106 106) u114 114)⟩,⟨(R u113 Z2634 113),(R (R Z5816 u38 38) u124 124),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨Z163,Z3706,(R Z6849 u104 104),Z163⟩,⟨Z1167,Z4763,Z7578,Z1167⟩,⟨(R (R Z1972 u70 70) u104 104),(R Z5288 u84 84),(R (R Z1972 u70 70) u104 104),(R (R Z1972 u70 70) u104 104)⟩,⟨(R u116 (R u88 Z2892 88) 116),(R Z6070 u70 70),(R u116 (R u88 Z2892 88) 116),(R u116 (R u88 Z2892 88) 116)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z3986 u22 22) u86 86),Z7042,(R u65 Z441 65)⟩,⟨Z1326,(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),Z7722,Z1326⟩,⟨(R Z2212 u44 44),(R (R (R Z5389 u22 22) u38 38) u86 86),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3163 127),Z6262,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z691,(R Z4252 u84 84),Z7143,Z691⟩,⟨Z1470,(R Z5035 u76 76),Z1470,Z1470⟩,⟨Z2394,Z5702,Z2394,Z2394⟩,⟨(R u127 Z3263 127),Z6579,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3543,Z6758,(R u65 Z29 65)⟩,⟨Z934,(R Z4610 u38 38),(R Z7300 u104 104),Z934⟩,⟨Z1812,(R Z5170 u124 124),Z1812,Z1812⟩,⟨(R u113 Z2727 113),Z5859,(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3759,Z6883,(R u1 Z201 1)⟩,⟨Z1248,(R (R Z4795 u22 22) u86 86),(R Z7625 u44 44),Z1248⟩,⟨Z2022,(R (R Z5330 u22 22) u86 86),Z2022,Z2022⟩,⟨(R u113 Z2953 113),Z6120,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R Z506 u76 76),Z4048,(R Z7063 u44 44),(R Z506 u76 76)⟩,⟨Z1343,(R (R (R Z4942 u22 22) u76 76) u86 86),(R Z7750 u104 104),Z1343⟩,⟨(R (R Z2290 u76 76) u106 106),(R (R Z5414 u22 22) u86 86),(R (R Z2290 u76 76) u106 106),(R (R Z2290 u76 76) u106 106)⟩,⟨Z3198,Z6336,Z3198,Z3198⟩⟩,⟨⟨(R u15 Z726 15),(R (R (R Z4279 u22 22) u38 38) u86 86),(R Z7166 u44 44),(R u15 Z726 15)⟩,⟨Z1503,(R Z5063 u84 84),Z1503,Z1503⟩,⟨Z2469,(R Z5728 u96 96),Z2469,Z2469⟩,⟨Z3317,Z6625,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3616,Z6806,(R u65 Z63 65)⟩,⟨Z973,Z4692,Z7356,Z973⟩,⟨(R u116 Z1858 116),(R (R (R (R Z5197 u22 22) u84 84) u86 86) u96 96),(R u116 Z1858 116),(R u116 Z1858 116)⟩,⟨(R (R Z2777 u22 22) u38 38),(R Z5954 u70 70),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z308 15),Z3823,(R (R Z6910 u70 70) u104 104),(R u15 Z308 15)⟩,⟨Z1288,Z4862,Z7651,Z1288⟩,⟨(R Z2051 u38 38),(R (R Z5349 u22 22) u86 86),(R Z2051 u38 38),(R Z2051 u38 38)⟩,⟨(R (R (R Z3015 u106 106) u114 114) u124 124),(R Z6150 u44 44),(R (R (R Z3015 u106 106) u114 114) u124 124),(R (R (R Z3015 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4104 u76 76),(R Z7102 u44 44),(R Z562 u76 76)⟩,⟨Z1389,(R Z4987 u76 76),(R Z7782 u44 44),Z1389⟩,⟨Z2330,Z5499,Z2330,Z2330⟩,⟨Z3220,(R Z6474 u44 44),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z748 79),(R Z4336 u38 38),(R Z7197 u44 44),(R u79 Z748 79)⟩,⟨(R (R Z1548 u86 86) u96 96),(R (R Z5083 u22 22) u86 86),(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨(R u49 Z2511 49),(R Z5758 u38 38),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3376,Z6659,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3651,Z6830,(R u65 Z118 65)⟩,⟨(R Z1070 u86 86),(R (R (R Z4735 u22 22) u76 76) u86 86),Z7424,(R Z1070 u86 86)⟩,⟨Z1906,(R (R Z5258 u84 84) u96 96),Z1906,Z1906⟩,⟨(R u63 Z2826 63),Z6015,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨Z366,Z3868,(R (R Z6987 u44 44) u70 70),Z366⟩,⟨Z1304,(R Z4896 u124 124),(R Z7681 u44 44),Z1304⟩,⟨(R Z2134 u106 106),(R (R (R Z5369 u22 22) u86 86) u96 96),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3084,Z6194,Z3084,Z3084⟩⟩,⟨⟨(R u79 Z646 79),Z4160,(R Z7121 u104 104),(R u79 Z646 79)⟩,⟨Z1411,(R Z5013 u76 76),(R Z7822 u104 104),Z1411⟩,⟨(R u42 Z2355 42),(R Z5607 u96 96),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 Z3244 63),(R Z6541 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u15 Z765 15),Z4454,(R Z7241 u104 104),(R u15 Z765 15)⟩,⟨(R Z1631 u24 24),Z5115,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u49 Z2547 49),(R Z5791 u38 38),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3446,Z6711,Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3510,(R Z6743 u44 44),(R u1 Z12 1)⟩,⟨Z888,(R Z4556 u38 38),(R Z7277 u104 104),Z888⟩,⟨Z1786,Z5156,Z1786,Z1786⟩,⟨(R (R u116 (R Z2694 u114 114) 116) u124 124),Z5827,(R (R u116 (R Z2694 u114 114) 116) u124 124),(R (R u116 (R Z2694 u114 114) 116) u124 124)⟩⟩,⟨⟨Z174,Z3719,(R Z6858 u44 44),Z174⟩,⟨(R u88 Z1218 88),(R (R (R Z4768 u22 22) u84 84) u86 86),(R Z7590 u104 104),(R u88 Z1218 88)⟩,⟨(R (R Z1976 u70 70) u104 104),(R Z5306 u84 84),(R (R Z1976 u70 70) u104 104),(R (R Z1976 u70 70) u104 104)⟩,⟨(R u116 (R u88 Z2903 88) 116),(R Z6080 u70 70),(R u116 (R u88 Z2903 88) 116),(R u116 (R u88 Z2903 88) 116)⟩⟩,⟨⟨(R u65 Z450 65),Z3998,(R Z7046 u104 104),(R u65 Z450 65)⟩,⟨Z1330,(R (R Z4927 u76 76) u84 84),(R Z7734 u104 104),Z1330⟩,⟨Z2219,(R (R Z5396 u22 22) u86 86),Z2219,Z2219⟩,⟨Z3175,(R Z6276 u44 44),Z3175,Z3175⟩⟩,⟨⟨Z704,(R (R Z4258 u22 22) u86 86),(R Z7147 u44 44),Z704⟩,⟨Z1481,(R Z5046 u76 76),Z1481,Z1481⟩,⟨(R Z2399 u106 106),(R (R Z5708 u38 38) u96 96),(R Z2399 u106 106),(R Z2399 u106 106)⟩,⟨(R u63 Z3267 63),(R Z6584 u44 44),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,Z6767,(R u65 Z34 65)⟩,⟨Z938,(R Z4620 u38 38),Z7332,Z938⟩,⟨Z1817,Z5182,Z1817,Z1817⟩,⟨(R u113 Z2738 113),(R Z5866 u124 124),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3763,(R Z6889 u70 70),(R u65 Z233 65)⟩,⟨Z1260,(R Z4827 u96 96),Z7633,Z1260⟩,⟨(R Z2028 u104 104),(R (R Z5335 u22 22) u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2961,Z6127,Z2961,Z2961⟩⟩,⟨⟨(R Z510 u106 106),(R (R (R Z4058 u22 22) u76 76) u86 86),Z7071,(R Z510 u106 106)⟩,⟨Z1364,(R (R (R Z4947 u22 22) u76 76) u86 86),Z7755,Z1364⟩,⟨(R (R (R Z2294 u76 76) u106 106) u124 124),(R Z5422 u38 38),(R (R (R Z2294 u76 76) u106 106) u124 124),(R (R (R Z2294 u76 76) u106 106) u124 124)⟩,⟨Z3208,Z6410,Z3208,Z3208⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z4290 u22 22) u86 86),Z7176,(R u15 Z733 15)⟩,⟨Z1513,(R Z5068 u84 84),Z1513,Z1513⟩,⟨Z2478,(R Z5739 u96 96),Z2478,Z2478⟩,⟨Z3324,(R Z6632 u104 104),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3620,Z6817,(R u65 Z70 65)⟩,⟨(R (R Z996 u24 24) u52 52),Z4708,(R Z7370 u104 104),(R (R Z996 u24 24) u52 52)⟩,⟨(R Z1866 u104 104),(R (R (R Z5202 u22 22) u84 84) u86 86),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨Z2782,Z5982,Z2782,Z2782⟩⟩,⟨⟨(R u79 Z328 79),Z3830,(R Z6920 u70 70),(R u79 Z328 79)⟩,⟨Z1292,(R Z4868 u38 38),Z7659,Z1292⟩,⟨(R Z2056 u38 38),(R (R (R Z5354 u22 22) u38 38) u86 86),(R Z2056 u38 38),(R Z2056 u38 38)⟩,⟨(R u63 Z3019 63),Z6156,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4120 u76 76),Z7108,(R Z587 u44 44)⟩,⟨Z1394,(R (R Z4993 u38 38) u76 76),Z7793,Z1394⟩,⟨Z2340,Z5531,Z2340,Z2340⟩,⟨Z3224,Z6495,Z3224,Z3224⟩⟩,⟨⟨(R u79 Z752 79),Z4376,(R Z7220 u104 104),(R u79 Z752 79)⟩,⟨Z1553,(R (R Z5087 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u49 Z2524 49),Z5764,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3394,Z6672,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3668,(R Z6834 u44 44),(R u65 Z129 65)⟩,⟨Z1075,(R Z4743 u76 76),(R Z7439 u44 44),Z1075⟩,⟨Z1913,(R (R Z5263 u84 84) u96 96),Z1913,Z1913⟩,⟨(R u127 Z2841 127),(R Z6030 u70 70),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u88 Z385 88),Z3877,(R Z7000 u70 70),(R u88 Z385 88)⟩,⟨Z1308,(R Z4903 u124 124),(R Z7690 u104 104),Z1308⟩,⟨(R u42 Z2143 42),(R (R (R Z5373 u22 22) u38 38) u86 86),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R (R Z3096 u44 44) u52 52),Z6212,(R (R Z3096 u44 44) u52 52),(R (R Z3096 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z657 79),Z4176,Z7126,(R u79 Z657 79)⟩,⟨Z1416,(R (R Z5021 u38 38) u76 76),(R Z7829 u104 104),Z1416⟩,⟨Z2364,Z5628,Z2364,Z2364⟩,⟨(R u127 Z3250 127),Z6548,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z786 79),(R Z4470 u96 96),Z7249,(R u79 Z786 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5124,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2551 49),(R Z5802 u38 38),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3456,(R Z6719 u70 70),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,Z6749,(R u65 Z21 65)⟩,⟨(R (R (R Z913 u84 84) u86 86) u114 114),(R Z4582 u124 124),(R Z7283 u44 44),(R (R (R Z913 u84 84) u86 86) u114 114)⟩,⟨Z1791,(R Z5161 u38 38),Z1791,Z1791⟩,⟨(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u124 124),(R Z5833 u124 124),(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u124 124),(R (R u116 (R (R Z2699 u84 84) u114 114) 116) u124 124)⟩⟩,⟨⟨(R Z190 u84 84),Z3735,(R Z6865 u104 104),(R Z190 u84 84)⟩,⟨(R (R u88 (R Z1232 u86 86) 88) u96 96),(R (R Z4785 u22 22) u86 86),Z7604,(R (R u88 (R Z1232 u86 86) 88) u96 96)⟩,⟨Z1983,(R (R Z5315 u22 22) u86 86),Z1983,Z1983⟩,⟨(R u49 Z2927 49),(R Z6086 u70 70),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨Z462,(R Z4014 u38 38),Z7051,Z462⟩,⟨Z1334,(R (R Z4932 u76 76) u84 84),Z7740,Z1334⟩,⟨Z2230,(R (R (R Z5406 u22 22) u86 86) u124 124),Z2230,Z2230⟩,⟨Z3186,Z6290,Z3186,Z3186⟩⟩,⟨⟨Z713,(R (R Z4263 u22 22) u86 86),(R Z7154 u104 104),Z713⟩,⟨Z1492,(R Z5051 u76 76),Z1492,Z1492⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z5717 u38 38) u96 96),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3271 63),Z6599,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3585,Z6777,(R u1 Z38 1)⟩,⟨Z943,Z4634,(R Z7338 u44 44),Z943⟩,⟨Z1825,(R Z5188 u124 124),Z1825,Z1825⟩,⟨(R u113 Z2745 113),Z5891,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3773,(R (R Z6894 u70 70) u104 104),(R Z244 u70 70)⟩,⟨Z1265,Z4845,Z7639,Z1265⟩,⟨Z2037,(R (R Z5339 u22 22) u86 86),Z2037,Z2037⟩,⟨Z2978,Z6132,Z2978,Z2978⟩⟩,⟨⟨(R u15 Z519 15),(R Z4076 u76 76),Z7076,(R u15 Z519 15)⟩,⟨Z1371,(R (R (R Z4951 u22 22) u76 76) u86 86),(R Z7762 u44 44),Z1371⟩,⟨Z2312,Z5431,Z2312,Z2312⟩,⟨Z3212,(R Z6430 u44 44),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z739 15),(R (R Z4300 u22 22) u86 86),(R Z7181 u104 104),(R u15 Z739 15)⟩,⟨(R Z1522 u22 22),(R (R Z5074 u22 22) u86 86),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2496,(R (R Z5748 u96 96) u124 124),Z2496,Z2496⟩,⟨Z3351,(R Z6639 u104 104),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3637,Z6821,(R u1 Z91 1)⟩,⟨(R Z1044 u22 22),(R Z4716 u124 124),(R Z7382 u104 104),(R Z1044 u22 22)⟩,⟨(R Z1893 u38 38),(R (R (R (R Z5206 u22 22) u84 84) u86 86) u124 124),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2802 u86 86) u114 114),Z5995,(R (R Z2802 u86 86) u114 114),(R (R Z2802 u86 86) u114 114)⟩⟩,⟨⟨(R u79 Z340 79),Z3854,(R Z6970 u70 70),(R u79 Z340 79)⟩,⟨Z1296,(R Z4873 u38 38),(R Z7667 u104 104),Z1296⟩,⟨Z2109,(R (R Z5360 u22 22) u86 86),Z2109,Z2109⟩,⟨(R u63 Z3037 63),Z6167,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z591 u44 44),(R (R Z4128 u22 22) u86 86),Z7112,(R Z591 u44 44)⟩,⟨Z1400,(R (R Z5004 u76 76) u96 96),(R Z7803 u44 44),Z1400⟩,⟨Z2344,Z5562,Z2344,Z2344⟩,⟨Z3228,(R Z6514 u44 44),Z3228,Z3228⟩⟩,⟨⟨(R u79 Z757 79),Z4419,Z7228,(R u79 Z757 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5093 u38 38),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2533 113),Z5775,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3417,(R Z6682 u44 44),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z146,Z3686,Z6839,Z146⟩,⟨(R Z1151 u24 24),(R Z4750 u76 76),(R Z7473 u104 104),(R Z1151 u24 24)⟩,⟨Z1920,(R Z5272 u84 84),Z1920,Z1920⟩,⟨(R u127 Z2852 127),(R Z6050 u70 70),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u1 Z414 1),Z3881,(R (R Z7021 u70 70) u104 104),(R u1 Z414 1)⟩,⟨Z1318,(R (R Z4910 u76 76) u96 96),(R Z7698 u104 104),Z1318⟩,⟨(R u42 Z2153 42),(R (R Z5379 u22 22) u86 86),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨(R u63 Z3128 63),Z6231,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z669,(R (R (R Z4191 u22 22) u84 84) u86 86),(R Z7130 u104 104),Z669⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124),(R (R Z5026 u38 38) u76 76),Z7839,(R (R (R (R Z1445 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2377,(R (R Z5654 u38 38) u96 96),Z2377,Z2377⟩,⟨(R u127 Z3254 127),Z6556,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z811,Z4496,Z7253,Z811⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5138 u96 96),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2609 49),(R Z5807 u38 38),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3463,(R (R Z6726 u44 44) u70 70),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3536,Z6754,(R u65 Z25 65)⟩,⟨Z922,(R Z4602 u38 38),Z7292,Z922⟩,⟨Z1799,Z5166,Z1799,Z1799⟩,⟨(R u49 Z2713 49),(R Z5855 u124 124),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨Z194,Z3746,Z6873,Z194⟩,⟨Z1236,(R (R Z4789 u22 22) u86 86),(R (R Z7613 u44 44) u104 104),Z1236⟩,⟨Z2003,(R (R (R Z5325 u22 22) u86 86) u124 124),Z2003,Z2003⟩,⟨(R u113 Z2943 113),(R Z6098 u70 70),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u42 Z478 42),Z4028,Z7057,(R u42 Z478 42)⟩,⟨Z1338,(R (R (R Z4938 u22 22) u76 76) u86 86),Z7744,Z1338⟩,⟨Z2240,(R (R (R Z5410 u22 22) u86 86) u124 124),Z2240,Z2240⟩,⟨Z3194,Z6311,Z3194,Z3194⟩⟩,⟨⟨Z720,(R (R (R Z4272 u22 22) u86 86) u96 96),Z7159,Z720⟩,⟨Z1496,(R (R (R Z5057 u22 22) u84 84) u86 86),Z1496,Z1496⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5723 u38 38) u96 96) u124 124),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3292 127),(R Z6610 u44 44),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3602,Z6783,(R u1 Z42 1)⟩,⟨(R Z966 u84 84),Z4676,Z7345,(R Z966 u84 84)⟩,⟨Z1848,(R (R (R Z5193 u22 22) u84 84) u86 86),Z1848,Z1848⟩,⟨Z2764,(R Z5935 u44 44),Z2764,Z2764⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3813,(R Z6900 u70 70),(R (R Z271 u22 22) u38 38)⟩,⟨Z1283,(R Z4855 u96 96),Z7646,Z1283⟩,⟨Z2047,(R (R (R Z5343 u22 22) u38 38) u86 86),Z2047,Z2047⟩,⟨Z2987,(R Z6143 u104 104),Z2987,Z2987⟩⟩,⟨⟨(R u79 Z551 79),(R Z4090 u76 76),Z7096,(R u79 Z551 79)⟩,⟨Z1381,(R Z4975 u76 76),Z7775,Z1381⟩,⟨Z2326,Z5442,Z2326,Z2326⟩,⟨Z3216,Z6448,Z3216,Z3216⟩⟩,⟨⟨(R u79 Z744 79),(R (R (R Z4308 u22 22) u86 86) u124 124),Z7190,(R u79 Z744 79)⟩,⟨Z1533,(R (R Z5078 u22 22) u86 86),Z1533,Z1533⟩,⟨(R Z2504 u104 104),(R Z5753 u38 38),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3359,(R Z6652 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3644,Z6825,(R u1 Z104 1)⟩,⟨Z1063,Z4728,Z7413,Z1063⟩,⟨Z1899,(R (R Z5238 u38 38) u84 84),Z1899,Z1899⟩,⟨(R u63 Z2814 63),Z6008,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z346 79),Z3861,(R (R Z6977 u44 44) u70 70),(R u79 Z346 79)⟩,⟨Z1300,Z4879,(R Z7673 u44 44),Z1300⟩,⟨Z2128,(R (R (R (R Z5364 u22 22) u38 38) u86 86) u96 96),Z2128,Z2128⟩,⟨(R u127 Z3062 127),Z6186,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4146 u96 96),Z7117,(R u15 Z630 15)⟩,⟨Z1404,(R (R Z5009 u76 76) u96 96),Z7814,Z1404⟩,⟨(R u42 Z2349 42),(R Z5600 u96 96),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u63 Z3237 63),Z6535,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4436 u38 38),(R Z7233 u44 44),(R u15 Z761 15)⟩,⟨(R Z1627 u24 24),(R Z5106 u38 38),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2537 113),Z5783,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3433,(R Z6688 u44 44),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z159,Z3696,(R Z6843 u44 44),Z159⟩,⟨(R u88 Z1158 88),Z4758,(R Z7571 u104 104),(R u88 Z1158 88)⟩,⟨Z1956,(R (R Z5281 u38 38) u84 84),Z1956,Z1956⟩,⟨(R Z2883 u24 24),(R Z6063 u70 70),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3886,(R (R Z7029 u44 44) u70 70),(R u1 Z426 1)⟩,⟨Z1322,(R Z4917 u76 76),(R Z7714 u104 104),Z1322⟩,⟨(R (R u42 Z2159 42) u44 44),(R (R (R Z5384 u22 22) u38 38) u86 86),(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨(R u127 Z3152 127),Z6246,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z685,(R (R Z4218 u38 38) u84 84),Z7136,Z685⟩,⟨Z1455,(R Z5031 u76 76),Z1455,Z1455⟩,⟨Z2384,Z5668,Z2384,Z2384⟩,⟨(R u127 Z3258 127),Z6567,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4510,(R Z7260 u44 44),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1751,(R Z5144 u96 96),Z1751,Z1751⟩,⟨(R u116 (R u113 Z2623 113) 116),(R Z5811 u38 38),(R u116 (R u113 Z2623 113) 116),(R u116 (R u113 Z2623 113) 116)⟩,⟨Z3489,Z6733,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3498,Z6740,(R u1 Z6 1)⟩,⟨Z864,(R (R Z4548 u96 96) u124 124),(R Z7272 u104 104),Z864⟩,⟨Z1765,Z5152,Z1765,Z1765⟩,⟨(R u113 Z2635 113),Z5824,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z164,Z3710,(R Z6851 u44 44),Z164⟩,⟨Z1168,Z4764,(R Z7583 u44 44),Z1168⟩,⟨(R (R Z1973 u70 70) u104 104),(R (R Z5290 u84 84) u124 124),(R (R Z1973 u70 70) u104 104),(R (R Z1973 u70 70) u104 104)⟩,⟨(R u116 Z2896 116),(R (R Z6075 u70 70) u104 104),(R u116 Z2896 116),(R u116 Z2896 116)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z3987 u22 22) u86 86),Z7043,(R u65 Z446 65)⟩,⟨Z1327,(R (R Z4923 u76 76) u84 84),(R Z7723 u44 44),Z1327⟩,⟨(R Z2214 u44 44),(R (R Z5393 u22 22) u86 86),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3164 127),(R Z6266 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z694,(R (R Z4254 u22 22) u86 86),Z7144,Z694⟩,⟨Z1471,(R Z5042 u76 76),Z1471,Z1471⟩,⟨(R Z2395 u106 106),(R Z5703 u124 124),(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨Z3264,Z6580,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3553,(R Z6759 u44 44),(R u65 Z30 65)⟩,⟨Z935,(R Z4612 u38 38),Z7321,Z935⟩,⟨Z1813,Z5178,Z1813,Z1813⟩,⟨(R u113 Z2731 113),Z5863,(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3760,(R Z6884 u70 70),(R u1 Z211 1)⟩,⟨Z1256,(R (R Z4796 u22 22) u86 86),(R Z7626 u44 44),Z1256⟩,⟨(R Z2024 u104 104),(R (R (R Z5331 u22 22) u38 38) u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2955 113),Z6124,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R (R Z507 u76 76) u106 106),(R Z4052 u76 76),Z7066,(R (R Z507 u76 76) u106 106)⟩,⟨Z1345,(R (R (R (R Z4943 u22 22) u38 38) u76 76) u86 86),(R Z7752 u104 104),Z1345⟩,⟨(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z5415 u22 22) u86 86) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124),(R (R (R Z2291 u76 76) u106 106) u124 124)⟩,⟨Z3199,Z6348,Z3199,Z3199⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z4280 u22 22) u38 38) u86 86),Z7169,(R u15 Z727 15)⟩,⟨Z1504,(R (R Z5064 u38 38) u84 84),Z1504,Z1504⟩,⟨(R Z2475 u44 44),(R (R Z5730 u96 96) u124 124),(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨Z3318,Z6627,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3617,Z6807,(R u65 Z64 65)⟩,⟨Z978,Z4694,(R Z7357 u44 44),Z978⟩,⟨Z1859,(R (R (R Z5198 u22 22) u84 84) u86 86),Z1859,Z1859⟩,⟨(R (R Z2778 u22 22) u38 38),Z5959,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z309 15),Z3826,(R Z6911 u70 70),(R u15 Z309 15)⟩,⟨Z1289,Z4863,(R Z7653 u104 104),Z1289⟩,⟨(R Z2052 u38 38),(R (R (R Z5350 u22 22) u86 86) u124 124),(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R (R Z3016 u106 106) u114 114),(R Z6151 u44 44),(R (R Z3016 u106 106) u114 114),(R (R Z3016 u106 106) u114 114)⟩⟩,⟨⟨Z577,(R Z4106 u76 76),Z7105,Z577⟩,⟨Z1390,(R (R Z4989 u76 76) u124 124),Z7786,Z1390⟩,⟨Z2331,Z5509,Z2331,Z2331⟩,⟨Z3221,(R Z6476 u44 44),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z749 79),Z4348,Z7215,(R u79 Z749 79)⟩,⟨(R Z1549 u96 96),(R (R Z5084 u22 22) u86 86),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u49 Z2514 49),(R (R Z5759 u38 38) u124 124),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3378,Z6660,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3661,Z6831,(R u65 Z126 65)⟩,⟨(R Z1071 u86 86),(R Z4738 u76 76),Z7426,(R Z1071 u86 86)⟩,⟨Z1907,(R (R (R Z5259 u38 38) u84 84) u96 96),Z1907,Z1907⟩,⟨(R u127 Z2834 127),Z6016,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3873,(R (R Z6994 u70 70) u104 104),(R Z374 u24 24)⟩,⟨Z1305,Z4897,Z7683,Z1305⟩,⟨Z2135,(R (R (R Z5370 u22 22) u86 86) u96 96),Z2135,Z2135⟩,⟨(R (R Z3092 u44 44) u52 52),Z6195,(R (R Z3092 u44 44) u52 52),(R (R Z3092 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z647 79),Z4168,Z7122,(R u79 Z647 79)⟩,⟨Z1412,(R Z5016 u76 76),(R (R Z7825 u44 44) u104 104),Z1412⟩,⟨Z2358,Z5609,Z2358,Z2358⟩,⟨(R u63 Z3247 63),(R Z6543 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z766 15),Z4456,(R Z7243 u44 44),(R u15 Z766 15)⟩,⟨Z1659,(R Z5116 u96 96),Z1659,Z1659⟩,⟨(R u49 Z2548 49),(R Z5792 u38 38),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3451,Z6712,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3512,Z6744,(R u1 Z18 1)⟩,⟨(R Z889 u22 22),Z4560,(R Z7278 u44 44),(R Z889 u22 22)⟩,⟨Z1787,(R Z5157 u38 38),Z1787,Z1787⟩,⟨(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u124 124),Z5828,(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u124 124),(R (R u116 (R (R Z2695 u84 84) u114 114) 116) u124 124)⟩⟩,⟨⟨Z180,Z3722,Z6862,Z180⟩,⟨(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96),(R (R Z4773 u84 84) u96 96),(R Z7592 u44 44),(R (R u88 (R (R Z1229 u84 84) u86 86) 88) u96 96)⟩,⟨Z1977,(R (R Z5312 u84 84) u124 124),Z1977,Z1977⟩,⟨Z2912,(R (R Z6082 u44 44) u70 70),Z2912,Z2912⟩⟩,⟨⟨(R u65 Z452 65),Z4000,Z7047,(R u65 Z452 65)⟩,⟨Z1331,(R (R (R Z4928 u38 38) u76 76) u84 84),Z7735,Z1331⟩,⟨Z2223,(R (R Z5403 u22 22) u86 86),Z2223,Z2223⟩,⟨Z3177,Z6278,Z3177,Z3177⟩⟩,⟨⟨Z707,(R (R Z4259 u22 22) u86 86),Z7151,Z707⟩,⟨Z1482,(R Z5047 u76 76),Z1482,Z1482⟩,⟨(R Z2400 u106 106),(R Z5712 u96 96),(R Z2400 u106 106),(R Z2400 u106 106)⟩,⟨(R u63 Z3268 63),Z6587,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z35,Z3572,Z6768,Z35⟩,⟨Z939,Z4626,Z7333,Z939⟩,⟨Z1818,Z5183,Z1818,Z1818⟩,⟨(R u113 Z2739 113),Z5867,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3764,(R Z6890 u70 70),(R u65 Z237 65)⟩,⟨Z1261,(R Z4829 u38 38),Z7635,Z1261⟩,⟨Z2029,(R (R Z5336 u22 22) u86 86),Z2029,Z2029⟩,⟨Z2965,Z6128,Z2965,Z2965⟩⟩,⟨⟨(R (R Z511 u76 76) u106 106),(R (R (R Z4060 u22 22) u76 76) u86 86),Z7072,(R (R Z511 u76 76) u106 106)⟩,⟨Z1366,(R (R (R Z4948 u22 22) u76 76) u86 86),Z7758,Z1366⟩,⟨Z2295,Z5423,Z2295,Z2295⟩,⟨Z3209,Z6411,Z3209,Z3209⟩⟩,⟨⟨(R u15 Z734 15),(R (R Z4294 u22 22) u86 86),Z7177,(R u15 Z734 15)⟩,⟨Z1516,(R (R Z5071 u84 84) u124 124),Z1516,Z1516⟩,⟨(R Z2479 u44 44),(R Z5742 u96 96),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨Z3325,(R (R Z6634 u44 44) u104 104),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3632,Z6818,(R u65 Z71 65)⟩,⟨Z1023,Z4710,(R Z7377 u104 104),Z1023⟩,⟨Z1871,(R (R (R Z5203 u22 22) u84 84) u86 86),Z1871,Z1871⟩,⟨Z2787,Z5986,Z2787,Z2787⟩⟩,⟨⟨(R u79 Z331 79),Z3831,(R (R Z6925 u70 70) u104 104),(R u79 Z331 79)⟩,⟨Z1293,(R Z4870 u38 38),(R Z7660 u104 104),Z1293⟩,⟨Z2083,(R (R Z5355 u22 22) u86 86),Z2083,Z2083⟩,⟨(R u63 Z3023 63),Z6161,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4125 u22 22) u86 86),Z7109,(R Z588 u44 44)⟩,⟨Z1397,(R Z5001 u76 76),(R Z7797 u104 104),Z1397⟩,⟨Z2341,(R (R Z5533 u38 38) u96 96),Z2341,Z2341⟩,⟨Z3225,Z6496,Z3225,Z3225⟩⟩,⟨⟨(R u79 Z753 79),(R Z4380 u96 96),(R Z7222 u44 44),(R u79 Z753 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5088,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2530 113),(R Z5766 u124 124),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R Z6674 u44 44),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3670,Z6835,(R u65 Z130 65)⟩,⟨Z1129,(R Z4745 u76 76),(R Z7446 u104 104),Z1129⟩,⟨Z1917,(R (R (R Z5266 u84 84) u96 96) u124 124),Z1917,Z1917⟩,⟨(R u127 Z2846 127),(R Z6034 u70 70),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u88 Z396 88),Z3878,(R Z7010 u70 70),(R u88 Z396 88)⟩,⟨Z1315,(R (R Z4904 u76 76) u84 84),Z7691,Z1315⟩,⟨(R u42 Z2144 42),(R (R Z5374 u22 22) u86 86),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R (R Z3097 u44 44) u52 52),(R Z6214 u44 44),(R (R Z3097 u44 44) u52 52),(R (R Z3097 u44 44) u52 52)⟩⟩,⟨⟨(R u79 Z658 79),Z4186,Z7127,(R u79 Z658 79)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u96 96),(R (R Z5023 u38 38) u76 76),(R Z7832 u104 104),(R (R (R Z1441 u76 76) u84 84) u96 96)⟩,⟨(R u42 Z2367 42),(R Z5630 u124 124),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3251 127),(R Z6551 u44 44),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z788 79),(R Z4480 u38 38),(R Z7250 u104 104),(R u79 Z788 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5129 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z5803 u38 38),Z2594,Z2594⟩,⟨Z3458,(R Z6720 u70 70),Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,Z6751,(R u65 Z22 65)⟩,⟨(R (R Z914 u84 84) u114 114),Z4586,(R Z7285 u44 44),(R (R Z914 u84 84) u114 114)⟩,⟨Z1796,(R Z5162 u38 38),Z1796,Z1796⟩,⟨Z2700,Z5834,Z2700,Z2700⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3737,(R Z6867 u104 104),(R (R Z191 u76 76) u84 84)⟩,⟨(R (R u88 (R Z1233 u84 84) 88) u96 96),(R (R Z4786 u22 22) u86 86),(R Z7607 u44 44),(R (R u88 (R Z1233 u84 84) 88) u96 96)⟩,⟨Z1989,(R (R (R Z5316 u22 22) u86 86) u96 96),Z1989,Z1989⟩,⟨(R u49 Z2930 49),(R Z6087 u70 70),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z465,(R Z4016 u38 38),Z7052,Z465⟩,⟨Z1335,(R (R (R Z4935 u76 76) u84 84) u124 124),(R Z7741 u104 104),Z1335⟩,⟨Z2236,(R (R Z5407 u22 22) u86 86),Z2236,Z2236⟩,⟨Z3188,Z6291,Z3188,Z3188⟩⟩,⟨⟨Z716,(R (R Z4264 u22 22) u86 86),(R Z7156 u104 104),Z716⟩,⟨Z1493,(R (R Z5052 u76 76) u124 124),Z1493,Z1493⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z5719 u38 38) u96 96),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3272 63),Z6600,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3589,Z6778,(R u1 Z39 1)⟩,⟨Z961,Z4636,Z7339,Z961⟩,⟨Z1831,Z5189,Z1831,Z1831⟩,⟨Z2750,Z5911,Z2750,Z2750⟩⟩,⟨⟨(R Z268 u22 22),Z3774,(R Z6895 u70 70),(R Z268 u22 22)⟩,⟨Z1267,Z4848,Z7641,Z1267⟩,⟨Z2038,(R (R Z5340 u22 22) u86 86),Z2038,Z2038⟩,⟨(R u42 Z2979 42),Z6135,(R u42 Z2979 42),(R u42 Z2979 42)⟩⟩,⟨⟨(R u15 Z525 15),(R (R Z4080 u76 76) u96 96),Z7078,(R u15 Z525 15)⟩,⟨Z1375,(R (R Z4968 u76 76) u96 96),Z7765,Z1375⟩,⟨Z2317,(R Z5432 u96 96),Z2317,Z2317⟩,⟨Z3213,(R Z6431 u44 44),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z4302 u22 22) u86 86),(R Z7183 u44 44),(R u15 Z741 15)⟩,⟨(R Z1525 u22 22),(R (R Z5075 u22 22) u86 86),(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R Z2501 u104 104),(R Z5749 u96 96),(R Z2501 u104 104),(R Z2501 u104 104)⟩,⟨Z3352,(R Z6640 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3639,(R Z6822 u104 104),(R u1 Z92 1)⟩,⟨(R Z1045 u22 22),Z4718,Z7387,(R Z1045 u22 22)⟩,⟨(R Z1894 u38 38),(R (R (R Z5207 u22 22) u84 84) u86 86),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R (R Z2804 u86 86) u114 114),(R Z6002 u104 104),(R (R Z2804 u86 86) u114 114),(R (R Z2804 u86 86) u114 114)⟩⟩,⟨⟨(R u79 Z341 79),Z3858,(R Z6971 u70 70),(R u79 Z341 79)⟩,⟨Z1297,(R (R Z4874 u38 38) u124 124),(R (R Z7668 u44 44) u104 104),Z1297⟩,⟨Z2121,(R (R (R Z5361 u22 22) u86 86) u124 124),Z2121,Z2121⟩,⟨(R u127 Z3056 127),Z6168,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z618,Z4140,(R Z7113 u44 44),Z618⟩,⟨Z1401,(R (R Z5006 u76 76) u96 96),Z7804,Z1401⟩,⟨Z2345,Z5577,Z2345,Z2345⟩,⟨Z3229,(R Z6516 u44 44),Z3229,Z3229⟩⟩,⟨⟨Z758,Z4420,Z7230,Z758⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5102,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2534 113),Z5779,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3418,(R Z6684 u44 44),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z147,Z3689,Z6840,Z147⟩,⟨(R Z1153 u24 24),(R (R Z4752 u22 22) u86 86),(R Z7479 u44 44),(R Z1153 u24 24)⟩,⟨Z1922,(R (R Z5275 u84 84) u124 124),Z1922,Z1922⟩,⟨Z2859,(R Z6054 u70 70),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z415 1),Z3882,(R (R Z7022 u44 44) u70 70),(R u1 Z415 1)⟩,⟨Z1319,(R Z4911 u76 76),Z7706,Z1319⟩,⟨(R u42 Z2154 42),(R (R (R Z5380 u22 22) u86 86) u124 124),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R u63 Z3136 63),Z6232,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z671,(R Z4202 u84 84),Z7131,Z671⟩,⟨(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124),(R (R (R Z5027 u38 38) u76 76) u124 124),(R Z7844 u44 44),(R (R (R (R Z1446 u76 76) u84 84) u96 96) u124 124)⟩,⟨Z2378,(R Z5659 u96 96),Z2378,Z2378⟩,⟨(R u127 Z3255 127),Z6562,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z4498,Z7255,(R u49 (R u1 Z821 1) 49)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5139 u38 38) u96 96),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),(R Z5808 u38 38),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3465,(R Z6727 u70 70),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3538,Z6755,(R u65 Z26 65)⟩,⟨Z923,(R Z4604 u38 38),Z7295,Z923⟩,⟨Z1800,Z5167,Z1800,Z1800⟩,⟨(R u49 Z2717 49),Z5856,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3749,(R Z6876 u44 44),(R u1 Z195 1)⟩,⟨Z1241,(R (R (R Z4790 u22 22) u38 38) u86 86),(R Z7617 u104 104),Z1241⟩,⟨Z2015,(R (R Z5327 u22 22) u86 86),Z2015,Z2015⟩,⟨(R u113 Z2946 113),(R Z6099 u70 70),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z480,Z4032,Z7058,Z480⟩,⟨Z1339,(R (R (R Z4939 u22 22) u76 76) u86 86),Z7747,Z1339⟩,⟨Z2241,(R (R Z5411 u22 22) u86 86),Z2241,Z2241⟩,⟨Z3195,Z6312,Z3195,Z3195⟩⟩,⟨⟨(R Z721 u70 70),(R (R Z4274 u22 22) u86 86),Z7162,(R Z721 u70 70)⟩,⟨Z1497,(R Z5059 u84 84),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z5724 u38 38) u96 96),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3293 127),(R Z6611 u44 44),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3613,(R Z6786 u104 104),(R u1 Z43 1)⟩,⟨(R Z967 u84 84),Z4678,(R Z7346 u104 104),(R Z967 u84 84)⟩,⟨(R u116 Z1852 116),(R (R (R Z5194 u22 22) u84 84) u86 86),(R u116 Z1852 116),(R u116 Z1852 116)⟩,⟨(R Z2774 u38 38),Z5938,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3814,(R Z6901 u70 70),(R (R Z272 u22 22) u38 38)⟩,⟨Z1285,(R (R Z4857 u96 96) u124 124),(R Z7647 u44 44),Z1285⟩,⟨Z2048,(R (R Z5344 u22 22) u86 86),Z2048,Z2048⟩,⟨Z2998,(R Z6144 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u79 Z555 79),(R Z4092 u76 76),Z7097,(R u79 Z555 79)⟩,⟨Z1382,(R (R Z4980 u76 76) u96 96),(R Z7776 u104 104),Z1382⟩,⟨Z2327,(R Z5443 u96 96),Z2327,Z2327⟩,⟨Z3217,Z6452,Z3217,Z3217⟩⟩,⟨⟨(R u79 Z745 79),(R (R Z4310 u22 22) u86 86),Z7191,(R u79 Z745 79)⟩,⟨Z1536,(R (R (R Z5079 u22 22) u38 38) u86 86),Z1536,Z1536⟩,⟨(R Z2505 u104 104),(R Z5755 u38 38),(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨Z3372,(R Z6654 u44 44),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3645,Z6827,(R u65 Z115 65)⟩,⟨Z1064,(R Z4732 u124 124),(R Z7416 u104 104),Z1064⟩,⟨Z1900,(R (R Z5245 u84 84) u124 124),Z1900,Z1900⟩,⟨(R u63 Z2815 63),(R Z6010 u44 44),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z353,Z3863,(R Z6978 u70 70),Z353⟩,⟨Z1301,Z4890,Z7674,Z1301⟩,⟨(R Z2130 u106 106),(R (R (R Z5365 u22 22) u86 86) u96 96),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3063 127),Z6188,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4152,Z7118,(R u15 Z634 15)⟩,⟨Z1406,(R (R (R Z5010 u76 76) u96 96) u124 124),(R (R Z7818 u44 44) u104 104),Z1406⟩,⟨Z2351,(R Z5604 u96 96),Z2351,Z2351⟩,⟨(R u63 Z3239 63),Z6538,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u15 Z762 15),Z4438,Z7234,(R u15 Z762 15)⟩,⟨(R Z1628 u24 24),Z5111,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2538 113),(R Z5784 u124 124),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3434,Z6696,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z160,Z3697,Z6844,Z160⟩,⟨(R u88 Z1159 88),(R Z4759 u38 38),(R Z7573 u44 44),(R u88 Z1159 88)⟩,⟨Z1958,(R (R Z5282 u38 38) u84 84),Z1958,Z1958⟩,⟨(R (R Z2884 u24 24) u52 52),(R Z6064 u70 70),(R (R Z2884 u24 24) u52 52),(R (R Z2884 u24 24) u52 52)⟩⟩,⟨⟨(R u65 Z434 65),Z3959,(R (R Z7030 u44 44) u70 70),(R u65 Z434 65)⟩,⟨Z1323,(R Z4918 u76 76),(R Z7716 u104 104),Z1323⟩,⟨Z2189,(R (R (R Z5386 u22 22) u38 38) u86 86),Z2189,Z2189⟩,⟨(R u127 Z3153 127),Z6250,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z688,(R Z4230 u84 84),(R Z7138 u104 104),Z688⟩,⟨Z1456,(R Z5032 u76 76),Z1456,Z1456⟩,⟨Z2388,(R (R Z5678 u38 38) u124 124),Z2388,Z2388⟩,⟨(R u127 Z3259 127),Z6568,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z4512,Z7264,(R u113 (R u65 Z847 65) 113)⟩,⟨(R (R Z1759 u106 106) u114 114),(R (R Z5146 u96 96) u124 124),(R (R Z1759 u106 106) u114 114),(R (R Z1759 u106 106) u114 114)⟩,⟨(R u116 (R u113 Z2624 113) 116),(R (R Z5812 u38 38) u124 124),(R u116 (R u113 Z2624 113) 116),(R u116 (R u113 Z2624 113) 116)⟩,⟨Z3491,Z6736,Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R Z6741 u104 104),(R u1 Z8 1)⟩,⟨(R Z885 u22 22),(R Z4550 u96 96),(R (R Z7273 u44 44) u104 104),(R Z885 u22 22)⟩,⟨Z1770,Z5153,Z1770,Z1770⟩,⟨(R u113 Z2636 113),Z5825,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨Z165,Z3716,Z6855,Z165⟩,⟨Z1171,(R Z4766 u124 124),Z7587,Z1171⟩,⟨(R (R Z1974 u70 70) u104 104),(R Z5302 u84 84),(R (R Z1974 u70 70) u104 104),(R (R Z1974 u70 70) u104 104)⟩,⟨(R u116 (R u88 Z2898 88) 116),(R Z6078 u70 70),(R u116 (R u88 Z2898 88) 116),(R u116 (R u88 Z2898 88) 116)⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3988 u22 22) u86 86),Z7044,(R u65 Z447 65)⟩,⟨Z1328,(R (R Z4924 u76 76) u84 84),(R Z7725 u44 44),Z1328⟩,⟨Z2217,(R (R Z5394 u22 22) u86 86),Z2217,Z2217⟩,⟨(R u127 Z3165 127),Z6270,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z695,(R (R Z4255 u22 22) u86 86),(R Z7145 u104 104),Z695⟩,⟨Z1478,(R Z5043 u76 76),Z1478,Z1478⟩,⟨(R Z2396 u106 106),Z5704,(R Z2396 u106 106),(R Z2396 u106 106)⟩,⟨(R u63 Z3265 63),(R Z6582 u44 44),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3557,Z6762,(R u65 Z31 65)⟩,⟨Z936,(R (R Z4614 u38 38) u124 124),(R Z7325 u104 104),Z936⟩,⟨Z1814,Z5179,Z1814,Z1814⟩,⟨(R u113 Z2732 113),(R Z5864 u124 124),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3761,(R Z6886 u70 70),(R u1 Z213 1)⟩,⟨Z1257,(R (R (R Z4797 u22 22) u86 86) u124 124),Z7629,Z1257⟩,⟨(R Z2025 u104 104),(R (R Z5332 u22 22) u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2956 113),Z6125,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z508 u76 76) u106 106),(R (R Z4054 u76 76) u84 84),Z7067,(R (R Z508 u76 76) u106 106)⟩,⟨Z1355,(R (R (R Z4944 u22 22) u76 76) u86 86),(R Z7753 u104 104),Z1355⟩,⟨(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R Z5416 u22 22) u86 86),(R (R (R Z2292 u76 76) u106 106) u124 124),(R (R (R Z2292 u76 76) u106 106) u124 124)⟩,⟨Z3200,Z6404,Z3200,Z3200⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4282 u22 22) u86 86),Z7172,(R u15 Z730 15)⟩,⟨Z1510,(R Z5065 u84 84),Z1510,Z1510⟩,⟨(R Z2476 u44 44),(R Z5731 u96 96),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨Z3320,Z6628,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,Z6808,(R u65 Z65 65)⟩,⟨Z984,Z4696,Z7361,Z984⟩,⟨(R u116 Z1860 116),(R (R (R (R Z5199 u22 22) u38 38) u84 84) u86 86),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R (R Z2779 u22 22) u38 38),Z5962,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u15 Z314 15),Z3828,(R (R Z6912 u44 44) u70 70),(R u15 Z314 15)⟩,⟨Z1290,Z4864,Z7654,Z1290⟩,⟨(R Z2053 u38 38),(R (R (R Z5352 u22 22) u86 86) u96 96),(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R (R (R Z3017 u106 106) u114 114) u124 124),(R Z6152 u44 44),(R (R (R Z3017 u106 106) u114 114) u124 124),(R (R (R Z3017 u106 106) u114 114) u124 124)⟩⟩,⟨⟨Z579,(R Z4108 u76 76),Z7106,Z579⟩,⟨Z1392,(R Z4990 u76 76),(R Z7789 u44 44),Z1392⟩,⟨Z2338,(R Z5510 u96 96),Z2338,Z2338⟩,⟨Z3222,Z6492,Z3222,Z3222⟩⟩,⟨⟨(R u79 Z750 79),Z4354,Z7216,(R u79 Z750 79)⟩,⟨(R (R Z1550 u86 86) u96 96),(R (R Z5085 u22 22) u86 86),(R (R Z1550 u86 86) u96 96),(R (R Z1550 u86 86) u96 96)⟩,⟨(R u49 Z2515 49),(R Z5760 u38 38),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3380,Z6669,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3663,(R Z6832 u104 104),(R u65 Z127 65)⟩,⟨(R Z1072 u86 86),(R (R Z4740 u76 76) u96 96),(R Z7427 u104 104),(R Z1072 u86 86)⟩,⟨Z1911,(R (R Z5260 u84 84) u96 96),Z1911,Z1911⟩,⟨(R u127 Z2837 127),Z6027,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3874,(R Z6995 u70 70),(R Z377 u24 24)⟩,⟨Z1306,Z4900,Z7684,Z1306⟩,⟨(R u42 Z2141 42),(R (R (R (R Z5371 u22 22) u86 86) u96 96) u124 124),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R Z3094 u44 44),Z6196,(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u79 Z648 79),Z4172,(R Z7123 u44 44),(R u79 Z648 79)⟩,⟨Z1413,(R Z5017 u76 76),(R (R Z7826 u44 44) u104 104),Z1413⟩,⟨(R u42 Z2360 42),(R (R Z5623 u38 38) u124 124),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3248 127),Z6546,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4464 u124 124),Z7247,(R u15 Z767 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5118 u38 38),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2549 49),(R (R Z5794 u38 38) u124 124),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3452,(R Z6713 u70 70),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3515,Z6746,(R u65 Z19 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4570,Z7279,(R (R Z911 u84 84) u86 86)⟩,⟨Z1788,(R Z5159 u38 38),Z1788,Z1788⟩,⟨(R u116 (R (R Z2696 u84 84) u114 114) 116),(R Z5830 u124 124),(R u116 (R (R Z2696 u84 84) u114 114) 116),(R u116 (R (R Z2696 u84 84) u114 114) 116)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3724,(R Z6863 u104 104),(R (R Z188 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96),(R (R Z4775 u38 38) u84 84),Z7595,(R (R u88 (R (R Z1230 u84 84) u86 86) 88) u96 96)⟩,⟨Z1978,(R (R Z5313 u22 22) u86 86),Z1978,Z1978⟩,⟨(R u49 Z2920 49),(R (R Z6083 u44 44) u70 70),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z455,Z4004,(R Z7048 u44 44),Z455⟩,⟨Z1332,(R (R Z4929 u76 76) u84 84),(R Z7736 u44 44),Z1332⟩,⟨Z2224,(R (R Z5404 u22 22) u86 86),Z2224,Z2224⟩,⟨Z3182,Z6280,Z3182,Z3182⟩⟩,⟨⟨Z709,(R (R Z4260 u22 22) u86 86),(R Z7152 u104 104),Z709⟩,⟨Z1483,(R (R Z5049 u76 76) u124 124),Z1483,Z1483⟩,⟨Z2401,(R Z5713 u96 96),Z2401,Z2401⟩,⟨(R u63 Z3269 63),Z6588,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3575,Z6769,(R u1 Z36 1)⟩,⟨Z940,Z4628,(R Z7336 u104 104),Z940⟩,⟨Z1819,Z5186,Z1819,Z1819⟩,⟨(R u113 Z2743 113),(R Z5879 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3765,(R Z6891 u70 70),(R u65 Z238 65)⟩,⟨Z1262,(R Z4836 u124 124),(R Z7636 u104 104),Z1262⟩,⟨Z2035,(R (R Z5337 u22 22) u86 86),Z2035,Z2035⟩,⟨(R u42 Z2968 42),Z6130,(R u42 Z2968 42),(R u42 Z2968 42)⟩⟩,⟨⟨Z512,(R Z4068 u76 76),Z7073,Z512⟩,⟨Z1369,(R (R (R Z4949 u22 22) u76 76) u86 86),(R Z7759 u44 44),Z1369⟩,⟨Z2300,Z5427,Z2300,Z2300⟩,⟨Z3210,Z6412,Z3210,Z3210⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z4296 u22 22) u86 86),Z7178,(R u15 Z735 15)⟩,⟨Z1519,(R Z5072 u84 84),Z1519,Z1519⟩,⟨Z2492,(R Z5743 u96 96),Z2492,Z2492⟩,⟨Z3326,(R (R Z6635 u44 44) u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3633,Z6819,(R Z87 u70 70)⟩,⟨Z1037,Z4712,(R (R Z7378 u44 44) u104 104),Z1037⟩,⟨Z1885,(R (R (R Z5204 u22 22) u84 84) u86 86),Z1885,Z1885⟩,⟨Z2793,Z5991,Z2793,Z2793⟩⟩,⟨⟨(R u79 Z334 79),Z3832,(R (R Z6927 u44 44) u70 70),(R u79 Z334 79)⟩,⟨Z1294,(R Z4871 u38 38),(R Z7662 u44 44),Z1294⟩,⟨(R u42 Z2084 42),(R (R Z5357 u22 22) u86 86),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u63 Z3024 63),Z6165,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4126 u22 22) u86 86),Z7110,(R Z589 u44 44)⟩,⟨Z1398,(R (R Z5002 u76 76) u96 96),(R (R Z7798 u44 44) u104 104),Z1398⟩,⟨Z2342,Z5550,Z2342,Z2342⟩,⟨Z3226,(R Z6507 u104 104),Z3226,Z3226⟩⟩,⟨⟨(R u79 Z754 79),(R Z4388 u38 38),Z7226,(R u79 Z754 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5090,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2531 113),Z5767,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z6675 u44 44),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z139,Z3682,Z6837,Z139⟩,⟨Z1141,(R Z4747 u76 76),Z7451,Z1141⟩,⟨Z1918,(R (R Z5267 u84 84) u96 96),Z1918,Z1918⟩,⟨(R u127 Z2847 127),(R Z6038 u70 70),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z401 u70 70) u104 104),Z3879,(R (R (R Z7017 u44 44) u70 70) u104 104),(R (R Z401 u70 70) u104 104)⟩,⟨Z1316,(R (R (R Z4905 u22 22) u76 76) u86 86),(R Z7692 u44 44),Z1316⟩,⟨(R u42 Z2145 42),(R (R Z5377 u22 22) u86 86),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨Z3124,(R Z6216 u44 44),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z659 79),Z4188,Z7128,(R u79 Z659 79)⟩,⟨(R (R (R Z1442 u84 84) u96 96) u124 124),(R (R Z5024 u38 38) u76 76),(R Z7833 u44 44),(R (R (R Z1442 u84 84) u96 96) u124 124)⟩,⟨(R Z2372 u38 38),Z5643,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3252 127),(R Z6552 u44 44),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z793 79),Z4484,Z7251,(R u79 Z793 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5134,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2607 49),(R (R Z5805 u38 38) u124 124),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3460,(R Z6721 u70 70),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,Z6752,(R u65 Z23 65)⟩,⟨(R (R Z915 u86 86) u114 114),(R Z4592 u38 38),(R Z7286 u44 44),(R (R Z915 u86 86) u114 114)⟩,⟨Z1797,(R (R Z5163 u38 38) u124 124),Z1797,Z1797⟩,⟨(R u49 Z2706 49),(R Z5837 u124 124),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3739,(R Z6868 u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96),(R (R Z4787 u22 22) u86 86),Z7611,(R (R u88 (R (R Z1234 u84 84) u86 86) 88) u96 96)⟩,⟨Z2001,(R (R (R Z5318 u22 22) u38 38) u86 86),Z2001,Z2001⟩,⟨(R u49 Z2932 49),(R Z6088 u70 70),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u42 Z472 42),Z4020,Z7055,(R u42 Z472 42)⟩,⟨Z1336,(R (R Z4936 u76 76) u84 84),Z7742,Z1336⟩,⟨Z2237,(R (R Z5408 u22 22) u86 86),Z2237,Z2237⟩,⟨Z3190,Z6292,Z3190,Z3190⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4266 u22 22) u86 86),(R Z7157 u104 104),(R Z718 u70 70)⟩,⟨Z1494,(R Z5053 u76 76),Z1494,Z1494⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5721 u38 38) u96 96),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3273 63),(R Z6603 u104 104),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3591,Z6781,(R u1 Z40 1)⟩,⟨(R Z964 u84 84),(R Z4642 u124 124),Z7341,(R Z964 u84 84)⟩,⟨Z1846,(R Z5190 u124 124),Z1846,Z1846⟩,⟨Z2753,Z5915,Z2753,Z2753⟩⟩,⟨⟨(R Z269 u38 38),Z3810,(R (R Z6896 u44 44) u70 70),(R Z269 u38 38)⟩,⟨Z1268,(R Z4849 u96 96),Z7642,Z1268⟩,⟨Z2039,(R (R (R Z5341 u22 22) u86 86) u96 96),Z2039,Z2039⟩,⟨(R u42 Z2981 42),Z6136,(R u42 Z2981 42),(R u42 Z2981 42)⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z4086 u38 38) u76 76),Z7081,(R u15 Z531 15)⟩,⟨Z1376,(R Z4973 u76 76),Z7768,Z1376⟩,⟨Z2318,(R Z5434 u38 38),Z2318,Z2318⟩,⟨Z3214,(R Z6432 u44 44),Z3214,Z3214⟩⟩,⟨⟨(R u79 Z742 79),(R (R Z4304 u22 22) u86 86),Z7186,(R u79 Z742 79)⟩,⟨(R Z1526 u22 22),(R (R Z5076 u22 22) u86 86),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R Z2502 u104 104),(R (R Z5750 u96 96) u124 124),(R Z2502 u104 104),(R Z2502 u104 104)⟩,⟨Z3353,(R Z6647 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3641,Z6823,(R u1 Z100 1)⟩,⟨(R Z1046 u22 22),Z4720,(R Z7390 u44 44),(R Z1046 u22 22)⟩,⟨(R Z1896 u38 38),(R (R Z5224 u84 84) u96 96),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R (R Z2805 u86 86) u114 114),(R Z6003 u104 104),(R (R Z2805 u86 86) u114 114),(R (R Z2805 u86 86) u114 114)⟩⟩,⟨⟨(R u79 Z343 79),Z3859,(R Z6972 u70 70),(R u79 Z343 79)⟩,⟨Z1298,(R Z4875 u38 38),(R Z7671 u104 104),Z1298⟩,⟨Z2122,(R (R Z5362 u22 22) u86 86),Z2122,Z2122⟩,⟨(R u127 Z3057 127),Z6170,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4142,Z7114,(R u15 Z621 15)⟩,⟨Z1402,(R (R Z5007 u76 76) u96 96),Z7807,Z1402⟩,⟨Z2347,(R Z5587 u96 96),Z2347,Z2347⟩,⟨(R u63 Z3233 63),Z6519,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z759 15),Z4424,(R Z7231 u104 104),(R u15 Z759 15)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5103,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2535 113),(R Z5781 u124 124),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3420,(R Z6686 u44 44),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z156,Z3690,(R Z6841 u104 104),Z156⟩,⟨(R Z1154 u24 24),Z4756,Z7567,(R Z1154 u24 24)⟩,⟨Z1923,(R (R Z5277 u38 38) u84 84),Z1923,Z1923⟩,⟨Z2873,(R Z6058 u70 70),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z420 1),Z3883,(R Z7026 u70 70),(R u1 Z420 1)⟩,⟨Z1320,(R (R Z4912 u38 38) u76 76),(R Z7707 u44 44),Z1320⟩,⟨(R u42 Z2155 42),(R (R Z5381 u22 22) u86 86),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨(R u63 Z3140 63),Z6234,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z676,(R (R Z4210 u84 84) u96 96),(R Z7132 u44 44),Z676⟩,⟨Z1447,(R (R Z5028 u38 38) u76 76),(R Z7845 u44 44),Z1447⟩,⟨Z2382,(R (R Z5661 u96 96) u124 124),Z2382,Z2382⟩,⟨(R u127 Z3256 127),Z6563,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4500,Z7256,(R u49 (R u1 Z827 1) 49)⟩,⟨Z1712,(R Z5142 u96 96),Z1712,Z1712⟩,⟨(R u116 (R u113 Z2621 113) 116),(R (R Z5809 u38 38) u124 124),(R u116 (R u113 Z2621 113) 116),(R u116 (R u113 Z2621 113) 116)⟩,⟨Z3467,(R Z6730 u70 70),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3539,Z6756,(R u65 Z27 65)⟩,⟨Z924,(R Z4606 u38 38),Z7296,Z924⟩,⟨Z1808,Z5168,Z1808,Z1808⟩,⟨(R u49 Z2718 49),Z5857,(R u49 Z2718 49),(R u49 Z2718 49)⟩⟩,⟨⟨(R u1 Z199 1),Z3756,(R Z6877 u44 44),(R u1 Z199 1)⟩,⟨Z1242,(R (R Z4791 u22 22) u86 86),(R Z7618 u44 44),Z1242⟩,⟨Z2016,(R (R Z5328 u22 22) u86 86),Z2016,Z2016⟩,⟨(R u113 Z2947 113),Z6104,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z491,Z4034,(R Z7061 u104 104),Z491⟩,⟨Z1340,(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z7748 u104 104),Z1340⟩,⟨Z2273,(R (R Z5412 u22 22) u86 86),Z2273,Z2273⟩,⟨Z3196,(R Z6323 u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z722 u70 70),(R (R Z4276 u22 22) u86 86),(R Z7163 u44 44),(R Z722 u70 70)⟩,⟨Z1499,(R Z5061 u84 84),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5726 u96 96),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3298 127),(R Z6612 u44 44),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,(R Z6788 u44 44),(R u1 Z44 1)⟩,⟨Z969,Z4680,(R Z7348 u44 44),Z969⟩,⟨Z1853,(R (R (R Z5195 u22 22) u84 84) u86 86),Z1853,Z1853⟩,⟨(R Z2775 u22 22),Z5939,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3816,(R Z6905 u70 70),(R (R Z273 u22 22) u38 38)⟩,⟨Z1286,(R Z4858 u96 96),Z7648,Z1286⟩,⟨Z2049,(R (R Z5346 u22 22) u86 86),Z2049,Z2049⟩,⟨(R (R (R Z3012 u106 106) u114 114) u124 124),Z6147,(R (R (R Z3012 u106 106) u114 114) u124 124),(R (R (R Z3012 u106 106) u114 114) u124 124)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4098 u76 76),Z7099,(R u79 Z556 79)⟩,⟨Z1387,(R (R Z4982 u38 38) u76 76),(R (R Z7777 u44 44) u104 104),Z1387⟩,⟨Z2328,(R Z5463 u96 96),Z2328,Z2328⟩,⟨Z3218,Z6454,Z3218,Z3218⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4312 u22 22) u86 86),Z7192,(R u79 Z746 79)⟩,⟨Z1545,(R (R Z5080 u22 22) u86 86),Z1545,Z1545⟩,⟨(R u49 Z2509 49),(R Z5756 u38 38),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3373,(R Z6655 u44 44),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3647,Z6828,(R u65 Z116 65)⟩,⟨Z1065,(R Z4733 u76 76),Z7422,Z1065⟩,⟨Z1901,(R (R Z5247 u84 84) u96 96),Z1901,Z1901⟩,⟨(R u63 Z2820 63),(R Z6011 u44 44),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨Z354,Z3864,(R Z6980 u70 70),Z354⟩,⟨Z1302,Z4893,Z7677,Z1302⟩,⟨(R Z2131 u106 106),(R (R (R Z5367 u22 22) u86 86) u96 96),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3068 u124 124),Z6190,(R Z3068 u124 124),(R Z3068 u124 124)⟩⟩,⟨⟨Z643,(R Z4156 u38 38),Z7119,Z643⟩,⟨Z1407,(R (R Z5011 u76 76) u96 96),(R Z7819 u104 104),Z1407⟩,⟨Z2352,(R Z5605 u96 96),Z2352,Z2352⟩,⟨(R u63 Z3241 63),Z6539,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z763 15),Z4440,Z7236,(R u15 Z763 15)⟩,⟨Z1629,Z5112,Z1629,Z1629⟩,⟨(R (R u113 Z2540 113) u114 114),Z5785,(R (R u113 Z2540 113) u114 114),(R (R u113 Z2540 113) u114 114)⟩,⟨Z3436,Z6699,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z161,Z3701,Z6846,Z161⟩,⟨(R u88 Z1161 88),Z4760,Z7574,(R u88 Z1161 88)⟩,⟨Z1967,(R (R (R Z5283 u38 38) u84 84) u124 124),Z1967,Z1967⟩,⟨(R u116 Z2886 116),(R Z6066 u70 70),(R u116 Z2886 116),(R u116 Z2886 116)⟩⟩,⟨⟨(R u65 Z437 65),(R Z3976 u76 76),Z7040,(R u65 Z437 65)⟩,⟨Z1324,(R (R Z4919 u76 76) u124 124),(R Z7717 u104 104),Z1324⟩,⟨(R Z2210 u44 44),(R (R (R Z5387 u22 22) u38 38) u86 86),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u127 Z3154 127),Z6254,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z689,(R Z4236 u84 84),Z7139,Z689⟩,⟨Z1464,(R Z5033 u76 76),Z1464,Z1464⟩,⟨Z2389,Z5694,Z2389,Z2389⟩,⟨(R u127 Z3260 127),(R Z6574 u104 104),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4522 u96 96),(R Z7265 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1760 u106 106),(R Z5147 u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R u113 Z2632 113),(R Z5813 u38 38),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3493,Z6737,Z3493,Z3493⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36846 ok36846)
