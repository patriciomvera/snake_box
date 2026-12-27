import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28576 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 117658683621420) (lf 57349) (lf 57349)) (node (lf 1053944578863022218) (lf 131954818023468) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51132995625029) (lf 666609717040283660) (lf 51132995625029) (lf 51132995625029)) (node (lf 1121531563521802424) (lf 8117396136133673811988) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 13490004103) (lf 117661435977814) (lf 13490004103) (lf 13490004103)) (node (lf 135802102669463) (lf 105561438289972) (lf 135802102669463) (lf 135802102669463)) (node (lf 1810525) (lf 1062954526560845862) (lf 1810525) (lf 1810525)) (node (lf 3219847) (lf 891816091318796348) (lf 3219847) (lf 3219847))) (node (node (lf 10403094675) (lf 1080973871396290576) (lf 10403094675) (lf 10403094675)) (node (lf 1564855) (lf 112162669297722) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 129749620686943) (lf 15503777959) (lf 15503777959)) (node (lf 3547567) (lf 9003074050948594499626) (lf 3547567) (lf 3547567))) (node (node (lf 120958896734348) (lf 1116998268757737496) (lf 120958896734348) (lf 120958896734348)) (node (lf 12175328519691862294538) (lf 13691224148) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7852679251) (lf 765702106002046988) (lf 7852679251) (lf 7852679251)) (node (lf 3457393) (lf 990899677141106756) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1597575) (lf 1080959579020197934) (lf 1597575) (lf 1597575)) (node (lf 16040452263) (lf 136347495596076) (lf 16040452263) (lf 16040452263)) (node (lf 102762974726248130400632900) (lf 1098955282677751820) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 68727732019261) (lf 8117540251321749930004) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 11476787339) (lf 1117012565295038554) (lf 11476787339) (lf 11476787339)) (node (lf 35737953542169) (lf 963883575726948404) (lf 35737953542169) (lf 35737953542169)) (node (lf 1802456) (lf 1062954527366152242) (lf 1802456) (lf 1802456)) (node (lf 3490065) (lf 108862657855558) (lf 3490065) (lf 3490065))) (node (node (lf 1237015) (lf 3490021400) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 112163071950912) (lf 1614019) (lf 1614019)) (node (lf 15906726091) (lf 9002677715489687502856) (lf 15906726091) (lf 15906726091)) (node (lf 3260747) (lf 9002857885863061717048) (lf 3260747) (lf 3260747))) (node (node (lf 1564823) (lf 113255335444504) (lf 1564823) (lf 1564823)) (node (lf 130306960629957) (lf 8855419053356566134862) (lf 130306960629957) (lf 130306960629957)) (node (lf 66528305913909) (lf 8707610877302113878028) (lf 66528305913909) (lf 66528305913909)) (node (lf 3391869) (lf 9003002018643323879512) (lf 3391869) (lf 3391869)))) (node (node (node (lf 11074084997) (lf 112163273752630) (lf 11074084997) (lf 11074084997)) (node (lf 92484965266054652776169490) (lf 1080973873409556526) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 972895731106496662) (lf 1098959680724262932) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 1007735) (lf 828755800930844714) (lf 1007735) (lf 1007735))) (node (node (lf 13758505101) (lf 981863889643962384) (lf 13758505101) (lf 13758505101)) (node (lf 103916399648923) (lf 837769591886659638) (lf 103916399648923) (lf 103916399648923)) (node (lf 1990887) (lf 972885278027612228) (lf 1990887) (lf 1990887)) (node (lf 3260711) (lf 1098999266364260444) (lf 3260711) (lf 3260711))) (node (node (lf 48932092846101) (lf 102258474123288) (lf 48932092846101) (lf 48932092846101)) (node (lf 8412634141899923931268) (lf 119860459274330) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507057873101) (lf 6936723444023752441864) (lf 132507057873101) (lf 132507057873101)) (node (lf 3359063) (lf 9002956965054864048184) (lf 3359063) (lf 3359063))) (node (node (lf 56628540203047) (lf 102258474123308) (lf 56628540203047) (lf 56628540203047)) (node (lf 113813078204559) (lf 981902374833176662) (lf 113813078204559) (lf 113813078204559)) (node (lf 16712130803) (lf 1098955282677825548) (lf 16712130803) (lf 16712130803)) (lf 819744752043212816))) (node (node (node (lf 13355786375) (lf 13691846819) (lf 13355786375) (lf 13355786375)) (node (lf 33538661834773) (lf 1080963973643681844) (lf 33538661834773) (lf 33538661834773)) (node (lf 16711885001) (lf 115459727548498) (lf 16711885001) (lf 16711885001)) (node (lf 2105473) (lf 972875387053473842) (lf 2105473) (lf 2105473))) (node (node (lf 13892968591) (lf 963849490866274320) (lf 13892968591) (lf 13892968591)) (node (lf 33539064504365) (lf 963882482657837110) (lf 33539064504365) (lf 33539064504365)) (node (lf 15906676933) (lf 111057654505546) (lf 15906676933) (lf 15906676933)) (node (lf 3375413) (lf 7748515307749944885286) (lf 3375413) (lf 3375413))) (node (node (lf 14698111115) (lf 100061195714584) (lf 14698111115) (lf 14698111115)) (node (lf 8486430125394151096454) (lf 1080981571735781462) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943823) (lf 7748515291257270468616) (lf 16040943823) (lf 16040943823)) (node (lf 3162467) (lf 9002956967253887303740) (lf 3162467) (lf 3162467))) (node (node (lf 1515685) (lf 112162668757036) (lf 1515685) (lf 1515685)) (node (lf 102158438020456222141603906) (lf 860290892048072712) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 66527500640313) (lf 6789149498030877360148) (lf 66527500640313) (lf 66527500640313)) (lf 102265520603160)))) (node (node (node (node (lf 90119) (lf 95668450787374) (lf 90119) (lf 90119)) (node (lf 59926403964941) (lf 117661435084844) (lf 59926403964941) (lf 59926403964941)) (node (lf 46734814781461) (lf 765688908842614796) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389615731) (lf 7231970434992514236436) (lf 8389615731) (lf 8389615731))) (node (node (lf 900799099506311300) (lf 136353133387896) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7010591510958326464662) (lf 119860189937716) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 191323345494106) (lf 860288695306485802) (lf 191323345494106) (lf 191323345494106)) (node (lf 3293443) (lf 990895283121127484) (lf 3293443) (lf 3293443))) (node (node (lf 14161207443) (lf 112159850397712) (lf 14161207443) (lf 14161207443)) (node (lf 11806492703664705601592) (lf 112163609378880) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 13282196226605860044900) (lf 738667313829609480) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3260741) (lf 9002839868166017318962) (lf 3260741) (lf 3260741))) (node (node (lf 778273) (lf 13422460952) (lf 778273) (lf 778273)) (node (lf 129207314784459) (lf 1117012568046501978) (lf 129207314784459) (lf 129207314784459)) (node (lf 16846332147) (lf 882795696313892876) (lf 16846332147) (lf 16846332147)) (node (lf 3277173) (lf 9003074065242245660740) (lf 3277173) (lf 3277173)))) (node (node (node (lf 1335443) (lf 13691543604) (lf 1335443) (lf 1335443)) (node (lf 8781505959233624260750) (lf 136347764326444) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1761367) (lf 860285395295158292) (lf 1761367) (lf 1761367)) (node (lf 68727329235005) (lf 765703207124287526) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 13624500363) (lf 136350381604984) (lf 13624500363) (lf 13624500363)) (node (lf 12953526455) (lf 131948912214068) (lf 12953526455) (lf 12953526455)) (node (lf 843877) (lf 891817741928415288) (lf 843877) (lf 843877)) (node (lf 3326229) (lf 1062960573740580938) (lf 3326229) (lf 3326229))) (node (node (lf 12282159251) (lf 13690568728) (lf 12282159251) (lf 12282159251)) (node (lf 1613893) (lf 927847084676726848) (lf 1613893) (lf 1613893)) (node (lf 16846250187) (lf 828752500516913160) (lf 16846250187) (lf 16846250187)) (node (lf 3211601) (lf 882806689014251576) (lf 3211601) (lf 3211601))) (node (node (lf 4362346521) (lf 131948912214040) (lf 4362346521) (lf 4362346521)) (node (lf 1062970472097464516) (lf 1117005965608026190) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 136355885498596) (lf 9002812825677532119052) (lf 136355885498596) (lf 136355885498596)) (lf 3506557))) (node (node (node (lf 13221601413) (lf 864793393975787578) (lf 13221601413) (lf 13221601413)) (node (lf 102816619585683) (lf 927837186387722286) (lf 102816619585683) (lf 102816619585683)) (node (lf 1777753) (lf 93469494992938) (lf 1777753) (lf 1777753)) (node (lf 115457138689183988937637950) (lf 945849391242690602) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1140973575) (lf 819734300642869264) (lf 1140973575) (lf 1140973575)) (node (lf 102816351084699) (lf 918839889314185270) (lf 102816351084699) (lf 102816351084699)) (node (lf 1925283) (lf 1062957271447494724) (lf 1925283) (lf 1925283)) (node (lf 3195179) (lf 6789167522324991524902) (lf 3195179) (lf 3195179))) (node (node (lf 84628054252200188107210760) (lf 113254932578328) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 47834057990151) (lf 113263120121934) (lf 47834057990151) (lf 47834057990151)) (node (lf 1080994218402152652) (lf 9002812823478508863496) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3178841) (lf 9002983986652628320312) (lf 3178841) (lf 3178841))) (node (node (lf 88859811120685952352403462) (lf 113254932578348) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 130855776895118) (lf 12819136607) (lf 130855776895118) (lf 130855776895118)) (node (lf 16577880279) (lf 801730903557947412) (lf 16577880279) (lf 16577880279)) (lf 112161125957648))) (node (node (node (lf 13355901063) (lf 117661167542358) (lf 13355901063) (lf 13355901063)) (node (lf 64325524332597) (lf 112162668757044) (lf 64325524332597) (lf 64325524332597)) (node (lf 67626072694811) (lf 120957285687388) (lf 67626072694811) (lf 67626072694811)) (node (lf 8658034801) (lf 1098976176620077106) (lf 8658034801) (lf 8658034801))) (node (node (lf 1140957193) (lf 79173159125008) (lf 1140957193) (lf 1140957193)) (node (lf 68723839311925) (lf 9150666024534118629430) (lf 68723839311925) (lf 68723839311925)) (node (lf 15369543845) (lf 972892974609006674) (lf 15369543845) (lf 15369543845)) (node (lf 3359031) (lf 9002956955159259398182) (lf 3359031) (lf 3359031))) (node (node (lf 14832328853) (lf 100063880069144) (lf 14832328853) (lf 14832328853)) (node (lf 110514274869385) (lf 119860190216282) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040714415) (lf 9002956938666584981512) (lf 16040714415) (lf 16040714415)) (node (lf 3211625) (lf 1098981670956892220) (lf 3211625) (lf 3211625))) (node (node (lf 101166211170440) (lf 112163071459372) (lf 101166211170440) (lf 101166211170440)) (node (lf 133605361377491) (lf 891787499385962504) (lf 133605361377491) (lf 133605361377491)) (node (lf 113643491687329514818043960) (lf 8707610881700160389140) (lf 113643491687329514818043960) (lf 113643491687329514818043960)) (lf 13691805720)))) (node (node (node (node (lf 1106053) (lf 112161864310830) (lf 1106053) (lf 1106053)) (node (lf 1351139265865949196) (lf 13691224108) (lf 1351139265865949196) (lf 1351139265865949196)) (node (lf 51133264076821) (lf 891789698409218060) (lf 51133264076821) (lf 51133264076821)) (node (lf 8255135803) (lf 7969876226739257507860) (lf 8255135803) (lf 8255135803))) (node (node (lf 2885804043) (lf 963883580894396494) (lf 2885804043) (lf 2885804043)) (node (lf 9076653868811560468630) (lf 113263388508212) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1810651) (lf 972870984376451114) (lf 1810651) (lf 1810651)) (node (lf 3211529) (lf 891820489365307460) (lf 3211529) (lf 3211529))) (node (node (lf 7748434236364146507923) (lf 112159850725392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953559225) (lf 1080973874617516096) (lf 12953559225) (lf 12953559225)) (node (lf 1621361844068098150) (lf 6936606350433440595976) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3211591) (lf 1098976173398753330) (lf 3211591) (lf 3211591))) (node (node (lf 778267) (lf 13422788632) (lf 778267) (lf 778267)) (node (lf 8634058123378647646346) (lf 136353133068408) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 16577880243) (lf 972867688861466636) (lf 16577880243) (lf 16577880243)) (node (lf 3408249) (lf 8117513259410799607882) (lf 3408249) (lf 3408249)))) (node (node (node (lf 872488965) (lf 119857706909748) (lf 872488965) (lf 872488965)) (node (lf 1581201) (lf 95663149187118) (lf 1581201) (lf 1581201)) (node (lf 103367511432038939215052822) (lf 891794096455729172) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 114852675792889672658288700) (lf 882796797436133414) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 9887652990688889487364) (lf 819734300642705424) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 136352328261814) (lf 1080981565829988404) (lf 136352328261814) (lf 136352328261814)) (node (lf 942187) (lf 882810542942093372) (lf 942187) (lf 942187)) (node (lf 3244315) (lf 115459727622226) (lf 3244315) (lf 3244315))) (node (node (lf 14429905047) (lf 131948911886360) (lf 14429905047) (lf 14429905047)) (node (lf 11953940565910645915652) (lf 105561438453824) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1941613) (lf 909817293809729544) (lf 1941613) (lf 1941613)) (node (lf 3342673) (lf 9002902921859335503928) (lf 3342673) (lf 3342673))) (node (node (lf 417827) (lf 1117010363385823256) (lf 417827) (lf 417827)) (node (lf 8707854107422429315212) (lf 117656066375764) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443654372) (lf 828739304229896204) (lf 16443654372) (lf 16443654372)) (lf 3408255))) (node (node (node (lf 7231862348606289805445) (lf 1116994973108994106) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 837769598262853778) (lf 1116988373153251374) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 66526426865689) (lf 103365099642940) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105535) (lf 1062942981554536490) (lf 2105535) (lf 2105535))) (node (node (lf 9731956875) (lf 963849490866208784) (lf 9731956875) (lf 9731956875)) (node (lf 9224227824150620029098) (lf 9150449851752004452406) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876069) (lf 945864786217418822) (lf 1876069) (lf 1876069)) (node (lf 3457325) (lf 7305739406784581795878) (lf 3457325) (lf 3457325))) (node (node (lf 6107389979) (lf 131948911951896) (lf 6107389979) (lf 6107389979)) (node (lf 118211393167559) (lf 1117005970708299854) (lf 118211393167559) (lf 118211393167559)) (node (lf 1957999) (lf 828737105206640648) (lf 1957999) (lf 1957999)) (node (lf 3359067) (lf 1098979471933636664) (lf 3359067) (lf 3359067))) (node (node (lf 12282290311) (lf 8321925164) (lf 12282290311) (lf 12282290311)) (node (lf 22549495886) (lf 860268901815189512) (lf 22549495886) (lf 22549495886)) (node (lf 9150697582724241866934) (lf 891802896105521172) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 981874338628845584))) (node (node (node (lf 13745036271623) (lf 13423108220) (lf 13745036271623) (lf 13745036271623)) (node (lf 93091568025198314593337364) (lf 109964048203828) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 138003542139083) (lf 129753378816095) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105593) (lf 909828290805055544) (lf 2105593) (lf 2105593))) (node (node (lf 9731940489) (lf 900825488254566416) (lf 9731940489) (lf 9731940489)) (node (lf 12886450362) (lf 864793388674187322) (lf 12886450362) (lf 12886450362)) (node (lf 7986815079) (lf 1098993765584617535) (lf 7986815079) (lf 7986815079)) (node (lf 3391803) (lf 6936777505910978658346) (lf 3391803) (lf 3391803))) (node (node (lf 12684796045) (lf 1080966172666970136) (lf 12684796045) (lf 12684796045)) (node (lf 110514207752328) (lf 113263388557390) (lf 110514207752328) (lf 110514207752328)) (node (lf 7584211053) (lf 738671712144621580) (lf 7584211053) (lf 7584211053)) (node (lf 3342697) (lf 8117477227315245695044) (lf 3342697) (lf 3342697))) (node (node (lf 32438747488267) (lf 981890277923356716) (lf 32438747488267) (lf 32438747488267)) (node (lf 981902380672499858) (lf 972882532000006152) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 136905775554745) (lf 6789203541226405904404) (lf 136905775554745) (lf 136905775554745)) (lf 95668450738220)))) (node (node (node (node (lf 1597573) (lf 95668451049518) (lf 1597573) (lf 1597573)) (node (lf 11745452199) (lf 1117005965339246636) (lf 11745452199) (lf 11745452199)) (node (lf 64327672045637) (lf 990868890211549196) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846250171) (lf 9002893894868871446548) (lf 16846250171) (lf 16846250171))) (node (node (lf 9597722763) (lf 131948912214051) (lf 9597722763) (lf 9597722763)) (node (lf 66524279136309) (lf 131955086458932) (lf 66524279136309) (lf 66524279136309)) (node (lf 778327) (lf 1062942977796333610) (lf 778327) (lf 778327)) (node (lf 3457291) (lf 107763146227780) (lf 3457291) (lf 3457291))) (node (node (lf 10182981044251920580612) (lf 79173159387152) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 565315) (lf 112163071623232) (lf 565315) (lf 565315)) (node (lf 7315742763) (lf 6789068426640514777096) (lf 7315742763) (lf 7315742763)) (node (lf 3342663) (lf 7969840217733447778360) (lf 3342663) (lf 3342663))) (node (node (lf 1269911) (lf 119860458373144) (lf 1269911) (lf 1269911)) (node (lf 112713566560397) (lf 113258019848270) (lf 112713566560397) (lf 112713566560397)) (node (lf 2007157) (lf 1098968478428069900) (lf 2007157) (lf 2007157)) (node (lf 3539321) (lf 9003074068540780544074) (lf 3539321) (lf 3539321)))) (node (node (node (lf 4630618117) (lf 10939760692) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 7084387489496965791790) (lf 1466419) (lf 1466419)) (node (lf 135804250415303) (lf 990873288258060308) (lf 135804250415303) (lf 135804250415303)) (node (lf 1056891) (lf 91270471811110) (lf 1056891) (lf 1056891))) (node (node (lf 112709673787531) (lf 112159849906192) (lf 112709673787531) (lf 112709673787531)) (node (lf 67623924883483) (lf 1117024657037197364) (lf 67623924883483) (lf 67623924883483)) (node (lf 1990885) (lf 909834889686761540) (lf 1990885) (lf 1990885)) (node (lf 3473695) (lf 1062968270321975384) (lf 3473695) (lf 3473695))) (node (node (lf 48929945346057) (lf 109962840096792) (lf 48929945346057) (lf 48929945346057)) (node (lf 125907571875973) (lf 1116998269026631744) (lf 125907571875973) (lf 125907571875973)) (node (lf 13429788193594314408036) (lf 90169081135112) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277139) (lf 9002920936257845018680) (lf 3277139) (lf 3277139))) (node (node (lf 1466531) (lf 136347764326424) (lf 1466531) (lf 1466531)) (node (lf 7449731147) (lf 131949717749844) (lf 7449731147) (lf 7449731147)) (node (lf 8121147495) (lf 9002857861673805905932) (lf 8121147495) (lf 8121147495)) (lf 3539327))) (node (node (node (lf 4765048839) (lf 927847087293972544) (lf 4765048839) (lf 4765048839)) (node (lf 8929061901273685835922) (lf 864791188308672564) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1549304248486494232) (lf 108862657781830) (lf 1549304248486494232) (lf 1549304248486494232)) (node (lf 2023663) (lf 882803394505900082) (lf 2023663) (lf 2023663))) (node (node (lf 11745222795) (lf 864770297587728400) (lf 11745222795) (lf 11745222795)) (node (lf 1548349) (lf 963880283634581558) (lf 1548349) (lf 1548349)) (node (lf 7852630117) (lf 1098987168514957382) (lf 7852630117) (lf 7852630117)) (node (lf 3457327) (lf 846767996390572070) (lf 3457327) (lf 3457327))) (node (node (lf 1532059) (lf 864791188308672536) (lf 1532059) (lf 1532059)) (node (lf 118210990497927) (lf 131954818023508) (lf 118210990497927) (lf 118210990497927)) (node (lf 7449731119) (lf 7748479262460251439112) (lf 7449731119) (lf 7449731119)) (node (lf 3244381) (lf 9002893916859104002108) (lf 3244381) (lf 3244381))) (node (node (lf 11208532105) (lf 1080963973643681836) (lf 11208532105) (lf 11208532105)) (node (lf 22549495824) (lf 860278797419986952) (lf 22549495824) (lf 22549495824)) (node (lf 66528306077785) (lf 990882087907852308) (lf 66528306077785) (lf 66528306077785)) (lf 10939105304))) (node (node (node (lf 1188963496369373188) (lf 13691543636) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 93696104730989123407855638) (lf 963875879145439284) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 990912328639266970) (lf 860285396503117862) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 2105537) (lf 101166076461112) (lf 2105537) (lf 2105537))) (node (node (lf 5570207763) (lf 864770301614358544) (lf 5570207763) (lf 5570207763)) (node (lf 516151) (lf 1117002671233892410) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 1098997064119607384) (lf 16040911047) (lf 16040911047)) (node (lf 3440961) (lf 8707691958588081111082) (lf 3440961) (lf 3440961))) (node (node (lf 103364428988556) (lf 105558753935384) (lf 103364428988556) (lf 103364428988556)) (node (lf 1663051) (lf 117661435084884) (lf 1663051) (lf 1663051)) (node (lf 16175194349) (lf 7231790286609372577804) (lf 16175194349) (lf 16175194349)) (node (lf 3309933) (lf 8707809066472044118084) (lf 3309933) (lf 3309933))) (node (node (lf 129205167055019) (lf 13691846700) (lf 129205167055019) (lf 129205167055019)) (node (lf 51133264076883) (lf 74773770788872) (lf 51133264076883) (lf 51133264076883)) (node (lf 136905641107641) (lf 7231952420594004721684) (lf 136905641107641) (lf 136905641107641)) (lf 102265520603180))))) (node (node (node (node (node (lf 90117) (lf 136350381572140) (lf 90117) (lf 90117)) (node (lf 8633913991695749628042) (lf 136352864600108) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 64327672045651) (lf 105014367453196) (lf 64327672045651) (lf 64327672045651)) (node (lf 1153058410315055288) (lf 828743702276407316) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 9731907717) (lf 119860459233370) (lf 9731907717) (lf 9731907717)) (node (lf 100617327796375) (lf 13691846708) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605909) (lf 1062940778773078054) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227907) (lf 909830489828311100) (lf 3227907) (lf 3227907))) (node (node (lf 12013707411) (lf 1117002668415320080) (lf 12013707411) (lf 12013707411)) (node (lf 1564847) (lf 927843786141843514) (lf 1564847) (lf 1564847)) (node (lf 1108016365720617126) (lf 134153237332072) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178821) (lf 6936804531906789441586) (lf 3178821) (lf 3178821))) (node (node (lf 270363) (lf 105561438289944) (lf 270363) (lf 270363)) (node (lf 120410416455883) (lf 981902380201885782) (lf 120410416455883) (lf 120410416455883)) (node (lf 7852679219) (lf 801730903021076492) (lf 7852679219) (lf 7852679219)) (node (lf 3482023) (lf 9003002007648207601732) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1204363) (lf 1116988376039227438) (lf 1204363) (lf 1204363)) (node (lf 16040452239) (lf 8322187308) (lf 16040452239) (lf 16040452239)) (node (lf 102762089264516544363790356) (lf 105014367518740) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 70926889492541) (lf 990873288862040084) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 13624270987) (lf 119857707188314) (lf 13624270987) (lf 13624270987)) (node (lf 66524816023605) (lf 1117005965339246644) (lf 66524816023605) (lf 66524816023605)) (node (lf 17181671640) (lf 860290895269298232) (lf 17181671640) (lf 17181671640)) (node (lf 3178773) (lf 1062958374717325382) (lf 3178773) (lf 3178773))) (node (node (lf 3691192343) (lf 100059182366744) (lf 3691192343) (lf 3691192343)) (node (lf 1630403) (lf 927847081992372288) (lf 1630403) (lf 1630403)) (node (lf 15906726059) (lf 747687707224096776) (lf 15906726059) (lf 15906726059)) (node (lf 3293515) (lf 7748515317645549535288) (lf 3293515) (lf 3293515))) (node (node (lf 1564815) (lf 1080977167783411736) (lf 1564815) (lf 1564815)) (node (lf 121509793800333) (lf 9150566958536455831630) (lf 121509793800333) (lf 121509793800333)) (node (lf 68727329169461) (lf 9002758782482003574796) (lf 68727329169461) (lf 68727329169461)) (node (lf 3416479) (lf 1098999263142936668) (lf 3416479) (lf 3416479)))) (node (node (node (lf 13221568645) (lf 927841589735833654) (lf 13221568645) (lf 13221568645)) (node (lf 92487031319406406334308386) (lf 1117002670428586030) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1108004270019068054) (lf 91270471475238) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1007727) (lf 846770199440359466) (lf 1007727) (lf 1007727))) (node (node (lf 13758472325) (lf 1080943082922508304) (lf 13758472325) (lf 13758472325)) (node (lf 138001394393267) (lf 9150422830154240180278) (lf 138001394393267) (lf 138001394393267)) (node (lf 1892515) (lf 990899676537126980) (lf 1892515) (lf 1892515)) (node (lf 3309863) (lf 129753378816104) (lf 3309863) (lf 3309863))) (node (node (lf 48932092846089) (lf 105557411659800) (lf 48932092846089) (lf 48932092846089)) (node (lf 1026930679425286276) (lf 131955087179888) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 132507057823949) (lf 8707610875103090622472) (lf 132507057823949) (lf 132507057823949)) (node (lf 3408215) (lf 8117540271112959230008) (lf 3408215) (lf 3408215))) (node (node (lf 10846928735012479320070) (lf 105557411659820) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 131405532684431) (lf 1080981566635507798) (lf 131405532684431) (lf 131405532684431)) (node (lf 16712130791) (lf 9003074034455920082956) (lf 16712130791) (lf 16712130791)) (lf 837759150552727568))) (node (node (node (lf 11208351879) (lf 13691846723) (lf 11208351879) (lf 11208351879)) (node (lf 64325524299827) (lf 1116992771199516724) (lf 64325524299827) (lf 64325524299827)) (node (lf 136354006221000) (lf 118760074936408) (lf 136354006221000) (lf 136354006221000)) (node (lf 8658067577) (lf 990889785562988594) (lf 8658067577) (lf 8658067577))) (node (node (lf 7600842263877932630150) (lf 981863889644191760) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 68723570860085) (lf 1117004869988712502) (lf 68723570860085) (lf 68723570860085)) (node (lf 15906676901) (lf 1062960575552520266) (lf 15906676901) (lf 15906676901)) (node (lf 3391797) (lf 9002893904764476096550) (lf 3391797) (lf 3391797))) (node (node (lf 14698373275) (lf 963870381587218456) (lf 14698373275) (lf 14698373275)) (node (lf 8486466154191170060422) (lf 1117010368754810966) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16040943791) (lf 8117450172732132589576) (lf 16040943791) (lf 16040943791)) (node (lf 3195235) (lf 972880880585080892) (lf 3195235) (lf 3195235))) (node (node (lf 1351817) (lf 102260219002924) (lf 1351817) (lf 1351817)) (node (lf 102158438002440724053245970) (lf 882810539452432392) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 113643749955258445950943320) (lf 6936723450620822208532) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 105564055535640)))) (node (node (node (node (lf 155655) (lf 819750800632234030) (lf 155655) (lf 155655)) (node (lf 59927477723149) (lf 119860458373164) (lf 59927477723149) (lf 59927477723149)) (node (lf 64327135158293) (lf 860288693293219852) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615723) (lf 846758100785922068) (lf 8389615723) (lf 8389615723))) (node (node (lf 1138699) (lf 136353133650040) (lf 1138699) (lf 1138699)) (node (lf 9076653869361651925158) (lf 131954818023476) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1567320846287716436) (lf 882810541734133802) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3318163) (lf 103365099716668) (lf 3318163) (lf 3318163))) (node (node (lf 12013756563) (lf 963882480107700240) (lf 12013756563) (lf 12013756563)) (node (lf 96718788228421268288241696) (lf 927851487286640704) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 13282196226605860044900) (lf 6124949611188743929864) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3293509) (lf 846774593460338738) (lf 3293509) (lf 3293509))) (node (node (lf 221207) (lf 117661166649368) (lf 221207) (lf 221207)) (node (lf 8634058124478226456770) (lf 119860458651738) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 16443662547) (lf 891802895568650252) (lf 16443662547) (lf 16443662547)) (node (lf 3309941) (lf 9002956972751445442630) (lf 3309941) (lf 3309941)))) (node (node (node (lf 1597587) (lf 13691805748) (lf 1597587) (lf 1597587)) (node (lf 1581231) (lf 837765192095268910) (lf 1581231) (lf 1581231)) (node (lf 48934106587207) (lf 860288693830090772) (lf 48934106587207) (lf 48934106587207)) (node (lf 68726792364093) (lf 801732004143317030) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1155085) (lf 79167790186512) (lf 1155085) (lf 1155085)) (node (lf 136902151184567) (lf 136347495596084) (lf 136902151184567) (lf 136902151184567)) (node (lf 876645) (lf 105015709335608) (lf 876645) (lf 876645)) (node (lf 3408153) (lf 1098989370759610442) (lf 3408153) (lf 3408153))) (node (node (lf 14429642899) (lf 113254932512792) (lf 14429642899) (lf 14429642899)) (node (lf 1459221260487139394) (lf 963875879145603136) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16846250155) (lf 846766899026427912) (lf 16846250155) (lf 16846250155)) (node (lf 3244369) (lf 8707746009480191049784) (lf 3244369) (lf 3244369))) (node (node (lf 4362346513) (lf 136347495596056) (lf 4362346513) (lf 4362346513)) (node (lf 990904631520952460) (lf 981902372551442516) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 136355885498596) (lf 6936804511016068513804) (lf 136355885498596) (lf 136355885498596)) (lf 3539325))) (node (node (node (lf 11074183301) (lf 112162669617210) (lf 11074183301) (lf 11074183301)) (node (lf 133603213631667) (lf 963865983540953134) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526426882133) (lf 105015307173938) (lf 66526426882133) (lf 66526426882133)) (node (lf 2105595) (lf 972870989006962730) (lf 2105595) (lf 2105595))) (node (node (lf 3154255887) (lf 864770297587662864) (lf 3154255887) (lf 3154255887)) (node (lf 138001260109995) (lf 7600923349557583544374) (lf 138001260109995) (lf 138001260109995)) (node (lf 1990851) (lf 1098986074036666436) (lf 1990851) (lf 1990851)) (node (lf 3309867) (lf 9002812839971183280166) (lf 3309867) (lf 3309867))) (node (node (lf 84628054252200188107194376) (lf 5637570584) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 12027736550504854511682) (lf 963883583377424462) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 131957302051020) (lf 6936804508817045258248) (lf 131957302051020) (lf 131957302051020)) (node (lf 3211609) (lf 8707854095871248138296) (lf 3211609) (lf 3211609))) (node (node (lf 12282355879) (lf 5637570604) (lf 12282355879) (lf 12282355879)) (node (lf 130855776862350) (lf 107764958093380) (lf 130855776862350) (lf 130855776862350)) (node (lf 16577880247) (lf 828752501322219540) (lf 16577880247) (lf 16577880247)) (lf 927831143100301328))) (node (node (node (lf 13356032135) (lf 131954818023459) (lf 13356032135) (lf 13356032135)) (node (lf 64325255864341) (lf 102260219002932) (lf 64325255864341) (lf 64325255864341)) (node (lf 104576584825608357357961242) (lf 12819136616) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8658034753) (lf 846777896021753912) (lf 8658034753) (lf 8658034753))) (node (node (lf 10035172900632860393480) (lf 7084369458605781860368) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 68723839311917) (lf 900825491073138746) (lf 68723839311917) (lf 68723839311917)) (node (lf 1099008066820014244) (lf 990907373118521426) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3424567) (lf 1062940778773151782) (lf 3424567) (lf 3424567))) (node (node (lf 12684845197) (lf 109963645501464) (lf 12684845197) (lf 12684845197)) (node (lf 119310502125705) (lf 1117024662405972080) (lf 119310502125705) (lf 119310502125705)) (node (lf 8855513644349823500462) (lf 9003001974662858768392) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3228009) (lf 9003074060844199149628) (lf 3228009) (lf 3228009))) (node (node (lf 1400875) (lf 927847081589604396) (lf 1400875) (lf 1400875)) (node (lf 120410953375891) (lf 909801897895477256) (lf 120410953375891) (lf 120410953375891)) (node (lf 113643749955258445145505848) (lf 9002758786880050085908) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 113260637044760)))) (node (node (node (node (lf 1138821) (lf 112163273687086) (lf 1138821) (lf 1138821)) (node (lf 1433647) (lf 113255335444524) (lf 1433647) (lf 1433647)) (node (lf 64327403610181) (lf 909804096918732812) (lf 64327403610181) (lf 64327403610181)) (node (lf 16846315739) (lf 8117450179329202356244) (lf 16846315739) (lf 16846315739))) (node (node (lf 2885902347) (lf 981897981551394894) (lf 2885902347) (lf 2885902347)) (node (lf 1515577) (lf 13690896436) (lf 1515577) (lf 1515577)) (node (lf 14832853197) (lf 990885382885965866) (lf 14832853197) (lf 14832853197)) (node (lf 3227913) (lf 909834887874822212) (lf 3227913) (lf 3227913))) (node (node (lf 1220629) (lf 7896134284241535614992) (lf 1220629) (lf 1220629)) (node (lf 17248559293) (lf 1117002671636545600) (lf 17248559293) (lf 17248559293)) (node (lf 1621361844068098148) (lf 630578721601978376) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3227975) (lf 7231970454783723536440) (lf 3227975) (lf 3227975))) (node (node (lf 778263) (lf 113263388508184) (lf 778263) (lf 778263)) (node (lf 8634058124478159274122) (lf 963883575726997582) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 990882087370981388) (lf 16846315731) (lf 16846315731)) (node (lf 3424633) (lf 9002956974950468698186) (lf 3424633) (lf 3424633)))) (node (node (node (lf 1409359877) (lf 131952334995508) (lf 1409359877) (lf 1409359877)) (node (lf 1974465) (lf 1116988373152989230) (lf 1974465) (lf 1974465)) (node (lf 119311441748167) (lf 909808494965243924) (lf 119311441748167) (lf 119311441748167)) (node (lf 114852675792889672121417788) (lf 891803996690890790) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1206988890263601156) (lf 837748699420622864) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 1531963) (lf 1117010363385823284) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 882808887433527356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3359007) (lf 1062964971787092050) (lf 3359007) (lf 3359007))) (node (node (lf 963870385950048390) (lf 136347495268376) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 11953940565910645915652) (lf 9150548936441364922432) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 62129722712109) (lf 945846090828759048) (lf 62129722712109) (lf 62129722712109)) (node (lf 3162451) (lf 7969903268128231079992) (lf 3162451) (lf 3162451))) (node (node (lf 1351843) (lf 1080983764853276696) (lf 1351843) (lf 1351843)) (node (lf 1062970472097415308) (lf 1080983764853276756) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 16645005540) (lf 8707691942095406694412) (lf 16645005540) (lf 16645005540)) (lf 3441023))) (node (node (node (lf 1105927) (lf 102265521143866) (lf 1105927) (lf 1105927)) (node (lf 1089973376620322978) (lf 95665833803822) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1549304248486510676) (lf 107764958658628) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 2056439) (lf 1098971778573565994) (lf 2056439) (lf 2056439))) (node (node (lf 9731956871) (lf 981863889644126224) (lf 9731956871) (lf 9731956871)) (node (lf 9224227824150620029082) (lf 864791192335286326) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315726437) (lf 972886377539240006) (lf 7315726437) (lf 7315726437)) (node (lf 3359023) (lf 7969822193439333613606) (lf 3359023) (lf 3359023))) (node (node (lf 10404369013426299748362) (lf 136347495333912) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 127007486189767) (lf 113263120449614) (lf 127007486189767) (lf 127007486189767)) (node (lf 7584211023) (lf 8707691939896383438856) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 9003074058645175894072) (lf 3391835) (lf 3391835))) (node (node (lf 15503646887) (lf 837769590141796396) (lf 15503646887) (lf 15503646887)) (node (lf 22549217296) (lf 666607518017028104) (lf 22549217296) (lf 22549217296)) (node (lf 2039929) (lf 909817294615035924) (lf 2039929) (lf 2039929)) (lf 1080953530431176720))) (node (node (node (lf 13745036271621) (lf 113263389204558) (lf 13745036271621) (lf 13745036271621)) (node (lf 11363716799950966136852) (lf 112163071459380) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 121510733373595) (lf 134153237725300) (lf 121510733373595) (lf 121510733373595)) (node (lf 17249018049) (lf 945857087824085048) (lf 17249018049) (lf 17249018049))) (node (node (lf 79724123619464) (lf 918839886764048400) (lf 79724123619464) (lf 79724123619464)) (node (lf 1564735) (lf 864793391358541882) (lf 1564735) (lf 1564735)) (node (lf 7047274567) (lf 990910671653404760) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 6936804527508742930474) (lf 3350935) (lf 3350935))) (node (node (lf 14832279693) (lf 109964048203800) (lf 14832279693) (lf 14832279693)) (node (lf 972888033719779464) (lf 981897982155374670) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 7584211049) (lf 6124985642184786214924) (lf 7584211049) (lf 7584211049)) (node (lf 3178861) (lf 9002920942854914785348) (lf 3178861) (lf 3178861))) (node (node (lf 90068884532266470469812234) (lf 1080969471201902636) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 1089988771729391762) (lf 972852292678778888) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 136905775325369) (lf 6936777493816350752788) (lf 136905775325369) (lf 136905775325369)) (lf 10939170860)))) (node (node (node (node (lf 1138823) (lf 95663149309998) (lf 1138823) (lf 1138823)) (node (lf 11745452175) (lf 113258019799084) (lf 11745452175) (lf 11745452175)) (node (lf 51132995510293) (lf 105012756545548) (lf 51132995510293) (lf 51132995510293)) (node (lf 16846119099) (lf 8117513229723985657876) (lf 16846119099) (lf 16846119099))) (node (node (lf 10403029131) (lf 131952334995540) (lf 10403029131) (lf 10403029131)) (node (lf 35737953558553) (lf 136353133035572) (lf 35737953558553) (lf 35737953558553)) (node (lf 778319) (lf 860288695843356722) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 1062957275205697604) (lf 3244301) (lf 3244301))) (node (node (lf 83418980840614172431630340) (lf 963849493416689680) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 581699) (lf 963882483328925760) (lf 581699) (lf 581699)) (node (lf 7181262891) (lf 6936642379230459625480) (lf 7181262891) (lf 7181262891)) (node (lf 3162443) (lf 8117414170323392626744) (lf 3162443) (lf 3162443))) (node (node (lf 1269903) (lf 131955086458904) (lf 1269903) (lf 1269903)) (node (lf 130306960629963) (lf 8043744299713359953998) (lf 130306960629963) (lf 130306960629963)) (node (lf 68727597867123) (lf 6789149493632830849036) (lf 68727597867123) (lf 68727597867123)) (node (lf 3187075) (lf 9002984000946279481426) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 837769597188259894) (lf 4630683653) (lf 4630683653)) (node (lf 32439284441139) (lf 864786791604420654) (lf 32439284441139) (lf 32439284441139)) (node (lf 119311441649815) (lf 105013293416468) (lf 119311441649815) (lf 119311441649815)) (node (lf 1056887) (lf 1062940782531280934) (lf 1056887) (lf 1056887))) (node (node (lf 13758472331) (lf 927820693310210064) (lf 13758472331) (lf 13758472331)) (node (lf 94905178124558541550665754) (lf 131949717749812) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1876163) (lf 909834883244310596) (lf 1876163) (lf 1876163)) (node (lf 3490079) (lf 1098997067341004888) (lf 3490079) (lf 3490079))) (node (node (lf 31338296188949) (lf 112161863352344) (lf 31338296188949) (lf 31338296188949)) (node (lf 125907840311429) (lf 113263389507662) (lf 125907840311429) (lf 125907840311429)) (node (lf 13429734148749317144620) (lf 1062939681140604936) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3391829) (lf 7969939296925250109496) (lf 3391829) (lf 3391829))) (node (node (lf 15369281669) (lf 819750793317302316) (lf 15369281669) (lf 15369281669)) (node (lf 5302181903) (lf 136347764326484) (lf 5302181903) (lf 5302181903)) (node (lf 8121147479) (lf 7748515293456293724172) (lf 8121147479) (lf 8121147479)) (lf 89619861536784))) (node (node (node (lf 9597689991) (lf 1080969474624847936) (lf 9597689991) (lf 9597689991)) (node (lf 33538930286643) (lf 109963377033268) (lf 33538930286643) (lf 33538930286643)) (node (lf 14564384969) (lf 111063493541962) (lf 14564384969) (lf 14564384969)) (node (lf 2023615) (lf 891810593760657458) (lf 2023615) (lf 2023615))) (node (node (lf 13892706443) (lf 109960826880016) (lf 13892706443) (lf 13892706443)) (node (lf 35738222026805) (lf 1080973873946427446) (lf 35738222026805) (lf 35738222026805)) (node (lf 7315693637) (lf 945866978798223434) (lf 7315693637) (lf 7315693637)) (node (lf 3162419) (lf 8707709970787567370278) (lf 3162419) (lf 3162419))) (node (node (lf 1794203) (lf 109963377033240) (lf 1794203) (lf 1794203)) (node (lf 118211393151111) (lf 136352864600148) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175194347) (lf 846751503716155400) (lf 16175194347) (lf 16175194347)) (node (lf 3277149) (lf 909830485801779260) (lf 3277149) (lf 3277149))) (node (node (lf 1515687) (lf 1116992771199516716) (lf 1515687) (lf 1515687)) (node (lf 1728595) (lf 860280996443275272) (lf 1728595) (lf 1728595)) (node (lf 66528306077753) (lf 90169886441492) (lf 66528306077753) (lf 66528306077753)) (lf 95668450738200))) (node (node (node (lf 1188963496839159814) (lf 13690896451) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 93696104730989123407757334) (lf 981890277923356724) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1126020867820241050) (lf 860288695038050342) (lf 1126020867820241050) (lf 1126020867820241050)) (node (lf 3162371) (lf 1062950678135930936) (lf 3162371) (lf 3162371))) (node (node (lf 5570256915) (lf 112163608985616) (lf 5570256915) (lf 5570256915)) (node (lf 516143) (lf 109963646042170) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 120953259155548) (lf 16040911015) (lf 16040911015)) (node (lf 3473729) (lf 9002839863767970807850) (lf 3473729) (lf 3473729))) (node (node (lf 120956615032972) (lf 963875879145439256) (lf 120956615032972) (lf 120956615032972)) (node (lf 12175328519692063694914) (lf 119860458373204) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 17248952557) (lf 7748299120674179547148) (lf 17248952557) (lf 17248952557)) (node (lf 3342701) (lf 9002956971651933814852) (lf 3342701) (lf 3342701))) (node (node (lf 837765199679471754) (lf 113263120072748) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 48933972369477) (lf 1062954524547579912) (lf 48933972369477) (lf 48933972369477)) (node (lf 141303956054201) (lf 7453313349478921994260) (lf 141303956054201) (lf 141303956054201)) (lf 105564055535660))))) (node (node (node (node (node (lf 286725) (lf 136352529055788) (lf 286725) (lf 286725)) (node (lf 33538124898317) (lf 13422788652) (lf 33538124898317) (lf 33538124898317)) (node (lf 51132995624981) (lf 90169349496844) (lf 51132995624981) (lf 51132995624981)) (node (lf 1153058410180837560) (lf 8707691946493453205524) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 13490004101) (lf 131955086876784) (lf 13490004101) (lf 13490004101)) (node (lf 135801968418983) (lf 113263120072756) (lf 135801968418983) (lf 135801968418983)) (node (lf 1567320846287716436) (lf 1098983323579875366) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 3252619) (lf 945859286847340604) (lf 3252619) (lf 3252619))) (node (node (lf 14161191059) (lf 109960827469840) (lf 14161191059) (lf 14161191059)) (node (lf 1581121) (lf 1080966172667183162) (lf 1581121) (lf 1581121)) (node (lf 66528037642343) (lf 134148204068959) (lf 66528037642343) (lf 66528037642343)) (node (lf 3195205) (lf 7969822200036403380274) (lf 3195205) (lf 3195205))) (node (node (lf 270359) (lf 13691846680) (lf 270359) (lf 270359)) (node (lf 129206509478091) (lf 1117010369023246422) (lf 129206509478091) (lf 129206509478091)) (node (lf 7718199347) (lf 828752500785348620) (lf 7718199347) (lf 7718199347)) (node (lf 3539313) (lf 1062957271447568452) (lf 3539313) (lf 3539313)))) (node (node (node (lf 1335435) (lf 95668451377198) (lf 1335435) (lf 1335435)) (node (lf 96218744414351) (lf 1080981565829988396) (lf 96218744414351) (lf 96218744414351)) (node (lf 102762974726248130400632852) (lf 90169886367764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329366109) (lf 9003001981259928535060) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 11476885643) (lf 1117024659922944112) (lf 11476885643) (lf 11476885643)) (node (lf 66524279119897) (lf 113258019799092) (lf 66524279119897) (lf 66524279119897)) (node (lf 2097372) (lf 882810542673657912) (lf 2097372) (lf 2097372)) (node (lf 3195157) (lf 1098987171736354886) (lf 3195157) (lf 3195157))) (node (node (lf 5838675991) (lf 105557411594264) (lf 5838675991) (lf 5838675991)) (node (lf 1663171) (lf 8855365002464456196160) (lf 1663171) (lf 1663171)) (node (lf 16040943819) (lf 765702105733611528) (lf 16040943819) (lf 16040943819)) (node (lf 3490127) (lf 7969876246530466807864) (lf 3490127) (lf 3490127))) (node (node (lf 104463940632718) (lf 1117005965339246616) (lf 104463940632718) (lf 104463940632718)) (node (lf 130305886822541) (lf 981897976786665550) (lf 130305886822541) (lf 130305886822541)) (node (lf 112434528969722038816768052) (lf 6789167508031340363788) (lf 112434528969722038816768052) (lf 112434528969722038816768052)) (node (lf 3441021) (lf 9003074078436385194076) (lf 3441021) (lf 3441021)))) (node (node (node (lf 10000375941) (lf 1080963977066709046) (lf 10000375941) (lf 10000375941)) (node (lf 92487031301390908245950482) (lf 109962840735790) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1108004270018969750) (lf 105014501867558) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 974959) (lf 882798996459388970) (lf 974959) (lf 974959))) (node (node (lf 918813498284261508) (lf 1116971880478343184) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 103916399583387) (lf 837769594571014198) (lf 103916399583387) (lf 103916399583387)) (node (lf 1990891) (lf 107764958167108) (lf 1990891) (lf 1990891)) (node (lf 3326247) (lf 134151425392744) (lf 3326247) (lf 3326247))) (node (node (lf 84628054252200188107210772) (lf 13422198808) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 1026932878448541828) (lf 136353133691000) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1080994218402152652) (lf 6936777487219280986120) (lf 1080994218402152652) (lf 1080994218402152652)) (node (lf 3424599) (lf 972878681561825336) (lf 3424599) (lf 3424599))) (node (node (lf 10847144907794593103878) (lf 13422198828) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130855776895174) (lf 1117010363654537302) (lf 130855776895174) (lf 130855776895174)) (node (lf 16712130775) (lf 747687708029403156) (lf 16712130775) (lf 16712130775)) (lf 864780748316999696))) (node (node (node (lf 13355835527) (lf 13691846851) (lf 13355835527) (lf 13355835527)) (node (lf 64324987412501) (lf 864793387331960884) (lf 64324987412501) (lf 64324987412501)) (node (lf 1794139) (lf 118758262431832) (lf 1794139) (lf 1794139)) (node (lf 8658067569) (lf 97867541577778) (lf 8658067569) (lf 8658067569))) (node (node (lf 1187857) (lf 1080943082922737680) (lf 1187857) (lf 1187857)) (node (lf 68723570860077) (lf 9150512902146787754038) (lf 68723570860077) (lf 68723570860077)) (node (lf 16443547845) (lf 1062960569982378058) (lf 16443547845) (lf 16443547845)) (node (lf 3424565) (lf 8117459196424061763622) (lf 3424565) (lf 3424565))) (node (node (lf 10403094669) (lf 1080963973643681816) (lf 10403094669) (lf 10403094669)) (node (lf 8486466157489704943750) (lf 117661166960726) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16040911055) (lf 9002893888271801679880) (lf 16040911055) (lf 16040911055)) (node (lf 3309923) (lf 9002983988851651575868) (lf 3309923) (lf 3309923))) (node (node (lf 12416491657) (lf 102262903357484) (lf 12416491657) (lf 12416491657)) (node (lf 102158438020455122562727954) (lf 882780300131205128) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 113643749955258445950943288) (lf 7231871355800711905300) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 13423370264)))) (node (node (node (node (lf 155659) (lf 837765199141748782) (lf 155659) (lf 155659)) (node (lf 1351139265865949226) (lf 131955086458924) (lf 1351139265865949226) (lf 1351139265865949226)) (node (lf 51133264076869) (lf 882810539720867852) (lf 51133264076869) (lf 51133264076869)) (node (lf 8389615707) (lf 9002857866071852417044) (lf 8389615707) (lf 8389615707))) (node (node (lf 2885787659) (lf 13691805820) (lf 2885787659) (lf 2885787659)) (node (lf 9076653869361651925142) (lf 136352864600116) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 191323345494100) (lf 882798991828877354) (lf 191323345494100) (lf 191323345494100)) (node (lf 3350935) (lf 1062952877159186492) (lf 3350935) (lf 3350935))) (node (node (lf 14161240211) (lf 981896878617214992) (lf 14161240211) (lf 14161240211)) (node (lf 11806492703664705601568) (lf 109964048367680) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 1621357445551800420) (lf 6567671468958578475016) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3342661) (lf 9002857882564526833714) (lf 3342661) (lf 3342661))) (node (node (lf 221199) (lf 131954818023448) (lf 221199) (lf 221199)) (node (lf 8043708269824413548682) (lf 1117024662674407536) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16443662515) (lf 909817294078165004) (lf 16443662515) (lf 16443662515)) (node (lf 3252619) (lf 9003002008747719229510) (lf 3252619) (lf 3252619)))) (node (node (node (lf 7158066364012550996100) (lf 5637570595) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1433745) (lf 109962840145966) (lf 1433745) (lf 1433745)) (node (lf 103367511432038939215151174) (lf 882810540257738772) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 114852675792889672658419804) (lf 828753601907589158) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 24740152582155) (lf 783705503086870544) (lf 24740152582155) (lf 24740152582155)) (node (lf 16711622839) (lf 8322187316) (lf 16711622839) (lf 16711622839)) (node (lf 876647) (lf 1062954527768805432) (lf 876647) (lf 876647)) (node (lf 3424537) (lf 972892979239518290) (lf 3424537) (lf 3424537))) (node (node (lf 12282159239) (lf 5637505048) (lf 12282159239) (lf 12282159239)) (node (lf 1459212463387459588) (lf 1080969471202066496) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 15772246187) (lf 882795696045457416) (lf 15772246187) (lf 15772246187)) (node (lf 3260753) (lf 9002893914660080746552) (lf 3260753) (lf 3260753))) (node (node (lf 319523) (lf 8322187288) (lf 319523) (lf 319523)) (node (lf 1062962225558880396) (lf 1080981565829988436) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 16645005554) (lf 7231952416195958210572) (lf 16645005554) (lf 16645005554)) (lf 3359103))) (node (node (node (lf 13221666949) (lf 112163273785402) (lf 13221666949) (lf 13221666949)) (node (lf 133602945163411) (lf 981880382318870574) (lf 133602945163411) (lf 133602945163411)) (node (lf 48934106603545) (lf 105015709827128) (lf 48934106603545) (lf 48934106603545)) (node (lf 2105591) (lf 990885387516477482) (lf 2105591) (lf 2105591))) (node (node (lf 5301739535) (lf 109960826814480) (lf 5301739535) (lf 5301739535)) (node (lf 138001260109979) (lf 864791189650931766) (lf 138001260109979) (lf 138001260109979)) (node (lf 1990819) (lf 1098986069003329604) (lf 1990819) (lf 1990819)) (node (lf 3375405) (lf 6936804525309719674918) (lf 3375405) (lf 3375405))) (node (node (lf 1269787) (lf 117653515960344) (lf 1269787) (lf 1269787)) (node (lf 12027736546106338197510) (lf 981897981886939214) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 130307833233612) (lf 7231952413996934955016) (lf 130307833233612) (lf 130307833233612)) (node (lf 3227993) (lf 9003002001051137835064) (lf 3227993) (lf 3227993))) (node (node (lf 11745419399) (lf 117653515960364) (lf 11745419399) (lf 11745419399)) (node (lf 1071970524325265550) (lf 860264503768612872) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 16577781943) (lf 846766899831734292) (lf 16577781943) (lf 16577781943)) (lf 89619862028304))) (node (node (node (lf 7305658333200028598407) (lf 131954818441328) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 64325524299797) (lf 1116994970222805044) (lf 64325524299797) (lf 64325524299797)) (node (lf 121510733439179) (lf 11006705759) (lf 121510733439179) (lf 121510733439179)) (node (lf 8657969217) (lf 882806693040783416) (lf 8657969217) (lf 8657969217))) (node (node (lf 9731956877) (lf 900819990696345616) (lf 9731956877) (lf 9731956877)) (node (lf 68723570810925) (lf 918839889582620730) (lf 68723570810925) (lf 68723570810925)) (node (lf 1892455) (lf 115455701016658) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 9003074048749571244070) (lf 3522871) (lf 3522871))) (node (node (lf 14832328845) (lf 112162668757016) (lf 14832328845) (lf 14832328845)) (node (lf 119310502109321) (lf 131954818121840) (lf 119310502109321) (lf 119310502109321)) (node (lf 1974385) (lf 1062924286098735112) (lf 1974385) (lf 1974385)) (node (lf 3260777) (lf 9002902928456405270596) (lf 3260777) (lf 3260777))) (node (node (lf 32438747504683) (lf 105558753935404) (lf 32438747504683) (lf 32438747504683)) (node (lf 133605361344659) (lf 945860934235734024) (lf 133605361344659) (lf 133605361344659)) (node (lf 113643749955257345633878072) (lf 6567806583544469602324) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 131952334995480)))) (node (node (node (node (lf 1204357) (lf 927837191689322542) (lf 1204357) (lf 1204357)) (node (lf 11142328850567594852366) (lf 963883575726948396) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48933972254741) (lf 945832893937762316) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846315707) (lf 882786897804951572) (lf 16846315707) (lf 16846315707))) (node (node (lf 5033517067) (lf 1117005968225271886) (lf 5033517067) (lf 5033517067)) (node (lf 35737953558581) (lf 117661435084852) (lf 35737953558581) (lf 35737953558581)) (node (lf 1810637) (lf 105014769811498) (lf 1810637) (lf 1810637)) (node (lf 3293449) (lf 945863684893851716) (lf 3293449) (lf 3293449))) (node (node (lf 46730922074131) (lf 1080943082922999824) (lf 46730922074131) (lf 46730922074131)) (node (lf 17248559289) (lf 109964048695360) (lf 17248559289) (lf 17248559289)) (node (lf 1925227) (lf 9002641686692668473352) (lf 1925227) (lf 1925227)) (node (lf 3260743) (lf 7453331383668640809016) (lf 3260743) (lf 3260743))) (node (node (lf 516111) (lf 13690896408) (lf 516111) (lf 516111)) (node (lf 121509793849541) (lf 981897974504915022) (lf 121509793849541) (lf 121509793849541)) (node (lf 16846315699) (lf 90169349570572) (lf 16846315699) (lf 16846315699)) (node (lf 3449251) (lf 9002983996548232970314) (lf 3449251) (lf 3449251)))) (node (node (node (lf 4630585349) (lf 136350381572148) (lf 4630585349) (lf 4630585349)) (node (lf 1974417) (lf 6863008546213539004462) (lf 1974417) (lf 1974417)) (node (lf 135804250415315) (lf 945837291984273428) (lf 135804250415315) (lf 135804250415315)) (node (lf 114852565098911132447113276) (lf 972868789983707174) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1206988890464952324) (lf 864770297587499024) (lf 1206988890464952324) (lf 1206988890464952324)) (node (lf 33539064487979) (lf 117656066375732) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 105015977771068) (lf 1892581) (lf 1892581)) (node (lf 3408159) (lf 1098993768806121554) (lf 3408159) (lf 3408159))) (node (node (lf 13745439023113) (lf 8321859608) (lf 13745439023113) (lf 13745439023113)) (node (lf 125907840344261) (lf 9150666030031676768320) (lf 125907840344261) (lf 125907840344261)) (node (lf 68726792478765) (lf 972867688593031176) (lf 68726792478765) (lf 68726792478765)) (node (lf 3195219) (lf 909828286778523704) (lf 3195219) (lf 3195219))) (node (node (lf 1368227) (lf 1117024657037197336) (lf 1368227) (lf 1368227)) (node (lf 1695823) (lf 1117012562409111636) (lf 1695823) (lf 1695823)) (node (lf 2023543) (lf 9002839847275296391180) (lf 2023543) (lf 2023543)) (lf 3473791))) (node (node (node (lf 2617319431) (lf 112163072270400) (lf 2617319431) (lf 2617319431)) (node (lf 1089971177395601554) (lf 1116988373421981742) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1549287205854937112) (lf 107763146154052) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 2056431) (lf 828760198977355826) (lf 2056431) (lf 2056431))) (node (node (lf 11745239183) (lf 1116971880478507024) (lf 11745239183) (lf 11745239183)) (node (lf 9224227824150619963546) (lf 112163609296950) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 7852597349) (lf 990900776048754758) (lf 7852597349) (lf 7852597349)) (node (lf 3408175) (lf 828753597881057318) (lf 3408175) (lf 3408175))) (node (node (lf 1269907) (lf 8321925144) (lf 1269907) (lf 1269907)) (node (lf 113812943986823) (lf 117661166649428) (lf 113812943986823) (lf 113812943986823)) (node (lf 7584210991) (lf 9002839845076273135624) (lf 7584210991) (lf 7584210991)) (node (lf 3490139) (lf 7748515319844572790844) (lf 3490139) (lf 3490139))) (node (node (lf 8486322024707295297670) (lf 864791188308672556) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 184725470298128) (lf 105014367420424) (lf 184725470298128) (lf 184725470298128)) (node (lf 66528440393833) (lf 945846091634065428) (lf 66528440393833) (lf 66528440393833)) (lf 1116982327450206224))) (node (node (node (lf 9739988966106397196292) (lf 113263389466702) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1499191) (lf 927847081589604404) (lf 1499191) (lf 1499191)) (node (lf 138003407855819) (lf 134151425392735) (lf 138003407855819) (lf 138003407855819)) (node (lf 2105585) (lf 972878685588357176) (lf 2105585) (lf 2105585))) (node (node (lf 1204243) (lf 864770298930003984) (lf 1204243) (lf 1204243)) (node (lf 532543) (lf 112163609329722) (lf 532543) (lf 532543)) (node (lf 7047274535) (lf 118754235899992) (lf 7047274535) (lf 7047274535)) (node (lf 3375425) (lf 7231952432688632627242) (lf 3375425) (lf 3375425))) (node (node (lf 14832607381) (lf 112163071459352) (lf 14832607381) (lf 14832607381)) (node (lf 118760746303624) (lf 1117005970976735310) (lf 118760746303624) (lf 118760746303624)) (node (lf 7584194665) (lf 6567707499954620760076) (lf 7584194665) (lf 7584194665)) (node (lf 3195245) (lf 8117513256112264724548) (lf 3195245) (lf 3195245))) (node (node (lf 90068884532267569981440010) (lf 1116998268757737516) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1089990970752647314) (lf 990866691188293640) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 141303956283609) (lf 8707664924895688933396) (lf 141303956283609) (lf 141303956283609)) (lf 100066497314860)))) (node (node (node (node (lf 1204359) (lf 963865988708352046) (lf 1204359) (lf 1204359)) (node (lf 16040452267) (lf 117653516222508) (lf 16040452267) (lf 16040452267)) (node (lf 64327672045589) (lf 76972794044428) (lf 64327672045589) (lf 64327672045589)) (node (lf 1130536563082215610) (lf 945837292588253204) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 11476770955) (lf 131948912214083) (lf 11476770955) (lf 11476770955)) (node (lf 66524816023607) (lf 13691224116) (lf 66524816023607) (lf 66524816023607)) (node (lf 17248788697) (lf 882810542271004722) (lf 17248788697) (lf 17248788697)) (node (lf 3293453) (lf 1098986072224727108) (lf 3293453) (lf 3293453))) (node (node (lf 10182981059645083369476) (lf 1116971880747565072) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 614467) (lf 1080976073640771648) (lf 614467) (lf 614467)) (node (lf 16040960235) (lf 7231790284410349322248) (lf 16040960235) (lf 16040960235)) (node (lf 3195211) (lf 846777891995222072) (lf 3195211) (lf 3195211))) (node (node (lf 1564827) (lf 136353133035544) (lf 1564827) (lf 1564827)) (node (lf 121509793849485) (lf 9150548944137946316878) (lf 121509793849485) (lf 121509793849485)) (node (lf 68727597867093) (lf 7748380185467472363532) (lf 68727597867093) (lf 68727597867093)) (node (lf 3219847) (lf 9003002015344788996178) (lf 3219847) (lf 3219847)))) (node (node (node (lf 9463472261) (lf 837769590745808950) (lf 9463472261) (lf 9463472261)) (node (lf 32439150206995) (lf 112163609231406) (lf 32439150206995) (lf 32439150206995)) (node (lf 118211661586583) (lf 81370840555540) (lf 118211661586583) (lf 118211661586583)) (node (lf 1056879) (lf 1098969579550310438) (lf 1056879) (lf 1056879))) (node (node (lf 9731940485) (lf 79170474541072) (lf 9731940485) (lf 9731940485)) (node (lf 94905178124558541550600218) (lf 136347764326452) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876131) (lf 945863686705791044) (lf 1876131) (lf 1876131)) (node (lf 3162407) (lf 120957285761116) (lf 3162407) (lf 3162407))) (node (node (lf 31337759285257) (lf 95663149137944) (lf 31337759285257) (lf 31337759285257)) (node (lf 1026932878649893058) (lf 13691846740) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 13429788193594314407980) (lf 1098968478159634440) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3424597) (lf 8117513249515194957880) (lf 3424597) (lf 3424597))) (node (node (lf 125355399856260) (lf 95663149137964) (lf 125355399856260) (lf 125355399856260)) (node (lf 100949364644899552838074382) (lf 8855419057754612645974) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8121147447) (lf 9002893890470824935436) (lf 8121147447) (lf 8121147447)) (lf 89619861700624))) (node (node (node (lf 10134560903) (lf 105564056027200) (lf 10134560903) (lf 10134560903)) (node (lf 31339638579221) (lf 112162400288820) (lf 31339638579221) (lf 31339638579221)) (node (lf 16711885015) (lf 111061681037386) (lf 16711885015) (lf 16711885015)) (node (lf 1958079) (lf 909824992270172210) (lf 1958079) (lf 1958079))) (node (node (lf 11745222791) (lf 112159850135568) (lf 11745222791) (lf 11745222791)) (node (lf 35738222026797) (lf 1117002670965456950) (lf 35738222026797) (lf 35738222026797)) (node (lf 7852564549) (lf 972888576562495562) (lf 7852564549) (lf 7852564549)) (node (lf 3277107) (lf 9002857875967457067046) (lf 3277107) (lf 3277107))) (node (node (lf 12550627475) (lf 112162400288792) (lf 12550627475) (lf 12550627475)) (node (lf 8486466157489772093634) (lf 13422788692) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16175194343) (lf 8707709954294892953608) (lf 16175194343) (lf 16175194343)) (node (lf 3318163) (lf 8117513251714218213436) (lf 3318163) (lf 3318163))) (node (node (lf 1368201) (lf 864793387331960876) (lf 1368201) (lf 1368201)) (node (lf 50033618231379) (lf 860285394489851912) (lf 50033618231379) (lf 50033618231379)) (node (lf 66528305946681) (lf 1062939681945911316) (lf 66528305946681) (lf 66528305946681)) (lf 10939170840))) (node (node (node (lf 1188963496839159812) (lf 13691805780) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 101717107957911) (lf 1080969471201902644) (lf 101717107957911) (lf 101717107957911)) (node (lf 1126020867820175514) (lf 860290894061338662) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3187075) (lf 1098979475154960440) (lf 3187075) (lf 3187075))) (node (node (lf 5570453523) (lf 109960827142160) (lf 5570453523) (lf 5570453523)) (node (lf 1581247) (lf 112162668970042) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 1062970465587028060) (lf 16577781959) (lf 16577781959)) (node (lf 3506497) (lf 846770195413827626) (lf 3506497) (lf 3506497))) (node (node (lf 120958896783508) (lf 981890277923356696) (lf 120958896783508) (lf 120958896783508)) (node (lf 12175256455500754599946) (lf 131955086458964) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 140753663541484) (lf 9002677717688710758412) (lf 140753663541484) (lf 140753663541484)) (node (lf 3285391) (lf 8117540277710028996676) (lf 3285391) (lf 3285391))) (node (node (lf 1053944579064422562) (lf 13422460972) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 64327403610195) (lf 1062924286098661384) (lf 64327403610195) (lf 64327403610195)) (node (lf 1153058410315284696) (lf 7748461254658811691028) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 13423108140))))) (node (node (node (node (node (lf 548869) (lf 10939760684) (lf 548869) (lf 548869)) (node (lf 59927477723179) (lf 13690896428) (lf 59927477723179) (lf 59927477723179)) (node (lf 64327135158341) (lf 747674510333100044) (lf 64327135158341) (lf 64327135158341)) (node (lf 2056315) (lf 9002839851673342902292) (lf 2056315) (lf 2056315))) (node (node (lf 13490069641) (lf 131955087138928) (lf 13490069641) (lf 13490069641)) (node (lf 135801968320663) (lf 13422460980) (lf 135801968320663) (lf 135801968320663)) (node (lf 191321265094740) (lf 1098969576328912934) (lf 191321265094740) (lf 191321265094740)) (node (lf 3285391) (lf 972880884611612732) (lf 3285391) (lf 3285391))) (node (node (lf 12013723795) (lf 927853683088670736) (lf 12013723795) (lf 12013723795)) (node (lf 11806208975238779568160) (lf 1116994970223018042) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 66528037642341) (lf 1099008059235991647) (lf 66528037642341) (lf 66528037642341)) (node (lf 3227973) (lf 828760194950823986) (lf 3227973) (lf 3227973))) (node (node (lf 270351) (lf 113263120072728) (lf 270351) (lf 270351)) (node (lf 113813212455051) (lf 117661435396182) (lf 113813212455051) (lf 113813212455051)) (node (lf 16577896691) (lf 846766899294863372) (lf 16577896691) (lf 16577896691)) (node (lf 3195253) (lf 1098986069003403332) (lf 3195253) (lf 3195253)))) (node (node (node (lf 1597579) (lf 102265520603188) (lf 1597579) (lf 1597579)) (node (lf 131403384971407) (lf 1117024657037197356) (lf 131403384971407) (lf 131403384971407)) (node (lf 102762974708232082422267924) (lf 860278798225293332) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 68727329366077) (lf 1098959680724336660) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 13624369291) (lf 131952335093872) (lf 13624369291) (lf 13624369291)) (node (lf 66524816023577) (lf 117653516222516) (lf 66524816023577) (lf 66524816023577)) (node (lf 2097368) (lf 882806688410271800) (lf 2097368) (lf 2097368)) (node (lf 3293461) (lf 111061681111114) (lf 3293461) (lf 3293461))) (node (node (lf 5838921751) (lf 13422133272) (lf 5838921751) (lf 5838921751)) (node (lf 1728707) (lf 9150512907644345892928) (lf 1728707) (lf 1728707)) (node (lf 16040943787) (lf 801730902752641032) (lf 16040943787) (lf 16040943787)) (node (lf 3178833) (lf 8117450199120411656248) (lf 3178833) (lf 3178833))) (node (node (lf 2214797329) (lf 113258019799064) (lf 2214797329) (lf 2214797329)) (node (lf 130306960629901) (lf 9150666037728258162766) (lf 130306960629901) (lf 130306960629901)) (node (lf 112434676543674628493180980) (lf 6789203536828359393292) (lf 112434676543674628493180980) (lf 112434676543674628493180980)) (node (lf 3473789) (lf 1099008059235991656) (lf 3473789) (lf 3473789)))) (node (node (node (lf 11074117765) (lf 100066497888310) (lf 11074117765) (lf 11074117765)) (node (lf 92487031319405306755432466) (lf 112161863663662) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1108003719927611542) (lf 105014770303018) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 974943) (lf 891806195714146346) (lf 974943) (lf 974943))) (node (node (lf 1140973579) (lf 79173158895632) (lf 1140973579) (lf 1140973579)) (node (lf 138001394393259) (lf 900825490804703286) (lf 138001394393259) (lf 138001394393259)) (node (lf 1925315) (lf 107759119622212) (lf 1925315) (lf 1925315)) (node (lf 3162411) (lf 1099008062457282668) (lf 3162411) (lf 3162411))) (node (node (lf 84628054252196339615170568) (lf 13690634264) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 1630279) (lf 13691846780) (lf 1630279) (lf 1630279)) (node (lf 131957302051044) (lf 8707664918298619166728) (lf 131957302051044) (lf 131957302051044)) (node (lf 3490135) (lf 8707836081472738623544) (lf 3490135) (lf 3490135))) (node (node (lf 10847144912192639614982) (lf 13690634284) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 113813011087502) (lf 1117024657305698416) (lf 113813011087502) (lf 113813011087502)) (node (lf 16712130743) (lf 765702106538917908) (lf 16712130743) (lf 16712130743)) (lf 109962102702096))) (node (node (node (lf 11208417415) (lf 13423370324) (lf 11208417415) (lf 11208417415)) (node (lf 33538930286613) (lf 109963645501492) (lf 33538930286613) (lf 33538930286613)) (node (lf 51133398278219) (lf 120959098191964) (lf 51133398278219) (lf 51133398278219)) (node (lf 8658067521) (lf 1062947379601047602) (lf 8658067521) (lf 8658067521))) (node (node (lf 9346855575561) (lf 1116971880478572560) (lf 9346855575561) (lf 9346855575561)) (node (lf 35738221977645) (lf 1116992771199762486) (lf 35738221977645) (lf 35738221977645)) (node (lf 16443547813) (lf 1098989367538212938) (lf 16443547813) (lf 16443547813)) (node (lf 3506485) (lf 9002902911963730853926) (lf 3506485) (lf 3506485))) (node (node (lf 12684845205) (lf 1116992771199516696) (lf 12684845205) (lf 12684845205)) (node (lf 119310502125765) (lf 1080983770759037018) (lf 119310502125765) (lf 119310502125765)) (node (lf 16040911023) (lf 8117513223126915891208) (lf 16040911023) (lf 16040911023)) (node (lf 3178857) (lf 1062952873401057340) (lf 3178857) (lf 3178857))) (node (node (lf 1515657) (lf 109964048203820) (lf 1515657) (lf 1515657)) (node (lf 102158438020456222074355730) (lf 891817738707189768) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 113643749955258445950812216) (lf 7748380189865518874644) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 13691543576)))) (node (node (node (node (lf 77978150488493595035746308) (lf 864786796906020910) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 11068532865973856059404) (lf 136353133035564) (lf 11068532865973856059404) (lf 11068532865973856059404)) (node (lf 64327672078421) (lf 882782499154460684) (lf 64327672078421) (lf 64327672078421)) (node (lf 8389615675) (lf 7748515297854340235284) (lf 8389615675) (lf 8389615675))) (node (node (lf 5033271307) (lf 113260637093966) (lf 5033271307) (lf 5033271307)) (node (lf 9076653869361651826838) (lf 13422788660) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832853197) (lf 909832139498405930) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 1098981674178215996) (lf 3178761) (lf 3178761))) (node (node (lf 14161436819) (lf 1117004867438575632) (lf 14161436819) (lf 14161436819)) (node (lf 11806492703664705568800) (lf 981894682815184960) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621361843598311524) (lf 6789032397843495747592) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3162439) (lf 9002893911361545863218) (lf 3162439) (lf 3162439))) (node (node (lf 516123) (lf 136352864600088) (lf 516123) (lf 516123)) (node (lf 8634004080183119200394) (lf 131955086557296) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16577880275) (lf 945846091097194508) (lf 16577880275) (lf 16577880275)) (node (lf 3375481) (lf 9003074066341757288518) (lf 3375481) (lf 3375481)))) (node (node (node (lf 1089541) (lf 5637693492) (lf 1089541) (lf 1089541)) (node (lf 1974447) (lf 112161863401518) (lf 1974447) (lf 1974447)) (node (lf 103367511432038939215151126) (lf 882786897200971796) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 114852675792889672658419772) (lf 846768000417103910) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1206973497100812292) (lf 79168327057424) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 16711688377) (lf 981902372551442484) (lf 16711688377) (lf 16711688377)) (node (lf 942183) (lf 1098979471933562936) (lf 942183) (lf 942183)) (node (lf 3490073) (lf 990907377749033042) (lf 3490073) (lf 3490073))) (node (node (lf 14429642887) (lf 117653515894808) (lf 14429642887) (lf 14429642887)) (node (lf 1459221259480481796) (lf 1116998268757901376) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9224444023324234301610) (lf 891802895300214792) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3293521) (lf 8707755016679445807160) (lf 3293521) (lf 3293521))) (node (node (lf 352291) (lf 1080981565829988376) (lf 352291) (lf 352291)) (node (lf 1062970472097464460) (lf 1117010363385823316) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 136355885498596) (lf 7969822179145682452492) (lf 136355885498596) (lf 136355885498596)) (lf 3383707))) (node (node (node (lf 13221798021) (lf 1080966176089964602) (lf 13221798021) (lf 13221798021)) (node (lf 133603213598867) (lf 1080959575597416494) (lf 133603213598867) (lf 133603213598867)) (node (lf 66526426882073) (lf 105015978262588) (lf 66526426882073) (lf 66526426882073)) (node (lf 2105583) (lf 93469495066666) (lf 2105583) (lf 2105583))) (node (node (lf 5301985295) (lf 79170474704912) (lf 5301985295) (lf 5301985295)) (node (lf 7010609527555859234970) (lf 8855301946572114755638) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8929278100447367282850) (lf 909835982755938374) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391789) (lf 7231952430489609371686) (lf 3391789) (lf 3391789))) (node (node (lf 3959644171) (lf 119852807651352) (lf 3959644171) (lf 3959644171)) (node (lf 12027736550504384708614) (lf 1080977173689270350) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 131957302001868) (lf 7969822176946659196936) (lf 131957302001868) (lf 131957302001868)) (node (lf 3277145) (lf 1062950674377801784) (lf 3277145) (lf 3277145))) (node (node (lf 15503581351) (lf 136347495333932) (lf 15503581351) (lf 15503581351)) (node (lf 7583948817) (lf 630578720997998600) (lf 7583948817) (lf 7583948817)) (node (lf 16577650871) (lf 882795696850763796) (lf 16577650871) (lf 16577650871)) (lf 963859940119330832))) (node (node (node (lf 1122313) (lf 131954818023491) (lf 1122313) (lf 1122313)) (node (lf 11363716799950966136882) (lf 102262903357492) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138003542139091) (lf 129755191214188) (lf 138003542139091) (lf 138003542139091)) (node (lf 17249018097) (lf 891813892295540792) (lf 17249018097) (lf 17249018097))) (node (node (lf 9731956873) (lf 9150404794865009737744) (lf 9731956873) (lf 9731956873)) (node (lf 12953559227) (lf 7600923351756606799930) (lf 12953559227) (lf 12953559227)) (node (lf 7449944167) (lf 1062964968028889170) (lf 7449944167) (lf 7449944167)) (node (lf 3359035) (lf 6789203553321033809962) (lf 3359035) (lf 3359035))) (node (node (lf 14832607387) (lf 102260219002904) (lf 14832607387) (lf 14832607387)) (node (lf 118760746303684) (lf 136352864632952) (lf 118760746303684) (lf 118760746303684)) (node (lf 62129856946281) (lf 9003074032256896827400) (lf 62129856946281) (lf 62129856946281)) (node (lf 3309929) (lf 7748542345840383574084) (lf 3309929) (lf 3309929))) (node (node (lf 25841543503883) (lf 963875879145439276) (lf 25841543503883) (lf 25841543503883)) (node (lf 1089990970954113218) (lf 945830694914506760) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 136905775554777) (lf 6789167512429386874900) (lf 136905775554777) (lf 136905775554777)) (lf 10939760664)))) (node (node (node (node (lf 1335429) (lf 95663149137955) (lf 1335429) (lf 1335429)) (node (lf 11142328850567594819598) (lf 981897974504865836) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 64327403610133) (lf 972854491702034444) (lf 64327403610133) (lf 64327403610133)) (node (lf 16846250203) (lf 8707745989688981749780) (lf 16846250203) (lf 16846250203))) (node (node (lf 80396297311661228071944203) (lf 113260637421646) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (node (lf 31339772813337) (lf 119860458373172) (lf 31339772813337) (lf 31339772813337)) (node (lf 778331) (lf 1062954526829281322) (lf 778331) (lf 778331)) (node (lf 3326217) (lf 990899681167638596) (lf 3326217) (lf 3326217))) (node (node (lf 46732801155093) (lf 1116971880478834704) (lf 46732801155093) (lf 46732801155093)) (node (lf 1153027620231151800) (lf 927853686309896256) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 7315742795) (lf 738671711876186120) (lf 7315742795) (lf 7315742795)) (node (lf 3293511) (lf 7748479288848530505784) (lf 3293511) (lf 3293511))) (node (node (lf 86441664369572614215221262) (lf 117661435084824) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 130305886871749) (lf 1117005965339295822) (lf 130305886871749) (lf 130305886871749)) (node (lf 16309182643) (lf 1062939681409040396) (lf 16309182643) (lf 16309182643)) (node (lf 3506553) (lf 9003002010946742485066) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1409392645) (lf 136352529055796) (lf 1409392645) (lf 1409392645)) (node (lf 131954281660560) (lf 7084369475098456277038) (lf 131954281660560) (lf 131954281660560)) (node (lf 119311441748119) (lf 972858889748545556) (lf 119311441748119) (lf 119311441748119)) (node (lf 114852675792886373586534460) (lf 990883188493221926) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 9731940491) (lf 109960826650640) (lf 9731940491) (lf 9731940491)) (node (lf 32439015923739) (lf 1117012562409111604) (lf 32439015923739) (lf 32439015923739)) (node (lf 1925349) (lf 891820484734795844) (lf 1925349) (lf 1925349)) (node (lf 3440927) (lf 118758262505560) (lf 3440927) (lf 3440927))) (node (node (lf 31337759301653) (lf 837765192095219736) (lf 31337759301653) (lf 31337759301653)) (node (lf 112713432342661) (lf 1080969472007602240) (lf 112713432342661) (lf 112713432342661)) (node (lf 68727060930605) (lf 990882087102545928) (lf 68727060930605) (lf 68727060930605)) (node (lf 3227987) (lf 8707773031077955321912) (lf 3227987) (lf 3227987))) (node (node (lf 1400995) (lf 131949717749784) (lf 1400995) (lf 1400995)) (node (lf 5302214727) (lf 1117024657037197396) (lf 5302214727) (lf 5302214727)) (node (lf 8121147507) (lf 846753702739410956) (lf 8121147507) (lf 8121147507)) (lf 3506559))) (node (node (node (lf 4764803079) (lf 112163273834560) (lf 4764803079) (lf 4764803079)) (node (lf 1089973376418857106) (lf 837769590141796404) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 1549304248486510616) (lf 108864470286406) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 2056383) (lf 846774597486870578) (lf 2056383) (lf 2056383))) (node (node (lf 13892722831) (lf 819734300642934800) (lf 13892722831) (lf 13892722831)) (node (lf 9224227823600260169882) (lf 927851486615552054) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047258181) (lf 1062958370959122502) (lf 7047258181) (lf 7047258181)) (node (lf 3440943) (lf 8707691956389057855526) (lf 3440943) (lf 3440943))) (node (node (lf 1269899) (lf 837769590141796376) (lf 1269899) (lf 1269899)) (node (lf 127008023060679) (lf 119860189937748) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449960527) (lf 7231970428395444469768) (lf 7449960527) (lf 7449960527)) (node (lf 3195229) (lf 882808888037507132) (lf 3195229) (lf 3195229))) (node (node (lf 1368229) (lf 109963377033260) (lf 1368229) (lf 1368229)) (node (lf 184725470298128) (lf 90169081061384) (lf 184725470298128) (lf 184725470298128)) (node (lf 66528440295513) (lf 972867689398337556) (lf 66528440295513) (lf 66528440295513)) (lf 89619862355984))) (node (node (node (lf 1188959098322862084) (lf 13690896419) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 31339772796967) (lf 105558753935412) (lf 31339772796967) (lf 31339772796967)) (node (lf 1126020867820241098) (lf 860280998456541222) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 17248952513) (lf 990893084097871928) (lf 17248952513) (lf 17248952513))) (node (node (lf 3422724115) (lf 9150449830861283524624) (lf 3422724115) (lf 3422724115)) (node (lf 516155) (lf 1080973874214862906) (lf 516155) (lf 516155)) (node (lf 6912794663) (lf 1062968266563772504) (lf 6912794663) (lf 6912794663)) (node (lf 3408193) (lf 7969822195638356869162) (lf 3408193) (lf 3408193))) (node (node (lf 14832607373) (lf 927847081589604376) (lf 14832607373) (lf 14832607373)) (node (lf 118760746287240) (lf 113263388885070) (lf 118760746287240) (lf 118760746287240)) (node (lf 13577380161132323242088) (lf 6789068428839538032652) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3244397) (lf 945863680867319876) (lf 3244397) (lf 3244397))) (node (node (lf 102816082649227) (lf 105561438289964) (lf 102816082649227) (lf 102816082649227)) (node (lf 8929206034056095482002) (lf 105012488110088) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 141303956283577) (lf 6936804515414115024916) (lf 141303956283577) (lf 141303956283577)) (lf 100060054863916)))) (node (node (node (node (lf 1335431) (lf 981880387217866798) (lf 1335431) (lf 1335431)) (node (lf 11745419407) (lf 131948912214060) (lf 11745419407) (lf 11745419407)) (node (lf 64327135043605) (lf 1062926485121916940) (lf 64327135043605) (lf 64327135043605)) (node (lf 68727732084845) (lf 9002956945263654748180) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 13624254603) (lf 1080981569252753494) (lf 13624254603) (lf 13624254603)) (node (lf 66524279136281) (lf 113255335444532) (lf 66524279136281) (lf 66524279136281)) (node (lf 17181671640) (lf 105015306682418) (lf 17181671640) (lf 17181671640)) (node (lf 3326221) (lf 909835987386449990) (lf 3326221) (lf 3326221))) (node (node (lf 10000416900) (lf 95660598984728) (lf 10000416900) (lf 10000416900)) (node (lf 680003) (lf 1117004870659801152) (lf 680003) (lf 680003)) (node (lf 16846266603) (lf 7748299118475156291592) (lf 16846266603) (lf 16846266603)) (node (lf 3244363) (lf 8707709980683172020280) (lf 3244363) (lf 3244363))) (node (node (lf 1237135) (lf 13691224088) (lf 1237135) (lf 1237135)) (node (lf 130305886871693) (lf 963883578277150798) (lf 130305886871693) (lf 130305886871693)) (node (lf 68727597867061) (lf 747674510937079820) (lf 68727597867061) (lf 68727597867061)) (node (lf 3375485) (lf 1098993765584797778) (lf 3375485) (lf 3375485)))) (node (node (node (lf 10000343173) (lf 864791194952532022) (lf 10000343173) (lf 10000343173)) (node (lf 63225878437907) (lf 109962840408110) (lf 63225878437907) (lf 63225878437907)) (node (lf 1108004270019068102) (lf 1062930883168428052) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 1056863) (lf 801734203166572586) (lf 1056863) (lf 1056863))) (node (node (lf 112709673787525) (lf 963849490866044944) (lf 112709673787525) (lf 112709673787525)) (node (lf 103916399648939) (lf 7084387493895012302902) (lf 103916399648939) (lf 103916399648939)) (node (lf 1925351) (lf 945863680263340100) (lf 1925351) (lf 1925351)) (node (lf 3211559) (lf 1062970469345230940) (lf 3211559) (lf 3211559))) (node (node (lf 48929945329673) (lf 100059182432280) (lf 48929945329673) (lf 48929945329673)) (node (lf 918844288368394372) (lf 117661436018774) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 13429788193594314358828) (lf 6789149491433807593480) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3490133) (lf 8707809059874974351416) (lf 3490133) (lf 3490133))) (node (node (lf 1368103) (lf 100059182432300) (lf 1368103) (lf 1368103)) (node (lf 131405532717255) (lf 9150566962934502342742) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986667575) (lf 9002956940865608237068) (lf 7986667575) (lf 7986667575)) (lf 89619861766160))) (node (node (node (lf 11208302727) (lf 13691846691) (lf 11208302727) (lf 11208302727)) (node (lf 64325255864371) (lf 100061195714612) (lf 64325255864371) (lf 64325255864371)) (node (lf 136903762043081) (lf 115461540053074) (lf 136903762043081) (lf 136903762043081)) (node (lf 1153058960071049406) (lf 945853789289201714) (lf 1153058960071049406) (lf 1153058960071049406))) (node (node (lf 13892706439) (lf 79170474770448) (lf 13892706439) (lf 13892706439)) (node (lf 68723839311931) (lf 109963377606710) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443613413) (lf 990902975072010314) (lf 16443613413) (lf 16443613413)) (node (lf 3326259) (lf 7305793449980110340134) (lf 3326259) (lf 3326259))) (node (node (lf 14698111123) (lf 927841584031383576) (lf 14698111123) (lf 14698111123)) (node (lf 7896134315035445444742) (lf 981902379933450326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175194319) (lf 9002857859474782650376) (lf 16175194319) (lf 16175194319)) (node (lf 3514795) (lf 945859282820808764) (lf 3514795) (lf 3514795))) (node (node (lf 12416508041) (lf 109963645501484) (lf 12416508041) (lf 12416508041)) (node (lf 50033483997203) (lf 860288693024784392) (lf 50033483997203) (lf 50033483997203)) (node (lf 70926621024313) (lf 1098968478964940820) (lf 70926621024313) (lf 70926621024313)) (lf 100066497314840))) (node (node (node (lf 9731907719) (lf 117661435084835) (lf 9731907719) (lf 9731907719)) (node (lf 135802102669491) (lf 1116998268757737524) (lf 135802102669491) (lf 135802102669491)) (node (lf 1126020317460381850) (lf 882796792805621798) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3195139) (lf 882808892064038972) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 981894679593959440) (lf 10134659219) (lf 10134659219)) (node (lf 1564859) (lf 963882482926272570) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 129755190755432) (lf 16577781927) (lf 16577781927)) (node (lf 3522881) (lf 8707709972986590625834) (lf 3522881) (lf 3522881))) (node (node (lf 120958896783500) (lf 1080969471201902616) (lf 120958896783500) (lf 120958896783500)) (node (lf 12175328513094792527882) (lf 136353133035604) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1990771) (lf 747687707492532236) (lf 1990771) (lf 1990771)) (node (lf 3441009) (lf 9002983993249698086980) (lf 3441009) (lf 3441009))) (node (node (lf 1053937981793255562) (lf 117661166649388) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 48933972369429) (lf 1098953083654496264) (lf 48933972369429) (lf 48933972369429)) (node (lf 1153058410315284664) (lf 7969822183543728963604) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 10939433004))))))
set_option maxRecDepth 524288 in
private def p28576 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xd76191835c86bf0c8c1af438f864a0e3a1c8c32507210fd619383f4862f0bf418b4de78646379a820c1b720811b1e0dc86c6a0070c04801506f809a1c8a836c3a10a991ab63ca86ac9d93366c76b82091d911ad635a8196a0d739cc01d80f920d3047481583308e8f1d7c3a346eb8f2a1baa833c063034941960ac81789dd31694198870b0f1537966f28ee8a0c7086c05081fea0c31a9c3c54fd589fe17fa770c4e11fa9379e035850106c9036606e80d900590cc618c833087e70c9c1f94de59bca379c20f8ee09bcb102c2038de49eeb102c7ba505f883e102c7bb505d82a218441ee846a8687010c1a147938f2a1e4a82dce251f0610247ce5059863200ec08d902b06610fce2cb83f29dd337ac77484091dc53d867068f6108123d621f9c10f07e5415e192852d099d3fde0248ff685a70bfc1694345872a0d1282ac04f0689414e08283f4a0a313fc27d865e848b06c4122504f864e04141f9504d864e0fca825c4f300ae143c824c079208f1dbc34ac75d0d293db67b683b71ee54116065821685ab0bfc16a504382b205fa820c52d0152080281fc6630b3e18c20dec1b309ce06f281ec4d70a1d40ee2b38563099d0cb618c832c83e706bc04681f294c719d42534a5989ae0cc249fc959127e40ec52c82a714c540ee14d829f14fd24fe4ac8953127e0a744a150398ca6192c30150378cca18c281ac1b320691c2e3ae870a8d4f1d743535035808e06f2819c4df0b5540ae38686a98de61aa26b5c64b1acf12542524d639ace35ac2038d62a05312dc25c861ca04f035c1e4502585fa19e418b50158cf21292809c55505f6032c10a500d8cce0c2a805c31909b60cba804c08d2061401e33c84a68db71e6c36d500581ae03ca800c10f07ed09e617c82789fff1a043824ffd806a0cba7fcc32300ca03841b2424d805a3f14126828c9fd7153c016815503493f3e37a86d38f5e1b4a7a4c1a301e53d0e292856a9e77027c1c74f0581c23f3a3bbc09f07211da617f861b0cbd1b1e2cb810f04a91af62c384cf0b8616ba348c265083e03dc08e468589ee01641a746818f3a1a42302cf450c0a39d233ec59f0b422d72302cffb1a9e13a47928f050d8e3ccc18e84d109c63d1c19787070d0a1ddc28b86050d7a14e2302c4d1201a3d247fd8d4f1e0a1b1c79984e31e8e13a4792831d065e1c0c33e87610e0a1a043b49005035a13d4813859b0a1d1806302864d0c011af67a184e31e8e3fec6a784e91e4a3c143638f33063a134419787030cfa1d8435e900d1e9212f425c81d71e763b4c2828055038e409c13a8583204a40a27a1c1ad20093cee2688ffb1a9e3c143638f33063a13a4792832f0e0a1a043b490070a1d3c1601a90148d8f1b1c18c90148d8f40548068f4909a2402c38287070d021a143b487770d8e3d0c73a84e31e8e18942ba8dff9fd614e2363d00d1e9237fc7fd900b0e0a1a0439483290d8e124c1bb8b3c8d8f1b1c7fd8d4f097612dc1c8839307360e741da8f471b5e03a42ba83d49bff107c20c84071bfe3d0c79d81051ff91b1e8068f4909a2404c7928ff91ffe1c0c33e87610d8e404c7928319013e36bc0548ef7200206bc0458023201a3d2428c902b20123c12818c03101d202c2817c70f0e0540b60f184eaa05712f425c81f30566095a7fec4bb0972101c7fe502984aa3c12813c31d0a2e12ca812c5810b063cec0878f04a04715d4810c5170a75407e01e80f10189407628c82090a750b1616281a4a0371c1c80cc78d0eed405e0b581a4a02b3c94809c4e91ce9169e31385a6a02313cc807c5750a1940362738e74a017134419750098a6206c426885990b0613ac259900789ea40160eb8ed2a007173c098828ca00308247ffcf4709c639d27fecf3b08da0fd238dc71b0f361c0a7fdc1e31ce93fe618c83331bfe0cac197841900723d0c0b98dae8667137401d841f06653fde1d183449feb165430d82569fe7102c07c811c9fe3173c09884429fdf01241a0453f8d5e1d7c3cb453d864a3fba255c53f095614f27f7c52d01520e3a7f6c61905a13fae256850c9fd3027410c81fe8203040407f81a49fcf143c7eecfdd0d793f3e2b483c88d8b15a41e6433f86420cfa003c00700063f3a346c68d0d893f9636187178eba1c5a7f1c79b0e353f8619083448e1f19f43874005800a000427a81c49fbf1c3c7eec79b0ecd1c8e19087229fb71e6c36347398e221c72343c6870e713f6600380011faf13cc1a64fd587420d127e9c50f1fa31a043b446dd8d0e1b72388c6810e213f3e28b837e9f9b0c841a146bf8f3a1afa391c4e506891a2e34587228d931afc3ce86c89f971e6c35e4fc9836606f27e3c4f50a1d153e095812f0059152e2a784b70a953f16096812900592b460ad847a832b06540c6860f057a18cc37787af0f3d0c3617a830c8b67040c12a408380fe020c01645ad8b6612e42d649599f8a2b44152829912b12b467e28ad1052e26027e2c2a3052a0a844b34fc3836a08940fd4fc185c22bc27dfc19902fd3ef60b481a49f77066c0bf4fb5883210047a04fb3836a130412581d49f633ec47d98fb51d1d3ee62f0814313393ec67d8826904b639a27dbc6510c9605641694fb584be395a7d9ce6b1f6339f41318e549f5f018c03381a49f5301247d44fad9f563eb40188d709f5b345c7d5c033006e34227d4c3990689) (ReplayFast.packedGroup 6 0x43ae05d8387075543a655b8fb0a1cf013408f50e5857a0c3437886f6a1c702748704837906e0cba806d00d041d438629181fe8d9b3f3c10a463d83da0b7410786cd0da21b4c37d82150c7a0c3286fc58d0b5d43760d590130cda1b4c37a830ea1b7066c83182d4a1b3184453f4f5d9eba057c12850d780aa071a7aec6c71eba094a86ac52b0401434e3068632a1a3095c7fa859708f5426e32985cb0b9e413c23d4f5d8b2a11ea55ec03f01112ae60948288956f040c1284ab382621112555c7890da906560f6819495470c9c192847894ff07b48098a7f05792a6e0ac817c951b0e0c325864f08fa066c1e44a7f8de21b52536cfd10965273e05888e78d3e1c3241bc50f08d73f443824217a136428410b909b094a2af433c89ce842f2ae423588e72136085c54d84a5018219440c08fbb0202430c079446ba136085c41b83cf15362a345518d6b094a128455e86610cf2116c53f8ab3155606ac18686fd0de641d455b860d07ba120c7ae846b0f3640040a682d314d94246848830ea19f012477049cf94fe0bac4e750cd807e1ed401650cb80860cfa864c6ad218f1be418750c58a5a0f22861c03f023d43060ad849102fd42fe25b84c50b5d42f611a854aa177138c7e450b986aa0f2a85bc6550af942d61d384a4a167125485050b182aa055c04150af817a3faa856c15502ae00b2855c15b02fd42a62c5904ea14f0a0c12a477b8d3e1dea2c8c5910cbd42962ac8214a147012c7e450a18cea129284fc52303f942762728fcc842f085c33a84a52137125454d50998cce421e1868a338c66254e3c486f6906b07b415e421795362ae416c8837106a125425284a10c96193c3288679089229fc84388e7018208b451982f102b205ec4a990991546033c546845b010e2acc079812501a2034c0d481130aaa411437c86f50d5a1b4c10b8215037e07ac16b8103028a00b4149804b03d1426681380d7200a0e1c0808082a10f1254252867914fe2af4325866115720b641e781ab1546411437b8aab0f12273c1788537210e2adc30684830c6541d60ad9074a12f3f443ba509580920cfa849c30b21233ff40a4508f9f8a0a3a846c61b08fd422e2df81270861422625c8254849f18540ae824f05ad421e1c1816308f942160a886110579420e1248288a103138419e507f824a052283ec15b08f941ee2808362a0f3066c07950778de61ea283ac38308f906563078633032a1e7c3698214a0e70e0c82ec1630c3611f2822c66d06191a8635086fc84230c34108900d8da21bea3c2c6ff0f09402633d87029ffb1abc37e4fe982ee12927ebc559042d296634387088f73183423547b7814202a41e447b580b601740d247b3832e1d823d8c55f0af91ebe1a884448f5b345c2058d3c8f47043c2cb82568f431b3c106479d8f1218da126c30104991e6e24b905c8f2b00d452c4345864a0d123c6c2fb20891e0e17a900c8ebf0c647fe475d841240223aac31b1fad1a4601d86908e0306dc7f4424183620902187c2f5061d085617d821483eb06bc0fa434b86360d2a1a7c31b069d09ee17c827a838f06b40e341c5835a07120e1c1ad038507260d681c8842f0bec10b437f863a0dfa123c1b1048d090e0d8824286170bd4185430985ea0c22183c2f5060d0cbe18c832e86570c6419543e3863e0f8a1a6c31b06990f8618f83e087cf0c7c1f346ff8e021bfa376c7010dd9065e3af81968e7f1d7c39f47258ebe1c92379c75f0ea91a863af86a08d5f1d7c357469f8de61a7a34bc6f30d2d1b7e37986de801f1d74007472f8eba1cba34ec75d0d39025e3c180968f031e0c3c046d98f061b62368c7830da11cf63ca873c8dcb1e5437247458f2a1d123c4c7a30f411d4e3d187528e771e8c39d46f18f461bc2371c7a30dc51b3e3d186ce8d731ebc35c46898f5e1a223a8c7af0ea11d063d787408ddf1ebc37746e98f5e1ba23bec77d0f111d6e3be875a8e9f1df43a741538f1a054a3acc78d0eb11cae3c6872a8e3f1e3438f469b8f1a1a6a3a5c79d0e951ca63ce87288d6f1e6c35b467b8f3619ea399c79b0e6519263da86488ecb1ee432447638f6219223b0c7b70c911aee3d986488d731eb432444b38ec612ca35bc76109651ace3b284b2832f1aec0cb46b18d72065a34cc6b7032d1a26359819682a71ac40a940978d32025a007c689001d1a0e341800e8cff19fc007467b8cf6003a838c04d1fc10aee17b82ba857b0bdc15e446b892e11aa216c499085910be24c842e8863126421843bd89360ef21bec31d06f90e0618e838086f70c741bd43e5863e0f92831c1b720c53b861908ee086870c841a14ff786423fda82ac32120a9415e0db9056a0a70c9c82950018b2e40023bbc3250eed0cce18c83329feb06e47fa4f3b864a3cea342c31b0d093fbe1908fee9fdb0bfc7f64229860608a20fdc1b703f507fe0db81fe83fb06dc0fe4fa9864a3ea21a0c32106810cf6190833c87270c941c9438d864a0e321c5c325071516ce0dc85b285170c04145428f86020a3a148c30105210fbe19383ee85af0bfc16b42d185fe0b42167c2ff059d07560da81d4840306dc1004fc381423f0a128c1b904a109560dc825487ef0c9c1fb43f1864e0fc21b1c32306c50a261808288851b0c04146425983720962129c1b904a5095e0dc8256840706dc101436586460d921b0c32306c1)) (q (ReplayFast.packedGroup 6 0x169a8acc30105fe2ada5f8c4b917e1454e1cf915284070bfc181852304053f6623383809283015c4a04c8f89e6015c2ba8c5b80ee411c2864941876e0d3239cc3b7011e0dfa0d0c94103ba068462d8c8f17aa00c460141a1991e0682003c3b7000e1ce47ec41a1a2c6316c00081a1128245646358c5722f2314c8bf9180a30b1c7c3b5517da2fa00d40188c0ca2fb2f8c01c8bcc98b7316c8be81a1128245648b58c8f18d6315c6298c4703ba2f5402b917e98b725040eb8c5aa30713cc2864c5b98b6300c6378c6b1282456462b9183188e082428c9096a30745ac4a0509789a613cc2ba850d212e14ea62dc94118b6323c8c0d16b188d323e0eb894098b725040eb917d034225048ac8c6b18ae314c6018397011a316c1db851b06fe1c74388875500ae323a8bfc399074a316c6378517076e02543aa86cb8e720dfa059c6cb0d3a02ca8bec94122fa075c635517d89ae25048ac81dd065e1c147e8870d0d2e1c0c38781d718ae2f545f6c05709e62fb28bdc58b2099232614d88c8a2f300d45ea5177958e0a7c5895175811a023c6458be7197145ce01a83311ffe01da0d0c94103ae0682615c0f7185545c601a870d0e0a1a5c7e88079053e40f28b7c29f054e27528b6c4bf0a9945ae17f8301060645560fe915503f5077e63584d718a506860d081df12811a663758698a2c707744a0511f897e1522668c12521fe14fe29f814497e313142a641df97e233448b5916d22b2447c0ef91630bf22f546118c6306e604fc4a2511f97e233448ac81dd189a0dc488f516d86020bf449f916ca2d731ac18082fd18e645ac10b85db22db0ac4626516b8ca2196c0ed85fea2d3015c03c51678bb6085a668ccd1189645a4639826322cd45a66688c4b22c6308c1309167a26e313a8b1c4df22c545961788c4ea2c70c0418185b1098207548b0c011003a047a8afc5d30b59338e02b813d00f1334617f83010606094c12884c1003a0752654c2ff0602332c89f8c9c97e32fc46354203813a080a64bc70b0ebd2fc65f88c8f83ba2f525f8c06f22b219743288c6f0afa0dc42ba8b4297db1d5403b83cf0a192f9e17f83030a5a02a410141a1928245641808303034212d426884b7097213a427284e103aa014c00d801d18e60bfc18082591896315c635831b0b0606c417f8303040613cc5f6870f0d6e2f9c3aa8c97076a145c1c78c8e97db1d9c286857518dd2f9e279831b0e1e1adc3aa851b0a320ed41c78ce28caf146435b41a19282195c5f8865b22b20684224844506020c0c7f08011002a013402181d517a22f9c260904d17da10ac1ff8b7897e3195c4a08ca917e11a9e353811c99530cf41b6905517a930a628d837e97e307745f84aff933a2b868af8ae2921b00cc61146579282456432e81a306020c0c1e586571fc2004400981d5097e0e3a32bc94122b2068c32e83cb15c210a40378657033a0c0418190551fc2004400a804903aa3d24260904d180611fc62d8c2919a203a448483dd12192b86570806f1282456432e81a306020c0c17e90551fc20cf40088013009207541e58f49097e0e3c6018c5b15fe117c0ed893f1951457e14d829f163d32a60d1865d079632a4614c0e9076e241a57fc0e912152b86570905518c52b864a082ff06020c0c5708fe1002200540ea84c104b12b86180865b128245640d0844515c20bfc57f8997027e3f840268c2904762a521f1c34f095e0f8a8aec49b019e065a33fc7110cfd456e458829d11694566180830322af140403581d4a2ab12fc00d81d4a2a714843bb515186d20d0a8a7c70b065d4536279834aa29711b43bb51498866451e0308362a28b025428d8380a28713947fb5141874a3f8284fc58b0b51418617f8301190b043c2cb825898fb14842a24c7b80860d0263cc0491fc131de1d28340988b2cd414f8ace984f0bfc181913493b727d414d89da97b30bfc181909e8237046c83085a4928331dc613913718fa31e462282ff05fa078c0f08bd918f604f44a1894105ba248263cc2ff060209b41308c8518f244fe2c682529903138c81a4c77a27e0c0417f8ab718f23114025830305fa3f2425b84e303fa320463b82f1190a0bfc63e82630c4e0ad4537513f988a06f602581bc81670234059513d86020bf489dc5f9056144e62c585b0a26f0bfc17e82f0a26b02740fd513389c20e8419e513189e6015c1a7512f89ca0d0a896c4f3207944ae18182fd046d44a6219904ea24f00fc892c105023d448e272912186da0d0a88fc30105fa296e52d8945053629c288ec6510cb617fa883c44f220d446e174878295d72bac53882df14cd2bae17182e915d5446637486f48b2316542c846338c1e18ca88bc67b0d46046a88ac1250861444e060817ea2230d1c1b8510f82c6186c23d510d81a2034c016510b8ce2128a350c6a1061d44262e68290a20f04942dd842e8ec71bc43b1427b853e048c2de827aa20b44147a785dd1f4d44162ec85e11ea5440e29b8636a20304c422350ff8b76179a87ec15502f143ee0868109034940de3068483206d43e60d482e90cce0a8418550f785fe05640d250f58922129285cc0df0abe42e2879c15905a943c64818b6b079e2d42041c01d003e008400d80c10106034c07950a782b60e2423e4fb39f66429a877c1cb045143160ff8561218943b62b480e10795421616e81ed2109) (ReplayFast.packedGroup 6 0x41d624990748f2b0c643ca5209837206dc903c2f1240b056416b52039c7a371420f8e30a403135c3af51ff89ba0cc28fec46d07212ace2e78ab284f316f413c51fb892242828fcc26b1a7947de034835ea3eb06640bd51f38a4a0e4a8f8c49307e947be03281a4a3db074414751eb823e05ea8f4c0d30349388e20c841f1c45479e27a81c4a3cb164412b51e381ae0692358c1a90289122e23386b1091647863ac8736a3bf15842674a8d891e2a342524473814e11cc1c851dd813a08028edc0c1200941562749054a3b3160c12251d789ca31e28eac2bf0519474e87f91d18e821e3a8e7c4df20661a56262854687cb119c1f2869499c700cc67151cd89d2013c8db51cb8e0e472680c8538a38f3f2c34751c5808a047a8e1c0550a1e3f740e251c1813a07fa8dfc5230e0146f634b871898ef13840248c76a37701247e64a6d94da1432235c46b065546e63b38508a36f0d9c7e64657835e134c32b50898206422485151b5854205147fe830aa36708d42a3446b88d640f28d8c5a1177146be2ba8bb8a35b16042d251ab846e076c11451a9876e4662807c4d3201d469e27490a2a34b13d428651a38a4608028cdc58d07753f4e8cd80ae8f0f3f4c3c351a18a46151a358c4670d61467e0818256a33b178c3c986baa33744dc03b519980b213dc1a65141809213848a0519789723f828b6c4b522d946561d0919389c241c28c8c0a90a5a0e4a8c7c58d04ad463625b8fe0a2ff254c3175179a06232040bd516589ce40d28a5c2bf05e144f6081811ea14b16342d8474b819e4292366c74b0e09156606785590d9944de34d8692a20319b4184508792a618c283dc56d0a8d416608283f0a0030c9c8004bed8e1a1a5c381870f17d940c627190a2871714841c5502380c20d7a7ecc61b02c60b52774c6670c1a421a578c06b20f51eb633786028ef30cac3b9c46b0a191afe87d904c8d6719c4252469d80b2071234ac08f1fb11a2e69382651a2d0f9625883e48cff131410045338cde17f4285c6590af90e0618882f08677118453143398bb2114a123c5230a9906c610c90e0815b14b41c840758092010c027804d09ca138419d8339167a1eb40088013005e0e0403a840b1b3101d60088013005e0e042058ec501f212dc18f8ec713f208241058e531d1e08040ff82b3057e084c10c8e691c7a06c42c284f500aa071436186c10d2a003c36e80ad048e045c03a40b581d202d2255c08f01610e066ed8d17096e134425a8d71070237746ef84b709a20c7c2c08dd307220e3c23284ab0412082c33f8dc71b9a371410081ff035a13d402a82b3057e084c6e481c501fa1b047e586bf0dba1d9c25982470a66168428544ab876a160425a869d09561dcc34587788d3b0ed43b3876f0d171c3c399869d18ae37441b1842915e20f9a255c4d10aea12ac2ce8512870337746ef858107023f8c34587730a2e0c7c42f86b309ea3714811867f8412371c1efc21903fd0e0628b808f063e317c1c083b507ba0f7c1b08dd109e6015c1a7885f0cfd318e27a80550389317e047851706fd315e27980570699250627989409897146410481f2984f13d486b4bc989e6143a578c00d20612b362e79100958b11b48294ac18cd60c2c52fc1370bcd295e060854a94570dac044479984ee32b2358c0fd0b0a0f921ddc4df0b610bce09f8078840714842a641df85be270a0e0c5f90b5904de37f879880a71a9c18082fd1896314c6018053189a44dc09b8c230382107c20a8c732276318a0e0cc4f04c2314c18c81a105fe0c0418182fd184e311c15a8a2b14ae07040f381df18d62f543ca87051fa204ee15885d30a1d04de3538c531806014c89b8c4f189a312c18082fd0276098c639913d18c604dc101823b05b62b32101cc53189e098c639913d18c604dc62782ff05fa2bc417389e28277300c3538c5300a644dc6278c4d18960bfc6138c47056a04ec2c18c73227a318c5358137881a04da09dc2ff226e313c3538c4b18a6300c0298c4d184e311c15a830103ce299c8bc81df05fa0ddc89e82b118e6174c09d8ee883e30e748a541c98cd6179c3cc86ff061d053e335830e80a7300c029814f02e2308c20d8c5e829f312c0d0827705fe0c0417e8c4f184e311c15a8abf158a0bac4e9413b883204de0b98c66812f0ad44ab40539896068413b8c0300a6136c6378203188e0bfc17e8097056a459204bc2ff06022b02029cc4b034209dc601830100a6308c52f825b02e2313a029cc4b180603dc12e917f20b2097401d80f7034209dc6018bc90276050409b813d18c62f5401e8053231e0dac62b8059012d014e0d0805300c2315c27b918c812f068427b8319035a0bcc19887030e1e3f2c36d867b069a0724120814f076e0eec0f880970d61463619881c719531a3438646a7995246343538c02a2ff068407280f122fe2f528c7c13d01122f52830c67b0d45317e0bb8c668d4f418417f830105fa094455b825301ea16341788c7318be314c611819d189e1a9c6378bf1074e05f28c6c2ff06021e2e1288253002a12e47e446a7883e00ec13685a70d4e1e2a681c7031f960712654cca909aa13746624ca99952135c6814ca9847232a2681d13f1a05462e00a80230189462601e8089230f006c0625181853e0a9c566517f80aa45ca89fc2ff060244fa8b1c055027a01d22d3c40b0b02))) (q (q (ReplayFast.packedGroup 6 0x3ae2993d3271cf54c7e98f9302a64f39041048d84a64b00c490c53238412082c7215321a6423422725ce4b04123642990c2091a494c7e3c292fa98530254614531d9c8a08146c4531b9ca639142038e489ad310642008d68a63308146925317811a02ba98aceaf1bb2102c760531389ba3b126fecdf91c0e101c6fe4f4189b6135c7614d1f9a3e107c2048f409a3f3cb42058f229a3b4c4c68e8d1f080e3482989d313083e10246b453139aca102c6b0531188123ad2987ce951b9e102c74e45618ac21ddc973495f853a257a986cdd7027a39d27a1c3bf1e853ffe3af80351ffd419e0dc9066821f165c087530b876e3a9a984cb3d130a11445a249db93b62492565c29f159548e64ed923912654c1e0d482a726054c162ba8e8a826f19ac09b830ea1f7197487d83f0a5cb0a741538964a5c707b43a54b63a5c64b945ad844d16c5386e70d84071c254c0e336830ea6030a74153895ca5ff06d40d981e8a45348a42bb47818f0215da97ec3a701e54bee33685768bd302e405f8fc4885b067c07942bb8b7610b213cc27903160aea09bc1370bd14be602c81c6a5ef124483e511b8b3e198c0d582a3223643fe09b90fea07f40fc91e52ef86c2111a833d2ef0059019e32e806720ce0752978d2f112e5043e08783f491ef4bdc97c88f7054a22d297cc2a10546231297bc21711b20a9c45752f5a59a111a30fc6b90c3e178a8d8c5bd053a46c28adc03d011123be477915b054e0a7c47548ef91ee231414d88eea5e70d5403652f1854a29c2977c65d24d7041c93552ed89f20d92975cddd04ca399a974c58d04a94b9e06b83c6a36319ac8d852c78b76297a622c965053a25fa574cae91889491e335924680cf019c96352e588a2113c5aa52e39312262c225898e966b2cd453e52e1803e006c00881d11f8a01b296fc2611e114b767908df704ca3c0a96dc6e30ded2b66092812315b109368f6824c8bdb45bc2f652d9854e0a8c4a252d78cd619b45b552d589b648ba963c65d0caa193c96352d3813602640d252d18cba4b1494a82c4a59f004400980e2a59b01941b052cb8a4e07fa964c0a503494b1e82881d4a5530f7495452c58a4e07f2961c7470df91a363468c62a58304942dd92a388a20a9495152bf8a6e2a7295ec36d0751490e09185bd2485275614b89d4a57704dc95352b9898213142b552b7824616f429f52b58542085a906c2d1241a0b4a52fc2a721f2167c52f52b388c2129a958c19905ad4abe28e8546a55b06d40dc828aa557149c8e052a988a2441c212873b0e85477e2b291dea54f198c2ce85e6a54b280c493845113f94a8e08b85a10a7d1a060e582ad24c5110e01984b30d0201da097c443087e04bc1b052a193ce0a6c4eb516f864e0c8c21f49dba2de276a402c1b9064e165c267463b9006201426745ed8a9e11122f4c5ed0c7617a294fc01103a94a760ad83f4a5370b7c30792998b3a18c294bc0e3034940fe320903ea3d711148f5843ea52b02840ff529396de2d742d08a8ea5232e442d08a9ca51f16742cf894aa51b04948494a3194622944945c5a3042d28c62cf859d14611ad637886b4a51301bc88852878f261e24940c59f25011e7633190f905d2167c3ce4921a50e0a9c1518920a50f249415289c28a7f14fc2f3528580460074071528388b6298a93fc13105210aae15585fea37b376c93f8ec48d5f015c89891bd00ed1aae33186ab0d5e1e243cb92818c5e19042f3527f84ca399238bc717058149f61ee842ea4f72dac2288b5895d30a9c14d8ae8a3d704ac1fa41578046055c8f55279824609e293bc47d08ee057c82652759ffa1ac2939c5bb086149c66f38370a4df015c91a9182a4db0404099526b82160692934c0d724d11e763ce86f6937f0a8414d89bea4d3026c04f91e3248a0f1a315c62b0c4e3d32933c16302ba0fd2932c7671f960b02931c131051d471e22e86028d3b007404442c189ee1a720c2c10b0581052e8e38c62828f052c0c28146a4c3261458482a71689497e5888adb0536263292ec66b21252cd64bf82a51669424e0d49092a4b70e8c19f52599d4a37441328e5aa4af05dc1d4525596fa14dc5c052538a6e2c82928c537168d493e0b182d69fff3ffc03e524d80aa48ba925c4f518c63f767ee850c8d171a2c69e524988c20ac213dc66b035209ea923c1a923630c2c09b85ea8d07167c8d8415382a61a0a922c06908760d8a160c2c104ad490e35686eb0f2609e40a282650bcd49063478076a47f38547118e26a47b198c2cf85e68f6716f409187b28e2f1b0c38b8684a447113c83f51198026488a13dc27b22320c2a91dca21054e27b291cc29d124548de0198d2ca46b411c03b52339396288c2cf8a20a46343ec1fb522f806a01dc916cfff0ebd48ae0ac82d2a4531e4c3bf49e58e1648024eec9dd05d20b6c4f249dd93ba0b8c4fb5227813a0312912ca1113c20b7c4f45061a0c20472911c01b011148862d185a11451487e0838254a43b00d490dc05518c648668e38076a42f01841b0400589ea14343b3876f1f961c2c002832ea42b1dcc19752139952318a908c6b9241f1e3c2f3520d814a07fa41bc4d7106d33462278cd0849b132c126448b8802122a2d3c26d0b4d02d601880b49f67019c7d951038cca440a905c4df0a8d40462699010a2bb0bec8ae51ed825a47b2853c493214d) (ReplayFast.packedGroup 6 0x31946308ced0866337c1d5841916f133b621984b9096a12641f7904d003a0d941b1838306d62de420c8bf4987b01040c484b909a2126c61e803919f6296419787030e0a1c3c7f18729174e18fc1e885751a0a138c6308c5918ba33b46324d0599de335c6728cf719db11b421983ee987b06242688c3d080e33861f086870e120caa61ec1890082338425c84b709a2126c24b8c3d09c60e9c63081f118ba33ec6328ced18b22e9c680c7130e1e1c7c381837d00060cba676c499225210cc612841f16f130f60c4804119c2120425c84d1093612646768ba719f630f420f83330e0a1ca41e8857519de33dc66b843307de123c5bc4cfb8932104c2ec832b19f31b342294ced896e134424d84970e261c3c395871f0e060f44197857500060df46434c3d8972126c61e83d10aea33bc61f8cf72252335a61ec4b709a2126c24b87270e523f8c382832f00060df40b98c3c99c312e4268849b180a138c60f857507a21c9c394870f0e0a2e9c199832b0826101c60e4caf82e630ca5fcc45b200d18fe24d84970c7d01060c4804117f130f661981f11869307660a8c01182244a460b4bf989a22fe460e8cfb08321d7c384875b174232ba60ec4d1006a296467684b9183a414c61e8cd9883e333260ec49b092e11b4670875f0e061c147f1872918420df41e88d01011e15b460e83a70a9501060c484d1195e14c4275804119b2107c2038c3d224a33b266cc32b0e061c247f187330eb630841f08ba119c233b467d846d199b126c24b849916ae2e545d5835108b60dba5d0c497174129662038a58995f34042718c6c94b30cc452c83e0990f33f460f8ce503e233ba1f0c497093216041f04c7589360f4c9b0832a8b4f05cc0bb8c2f0b4e32ca620c581092e12641f380f902e630ba242c49709321604201848523c20f82242c4970c4a100c2424c31813e00b25ffc09d00592e8631284848e2b106420f8cd502e630c229fc7330e910626682853f17fe2e84657937d199a0624620849918ea0db41b48cf919b205042f08ba708ae1d3c38a4c75a6fa333429f8bff00864d2463a453f9a0a2e846578189188204f4019853f0e621a5c03c8055190e075c63a4ce78132027c1e44c218936125c28b837a8a7f4df4666849b07a20f4c2ba80e90a7d2ef634b8730974f126c24c914c9743078463a464788662d5231fc08f06f90626682937d199a0624673863f0e4e126c3238d07164b15d41e84647a6fa33340c48ce70c7e1c9c24d8497093213848a08c2107a6023c074837d17fe1c748a88711229a336231fc49b092e3f8c1bd837d0a2e023c29fcd07228230820c4d37d199a06241ca905518e906269be8ccd09364dfc6838189057a34142ba83d10e4e1c3c250849906da0d9c5ff913119b1064e082802c83134dfc5d083831a0e34142ba84a1089240540898647093606240c9863f2142359c59289a30ce22e9c153853e974312849bf8d070936125c6828575177a42cc5d04bbda6fe341c6828575092e12649c3938117794e1e9bf8d071a0a15d422d9386893f19d424f5387892e42845b3538596864e0e59d93818cea1ec29bfd37d199a013427083971fc14df663a937d03c62ffa9bec1e11a0a32bc90090d703ae321a9bdc58504894de62f08512a2e300c403b50d789ea015438191711f96435a9bbc04f09d23f223dbc55f0f6e43829bac3010b8e197a056c0a901594dbe035936ea6e7005c01280c4a6e33ebc0ea536f8a020d829b6c59f1405435616390d4a6d7373c1328e58a5271644129528ba526164c543859f16b5164e2ce928a8b1f164c2c7865e9d2b100c74a536988323abe2038eaea6cf2e04549859f16fd4d9627a8fdca6c70f649b0c72b0e0d4d7e2c485870cbd43fe0d5866b21fe0c3a9aec4e70b614d6e30684830c594d66175830c9faf0b4c088861b0c2a0fba067c0cf1fad4d5e2dd844f0bd51ebe1a887af26ab067c1e55353824a16ec335830f0df21ab43a287930d62441c20585e6a4e704942279272a6a3116c1a88374a68308dc7fec0e10ad24d0203ecffd260501ee1a890ec800301f4000807aa3d719c4230849e825f12d425c812f23d60fd400e8360a69f14841c9534d89fa197a16dcaeb05b54d2e2708fcca69313a47e64f9f880210647cf5347836a08a29a2ca8b11b64d0e1e78a84a6833c1499fd04104514cf680a8236a67706ac18642db962a0b6c57d53398b463e7624183dd1f393f063268d6694d706ac09b44c7864a0c8426384bb0a8e0ea24e0c9c10789278e7e08a6b13960b6c4f14a6b85ce0b745354fc193da3f0453b5329a6523e1a99bc49509414cd699989c513ce0ba45025333a66629c41758a8ea6670b9c1768b14830f183c0c35331896a12fc2a350e5840e3a2a4e0c36300ca0f220efc9c103be2742378c5710c590af6026833e842b147c2a3418d83b60a420c3c2dd03da19b42aa82bd042a061c0c690e4857b1b5436986f10dea0af40c19044a65f19c425351638066458a2d3c4d90b4d3ece0838fb28d03171c3405279853e49e2959c6712565498e2e79262a14f185c853532da6463a32995cd8904123912991d3230416081c6c05323a646361a98ec0431dc1485e0a48ffd060d0efe27c83bf242d4c6e98e931b040a363c2038d989b77102c6dd53299f3e10247135311a6524c446ef5329880e107c6ea4e4b9c96)) (q (ReplayFast.packedGroup 6 0x1ca41f48bf5092e121a1f4c49b07d11c065a68c1f0e024da467b80410312126c24c912117fa03a41e987270e1e1ccc89883e119ae33bc5cdc3670c8d2d369b48cf7008212640248b4d0e3a1c448908fcd17fa0d9c8988cd6969b07c41d1839926d233dc6728bcb1932126c24b837b0a2a1c5e24d8497093247748e0905d1e0a2e6c22d8b4c8e034da467b81f10082126c24b84992716307c02483991f9a33941b38cd7174e1c4c38f837b1796145464c8701190647041098716a71701049b48cf722422ff40f88189093603a41e987270e1e3f8c5d3863f19ae33941b383951f9a33f4026841d187d4da60f880410312126c9b4938d081e33f41d18395183e339431f871d0e221ca45d383d32716335a9c6c1f126d201040c4849b092e0ce43a4874d0e1e1cac3ac8ba707a6335c9c58c1f0746121c67e538b81d245445fe5369874a0e841cb80410312126c9b4840f1832337c31f871d0e221ca45d383d319aa03a48a88bf4a6d301040c4849b06721d243a6870f1fc61cac5d383d307a215b49a8863f01d2333c8a88beaa6a3126c24b8a5998260cee1bd85150a8d07c60f8833b0082010c7f0433b83e20cec8c98a5899b31cac3a64bd799e633ac19c853f8a7e0f8252cc1f1067629645eb8cd92102062424b849926a22de45c184911a094d4624d835116e22ddc2ce8b750ce217f2682cc39082e33ca66cc189093612648408c7116f24d445b84c71881e107461b4c058a42133a5ebca5900820dd419e4a59a0aa4504602908106ce0104890905509362f5c62c80e9174e0f4c395871289131cbc1e943e981d20f4a19dc1f120aa31c20f8c18909aa125c24c81f10676122401c8cfb271229641978cf719ca33bc38183e90e1e33f45d3846d19ae10cc5c1448983e20cec0c484d50912296401a8bfd03c631c2244cc1f09aa33bc67d8cf707d233f49b4841f09110fa626a8cfb092e120420c832b1a0e34141f48b7a990f0de46778cfd190e11b4262905319b230fa9c4c0390c7e1c6c197514d8826107c203914ca6fb15e432f51e3982a30746088bcf0982305c8a4c36b229132be6098caf19bd4536262852119b6333c66e912918650cee0c484d519f6010424d84970a9a152c28a84c50a4215b41e887270e521c3c7f18705174e0dec199832b199e337461984072252336a0f8ccc9067607c261ecc3d1bff03a45f281e318a930f624d83d29797126c24b914c867701040c484970932153428f852125ee152c666928306762f042ce8bbe83e3332402084970a9a147c29092f7168107660789188821301845e591490866130481183ef209a057c00a810923c6022205ac4f503b231fa020c04109d212dc268818903e202d461e857526fa4e1c6ff8c5d09221dda6ffcdff18d14e1e24d8c2107a24e16394871c9bff15d424d86250eeb0f44394872f0eea1dbc6ff537d8aea126c1cc83d10e4e3f8c6108c5ca37319bc2be502d8cde17f62e285fc99672e9c6694c6d89360e641e88cdd0e4e3f8c6104c518e261cac1e84c418e5e1dbc2894c3d89d213846384457892e115a244c173187d0ce624c8338816b138427480b50aea31c222bc40f090d02d627084e909a2126c61e83d10e4e1cbc387876f174e02d466b836719ee176428940b589360f44393870f174e1cb43ad874f0e621a7c2448499180a31641b4836717ae319405a85d908ae082c09f8c5102ea309261ecc4109c230f2620c4e109d2126c1e884950e5a1d6c244c49718e231a43128488987b126c9c24ac589e62e9c2ec870f23710f9e1e092cc83e301042748c6c81630dac55e404180824df461e80410312126c66480b103e21c9c1e88575198d07c625b8fe30e66308465d81f1188232fa058c041181e02c41d684eb198e126c664857507a21c9c398869f1f9612dc0f18be50eba323405481ff042608646318c7e816301046648189093640b41e987271fc6308465d872d0e9e1cc434f87330e1e30f425c84b7092e12646638575174e32dc5628cc1077e2f943ae8031191a02a48fe8cbf0b020f841f3840b001a30bc0588175041632ca1dfc36b16860efc24e857c958b12642ec8453082e0ff46178ac5197d40b602080e9205a2f9261ec041198e010461e8188a6ff100c20e8cbf225230ba61eccc3097230f4664937d89c631529b4cd0708b62cf29b0c71123c32e9c65b514d812a0df2861c0e921862f92630c39f1893027c0624c3d893615d424283d1197e1c9c396870f0eb62e9c5d08cb7083a103c6179129198101060c484b909a2010461e8c4918c200ec8a6841919f60cac3818d050e660f828a6c4b909a233f461c8b2519f61c9c3948cf30e1e1c145d3832b19aa101c8948cea98c3312425c84d114b231841978d058e061c143878729174e2c9467e8cef19ae106467b843307de33e624d84991a0e0ea4670c38317252c9624d8b2498c3126420985d919f20cc2624c4e309a2126c24b8ced0e061c3c7f18ba719c20de41be808b012a126c26884e319da1c0c3878ba719f612dc24b849918ca31646308c49086608040ff905d1e0a2e6a676c32b083231a2670c4e318b2134467d84e31a0a31746328ced18c34da46708c6099db134427184b9093633b4219875f0e0a1ca41e980e5180a0e7c8c5904c9a0f12645bc4d0589a233ec271849b093202ac01c8a59065e1c1439483d301d2) (ReplayFast.packedGroup 6 0x2d619c81890006022c2ba849b016a32ec610871d0e5237fc1eb40b586720624001808b0aea126c1e887310e5e315434f876f016a2f943ae8c8d0a5a02a480784f507be31fa05ac4d5016a079428485db194d0ce60f881b10212000c0208367067a3f341ca804f0aea4e1c62e41f183e20ce40d8810906ce01047e6804f18d10ce60d8810906ce000c2ba81890082126c1e8872d0eb62e8420e8fcd009a013c61241f18312000c0458cc30312000c312857509aa126c3ba41b18312000c0458575093606c41a28cb68363000c2ba849b07a21c9c3878ba726ee3162084c1890006022c2ba8041093604249c381f103620ce41a2cc51174d0ce665b8ccf072a0d1419e804306e907c62ba849b07a21c9c396870f0eb62e9c5d0840f19a506c626a8cf3158a3352084c1890006022c2ba849b0932042419c81b103e2121467485d9081e0f4466c8452867312646608cbf0bb20ff429f84528363042400185750082062424d9387036233a466e839520e230dc20583e106761cd20d8c0030aea4e1c02081890362105c1fe8c3519b60e5483841b183121764001857509aa06c419c41f199e633ac1fe8bd682130624001857509aa126c08485d918820f420d8c74f0eda144a084c1090312000c0458cc1008207c460b81b11fee33ca0d8c189000615d424d81b10eae0cee39483d083e304240c480030116330402081f122a22fca0f8c1890006022c660857500820fa49c38c650e5a3374027875b03620d1467941b198e22e82084c1890006022c66083230aea010424d8499009a04147f08fcd22a22fcc9c383d118da33743988c1718ca1a7c3ae80e90366324429680a9005a0d641aa81ff045a244a045c5750a621354592938719f61c9c394870f0e0a2e9c199832b20161d7c20c8407005e00e48f18caf064a027c0848c6519a630dc5f9808b19d10426195840708321d7c38a810919d62fbc1ce83be8213027c192832b08321d7c199843300ca33b461c8bf5011706cc08280610059019624b8499073a11b45c14003831213540f881b10006332467d8cf70116106420f840719fa30fc67781090866335c5d3870f00ca1c0c672832f0072321a084c10507e211b40b983ac811713546648cfb19ee0cac381870f0e662e9c1f08cd719de10cc045848f19f1022e24b84991755000e0f88003074e06c4045810919860e7c65d81890936125c19d84570a2a13141bd937f26c21c7222bc1b103e2022c0018109074e0e7c65d804108ad0cee0f881b10006022c084839f074e010419d8cbb08af126c38b8c8d17961a3438e433b874e330c1cf8cbb0936125c28a837b0e421d6c2434109873e0e9c0c484d5092e042419587090eb60cec2438cde8677126c0c484d502120cac382872907a215b43818fe30082125c19d410989aa106420f840719be30e46758065174e335489484c1098a452438b8bf519261d7c38d8bca80cb126c24b8d008007022c0d8818909aa126c24b8065021218fc3238457174e1c4c387871f0e060cbc001803906fa304a323c18909aa101c20f844909360d1c323856d07a21ca4382832f0ebe00e48f1464783121354203841f0082191c9c486951839191e0c48041229a151a31fcc0f197618fc38e8729187904260d88065011606243238c0f197618fc390871d0d0e1c4439483e107d232fc5f2810923c1191e032808b03121354020849b092e0cac38187050e1e3f8c3998729174e0f841e8856d08ae296419587050e521c0c7f1849927122ff466d836b0c8d115e6089389199d019604581b103e2062426a804109361484032845706561c14346c7290d19115e0c481f10362022c03285210082126c24c8c0f0e0232dc22b8be507d21c9c39983e1197e10cc6708ccc8e03126c5d387010e25115e1cd8cc3092e115c65f83e10e6e1d64243445786d6125c24c843320460e0c5d540658736115c6618403197e10746178105181e126c24c871907a61c9c3878ba7196e10cc89483f109820e0c8a4891301e601941b24719820a430a084c36b0211115e26a849b0832107c60c8c3900720cbc38187050e1e1ca45d38b9b07a6335401f806101ca28aa045c1b103e20624045845707361c643a68cc1083233ca3a6c4d519f6103c6614457892a0eaa045c4d5074e0e7c0458cfb1986103c22b408b89aa126c24b8cc119ba33cc20c8ccd065641743818fe306fa2f2c04591a31921115e26a8cfb0672330c3a6875908ad1c660d8818909aa1c646608c1718ea03a45f981e318c91c6629081890082126c19c874d0e031cac346d07b07a106c60f8804126d21c041d283a1072e06c460b8cdd0c7e1c74388872907d22fcc8a88cb2836301040c48b4d03621c9c3878fe30e3218fc60c841d0d191c66890849919be2fac20e91311866333c02691b6836301045a6912103122e6c20e81b10e3a1c4434683e917a601347e68367174e2fa2346d12109322f3c6009131009a46dc60841b1a242126c24b8bfd18262f3c600837d179601340458c091f9a0d9c6088ba721c206c438c82130d1a301a5cdcc1907d22fd25a6c041031244845a683e10e6a1cdc394871f17362ff61f4863f17d52e6e24d8bfc969b126c24c8b4d182a2e6c6088ba70e261cac38f8bfd87a215b49a84b4da24212645a6863f19b62fac1f487270e1e44c45cd8cce969b4484390871d0eb6)))) (q (q (q (ReplayFast.packedGroup 6 0x25fa4b2ca6112ca0a845674b9d9c32103c7094b9b83fe07ec5cac52b05a52e1619584f50ee52e0e01c832e96e706dc0308323007a2ffa5afc64d05212d5e1cd839096ab00ec1974b4d81ae03441c7400589ae00125a5c039164b135c27a921492f339e42ec8e7c907b20f44bc4b018f46400a562c55f25d901d619f80750679160e338845d094d09162c1825f04892b0e2e7927e816702cc62549139ea6244c6da4aab84260b02537c50103b6400c0ea4a59a08e143a51cc52908e20e4251bc0a90a5a07fa51ac58f07e928ce27285b08d33048c34c9278945712dc26285b093c329bc54082dd13a1276e2c882588b0304c42e781cb0521046e2c080f90235273e080811e8acb027c813864f0cba159493484a683272ba44da403f807e064a4ddc461200d25be2409014926f015442bc4d722e5215625a84c10b6120f642a89ab0ce620f242ac92d0ba626b44a585ad251e0bb442b896104de0a644b782ef10aa3c82489c2091df5215e154892d135a252c176928f0cc608c4119822b117a26a449e885712de239e177902490af14dc30781ed0c5e2aac809426f85c609ba42ac315107b359c4ca47f783f61fa605092c88f5f171c30147ab9c0a1024795479b9a3e37f23bac565228d1dc69b3859325211db60878acc8eb30db4865475790ae2154016474f8fd21f9c016474d8e9a4ad44ce474d85460a9c4a34147828e1cde0d490c881fb03f49bd46df8dbe1dc239acd9d080e368a398c52107211cb64ba8ac9052e29ca390d26d03491c6e26484bd0a991c664fc8b0905d62d1a38bc039065e239c057471587564d3c1d9470184163612374c6e914220b7c4f046e985d60b7458046958d2a276a36ec4db09ae13747d346c189ae4c4a32dd255140d0d061a0865b170a11344ce465b889611444cb4341932a2de42278b7e863f27a450782a712510c760db9346848742b40bc423fa6563a6a11ec04f09d20d02007cc5303420c7c64e81e303c233145f18ca509ea015413b81c70d821b7411e800f0482090c07b8583185a06f4665400f801e0784652831f193a097c8b28cca847b003c0d08cc509ea0c7c64e81e1194a09dc0f18be300aa071c36086dd047a4594665825f23b1003e0d08cc509ea0c7c64e81e1194a09dc0f18be300aa071c36186e9035a0c04606917d22ea196c11e800f063a1fdc65c81ed17ce322a11ec1a1198a0c7c64e81e1194a08f411f80f7185a06f466585db09aa091232dcc0d22ea078c8be81a1198a13d418f8c9d03c2329413b8be300aa071c36181ad05fe1944180865b107a003c07b8c2d037a332c2ff85db15850c7e18f81e119491ba60f081a105fe0c0418182fd194a1ba418f8c9d04ee28dc4dd82dd05e232c218fc1a105fe0c0464286a7227e456465e9175199630b418f80f9081600dc135870103c62f8a380c1ad00aa04f488b46e9994a0bfc180830305fa28d451c829b126d1b8614d89308d3f3f2c0e14695860a48e2346c0f122b5091627a82770a1e1d9c7e586db038e002c12241af835e023433d4687809e4d22323c9cf0ebd18fe21591308b4f199c15187830df24a1c37b45778076372213cc4e118f909be14c823b0c1e167c13c86e104dd09e637486ef04f1151631786430aed126e0ad849102f90426241879a80070424001437b88b64132084c49b021211741bd449b82c2128424a81090936125c5b94161892212820afc16102bd14fe01e8c30890f06c43174485821e3fc222bc1e706ed0426084867100050f8626f8544821304242e9800283631eac37f830c821306c408484a7092e1264230853f177d04260d88109151a126459f4109821206c6253845d000716b4001418989ca0cf205ac1e72009022e19284df1809000e0d884a70362128404580030936123c5b8808b091e000c3388189093602d2001c1b1090a000c020c64f0c9a1eba001c04101162a340c48003036212143278b3d08ae0f141a8833d07c11216045849b093212142438671173a14fe5468b84890f06c425344858312121c2ce808b093612645cf8a8d170d115e2428456890f126c24c8b9301162a34683448587063f840268c711a0a11b42428417081633a2242cc3707fa30d20afc15f0059115e22b8413081e0ff4661846d197d115e6608407083233a42368cf287c30f8467a430b94660c2a1f4c64d094d022e24b849901162f040d88499092e022c0c484a70ce22efc2ce8baa811706c41f4818908ae0d44997808a88af4cbc253864d0c9e11149aa808a88a70d4c2b283ca87d3062424b8b57092e2da42d18a888117126c24b808b17290f862098cc687bf0f141e38659033e111a0f2c163211906c624c83df036211841f48b5507be06c433881e5094a123c0c485a309322a520f2c1b108c20f7c08441b187be062424b849903620f7c0c4849903ca2a341f041e5893612640f243e989322d921f0cb85170e16745bc408b8936125c04543df8312116c22e928a87af184c30b84ce877f157c1e4437b8932126c2308b4a868b035c1e54339809a3f320f8c58f07dd06c65df8bab092e12640d841e597262e742ce8b9e836316845574109892e12645af40b596ee16745ba408b974616745d24065886611b48fe84c507dd000e19c81f1036204240c48003011602d460781e519762c94396877d00ca169c65f4065886601920f2c575270d) (ReplayFast.packedGroup 6 0x16ac3df82170fba032c2de81a705c61ecc413860f1056064432487650db21bb480982b724f120ae18e85550196069c3d9882714fe1fca3d9c31d05f606e40db83cd05a20b3c3d9883085c706e40db82e28b5706e40db85ab05c71b3417145ab8dd60abc25e84cd0b5620942b681b9099206dc366882b04de167c2a387f90a6e3daa415c31d037206dc428823b1de207b44014825904a08cc4194825837206dc11988a504de1b3442746eb8fae1fbc42382330dd6229a3f7c1b9036a0aa4145864d062d1bae3f781a7103e22a418e80cb104a214c3758806904b19a418e855505f606e40db83cd05a20b3c45187b38c0e053424b87b28dd71fbc40f88a9063a07b480986d70dd649e411d8838903f0abc40cc673062d0b8e17187f3104e0b9441c42e390320b8c17687f89033201c1708852902b377412e8e668fb700a400b811e8c6718cc77487da8f0b4bec3c29100901b06e40db920485bf0b7c3fc480983564c0a31bcac308c50c764068809036e06d431b864f0452066c18e8029002e125408f817c90231fec42e82e51091203e24a8fba901b06e4404864b036e06d431b864f0452066c16b867905e120266b3831c8fe3123c1c947db8fa20f343e1431d8c6e08b43e48637063a08bc442431d8c6e0c741e78872863b03842b4831c8c6f20443ed881f079a18dc178880c8fb720943ed848310311f6e4128637101e20243ed87f11dd214dc40a47db8c6e203c0d487da904703048598236904342cc2a3480d901a12f426491b31041152611a85489043203431b823721661c6a406c8090fe218dc0d981b7265a20844068236904320240d981b70fe24cb40608810902b42cc410480da1664dca404c7f10c6e203c17388089017133425e85b08c6f2054405882b104618dc406880904de2092415c81510161f6c4158297101120ae0d982af102a202c31b880d0372202440ec23b1ca9205615481b9036a2b0c40e8c0705160a242da8659033e20944118841105618dc406860f0cc608cc4108815109a1fc240ac7db093218dc40682f70f4a1e7c3a286b924e6154c1a383cb1029213633285370c5d210631b880d10120b843f8482b901220942cf8823055e2024412859f104618dc40681b9036612f426481b5180e202c11d87f1046620842a385371ccd1d860d98dca8c6f06e40db86cc879b058c1e645638ac608a231ac6370c7218d23a8c24905ad1d1e2198af08c130b4c167852b2381132e0ac86cd05aa1654325825505520c5a263c5ef0bea197a25dc4ad239512ce20d84091e790f7e333908706110f360dc81b70c360b5a1dcd07902f101f60d4807d0d61006600c932f003219c42308d6710c90c9e33785fe864b4c8469d43238ce2118430143218b8e0a3a0c5c2ef062d04262e385fe80f300d403c40278c161824259402187ba10bc0c587b8803300645f9887c80330c843a884cb097616a41918325064e006401090a1094a193c1e28027076e3e2c2008f8c804f131c43a40218ec2006608484950ea2000c26584bb0b5200840138323064a0c9c44688830cc6167430683cd07ba220456683df108221d400c82f90b7a0a7c1dc9210879b000c0108323064a0c9c7c58cf1076e21d45f783df110e220400c83cd0e8e441a084c109064a0c9c426432182120c94193882b109a20ac01083210b3a125444643219056132c25d85a906420c8c19283271eda3dec43483dd112621d41ef8880912712544154869892a220a415c751099612ec2d4832106460c941938aa30ec23e0c7b68f7b08ce220c4498bef098d1d86010859d17c622323a8c4cb097616a40108321064a0c9c3a88f6f1ee6167420187608ea3132c25d85a902120c94193882b1f2610043a88869109b124c0f2884c90d3132c25d85a9064e0c944158f9308021d440138f95092a220c43283dd08b62202415c4cb097616a4010859d08321d8644684950ea30c8419283271ee23e442038f968bcf16f414e85e68213008443486630c1e132c25d85a905ee009c191832717d22fcc43e88830b3a125c241882b159a22042dd8f9d07ba04247cd87510de612743cf83cd0ec218b44438551111714c42be482b97e621a4010884104de20aa434cbf31119219e0d49302879b19a41918327079a1d842dd85bd17d622023a7cfdf1791008601090b311150086010874e8fcb14c484c474f898e222a366c2ef18091166188932c87d3167c73e402b88b21b341964027804e00ac3f2844d10cd00ae2248c00804f0fa42248c0110d1008624a888a803300ac0108027003212543a743e988920fa48b746318c1a199c3184c078b8e0a2a602c159059d3006190832306dd2ffe1da8c289027435c90043cd8aaa154c40983cd10e901e6916807897fb119c8a24bf589ee4be20cac2e503292fce24a8be297df0c8c1928be497d72b344204be989222a8a1e6c56906460c9407083cc97cf06640be4aa382b62a8a5f2c55f07892f8e85984c68d8b03843624bd7845e07fa5e9c59d08a24ada5e7c45f20592f2e2dd82a7220e47442f34a35946a377c1318dc8946b09841368e6888eb197c23a8a348c670b7c3194bc189fa17148a34bbfa6d63a725d5c51d0a3e197a5d3d2d3252d29860b984a092cb2594530829b052e29f25d2c58b07e92e8e32c864f0c052e867a08e9b09a63a62567ceb70bb63aea530c951052a)) (q (ReplayFast.packedGroup 6 0x4f408d401f887e04ac22040178f8e007c00b802503220b6418e802904660bbc41987f3104e1bac546883080531924859801f9052005e00b801f004a157c25e84c90afa15348598016803f19dc3258806802f005c4058191036619241898311031639f400b81b90366007c1f4876104ca395200fc4bd0992151c00b801f037206cc41c87f5103a1fe200fc275002e00a418e8213032213340dc84bd099206d426181b7046e16ac188863b003e0a2c14481ed0ca6066416b86d8802f00a400b802503220b6418e84cd037212f426481b5098606dc14985af04ea301c1458289114a194c0cc82d70db218ec3758299114241d49b945af8052064436a8297054220fc2d782ef0db116be36a82970fea21144058191063a06e40db81ed053216bc0b8825f04d637b236ac757063a06e40d981b70fb21f7c11d81ed1c7d0a6600b819105b20c740f68299202614c43d086d48eaf0a4c18e8213032208dc189818b0fc10a660dc81b3036e0a6412f8d830c2338fc1048e668533202c0d985af05320f361048ec68533202c0dc86111b5100a60c8831d037206cc0db83cd05260a8c15287e306261f6414c859f04be38fc0f6802885330f3414982a50fb2202c18e85af03da1d5c14c82a50fbd1d5e0dc81b5036e0a2c144865325621f82308c80b036609746ef83e91b3116be0d981b71ca50f3618e8213032218cc1e6413b9f963f4461382750275125e09291b487d305c40c843cd87d216841e687fe87d3202c0d98e7c879b202c18e8213032206cc11b83111cfa0c740c88213046e0c4400f81ed0626167c014c18b10a5007e0d981b71c81005e0c882d9063a0bec0dc81b5036e1f4c2aa8757002e1f54334801f0fa2125c01487c105160a242da865303320b5c3e1861102a21ef43b188348053005c3ea8757101606cc14c83e90fad007e3ab83cd0f8600940dc81b5003e1f04145865320ea1f2200bc7570b561f0400b83cd0f86007e11d831d037206dc3dd82971dde07b43de40178eae1f142d587c11016133401481b3097a06d400b87bb052e007c22f81e907ee1f3408f91210f35007e3ab801f036606d400b85ae8f8b202c300475783220c7410986328e37113c9464633862208da2d7c08903d1156633883c5094e118422e8362804b18cc2ac87cf0e3642cc4308873099200941c784cd037200a400f81b3097a130c00b8757200e118422d8879023e22242d783650b4249641db81b31d551c6e42d86131109156631985590f9e06ac38d886d110a064416c84950942226c3f6845b1152227a38dc305216619d438d90b7100d18ce3e78833216620a22acc5590f9e08cc3e945598f8a1f5c3e587cf0fa615640d487ba8ab31ef43e286670ab21f0c406864b0caa18cc3f5c481214118ce3e2866703220b6418686f70f12222c319455983220b6418e81ed0ab20c323e7c7eb0f8f1f243e387cd0f9e4acc3ea47cf8c261f1424a87bb094206a4153845108b64d4c3e747eb879e21cc44b86650fd6184c42c47eb83220b640d5933b0df21e4c3f58843112211444474843912e210c448c6cd1129210e44782a7037206d49a9859d1122179c56188428c2719e46b343ed8c260fb45684bcb80d247ba3bad005204e1dd4973864f06d6129a3bac0d7200a409c3ba83c692a719942cf82a30c5e254c880485190a205ea551c88702f529fe32590b694df3a3c1328e568b93037c016443f887e2acc2e4825494bf196432785fe9153045c150844d024a49d418348a7817203ca289c04d2249144628984a90a210bce01982f2914713e49a648939fca0b0201fc45107ba2f2a00cc019007d14fe00c853e87af00641eb415f8032057a121c0190485223600c90ae910f006485648838032423a440c01920cd17a600c85e890fb0064858487580324b82434c01923bd219600c910c90bb006481d485180324332427c0191fd51af600c86bc909700647e2454f8032153a016c0190059133e00c84ce9093254c31a484786322e0c01c9008908335fc71d82091c5120ee0d49216907306cc0db93268ddb1bb41d6482b88f61c52412c0390659208e0ce865e904306ac187481180d629ba3f8c21d0fe10936266824c900f48240c8475182ba1d4213cc39704f1200e04e90d481b30064109831d01b1200633192808ff70a6492145618ac20d123f8c52725a11fbe1539246849b172c12647dd8cce297a3dfc667253513ee153925c80cf13ec03347b381be4bca13dc29b04f51bb63f883b28dd7054486c4649863a0b7e10982368323064418e82df0c9207b437681b3036e1c6c9968eff0dd64dca324c6491096064625e84c910420b7c18e81910dda084c0d981b710464cb2375c1b703660b7c37593230a6e030411a88848e3f123c74446ed8dd60b7c0c881b9036e0bac60288108dd70b7c0c881b9036e217437682dd0dd51bb616f831d036606dc324885303da390a375cc0510a51b6641d85ab10a11b3624a86b285bf064440382df0ff619243fc87f30cce06e40da86cd0fea2b0c2d5880110061f6422792c68d9b06e40d9823b1cad19260dc81b718090b7e0dc81b7180a0b7a2d5c1b9036a0ab460342e38e3e30a216fc2df0ff50ade3f8838e832308c418e81b9097a13240db87ef0dd6064411988450d9a20ec2a387f50a6e0b940f68efe83234094375831d05f60abc41285550cca) (ReplayFast.packedGroup 6 0x3e0238dc66b0e35009620580248e370a9c38d403f8cd600fa010c48300410a7e331829e848706441214c3d835230f2606d2bf138d229620b88a4844b0894606469180761a422f3c66b0bcd229e06888a6856f14b415b4cc98b2a332266dc04924b532de09490828237046c11a801697a702140408087002e00b234cc1bf196d191e01a8646853f0a7c5e942f985f21a6261ec44b26a505760ae8fd689970bbc26540b3841202ca5ced0f72269104e2068412914330f44508b9c987b3df47bf841d1c21104e2098c3c856f02a415b4cd9851a4ab44254be3880a2f8c7bd45978b2e499c3d14883a55a220a66bc2a5165d335615182a11355334e150898e999f296c14a82a112b512ae255877b204133360c888648617199c18547838cce45fc3c14b27a0b62c9c7ba87609243248449992b513e9077e4ee81de999706a42d3c2e90b4d33261618252998f0b0c8f24cc5a1ee0bc2661c1252121330606080f2997f444c0609078997b107c2058f54997719ac1844cb9a21e0fcc30d4cb783424142659c16b0fd930564518c1499631f841784cafa0f20ebc51b82d6915306a4454489f89aa1ffa1acc35706b2227a414c15f08f10476202811c814f008c0538828994f0b540ae86a305a13296180884b005a06940858290993b2f042ff497d92fa25ec4c19339128532660608c93a0f205ea41dc1231075324612a9206984341e47a49005184132360ad902890531ed441445e98bd210b2645c7b721c2006c1b245a9a6be16a2643c03b1ae131ee2708c7a990b0bfc0d24c838ca219742be4c7f89ea3f74613450b8c9a142a63ec4bf06c931d69b18b8298e30bac1084c6d9a4a081c6954c69a1ca393a632d32d1b2e08147284c5f84163a02365cda5040e36aa012c0330049146e28d8095076e1b2c8d44c5da4c6118a62dcf2b1b5a082477a4c59876e0f5662f938507a92bfe6ca82091c9d2bb6576820b040a3be2576cf1f04123bca374c6e915da0b945904add95ba263c4ad829d12e52b8628f854c95bb45dc14d82a715b91f2657f87c9260225d23e4c7c915c1315629083c898a723c4481827b11d9312e026934a988b06a48d84c418766123c8c84c3f814a08022f5c6690bd5186616b86150c3130f64508e249873185416b42c5858a1fda61bc4df186b2eac2a34c339faa17fc2e381d4911b02dc4464c1f8a56307a30dc61b249d30c627a84f31da130be2798830985b05740d2810705ad30969af90328993132425e85469113006c4444c2197960d9260fc2c703f930762c7904c98330e1c1e44c1783f607f400984b71f912c065808ff0855719cc1554c1597960d8a609c65305860a42608d05126e130368b58c0c981f49dc1f74c0da52a12fc9b84c098b96197a600c65305860a325f9ce7d1caa09946e54bef86e20ddc22f92ec97d739bc1db8e70803f1b1c00f4be997d23a5c20e8e9c97d3106c20f8ec097c7106c3b04b278ec2107c82d4ae9833645e246bc8d9115e0a6c46b46198c32133a572c24f05ae186c1f74ae38812107c6df4ac98b1e1afa537cd791afa101c6bd47c98f920a7c564496392c6106c20e8f2c92c73c9c20f8f4c9163106470048a5883e10747be48a1882a105c2088f828b9717342e584ce913f0f5c0af847c913710e46f348978b7a258a44ad18b018a04cc96948918a52197a447c451254d17de2f885f70cbd222e29184ce9113008c09948858202059c4144879856221ce2f985fb0cbd216e42d88731ed217747b148738bb617847b24861a3921daa42dcf211e3a176478c42458bb61354122485997561532429c37108760dda422c09d0c1207ea421c1bf034216441428bab099d20fe0df81a1034a212c9b84839833605f241ac6530c9617fa419c16d034920c601d880a905304cc0d2482789be153240ec4f310151f363e68704901b3a0c1db8e809017135c90a477389ae1dcc5c147ff80aa13d462d47f984d63a3a3fad2d301891fce081802c8fdb03b40d247e589ca44e23f1cd9709a636523f0c15902f51f7e2a784468fb3057c23d47d787ae11da0c9cae9188a064a3eacb2705362b923e9cb0b079e2c42351c59104a90f962948392823b03e401b83e50d4604723e8cd8b1d46082472347cf9c9a364c1048ebe8f9b3f4428847cb814e0e423e4c29b054e2b8a3e3c86501e51f160748d5e8f8729bc6e647c1a0ae148c1d647bda1a641dc3dc47bb86ce1d1a3d4c0d904511e8610c8a368f0f13547e34691883e1a4481591fe8ec705940d247618ec21d8c70f84191c1d1d8e20084031c311d8670d8e248557171c155475782b20bbc0bc474993f249445a1438f871e0e34294847a8b0f137c1dd8a2b0b0e162409585468e671ccc3a48143027e372a3a4cd290282345a399d30d1a691bce33192988db3163c91846d589aa1e1c2d245fd8ce211742fe46b5806603a498b46778a4607f4324ca3720b918ee256837e8b5f40bc8d444b189620dfa2d5cfdf235115068e084b7206913360278ee08987008c100449791620a5445a43e59fc61ccc1f244558026008c08f44418352125a21fc6b5106910ae3a68b1f12ea0a9453943e98022461a014c05700510f8e3f2857c863b0cfc19e8011096a0d8214cc495221500863d486f30f4a1d14010412b8af64df208dc5410a86133a014c42b027e03e422a87490e1e1ccc1f1402584d6))) (q (q (ReplayFast.packedGroup 6 0x72c931502b81d234f2811c1dd24e140862ed87868ff3408481187f91b99408e13482671bbd4086735901b9cfa09b46e547b38102074409687b29ac7176c7454d619ac2358a804d29f03d137ce6f992dc9feb29f415389509fdb49ac12847858c8a1e127f5c3c50c9e12927f2cff91bce08a25bbcb8f079e2dda4c0c98116390ff61fe8eb507fe377a7eecdb904a5329e28f82ff1fda329c6dcc30104fe2eaa3e2c7c51b7121a643483c8830b06140bd4fd7889e16ec09291d308613e5e9b78f051f2d18de31b82b09fab059c3da469d802a1a727e3c6c11d3a135474c446b89ae11aa7e2c27f0586197a60cc0db07952f1654b8a95128e00fc53943d785fe09420afc15f07ad2ce601680db1831110620e85a10b2626e45e2844116713e9e10b85931f153e0e7c188de97532f1c1e78ba8977b00045de83d29f3f21d46524f9d889622fa629cc53116d2f8e5f183709f3700d401d8d169f2f2bc47f891569f2b10cc1f94ca99952309a411c19b02f1172622a811f1096040c14842cd84fa09fc16688230349036e06d85c89f270f2c06d873093b749ac4ed45038c9e140a7c8cff904513e3668e84c3184e37927c5ca81156a30f44aa4f83915e236461e88e09f0319a491485ea9eff03a45ea4595956e16cc2ca90f2859b06941668d249efb1dc47474f7b886607c27bbc2530f853c664828b6d079e2d4a74ac3cf165135966b28f191d290d7e230845d06bd3dd60748d869d5f4b0c9394d699f3e35a274ace951d3935a67bb84031f0d35967608eaf1d2d35866b48d61080635927b9cff515a13cee79d810e9ee30604821919e9e773f643d14f198832100475a4f0d9bb609b47624e1d9fca2fd23e5c5210f95321664282548a5314a479d4e1582da2e9a29dcf190a752b8e4e38a0f054a24a2261d32920be38742038e1488ff14ac16584c313b50f5e1eb847e94df2b8c5374dbba26e0002571cae31b7636f2756c05509ea3ab2706c02126b537ce706826b04be37ca706ce0d04ba3c3279fc03b006a346a2aec10323c9026e33a8f3f21663d942ae809b04663dc42ff85c714b53dc65f883ba9edf17148e34f6d85fa161a7b2c46106ed00962ed84d500493d2e4d5883d0546252a79fc09b1be308cc859842a892f125c46b478fa6ba1634603455d8cea15f42ae850b0f62026c3c782332166333e5848c83930a0a84541478f81360ddc230845b06e20d94008801b110608cc85987c8813742cc04d82350ada37c411988b911f623cc1bb846108b61e3c487409b813632040f4409b990642cc04d850b0646333a641c09b0cea15f452f916503d1026e859809b1906333e11a856d1e7d320e11990b3046a15b41bb845b1be223cc48788b90f1f333c484409b83d208cc8598235008e031404d878f0cea2c244fc8b4521ea428459e8b41168e12042ce860d05d60f7a3c7c67506ee116c641878e999f30f44854ae795ce0a6c5974475886a11d2563c01d01c649aa52dca5b199e25cc14b8ac6919341343cd4895818a006c44a462b919222aa314c62b1ea618a47a544878cce121a464c8c911953d56950892698db31b469d4cd39eaa258e96c8cd3042d224e44991989163258c6fc88b11c0d3d569788b129e7f37c447d4f19a0360cba77fc8cb11aa0a9c4554df19dfe37c40748d4d169634fa6f8cd0f1b5a00d46f88d9a9dff35440748db09df7028c0d24df189ea36c44058dac84c7098c1368df09deb260c1528b389de748ec49646e98dd24892577c2e505d62bba778cd5d10263b6a777caed16492b1601a8b248f1f15f41b88bcb158912ee19784bb1015178e3c785e28f571eac79f4dd79cf6375c7354ee185da0b9c5904ed182ea1c02756d0490a1939360748db49c9300441b14e43933622e41e789929c4b11145b1435da6de0d72711ce491b1e08247594e1f8ad21b14070933e9c373f44709c5750a2138462e5828e86bb498c1ae91f709fa0a3a4f2cc6313ca1b0a707d0d70ebd37fe2b480e1045137f62e5828a879b36641e68e529baf081c7204dbf89ae136c7a74aed806a00ec68c46cb95da1b2c6d947018e0239ea6d4d253163936961898c1f22aa4b147e1865f050e0b121acc35920a51c063808e6a9b3b0bac3c24d9395d60eea6bec09d1af7087496540d581aa4a52085c10b05a9349693582568827104c4504ce987660eb423883e495d7131467442db95d60b6c5474c419d7234946c84b3398820eb23c1c59d0f052c5e988930e87fb0ff420b8dd4930323cc1e78b1692f725ec4c0844b089e20f24c0c981089a2cba4bdcb3312f611445954d799d5a375c2058eba9a4b082c7434c65a6463192163c2c705e1347e562857c9a0f15d474c4a359d3a098c72c47c3946a1f0a682cb7112120f3c5be4d018ad24bb267ec0ad1e090d4e1a98385099d33ee0cc817897c73c146f34b2784ae4ae48f2443d887a10dc1b74761964e1d8420e8be299f319c42d647af8ce21eba2cbc597159933de974858d190b042c0838c8504a533d6448839099d713cc3b94cdda47e33ac66e48918a4a2242236c46d07e10f8651583e099e70a9c95a4cf18602171c5d54cef896a447a676c9ff124e113c5014ceba47e388c20d8fa298130c0460447c1897e12dc26287c0990f00e4643415d82ba00b2674c4b90a8d339604583aa99c321a41e54cdf8caa0f2a66ecf87083a) (ReplayFast.packedGroup 6 0x3fa4902508f81da331405b80bd0562212c4038fe98c963fa273fce7f245e34aa846c09d218940ee1488ff98c9a12927ebc0c107713e369858ea09f1718945ae4f4386c2116c1b24e25a59a38923f8cc1f0fe2197a27cc4f91e8501a6034813295fb2e045038b1916fa291c0c38afc9f0f10ec2314f858a624c8442087110c2e1ffe2ba87fe9f073a8471c8e4f0a363a9a7bbccfb0fee33ec87b4ee384fa3b8a7b2cac302623b8e05281a494b31f44388832509e6015c03b861714b11926324861a98fb2e4429b8b8c84f7280c4eb89e704f6249a5a6c0d301ae31f45a649df8ea20ac2137c9c5140a275c13789de931710dc35f495ba432309a093cad91316049c4ad4eb989ea071a448c8911699380691a850e999b05d46668fbc9ad319042f24c3f987e08a25cad295172a1fda6b0ceb70aea3ae2451c8a306c53296561910906c9322e02a8d4a8edb1db480149d18b2648844e8486189a615d44309010986f01ac0f44bbda38221142628c8497774bac7634bb19e2e3c842038f12975f06d4035802c9717139419c4b2ba5163a3a57fcf2709663802559cd411abe352c1228d448cff082c69545978b2e400a052c0a5059219fc6924a3589ca437a4e1c6dd13863e1c26c8f849387134c26a8f8892fb411c000493384d6459a497c6530c9630da44bcaf103d11fae30b8ec309b23b1230bc4d509a63b1a23bd10f2082080430b84768e6b082c6ca471195fe3b0a0a5c14b00011aae356874520fe4a249394111833e044406d46a5946e3192244d18b104511062dd889683a31c44352401f9566007a0a2c9e905d2284201fc1e7007e0ab4157924906ed00fe0a2803f239d051622b803f08b605541889249060209d416c84490a620a4c00b8aeb0a964cc41788d67092a0564330864d0c96193c0ed81e1046e07441b882131ff207ac0fb83471796069435f8ca506ca048456880c3076a014408981451ac211044be892f06121bdc367820f01d22ef2220cfc70d561cd474b8d6908823b8c6de8c2701d2122436147358ebe1c0c3828fcb0e520f4c074807103861cd2355c2171f4e2cac7c586ab0d6105164e19087060e1be43568745028a2cbc4a585a713551e7626b832a8f1b28d473f403fa16600fa316c2f11eed00fe7b287eb052614c411985790af60ddc2248371068e24cc22d878d0c5a47ec01f81ab0f3900fe5c58b910cd6168418781c90dee19043c4803e9717169c1748ee917111e3631690870f1a0b9c18386f90e8a2cbc2d383e313562ebc3209114965f2eec4d69273176118b610b8f830cd606ac18786f90dee1d143c48b2f1f4e3e2c0e486410c592cbe5539273129524ce850829304660dc41a3837708b6270c499916d045e322c9248bf1206615ec2bc81e103b62cbc894903b02ea4c6c3b887c511e52cbe18082751f8e15b459784911ef52cbe6f284c326ca3e32595c21712862a0453c8fa71715270e53b8b2f16622cac41e86630b3e3f5a499c9c313da27bc49288cb13ea27dc2dd8125034e198c951492f926a24cc455892f0b3a43fa843c1a9035622f2185c2eb0615241e17590988f1b288c51089cb0b4e27b2351c0cf0f1a241a1ebc3d70d4511e602287f4871f0e3c23c50678132038a5c5c6631fad25de30d827f0ed1257e4af89769697101479146998d320752569c29715a5140e3268502807f18b45c5899f170e00fc590462d8cc618b2350cf1d1e2636ac5a58ecc81d706ac35080ea8f3b23cc45c890f0f3a244261ecc3d20ce3ec417f8590a1070f3c5484acb83ba0dda4d0c9a113520f3c45e47d58ff2467c7d843ff95961f52014c3ff005130f687487f8882711242094b398c962ce2572c3f315c927761538c3c84a7094c4ee4f6f85de410a663c6711edd149e3339358844b066c11242278a4e089a3f9c1b90fe5222e0db888a90db005c11a886c8c3f198c30f483f836a20fa421c1b91085254e174895296731954663483b853620ea572c10d15c911fe6bd847e86ab0d5459c507ba66e152a83bc7f920eb44f47d841558a96055499b50678ff216cc7d84c198b3a3f5a565c2a715950d561aa8c18a0b7078c1b84fbfa63234aa7ddcd371a7a10646964f9180621aba7b8cc6300aa0fde074932482ab152c309854b02aa0e841d283f724920c0467e8fbb0202439a1fbc54b02aa0cdc1b69377074a0e8400b81e9046e0734443817e82ab116c1fb92490a96005c0aa84951ace19347b8804503b617227b8caeb1f7e3dc40c6415595d6116c1fb92490a96005c0aa41d183ce08dc7c8837082ab12546b38cfd17ce05f432680c302aa0564443825703a20a427dbc1cf04510fde2a58aeb07ee40c422a904f092a359c3269067008a047c08180ff1f623edc146893f1cee39ac82d89e2a0cf3efc7b89043051a468c49f8e6b20bf278c98d81de87ef2bac2a58017092a359c67e817d07ee193464080c302b2221c3b091ed13c624fc7354af383b637fc11b42e19af6197a129c2e705c20bb4579410b84aa042c12943f782fa05540ad83f6a0b73e9c82bcfb51e5933f624a81809427284c467447f88fe197a5cbccfd1bfd284e50983cf143d245e5db8917079e2e5a7f2c0e1046d3bee7f2823691130ac42c082368e633bec4448730a0a307848125049839608da113c22725293bee3e58efb0e6140ee022918b023d40be49f879aa05b)) (q (ReplayFast.packedGroup 6 0x2f2c06e87a910ea195452f85b319ae2b4449f81df072618a42454c05808a44940de93771902428c0f181d7013608dc72480c51bfe05cc0b884b7002e00b43f98ab9180a077c73f893f106a389273fc62917623c748d78f1e89173c6c78b8f131e06122c78a4e69a5164cd47904e499c2a011404c89ce9c4b2b441c983a882771c0c09d87049c2f19442524e158ca2370e0b984a49a93450401f4a65a1660fa2314c6291e423c6c3128f1e93c33f9c61342e5807641a20efc25313c2077c17282eb14c933060ac8cc08fbf02843ef4cd782b2165416743c7878a089c1e34cd5843207a2660ccf705ad32be92b83ac994b3de47c4840b1c2d322e6458ecc859b164416647f78aea39e23f4c7f9042d06562aa8537032905760d281910fee02943f4815c84ff193413f83d6992701041a04c85904e2fc428e90331883137c57084c6987f0fa470a438b9f260e2a609c023002607dc3d44bc589ca46ea408c81115e12ef61d190548bef137c10a92af0bee473a5cdc237062207a2566cacd1cd12d260b990149673010c030836901112bf62709120959b3c440f08f0903c635249bb8f0f03ae204c765447f83c611fa52ec03109a603a43ff447f83c211fa52cd055013528461d390bc93f703bc0d249d987323fba30ac2350c2925e69b68a048d7b197c26390bf0d79098e13192df1c0d25de7a5897719aa335a4bbc217054e29da466cdcb1cda10247394185830a462c12b4185830a0602419c33d067e12d4724480f91ba242448588b9115223ca0e6c1cd046d201e11b8801843e07a23f8c98b034906360c682b08fbf4354113865e8fa727ec46683cf14011ee68a388968bbb25e42f085dd1d891d4e327819b02b230fa166c2cd190914ee2ba853a8ea31b1c8878f5c88d34c142ba873485731f4c47841538352113c2dd82a703910526230860081f717fc2be85c10b86046a038c2a70cd216ec22785550196069c17d812509324c1c86e86f90dfa1bd43568745032e1ae40a49107012611a407d82b900e201cc0a9404188b60104253418f8b7618341ee91070e861d143a986bb031e1ee239ccf49003d0e361c6865e8e2b4ab4145858d099d0b8686a82e08dc328dc993461593e608d437089d88a5717143ef443f85360a8452e42f785ee032c21f45138922128a23fc1d701350f960ba84a080d310ec034431d968623ec1e78b3a8223066c088414596b22d241e788fc81673efc684401f810611fc00f82ad046202cc11a80e5206214ac11680c1198232fc06891950926076c8708aeb0b2a3014829905f0639020e23f8083028a0a42041c0b302ea11fc0a2823105e208b48ed8cc101060ecc1d780d10a2601343f9910f07ca32ba23fd0bd045a14ac00f82ad0462051499780f301a2078483c85fb0be611fc924861488ff11fc5cd461598ca27e2295c0b302ea12840598175003e0d7e2fd84a4828b02cc07681012389007e0a2835f003e0a464078cc0803f08c415880b303c208b40ed835f0a56051416c845522c205d48ed8167085a007c81d81030fe62ce4026882b08ae3e541b8401f998210b422a90e123b64584158853102260a4c11a80e518960eac38a852121360a4411c81030fe63dcc868802f07e610a4998856b259a25dc00f866125161124762861504e21b9437186f90f4a1e441848b130d5f200458a4615950e3eec3578ea48a5708c41af81450166076c15884951ace0ecc326864b009a201c2e44145846a152c059835f20f210b48f480f301a21ce40bf900504620ac40f0822d03b618540a28c6503fe4b2c5ca84bf0a5609fc32f849d06ee389462041459efa05144e34615832203cc0689079085a013415e90710fe6172425b8b95194a194c9068c6506ea077c74584490c291ce61af8231056202cc0f081db02ea10b425084a508920bc43268291057e1dc476283cd0c2b08d45078a0d1252271c4f48a110aea332a242c1ff03f614ac915438d8a5607fa1afc38d032202cc0228165016e08c41af87ec871b05c4059435f90960ac218ecfc71cfe38bc02a8d2a8373121456140b383720ee40dc822d03b608c40f08c93092a02cc2168cc51f5a08d42a585d301ae034c21680e5265e19c495985f306be1fc452c89f88167324c24a82f1085a0ac46098807198a035c06980d1046a03942a580b300a21f1c1248751194a28dc1b88739150502ce1588615046a152c178842d0566324c66280d701a603440728491071a1ce415f810f01660c741b38ff10ee20d0475d40b3846a152c7d680e50ee220cc0598f8f1e023e6428d8eec816702cc72948338fc6370c6e08da30ffe345239cc2f118263eb49038ca50d1646f40ff92590c2e145402b926f00ee15d43478d971d523f8c39c46158562324c2168cc501ae0bc4149849110660afc0878acd063a0d9c7f88614959b08d42a58fad01ca2b344e38f8515263e9c76348339586185610b8771178a2a4a0dcc1e10462076c11681b910660ab407682d50f8620cc06092b315050b567f68c8502b218545de82d4906706440768235018202dc05e82b1109620cc87b8fe920761e8c3b08afc9fd340ec8cb8d24837303b41168231016e02f40608cc502ee423c15690911fd206e4363926b0a9e1d84034837116793fa68478fe9183e4aac43c932ea12303b405e80c121223fa48cb8c84a12346348e04fe985e2) (ReplayFast.packedGroup 6 0x161e00785868db3003c36c4851801e2142095c00f0255131e00784c693a7003c94949cf801e2e9a4d2c00f17551c86007872092c3003c4e7495f801e47922c7c00f0b1d256e007935e92af003c9b84591801e16423dac00f0f69213e007884e8203003c080465f801e197a0d2c00f034924369548a0a90d3003c56447f1801e1fc2421d16519aa28ac8e0483d86ea46ea3ffcaef16060b7459447cd84ba2b3229dc41b0a751e6600792b90b1d1e1e0078b2700462b1a39bc19f25e91b7e007916101c6273a353c00f0f5a3104193465d928e0a544ae443f887e1cb2328c015049233622fbc00f0bed0d4e1a988688c8f455c7f88de6878f43b451b83c68c730e64624462b8c4a241229dc4191a41133664087f887ff0ffc68d81e31b990ffe7058dcd07fe38240f081d71bee204c6f143ffa6ee37321c6c84322ad0c061e78c28803f003c00f42ff8542279a17ecd991d1e082c763425b84b6099c6e442b599f2129214ec04d008a0eca120c6390c5d06862ee8acf1ce906762ed87cc81ef03dc8c08961053a20f207bcae71355014e00782270719003e70b819d01ee014c00781a1037e125486581e8833b014c343800e81ef0784029800f01ee44bc00780531716067412082b518de44cc0bd42b58482300c007805317162f544868c6b09a62f540d08f7f0ffd090600780531789081e19c84b92251081639b86b0834715d48d240f783ce03dc029800f18ee31bc70a8c2318e6336c6338625083a2d7207bcc0318e631ac0d080f717aa0814637803103450816029934b001d03de00781a1005e012402180f70ada300c5ea8c73113e31aa0d1c575113d03de007804300923d24895409787fe257c4d2405386020bf432884a7001e0db42528053099a06840df924903d1014e328800f094e19742be836d00a61944252800f034206fc0d1912b03d22ef407940538ca2129c18082fd2491003e17f82fd05e2081c04b8bd901ee014c0078d1f01d2191c63540f7840e2f6407b8097189a025c0f38bd481ef025c63580f7012e03940078053034213d4895856d0ee503de04b8d1f01ee0c0417e862a81ef0a4c0d081bf06020bf40f480871ea9025e103800f03420bfc18082fd17b2078c0f0847f2256039429d809717ee2f845ef8bdb09ae13d410286a7179a2f7470a825b04ee0ad45e88abf12ae03dc15382410dbe143a04bc00f040e078c0f0847f2256039429d8bd9063206840d6803500aa025c6558c891946487410281ef00ee1a9c605868f19363854615867a812f003c1038bd903c211fc89580e50342078c29d8813196a325410286a71836385404b461580aa00d426b84f51c01025e0d082ff060232d404b8c948a772f640d082ff06020bf429d8615196a32546558695223a06f489f80979876327c09e8277012d18563cc81a08a77068417f830105fa2f845ef8bdb0d2a447489f8bdd04ee0ad44e94207833a0c0417e8bc90a76078c0f0847f22560394103895b17be1a5430a911d015606f40bc461585fa0c044ad8bdf0c2a003c35385750f0d256e07281a1001e1e6626b924c8f0f068427a84d706020bf45fd8cad0f0e1a542e989e0840f003c0d087990d4e081c5fd8787006a0c0e02a895a840f135c0d082ff060649345e68be1226a081c5ed479989ae06843cc820b249a2f8229dc53b00a631bc1058c4e8a77014c29d8c6e988f135c5c1453b85fe0c0c29d85150a3207f4623453b801e00e45e484d70a752f2667f8c6b001e06840f1847f17ee44ac02a80e525a91e660d08bfb102632b23c3c1a10f3232822d2c5db179112be6ee82071b8d0bce02a82f30bb2411c3c34391898a0e42032c43300c90b9620f80f705c911b619887051fa21c243be85a5095e40f2032c46d00460192255c57501d212aa65eccbd1ec1229645088a50826106c7d04b8589ae2e12713c39720a938964118f768cff342433f8d3a9ad302dc0b2884b0fd918e631c8d6899930ab466488728c77015c31d4ca78f421c423efc1a30fbd30b617f8c2c9123068c44844799c2a11e213fc65904fd229e04388a68fb7148c83141b7846a06da3b1ce150ec512ee26984ba8a3b147465345c98fb6172223ac475183938762628fdc9bbf38748cc48ff8c1a23fa6eac6690cca2dba202d3151baa377c2028eb49bab100c20e8dd48cef073403641b7845a19dc8718523036e152c8708bd9252a004c00d92fd139e2a8a33bce27010e4d2c33b854b21c212548758e248cef124433b4e278026438268fcc4f00a6081462341958cca0652352c6a507592e3e3378d1e963b2c743368667171d2c7658e86651641386633a8d1e9c0f20e41d388229bd740e45d1852e8c8f135c3234d219cfe38646ef81e31a42075c0f08e271bd6204c703404f89c2013c7e4463b811e00c4074863b2481191e91780090c8d1dee3bd901c9cff4ddc6ef4095812a18ea101c39709c2080a64bcc970d853926074924c913f03a444f4e25a32202741d54c05833605ea421d0031086498a31dcfe30e1e015c1db863b06992f2e32a8ad123e521d66f3828a891719bc6194407880e415c7a6440789163cf42038f2689173ed42018f22803b428c25b801d1c2a47148318100803b05c4828801c84df09bc501401d83c206f49bb8c81214612e40f181d7013608dc7248dff02e605c40b284b71c2a01148928c05003a))))) (q (q (q (q (ReplayFast.packedGroup 6 0xdec7fb84b7219e01243919055212a20cc25ec4610eee1dc47638ec5097a3aac1db8ea4897b15d41e887270e1e3a9462b8d3c871f31444a0437b89224254024883318f212e425e838f0c720fa48c5837b10510e3e0ad80ed016e1fc45688cdf071d1fd656387f484db09b46ee483386ce42041b3883313d62e3c11e8eb2983b03a40574b8f86ce01d2419c367086620ca5a6c0e911f527ae1b3823d212a0cf419f80750eb212d400883630866363c6998eb101d215d45a1823511f526c62a5933115d6339242ed33714c6152a06ec03f074240548f583a5066e138400b8aeb234208dc0ed885d01ba1294551864d0b920ac24b3c3cf173118e602486388b7f02e404e80990acd14ce299837706ea1c8c0088583171d110622089670b7e26c2180cdcb06024ddc6fc430193d6346470184d71b960c046bb80e918490c0670184d7183a38144f58d190ebe1c0c7f18fcb1b96138c5a68047184615246128def060237ea612c1d7249a3782611c9eb1a32438c8df821318c6378260ecb4d0aea380a5a6ce0313d63bbc6f081d71b9527ae0f18dca8e9f0afc5f94713a39e15e42bd8abe85c725041db82e30e2518fe3a7863e9257168c6904923807200d468449079a5247e468b483f8732012404f806b0a0206d4062888d110e2d34116883e90eb286449582a713d51e9e0d581a7124913f6801836509fa21d23c0c29512451dfe092927c88ff4ddc23f464582da02f405b884b0fd9179617790f28a8b14dc48342418cca15143c982410bca1e9c32287808a8b19943bf87a50a891b1e1f992630d8d30361158a3697bf100c8d64a678b1a28ca02ec05b00ba2e9a4e2c9c5151e14dc5454a51818602ec5284a59a6ea21cc34c81e88c1729640f4437386e613943054a6580c6419a529c9c505ff0bfc4934a518ca200b251fc413147e2af2527c7f908561c044e34a4da1e6077a4e7d15b02d61ed249ec887139d063e0c7895f004624f45774a2d83d208bc34c493d843607ea452c2e704e12236076888c91430d1449e41578026055a0c7c21d2589000e001818e85ef000c17b461f8006187a17cc00305f1209e001919c8d77000c35d41978006065a344c0030d111d9600187648d73000c35c45f39d7e106c6ee459180861c8a09dc4f5027511ce1b682bc8827017455e43e388262284452853b1c4101962bc806514c60dac140d1fb0715019611a8203007e14842a684e322da2fc4413857905b20dc41bb809b00d615ec119848b214212042398065050204ac303847120520b0c0ba842b046a2fcc3cd8a77155a421c1f14281813610e444d85d107820a040d2448b845e122a099c4f31c6503ee673901e81bf161c8a085790cde08d407d80df216616448c581330ab30ab41eb41338bfe171c12a40fb845e19bc11a81db186603ec1f440df846a299406f85f3106a0ab411782352166462c2fe90a102662f7a06fc2350af2156400880df18c20f222acc66f1ace17cc8b682350af2339c0628045106a0ab401f822f21c608cc23f853101562b8425c8a2d0c36454c2ac4a2d8c5a271446d8a2d128a29c453380cb034e18f22f9c47f046a04ac2e085c3023617cc30081e9203e118488c45f38be64cba166c2cd0f85292e1b3909c8a931484630839f0a91292695784c7239d05ee248815b02f5291e02e8a3f80b61d8a103c367040d11b626e846c947700e48054281850e0a0404d4a39981a2a624e5d0f7164d26f60ac82ef02f924f68768236907b43ec94283f090374a2c69046558caa28e41e44499893229da40bc2cf03bd1f660ba90248d6316642fe460b907a0dca283c5072166291a283c507088608da283c613148d0fae01683eb0fb1110e11684428933126417382eb1559126651182e91395110e22192b3147d110e11a8a4f14a228fc60e85070a0a291c4de8a3b046a293c336893d03520a9c18786f9102e206c0728a530a6e0bac30584a50942193c224845b14961264355844306ce154c1a28a488c1712042478ee91499110e0d482a7061e1be43a286ad0dea0bd422785bb02a6049483f92730d72166c35880570c16110a60eca3f127a28ec52882a7046a293c33681a9061e1be43c99357183a154c5298235149e28ec4de85371b391a0e5548683176d28ee118822d1475307660e8041045a292260ec22d1495217600b823710ba46aa60dc221046d261e4c68987079e22da60acf390c763cc2608cc0907ad302e6b882091b8d159e11b85671f6d300e08b8d2097f70db463d400f801e35a25fbc00f1991029e00780a682bb003c0ae4083801e020a5f0c00f1fa92f7e0078c3e8d7b003c35e49fb801e27ea5eec00f19092f6e0078da485c3003c1704bd9801e3892451c00f11452f560078ee2859b003c1664bd1801e3d9216ac00f05a92e560078b94979b003c66640a5801e02924c5c00f13152f260078fec977b003c7e24895801e2252398c00f0e612eae0078f7a974f003c7de49db801e276a23ac00f08e91576007855c83e3003c0f847f5801e1fd2594c00f18392c9e0078d249607003c67a4aef801e49aa573c00f18692236007888c925f003c49746bf801e1afa567c00f202d0b1600782c48b53003c2d44ac9801e3052563c00f19652afe0078c24910b003c4424879801e21e2505c00f182121ce007887293c3003c7d74859801e21623f6c00f0fd9) (ReplayFast.packedGroup 6 0x116612f826b1b9111066908acd04ba2fca218c46f086a04aa217c7f71cf5022e4ad808a88471164993440b86220b7e6c28c411b31061e1888db0819331f450740c78192031c33d407b930a01ec4ba8679132a267c9599015200e2fe487a899d090211244cb89990b76183401086f3081624a203dc2df13360c140c3807b1171061e4cf892905d60b7c18289851336021c959822d133a24ec4ca859d030e25b40ac8423200a264c217842b220110be4ca899f05be266c29b89850cca1bd437b86d30f121d2c881935b03d612044cc84a108b632e2211c995133a0c144cf82df13361f9c05e80b70fda212c2a784410f920d0495d91008817267c176894683073ba40c187bc880b00741ff4185a33e061216fc23312ea0b7c4ce8929046a22e40d591fb214226544cc899f09020bac2ce81b085bf261416884610a161eb40f3853285a3118442e407b81ca15b44c292b3133a0b7c4cd898501ca390c02089970b76174c4ba893b21da03841a3807b03962e5c9a082d108562022168c1630df21d14168812103490b461a0843080f7174c3e489750356053c37c874501ca257449d822f130a390c876807b068e265c649908a84ff04fc18041278466049c059905514c60dec13f845b13d20b44215870085a31014059867514c609fc093823308b627a4285837b20aa102c3ef82d0881710ac9934405816619d4531827f0afa156c2a88127046608bc3ac860b08b627a40df837b20aa4e0411a84051fc2004c5eb871118ca08f499382d9133a22e449d89750bbe1a8c7e7933a880b02cc531827f024e08cc3ac845b06f6415411a84e5149e0b64407842b0ee23934694427f845e298c3ac860b06f609fc093833f057a0cf42318011096a07540bd876c85a301344b0427f9066298a11ec325264e04f45684127a56609fc0c484490652117433880750bfe16d42e3823d090226140938b3f167a10bc3a1873b0846045c541423d84fe117419f8015067a12e48268189047a0af42028b3c84ff062430040b385a2152c2bd84e101661534678851f1fc241540088043145902ce168854b0af6138405985f110b102ce168854b21022f3c0f080df04fe08d42bd857909c2464c7f08013002a010c594822f0ab243843e188dd138e2a4c05980e908150b4613f854b046a15ec2708233045e0b440f381e123263f8463c801321c218f42a6851d1c3a1dc437487c30f8a2372205cd991ae2102c6c7463d8a9613842bd85790b510b4682a85ad0a9608bc119827f046a15ec270853123263f8463c87f90022004c02188dd138e29cc51790e103d2032c05981ab01d218f453488590ca61a6414282d095932b8409544ff9b722b2213fc54b09c2091c27f8ae102563f8482a8015008609fc0f44b3588b6217227fc4e115c204ac119822f09fe138457082471fc200440ea8285240d27a64f48a0f1412281c4ee892884ff09fc56449b9804602743d442a399e626e41518954948f01dc20a8300882700f40b88a470825269e1e789a692a32cd46798951054626d2396c495208519760d581a712fd0c361869045171d10fe396843f0cb931264ad83ba821319c40844c4184be360a580c45d160130fe22e910a9877194c600855d051930d633c8175094930ae2078f8a9853248c69680311b1130966c480371b9d2cae2798836950b004c00d8455048527460d581b086cb0d8422f836490b7049403e47998f320fd2422ca83130a0a5c56a46c3806a136c8a786c28cd71c0c19746318cd619a44f941b18cce06c431847f3a66e3f8217cc49502f908ee11d82f88fd327449194723822612040c04413832202740b287f3005a211410d810080b7016c1b6804303c6079c99b87230c02216c0449075042d0226300885b0fd1016e044805b00860cfc0788cfc8113079c021934b0d0e3a34021808916720cfc2098395225e297c343805b0ff220341e28a848827016c1ff8687225e1fe47478e890c4a107455640898d0e44bc595405b80860cfc02d84951849016e20980430112016c5d38043067e309434e811e984b064443e9112982713cc2ba880a8f2b0ffc735825d1cad1cd639a8ec288db176c236465599521e52302c5f9206503763028655216603725a5c1e706e92b2618892068e732bcc77d46558c0a464c01f4605846a152c0608087046a364c39c42578046304c12b45498caa2b22134c5ad0b263482133c26904ce348203bc0771ff6353a03bcf4500ee3b4c0eb8e7480ef15246128f470c0a2d2c03b91411e4a2c9490083cf0e063f2c7f18c631852084c8718ef6969700d45a5407780aa01dc3028c251e8e1a5c38692011697450479246058a9201546d7803101d2023c7e94549837e01bc0f48f3300aa18145a585491b5e00c407480770d2e1c346238e271e491526023854896973ccc27a8f47201e29743b78daf0e162d2c9008f249697181431c8b4b13b130960df806f03d213d4807876f0e1648049bb8f24969739d40438affa6ee0dda259caff09662d2a0b3c1670349308e22e8298981700ec91b4649892619225e3ccb103012e3e3358667178d2b466058ddc958f040c87348618c4a146443049eb816e212c5674829955229f44a889dd15610436086929c86f7415402487590e460dea3bbc65f0586257a25ec9dd15290dee4199095228231e41bd84b709790b3616687f88e4f)) (q (ReplayFast.packedGroup 6 0xfc26a8d290bb60edc69784f306fa461428743b78f7607a21bec4f3076e12c436a434b8b3602cc1d0839709c200fc19c83671a5234e46978d311a7a34dc2ed84d509e6023c1db850f0ece1c3c7f1834b06fa10a4232846720b234ca2cdc0b3074a34222b1c1171255155e296856289673e7446244af80920312221c3251c96050c9934427895e0ffa185c4b306010b766058dce83e319cc6b380f881c72ee40f880e313522d649598bb705ba2eb459682a701c6199c48a81ab1132227441080278df21bfc35687450f2622e49118057004d0b7622d8041266e34120f8c61301f1038e07c8231018207c40ad849302fe0bc424984430426192488783f301c62d620f8cbb30f7a2cb4060849503e22c143f0904302260b6436689a903522ee429386f90dca2aa4150868304e507c64d481a908860b7484286ef0dea1b3418640e3891e037622d84a0804f199c17a935724e6054c2dd84d5230613cc2cd87671fa21c3c35b80270eaa155c3b2403f81c613fc0f080dd0bee109c0718175090200fc11785790af608cc11a82930a6207043168bf710e60bc43038c1f0c3617f40f8830a8c5b037401f846301c617dc0ed85790af608cc15882f1177a2b0a185cb17161a2d744fe9087061517de07190b303ce038c06e803f045e076c2bc857b046607845f883bb1f8e17dc15880df266a34ac541862d21c2008c1eb86af1b0d18b699a8d870dc6208c67d90f70c591b8e66b8ab70d5f1e347248e2e8bef14c4071823301ba00fc15685f7089218165a3807b16122a0c6658b448bef038c27fc57b094d064e46a88ab13ba234206ec0e301ba44cc85040dd884e038c1d0916d09c22b84123857b0af221645f8874f01ba08cc0f082930bee2d2c302845b10e617446dc84ff0326077c3e18e8f1f4e2a4a2fbc0e306ce298a213d0a101c50d7e71a8d351d6e227c75d427186a20f12071c0e303ce17dc00f40e38bee038a111c6cd266e359c97b91f5180a118c32683f507924bba071c0e30a960e8411184e1255e46841d29015180a46aa111c4e101ba0ce2071c0e30c26152a09dc4f5106d038e07182b10d9a152a071c03f0a960ab443b813120f6038c1af928b1eb23da40f381e103b61b046af8edd02761d7a071c2ad007e0b6443d907b089221dc09885cf0a960a4c298933115d60bc424a90f7259a2ba439b83db1036055c602811322c22af4082905301c630a482e81cb0eee088c23a82390cc205149458ec5103a4d1413886e70dca1b8c39f86f90f4a1e4421383090d5e20da40dc49505e243dc574817110362fa40a2435f83be1cb487b835f1c0d21ee43b803f11464cd443d48a382620bc47f290f690f700fc156928b03c23a3a43bc2ad007e118c83d47cb90ba11840aa474f89c241b21a4c06111450b3e7ec87cb059d0c1e0ca850681f32a4c59e80f925662dfa07cc34916fa08cc58c807b0542281c17380f91212069c18386f70f121be43c990a114c624c45c0434981f215b459e8909079e2dc40208b79140e4acc03d8b7f06822e0432d854b0b5a1dc4152911b05da3dac7a98311163107be3a7837481f324ec5bf823516fa110c03d8b3d010e281c1188b1903520a9c0a786f50da62e0432d82eb128e2dc43a581ef127a03e422d84a102c212047748b7a81f32dfc03d82a70352053c37c8745167a21dc43d8b790682154445c9107024a0d242d3807d20aa03e47d59060927b281c49d823116fe2c645c0823516fa196c03d81a90cd224f24a3cb7f00f62c640d4823516fa19a459e8087200a24f60558c7092774acc59e49318902112481f492989ce4292205c40b1b0d05ee089817a917306a4757814e88a311445ae405d80ba2af201fc1b7007d22265f08abc903b13d42798ee6901f078c76347e7810e020a0dbd0bd018208d49988087101e42f440e8235036e138410a83370462021c3f38cbe903b08d499890bd010e0e841d3880f86e2021c59a8c208fcf481c89e8c9888bf117c30047df846224fa3deca0d0f7a1b3451347bd8f7a184c4f947bd8f7a289449889dd143d1f16249907286a70d4c67047bd941a4cdc22d8a00822301440884459878a152c1cd90ed26790f162a583c50c9e359a220cbf308b21102131c2631be51eb62718ae68eff36f468a8dc11b6a383c6d147798af20e2a0bed02502b642ac2e4817c8e9f0dec1b845fb802e24f22e4ca6106bf05cc85085fb08aa01141af80c51ace193433c82b1209217221afc35f02e603c415a80828bf717ec6e1435f8e9e05c40b9816506be1de42318d492226152a3bcc23501be352423147778b020ac23a7c173008a117489e8961033e03b423c90b3202a22223a1cdb5182a3552308c4f309ea3b9216fc2df079a097c3084245848a351a39dc7d1103a08fa393cce3208e460a355c2451a191a8e7668f1d1a96297478f425385b243cc129467b96de2c5456f8c451321194605587228c070e8c39340a1889a1dfa029c0a100a5169626a85a48b87170c301426784322f6a131c26704c518f6133901a8c17004c4dc45f1990e30922efc0230ca102960cd80a48b6b067c4c5415d858a05722acc5ad1cd1154622786aa8a9f135c3bc40038906000a291cb950349029e05180a68a3b018461b41938a46147204bc8ef012e0f3c0c945338e9e1fe2218c57b0af2163c1fa8431165111be1eb82850eed) (ReplayFast.packedGroup 6 0x4460f1806594c600fc032809b239a07a2032c1d714c6019457884390a0249142af803f045e15ec11982790256455c4d284b90a86137c353819b180204420cdc19b0ff2085c99a838c83371404922855f18764cd46698e6a80cb15ec0324111a1ea1872032c03f046a298c2af90b306ce0d4404d823303ae08bc3db91570222194c3538ae109be01941df819f03360a342688285059e1574244895e859f085c01f8a6306ce026c8ab828d046642cc11a876920020e34167847909324c6c4e342cf807e2c5c167897720d60c02167c9771cd9066e0cd828598020bc20cdc3331dc227a2032c55f21662fc4088865315c2137c01f8a630d4e0d9c04d822f0f6e075c03283c103363ec414287d48337075c117823317e2085c0cd81df059e0a167d989ca833700fc1c64111807e298c1b3809b045e455c2af87b703ae08cc8598bf12172197c52c82850222137c0cd8065059e3ec41cb419b877e066c16b92070faa0e5e0ef8217071b3a3c6b18e6a822300fc5318367013608bc8ab855f0cbe0a143db90b30a9a14841df819b05ae0d440eb90b914b208cc11a80170b5242841a3803f21ea2eac088817702e6133410b81df0c922a9c4bb8a771172252a088c11102ea077c199c42b1cd509e6280803f0af215ec117838c84c30b4438940018002088e341869280bf0d9c02f4215a39e131c88540118a960e849988aeb09c20854957819d18ee09e46258fcd00220054111419d802e152c19b83a1074a2174168901506da0d9c8e7819d23ea301433b8aa2833b44f4138826104b646542709015214208548d0819c84e3312c12d426184b606dc625425b84b615ec6b380b284b7152c1d083a5202a2f1a0ced2070f95046e3ca825b0602098472a408b9cca09c4045803f1caa067456685db0236312c72c833307360e9c6c18c470e0a3f448108e2b05ca44b472d4333811606741388c4b1cb22b3401f8e550bb6398c20c86b316b509c6045819d02362b346e48271083e107472c83a11cc509c601f8441150d022e045933115d613240ce8acd007e39541998e59081a046c1d08e63072e138456682710806397c59a904e84e33974731803f1caa2b342ed808b04e2397c3eb846705a22ed2199c19d0666398c21e803f1caa2b342ed82d1042e00fc0ba8fb0887b2b3401f8e55081b37241688932866706745668419007e395426a808b15d60ccc6c18039065e1c147e890211c5612040db82d1202a412407b4333959a135401f8e550bb6046c1cf83a71cc610643ce87090efa0ccc2068e5f17be05c47d8440d82360e7c01f8e55159a176c0458271836e00fc827827108be245a199ce63159a135472a85db1b9211044998bdf08be20d46078e5e833b022c6c9411b8a96022e08d808b1cc5046e08d819d016639620cec11b09ae15b401f8e550666349c90087051fa214449bc85db1cc22f74566408b823615b401f8e5501663964206808b1a4e2b340ce92008117137c08d8235002e15b401f8e550652135c2bc857b12b61034693809b006a480440587030e0a13b42798fe31fa22b84445808b1cb64de40958e3f1cba39845ff889a881b15b421e81dd1cc238ac2068b84866710f4730856d007e39542f085110ede1c2c08d833309be164472c8c471b06037c84f8e5f07f61e72199cacd06664c7472c4333887a39842b6803f1caa1784199443d823615b401f8e5517f6396421e8e6317ba2b342ed83338a221dbc3858333188e37240b98d82887b396411a856d03ba38ac5c284f5164a106420087730aee2b3472f8d8308f228fc21e90a8823700fc72a858f1b06046c1cb8e5d0c76349c08e811b0742127a08dc58f1b0615ec2bc803f1caa396426b8c470e0a3f442b685110a1a176c2768acd12b6046a2c7c57b0af215b401f83a501be0e7c1d38e591cba398c339879d0e063f8c3578d27013600d48df880b1c7e13b45fe811b0b1e397a357c3a51cb215e42bd80df074e398c339856d170a0774715467388322afc566463b81d2023c2b6863b1cb619cc6e4804d0d5e1a4c3b580010a22050c2ed8e6114962b32357c0e90ada1a0e39583d88ce703a4018813d1b763072333c7c10dd9146e7508e4f0a3638e208ed12302390ff61fe8d788c9332f41ff4631a4c60fcc55c904c88fb012c0818bcc87932c2403d83c9167e03e44548a8287932c2403d81a9046a2d0c82283c903361bdc3c48583168a03e432484a50c962d1c23e86308c9301ec0d482351686411437b878909222d1c318cb410b3a40da1e4c3c9161203cc0f38631167e160c9308649261201da324c06f00f6112441d835d15a918c6079806f161201ec0d482351686411437c86ad0e362d149978449190641fa1e4cb0900f6035c1e490050eea02d4327806f03ba498c2538ad5089220ea316c2d920ca278a170c15903bd07de0fb82e08b2f28ec3af8d0e86bb0d740988597034917de336863113e9179e25a90088b37116c70c450f8fb240521acc10506b2413202fc36903d2017c2808de71e0a075202fc05f00d60dd2258ccbb0df21e4c2f342e5a6de3c144084155836e0552007c01d008e06cc007908884cb09941724465815603a419243b7925e137c524437d846a295a1a5c8151cf50476270912101660d2c01f89070b360e841cb8d311a2e34f469b808f023a34cc69c83a11a6e345c20e83971a62))) (q (q (ReplayFast.packedGroup 6 0x10c1214089846a152c2f4832080eb02f44f540298462334a008c0b300523a3401f80651cd600440db8231265e334a014c1051d0a06041998029032201d2014ce890302022419984d317160ffc27281051d0a02cc743805b1a5615d40148e8103a63e5c4ec86511b0d074e02d8d2b00660ccc0598e8703a638ba044c333030202cc7438089040e060415e81918aea04140c080b300b634ac1d183951b0e3dd47418a5d18b238bc7cb8e80820b06040598e8703220ffc15e8339020a2e2c25c91f1040f3a3c6158e88832302cc743818103223a3c20b805b1a5604fc4c441918312427400a8ba50e3e13948dd87228303064419984d301663a1c02d8d2b1eea15d40c08e6b028625f49bc4181866606446c3805b1a5629740c04191866615d402d80b306ea01247438191040e3a2417282f31f520d64071841107f20ffc1a88e8486b302cc24f43518b160d62179c0b31d0e3a2419985751d1e103c24f80e285cb02cc743833509ca0d447474207a28605cc044ce8f066602cc743805b1a560ffc04482f30303076c71740b380b634ac0598d8706f60e941cc8e8d040e0d9c0c08332840f02cc6c3837b07463a2410383ff178a3a3c20e83a51f163a32103c0b31b0e0dec1d18e89074a3a341cc804900b634ac1998181040e0d9c5258e851d1e100c7c541818aea3a0c740880d071d02ce05580b305ca3a3403283a109c200440c081b706710b9605982e507fe0d8474183950ca23a221b0c33300b634ac52e8e2f0aea02ac7ba8c591d020d9c9b783b507a90b96199805b1a562974717857501563dd40598361072a3a0c62c8e8106ce2b1c17243618666016c6958a5d1c5e14c40558f7501663a241d783611d0214041b383e701e60d8a1b0c0ab0666016c695857509a63dd41b04363971618ac74740b39066016c05980ab1a563dd41998e8100623a342698c8e86c300c49374351881e03e21a4c4e906710cce74582d7a6ee075c16b8f6703c6356c7ab81e1066632046db43339db2015478e80e91c9245c425484dd0d1e1a5c7b48fcb0e1a06f40e3882507fe09dc2048f0b0d8e3d7a16bc1e31eae078478e81d71ab6136c0578ed900aa392403c8db7027a1012057c3331d1602bc6db832300b6356c1bd807b1ec6050c16b4333815e03046db40af9d160c8c02d81e11e3a356c01880e506660ffc1a48efd03ae3b641169163146e1a4c7ad869b011e02ba1a4c32300b60ccc1ff81e11e3a356c07281d71db2458c349869b0d690cce8d3832386460d246ad4323866642f47b38e8b1eae136c07281d706450d260f18e8a86673a2c19981e31ab50cce74583331eae3b6403780e5249a13747b481bd1fad0cce0eb8e8a8647493476c42d783c23c720c7c2bf031d0b3e03291b8859b019453f4281846a019433a8281059a44642be81e31af642cc8c4932713f10b3685982810466333a140d0b3050208cc032850b064610aa140d0b301f209e414082330cea019411a822f08fe142c2be8323094e116c4f491fb214220f4466806502e63b42142c8b122f60c2a140d0b3024d09c6222827084f319d403287b084e301dc9938cec848f189c55641e5882617240f441d3827e3ab20cdc3ad00f505a63618c6282bf01942a5410d80ca482a06fc01100cb08d400b806501be42cc2bc857b021a137c059836f1592194c35e410d81be42cc059823303a62cd416880f913d2037c8598235002e04340cd81dd1592021404081e30ada00fc5f8916d0a9a091c2e885210c62057c203879b02d205cc98d86a083a7037c859823305a210aa0cdc0df216601940598370821b037c1688df1021904ae22a86de821b037c03284e106e2020411784e3097215ec2bc90b3046a00fc59a810d0256462c83390a102e605dc16688c9152504ae06f84e1166a12e4859803f01f204ac8fd816987de101c0ba879a8257037c03284e106de42cc0b4803f01f20b441198b3506e227a404281dd09c612e425b85790ada1a84374812b07de4c6c3cd906312c105a6032857921660a02086d0b323f6043206fc0df09fd058e47f890481bf15ec6b380de825719d482e81630ed2079421a87f108621f6c572410d80ca157c1c58be481bf19d403290f50ef204ac8508bdd17e219d487a80b300ca00fc1198be5167a037c0b4905302ea278408687191761043633a90f5007e08cc032848b08c61db456e40df807e08cc11a80b300ca2cf40958bdd17e219d487a81dd021a037c8c5846307ea1db4817410d807e08d40598b3d17ba2fc433a90f503ae066c08683f50fe22004942419b9a3a2d34537412b846a42845ee8bf10cea43d4059803f01361a7402e83f5167a078c58b411d89e613d476f40db8982074c2d9406594c6019427083672242036a032c06514c600fc08e809b00c20dac2bd83611ace45b208ec06514c60446280806b1e85036e032803f26de09c404d406580ca0774531806506d6157c01f81110af604ac08e80db0336298c030836b06c613041dd419b906a118a08ec06f0239036e088803f0af6498c0cd90a114c6157c032812b0a3e0dac11a80db077e44642388b5681b7120453184330abe01940958233046a0184058801701b600f4329803f04f231242ff42798c0e00fc2988abf07ae24fc220879b0c5a29dc46f8aad035642620cdca6300ca08d41b5869c82570dac32f84390691) (ReplayFast.packedGroup 6 0x13d40a68d570ee6003c688414d958e04ee199813b1aba06046ab8f3f1a5601fc0a64181a6ee34aa09dcd2b027600fc6a58c8126ee06046ab413b81be355c79f83330392037c6ab8d2b027605320e4c3331a5600fc6a584e30ba6176c86f8d5e829b075c6a0412b8b3a16ec2258ac0804f08e4859814d025615b401381c8847342cc03d420789a63a320f6c93903da25aa0e9c1772141072685989f8829b42cc5a3412f834e25ca095c23321662c2204dc0650a15009e0a78065013608bc33780270352149c37a86d30dfa21b49c08b3d15aa28f459d829b02461d2c8ae92e303d6053457a81a90a4e1be437282eb150622a408b85a3167e229422e85c50bfa08e4289812f10aa186204dc027060a334c0d485270df21e4c5a28ad50b7a223c59e40278352053c01385270dea1b4c0329381045e2cec9718a3c804f053c18281a90136334c032823510be218c57a8b45004e056459f813115064e0411781a5167a16b4967812b0ac506c623f81e8819f076c7a9409b829e149c37a86d3045e0ab42e38281064e062404d81bf029e019451e80cf2705053e3de8b6d131a053c09b80e315160bb40d88b111152331c5b041b181c626345458117026e06c4287830083632db409b814f0ce2062c57b860f0f7a2a2c176898d052e2b6c118822b0f5e2404520845d034e2d8409282f702a243d45b3414f96d626340a782a51515053e5b58137131a49ec5b6807708c606c48128b11029e0ba454541b1931a49ec09b807708c62db45b580e305b2053c5888a8b0b5a143c2b1414f81c616744c68137197606a40e484b10dea1bdc3208adb0da61e24379813124c6120c0df8b4316ce056c54681a5169e033c10f8a40826f04dc0a782d901c60c44588898d151622a45b08c23168504de5008b6d029e0c444c6927b16d6038c54585a1052621ac4378b1103521f7409b8ccb0b7216dc269853514d9053e54580e3131a06c40e98b1116da158c2e481a901c6168c174814e83a7038c545898d022e2db415782311202069c0718b6b053e0aa456d41b1931a06c458882af0b5906c60718a8b022e074c1ff85c90361074e1748b6c836306a42cc814f81c643045b38b6d090606c2013c1a9004e053a0d1c05b03d106866d98f4f1aa63e44797410580b6074c83c842d020a078411881a3036633149bb82f103ae034406b8207002a06ec12d893f034209149038c390b6220d2122c667087d068616181a10489096e02d842d24c60a3c19085cd18420dc46694245927e095452f84c50ce23042103c0d701a24ddc0d98fc910ca12dc65b86ed087d074e11881b3008e03b410380ed008e459408281e1046206cc11689eb0a8224fc41a9206820b07849bb81a303a60412121c05b0485041602d81d7020a3cac121cdad1a9a3b3c52e8f2883a708c40d9804701da074c103cfc9198a12e44f5921e83a7068c02d80e502e2075c10381d31e563d3c76b89371aa5081e8b281771161074e0b88301046a45940e941fd8aea14dc33d41d381c615d47838f510d223ca20c8c1911e55068e11a854b2062016c24a8c98830308c40c041a1a1be0c84974418183ae0784194805b085a060419080f119a5060652d92b3127d05e622d8376820b016c6df81910b2e1c147e881051aa2068c69f41059b7e0644072924d1daa366c2ba8c748113078402d81d7011206dc0bc818109ae04140c8820b0aea343c5628d9a8323016c0728d53249a3b5a0c0c05b01ca06046b68eeb249a1b740de83b88303016c07284db0416367c9268d12820b078402d81d7011206dc0bc8181020a342c1058d42820b078402d81d7011206dc0bc8181032206f40829089034209146b741a189ae0ca402d820b0d561dfa0c8c05b0771060607280350302185418185d304ea1f7a0c0c4d7065203943af8fff245e1c1409e80091fa206440de81810bb614442ba87171b4106466f4820b1ae5060602d8eed04161dfa0bcc32901ca0c8c0c084d70322204c7ff8179027a176c1ff81bd1db9064602d8d5d1a8234440bfc03900fd05e626b88130ebe3b6c70d87048113016c0eb81e1065210b411a81790646135c0bf8cd301120c8492f85751de1022602d8cd30366022452d417f80b6352c6d58e491d9905e60c8805b20f210b40bc817f08fa205a0c8c22d00b641e4216817902fe11f4291418180b636ac0eb86a2820b012c02d842d227a0a22078c05b01e6034c802842d25fe0dc41bb8f43096a12fc2808e1081df075c62e40878ce2327202dc1e700b501fe2ba8b2480b7016c366805b0ba6021c86590bd046a1d2403f8231199d01fe7a78f2b01e207746d98ed7007204ea02dc05b010e08c466981e300fd016e077805b01e212541d940ef81e2125411a805b075614842a384e30992021c4d8823119a6021c059d28b1cf901fe11a87490a9639ea02dc06f046201fc078805a80ff021c5c58cd303c603c4116807f1626279c0d081e315fa02cc239407f845a044c0f18087046a4b5c03f8077028e2bf4239892701671c040ba80b280ff11240f1808718964a941f2870080b7021c669807f03c608d402d8a010ffa279c50185f710fa0d0c2728087124e27ec09085dd2125016e0f1825b045a016c0438cd3046a03bc99382c502420d0c25b84e503fa14cc4e28a8f1516251453882170cca441484940b38dc20eba03fc07f05b2)) (q (ReplayFast.packedGroup 6 0x5c60442f3801e235a172c01715450b5e00b85ca85ab003c91342c5802e214200cc01700310b0e00b853e857b005c443429f801e462a14ec00f26810a4600788f6851f003c477427b801e4462138c00f21e1097600b884e849b005c42540c5801e031211bc00f046d091600788bc8487003c4614239801e237a11ac00f11d108c600788d8845b003c46d4225801e238210ac00f115d00b600b802c83fb003c46741b7801e22aa0dac00f119506ce00788d48347003c45941a1802e133a0c8c00f117505b600788c6821f003c47e4105801e23c2079c00f120903c600788b681db003c47d40e5801e246206bc00f11e90356007890e81a7003c47240d1801e242a067c00f11a503060078902817f003c45640bd801e237205cc00f117d02de00788c4816b003c48e40b3801e23aa057c00f1169022600788f28107003c48d4075801e23e202dc00f122100a600788e2803f003c4604017802e003e007801f046a00a409b401f803e00a6959800f007e16b43f3401f803e003c01f805b266e0704041401f846a2d1c3a4802900ea02245a2807b0352003c149805b13f20bac00f859900a6121c24086410942112456040898ce243d203ac0290cda0bd4007829300ea2d1c044807b16822cec0d488670c1a154c37a86f7263e1ae43c489f905d6151442684810baa1acc5a24089846a1d2203ac23501121d2403a40898112003c05a8561068e00a4149887113222dbc45c8b6506b6223203ac0751682120c07c4089801e02d42b0856501ae19c42c186b302da152203ac05b001e08c40148293003e166499a805390924402014c2311611005679a85751e6d003e00a80290d0e00540078105204a075c014805300ea42f44fc808904863caa03ac05b0521014e00a805b001e041481281d7085a00a4669832114b5003e00a810500b60394029807505ae003c78984d703ae322c9174075802a00a408290252669014e0148015020a409466991650212296a014c05b00a603cc06880d3200a00a40db92b3002a0414812905b06ee03c422d8f43097e1bb406a89e90f921b2a029c01503ae005401480ed045a011c0db92b3020a06cc11a903522ca258426880c1016e0b543ef826314720642014d377002b068c0da822d002a00a48ab805300ea20fc02480af06ce191425040af81da01ac9b788110aca220481340758346005402d822d01da00a48ab823100ea4dbc44b881119a61594846813115de2ebc3f680bf217a27e40b58dd680eb068c014806b159608e40db801501da08b48ab81b500ea229c05f85ad049a13ac1a940758462068c56581b5002a00a4035822d22ae03b411c908d08b606dc4f4842b00ea375a014c01500b600a406081ee805302bc0148231266a014c66984a50c9e0d1400a80ed0892068c0df846325160ad41ae837d019e07f413d40af80a600a422480150462016c3018371092a02f2029c015045a068c33886b300a6194c2e3816d1415014e00a86b30ce208b40d185ff00a621540b6895680a706d4322402989420054253864d265e08c40d181b500b60dd4508823501ca05cc01490951742334c3a48f2f1aa63cac02b8a4722e500a602d8375017e02e42f68028802b08c402d822d03464014079842d00c6014c00a84a70c9a043c222837500532d8c6698076802b014c01481a300b603cc0319005046206d411c801506e20cdc3e381a1015e16b483b82f1092a359c2ef87e10c9608945639204815f068402d81a3036a00a400a900501e6018c11c8371066e1f1c22d81b700a608c411a80e5015e02cc2ba83d90e5e1dbc41485108167016c0da87c71cf616b43ef82170bbe176c17881df1ed502be05985df05e2077c05740b3844a1c4434a80b31cf506867e08028816708d43fb87bc802b014c0d1805b01e6018c11680150c9a194c23185cf0d3100560298231046a0054325864f093a068410a8cd301650686029846300b6068c00a849d00520ebc325900501e6018c11c80d120f208b40da81a107d60a7460241a18eda0e4c25f8956802b068c02d900501e6018c11c80530052034483c842d045a08d42528463091e111c3b6879912ae282c00a84b526623f3467440538d9a00a60d1805b01e6018c118822d217a00a433892b3265e30cc2f7805311220f244fc82d918c900a602d81a301e6018c8028231045a00a40d0810f06ea334a0d0c029094e193402d90bd034603cc0319005045a0684087d1570c8e13f40b0810e8343016c03b842d06ea11141388ced1f8608948ea87008053068c02d900501e6018c11c90bd046a03941228463085200a43a481a0848b091402d81a3200a03cc031823906e2062422d90bd04ba4c9c3d087710e85097611889e884b72b1c7d84245846210aa11ccde726de0d5c7a141fd846a07f40a740bd846a1d2430240b78c8a02f405b8ff91105072622d89e8831306240c0c4610b59053647683cf15ad013e29b813a801f34ac0f081811aae0ccc027800f1a56075c6a08ab3164a06f479f413b804e053a07ec27700b23ae2027cd2b066615d46ae804f001e351419985751aba00fc6a58d2b03ae350413b84f502760ffc12e84e31aae135c79f883715660cbc2e987030db603f484f8d588277003c69583330aea357401f81d7037a2aca007cd2b0276012c00783330aea42ec6ae400f9a5604ec19981d71a82) (ReplayFast.packedGroup 6 0xb3e013827900ca0ddc1b882cf0cea116c2cd84070036156c6bd83451ace0c0a1a2c3250dda27a2167c02700ca2e8413c808f0ada174c1678bef0a2245843b780c90e160cbc696433b9a1231fc6bf429b80ca15b414d42f38c2e4c9c1e683250fa2176c825429b908231fc192429788b6408a047d0b3011d07260f08ec2811f009c14d808f0392079c1818065052d07260e4829b08ae009a0e4c33b011f009c047823314c64acc0e4408f853607846ca829b03c20bcc0f381db04f214f469c8ea71c72023c02a80e900623f4a19dc37b14c50bce032847f0e210a6e1408027024e01941bb837108fe14742cd42978b3607ba0ffc11300ee291c09f8042826f2d4c2b682eb063a14dc15381a926061be43c99337028a112409b92a6829f08ac522400f829e0ae414d800e814300e46c24043808639b40f18088808702240f1808901420a5c0ff82f309ca010c3f942f38bba01da0ffc08901420bcc7388e791c261d9c7e583d9085e04ec1b48e6f067614647208515015207fc3d08213058238b219dce7907b2425c1f381dd264e38b45558a3685e70f6428b842f1cf2134c179837917d639bc279833b0a121c743b3837f0e1e00243aa42f386d204ea14bce790aea0db409d40a181120f6473d40899a5202249bb8d4c8113028424a808902be354a125c4e300ca0bcc11b40a1814202246a98065002e035c0af83ff202a0b7417882971ad608dc0dd838b19aa30b4648417f9e0a005a050c0890b0e354a044c3290112075c69440899a7e35446a681e901120074576807e811334fc6a88d0f02fe3532010c08900f6069c1a2824b163e2c843318b1b01f24b0411840038cc616ec050800300424d6c3a0856f0bc50d169598b0884972c240209283068908c6118843914fa0f3c21c8a7d14ea29c45398041151a29e453d824b042e19a42dd8943150229dc4bd860d0906000c2c980210de1092e9598a7083771ecc2b480e1039643bc7828453053a155c0548cb7005a2f4c12581bb19a9092e0d0824b06b110e68598a7286af0d5c11f44118716104205acba9016910d616a90f2886315b42fb442d854e22e2209c0650f590fae03283ea82ab01940aa412f835604ba0bec49102f9022e0458e66880f01942be4405901e35ba058c06101610f86032892e87b32bf442e43bb806a19aa132c4d904c90d8e0328e188007198c00142d785ae1c521abcad1083e0f320cec065033a408a14bc01709c632048188c05052d035e06b9015092a057a06bc0d700ca0d5c3388d6707c10d5e2d680d781ae21742988357150e2c34224836301e6030466580f086c72d740d584490b4e2d6a06bc0170a62035c1168a8f150629c40d58a8d1512120c99a8ee881af035c1abc01710ba019401f86cd0ce2117467790f514be042439889c081af035c9458017007e2c545848a8d161e120c24a8cd31e99035e9458065029e037c01f853119a63cb406b9161071e156442e8065007e40c40ba8aeb05e2101c2da838b21ed035e690853b022e26441748052802f019400b831d0c26019400b80d704e2103c42e844900ca14c419382b91996169c0d580f081af019400b86cd0639005e959806515d60eec1b1854b01be2174224803f02aa101400b80650a620d5c1ec80e50c26332c06b440586c601942a5885d089210141ab80e308b6184c1e78b931646446c5cc440580ca2bac1dd815506c6152c06f885d007e005e22d8613092a359c178864d0c9605641ea89590bbe47b400b904d02ae20aa1eac8b1209e101a1b1c0650a962174230845b042e184c4148363076f085c11a8225046208e410a859302a50d8e1e7894914ea2a844ee8a9e85e7038414b42dd80ca2baa15dc065076d0a5e0328547255e3152059c2f3080a0a8414b80b2829b16242d841378c821e0a068c0d501a202242a890c681933e6c16e402f86c607041b1837b089204dc0e983f503b60a7c18181e7062207840bb85c905b202ac01f829308b611840f784a5068e3404330860b018a00bc20b83db07e6413426083d503d603e466e82bb17762efc20980c90aea053425d42bb9472085c41482bb22022a044a18c1914f10aee37c86f70e8a1b3c15d820f1399105e3b080f886c704dc0f3837703a60fd40ed81770806182c32784a2826f074c1fa813701c20c7209bc1d302ee129432784a10d660c4416c80ab05262b3c1b181eb1f0e228409b874906ea083c36886fb22022c22209c53b01f105362cf8ec0801f003c0a642b9801e0ae206fc00f01bd058e00781628823003c2b3419d801e0672207c00f2689103600789868813003c2594405801e125a201c00f095d02c600780b080bb003c02e4193801e064a1ffc00f0f950fe60078888812f003c04b43f5801e18ca1f5c00f08b10fa600785fa87cf003c31c43d9801e26821eac00f0e71005e00b8a508793003c51f43bf801e273a1dcc00f20cd0e9e0078a64874b003c60d43a1801e1e1a18ec00f06390e5e0079048871f003c55e401d801e00721c6c00f17350e2e007880686fb003c59c41cd801e07321bac00f0fa506160078184828b003c0a2436f801e314a1b1c00f23550d8600b852a86bb003c579435b801e22521aac01706a90d6600b8dfc86af003c48b4353801e284a1a8c00f0d390d1600789808687005c7cf4327801e3c62191c00f1dfd0c0e00783e885ef)))) (q (q (q (ReplayFast.packedGroup 6 0xa7c142406d898a0fb41c9401580da1a1c067806d06f60e6403a82371e0a0cec02482d90156005414986cd1ace192c327813103d604ec15c804f07fe4034433413183b608dc3d489df05e10056067817106f61b34067806d06f60e6403a82371e0a0cec024909d074645041df846303d23354816936f012e0052067c06d0d0e04c41bd806d019e01d48dd84b7029f359c17c823703b61d4a098c5c9019f01b4024909d019e04c412d840282631fe420140cf86f60e6403a8f05046d01d61bd83a3202901b69bb836706f60db41cc83a3228240540368feb08c2116c1d0807501760d14325907d0636033c24182b50b263e942ba8fa2824f0f3c50c40cf8742033c1e78a1680db40541b8860323d608dc09881db06e20124093860303de0cd40a8864f0b9201b4305864b0c9a053c0ff8343056107fe02483e7046e086c06c852f0342093c1c0406d907201b20a8c1ef01760d141b8414f83de0dc41bf8503068904e61268ace80db2f9c03682bd05f104c6098837122860ad2098c23721da049c098804502e605c40f780bb027233546eb4139a3d6025c1ae8fc1110504c61b8823721da049c1f3860303d233541ae8015013747ac04b40158602022473e8e6f1cee1074071809b002a14dc7a782e31df1049e8a083708247038c088c537013503ce0b685370485039e9329010809f013c05240cb935a14dc07140a59322029414980e711ce032a073cafb014a0a4c079813b019619e481282d9140a08ac52286eb21ea2da2065c0a5162a0a8454740a5819602940738adf055a0442073c0e7019602942248275168e0a6415840e7814a032c157811081970294224900701ce029422480cb011204fc1808175221604462288b6e81cf03cc0d380a50892032c044813f0272039c1808a610e5a2d1a073c301162a2bec16d83e514c203cc09d88090dea0bd46d590c101ce2da40a8868881970294224811105b6032c0f1830107f239aa088c11106020e3c0ac87b48223029422480cb83fe2d72052c0f3027602940658111162a2a3c0918b69024e2bec0a88131204a0b643758a04826303cc0d382a9055e2b7c11d8b6e824f02940888b15151e03cc09d855505f6069c09382a9055e2b7c5b78dd50b7a1fec36b86bb2026181c0f585e4824f04444738b148247044458a867921e904460528305016b084c11b40a581e6069c09d8a45029e2c5433688090df2023c876856901c20d1c54780b516de10b43fd8b6515be160409890ef014a069205ac13b0cda02d456f8123040a045c5ae40b582761a045b2843916b901d605a80750136020c09489a702d9026e04d80e280eb049c74a8074810727740418111079e2e7a02dcb910042016c170807b00822e1c4ee80f88873045c150844d10b510460e082990b59103e0f18c64881b34e42ba8d3a801f4a9403b40018002003a203c001082106ee00081ba8573000415c44038002103a1ffc00108190fd600083fe81c7000407143d98002196a04bc001012d0f1600083c4874b00041fa43a180021ef2186c00106190e5e000865c871b00044a8438b800220a21bfc0010b7d0dd600083a486d300041d0431d80020c721b1c00116390d76000839686b300041c6435380020e2a0e6c00103990cee0008374828b00040a2432780020d7218dc00106a502d600080b485c300045bb42d3800213e2167c0011fe90b360008da8853b00043a4429b80022592144c00105390a0600092e484e300041384279800215aa11bc001046d090e0008242846700044b8422f8002268a113c0011369034e00080d2844700045584207800226ba0efc0011575074e00089b2836300044bf415d80022e32096c001153104a600089b6824f000459b411180022f0a04dc96701c9023e000832680cb09341444027878e4642011ca470085006e2ec89aa802700bc567843b112d00061198a6300360a0400d802704f206c4000811106e1000600090b306f5000600d847f00020a04009400188fe009c037802306e2006c032822f011e15b404d803101d204a47378ea309a6049c0968e47146e0ebc74f84ab18be05d46e8813d000104b63bd875c825308bc23f8027003601bc0118371013603a42b68057044645c204dc08f00ca15b43f18d851b2e362c18d918309e6015c39387671ae21c3c4a0834f1b1a10a451b8d810cae15fc8278d8f0b0a2b1c6c14023803606c413c8110803704a404d802302ba006a094c02303be11fc0f3801303b6023c032856d040e0ac413a81288137008c0ef847f03ce004c0ed82b104ea074c096401b8036026a096c08f00ca15b409641df804e11841668675080e156c16c82b105c2077c52682d321b62f520aec02708b60ac413a847f2296079c0ed808f00ca19d46b385ad0c2e0a6c4f4409b856209d423f81e70026076c04d8065011e15b40c68ac3033205740e985ad076e185c074833a82bb11fc0f3801303b60b34032808f0ada0b4c0ef812d840e04a663f8e2e8037006c011c461004d006e158809b031a04b409481db1586079c01385ad06c60dc487390b300f603e43b88c028027009c95986751ace009c1678675080e0d64032822f094e116c0098d7b064a27a2009c4490312004c00d802321ce2a1416c8369064a089c0c7815d0d160484118821709f601ea1b4c7e91a790d6633a90b306f6129a1a2cd670805) (ReplayFast.packedGroup 6 0x27601480d2811b008c0444071980e24a40f4402980e200a410b8081014501c611680292566085a014c09d00e2023411282350ba6029c2248239042a164c0018029091e40541db40a7a66e027603880bc811b01c405e8071266e116c1164071813a174c0468a9d00e22a541189007202a112403d80f90ee2000c2488a96814701c4118409d879e02749a18a9108b64cda04ec041150602360388613046101c6038808ba5661b3454140718cda0bd41e782170116023499b80710892116c2ba8571013a16ec05189dd02a6091c3f740a392aa25249478a8d104e18344a7409d842e2ad44a68aa719e6164c535408d80f62a4407c8041097901c610b866d266e112422d807112aa2524947894b129a2a342dd8e0d129d01c610b866d19e64c1c37b8789011a43fc4ee842d155a20bc4168a9f068e01c48768a30811b2ad45508aa7151a164c9ad8aae8117085c33682f5128a2a0c2018963014a4c1c99b8a8d0dea1bdc54487890c1a022c2b985750d7217549ad8a868117112410b928b14d50206803846101ae0abc03a9007010217bc2e09015204a05d40f884610d0e331c0f1808b091e0fbc3cd8d1d098604ec0eb8de5102603ea045c2af200e02042f79015204a05d40f8846100f602942b18a8281034054157902500ea401c0ba81f108c21a1c33c84130bfe139c9ae88551456075c16b858b092a0a7442287aa80eb405424a900713760abc115808100ea06243ac833f067a0aac2f34081855e143a03ac9bb053a26ec03a83510cf20abc0ee901502be07c4663818b09220fc43d58b17231e301c422407582be19e41579015204a05dc4dd8cc70ba607a4578818b04ce27e4036cc290fa21c44595823e80b3088413c403b943a10b449640398aea038a011c02303c6001c42e842f01c5008e03780070046010c03b83fb03c6449c739400783c6001a00cc875079e0c8a003c08103ce01d41b5836d00720e840ee808d000e3a647508e791c7213dc02c803b013a2f4c0a3839d1d7a0064071403b9d322e846ca83ad0e222e0c0458a36800f001c03a802799f2359a003c08d00720774042807506d60db405180a700da001c1ce80270076034429d854f170a04ca01dce9b1d223a7474b88611c89001e5d080071d22033c71885ab1d25001e0038b550e0a00ec7e88b2501d5001e6ee8dc51ba2374c003807e80db0db41b58075010a00e40ee808d09d6020405180a700da123c95e406d813e0e741618383071201b40d0850321e9029e1d085f10e760f1c59940a38742038c05180a702e644946b240a7875a0ecc2078493004d028e0b881750765023601c81dd06d60db407182bb07ea023405384f501463a447528773083e362c0b88dd0814f3a64762841f0832376c0ba8ebc81470db41b580750072077407182bb07ea023402c8fc723061d9c7e591e7042602863098236811b38c471c920302e2047201cc08d00ea0dac1b68575007202845d092bd075a03547518ea902e607746ee8e3b0b5e2d52050c03906d60f1400b4039811a079c03a836b00de077401c8043085e38b46188e6f02a20e7c0988059014208dc197808b8426340a01cc1dd011a15d4040808500ea0dac1b6806f014e02a47518e3b0072365c16180a3022a08ac04540a38ece44b481085d30b5a1012045c70f1f96466407e83b50116041c1f4403986d602342ba80a91d46077471d805906da01d40538319014600e46238703022a06bc1158a371ca102a603a836b026208dc8768016814f03547488e31026204543b382bb20423a72051c1dd011a15d403a836b06da002c07a8bd3014602a40538237042608a4327818f01aa0e6c252418f988e1c0c3828fcb1fa2479c7198e3b225a176c15d8e3c814f15d409880d51c76029c751413187364052053c4f3188e1c0c3878fcb069e2fd42148275014d02361b5836d1d323a840988d9502a22e0c381870f1f96077471c868523322fd42148f8d04ea023407a80a717a502361b5836d1d3205440988d9503ce39e475081dd011a38e20a8cf4105761b02046c059035a2e0c4238703011a04546068e4e8263079c73c836b06da3a6404080750262077404e8bd3028e0e7c1ce8ba11d863af429b801906561c243ad848c828f38e47508f8d1d4e377c449851b04ee084c1e38e650772041c5ce409d813e02747c1413180ea02ec0f38e7900ea0dac0988ec3073e0b441f586131f1a21d2098c1e71cf20dac750836d1d32020403a84db03ba38e424a8ebd00320cac38190150229006620d84011bb60064758411d9c6633ac6bf41158e1e3f2c02c84f72332071c1da827508c2025a07dc4c30aea3292075ce331c76404471c40d59a0e3a6a068c61110623762067c11d0a1901d60f3815f01f2033c230807506d60db42158679202a40940ba905b0b5a2b8c1ab83c7031e110409690830179033e037804308c201d41b5818102be1dc46da84051e623d4401c8c1280eb079c03a80c7a04a05dc80a407580ea05cc03d802103520db40af81e701f2116c23080ab089201bc1b180cf00860c0466180d1063236fc5aa803b022a21fc07580c70e05033e03a849108c2120403d802103520a9c0ae8b91171218342a2831e80eb0084230807b089201bc03a811306c610ac0a3407580f600841b6846108b6079c07c84a50c9e01d4153815d01aa0f3c07d8b7480eb)) (q (ReplayFast.packedGroup 6 0x1141cc800b00ca3a6c02c83991d3201642ba839900f234b2005c06500b201141ce8001001601b420d8ebd0be634dc2ba8079827a022a036c00b00b201141cc8ba100020324197870500da3f446ed85751c2612ec2e9826880170004005806d0072376a036c0011bb9002e02c804507322e8400080c906621c34354806500da002c69d406d80b201141cc8ba100ca00e402c839900020324198870d0d5234e4005c13d00f2002c08c406580b201141cc8ba103b60004064839d01120c047368e7708360cb43828fd10e5239e45f68e6f00ca0ed421783d080d70d7467b40659bce05e49b7406385260192022c7a1000202e414981dd047a007c04584650e2215d46cb4041847e1c4419292010e1a1a5c61487d100da0a948b4400180b200041c380411692011411b81db039a00b40ee88010201010600087a1011e026c632806300d60f0461a8c6500820d74442409b8002023c0208059070a04c416883eb021a07341ae815507822212047c0d70f42319405c829300c62bc46638c3506ba2b72031c7a10172000402c90ed046e020480a81dd0b5a0e5438883cd0bb601b2000c7a100c6035c000808f169202042d68271079a16740a2400183ba076c11b88010f42018c06b8001008a2582000c35d017200041ff406380c601a659a819c80c701a403187a1013608dc0ed81dd1596408c40083710876117c3b180b786ba025c05c409b80d22fe4811406980b2080c1ca8399202a1e8405c835d0135018e02c87a100c6080c19b83950732139489e8c65029a40549034063852e2b2a02cc05900c602641ba4063817a075c0ee81db00b201a41a9821f00c60c4c05b86530d32171c2d640b7817e01a402c80bd03ba075c0ed83530626256c1778185043e018c0cf828d10aa0752034c0bf017a01643d080cd053e2b3c05b835d019e192c29480690945033e66082f080d301a41e540b7817a0334567830304560c4c05b8653050e1a6205bc0bd0626076c02c865f016e40e42d640b780b202dc2d640cd817e02f40eb81dd03b601640af87a10f9e01ec11e84430b5a41bc08085f50bde055c23a823f08de2c0c30d82f103e2100471140bf817a075c0ee81db02be1e840bb8175047a01ea05ec1d703ba076c0af87a118da31946eb809f018a0114213813d00f502de2fc806480b3075c02c40b3813e011c062405983b6016404f80c5008a029c05b835d016600a205bc0c700b102ce04f80c5008a0a7c0bb802f016501663d0815f00b202e4149835d06ea02dc01482df020602f4338893e80b3057c3d08711016e02e414983cd18ca0c4c0ee822b064a00a416f810308de036c292805905a60ed43e88c571fbe169205ec0b905263194014846f05bd02de0ee815f0f421c441e68ad1017209ac14983251f5a08f405b82f31066392c3008fb88173076c99340b79f5a1e8465383cd047e0d5c23640b3888209543a88390815f0c4c054c02908de1102032c065013302042d64065802a02a40bb8b49013a00a403284410f461d8407c80a90626359a032c0a9008e45940eb809d02ee3f2425c8313015e01943098177002a2d241ad87f5086e105a032c0151692400c032828b0176026404f86530cb241f436c8416815f359c0c240a980522d2404e8819062e193432580a9008e3f248b281d7045612e41318541164e042c04c8882813b0bbc0ac9025055208ac18a8609013a0a7c1eb92ab099502a62d680a78ff200a204ec15905de2d2417c408b80f6184c03d808b0252038c1d0801f072e06c429382eb0df21bf437a86f70e7a1e4c3928789013a074c30686f30d9a089a04ec2eb05ea01ec24a80e3003e2a3411780cd0d9a089c2ce87bf0de618d411986410c86443c82e83db06f20ef499b84490c3e10946178420811701ec366812901c6120c0e9815b09020e8403d801f044e04ec99b8d67202a116c326864b072e06c4103847b05d604ac1f9829305020d74145407385da00a200fc01f0cf2014e6b3807a803f09140b68029015e0ba404e805300e6168c045801f09060f7c1498291160202ca045c49102da01cc61f808a813b05b430781a30c1a007c04e82ef02f9028e2ea884c813b014c122408b816e014c0d1860f005202bc12181b70a6e254a039c07301e606da039c0b9013a014c0d1860f011602bc17a82430cca02dc2ce85bb0c5e1e943cf87930d7201f42a9855505260a3c0788191037602fa029c243036e14dc11b821300a61204241807b003e1f14853905d221e06442a98073017232e43d09063043a00a400b86bf10d2168c2c58671080a3bb405b8409052216ec0a58f8080e7014c24080dd01e1014e057808b036e090c29b80a300e6331c14986b100a501ce0458237014619c405c8073003e124482e8cb9221e14b4831821d10d101ce0db82430a6e0f7403940a3848606dc29b808b015e02dc2ce829100a5027695980f0811702bc17581b680e7090c3328183015d00a60398231202a00a424a812c80fb16ec22592a680e7028c04592b3042e010418280290715015e0d5830f0df21e4c3a286ad089e0494911935702a610b4883807d00ae01cc282834d03a23fca045c09d0116077c1e78aa4811700a40458217014e028c04e81ab060a0b3c096933708b6038c0958222814f029c55282eb1391029e04e80a7079e077a053c2eb00520e82051c0290275) (ReplayFast.packedGroup 6 0x4cd40278f1e803f08ac015801f0026174c1588463043600045e8402b83c6079c015802d079208ac020402d805a0d4401581e703c60144165822b008200f45b980370869010600985d30016334c3804037843600b401581e303ce014416480a70b1a09ec01b804121da46443f88476808343b415b4037a24600dc24e8d66806f002c1d4402d805609ec0f381e30026174c0009041040212dc262802d00a20d4462e8258805b002c00083c9067202c402e83b11c3e0c72015c1e703c6004c2e9802b057e00a41fc85ad088100ae1158351077e09ec000904100560b1424a8289063900ae1df800b000205bc14483af0639009e13587cc804b3ec4014401f800207a200dc09d0ead005e0148679031640542878613090216b403d8563060e2c1a009c13b014a005c00980810cf2062c57c822b148625bc0ca4013802e000411b80130036007c01290ed05120184346872c804b08dc0008dff03c6002c0ec87012182334c0568cc70d8a451c42a8086803f006c00980a5009e04ec00f82eb020a0f3c585401f83c6002c746401b85b2006c00f86cd0639007e16c801b0ce2004c11b80011bfe43b41448bc103ed006e0098237009e04ec005800101822c4c097830d079e1bdc5a886cf1bfe07ac10780ab168a1254876837d0765004e999801702760294332804f003e004c0608b13025e03a41084013802e007c00081e9009e002c9bb801b14b63b5c7a78f2b1b7e004a00fc08919a602240008a5b003701c40844017809e002c00b81e103ce34ea00bc1e1002e006c18880a5009e002c0398e8c80370304052804f02762c4c09782eb061a0f3c37b8b510d9e0c9c0f580e9041d005e15781e1009e002c0008e3b1d86004c26887eb1742104419e4013846e084c27a91c28017035c0af861310ba001c01f8001046e005c6ff824b19a90006000800b004a08dc782806901ae002e00d859903b6075c009802d004e002a009c1db003e006c2cc8025029208dc0eb801300023c1405b40258cf2359c04087710035007e0ee801303ae02e400d859903b61c442ed801f0c02110c4c7401f8036075c009871103ba16640ed8001003e08dc012823d1f5a0114179402583ba075c0ed801f06a60d740e6801318ca02e40148885198e256200fc01f03ae004c61a8c64803f006c0eb801301721c442cc81dd064a076c11e8ad11f5a009417987471c45006e0ee80370026075c0ed801b00560104000805f003e08f40cd405f83ae004c0ed801b0056010405c83cd01320d7452d40378082004c0eb81db003600dc0278d96806f076c00d802b0026075c02081dd064a00dc3e88001003e08f47d691690d1e363404a8d80806f004c0eb81db003600ac02081dd006e007c1b3823d00b34cdc03d4037806e0004022cf0526dd0106000817f006f076c00d81d70026366411b8f6d0026076c00d802b03ae08dc04c83cc8057076c0eb8013043200b411b8081204a0b6401485ad0815006e0eb80130036007c0158037079a02e46328099046e07341ae821f110a331c6694037843208dc04085ad0036007c01581d7009e3b1a015c01b01ae007e0098001004e007c0af826107ea037c0ba83aa804f08642878236803f075c00983cd004e41bc0c08aca8037075c009801f005a00ac0ee801a805700ac1308d2101be075c1308e9d006e21740038b351f8e0cbc8118705076a1ca481583d28057016400f802d03ae00042c68041005607742729007080e06848cd8deb146900ae00f802d03ae004c2f8919b01721c4411f8ad11c96178420a8141005501060168045008100b610c802d204a08da020c1d700260aec05c80290b5a07746638af10081016600f81d70026029c01680d7079901160eb801314ce029c06f83cd005b0afc133914a803f075c0058587003e16b451980750ce20dd44ad401f83ba004c0eb800b003e08f410c8099046d007e00980010335006e11e8465003d004e0eb801b005a011402c817100260274189831100ca017c14f8177231e018c01483011cda39dc1a5841b07b1017e0228013005a0c4c02f8065a16a057a009c059008a0b6400d8001037e08dc1ba835d002609841f08f050572131c09d836f04e20ffc1e78136802708dc10f81dd008a016401681d700020194567801310a62f8a009c0130d8a0c72032c045005a017e0008cae80b301640168aca80b3217480380290036075c02281dd03b60d4c0358171009e0d2a022c1db204a0112028c11b0051011600d8587046e08640eb8dd703ba0d7401680011e0a025c6638be314b500b60ed801b23ae005480380490036075c0008237039a0d740ee8801213a012400a837300be02ec12e401b83b6075c00d80a7169208dc10c81dd06a60d740e680a7169205940808721005a057c6eb8cc70f91006e0ee81db03ae0004022823706ea07341ae8353039e08640b88177159e002c08380a90c96006c00a802d02be002c29784eb100a105a016c0c3017600b200dc05107c6006a028c049005a02ec399807a8037180407b8d29060239f473c8077027e006a022c001045601141d38051078605dc7f5405183ae076c5a48313015e359c14f404583ae076c5a4800b06260274115816b034a0a0c03389da80171104014400183ae0164000800b073e0e6c1019015039a077402882e48017077402c8045073200040058dcf00b2))) (q (q (ReplayFast.packedGroup 6 0x8ac22d800d13d10076115801d002a118422d800d02ee05c449085ad0ec222c41f9802f0562030c05d8d67049a072c5af402781c63bcc5108a1d13da24b451181fd0862446c016401d802a118422d8007001a288450e89ed125a4444216400d800a007a005c311056209f40178381074a092406180d9159d000e2ce8002801327544924005803a005c11b82130016000400381e9000a00246cb81c91c763dc469d4009800e00040058017046e084c00e8005002a2e840f481c91c763a6c0288d3a800b000400b801d000e07a411b8213001600140068009002a34b401e8e30801b07043f54009800a002400e8017046e084c0058007001a00f4696400d800a002400b801d000e08dc1098367001a34e46ca8ea100aa0fdc160400d8056039c6974009803a00040038e311a4638e46bf836709a600c471980e9191d0016002801d002e08dc1098001004e002419981691c5d0026013800b003a3d040008017000e07a411b821300120154006821d058e21e413a869f0775003600b82370426009c00e8001000e07a4004816900aa002c7a083270e2217246ed875f0e063f2c0e1827522763b1420f81228013002c7a08293046e084c00084491c72011c2e48dc50ebe1c0c38687051fb61aa47e880371c521464621803500520bc40bb82b31c6e07d420d8009001a024c04888570232069c09a81970f2e384c2ba900f097613c491e4037806e08da023c00b0002210411b821d0436000417882c7229607e443988791c56011c6e282650b5a38f2023c87306520a4c00580010892044c2d6817502ce13ac71e8e3702420bdc31284190cc2032c1028b30806f00bc06180bb1afa200c10d813910f1009e00e8001000e07a46918d39004e248c03f4027803a001c0008d2306521724064807e800b007400b82370426002c0008007004e005401b8d2d1a4634e42068004806f00740058027002a00dc74d8037003a002c01380151742000400b800703d208dc10980470392014664b8c62808f002c0008e3a806f009c00a8001003a001c0f48293089200dc71c8c431c6215d401a900b0976202c38286270c46188427884ef1fa21ae49078e12806f00740058027002a005c11b821300aa00f496a8035004e001c00b801d001600545d0800103d20b6411b821300fe402c63487030e0e07947e59019038a12b40398539079e00dc0fc8047029e0b32023c2e7005100de11b80370ffd00f65d08e9901aa492a013c017046e084c16c8027003a002c0008d7f000e19fc39a87e3249611a46cb402785b2007400b82370426002c00080070156082c33f8e3b006203a490d8734803b005c11b801d007a009a020c0e10ad204041aa403d801612549bb83b2804f005c11b801f00f6009c010805b03520bac29386f90dca03e4014874d0ee2045c1394027802e08dc230801e802f08ac02080170016009c6328bd9103e11542d6848505fa2b1c3528770804f414400bc00105de005c013803d003e07ec13d8358807b0bbc00b80270622000401e40278456305a00bc22b008e00a418882d90082002c000801708460f341358ad1007a00041fc81e8802f011c01482ef0622010400b8013004e0a94009800b014a013c2cf81ed1e01009e009800b0cfa244a00bc04700164ddc4e181e300520c440208001202a05d400b80271d9202244898c5b060239243488da6804f002c0138d2104be35d46f682091be9005e18980530082011c0f19377202a05d417787a30f1609d402b805100520a9400b40578016270c188879b00ad005e18884951722005c0ae40578622002c0008ec90112316c32a8e49030d014602383110291011e0c0915f002501061158613018e010404e91351692002c18884270052011603d811701f101060f080c6807b001c0f4403780023ff2019d0ed06ce0eca016c3cf00ad00ae2ba924a803b007c015801d005a011c019401d803a00ac00a804703c6007c005845b06e20ea401b401d803a00ac0f08047003e027c059839d0002118480a8d670c9a220c49f401d808e00ac00e801f005a00ce00f845b092a00da016c01520b500760158015008e078c00f8371005a193c2b4801d0866359c01b401d8016078400e830b01f20ea404f8bca805b00ac00a81e3003e0dc41a381e1003a0c040468033008e002c000860b018a0ea401e9041137a210c45880e3005a14dc0728b3110121be43a2846108b62cba01ec1e100020074180801f011a00cc01580151bfe459445880e3022200b201bc001053e0b541818d010f5100b600f808d0426002c0008f2b1dae3d3c26b9213066100ae0f18aff003f08ac015801f05d60292015c02b003f007c99b80208057004c015813b0ba6334c40486f70d9e013c1e7801f000208340f58dff266e2cea015c04f003e004c2e98cd30276041405282eb005600b4120859d021d00b665d86ff05ea04ec33485d70ae61d940b08162805704ec005807703c2358200fc0130ba6334c224801f0056004c2e98cd30892007c15c80a5002604ec1758cbb0df21bdc3c98789005a4a9c0a2402b857204ec009804f014a0bac015401f8002007c6ff402d8c82028a015c66906121be43c987850bd5007e00985d30456334c00f802b04260004016914b0c6d00b6000808903d24ddc0058001009e3d3c76b89e51e55007e00f822b03c2004c2e9800b19a6) (ReplayFast.packedGroup 5 0x120424a801a802b002c00885ad25163a3c00a84950e31006699780188037029438c80f901da2c240188b408033004400c401585b600742e48a9a8017004409d800b001a00a400a845d124e279c4fe843913fd0056997800b856209d40ed81e10022003400c823705e20acc2d686370fd200d400580148033078400685ad254a1fa475d40159d8a34f47638e3d1b32394c61385190d9207ca008c1e703c2009c0148011003200540e08013062a0c443e1822b0552006c1b48bc913a60f0c1b840198052009c00980110622070400c4027a00e004200cc75721fa1f0c15482508023006499b803b0b920ddc01781e1005201248eb801105aa1f0c01e8f0d1e76009c01c403b86ee4cdc0f081db0076013489e811f01fe4cbc253864d031900ee7d6932f02c216b4158803b03720d0201ec26d1d8d00ee6c88d6106bd00de66a802c800b0014006403584362f52019c09d1edd00b6019891f006600b411b4033846e00a404085070b5a045c80380130ac634842d08a548063168c4e8402d80f619e400b8495094500ae03b80130601009e0f083fc803f050c13f401da0860b6a009c013003a000c050401d80f6007400980050226000c22d84610fd208dc1d2817d202a12045078a09121a03e200ec0130a1e0066001823680270064040801922c20e3c00f8237002606f40f485ef0bea33541a981cb06ea197c4ad85b108ba22143908cd71919004e00c801f0026331c52f9161005219c4084888512c2012c61e4013846e00648b0838f08aa007c2e980130892044c0cf821f01c22004190804b2146449425a836506c2296c00e401f8032174c00982af003e08dc070833a803f458400c82ad003e066422e8720803f2e9c359401d8742281433289e7124e2b641024019803a08dc00c8349158e439c231835102021ddc1a94019803a003400c849513f1006600f85c9003a003406b8018803f007400685ad01ae2484502801f0c5205c400c401f803a003449081750ab1007680a8495002e27e200cc3b313f1003600f823680070034013831b004e00341d0801d08c2116c224800304560062001c3a1045610c4015802d124a06d44fb89ef0f4e16740018cd102f627c2016c02b0742064c40486f9079e1e4c50d807d142900ae1d081270365009e015801d004e00fc0184027801a116c230802b21da0d1c782822b005a009c1b3803304c20b741cd83d4806700740158031892a00ca016c9ed0076288200ec1810039009e14981bb0d290076115801d002a118422d800d08920554015849501860ea4013802d124222c43148041126a27dc0418a28805b12540ed85c9029e20e42ab402b88c2)) (q (ReplayFast.packedGroup 4 0xa442e8007003202d449080231cd607a401b835d0b5a18f42ca8024800f0034490800e800b00a4001885d016a18045d19039000a006400380110536002401380158a6e0052008c0231cd600dc1294007816a0d74603832103d2163400d80850499001600185d30052217400683a1000a39e473d84d30ce2331c2e180110f7239bc4f3892713fe13cc21c846a800b00345294003816a000c00e8029000e001422480ef1242280c4f389d7266a25e4258401d816a000c0148007000a112401080090056249c08b89fc800f02d40018005000e24841d080d7085d001e0028029003a001c0f4802d06ba002200ec01d005d002600489bf0f0100be00283a100520bfc217402d87420b442174027804e0a84569402793060a544b4402183ae1e3c08440118ce2170c2e98e6d008601bc30087b90fca0042005c03f0015007616880d68007000c016401b84ae00b200cc00b0036008c0038029266e006402c401b846e000c57f8029001608dc0f48cd50396000c0f4800105e20d4c00d90391982180200dc3a112b210ba00cc2a1004100460448e7900ee39bc31f8e728017079c0f0800b055e006400885ad092a4a2c14e8ec6803300a4008800b0622029400c8033055209ba00cc04f002b0bb4746400b83c2004401480190026002c24d80150d66) (q (ReplayFast.packedGroup 2 0x19e404085ad0fd234846b380448003002c0018001000a00a49bb81e306ee00344908077011228144f38927266a25e487c813f25b609ca002c02900024ddc0f180030c0206f41bb800d000a01dc044801f124d001600687af00110006014800310ba00140038019001e00040f48023071a00541518ef4801f) (ReplayFast.packedGroup 0 0x2401c00080170002401c00080290026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28576 : (runProg 6 (evenMask 217) (s28576,get4 s28576 0) p28576).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z733 := (m.upC 14 0 [12, 30] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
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
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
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
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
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
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2492 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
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
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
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
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3366 := (m.bitC 4 3 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4341 := (m.poolC true [22, 41] [16] 0 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4343 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4393 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4402 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4553 := (m.poolC true [35, 37] [16] 0 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4593 := (m.poolC true [37, 41] [16] 0 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4595 := (m.poolC true [37, 41] [32] 0 0 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4597 := (m.poolC true [37, 42] [16] 0 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4663 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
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
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 37, 44] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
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
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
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
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6169 := (m.poolC false [17, 18] [30] 0 0 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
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
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h36 h38 h40 h76 h78 h84 h86 h88 h90 h104 h106 h112 h116 h126
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u15 := Z724
  have u79 := Z725
  have u80 := (R u112 (R u79 (R u78 Z788 78) 79) 112)
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u48 := (R u112 Z2454 112)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u111 := (R u127 (R u112 (R u79 Z2437 79) 112) 127)
  have good : Claims4 f s28576 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4290 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z1074 u86 86),(R (R Z5379 u36 36) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2141,Z6031,Z2141,Z2141⟩,⟨(R Z3121 u116 116),Z7114,(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨(R u84 Z177 84),(R Z4600 u38 38),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨Z1377,(R (R Z5541 u90 90) u126 126),Z1377,Z1377⟩,⟨Z2348,Z6286,Z2348,Z2348⟩,⟨Z3320,(R Z7239 u18 18),Z3320,Z3320⟩⟩,⟨⟨(R u65 Z437 65),(R Z4865 u36 36),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5679 u38 38) u126 126),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6703 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3620,Z7488,Z3620,Z3620⟩⟩,⟨⟨(R (R u78 Z723 78) u80 80),(R Z5010 u76 76),(R (R u78 Z723 78) u80 80),(R (R u78 Z723 78) u80 80)⟩,⟨(R Z1896 u38 38),(R (R (R Z5801 u38 38) u106 106) u126 126),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2920 49),(R Z6902 u18 18),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3829,(R Z7763 u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4358,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u88 Z1162 88),(R (R Z5401 u86 86) u106 106),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2157,Z6099,Z2157,Z2157⟩,⟨Z3186,Z7163,Z3186,Z3186⟩⟩,⟨⟨(R u65 Z232 65),Z4702,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1406,(R Z5560 u90 90),Z1406,Z1406⟩,⟨(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),Z6442,(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2502 u80 80) u104 104) u111 111) 112)⟩,⟨Z3397,(R (R Z7262 u18 18) u116 116),Z3397,Z3397⟩⟩,⟨⟨Z512,(R (R (R Z4938 u76 76) u86 86) u90 90),Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5724 u38 38) u126 126),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2732 113),Z6747,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3666,Z7642,Z3666,Z3666⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5029 u76 76) u106 106),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1967,Z5829,Z1967,Z1967⟩,⟨Z2981,Z6930,Z2981,Z2981⟩,⟨Z3874,Z7845,Z3874,Z3874⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4436 u38 38),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1256,(R Z5470 u36 36),Z1256,Z1256⟩,⟨(R Z2237 u111 111),Z6167,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u63 Z3237 63),(R Z7190 u18 18),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u78 Z288 78),(R Z4746 u76 76),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1479,(R Z5591 u106 106),Z1479,Z1479⟩,⟨(R u113 Z2531 113),Z6551,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3503,(R Z7289 u18 18),Z3503,Z3503⟩⟩,⟨⟨Z581,(R (R Z4967 u76 76) u90 90),Z581,Z581⟩,⟨Z1761,(R (R Z5756 u36 36) u38 38),Z1761,Z1761⟩,⟨Z2782,Z6768,Z2782,Z2782⟩,⟨Z3716,Z7677,Z3716,Z3716⟩⟩,⟨⟨Z935,(R (R Z5328 u86 86) u90 90),Z935,Z935⟩,⟨Z2016,(R Z5856 u126 126),Z2016,Z2016⟩,⟨(R u127 Z3045 127),(R Z7035 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3998⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4554 u36 36) u38 38),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1294,(R Z5518 u90 90),Z1294,Z1294⟩,⟨(R u112 Z2285 112),(R Z6211 u18 18),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3264,(R Z7222 u18 18),Z3264,Z3264⟩⟩,⟨⟨(R u79 Z346 79),(R Z4820 u90 90),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1505,(R Z5619 u38 38),Z1505,Z1505⟩,⟨(R u113 Z2573 113),(R Z6619 u116 116),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3563,Z7356,Z3563,Z3563⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4984 u76 76) u106 106),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1814,(R Z5776 u36 36),Z1814,Z1814⟩,⟨(R u127 Z2846 127),Z6842,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3765,Z7722,Z3765,Z3765⟩⟩,⟨⟨(R u88 (R u84 Z1007 84) 88),(R (R Z5354 u38 38) u86 86),(R u88 (R u84 Z1007 84) 88),(R u88 (R u84 Z1007 84) 88)⟩,⟨Z2104,Z5986,Z2104,Z2104⟩,⟨Z3091,Z7056,Z3091,Z3091⟩,(R Z4074 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R Z4314 u90 90),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1086,(R (R Z5384 u38 38) u86 86),Z1086,Z1086⟩,⟨Z2145,Z6043,Z2145,Z2145⟩,⟨(R u63 Z3125 63),Z7118,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z189 u76 76),(R Z4614 u38 38),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1388,(R (R Z5546 u36 36) u90 90),Z1388,Z1388⟩,⟨(R (R (R Z2372 u14 14) u38 38) u48 48),Z6302,(R (R (R Z2372 u14 14) u38 38) u48 48),(R (R (R Z2372 u14 14) u38 38) u48 48)⟩,⟨Z3325,(R Z7244 u18 18),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z4869 u38 38) u106 106),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1628 u24 24),(R (R Z5708 u36 36) u38 38),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R Z2668 u36 36),(R Z6714 u18 18),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3637,Z7577,Z3637,Z3637⟩⟩,⟨⟨(R u15 Z730 15),(R (R (R Z5014 u36 36) u76 76) u106 106),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1905,(R Z5809 u38 38),Z1905,Z1905⟩,⟨(R u113 Z2943 113),(R Z6907 u18 18),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3847,Z7768,Z3847,Z3847⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4386 u38 38) u90 90),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1181,(R (R Z5417 u86 86) u126 126),Z1181,Z1181⟩,⟨Z2189,Z6118,Z2189,Z2189⟩,⟨Z3196,(R Z7173 u18 18),Z3196,Z3196⟩⟩,⟨⟨(R u65 Z239 65),(R Z4730 u126 126),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u84 Z1425 84),(R (R Z5569 u90 90) u106 106),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u49 Z2509 49),Z6458,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3420,(R Z7270 u18 18),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z550 79),(R (R (R Z4943 u38 38) u76 76) u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1712,(R Z5731 u126 126),Z1712,Z1712⟩,⟨(R u113 Z2743 113),(R Z6752 u18 18),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3690,(R Z7649 u116 116),Z3690,Z3690⟩⟩,⟨⟨(R u15 Z764 15),(R (R Z5039 u76 76) u106 106),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1971 u104 104),(R Z5837 u126 126),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z3012 u106 106) u126 126),Z6970,(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4470,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1273,(R Z5481 u106 106),Z1273,Z1273⟩,⟨Z2242,(R Z6175 u18 18),Z2242,Z2242⟩,⟨(R u63 Z3247 63),(R Z7196 u18 18),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4786 u86 86),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1490,(R Z5599 u38 38),Z1490,Z1490⟩,⟨(R u113 Z2536 113),Z6563,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3519,Z7295,Z3519,Z3519⟩⟩,⟨⟨Z590,(R (R Z4971 u76 76) u90 90),Z590,Z590⟩,⟨Z1783,(R (R Z5761 u36 36) u106 106),Z1783,Z1783⟩,⟨(R Z2802 u86 86),Z6817,(R Z2802 u86 86),(R Z2802 u86 86)⟩,⟨Z3725,Z7681,Z3725,Z3725⟩⟩,⟨⟨Z943,(R (R Z5332 u86 86) u90 90),Z943,Z943⟩,⟨(R (R Z2027 u104 104) u111 111),(R Z5887 u18 18),(R (R Z2027 u104 104) u111 111),(R (R Z2027 u104 104) u111 111)⟩,⟨(R u127 Z3056 127),(R Z7040 u18 18),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4014 u38 38)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4568 u36 36),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1301,(R (R Z5523 u38 38) u90 90),Z1301,Z1301⟩,⟨Z2314,(R Z6219 u18 18),Z2314,Z2314⟩,⟨(R u63 Z3269 63),(R Z7226 u18 18),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u40 Z366 40),(R (R Z4825 u90 90) u126 126),(R u40 Z366 40),(R u40 Z366 40)⟩,⟨Z1513,Z5650,Z1513,Z1513⟩,⟨(R u113 Z2577 113),Z6655,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3572,Z7387,Z3572,Z3572⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4990 u76 76) u126 126),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨Z1848,(R (R Z5782 u36 36) u126 126),Z1848,Z1848⟩,⟨(R u127 Z2852 127),Z6873,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3794,(R Z7731 u116 116),Z3794,Z3794⟩⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R (R Z5364 u38 38) u86 86),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2121,Z5995,Z2121,Z2121⟩,⟨Z3095,Z7066,Z3095,Z3095⟩,(R (R Z4088 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4334 u38 38),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1102 u18 18) u24 24),(R (R (R Z5389 u38 38) u86 86) u126 126),(R (R Z1102 u18 18) u24 24),(R (R Z1102 u18 18) u24 24)⟩,⟨Z2149,Z6067,Z2149,Z2149⟩,⟨(R u63 Z3140 63),Z7132,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u1 Z206 1),Z4626,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1393,(R (R Z5551 u38 38) u90 90),Z1393,Z1393⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6331,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3352,(R Z7248 u18 18),Z3352,Z3352⟩⟩,⟨⟨Z455,(R (R Z4875 u38 38) u126 126),Z455,Z455⟩,⟨(R u88 Z1643 88),(R Z5714 u36 36),(R u88 Z1643 88),(R u88 Z1643 88)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6720,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3644,(R Z7631 u116 116),Z3644,Z3644⟩⟩,⟨⟨(R u15 Z734 15),(R (R (R Z5020 u36 36) u76 76) u126 126),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1922,(R (R Z5816 u38 38) u126 126),Z1922,Z1922⟩,⟨(R u113 Z2953 113),(R Z6912 u18 18),(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3859,Z7804,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4402 u90 90),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1225 84) 88),(R (R Z5424 u90 90) u106 106),(R u88 (R u84 Z1225 84) 88),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2214,Z6135,Z2214,Z2214⟩,⟨Z3200,(R Z7178 u18 18),Z3200,Z3200⟩⟩,⟨⟨(R Z270 u38 38),(R Z4738 u76 76),(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z5574 u90 90),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u49 Z2518 49),Z6494,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3445,(R (R Z7280 u18 18) u116 116),Z3445,Z3445⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4949 u76 76) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1736 u36 36),(R (R Z5737 u106 106) u126 126),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2753,(R Z6756 u18 18),Z2753,Z2753⟩,⟨Z3696,Z7659,Z3696,Z3696⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5045 u76 76),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1975,(R (R Z5842 u106 106) u126 126),Z1975,Z1975⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R Z6979 u116 116),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩,Z3882⟩⟩,⟨⟨⟨Z87,Z4506,Z87,Z87⟩,⟨(R Z1282 u90 90),(R Z5492 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2258,(R Z6191 u18 18),Z2258,Z2258⟩,⟨(R u127 Z3252 127),(R Z7200 u18 18),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z328 79),(R Z4793 u86 86),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1495,Z5606,Z1495,Z1495⟩,⟨Z2541,Z6578,Z2541,Z2541⟩,⟨Z3531,Z7334,Z3531,Z3531⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z4976 u76 76) u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1796,(R Z5766 u36 36),Z1796,Z1796⟩,⟨Z2806,(R Z6826 u116 116),Z2806,Z2806⟩,⟨Z3733,(R Z7686 u116 116),Z3733,Z3733⟩⟩,⟨⟨(R u84 Z951 84),(R (R (R Z5339 u86 86) u90 90) u126 126),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),Z5958,(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2051 u36 36) u38 38) 40) u48 48)⟩,⟨Z3068,(R Z7044 u18 18),Z3068,Z3068⟩,Z4030⟩⟩,⟨⟨⟨Z146,(R (R Z4586 u36 36) u126 126),Z146,Z146⟩,⟨Z1311,(R (R Z5532 u36 36) u90 90),Z1311,Z1311⟩,⟨Z2329,(R Z6227 u18 18),Z2329,Z2329⟩,⟨(R u127 (R u112 Z3296 112) 127),(R Z7230 u18 18),(R u127 (R u112 Z3296 112) 127),(R u127 (R u112 Z3296 112) 127)⟩⟩,⟨⟨(R u88 Z391 88),(R Z4849 u36 36),(R u88 Z391 88),(R u88 Z391 88)⟩,⟨(R (R (R Z1548 u86 86) u90 90) u126 126),(R Z5656 u106 106),(R (R (R Z1548 u86 86) u90 90) u126 126),(R (R (R Z1548 u86 86) u90 90) u126 126)⟩,⟨(R u49 Z2596 49),Z6669,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3591,Z7412,Z3591,Z3591⟩⟩,⟨⟨(R u78 Z714 78),(R Z4999 u76 76),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R (R Z1867 u104 104) u116 116),(R (R Z5789 u38 38) u106 106),(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R u40 Z2862 40),(R Z6884 u18 18),(R u40 Z2862 40),(R u40 Z2862 40)⟩,⟨Z3800,Z7744,Z3800,Z3800⟩⟩,⟨⟨Z1037,(R Z5368 u86 86),Z1037,Z1037⟩,⟨(R Z2131 u106 106),Z6010,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z3101,Z7095,Z3101,Z3101⟩,(R Z4254 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4342 u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u88 Z1156 88),(R Z5395 u86 86),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨Z2153,Z6087,Z2153,Z2153⟩,⟨(R u127 Z3165 127),Z7136,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4661 u106 106),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1398,(R (R Z5556 u38 38) u90 90),Z1398,Z1398⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6343,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3366,(R (R Z7254 u18 18) u116 116),Z3366,Z3366⟩⟩,⟨⟨(R Z481 u14 14),(R (R Z4888 u106 106) u126 126),(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5718 u38 38) u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2707 49),Z6736,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3651,Z7638,Z3651,Z3651⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5024 u38 38) u76 76),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1957,(R (R Z5822 u106 106) u126 126),Z1957,Z1957⟩,⟨Z2965,(R Z6916 u18 18),Z2965,Z2965⟩,⟨Z3864,Z7817,Z3864,Z3864⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4418 u90 90) u126 126),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,Z5443,Z1235,Z1235⟩,⟨Z2223,Z6155,Z2223,Z2223⟩,⟨(R u63 Z3232 63),(R (R Z7185 u18 18) u116 116),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z277,(R (R Z4742 u38 38) u76 76),Z277,Z277⟩,⟨Z1467,(R Z5584 u90 90),Z1467,Z1467⟩,⟨(R u113 Z2527 113),Z6538,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3464,(R Z7285 u18 18),Z3464,Z3464⟩⟩,⟨⟨Z574,(R (R Z4956 u36 36) u76 76),Z574,Z574⟩,⟨Z1754,(R Z5752 u126 126),Z1754,Z1754⟩,⟨(R Z2774 u38 38),(R (R Z6761 u18 18) u116 116),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3703,Z7666,Z3703,Z3703⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R (R Z5056 u76 76) u126 126),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1980 40),(R (R Z5851 u106 106) u126 126),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u63 Z3023 63),Z6991,(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4522,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1287,(R Z5510 u90 90),Z1287,Z1287⟩,⟨(R (R Z2268 u36 36) u48 48),(R Z6199 u18 18),(R (R Z2268 u36 36) u48 48),(R (R Z2268 u36 36) u48 48)⟩,⟨(R u127 Z3257 127),(R Z7217 u18 18),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4815 u90 90),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1500,(R Z5611 u36 36),Z1500,Z1500⟩,⟨(R u49 Z2546 49),Z6599,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3540,(R Z7350 u116 116),Z3540,Z3540⟩⟩,⟨⟨(R u79 (R u78 Z647 78) 79),(R Z4980 u76 76),(R u79 (R u78 Z647 78) 79),(R u79 (R u78 Z647 78) 79)⟩,⟨Z1800,(R (R Z5771 u36 36) u106 106),Z1800,Z1800⟩,⟨(R u63 Z2826 63),Z6833,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3745,Z7696,Z3745,Z3745⟩⟩,⟨⟨(R u84 Z999 84),(R Z5349 u86 86),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),Z5966,(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2056 u36 36) u38 38) 40) u48 48)⟩,⟨Z3085,(R Z7049 u18 18),Z3085,Z3085⟩,(R (R Z4058 u76 76) u86 86)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z4594 u38 38) u106 106),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z1364,(R Z5536 u90 90),Z1364,Z1364⟩,⟨(R Z2343 u111 111),Z6242,(R Z2343 u111 111),(R Z2343 u111 111)⟩,⟨(R u127 (R u112 Z3300 112) 127),(R (R Z7235 u18 18) u116 116),(R u127 (R u112 Z3300 112) 127),(R u127 (R u112 Z3300 112) 127)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4858 u126 126),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5670 u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6687,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3616,Z7432,Z3616,Z3616⟩⟩,⟨⟨(R (R u78 Z718 78) u80 80),(R (R Z5005 u76 76) u106 106),(R (R u78 Z718 78) u80 80),(R (R u78 Z718 78) u80 80)⟩,⟨Z1871,(R (R Z5796 u38 38) u106 106),Z1871,Z1871⟩,⟨(R u88 Z2889 88),Z6891,(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3816,Z7757,Z3816,Z3816⟩⟩,⟨⟨Z1064,(R (R (R Z5373 u36 36) u38 38) u86 86),Z1064,Z1064⟩,⟨Z2137,(R Z6019 u116 116),Z2137,Z2137⟩,⟨Z3113,Z7108,Z3113,Z3113⟩,(R Z4266 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4306 u86 86),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1075,(R (R Z5380 u36 36) u86 86),Z1075,Z1075⟩,⟨Z2142,(R Z6034 u18 18),Z2142,Z2142⟩,⟨(R Z3122 u116 116),(R Z7115 u116 116),(R Z3122 u116 116),(R Z3122 u116 116)⟩⟩,⟨⟨(R u84 Z179 84),(R Z4604 u38 38),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z1381,(R (R (R Z5542 u36 36) u38 38) u90 90),Z1381,Z1381⟩,⟨Z2354,Z6287,Z2354,Z2354⟩,⟨Z3321,(R Z7240 u18 18),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z440 65),(R Z4866 u36 36),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5686 u126 126),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R Z2645 u116 116),(R Z6706 u116 116),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3632,Z7567,Z3632,Z3632⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z5011 u76 76) u126 126),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1899,(R Z5802 u38 38),Z1899,Z1899⟩,⟨(R u49 Z2921 49),(R Z6904 u18 18),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3830,Z7765,Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4362,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u88 Z1165 88),(R (R (R Z5402 u86 86) u106 106) u126 126),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨Z2158,(R Z6102 u18 18),Z2158,Z2158⟩,⟨Z3192,(R Z7167 u116 116),Z3192,Z3192⟩⟩,⟨⟨(R u65 Z233 65),(R Z4706 u126 126),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1407,(R Z5564 u90 90),Z1407,Z1407⟩,⟨(R u112 (R (R Z2503 u80 80) u111 111) 112),Z6450,(R u112 (R (R Z2503 u80 80) u111 111) 112),(R u112 (R (R Z2503 u80 80) u111 111) 112)⟩,⟨Z3412,(R Z7263 u18 18),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4939 u76 76) u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5725 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2733 113),(R Z6748 u18 18),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3668,Z7646,Z3668,Z3668⟩⟩,⟨⟨(R u79 Z754 79),(R Z5033 u76 76),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1968,Z5830,Z1968,Z1968⟩,⟨Z2984,Z6931,Z2984,Z2984⟩,⟨Z3875,(R Z7850 u116 116),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4438,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1257,(R Z5471 u36 36),Z1257,Z1257⟩,⟨(R Z2238 u111 111),(R Z6169 u18 18),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u63 Z3238 63),(R Z7191 u18 18),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u78 Z291 78),(R Z4748 u76 76),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1480,Z5596,Z1480,Z1480⟩,⟨(R u113 Z2533 113),Z6555,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3505,(R (R Z7290 u18 18) u116 116),Z3505,Z3505⟩⟩,⟨⟨Z585,(R (R Z4968 u76 76) u90 90),Z585,Z585⟩,⟨(R Z1762 u106 106),(R (R Z5758 u36 36) u38 38),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2791,Z6777,Z2791,Z2791⟩,⟨Z3718,Z7678,Z3718,Z3718⟩⟩,⟨⟨(R Z938 u20 20),(R (R Z5329 u86 86) u90 90),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z2022,(R Z5861 u126 126),Z2022,Z2022⟩,⟨(R u127 Z3049 127),Z7036,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z4002⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4555 u36 36) u38 38),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1295,(R Z5519 u90 90),Z1295,Z1295⟩,⟨(R (R Z2292 u76 76) u106 106),(R Z6214 u18 18),(R (R Z2292 u76 76) u106 106),(R (R Z2292 u76 76) u106 106)⟩,⟨(R u63 Z3265 63),(R Z7223 u18 18),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z349,(R Z4821 u90 90),Z349,Z349⟩,⟨Z1507,(R Z5623 u38 38),Z1507,Z1507⟩,⟨(R u113 Z2574 113),Z6622,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3564,Z7361,Z3564,Z3564⟩⟩,⟨⟨(R u79 Z660 79),(R Z4985 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1815,(R Z5777 u36 36),Z1815,Z1815⟩,⟨(R u127 Z2847 127),Z6844,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3767,(R Z7724 u116 116),Z3767,Z3767⟩⟩,⟨⟨(R u88 (R u84 Z1008 84) 88),(R (R Z5356 u86 86) u106 106),(R u88 (R u84 Z1008 84) 88),(R u88 (R u84 Z1008 84) 88)⟩,⟨Z2107,Z5990,Z2107,Z2107⟩,⟨Z3092,Z7057,Z3092,Z3092⟩,(R Z4078 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4318,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1096,(R (R Z5385 u38 38) u86 86),Z1096,Z1096⟩,⟨Z2146,Z6054,Z2146,Z2146⟩,⟨(R u63 Z3126 63),(R Z7125 u116 116),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨Z194,(R Z4616 u38 38),Z194,Z194⟩,⟨Z1389,(R (R Z5548 u36 36) u90 90),Z1389,Z1389⟩,⟨(R (R Z2373 u14 14) u38 38),Z6310,(R (R Z2373 u14 14) u38 38),(R (R Z2373 u14 14) u38 38)⟩,⟨Z3326,(R (R Z7245 u18 18) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u65 Z449 65),(R Z4870 u38 38),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1629,(R Z5709 u36 36),Z1629,Z1629⟩,⟨(R Z2669 u20 20),Z6715,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3639,(R Z7585 u116 116),Z3639,Z3639⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z5015 u36 36) u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1918,(R (R Z5810 u38 38) u126 126),Z1918,Z1918⟩,⟨(R u113 Z2946 113),(R Z6908 u18 18),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3848,Z7786,Z3848,Z3848⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4388 u38 38) u90 90),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u88 (R u84 Z1213 84) 88),(R Z5419 u90 90),(R u88 (R u84 Z1213 84) 88),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2191,Z6122,Z2191,Z2191⟩,⟨Z3197,(R Z7175 u18 18),Z3197,Z3197⟩⟩,⟨⟨Z247,(R (R Z4735 u76 76) u86 86),Z247,Z247⟩,⟨Z1427,(R (R Z5570 u90 90) u106 106),Z1427,Z1427⟩,⟨(R u49 Z2510 49),(R Z6482 u116 116),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3433,(R Z7271 u18 18),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4944 u76 76) u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R (R Z1733 u36 36) u38 38),(R Z5732 u106 106),(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2744 113),(R Z6753 u18 18),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3691,Z7650,Z3691,Z3691⟩⟩,⟨⟨(R u15 Z766 15),(R (R Z5040 u76 76) u106 106),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1972 u104 104),(R Z5838 u106 106),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R (R Z3013 u90 90) u126 126),Z6971,(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4478 u38 38),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1274,(R Z5488 u106 106),Z1274,Z1274⟩,⟨Z2245,(R Z6182 u18 18),Z2245,Z2245⟩,⟨(R u127 Z3248 127),(R Z7197 u18 18),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4788 u86 86),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1491,Z5600,Z1491,Z1491⟩,⟨(R u113 Z2537 113),Z6566,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3524,Z7331,Z3524,Z3524⟩⟩,⟨⟨Z591,(R (R (R Z4972 u76 76) u90 90) u106 106),Z591,Z591⟩,⟨(R Z1786 u36 36),(R Z5762 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R (R Z2803 u86 86) u126 126),Z6818,(R (R Z2803 u86 86) u126 126),(R (R Z2803 u86 86) u126 126)⟩,⟨Z3726,Z7683,Z3726,Z3726⟩⟩,⟨⟨(R u84 Z948 84),(R (R (R Z5333 u86 86) u90 90) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2028 u104 104) u111 111),Z5915,(R (R Z2028 u104 104) u111 111),(R (R Z2028 u104 104) u111 111)⟩,⟨(R u127 Z3057 127),(R Z7041 u18 18),(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z4018⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4577 u36 36),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1304,(R (R Z5525 u90 90) u106 106),Z1304,Z1304⟩,⟨Z2318,(R (R Z6222 u18 18) u116 116),Z2318,Z2318⟩,⟨(R u63 Z3271 63),(R Z7227 u18 18),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z374 u24 24),Z4827,(R Z374 u24 24),(R Z374 u24 24)⟩,⟨Z1515,(R Z5653 u36 36),Z1515,Z1515⟩,⟨(R Z2593 u116 116),Z6659,(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3575,(R Z7395 u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u78 Z705 78),(R (R Z4992 u36 36) u76 76),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨Z1853,(R Z5786 u36 36),Z1853,Z1853⟩,⟨Z2855,Z6880,Z2855,Z2855⟩,⟨Z3795,Z7732,Z3795,Z3795⟩⟩,⟨⟨Z1023,(R Z5365 u86 86),Z1023,Z1023⟩,⟨Z2122,Z5999,Z2122,Z2122⟩,⟨Z3096,Z7067,Z3096,Z3096⟩,(R Z4090 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4336 u38 38),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1129,(R (R Z5390 u86 86) u106 106),Z1129,Z1129⟩,⟨Z2150,Z6071,Z2150,Z2150⟩,⟨(R u127 Z3162 127),Z7133,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u1 Z211 1),Z4632,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1394,(R (R (R Z5552 u38 38) u90 90) u106 106),Z1394,Z1394⟩,⟨(R u78 Z2383 78),Z6335,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3353,(R Z7249 u18 18),Z3353,Z3353⟩⟩,⟨⟨Z459,Z4877,Z459,Z459⟩,⟨(R u88 Z1647 88),(R Z5715 u36 36),(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6728 u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3645,Z7633,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z5021 u38 38) u76 76),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1923,(R Z5817 u106 106),Z1923,Z1923⟩,⟨(R u113 Z2955 113),(R Z6913 u18 18),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3860,Z7807,Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4410 u90 90),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R Z5429 u90 90),(R u88 (R u84 Z1226 84) 88),(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2217,Z6139,Z2217,Z2217⟩,⟨Z3201,(R Z7179 u18 18),Z3201,Z3201⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),(R Z4739 u76 76),(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1447,(R Z5575 u90 90),Z1447,Z1447⟩,⟨(R u49 Z2524 49),Z6495,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3460,(R Z7281 u18 18),Z3460,Z3460⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z4950 u76 76) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R Z1737 u38 38),Z5741,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2757,(R Z6758 u18 18),Z2757,Z2757⟩,⟨Z3697,Z7662,Z3697,Z3697⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5048 u76 76),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z1976 u104 104),(R Z5844 u106 106),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),Z6980,(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩,Z3883⟩⟩,⟨⟨⟨Z88,(R Z4510 u126 126),Z88,Z88⟩,⟨(R Z1283 u90 90),(R (R Z5493 u106 106) u126 126),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨(R (R Z2263 u36 36) u48 48),(R Z6194 u18 18),(R (R Z2263 u36 36) u48 48),(R (R Z2263 u36 36) u48 48)⟩,⟨(R u127 Z3253 127),(R Z7201 u18 18),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4794 u86 86),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1496,(R Z5607 u126 126),Z1496,Z1496⟩,⟨(R u49 Z2542 49),Z6583,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3536,Z7338,Z3536,Z3536⟩⟩,⟨⟨(R Z643 u14 14),(R (R Z4977 u76 76) u90 90),(R Z643 u14 14),(R Z643 u14 14)⟩,⟨Z1797,(R (R Z5767 u36 36) u126 126),Z1797,Z1797⟩,⟨(R u63 Z2814 63),Z6827,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3735,Z7687,Z3735,Z3735⟩⟩,⟨⟨(R u84 Z952 84),(R Z5340 u86 86),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),Z5959,(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48),(R (R u40 (R (R Z2052 u36 36) u38 38) 40) u48 48)⟩,⟨Z3071,(R Z7045 u18 18),Z3071,Z3071⟩,Z4038⟩⟩,⟨⟨⟨Z152,(R Z4590 u38 38),Z152,Z152⟩,⟨(R Z1314 u18 18),(R (R Z5533 u38 38) u90 90),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2330,(R Z6230 u18 18),Z2330,Z2330⟩,⟨(R u127 Z3297 127),(R Z7232 u18 18),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),(R Z4850 u38 38),(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1553,(R Z5662 u126 126),Z1553,Z1553⟩,⟨(R u49 Z2597 49),Z6675,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3613,Z7423,Z3613,Z3613⟩⟩,⟨⟨(R u78 Z715 78),(R (R Z5002 u36 36) u76 76),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R Z1868 u116 116),(R Z5791 u38 38),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u40 Z2865 40),Z6885,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3810,Z7747,Z3810,Z3810⟩⟩,⟨⟨Z1048,(R Z5370 u86 86),Z1048,Z1048⟩,⟨(R Z2133 u106 106),Z6011,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨Z3107,Z7096,Z3107,Z3107⟩,(R (R Z4258 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4343 u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u88 Z1158 88),(R (R Z5396 u86 86) u126 126),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨Z2154,(R Z6090 u116 116),Z2154,Z2154⟩,⟨(R u127 Z3166 127),Z7159,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4662 u106 106),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1400,(R (R Z5557 u38 38) u90 90),Z1400,Z1400⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6402,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3375,(R Z7255 u18 18),Z3375,Z3375⟩⟩,⟨⟨Z483,(R Z4893 u126 126),Z483,Z483⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5719 u38 38),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2719 49),Z6737,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3661,Z7639,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z5026 u38 38) u76 76),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1958,Z5823,Z1958,Z1958⟩,⟨Z2966,Z6920,Z2966,Z2966⟩,⟨Z3866,Z7836,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4422,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1236,(R Z5457 u106 106),Z1236,Z1236⟩,⟨Z2224,(R Z6158 u116 116),Z2224,Z2224⟩,⟨(R u63 Z3233 63),(R Z7186 u18 18),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u78 Z282 78),(R Z4743 u76 76),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1470,(R (R Z5585 u90 90) u126 126),Z1470,Z1470⟩,⟨(R u113 Z2528 113),Z6539,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3465,(R Z7286 u18 18),Z3465,Z3465⟩⟩,⟨⟨Z577,(R (R Z4957 u38 38) u76 76),Z577,Z577⟩,⟨Z1757,(R (R Z5753 u36 36) u38 38),Z1757,Z1757⟩,⟨(R Z2776 u38 38),(R Z6762 u18 18),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3708,Z7673,Z3708,Z3708⟩⟩,⟨⟨(R u84 Z906 84),(R Z5314 u86 86),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u40 Z1984 40),(R (R Z5852 u106 106) u126 126),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u63 Z3024 63),Z6995,(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z3974 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4542,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1289,(R (R Z5511 u36 36) u90 90),Z1289,Z1289⟩,⟨(R u112 Z2273 112),(R Z6202 u18 18),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u127 Z3259 127),(R Z7218 u18 18),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4816 u36 36) u90 90),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1501,(R Z5614 u36 36),Z1501,Z1501⟩,⟨(R u49 Z2547 49),Z6607,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3553,Z7351,Z3553,Z3553⟩⟩,⟨⟨(R u79 (R u78 Z648 78) 79),(R (R Z4981 u36 36) u76 76),(R u79 (R u78 Z648 78) 79),(R u79 (R u78 Z648 78) 79)⟩,⟨Z1809,(R (R Z5772 u36 36) u106 106),Z1809,Z1809⟩,⟨(R u127 Z2834 127),(R Z6836 u116 116),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3746,(R Z7709 u116 116),Z3746,Z3746⟩⟩,⟨⟨(R u88 (R u84 Z1001 84) 88),(R Z5350 u86 86),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2083,Z5970,Z2083,Z2083⟩,⟨Z3086,(R (R Z7050 u18 18) u116 116),Z3086,Z3086⟩,(R Z4062 u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),(R (R Z4595 u38 38) u106 106),(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1366,(R Z5537 u90 90),Z1366,Z1366⟩,⟨(R Z2344 u111 111),Z6246,(R Z2344 u111 111),(R Z2344 u111 111)⟩,⟨Z3317,(R Z7236 u18 18),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z424 1),(R (R Z4859 u36 36) u38 38),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5671 u36 36) u126 126),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6691 u116 116),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3617,Z7433,Z3617,Z3617⟩⟩,⟨⟨(R (R u78 Z719 78) u80 80),(R Z5006 u76 76),(R (R u78 Z719 78) u80 80),(R (R u78 Z719 78) u80 80)⟩,⟨(R Z1892 u38 38),(R (R Z5797 u38 38) u106 106),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u88 Z2900 88),Z6895,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3817,Z7758,Z3817,Z3817⟩⟩,⟨⟨(R Z1070 u86 86),(R (R Z5374 u36 36) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2138,Z6022,Z2138,Z2138⟩,⟨Z3116,Z7110,Z3116,Z3116⟩,(R Z4270 u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4308 u86 86),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1084,(R (R (R Z5381 u36 36) u86 86) u126 126),Z1084,Z1084⟩,⟨Z2143,(R Z6035 u18 18),Z2143,Z2143⟩,⟨(R Z3123 u116 116),Z7116,(R Z3123 u116 116),(R Z3123 u116 116)⟩⟩,⟨⟨(R u84 Z183 84),(R Z4610 u38 38),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1382,(R (R Z5543 u36 36) u90 90),Z1382,Z1382⟩,⟨(R (R Z2369 u38 38) u48 48),Z6290,(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨Z3322,(R Z7242 u18 18),Z3322,Z3322⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4867 u36 36) u126 126),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1606,(R Z5690 u106 106),Z1606,Z1606⟩,⟨Z2652,(R Z6707 u116 116),Z2652,Z2652⟩,⟨Z3633,Z7573,Z3633,Z3633⟩⟩,⟨⟨(R u15 Z727 15),(R (R (R Z5012 u36 36) u38 38) u76 76),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1900,(R Z5805 u38 38),Z1900,Z1900⟩,⟨(R u49 Z2932 49),(R Z6905 u18 18),(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3832,(R Z7766 u116 116),Z3832,Z3832⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4366 u126 126),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1167,(R Z5405 u86 86),Z1167,Z1167⟩,⟨Z2159,(R Z6103 u18 18),Z2159,Z2159⟩,⟨Z3194,Z7169,Z3194,Z3194⟩⟩,⟨⟨(R u65 Z237 65),Z4722,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1410,(R (R Z5565 u90 90) u126 126),Z1410,Z1410⟩,⟨(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),Z6454,(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2504 u80 80) u104 104) u111 111) 112)⟩,⟨Z3413,(R Z7264 u18 18),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4941 u76 76) u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5729,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2738 113),(R Z6749 u18 18),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3686,Z7647,Z3686,Z3686⟩⟩,⟨⟨(R (R (R u79 Z757 79) u80 80) u111 111),(R Z5034 u76 76),(R (R (R u79 Z757 79) u80 80) u111 111),(R (R (R u79 Z757 79) u80 80) u111 111)⟩,⟨Z1969,(R Z5831 u126 126),Z1969,Z1969⟩,⟨Z2989,Z6934,Z2989,Z2989⟩,⟨Z3876,Z7851,Z3876,Z3876⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4458,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1259,(R (R Z5472 u36 36) u126 126),Z1259,Z1259⟩,⟨(R Z2240 u111 111),(R Z6170 u18 18),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u63 Z3241 63),(R Z7192 u18 18),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z296 u86 86),(R Z4749 u76 76),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1481,(R Z5597 u126 126),Z1481,Z1481⟩,⟨(R u113 Z2534 113),(R Z6558 u116 116),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3506,(R (R Z7291 u18 18) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z588,(R (R (R Z4969 u36 36) u76 76) u90 90),Z588,Z588⟩,⟨(R Z1763 u106 106),(R (R Z5759 u36 36) u38 38),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R Z2800 u126 126),Z6807,(R Z2800 u126 126),(R Z2800 u126 126)⟩,⟨Z3719,(R Z7679 u116 116),Z3719,Z3719⟩⟩,⟨⟨(R Z940 u20 20),(R (R (R Z5330 u36 36) u86 86) u90 90),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R (R Z2024 u104 104) u111 111),(R Z5862 u126 126),(R (R Z2024 u104 104) u111 111),(R (R Z2024 u104 104) u111 111)⟩,⟨(R u127 Z3050 127),(R Z7037 u18 18),(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z4006⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4556 u36 36) u38 38),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1298,(R Z5521 u90 90),Z1298,Z1298⟩,⟨Z2295,(R Z6215 u18 18),Z2295,Z2295⟩,⟨(R u63 Z3266 63),(R (R Z7224 u18 18) u116 116),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z353,(R Z4823 u90 90),Z353,Z353⟩,⟨Z1509,Z5630,Z1509,Z1509⟩,⟨(R u113 Z2575 113),Z6623,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3566,Z7366,Z3566,Z3566⟩⟩,⟨⟨(R u78 Z702 78),(R Z4988 u76 76),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1817,(R (R Z5778 u36 36) u126 126),Z1817,Z1817⟩,⟨(R u127 Z2849 127),Z6847,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3773,Z7726,Z3773,Z3773⟩⟩,⟨⟨(R u84 Z1010 84),(R (R Z5362 u86 86) u126 126),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2108,Z5991,Z2108,Z2108⟩,⟨Z3093,Z7058,Z3093,Z3093⟩,(R (R Z4084 u36 36) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4322,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R Z1098 u18 18) u24 24),(R (R Z5387 u38 38) u86 86),(R (R Z1098 u18 18) u24 24),(R (R Z1098 u18 18) u24 24)⟩,⟨Z2147,Z6062,Z2147,Z2147⟩,⟨(R u63 Z3127 63),Z7127,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z4620 u38 38) u126 126),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1390,(R (R Z5549 u36 36) u90 90),Z1390,Z1390⟩,⟨(R (R (R Z2374 u14 14) u38 38) u48 48),Z6311,(R (R (R Z2374 u14 14) u38 38) u48 48),(R (R (R Z2374 u14 14) u38 38) u48 48)⟩,⟨Z3328,(R Z7246 u18 18),Z3328,Z3328⟩⟩,⟨⟨(R u65 Z450 65),(R Z4871 u38 38),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1630 u24 24),(R (R Z5710 u36 36) u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6718,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3641,Z7587,Z3641,Z3641⟩⟩,⟨⟨(R u15 Z732 15),(R (R Z5018 u36 36) u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1919,(R Z5814 u38 38),Z1919,Z1919⟩,⟨(R u113 Z2947 113),(R Z6909 u18 18),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3854,Z7793,Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4393 u90 90) u106 106),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u88 (R u84 Z1214 84) 88),(R (R Z5421 u36 36) u90 90),(R u88 (R u84 Z1214 84) 88),(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2210,Z6130,Z2210,Z2210⟩,⟨Z3198,(R Z7176 u18 18),Z3198,Z3198⟩⟩,⟨⟨Z250,(R Z4736 u76 76),Z250,Z250⟩,⟨(R u84 Z1429 84),(R (R (R Z5571 u90 90) u106 106) u126 126),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2514 49),Z6486,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3434,(R Z7278 u18 18),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z555 79),(R (R (R Z4945 u76 76) u86 86) u106 106),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5735 u106 106),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2745 113),(R Z6754 u18 18),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3692,Z7651,Z3692,Z3692⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R (R (R Z5041 u76 76) u106 106) u126 126),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1973 u104 104),(R Z5840 u106 106),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),Z6972,(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩,Z3880⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4480 u38 38),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1277,(R Z5489 u106 106),Z1277,Z1277⟩,⟨Z2246,(R Z6186 u18 18),Z2246,Z2246⟩,⟨(R u127 Z3249 127),(R Z7198 u18 18),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z4789 u36 36) u86 86),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1492,(R Z5601 u106 106),Z1492,Z1492⟩,⟨(R u113 Z2538 113),Z6567,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3527,Z7332,Z3527,Z3527⟩⟩,⟨⟨Z618,(R (R Z4973 u76 76) u90 90),Z618,Z618⟩,⟨(R Z1788 u36 36),(R Z5763 u36 36),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z2804 u86 86) u126 126),Z6819,(R (R Z2804 u86 86) u126 126),(R (R Z2804 u86 86) u126 126)⟩,⟨Z3727,Z7684,Z3727,Z3727⟩⟩,⟨⟨(R u84 Z949 84),(R (R Z5334 u86 86) u90 90),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R Z2029 u111 111),Z5954,(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u127 Z3062 127),(R Z7042 u18 18),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z4022 u106 106)⟩⟩,⟨⟨⟨Z139,(R Z4578 u36 36),Z139,Z139⟩,⟨Z1307,(R Z5530 u90 90),Z1307,Z1307⟩,⟨Z2326,(R (R Z6223 u18 18) u116 116),Z2326,Z2326⟩,⟨(R u63 Z3273 63),(R Z7228 u18 18),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4828 u36 36),(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1518,(R Z5654 u38 38),Z1518,Z1518⟩,⟨Z2594,(R Z6663 u116 116),Z2594,Z2594⟩,⟨Z3579,Z7397,Z3579,Z3579⟩⟩,⟨⟨(R u78 Z706 78),(R (R Z4993 u38 38) u76 76),(R u78 Z706 78),(R u78 Z706 78)⟩,⟨Z1859,(R (R Z5787 u36 36) u126 126),Z1859,Z1859⟩,⟨Z2859,(R Z6881 u116 116),Z2859,Z2859⟩,⟨Z3797,Z7740,Z3797,Z3797⟩⟩,⟨⟨Z1025,(R (R Z5366 u86 86) u106 106),Z1025,Z1025⟩,⟨Z2128,Z6006,Z2128,Z2128⟩,⟨Z3097,Z7069,Z3097,Z3097⟩,(R Z4110 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4338,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1153 u24 24),(R Z5391 u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2151,Z6079,Z2151,Z2151⟩,⟨(R u127 Z3163 127),(R Z7134 u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u1 Z213 1),Z4642,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1395,(R (R Z5553 u38 38) u90 90),Z1395,Z1395⟩,⟨(R u112 (R u78 Z2389 78) 112),(R Z6338 u116 116),(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3357,(R Z7251 u18 18),Z3357,Z3357⟩⟩,⟨⟨Z463,(R Z4886 u106 106),Z463,Z463⟩,⟨(R u88 Z1650 88),(R (R Z5716 u36 36) u126 126),(R u88 Z1650 88),(R u88 Z1650 88)⟩,⟨Z2700,Z6730,Z2700,Z2700⟩,⟨Z3647,Z7635,Z3647,Z3647⟩⟩,⟨⟨(R u15 Z738 15),(R (R (R Z5022 u38 38) u76 76) u106 106),(R u15 Z738 15),(R u15 Z738 15)⟩,⟨Z1955,(R Z5818 u106 106),Z1955,Z1955⟩,⟨(R u113 Z2956 113),(R (R Z6914 u18 18) u116 116),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3861,Z7811,Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4414 u90 90),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z1227 84) 88),Z5431,(R u88 (R u84 Z1227 84) 88),(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2218,Z6147,Z2218,Z2218⟩,⟨Z3202,(R Z7183 u18 18),Z3202,Z3202⟩⟩,⟨⟨(R (R Z273 u14 14) u38 38),(R Z4740 u76 76),(R (R Z273 u14 14) u38 38),(R (R Z273 u14 14) u38 38)⟩,⟨Z1452,(R (R Z5576 u90 90) u126 126),Z1452,Z1452⟩,⟨(R u113 Z2525 113),(R Z6522 u116 116),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3462,(R Z7282 u18 18),Z3462,Z3462⟩⟩,⟨⟨Z567,(R (R (R Z4951 u76 76) u86 86) u126 126),Z567,Z567⟩,⟨Z1750,Z5750,Z1750,Z1750⟩,⟨Z2762,(R Z6759 u18 18),Z2762,Z2762⟩,⟨Z3699,(R Z7664 u116 116),Z3699,Z3699⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5054 u76 76),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z5845 u106 106),Z1977,Z1977⟩,⟨Z3018,Z6981,Z3018,Z3018⟩,Z3884⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4518 u38 38),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1285 u90 90),(R Z5508 u126 126),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R (R Z2264 u36 36) u48 48),(R Z6195 u18 18),(R (R Z2264 u36 36) u48 48),(R (R Z2264 u36 36) u48 48)⟩,⟨(R u127 Z3254 127),(R Z7215 u18 18),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4797 u86 86),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1497,(R (R Z5608 u36 36) u38 38),Z1497,Z1497⟩,⟨(R u49 Z2543 49),Z6587,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3538,(R Z7340 u116 116),Z3538,Z3538⟩⟩,⟨⟨(R u79 (R u78 Z645 78) 79),(R (R (R Z4978 u76 76) u90 90) u126 126),(R u79 (R u78 Z645 78) 79),(R u79 (R u78 Z645 78) 79)⟩,⟨Z1798,(R (R Z5768 u36 36) u106 106),Z1798,Z1798⟩,⟨(R u63 Z2815 63),Z6828,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3739,Z7691,Z3739,Z3739⟩⟩,⟨⟨Z969,(R Z5341 u86 86),Z969,Z969⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5962 u18 18),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z3073,(R Z7047 u18 18),Z3073,Z3073⟩,Z4042⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4592 u38 38),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1341,(R Z5534 u90 90),Z1341,Z1341⟩,⟨Z2338,(R Z6231 u18 18),Z2338,Z2338⟩,⟨(R u127 (R u112 Z3298 112) 127),(R Z7233 u18 18),(R u127 (R u112 Z3298 112) 127),(R u127 (R u112 Z3298 112) 127)⟩⟩,⟨⟨Z406,(R Z4852 u106 106),Z406,Z406⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5663 u36 36) u38 38),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2598 49),(R Z6679 u116 116),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3614,Z7424,Z3614,Z3614⟩⟩,⟨⟨(R u78 Z716 78),(R (R Z5003 u38 38) u76 76),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R (R Z1869 u104 104) u116 116),(R Z5794 u38 38),(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R u40 Z2871 40),Z6888,(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3811,Z7755,Z3811,Z3811⟩⟩,⟨⟨Z1049,(R Z5371 u86 86),Z1049,Z1049⟩,⟨(R Z2134 u106 106),Z6015,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨Z3109,Z7105,Z3109,Z3109⟩,(R Z4262 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4346,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u88 Z1159 88),(R (R Z5397 u86 86) u106 106),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨Z2155,(R Z6091 u116 116),Z2155,Z2155⟩,⟨(R Z3175 u126 126),(R Z7160 u116 116),(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u65 Z226 65),(R Z4663 u106 106),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1401,(R (R (R Z5558 u38 38) u90 90) u126 126),Z1401,Z1401⟩,⟨(R u112 Z2492 112),Z6410,(R u112 Z2492 112),(R u112 Z2492 112)⟩,⟨Z3378,(R Z7256 u18 18),Z3378,Z3378⟩⟩,⟨⟨(R Z484 u14 14),(R Z4903 u126 126),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5722 u38 38),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2727 113),Z6738,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3663,(R Z7640 u116 116),Z3663,Z3663⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z5027 u38 38) u76 76),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1959,Z5826,Z1959,Z1959⟩,⟨Z2977,Z6926,Z2977,Z2977⟩,⟨Z3868,Z7839,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4423,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1241,(R (R Z5464 u36 36) u38 38),Z1241,Z1241⟩,⟨Z2230,(R Z6159 u116 116),Z2230,Z2230⟩,⟨(R u63 Z3234 63),(R Z7187 u18 18),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u78 Z284 78),(R (R Z4744 u76 76) u106 106),(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1471,(R (R Z5586 u90 90) u126 126),Z1471,Z1471⟩,⟨(R u113 Z2529 113),Z6546,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3498,(R (R Z7287 u18 18) u116 116),Z3498,Z3498⟩⟩,⟨⟨Z579,(R (R Z4959 u76 76) u106 106),Z579,Z579⟩,⟨(R Z1759 u106 106),(R (R (R Z5754 u36 36) u38 38) u106 106),(R Z1759 u106 106),(R Z1759 u106 106)⟩,⟨(R Z2777 u38 38),(R Z6763 u18 18),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3710,Z7674,Z3710,Z3710⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R (R Z5320 u86 86) u106 106),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2003,Z5854,Z2003,Z2003⟩,⟨(R u63 Z3025 63),Z7000,(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4550 u126 126),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1291,(R (R Z5512 u38 38) u90 90),Z1291,Z1291⟩,⟨(R u112 Z2274 112),(R Z6203 u18 18),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u127 Z3261 127),(R Z7219 u18 18),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4817 u38 38) u90 90),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1502,(R Z5615 u36 36),Z1502,Z1502⟩,⟨(R u49 Z2549 49),Z6611,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3559,Z7352,Z3559,Z3559⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z4982 u38 38) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1812,(R (R (R Z5773 u36 36) u106 106) u126 126),Z1812,Z1812⟩,⟨(R u127 Z2837 127),Z6837,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3756,Z7719,Z3756,Z3756⟩⟩,⟨⟨(R u88 (R u84 Z1002 84) 88),(R Z5352 u86 86),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2084,Z5978,Z2084,Z2084⟩,⟨Z3087,(R Z7051 u18 18),Z3087,Z3087⟩,(R (R Z4066 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z4596 u38 38) u106 106),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1370,(R Z5539 u90 90),Z1370,Z1370⟩,⟨(R Z2345 u111 111),Z6250,(R Z2345 u111 111),(R Z2345 u111 111)⟩,⟨Z3318,(R Z7237 u18 18),Z3318,Z3318⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4861 u36 36) u106 106),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R (R Z5673 u38 38) u106 106),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z6695,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3618,(R Z7441 u116 116),Z3618,Z3618⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),(R Z5007 u76 76),(R (R u78 Z720 78) u80 80),(R (R u78 Z720 78) u80 80)⟩,⟨(R Z1893 u38 38),(R (R Z5799 u38 38) u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6900,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3823,Z7759,Z3823,Z3823⟩⟩,⟨⟨(R Z1071 u86 86),(R (R (R Z5375 u36 36) u86 86) u106 106),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2139,Z6023,Z2139,Z2139⟩,⟨(R Z3118 u116 116),Z7112,(R Z3118 u116 116),(R Z3118 u116 116)⟩,(R (R Z4274 u36 36) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z4310 u86 86) u126 126),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1085,(R (R (R Z5383 u38 38) u86 86) u106 106),Z1085,Z1085⟩,⟨Z2144,Z6039,Z2144,Z2144⟩,⟨Z3124,Z7117,Z3124,Z3124⟩⟩,⟨⟨(R u84 Z186 84),(R Z4612 u38 38),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨Z1387,(R (R (R Z5544 u36 36) u90 90) u106 106),Z1387,Z1387⟩,⟨(R (R (R Z2370 u14 14) u38 38) u48 48),Z6291,(R (R (R Z2370 u14 14) u38 38) u48 48),(R (R (R Z2370 u14 14) u38 38) u48 48)⟩,⟨Z3324,(R Z7243 u18 18),Z3324,Z3324⟩⟩,⟨⟨(R u65 Z446 65),(R Z4868 u38 38),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1627 u24 24),(R Z5691 u106 106),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2658,Z6711,Z2658,Z2658⟩,⟨Z3635,(R Z7575 u116 116),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5013 u36 36) u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1901,(R (R Z5806 u38 38) u126 126),Z1901,Z1901⟩,⟨(R u113 Z2940 113),(R Z6906 u18 18),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3843,(R Z7767 u116 116),Z3843,Z3843⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4374 u90 90),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1171,(R Z5415 u86 86),Z1171,Z1171⟩,⟨Z2160,Z6106,Z2160,Z2160⟩,⟨Z3195,(R Z7171 u116 116),Z3195,Z3195⟩⟩,⟨⟨(R u65 Z238 65),(R Z4726 u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1413,(R (R Z5566 u90 90) u106 106),Z1413,Z1413⟩,⟨(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),Z6455,(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112),(R u112 (R (R (R Z2505 u80 80) u104 104) u111 111) 112)⟩,⟨Z3418,(R (R Z7269 u18 18) u116 116),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4942 u36 36) u76 76) u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5730,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2739 113),(R Z6751 u18 18),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3689,Z7648,Z3689,Z3689⟩⟩,⟨⟨(R u15 Z763 15),(R (R Z5035 u76 76) u126 126),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1970,Z5835,Z1970,Z1970⟩,⟨Z2990,Z6959,Z2990,Z2990⟩,⟨Z3877,(R Z7852 u116 116),Z3877,Z3877⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4466 u126 126),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1260,(R (R Z5474 u38 38) u106 106),Z1260,Z1260⟩,⟨(R Z2241 u111 111),(R Z6174 u18 18),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u63 Z3242 63),(R Z7193 u18 18),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z4750 u76 76) u126 126),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1482,(R Z5598 u36 36),Z1482,Z1482⟩,⟨(R u113 Z2535 113),(R Z6559 u116 116),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3517,(R Z7292 u18 18),Z3517,Z3517⟩⟩,⟨⟨Z589,(R (R (R Z4970 u38 38) u76 76) u90 90),Z589,Z589⟩,⟨Z1765,(R (R (R Z5760 u36 36) u38 38) u126 126),Z1765,Z1765⟩,⟨(R (R Z2801 u86 86) u126 126),Z6816,(R (R Z2801 u86 86) u126 126),(R (R Z2801 u86 86) u126 126)⟩,⟨Z3722,Z7680,Z3722,Z3722⟩⟩,⟨⟨(R Z941 u20 20),(R (R (R Z5331 u38 38) u86 86) u90 90),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R (R Z2025 u104 104) u111 111),(R Z5872 u126 126),(R (R Z2025 u104 104) u111 111),(R (R Z2025 u104 104) u111 111)⟩,⟨(R u127 Z3051 127),(R Z7038 u18 18),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4010 u36 36)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4564 u36 36) u106 106),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1300,(R (R Z5522 u36 36) u90 90),Z1300,Z1300⟩,⟨Z2300,(R Z6218 u18 18),Z2300,Z2300⟩,⟨(R u63 Z3268 63),(R Z7225 u18 18),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z354,(R Z4824 u90 90),Z354,Z354⟩,⟨Z1511,(R Z5636 u106 106),Z1511,Z1511⟩,⟨(R u113 Z2576 113),Z6627,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3569,Z7369,Z3569,Z3569⟩⟩,⟨⟨(R u78 Z703 78),(R Z4989 u76 76),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨Z1846,(R Z5780 u36 36),Z1846,Z1846⟩,⟨(R u127 Z2850 127),Z6870,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3793,(R Z7730 u116 116),Z3793,Z3793⟩⟩,⟨⟨(R u88 (R u84 Z1013 84) 88),(R (R Z5363 u36 36) u86 86),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨Z2109,Z5994,Z2109,Z2109⟩,⟨Z3094,Z7062,Z3094,Z3094⟩,(R (R Z4086 u38 38) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4326,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1100 u24 24),(R (R Z5388 u38 38) u86 86),(R Z1100 u24 24),(R Z1100 u24 24)⟩,⟨Z2148,Z6063,Z2148,Z2148⟩,⟨(R u63 Z3128 63),Z7131,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4622 u106 106),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1392,(R (R (R Z5550 u36 36) u90 90) u126 126),Z1392,Z1392⟩,⟨(R u112 Z2376 112),Z6318,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3351,(R Z7247 u18 18),Z3351,Z3351⟩⟩,⟨⟨(R u65 Z452 65),(R Z4874 u38 38),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R Z1631 u24 24),(R Z5712 u36 36),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6719,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3642,Z7596,Z3642,Z3642⟩⟩,⟨⟨(R u15 Z733 15),(R (R Z5019 u36 36) u76 76),(R u15 Z733 15),(R u15 Z733 15)⟩,⟨Z1920,(R (R Z5815 u38 38) u126 126),Z1920,Z1920⟩,⟨(R u113 Z2952 113),(R Z6911 u18 18),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3858,Z7796,Z3858,Z3858⟩⟩⟩,⟨⟨⟨Z35,(R (R Z4395 u90 90) u106 106),Z35,Z35⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5422 u38 38) u90 90),(R u88 (R u84 Z1215 84) 88),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2212,Z6131,Z2212,Z2212⟩,⟨Z3199,(R Z7177 u18 18),Z3199,Z3199⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R (R Z4737 u76 76) u90 90),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R u84 Z1438 84),(R Z5572 u90 90),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u49 Z2515 49),Z6491,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3437,(R Z7279 u18 18),Z3437,Z3437⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4946 u76 76) u86 86),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5736 u106 106),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2750,(R Z6755 u18 18),Z2750,Z2750⟩,⟨Z3694,Z7658,Z3694,Z3694⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5044 u76 76),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1974 u104 104),(R Z5841 u106 106),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z3015 u90 90) u106 106),Z6977,(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4502,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1280,(R Z5491 u106 106),Z1280,Z1280⟩,⟨Z2252,(R Z6190 u18 18),Z2252,Z2252⟩,⟨(R u127 Z3250 127),(R (R Z7199 u18 18) u116 116),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z4792 u86 86) u106 106),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1494,Z5605,Z1494,Z1494⟩,⟨(R u113 Z2540 113),Z6571,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3528,Z7333,Z3528,Z3528⟩⟩,⟨⟨(R u15 Z632 15),(R (R Z4974 u76 76) u90 90),(R u15 Z632 15),(R u15 Z632 15)⟩,⟨(R Z1789 u36 36),(R Z5765 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z2805 u86 86) u126 126),Z6824,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3729,(R Z7685 u116 116),Z3729,Z3729⟩⟩,⟨⟨(R u84 Z950 84),(R (R Z5338 u86 86) u90 90),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u40 Z2040 40),Z5955,(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨(R u127 Z3063 127),(R Z7043 u18 18),(R u127 Z3063 127),(R u127 Z3063 127)⟩,Z4026⟩⟩,⟨⟨⟨Z141,(R Z4579 u36 36),Z141,Z141⟩,⟨(R Z1310 u18 18),(R (R Z5531 u90 90) u126 126),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨Z2327,(R Z6226 u18 18),Z2327,Z2327⟩,⟨(R u127 Z3295 127),(R Z7229 u18 18),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u88 Z385 88),Z4836,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨(R u78 Z1529 78),Z5655,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨(R u49 Z2595 49),Z6667,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3589,Z7411,Z3589,Z3589⟩⟩,⟨⟨(R u78 Z707 78),(R (R Z4995 u76 76) u106 106),(R u78 Z707 78),(R u78 Z707 78)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5788 u36 36) u126 126),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨Z2860,Z6883,Z2860,Z2860⟩,⟨Z3799,Z7742,Z3799,Z3799⟩⟩,⟨⟨Z1026,(R Z5367 u86 86),Z1026,Z1026⟩,⟨(R Z2130 u106 106),Z6007,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3100,Z7070,Z3100,Z3100⟩,(R (R Z4118 u76 76) u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4341 u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1154 u24 24),(R Z5392 u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2152,Z6083,Z2152,Z2152⟩,⟨(R u127 Z3164 127),Z7135,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z218,(R Z4646 u126 126),Z218,Z218⟩,⟨Z1397,(R (R Z5554 u38 38) u90 90),Z1397,Z1397⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6342,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3359,(R Z7253 u18 18),Z3359,Z3359⟩⟩,⟨⟨Z475,(R Z4887 u106 106),Z475,Z475⟩,⟨(R Z1655 u80 80),(R Z5717 u38 38),(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R u49 Z2706 49),(R Z6731 u18 18),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3649,Z7637,Z3649,Z3649⟩⟩,⟨⟨(R u15 Z741 15),(R (R Z5023 u38 38) u76 76),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1956,(R Z5821 u106 106),Z1956,Z1956⟩,⟨(R u113 Z2958 113),(R Z6915 u18 18),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3863,Z7814,Z3863,Z3863⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4416 u90 90),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u88 (R Z1232 u86 86) 88),Z5432,(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2219,Z6151,Z2219,Z2219⟩,⟨Z3203,(R Z7184 u18 18),Z3203,Z3203⟩⟩,⟨⟨(R u78 Z275 78),(R (R Z4741 u36 36) u76 76),(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1464,(R Z5579 u90 90),Z1464,Z1464⟩,⟨(R u113 Z2526 113),Z6535,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3463,(R (R Z7284 u18 18) u116 116),Z3463,Z3463⟩⟩,⟨⟨Z568,(R Z4954 u76 76),Z568,Z568⟩,⟨Z1751,(R Z5751 u126 126),Z1751,Z1751⟩,⟨Z2768,(R Z6760 u18 18),Z2768,Z2768⟩,⟨Z3701,Z7665,Z3701,Z3701⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5055 u76 76) u126 126),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u40 Z1978 40),(R Z5850 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u63 Z3019 63),(R Z6989 u116 116),(R u63 Z3019 63),(R u63 Z3019 63)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4520 u38 38),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R Z1286 u90 90),(R Z5509 u90 90),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R (R Z2267 u36 36) u48 48),(R Z6198 u18 18),(R (R Z2267 u36 36) u48 48),(R (R Z2267 u36 36) u48 48)⟩,⟨(R u127 Z3256 127),(R Z7216 u18 18),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4813 u90 90),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1499,(R Z5609 u36 36),Z1499,Z1499⟩,⟨(R u49 Z2544 49),Z6595,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3539,Z7341,Z3539,Z3539⟩⟩,⟨⟨(R u79 (R u78 Z646 78) 79),(R Z4979 u76 76),(R u79 (R u78 Z646 78) 79),(R u79 (R u78 Z646 78) 79)⟩,⟨Z1799,(R (R Z5769 u36 36) u106 106),Z1799,Z1799⟩,⟨(R u63 Z2820 63),Z6829,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3743,(R Z7694 u116 116),Z3743,Z3743⟩⟩,⟨⟨(R u88 (R u84 Z997 84) 88),(R (R Z5342 u36 36) u86 86),(R u88 (R u84 Z997 84) 88),(R u88 (R u84 Z997 84) 88)⟩,⟨(R (R u40 (R Z2054 u38 38) 40) u48 48),(R Z5963 u18 18),(R (R u40 (R Z2054 u38 38) 40) u48 48),(R (R u40 (R Z2054 u38 38) 40) u48 48)⟩,⟨Z3079,(R Z7048 u18 18),Z3079,Z3079⟩,(R Z4046 u126 126)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R Z4593 u38 38) u106 106),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1343,(R (R Z5535 u90 90) u106 106),Z1343,Z1343⟩,⟨(R Z2342 u111 111),Z6234,(R Z2342 u111 111),(R Z2342 u111 111)⟩,⟨(R u127 Z3299 127),(R Z7234 u18 18),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u1 Z414 1),Z4857,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5669 u36 36),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2610 49),Z6683,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3615,Z7429,Z3615,Z3615⟩⟩,⟨⟨(R u78 Z717 78),(R Z5004 u76 76),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R (R Z1870 u104 104) u116 116),(R (R Z5795 u38 38) u126 126),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R Z2881 u24 24),Z6889,(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3813,(R Z7756 u116 116),Z3813,Z3813⟩⟩,⟨⟨Z1063,(R (R Z5372 u86 86) u126 126),Z1063,Z1063⟩,⟨Z2135,(R Z6018 u116 116),Z2135,Z2135⟩,⟨Z3110,Z7107,Z3110,Z3110⟩,(R Z4263 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4350,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u88 Z1161 88),(R (R Z5400 u86 86) u106 106),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2156,Z6095,Z2156,Z2156⟩,⟨Z3182,Z7162,Z3182,Z3182⟩⟩,⟨⟨(R u65 Z227 65),Z4682,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1404,(R (R Z5559 u90 90) u106 106),Z1404,Z1404⟩,⟨(R u112 (R (R Z2501 u104 104) u111 111) 112),(R Z6438 u116 116),(R u112 (R (R Z2501 u104 104) u111 111) 112),(R u112 (R (R Z2501 u104 104) u111 111) 112)⟩,⟨Z3380,(R Z7257 u18 18),Z3380,Z3380⟩⟩,⟨⟨(R (R (R Z509 u76 76) u90 90) u106 106),(R (R Z4937 u76 76) u86 86),(R (R (R Z509 u76 76) u90 90) u106 106),(R (R (R Z509 u76 76) u90 90) u106 106)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5723 u38 38),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2731 113),Z6742,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3665,Z7641,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z751 79),(R (R (R Z5028 u38 38) u76 76) u126 126),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1960,(R Z5827 u126 126),Z1960,Z1960⟩,⟨Z2978,(R Z6929 u116 116),Z2978,Z2978⟩,⟨Z3873,(R Z7841 u116 116),Z3873,Z3873⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4426,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1254,(R (R Z5466 u36 36) u106 106),Z1254,Z1254⟩,⟨(R Z2236 u111 111),Z6163,(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u63 Z3235 63),(R Z7189 u18 18),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z286,(R Z4745 u76 76),Z286,Z286⟩,⟨Z1478,Z5587,Z1478,Z1478⟩,⟨(R u113 Z2530 113),Z6547,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3500,(R Z7288 u18 18),Z3500,Z3500⟩⟩,⟨⟨Z580,(R (R Z4966 u76 76) u90 90),Z580,Z580⟩,⟨(R Z1760 u106 106),(R (R Z5755 u36 36) u38 38),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2779 u38 38),Z6767,(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3713,Z7676,Z3713,Z3713⟩⟩,⟨⟨Z917,(R (R Z5327 u86 86) u90 90),Z917,Z917⟩,⟨Z2015,Z5855,Z2015,Z2015⟩,⟨(R u63 Z3037 63),Z7026,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z3994 u90 90)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4553 u36 36) u38 38),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1292,(R (R Z5514 u90 90) u106 106),Z1292,Z1292⟩,⟨Z2276,(R Z6210 u18 18),Z2276,Z2276⟩,⟨(R u127 (R Z3263 u111 111) 127),(R Z7221 u18 18),(R u127 (R Z3263 u111 111) 127),(R u127 (R Z3263 u111 111) 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4819 u90 90) u106 106),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1504,(R (R Z5616 u36 36) u126 126),Z1504,Z1504⟩,⟨(R u113 Z2572 113),Z6615,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3561,Z7353,Z3561,Z3561⟩⟩,⟨⟨(R u79 Z657 79),(R Z4983 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1813,(R Z5774 u36 36),Z1813,Z1813⟩,⟨(R u127 Z2840 127),Z6838,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3763,(R Z7720 u116 116),Z3763,Z3763⟩⟩,⟨⟨(R u84 Z1004 84),(R (R Z5353 u36 36) u86 86),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2090,Z5982,Z2090,Z2090⟩,⟨Z3089,(R Z7052 u18 18),Z3089,Z3089⟩,(R Z4070 u76 76)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R Z4597 u38 38),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1371,(R Z5540 u90 90),Z1371,Z1371⟩,⟨(R Z2347 u111 111),Z6255,(R Z2347 u111 111),(R Z2347 u111 111)⟩,⟨Z3319,(R Z7238 u18 18),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z434 65),(R Z4863 u36 36),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5674 u38 38),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),(R Z6702 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3619,Z7442,Z3619,Z3619⟩⟩,⟨⟨(R (R u78 Z721 78) u80 80),(R Z5009 u76 76),(R (R u78 Z721 78) u80 80),(R (R u78 Z721 78) u80 80)⟩,⟨(R Z1894 u38 38),(R (R Z5800 u38 38) u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2912,(R Z6901 u18 18),Z2912,Z2912⟩,⟨Z3828,Z7762,Z3828,Z3828⟩⟩,⟨⟨(R Z1072 u86 86),(R (R Z5376 u36 36) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2140,Z6027,Z2140,Z2140⟩,⟨(R Z3119 u116 116),Z7113,(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R Z4286 u86 86) u106 106)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28576 ok28576)
